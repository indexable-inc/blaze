//! An async block's body as its own flow, and its exact interior (port27/tempo-run/ASYNC.md
//! D-A2, prompt P2).
//!
//! The Reference, "Async blocks": "An async block is a variant of a block expression which
//! evaluates to a future. The final expression of the block, if present, determines the result
//! value of the future." "Capture modes": "Async blocks capture variables from their environment
//! using the same capture modes as closures." "The future type that rustc generates is roughly
//! equivalent to an enum with one variant per await point, where each variant stores the data
//! needed to resume from its corresponding point." So the body is checked as a body of its own:
//! its upvars are its arguments (the block's rows of `Checked::captures`, in row order, as
//! arguments `1..=n`: by value the captured type, by reference a reference argument, every
//! position a placeholder origin, as a closure body's captures would be), and `return` in it is
//! its own return.
//!
//! `.await` (the Reference, "Await expressions", steps 1 to 6, quoted in
//! docs/plan/design/coroutines.md lines 16-27: "1. Create a future by calling
//! `IntoFuture::into_future` on the future operand. 2. Evaluate the future to a future `tmp`;
//! 3. Pin `tmp` using `Pin::new_unchecked`; 4. This pinned future is then polled by calling the
//! `Future::poll` method and passing it the current task context; 5. If the call to `poll`
//! returns `Poll::Pending`, then the future returns `Poll::Pending`, suspending its state so
//! that, when the surrounding async context is re-polled, execution returns to step 3; 6.
//! Otherwise the call to `poll` must have returned `Poll::Ready`, in which case the value
//! contained in the `Poll::Ready` variant is used as the result of the await expression itself")
//! is lowered as:
//!
//! ```text
//!     fut = Call into_future(op)              // the checker's callee row of the await
//!     goto H
//! H:  StorageLive(pin); pin = &mut fut        // BorrowKind::Mut
//!     StorageLive(r); r = Call poll(move pin); StorageDead(pin)
//!     Switch r -> [R, P]
//! P:  StorageDead(r); Suspend { resume: H, cancel: C }
//! C:  the drops a `return` here makes (fut first: the innermost temporary); _0 = const; Return
//! R:  Drop(fut) if it needs one; StorageDead(fut); r is the await's value (a temporary)
//! ```
//!
//! Three choices, each stated:
//! - `fut`'s type is the record's: the type checker decided `<T as IntoFuture>::IntoFuture` when
//!   it checked the `.await` (`Checked::awaited_of`); the lowering reads it and never solves it.
//!   No row (a future not wholly known): refused by name ([`Form::AwaitOperand`]). When it is
//!   the operand's own type, `into_future` is the identity: the library's blanket impl
//!   (core/src/future/into_future.rs:138: `impl<F: Future> IntoFuture for F { type Output =
//!   F::Output; type IntoFuture = F; fn into_future(self) -> Self::IntoFuture { self } }`) is the
//!   only impl that can name `Self` there (`type IntoFuture: Future<..>` makes `Self: Future`,
//!   and the blanket impl would then overlap any other), so `fut` is related to the operand
//!   position by position. Otherwise `into_future` is the selected impl's (the type check
//!   records it as the `.await`'s callee: blaze-typeck rules/await_impl.rs), related by that
//!   known head as any call is (await_call.rs); no callee row is refused by name.
//! - `r`, the `Poll<T>` the call returns, is given the await's output type `T`: `Poll<T>` has
//!   exactly the origin positions of `T` (core/src/task/poll.rs: `pub enum Poll<T> { Ready(T),
//!   Pending }`, no lifetime parameter of its own), and the Ready payload is all of `r` there is.
//!   `Future::poll` is `fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output>`
//!   (core/src/future/future.rs:113): its result does not borrow the pin, so the pin is not related
//!   to `r`. `Self::Output` may hold some of the future's own lifetimes. For an `async fn`'s
//!   call, `r` is related from its written return type at the call (await_call.rs
//!   `awaited_shadow`). For an async block of this body, `r` uses the output slots after
//!   the captures, whose requirements are proved by the maker. A value with no
//!   position needs nothing. Anything else is refused by name ([`Form::AwaitValueUnrelated`],
//!   `await_unrelated`). Making `fut` and `r` equal is not what the impl states: an opaque is
//!   one position holding every capture, so the value took the arguments' borrows. The task
//!   context `cx` is the resume argument, not a local of the body, and holds no loan of it: it
//!   is not an operand.
//! - On Ready the completed future is dropped as well as its storage ended: the desugaring in
//!   the Reference's step 2 makes `tmp` a value of the await, and "When an initialized variable or
//!   temporary goes out of scope, its destructor is run" ("Destructors").
//!
//! The cancel path returns no value; the move check reads the return place at every `Return`,
//! so `_0` is set to a constant (no loan, no move) before it.

use blaze_flow::ScratchVec;
use blaze_own::Vec;
use core::alloc::Allocator;

use blaze_flow::flow::{Block, BorrowKind, Flow, FlowBuilder, Local, Operand, Origin, Place, StmtKind};
use blaze_typeck::{BodyView, CaptureKind, Checked, ClosureKind, Expr, ExprId, ItemKey, List, Mutbl, PNode, PTy, PatId, PortableTys, Range};

use crate::lower::identity::{Identity, Role};
use crate::lower::{At, AwaitUnrelated, BodyOut, External, Facts, Form, Lower, LowerFacts, Refusal, Region, Task, TyD, range_of};

/// A run of declarations having no intervening temporary or variable scope.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Run {
    Variables(usize),
    Extensions(usize),
    Temporaries(usize),
}

struct CancelRun<A: Allocator> {
    run: Run,
    outer: Block,
    /// Increasing exclusive ends. Each block drops just the suffix after
    /// the preceding checkpoint and jumps to it (or to outer).
    checkpoints: ScratchVec<(usize, Block), A>,
}

struct Delta {
    run: Run,
    range: core::ops::Range<usize>,
    entry: Block,
    tail: Block,
}

pub(super) struct Cancellation<A: Allocator> {
    end: Option<Block>,
    runs: ScratchVec<CancelRun<A>, A>,
    pending: ScratchVec<Delta, A>,
    vars_prefix: usize,
    tails_depth: usize,
}

impl<A: Allocator + Copy> Cancellation<A> {
    pub(super) fn new_in(alloc: A) -> Self {
        Self {
            end: None,
            runs: ScratchVec::new_in(alloc),
            pending: ScratchVec::new_in(alloc),
            vars_prefix: 0,
            tails_depth: 0,
        }
    }

    /// A closing child splices its tail into vars. Neither that tail slot
    /// nor the displaced variable suffix can identify a saved prefix again.
    pub(super) fn close_scope(&mut self, mark: usize, depth: usize) {
        self.vars_prefix = self.vars_prefix.min(mark);
        self.tails_depth = self.tails_depth.min(depth);
    }
}

/// An async block's body lowered as its own flow.
pub struct LoweredAsync<A: Allocator + Copy> {
    pub owner: ItemKey,
    pub flow: Flow<A>,
    /// Per local of `flow`, its type in `ck.types` (`PTy`).
    pub local_ty: Vec<PTy, A>,
    /// Per suspension, in statement order, the `Expr::Await` it came from.
    pub point_of: Vec<ExprId, A>,
    /// Per local of `flow`: `Some(m)` when the local is a reference `&m T` to its `local_ty`
    /// that the record does not name (a capture's reference argument, an `.await`'s pin, a
    /// guard's fake borrow, an overloaded deref's result); `None` when `local_ty` is its type.
    pub local_wrap: Vec<Option<Mutbl>, A>,
    /// Per local of `flow`: what it stands for (identity.rs), the ONE table of identities the
    /// builder looks the locals it keeps across a suspension up in (ASYNC.md P8, async-P8-4).
    pub identity: Vec<crate::lower::identity::Identity, A>,
    /// The block's item-relative range (what a refusal of [`interior`] names).
    pub range: Range,
    /// What each placeholder of `flow` stands for in the flow that makes the block (lane B14,
    /// the one mechanism of closure.rs [`crate::lower::External`]): a capture's positions are the
    /// future VALUE's (`External::Capture`, laid as `Lower::npos` of `PNode::Future` lays
    /// them: each capture in row order, a capture by reference its reference first), the
    /// output's are `External::Sig` (the future's type holds no position for them), and
    /// `'static` is `External::Static`. An outlives result between two of the value's
    /// positions (or `'static`) is then a requirement the maker proves at the block
    /// expression ([`crate::lower::requirement`], `Facts::closure_requirements` keyed by the block's
    /// expression), as a closure's is. The root block of an `async fn` has its placeholders
    /// laid by the signature (`async_fn_root`): its rows are made the same way and never read
    /// (its outlives results are the fn's own findings).
    pub externals: Vec<(blaze_flow::flow::Origin, External), A>,
    /// The placeholders standing for what each of the body's type parameters outlives
    /// (`param_outlives.rs`, as [`crate::lower::Lowered::params`]).
    pub params: Vec<crate::lower::ParamOrigin, A>,
    /// The first stricter relation this flow used ([`crate::lower::Lowered::coarse`]): the body is
    /// refused by it only if it has a finding.
    pub coarse: Option<Refusal>,
}

impl<A: Allocator + Copy> LoweredAsync<A> {
    /// Both suspension analyses size their bitsets from this public flow's local count.
    /// Check it against the actual columns before allocating those bitsets.
    pub(super) fn flow_for_suspension(&self) -> Result<&Flow<A>, Refusal> {
        let malformed = Refusal { form: Form::Malformed, range: self.range };
        let locals = usize::try_from(self.flow.locals).map_err(|cause| {
            Refusal::failure(self.owner, self.range, crate::lower::LowerCause::LocalCount { count: self.flow.locals, cause })
        })?;
        if self.flow.args >= self.flow.locals || self.local_ty.len() != locals || self.local_wrap.len() != locals {
            return Err(malformed);
        }
        Ok(&self.flow)
    }
}

/// The body of async block `block` (an `Expr::AsyncBlock` of `body`) as its own flow.
pub fn lower_async<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    block: ExprId,
    facts: &F,
    alloc: A,
) -> Result<LoweredAsync<A>, Refusal> {
    lower_async_with::<A, F, crate::lower::one_call::Production>(body, ck, block, facts, facts.from_trait(), alloc)
}

/// [`lower_async`] under the call rule `R`.
fn lower_async_with<A: Allocator + Copy, F: Facts, R: crate::lower::one_call::CallRule>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    block: ExprId,
    facts: &F,
    from_trait: Option<ItemKey>,
    alloc: A,
) -> Result<LoweredAsync<A>, Refusal> {
    let range = range_of(body, block);
    let malformed = Refusal { form: Form::Malformed, range };
    let expr = body.exprs.get(block.ix()).ok_or(malformed)?;
    let (inner, closure_params) = if let Expr::AsyncBlock { body: inner, .. } = expr {
        (*inner, None)
    } else if let Expr::Closure { is_async: true, params, body: inner, .. } = expr {
        if R::RELATES {
            return Err(malformed);
        }
        // Async closure witnesses include the call future's parameters as well as its
        // captures so the exact Send/Sync interior only keeps those crossing an await.
        let params = Lower::<F, A, R>::indexed_slice(body.pat_lists, *params).ok_or(malformed)?;
        let row = crate::lower::first_row(ck.closures.column::<0>(), block).ok_or(malformed)?;
        let sig = *ck.closures.column::<2>().get(row).ok_or(malformed)?;
        let tys = ck.types.view();
        let Ok(PNode::FnPtr(l, _)) = tys.node(sig) else { return Err(malformed) };
        let all = tys.list(l).map_err(|cause| {
            Refusal::failure(body.owner, range, crate::lower::LowerCause::ClosureInputs { node: sig, cause })
        })?;
        let Some((&output, inputs)) = all.split_last() else { return Err(malformed) };
        if inputs.len() != params.len() {
            return Err(malformed);
        }
        (*inner, Some((params, inputs, output)))
    } else {
        return Err(malformed);
    };
    // Only expressions evaluated by this block contribute suspension points. Evaluating a
    // closure or nested async block constructs its captures; its body has a flow of its own.
    let mut l: blaze_own::Box<Lower<'_, '_, F, A, R>, A> = Lower::new_nested(body, ck, facts, inner, alloc);
    l.from_trait = from_trait;
    l.async_root = Some(block);
    let mut externals: Vec<(Origin, External), A> = Vec::new_in(alloc);
    l.run_async(block, inner, closure_params, |pair| externals.push(pair))?;
    l.export_universals(&mut externals);
    let flow = l.take_flow(range)?;
    l.verify_copy_unknown(&flow)?;
    let locals = crate::index32(flow.locals);
    let suspends = flow.stmts.iter().filter(|s| matches!(s.kind, StmtKind::Suspend { .. })).count();
    if l.local_ty.len() != locals || l.identity.len() != locals || suspends != l.points.len() {
        return Err(Refusal { form: Form::Malformed, range });
    }
    let mut local_ty = Vec::with_capacity_in(locals, alloc);
    let mut local_wrap = Vec::with_capacity_in(locals, alloc);
    for t in l.local_ty.iter() {
        local_ty.push(t.ty);
        local_wrap.push(t.wrap);
    }
    let point_of = core::mem::replace(&mut l.points, Vec::new_in(alloc));
    let identity = core::mem::replace(&mut l.identity, Vec::new_in(alloc));
    let params = core::mem::replace(&mut l.param_origs, Vec::new_in(alloc));
    Ok(LoweredAsync { owner: body.owner, flow, local_ty, point_of, local_wrap, identity, range, externals, params, coarse: l.coarse.get() })
}

/// An `async fn`'s root block (`body.root`) lowered as [`lower_async`] lowers it, with the
/// linearity check's tables kept (linear.rs `check_linear`): the lowering and its flow.
pub(crate) fn lower_async_linear<'b, 'c, A: Allocator + Copy, F: Facts>(
    body: &'b BodyView<'b>,
    ck: &'c Checked<'c>,
    block: ExprId,
    facts: &'b F,
    alloc: A,
) -> Result<(blaze_own::Box<Lower<'b, 'c, F, A, crate::lower::one_call::Production>, A>, Flow<A>), Refusal> {
    let range = range_of(body, block);
    let Some(&Expr::AsyncBlock { body: inner, .. }) = body.exprs.get(block.ix()) else {
        return Err(Refusal { form: Form::Malformed, range });
    };
    let mut l: blaze_own::Box<Lower<'b, 'c, F, A, crate::lower::one_call::Production>, A> = Lower::new_nested(body, ck, facts, inner, alloc);
    l.lin = Some(crate::lower::linear::Hooks::new_in(alloc));
    l.async_root = Some(block);
    // Linearity needs only the body and its flow, not the exported origins.
    l.run_async(block, inner, None, |_| {})?;
    let flow = l.take_flow(range)?;
    Ok((l, flow))
}

/// An async block's WITNESS (typeck.md "Witness records", W1): what its state stores, region-
/// erased: the captures (arguments `1..=args`, typed by their mode), the locals saved at each
/// suspension (`blaze_flow::saved`) and the awaitees among them. Made by [`lower_async_witness`]
/// under one_call.rs `Erased`, which relates no region, so a block whose regions the borrow
/// check's lowering refuses still has one.
///
/// It gives no `Flow` out, by construction (rule 76): its flow's origins are laid but never
/// related, so a borrow check over it would pass what it must refuse. Only the facts a witness
/// is read for leave it: [`AsyncWitness::interior_parts`], [`AsyncWitness::state_recipe`],
/// [`AsyncWitness::saved`] and the per-local columns.
pub struct AsyncWitness<A: Allocator + Copy> {
    lowered: LoweredAsync<A>,
}

impl<A: Allocator + Copy> AsyncWitness<A> {
    /// Per local, its type in `ck.types` ([`LoweredAsync::local_ty`]).
    pub fn local_ty(&self) -> &[PTy] {
        &self.lowered.local_ty
    }
    /// Per local, the reference the record does not name ([`LoweredAsync::local_wrap`]).
    pub fn local_wrap(&self) -> &[Option<Mutbl>] {
        &self.lowered.local_wrap
    }
    /// Per local, what it stands for ([`LoweredAsync::identity`]).
    pub fn identity(&self) -> &[Identity] {
        &self.lowered.identity
    }
    /// Per suspension, in statement order, its `.await` ([`LoweredAsync::point_of`]).
    pub fn point_of(&self) -> &[ExprId] {
        &self.lowered.point_of
    }
    /// The block's item-relative range.
    pub fn range(&self) -> Range {
        self.lowered.range
    }
    /// The number of locals, the return place and the captures included.
    pub fn locals(&self) -> u32 {
        self.lowered.flow.locals
    }
    /// The number of captures (locals `1..=args`).
    pub fn args(&self) -> u32 {
        self.lowered.flow.args
    }
    /// The locals saved at some suspension: `blaze_flow::saved`, the one rule of what a state
    /// stores. The refusal retains the flow bound in `LowerCause::Saved`.
    pub fn saved(&self, alloc: A) -> Result<blaze_flow::Saved<A>, Refusal> {
        blaze_flow::suspend::saved(&self.lowered.flow, alloc).map_err(|cause| {
            Refusal::failure(self.lowered.owner, self.lowered.range, crate::lower::LowerCause::Saved(cause))
        })
    }
    /// The exact interior's elements ([`interior_parts`] over the witness).
    pub fn interior_parts(&self, ck: &Checked<'_>, block: ExprId, alloc: A) -> Result<Vec<InteriorPart, A>, Refusal> {
        parts_with(&self.lowered, ck, block, false, alloc)
    }
    /// The state recipe (state_recipe.rs over the witness).
    pub fn state_recipe<B: Allocator + Clone>(&self, body: &BodyView<'_>, alloc: B) -> Result<crate::lower::state_recipe::StateRecipe<B>, Refusal> {
        crate::lower::state_recipe::state_recipe(body, &self.lowered, alloc)
    }
    /// The witness's lowering, for the oracle's differential (test_support.rs `witness_differs`)
    /// alone: never outside a test (the type's doc).
    #[cfg(test)]
    pub(crate) fn lowered_for_oracle(&self) -> &LoweredAsync<A> {
        &self.lowered
    }
}

/// The WITNESS of async block `block` (an `Expr::AsyncBlock` of `body`, or an `async fn`'s
/// root block): its body lowered under one_call.rs `Erased`, relating no region and reading no
/// head's regions. What it still refuses is a FORM it does not lower or a type the layout does
/// not know (`InlineAsm`, `UnknownAdt`, `TypeNode`, `Bound`, `Malformed`), each by name; never a
/// region reason (`CallHiddenInput`, `CallOutlivesUnread`, `RegionsUnread`, a `OneRule` count,
/// `ClosureSigUnaligned`). The borrow check keeps [`lower_async`].
pub fn lower_async_witness<A: Allocator + Copy, F: Facts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    block: ExprId,
    facts: &F,
    alloc: A,
) -> Result<AsyncWitness<A>, Refusal> {
    let lowered = lower_async_with::<A, F, crate::lower::one_call::Erased>(body, ck, block, facts, None, alloc)?;
    Ok(AsyncWitness { lowered })
}

/// A planted bug for the tests' controls.
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InteriorPlant {
    None,
    /// Every local but the return place and the arguments is taken as saved: the moved-local
    /// rule (a local moved out before every suspension is not saved) is left out.
    EveryLocal,
}

/// The exact interior: the sorted, deduplicated types of the saved locals
/// (`blaze_flow::suspend::saved`) and of the captures by kind (by value `T`, by reference
/// `&T`/`&mut T`, made in `out`).
///
/// `out` holds `ck.types` as its prefix (a `fork_in` of it, or the table `ck.types` itself
/// extends): every `PTy` of the record is the same type of `out`. A type of the record that
/// `out` does not hold as the record does is refused by name ([`Form::InteriorTable`]). The
/// Reference's rule (typeck's rules/coroutine.rs doc lines 11-12): "Its auto traits (`Send`,
/// `Sync`) are its interior's: its captures and every value live across an `.await`."
pub fn interior<A: Allocator + Copy>(
    lowered: &LoweredAsync<A>,
    ck: &Checked<'_>,
    block: ExprId,
    out: &mut PortableTys<'_>,
    alloc: A,
) -> Result<PTy, Refusal> {
    interior_with(lowered, ck, block, out, false, alloc)
}

#[cfg(test)]
pub(crate) fn interior_planted<A: Allocator + Copy>(
    lowered: &LoweredAsync<A>,
    ck: &Checked<'_>,
    block: ExprId,
    out: &mut PortableTys<'_>,
    plant: InteriorPlant,
    alloc: A,
) -> Result<PTy, Refusal> {
    interior_with(lowered, ck, block, out, plant == InteriorPlant::EveryLocal, alloc)
}

/// One element of an exact interior ([`interior_parts`]): a type of the block's record
/// (`Checked::types`), behind a reference `&m` when `wrap` is `Some(m)` (a capture by reference,
/// or a local the record does not type as itself: [`LoweredAsync::local_wrap`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct InteriorPart {
    pub ty: PTy,
    pub wrap: Option<Mutbl>,
}

/// The exact interior's elements, sorted by (record type, wrap) and deduplicated: the saved
/// locals (`blaze_flow::suspend::saved`, the one rule of what a state stores) and the captures
/// by kind. [`interior`] interns the same elements into a table extending the record's; a caller
/// with a table of its own (front2 opaque_auto.rs) copies each `ty` and makes the wraps there.
/// A local or capture whose type the record does not hold is refused by name
/// ([`Form::Malformed`]).
pub fn interior_parts<A: Allocator + Copy>(lowered: &LoweredAsync<A>, ck: &Checked<'_>, block: ExprId, alloc: A) -> Result<Vec<InteriorPart, A>, Refusal> {
    parts_with(lowered, ck, block, false, alloc)
}

fn parts_with<A: Allocator + Copy>(
    lowered: &LoweredAsync<A>,
    ck: &Checked<'_>,
    block: ExprId,
    every_local: bool,
    alloc: A,
) -> Result<Vec<InteriorPart, A>, Refusal> {
    let range = lowered.range;
    let refuse = |form: Form| Refusal { form, range };
    let flow = lowered.flow_for_suspension()?;
    let saved = blaze_flow::suspend::saved(flow, alloc).map_err(|cause| {
        Refusal::failure(lowered.owner, range, crate::lower::LowerCause::Saved(cause))
    })?;
    let record = ck.types.view();
    let mut parts: Vec<InteriorPart, A> = Vec::new_in(alloc);
    // run_async lays the Places captures as arguments with exactly the wrap
    // dictated by their mode. The unpolled state holds every one of them.
    for l in 1..flow.locals {
        if l > flow.args && !every_local && !saved.is_saved(Local(l)) {
            continue;
        }
        let ty = lowered.local_ty[crate::index32(l)];
        record.get(ty).ok_or(refuse(Form::Malformed))?;
        parts.push(InteriorPart { ty, wrap: lowered.local_wrap[crate::index32(l)] });
    }
    // While the layout still moves whole bindings beside places, include every
    // by-value binding of this owner. An exact whole place duplicates
    // the same (ty, None) above, so dedup handles it without a per-binding place scan.
    if !<blaze_typeck::ActiveEnv as blaze_typeck::EnvRule>::PLACES && !ck.capture_places_of(block).is_empty() {
        for f in crate::lower::grain::whole_fields(ck, block) {
            if f.how == CaptureKind::ByValue {
                let ty = *ck.local_ty.get(f.base.ix()).ok_or(refuse(Form::Malformed))?;
                record.get(ty).ok_or(refuse(Form::Malformed))?;
                parts.push(InteriorPart { ty, wrap: None });
            }
        }
    }
    parts.sort_unstable();
    parts.dedup();
    Ok(parts)
}

fn interior_with<A: Allocator + Copy>(
    lowered: &LoweredAsync<A>,
    ck: &Checked<'_>,
    block: ExprId,
    out: &mut PortableTys<'_>,
    every_local: bool,
    alloc: A,
) -> Result<PTy, Refusal> {
    let range = lowered.range;
    let refuse = |form: Form| Refusal { form, range };
    let parts = parts_with(lowered, ck, block, every_local, alloc)?;
    let record = ck.types.view();
    if out.view().len() < record.len() {
        return Err(refuse(Form::InteriorTable));
    }
    // Equal root nodes can point at different children (including different list
    // contents at the same offset). Validate only the reachable DAG, once, before
    // interning any wrappers that could occupy a missing child index.
    let target = out.view();
    let mut todo: ScratchVec<PTy, A> = ScratchVec::new_in(alloc);
    todo.extend(parts.iter().map(|p| p.ty));
    let mut seen = blaze_own::BTreeSet::new_in(alloc);
    let mut children: ScratchVec<PTy, A> = ScratchVec::new_in(alloc);
    while let Some(ty) = todo.pop() {
        if !seen.insert(ty) {
            continue;
        }
        let node = record.node(ty).map_err(|cause| {
            Refusal::failure(lowered.owner, range, crate::lower::LowerCause::InteriorNode { node: ty, cause })
        })?;
        if target.get(ty) != Some(&node) {
            return Err(refuse(Form::InteriorTable));
        }
        let start = todo.len();
        record.children_of(node, &mut todo).map_err(|cause| {
            Refusal::failure(lowered.owner, range, crate::lower::LowerCause::RecordChildren { node: ty, cause })
        })?;
        children.clear();
        target.children_of(node, &mut children).map_err(|cause| {
            Refusal::failure(lowered.owner, range, crate::lower::LowerCause::TargetChildren { node: ty, cause })
        })?;
        if todo.get(start..) != Some(children.as_slice()) {
            return Err(refuse(Form::InteriorTable));
        }
    }
    let mut tys: ScratchVec<PTy, A> = ScratchVec::with_capacity_in(parts.len(), alloc);
    for p in parts.iter() {
        let t = match p.wrap {
            Some(m) => out.intern(PNode::Ref(m, p.ty)).map_err(|cause| {
                Refusal::failure(lowered.owner, range, crate::lower::LowerCause::InteriorRef { node: p.ty, cause })
            })?,
            None => p.ty,
        };
        tys.push(t);
    }
    tys.sort_unstable();
    tys.dedup();
    let list = out.intern_list(&tys).map_err(|cause| {
        Refusal::failure(lowered.owner, range, crate::lower::LowerCause::InteriorList(cause))
    })?;
    out.intern(PNode::Tuple(list)).map_err(|cause| {
        Refusal::failure(lowered.owner, range, crate::lower::LowerCause::InteriorTuple(cause))
    })
}

impl<F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'_, '_, F, A, R> {
    /// Expose enclosing lifetimes and type parameters mentioned by a nested flow.
    pub(super) fn export_universals(&self, externals: &mut Vec<(Origin, External), A>) {
        for &(r, o) in self.uni.iter() {
            match r {
                Region::Static => externals.push((o, External::Static)),
                Region::Param(i) => externals.push((o, External::OwnerParam(i))),
                Region::Late { .. } => {}
            }
        }
        for p in self.param_origs.iter() {
            externals.push((p.origin, External::Param(p.param)));
        }
    }

    /// The walk of an async block's body `inner`: as `run`, with the block's captures as the
    /// arguments and its output as the return place. `emit` receives what each capture's
    /// and the output's placeholder stands for in the block's maker ([`LoweredAsync::externals`]).
    fn run_async(
        &mut self,
        block: ExprId,
        inner: ExprId,
        closure_params: Option<(&[PatId], &[PTy], PTy)>,
        mut emit: impl FnMut((Origin, External)),
    ) -> Result<(), Refusal> {
        let ck = self.ck;
        // The block's captures, in environment-field order: argument `1 + k` is field `k`.
        self.env_now.clear();
        self.captures_index.clear();
        self.field_places.clear();
        for f in crate::lower::grain::capture_fields(ck, block) {
            self.env_now.push(f);
        }
        let is_async_fn_root = block == self.body.root && self.body.coroutine.is_some();
        let Ok(nu) = u32::try_from(self.env_now.len()) else { return self.refuse(Form::Bound, block) };
        let Some(locals) = nu.checked_add(1) else { return self.refuse(Form::Bound, block) };
        self.b = FlowBuilder::new_in(locals, nu, self.alloc);
        self.nargs = nu;
        self.start_body();
        // The next position of the future value (`External::Capture`): a capture by reference
        // is its reference then its captured place's type's positions, one by value its type's,
        // the order `Lower::npos` of `PNode::Future` counts and `closure_value` lays them in. An
        // async block is polled through `Pin<&mut Self>` and owns its captures, so no capture
        // is reached through a per-call environment reference (closure.rs `External::Env`).
        for k in 0..self.env_now.len() {
            let f = self.env_now[k];
            let kind = f.how;
            let Ok(field) = u32::try_from(k) else { return self.refuse(Form::Bound, block) };
            let l = Local(1 + field); // field < nu and nu + 1 fits.
            let first = self.origs.len();
            // Polling owns the environment just like an FnOnce call.
            let through = Self::field_through(kind, ClosureKind::FnOnce).0;
            self.bind_upvar(block, field, f, through)?;
            // Captures are the first locals laid, so their position is the origin row.
            for o in first..self.origs.len() {
                let Ok(slot) = u32::try_from(o) else { return self.refuse(Form::Bound, block) };
                emit((self.origs[o], External::Capture(slot)));
            }
            self.vars.push(l);
        }
        // The return place is the block output, with one placeholder per position.
        let out = if let Some((_, _, output)) = closure_params {
            if let PNode::Future(_, out, _) = self.node(output, block)? { out } else { output }
        } else {
            let PNode::Future(fe, out, _) = self.node(self.expr_ty(block)?, block)? else {
                return self.refuse(Form::TypeNode, block);
            };
            if fe != block {
                return self.refuse(Form::TypeNode, block);
            }
            out
        };
        let upvar_origins = self.origs.len();
        self.new_local_with(TyD::of(out), true, Some(Local(0)), block)?;
        let all = self.origs.len();
        // Slot-grain futures carry output slots after captures. The maker proves the
        // body's actual requirements instead of assuming every capture outlives every
        // output. An async fn root uses its written signature in either grain.
        let owner_slots = !is_async_fn_root && <R::Grain as crate::lower::grain::Grain>::SLOTS;
        for (k, o) in (upvar_origins..all).enumerate() {
            let Ok(slot) = u32::try_from(k) else { return self.refuse(Form::Bound, block) };
            let external = if owner_slots { External::SigOwner(slot) } else { External::Sig };
            emit((self.origs[o], external));
        }
        if is_async_fn_root {
            self.async_fn_root(block)?;
        } else if R::RELATES && !owner_slots {
            // Only the erased witness uses positions. It consumes no region facts.
            // A checking rule must carry output slots for the maker to prove.
            return self.refuse(Form::SigUnaligned, block);
        }
        // Async closure parameters: allocated as locals past `flow.args` so `blaze_flow::saved`
        // tracks whether each parameter crosses a suspension and `parts_with` includes saved
        // parameters in the call future's exact interior while dropping ones freed before `.await`.
        if let Some((params, inputs, _)) = closure_params {
            for (i, &p) in params.iter().enumerate() {
                let Some(&inp) = inputs.get(i) else {
                    return self.refuse_pat(Form::Malformed, p);
                };
                let ty = TyD::of(inp);
                let l = self.new_local_with(ty, true, None, block)?;
                self.b.stmt(StmtKind::StorageLive(l), self.span(block));
                let pl = self.place_of(l);
                self.b.assign(pl, Operand::Const, self.span(block));
                self.vars.push(l);
                if matches!(self.body.pats.get(p.ix()), Some(blaze_typeck::Pat::Bind { ann, sub: None, .. }) if ann.by_ref.is_none()) {
                    if !self.set_pat_local(p, l.0) {
                        return self.refuse_pat(Form::Malformed, p);
                    }
                    self.name_local(l, Identity::Binding(p));
                } else {
                    self.bind_pattern(p, crate::lower::Val { at: At::Place(pl), ty })?;
                }
            }
        }
        self.tasks.push(Task::RootEnd(inner));
        self.tasks.push(Task::Eval(inner, false));
        self.drain_tasks(block)
    }

    /// The place and type an `Expr::Local` of captured pattern `p` reads in an async block's
    /// body when the block captures it by reference: `*arg`.
    pub(crate) fn upvar_place(&self, p: PatId) -> Option<(Place, TyD)> {
        self.upvar_places.get(&p).copied()
    }

    fn cancel_local(&self, run: Run, i: usize) -> Local {
        match run {
            Run::Variables(_) => self.vars[i],
            Run::Extensions(d) => self.var_tails[d][i],
            Run::Temporaries(_) => self.temps.local(i),
        }
    }

    /// Visit nonempty runs outside in. A different continuation invalidates
    /// the entire run, even when its own locals stayed put. Within a run
    /// keep only whole blocks below the first changed or removed entry.
    fn cancel_run(&mut self, slot: &mut usize, run: Run, end: usize, outer: Block) -> Block {
        let (start, unchanged) = match run {
            Run::Variables(start) => (start, self.cancel.vars_prefix),
            Run::Extensions(d) => (0, if d < self.cancel.tails_depth { end } else { 0 }),
            Run::Temporaries(start) => (start, self.temps.cancel_prefix),
        };
        if start >= end {
            return outer;
        }
        if *slot == self.cancel.runs.len() {
            self.cancel.runs.push(CancelRun { run, outer, checkpoints: ScratchVec::new_in(self.alloc) });
        }
        let saved = &mut self.cancel.runs[*slot];
        *slot += 1;
        if saved.run != run || saved.outer != outer {
            saved.checkpoints.clear();
            saved.run = run;
            saved.outer = outer;
        }
        let valid = unchanged.min(end);
        while saved.checkpoints.last().map_or(false, |&(n, _)| n > valid) {
            saved.checkpoints.pop();
        }
        let (from, tail) = saved.checkpoints.last().copied().unwrap_or((start, outer));
        if from == end {
            return tail;
        }
        let entry = self.b.block();
        saved.checkpoints.push((end, entry));
        self.cancel.pending.push(Delta { run, range: from..end, entry, tail });
        entry
    }

    /// A suspension owns its entry and any cleanup expressions, which can
    /// themselves suspend. After the last defer, share the exact drop suffix.
    /// Leave Drop and StorageDead as ordinary flow statements: initialization
    /// and liveness still flow over the incoming edges from each suspension.
    pub(super) fn cancel_drops(&mut self, cancel: Block, e: ExprId) -> Result<(), Refusal> {
        self.b.start(cancel);
        let depth = self.scope_marks.len();
        if self.scope_temps.len() != depth || self.var_tails.len() != depth {
            return self.refuse(Form::Malformed, e);
        }
        let (scopes, temps) = match self.defer_scopes.first().copied() {
            Some((n, _)) => {
                let d = crate::index32(n);
                if d == 0 || d > depth {
                    return self.refuse(Form::Malformed, e);
                }
                let t = self.scope_temp_mark(d - 1).min(self.temps.len());
                self.unwind_defers(n, t, e, super::UnwindEnd::Cancel)?;
                (d, t)
            }
            None => (depth, self.temps.len()),
        };
        let span = self.span(e);
        let end = self.cancel.end.unwrap_or_else(|| self.b.block());
        let mut slot = 0;
        let mut next = end;
        let mut start = 0;
        for d in 0..scopes {
            let tm = self.scope_temp_mark(d).min(temps);
            next = self.cancel_run(&mut slot, Run::Temporaries(start), tm, next);
            start = tm;
            let vm = self.scope_marks[d];
            let vend = self.scope_marks.get(d + 1).copied().unwrap_or(self.vars.len());
            if vm > vend || vend > self.vars.len() {
                return self.refuse(Form::Malformed, e);
            }
            next = self.cancel_run(&mut slot, Run::Variables(vm), vend, next);
            if d + 1 < depth {
                next = self.cancel_run(&mut slot, Run::Extensions(d + 1), self.var_tails[d + 1].len(), next);
            }
        }
        next = self.cancel_run(&mut slot, Run::Temporaries(start), temps, next);
        self.cancel.runs.truncate(slot);
        self.cancel.vars_prefix = self.vars.len();
        self.cancel.tails_depth = depth;
        self.temps.cancel_prefix = temps;
        self.b.goto(next, span);
        // Emit the delta inside out so any refusal still names the first
        // failing drop in execution order. Shared statements keep the span
        // of their first suspension; each incoming goto has its own span.
        while let Some(Delta { run, range, entry, tail }) = self.cancel.pending.pop() {
            self.b.start(entry);
            for i in range.rev() {
                let local = self.cancel_local(run, i);
                self.drop_local(local, e)?;
            }
            self.b.goto(tail, span);
        }
        if self.cancel.end.is_none() {
            self.b.start(end);
            let ret = self.place_of(Local(0));
            self.b.assign(ret, Operand::Const, span);
            self.b.ret(span);
            self.cancel.end = Some(end);
        }
        Ok(())
    }

    /// `.await` at `e`, its operand's value on the stack (the module doc's lowering).
    pub(crate) fn await_done(&mut self, e: ExprId) -> Result<(), Refusal> {
        let v = self.pop(e)?;
        if self.awaiting.last().map_or(false, |&(_, a)| a == e) {
            self.awaiting.pop();
        }
        // The awaited value's own positions, when the operand is a call related through its
        // written return type (await_call.rs `awaited_shadow`); else why not.
        let shadow = match (self.awaited.last().copied(), v.at) {
            (Some((p, w)), At::Place(q)) if p == q => {
                self.awaited.pop();
                w
            }
            (None | Some(_), At::Const | At::Place(_)) => Err((AwaitUnrelated::NotACall, None)),
        };
        if self.async_root.is_none() {
            return self.refuse(Form::Await, e);
        }
        if self.callee_of(e).is_none() {
            return self.refuse(Form::Malformed, e);
        }
        if v.ty.wrap.is_some() {
            return self.refuse(Form::AwaitOperand, e);
        }
        // The future `tmp` holds across the suspension, `<T as IntoFuture>::IntoFuture`, as the
        // type checker decided it at this `.await` (module doc): read, never solved here.
        let Some(held) = self.ck.awaited_of(e) else {
            return self.refuse(Form::AwaitOperand, e);
        };
        let span = self.span(e);
        let ft = TyD::of(held);
        // Step 1: `fut = into_future(op)`.
        let fut = self.temp(ft, e)?;
        self.name_local(fut, Identity::Temp(e, Role::Awaitee));
        let fp = self.place_of(fut);
        // The awaited value's positions live while the future does: to the poll.
        if let Ok(w) = shadow {
            let Some(&(start, len)) = self.local_origs.get(crate::index32(w.0)) else { return self.refuse(Form::Malformed, e) };
            let Some(origins) = Self::indexed_slice(&self.origs, List { start, len }) else { return self.refuse(Form::Malformed, e) };
            for &o in origins {
                self.b.mentions(fut.0, o);
            }
        }
        let a = self.operand(v, e)?;
        self.b.call(&[a], fp, span);
        if held == v.ty.ty {
            // The blanket impl's identity (module doc): position by position.
            if let At::Place(p) = v.at {
                self.relate(p, fp, ft, e)?;
            }
        } else {
            // The selected impl's `into_future(self) -> Self::IntoFuture`, by its head.
            self.relate_into_future(v, fp, ft, e)?;
        }
        let (head, ready, pending, cancel) = (self.b.block(), self.b.block(), self.b.block(), self.b.block());
        self.b.goto(head, span);
        // Steps 3 and 4: pin, poll.
        self.b.start(head);
        let pin = self.new_local_with(TyD { wrap: Some(Mutbl::Mut), ty: held }, false, None, e)?;
        self.name_local(pin, Identity::Temp(e, Role::Pin));
        self.b.stmt(StmtKind::StorageLive(pin), span);
        self.borrow(fp, ft, BorrowKind::Mut, pin, e)?;
        let out = TyD::of(self.expr_ty(e)?);
        let r = self.new_local_with(out, false, None, e)?;
        self.name_local(r, Identity::Temp(e, Role::Result));
        self.b.stmt(StmtKind::StorageLive(r), span);
        let rp = self.place_of(r);
        let pp = self.place_of(pin);
        self.b.call(&[Operand::Move(pp)], rp, span);
        // The result is `Future::Output`. Of an `async fn`'s call it is the written return
        // type at the call's instantiation, made at the call (`awaited_shadow`): related from
        // those positions, never from the future's, which hold every borrow it captured.
        match shadow {
            Ok(w) => {
                let wp = self.place_of(w);
                self.relate(wp, rp, out, e)?;
            }
            Err(why) => self.await_unrelated(why, held, v.ty.ty, fp, rp, e)?,
        }
        self.b.stmt(StmtKind::StorageDead(pin), span);
        self.b.switch(rp, &[ready, pending], span);
        // Step 5: Pending suspends; polled again, back to the head.
        self.b.start(pending);
        self.b.stmt(StmtKind::StorageDead(r), span);
        self.b.suspend(head, cancel);
        self.points.push(e);
        // Dropped while parked here: what a `return` here drops, `fut` first.
        self.cancel_drops(cancel, e)?;
        // Step 6: Ready; the future is done with, `r` is the await's value.
        self.b.start(ready);
        if self.temps.pop() != Some(fut) {
            return self.refuse(Form::Malformed, e);
        }
        self.drop_local(fut, e)?;
        if out.wrap.is_none() && matches!(self.node(out.ty, e)?, PNode::Never) {
            self.b.stmt(StmtKind::StorageDead(r), span);
            self.b.stmt(StmtKind::Unreachable, span);
            self.fresh();
            self.vals.push(crate::lower::Val { at: At::Const, ty: out });
        } else {
            self.temps.push(r);
            self.push_place(rp, out);
        }
        Ok(())
    }

    /// The poll's result `rp` of the `.await` at `e`, whose value no written return type
    /// relates (`why`, with the awaited call's head when it has one). `held` is the future's
    /// type; `operand` is the operand's type; `fp` is the future.
    ///
    /// - An async block of this body awaited as its own future (`PNode::Future`, the identity
    ///   `IntoFuture`): its value is related to the future's trailing output slots.
    /// - A value with no position: nothing to relate.
    /// - Anything else is made equal to the future's positions, a STRICTER relation than
    ///   Rust's (every lifetime of the `Output` is one of the future type's or `'static`, E0207
    ///   and "Capturing"), noted as [`Form::AwaitValueUnrelated`] ([`crate::lower::Lowered::coarse`]):
    ///   a body clean under it stands checked; one with a finding is refused by that name, its
    ///   findings dropped. An opaque future is one position holding every capture, so the value
    ///   took the arguments' borrows (tempo tip20_channel_reserve.rs:229, 1,386 rows at one site
    ///   in c2350wave75): such an artifact is now that refusal, never a finding (rule 3).
    ///
    /// The witness lowering (one_call.rs `Erased`) needs no relation.
    fn await_unrelated(&mut self, why: (AwaitUnrelated, Option<ItemKey>), held: PTy, operand: PTy, fp: Place, rp: Place, e: ExprId) -> Result<(), Refusal> {
        if !R::RELATES {
            return Ok(());
        }
        if let (true, PNode::Future(_, out_ty, _)) = (held == operand, self.node(held, e)?) {
            let (fi, ri) = (self.info(fp), self.info(rp));
            if <R::Grain as crate::lower::grain::Grain>::SLOTS && fi.exact && ri.exact && ri.len <= fi.len {
                let nout = ri.len;
                let Some(out_start) = fi.start.checked_add(fi.len - nout) else { return self.refuse(Form::Bound, e) };
                // A zero-width result must also agree with the declared output.
                // Otherwise the await would silently drop all output constraints.
                if nout == 0 {
                    return if self.npos(out_ty, e)? == 0 { Ok(()) } else { self.refuse(Form::Malformed, e) };
                }
                return self.with_variances(TyD::of(out_ty), e, |this, vs| {
                    if vs.len() != crate::index32(nout) {
                        return this.refuse(Form::Malformed, e);
                    }
                    this.relate_by(out_start, ri.start, vs, e)
                });
            }
            return self.refuse(Form::SigUnaligned, e);
        }
        if self.info(rp).len == 0 {
            return Ok(());
        }
        let (why, callee) = why;
        let why = if held != operand { AwaitUnrelated::NotIdentity } else { why };
        self.coarse_step(Form::AwaitValueUnrelated { why, callee }, e);
        self.unify(&[fp, rp]);
        Ok(())
    }
}

impl<'b, F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'b, '_, F, A, R> {
    /// The root block of an `async fn`, its captures (arguments `1..`) and return place
    /// (its value) laid: the Reference, "Async functions": `async fn f(x: &u8) -> T` is "roughly
    /// equivalent to" `fn f<'a>(x: &'a u8) -> impl Future<Output = T> + 'a`, its body an `async
    /// move` block that captures the parameters and whose value is the future's `Output`. So the
    /// body's value must be a `T` as written, its regions the signature's (RFC 2394), exactly as
    /// a fn body's returned value is (`Lower::signature`): each capture's positions are made
    /// equal to its parameter's regions, the value's to the written return type's
    /// (`BodyOut::Async`), and what is known among them is the signature's (its declared bounds,
    /// `'static`, the implied bounds of its types). An async block's own rule, every capture
    /// outliving the output, is not this: it let `async fn f(x: &u8) -> &'static u8 { x }`
    /// through. A capture that is not a whole parameter by value, or a signature not read, is
    /// refused by name. A missing signature is immaterial only when neither the
    /// captures nor the output have positions.
    fn async_fn_root(&mut self, block: ExprId) -> Result<(), Refusal> {
        // The witness lowering (one_call.rs `Erased`) reads no signature: nothing below is
        // anything but regions.
        if !R::RELATES {
            return Ok(());
        }
        let body = self.body;
        let facts: &'b F = self.facts;
        // The return place and one argument per capture must have both rows.
        if self.local_origs.len() <= self.env_now.len() || self.local_ty.len() <= self.env_now.len() {
            return self.refuse(Form::Malformed, block);
        }
        let (out_start, out_n) = self.local_origs[0];
        let sig = match facts.sig(body.owner) {
            Ok(sig) => sig,
            Err(_) if self.origs.is_empty() => return Ok(()),
            Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, block),
        };
        // The written return type's column (D148: the head's `written_output`), laid as the
        // flow's positions of its own type: a position the flow gives an opaque type or a
        // projection, or a count that differs, is refused by name, never read as another's.
        let Some(written_col) = sig.regions().written_output else {
            return self.refuse(Form::AsyncOutputUnread, block);
        };
        let BodyOut::Async(_) = sig.body() else {
            return self.refuse(Form::SigUnaligned, block);
        };
        if !sig.well_formed() || crate::index32(sig.inputs()) != body.params.len() {
            return self.refuse(Form::SigUnaligned, block);
        }
        // Mirror `Lower::signature`: load the signature's and impl header's RFC 1214 implied
        // bounds so `&'0 Lock<T>` records `T: '0` and per-parameter outlives checks stay certain.
        self.load_implied_bounds();
        let mut laid: ScratchVec<Option<Region>, A> = ScratchVec::new_in(self.alloc);
        // The written return type's column over the block's value's own type (`lay_over`); a
        // hidden position is a placeholder of its own below.
        let mut written: ScratchVec<Option<Region>, A> = ScratchVec::new_in(self.alloc);
        let out_ty = self.local_ty[0].ty;
        if !self.lay_over(written_col.ty(), out_ty, written_col.as_slice(), &mut written, block)? {
            return self.refuse(Form::SigUnaligned, block);
        }
        if written.len() != crate::index32(out_n) {
            return self.refuse(Form::SigPositionsUnaligned { positions: crate::index32(out_n), regions: written.len(), site: crate::lower::SigSite::AsyncOutput }, block);
        }
        // Each capture: its parameter's regions, position by position (input `i`'s child of
        // the column, laid over the declared input type).
        // Parameters usually occur in pattern order. Index reordered lists once, retaining
        // the first occurrence if a pattern is repeated.
        let ordered = body.params.windows(2).all(|w| w[0] <= w[1]);
        let mut index: blaze_own::BTreeMap<PatId, usize, A> = blaze_own::BTreeMap::new_in(self.alloc);
        if !ordered {
            for (i, &p) in body.params.iter().enumerate().rev() {
                index.insert(p, i);
            }
        }
        for k in 0..self.env_now.len() {
            let f = self.env_now[k];
            let p = f.base;
            // Each field occupies argument k + 1. Skipping a projected field would
            // bind the next parameter's regions to the wrong argument.
            if !f.is_whole() || f.how != CaptureKind::ByValue {
                return self.refuse_pat(Form::AsyncFnCapture, p);
            }
            let input_index = if ordered { crate::lower::first_row(body.params, p) } else { index.get(&p).copied() };
            let Some(i) = input_index else { return self.refuse_pat(Form::AsyncFnCapture, p) };
            let (start, n) = self.local_origs[1 + k];
            let Ok(i) = u32::try_from(i) else { return self.refuse(Form::Bound, block) };
            let Some(slots) = sig.input(i) else {
                return self.refuse(Form::SigUnaligned, block);
            };
            let declared = self.sig_declared(sig, i, block)?;
            // Laid over the capture's own type in this flow (`lay_over`: a declared projection
            // the body normalized is hidden positions, not a count that differs).
            let capture_ty = self.local_ty[1 + k].ty;
            let input = Some(i);
            if !self.lay_over(declared, capture_ty, slots, &mut laid, block)? {
                return self.refuse(Form::SigPositionsUnaligned { positions: crate::index32(n), regions: slots.len(), site: crate::lower::SigSite::Unlaid { input } }, block);
            }
            if laid.len() != crate::index32(n) {
                return self.refuse(Form::SigPositionsUnaligned { positions: crate::index32(n), regions: laid.len(), site: crate::lower::SigSite::Count { input } }, block);
            }
            self.bind_async_regions(start, &laid, false, block)?;
        }
        self.bind_async_regions(out_start, &written, true, block)?;
        // The implied bounds of the captures' and the value's types (`&'a T`: `T: 'a`).
        let mut ranges: ScratchVec<(u32, u32), A> = ScratchVec::new_in(self.alloc);
        for l in 0..=self.env_now.len() {
            let (start, len) = self.local_origs[l];
            let t = self.local_ty[l];
            self.sig_param_bounds(t, start, block)?;
            self.ref_ranges(t, block, &mut ranges)?;
            self.signature_record_ref_ranges(start, len, &mut ranges, |_| false, block)?;
        }
        // The declared bounds (`'a: 'b` and concrete structural `T: 'r` components).
        self.load_declared_bounds(sig, block)
    }

    /// Lay each signature region over a slot of a capture or the return place.
    /// A hidden position gets a placeholder of its own, as in `Lower::signature`.
    fn bind_async_regions(&mut self, start: u32, laid: &[Option<Region>], output: bool, block: ExprId) -> Result<(), Refusal> {
        let origins = self.origin_range(start, laid.len(), block)?;
        // As in signature(), a higher-ranked result is universally quantified.
        // Its bound lifetimes must not share an input's existential with the same index.
        let mut late = blaze_own::BTreeMap::new_in(self.alloc);
        for (j, &r) in origins.zip(laid.iter()) {
            let u = match r {
                Some(r @ Region::Late { .. }) if output && self.facts.fn_binders() => {
                    if let Some(&o) = late.get(&r) {
                        o
                    } else {
                        let o = self.hidden_placeholder();
                        late.insert(r, o);
                        o
                    }
                }
                Some(r) => self.universal(r),
                None => self.hidden_placeholder(),
            };
            let Some(&o) = self.origs.get(j) else { return self.refuse(Form::Malformed, block) };
            self.b.known(o, u);
            self.b.known(u, o);
        }
        Ok(())
    }
}
