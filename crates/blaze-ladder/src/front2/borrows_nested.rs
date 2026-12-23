//! The flows of one body for the move and borrow check (front2 borrows.rs `borrows_of`): the
//! body's own, then each closure's and each async block's body as a flow of its own
//! (blaze-borrow `lower_closure`, `lower_async`), so a body holding either is checked whole
//! instead of refused (`Form::Closure`, `Form::AsyncBlock`); an `async fn`'s own body is
//! lowered with its suspensions (`lower_async_fn`) instead of refused (`Form::Coroutine`).
//!
//! The Reference, "Closure expressions" and "Capture modes": a closure's captures are borrowed
//! or moved where the closure is made (the owner's flow: each capture a loan or a move at the
//! closure expression, held in the closure value, so live as long as it is), and its body runs
//! with them as its environment (the closure's flow: the captures as arguments of their modes).
//! "Async blocks": "Async blocks capture variables from their environment using the same
//! capture modes as closures"; "Await expressions": the block is suspended at each `.await`
//! and resumed there, so a loan held across one is live through the suspension.
//!
//! The owner's flow is asked with [`NestedFacts`], which says each closure's and async block's
//! body IS checked: true only because `borrows_of` lowers and checks every one of them, in
//! expression order ([`next_nested`]); a refusal of any is the body's refusal. A nested body's
//! outlives result is a relation its owner must prove: between two positions of the closure's
//! or the future's VALUE (or `'static`) it is a requirement the owner's flow emits at the
//! expression ([`Requirements`], closures and async blocks alike); any other is filed as a
//! refusal by name, never as a finding.
//!
//! An inline `const { .. }` block's body is a flow of its own too ([`FlowOf::ConstBlock`],
//! blaze-borrow const_block.rs `lower_const_block`), checked after the owner's in
//! expression order ([`next_nested`]): an anonymous constant names none of the owner's
//! locals and its result is laid `'static` in its own flow, so it puts no requirement on the
//! owner, which takes its value as a constant ([`NestedFacts`] says each such body is checked).
//! Its outlives results are its own findings, as an item initializer's are
//! ([`FlowOf::is_nested`] is `false`).

use blaze_borrow::lower::{
    ClosureFlow, Refusal, lower, lower_async, lower_async_fn, lower_closure_as_fn_once, lower_closure_external, lower_const_block,
};
use blaze_flow::{Flow, Origin};
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use blaze_typeck as tc;
use blaze_typeck::borrow_air::{AdtFacts, CallBounds, CalleeFacts, External, Facts, FieldRegion, Need, ParamOrigin, Requirement, Shape};

use super::borrows::{BorrowLangs, ReadBy};
use crate::guarded::{Covariant, guard};

/// Which flow of a body: its own, or the body of one of its closures or async blocks (by the
/// expression that makes it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlowOf {
    Owner,
    Closure(tc::ExprId),
    AsyncBlock(tc::ExprId),
    /// An inline `const { .. }` block's body (module doc): not nested in the requirement sense.
    ConstBlock(tc::ExprId),
}

impl FlowOf {
    /// Whether an outlives result of this flow is the owner's to prove (a nested body's). The
    /// root block of an `async fn` (`view.root` of a body with a coroutine) is not: its
    /// placeholders are the fn's signature's (blaze-borrow coroutine.rs `async_fn_root`),
    /// so its outlives result is the fn's own finding, as a fn body's is.
    pub fn is_nested(self, view: &tc::BodyView<'_>) -> bool {
        match self {
            FlowOf::Owner | FlowOf::ConstBlock(_) => false,
            FlowOf::AsyncBlock(e) if view.coroutine.is_some() && e == view.root => false,
            FlowOf::Closure(_) | FlowOf::AsyncBlock(_) => true,
        }
    }
}

/// The body's facts, saying that closure and async block bodies are checked on their own
/// (module doc: only `borrows_of`, which checks each, asks with these).
pub struct NestedFacts<'f, 'a> {
    facts: ReadBy<'f, 'a>,
    /// Each closure's requirements, from its own flow checked first ([`Requirements`]): two
    /// columns sorted by (closure, requirement), `needs[i]` closure `closures[i]`'s.
    closures: &'f [tc::ExprId],
    needs: &'f [Requirement],
}

impl<'f, 'a> NestedFacts<'f, 'a> {
    /// No closure's requirements known: what a caller that checks no closure first asks with.
    pub fn new(facts: ReadBy<'f, 'a>) -> NestedFacts<'f, 'a> {
        NestedFacts { facts, closures: &[], needs: &[] }
    }

    /// With the requirements of every closure checked so far.
    pub fn with_requirements(facts: ReadBy<'f, 'a>, requirements: &'f Requirements<'_>) -> NestedFacts<'f, 'a> {
        NestedFacts { facts, closures: &requirements.closures, needs: &requirements.needs }
    }
}

/// The closure requirements of one body (the NLL RFC, "Closures": the closure's creator must
/// prove the relations among the closure's external regions its body needs; an async block's
/// the same, keyed by the block's expression): each closure's and nested async block's flow is
/// checked BEFORE the flow that makes it (innermost first: [`nested_inner_first`]),
/// and each of its outlives results between two positions of the closure VALUE (or `'static`)
/// is mapped through blaze-borrow `requirement` into this table, which the making flow's
/// lowering emits at the closure expression (`Facts::closure_requirements`). A result that maps
/// to none (the environment's reference, the closure's signature) stays `NestedOutlives`.
pub struct Requirements<'a> {
    closures: Covariant<'a, Vec<tc::ExprId>>,
    needs: Covariant<'a, Vec<Requirement>>,
}

impl<'a> Requirements<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Requirements<'a> {
        Requirements {
            closures: Covariant::new(Vec::new(), alloc),
            needs: Covariant::new(Vec::new(), alloc),
        }
    }

    /// Files closure `closure`'s requirement `r` (each once, the columns kept sorted).
    pub fn add(&mut self, closure: tc::ExprId, r: Requirement) {
        let (lo, hi) = run_of(&self.closures, closure);
        let Some(run) = self.needs.as_slice().get(lo..hi) else { return };
        let at = match run.binary_search(&r) {
            Ok(_) => return,
            Err(i) => lo + i,
        };
        with alloc = self.closures.get().1 {
            self.closures.insert_shift(at, closure);
            self.needs.insert_shift(at, r);
        }
    }

    /// Closure `closure`'s requirements, in order.
    pub fn of(&self, closure: tc::ExprId) -> &[Requirement] {
        let (lo, hi) = run_of(&self.closures, closure);
        self.needs.as_slice().get(lo..hi).unwrap_or(&[])
    }
}

/// Where closure `closure`'s rows are in a sorted column of closures.
fn run_of(closures: &[tc::ExprId], closure: tc::ExprId) -> (usize, usize) {
    (closures.partition_point(|&e| e < closure), closures.partition_point(|&e| e <= closure))
}

/// Every nested flow of the body whose outlives results are its maker's to prove: each closure
/// (an actual `async ||` is refused by `lower_closure_external`) and each async block but an
/// `async fn`'s root ([`FlowOf::is_nested`]), innermost first: by strict range containment,
/// then by range length and expression. What [`Requirements`] is filled in the order of, so
/// every maker is lowered with the requirements of what it makes (lane B14: async blocks in the
/// one mechanism of closures, rule 30; a closure inside an async block, or an async block inside
/// a closure, either way).
pub fn nested_inner_first<'a>(view: &tc::BodyView<'_>, alloc: Alloc<'a>) -> Covariant<'a, Vec<FlowOf>> {
    // Span length is normally enough, but macro expansion can give two nested expressions
    // overlapping ranges.  The owner must still be lowered after every body it contains, so
    // order by strict containment depth first and use length only as the stable tie-breaker.
    let mut out = guard(Vec::new(), alloc);
    for (i, x) in (0u32..=u32::MAX).zip(view.exprs.iter()) {
        let e = tc::ExprId(i);
        if matches!(x, tc::Expr::Closure { .. })
            || (matches!(x, tc::Expr::AsyncBlock { .. }) && FlowOf::AsyncBlock(e).is_nested(view))
        {
            let range = view.expr_ranges.get(e.ix()).copied().unwrap_or_default();
            with alloc = alloc {
                out.0.push((range.start, range.end, range.end.saturating_sub(range.start), e));
            }
        }
    }
    with alloc = alloc {
        order_nested(&mut out.0);
        let mut flows = Covariant::new(Vec::with_capacity(out.0.len()), alloc);
        for &(_, _, _, e) in out.0.iter() {
            flows.push(if matches!(view.exprs.get(e.ix()), Some(tc::Expr::AsyncBlock { .. })) {
                FlowOf::AsyncBlock(e)
            } else {
                FlowOf::Closure(e)
            });
        }
        flows
    }
}

/// Order (start, end, length, expression) by strict containment depth in O(n log n).
/// Reuse the first two columns for depth and descending end rank.
fn order_nested(rows: &mut [(u32, u32, u32, tc::ExprId)]) using alloc: Alloc<'_> {
    if rows.is_empty() {
        return;
    }
    if let [row] = rows {
        row.0 = 0;
        row.1 = 1;
        return;
    }
    rows.sort_unstable_by_key(|row| core::cmp::Reverse(row.1));
    let mut ranks = 0;
    let mut previous_end = None;
    for row in rows.iter_mut() {
        if previous_end != Some(row.1) {
            previous_end = Some(row.1);
            ranks += 1;
        }
        row.1 = ranks;
    }

    // Earlier starts (longest first for ties) can contain a row iff their end rank
    // is no larger. Query the Fenwick tree before inserting an entire equal-span
    // group so identical macro ranges never count each other as containers.
    rows.sort_unstable_by_key(|row| (row.0, row.1));
    let mut counts = guard(Vec::new(), alloc);
    counts.0.resize(blaze_own::blaze_int::idx(ranks), 0u32);
    let mut remaining = &mut *rows;
    while let Some(&(start, end_rank, _, _)) = remaining.first() {
        let len = remaining.iter().take_while(|row| (row.0, row.1) == (start, end_rank)).count();
        let (group, rest) = remaining.split_at_mut(len);
        remaining = rest;
        let rank = blaze_own::blaze_int::idx(end_rank);
        let mut depth = 0;
        let mut i = rank;
        while i != 0 {
            let Some(&count) = counts.0.as_slice().get(i - 1) else { return };
            depth += count;
            i &= i - 1;
        }
        let Ok(group_len) = u32::try_from(group.len()) else { return };
        i = rank;
        while let Some(count) = counts.0.as_mut_slice().get_mut(i - 1) {
            *count += group_len;
            i += i & i.wrapping_neg();
        }
        for row in group {
            row.0 = depth;
        }
    }
    rows.sort_unstable_by_key(|&(depth, _, len, e)| (u32::MAX - depth, len, core::cmp::Reverse(e)));
}

/// A closure's flow with what each of its placeholders stands for in its owner
/// (blaze-borrow `lower_closure_external`): its requirements are mapped through these.
pub fn closure_flow_of<'a>(
    view: &tc::BodyView<'_>,
    done: &tc::Checked<'_>,
    closure: tc::ExprId,
    facts: &NestedFacts<'_, '_>,
    alloc: Alloc<'a>,
) -> Result<ClosureFlow<Alloc<'a>>, Refusal> {
    lower_closure_external(view, done, closure, facts, alloc)
}

/// [`closure_flow_of`] lowered as `FnOnce::call_once(self)` when [`classify_closure_env_use`]
/// proves the enclosing consumer only ever invokes the closure once (e.g. `scope.may_overlap`
/// taking `impl FnOnce(&Cx) -> Result<T, E> + Send`), so `ByValue` captures like `bufs_chunk:
/// &mut [u8]` are owned locals instead of borrowed through `External::Env`.
pub fn closure_flow_of_as_fn_once<'a>(
    view: &tc::BodyView<'_>,
    done: &tc::Checked<'_>,
    closure: tc::ExprId,
    facts: &NestedFacts<'_, '_>,
    alloc: Alloc<'a>,
) -> Result<ClosureFlow<Alloc<'a>>, Refusal> {
    lower_closure_as_fn_once(view, done, closure, facts, alloc)
}

impl Facts for NestedFacts<'_, '_> {
    fn adt(&self, adt: tc::ItemKey) -> Option<AdtFacts> {
        self.facts.adt(adt)
    }
    fn callee(&self, item: tc::ItemKey) -> Option<CalleeFacts> {
        self.facts.callee(item)
    }
    fn callee_param_view(&self, callee: tc::ItemKey, param: u16) -> Option<tc::FieldView> {
        self.facts.callee_param_view(callee, param)
    }
    // The head records' regions (D148), forwarded: a callee's signature (`Facts::sig`'s one
    // source) and the clause columns a closure's signature is read from (closure.rs
    // `sig_slots`) are the owner's facts. Without it a nested flow read `NoRegions` and every
    // closure a clause expected was refused `ClosureClauseUnread`.
    fn regions(&self) -> &dyn blaze_typeck::borrow_air::RegionFacts {
        self.facts.regions()
    }
    fn region_tys(&self) -> Option<tc::PTys<'_>> {
        self.facts.region_tys()
    }
    fn fn_binders(&self) -> bool {
        self.facts.fn_binders()
    }
    fn closure_bodies_checked(&self) -> bool {
        true
    }
    fn async_bodies_checked(&self) -> bool {
        true
    }
    // `borrows_of` lowers and checks every const block's body ([`FlowOf::ConstBlock`]).
    fn const_block_bodies_checked(&self) -> bool {
        true
    }
    fn is_future(&self, ty: tc::PTy) -> Option<bool> {
        self.facts.is_future(ty)
    }
    fn field(&self, adt: tc::ItemKey, variant: u32, name: tc::Name) -> Option<u32> {
        self.facts.field(adt, variant, name)
    }
    fn field_count(&self, adt: tc::ItemKey, variant: u32) -> Option<u32> {
        self.facts.field_count(adt, variant)
    }
    fn field_param(&self, adt: tc::ItemKey, variant: u32, field: u32) -> Option<u32> {
        self.facts.field_param(adt, variant, field)
    }
    fn field_lead(&self, adt: tc::ItemKey, variant: u32, field: u32) -> Option<blaze_typeck::borrow_air::FieldLead> {
        self.facts.field_lead(adt, variant, field)
    }
    fn param_copy(&self, index: u32) -> bool {
        self.facts.param_copy(index)
    }
    fn alias_copy(&self, alias: tc::PTy) -> bool {
        self.facts.alias_copy(alias)
    }
    fn shape(&self, item: tc::ItemKey) -> Option<Shape<'_>> {
        self.facts.shape(item)
    }
    fn call_bounds(&self, item: tc::ItemKey) -> Option<CallBounds<'_>> {
        self.facts.call_bounds(item)
    }
    fn object_trait_lifetimes(&self, trait_: tc::ItemKey) -> Option<bool> {
        self.facts.object_trait_lifetimes(trait_)
    }
    // The one call rule's counts (one_call.rs `FactsArity`, `CallSel::impl_at`), forwarded:
    // every flow the command and the census lower is lowered through these facts, and the
    // trait's default answers `None`. Unforwarded, every alias and trait reference the one
    // rule counted was refused `Count` and every selected impl with an associated value
    // `HeadUnread`, though the gather had filed them all (census wave-1119: 30,061 and 758
    // `Count`, "the read answers: the gather did not file it"; 9,512 `HeadUnread`).
    fn trait_lifetimes(&self, trait_: tc::ItemKey) -> Option<u32> {
        self.facts.trait_lifetimes(trait_)
    }
    fn alias_lifetimes(&self, trait_: tc::ItemKey, name: tc::Name) -> Option<u32> {
        self.facts.alias_lifetimes(trait_, name)
    }
    // Forwarded for the same reason: unforwarded, every `F: [const] Destruct` of a closure
    // argument (`Option::map`) asked a selection typeck files no row for, refused `Unanswered`.
    fn trait_relates_nothing(&self, trait_: tc::ItemKey) -> bool {
        self.facts.trait_relates_nothing(trait_)
    }
    fn is_auto_trait(&self, trait_: tc::ItemKey) -> bool {
        self.facts.is_auto_trait(trait_)
    }
    fn is_try_as_dyn_trait(&self, trait_: tc::ItemKey) -> bool {
        self.facts.is_try_as_dyn_trait(trait_)
    }
    fn is_fn_trait(&self, trait_: tc::ItemKey) -> bool {
        self.facts.is_fn_trait(trait_)
    }
    fn is_future_trait(&self, trait_: tc::ItemKey) -> bool {
        self.facts.is_future_trait(trait_)
    }
    fn is_pin_adt(&self, adt: tc::ItemKey) -> bool {
        self.facts.is_pin_adt(adt)
    }
    fn is_into_future_trait(&self, trait_: tc::ItemKey) -> bool {
        self.facts.is_into_future_trait(trait_)
    }
    fn assoc_item(&self, trait_: tc::ItemKey, name: tc::Name) -> Option<tc::ItemKey> {
        self.facts.assoc_item(trait_, name)
    }
    fn owner_trait_impl(&self, trait_: tc::ItemKey) -> Option<blaze_typeck::borrow_air::OwnerTraitImpl> {
        self.facts.owner_trait_impl(trait_)
    }
    fn deref_impl(&self, adt: tc::ItemKey) -> Option<tc::ItemKey> {
        self.facts.deref_impl(adt)
    }
    fn is_zero_slot_builtin_assoc(&self, trait_: tc::ItemKey, name: tc::Name) -> bool {
        self.facts.is_zero_slot_builtin_assoc(trait_, name)
    }
    fn rpitit_opaque(&self, opaque: tc::ItemKey) -> Option<blaze_typeck::borrow_air::RpititOpaque> {
        self.facts.rpitit_opaque(opaque)
    }
    fn impl_fn(&self, imp: tc::ItemKey, fn_name: tc::Name) -> Option<tc::ItemKey> {
        self.facts.impl_fn(imp, fn_name)
    }
    // Every fact the body's facts answer, forwarded (a nested flow asks what the owner's does).
    fn ties(&self, item: tc::ItemKey) -> Option<blaze_typeck::borrow_air::Ties<'_>> {
        self.facts.ties(item)
    }
    fn adt_variances(&self, adt: tc::ItemKey) -> Option<&[blaze_typeck::borrow_air::Variance]> {
        self.facts.adt_variances(adt)
    }
    // The owner's implied bounds and kind, forwarded: the owner's own flow is lowered through
    // these facts too (borrows.rs `flow_of(.., &nested, ..)`). A closure's or async block's
    // flow does not read them (its signature is its own; its temporaries are not the item's).
    fn implied_bounds(&self) -> Option<(&[(u32, tc::regions::Region)], &[(tc::regions::Region, tc::regions::Region)])> {
        self.facts.implied_bounds()
    }
    fn constant_initializer(&self) -> bool {
        self.facts.constant_initializer()
    }
    fn field_regions(&self, adt: tc::ItemKey, variant: u32, field: u32) -> Option<&[FieldRegion]> {
        self.facts.field_regions(adt, variant, field)
    }
    fn copy_args(&self, adt: tc::ItemKey) -> Option<&[bool]> {
        self.facts.copy_args(adt)
    }
    fn inst_is_copy(&self, ty: tc::PTy) -> Option<blaze_typeck::borrow_air::InstCopy<'_>> {
        self.facts.inst_is_copy(ty)
    }
    fn drop_args(&self, adt: tc::ItemKey) -> Option<&[bool]> {
        self.facts.drop_args(adt)
    }
    fn inst_needs_drop(&self, ty: tc::PTy) -> Option<bool> {
        self.facts.inst_needs_drop(ty)
    }
    fn drop_strict(&self, adt: tc::ItemKey) -> Option<&[bool]> {
        self.facts.drop_strict(adt)
    }
    fn drop_lifetimes(&self, adt: tc::ItemKey) -> Option<&[bool]> {
        self.facts.drop_lifetimes(adt)
    }
    fn closure_requirements(&self, closure: tc::ExprId) -> &[Requirement] {
        let (lo, hi) = run_of(self.closures, closure);
        self.needs.get(lo..hi).unwrap_or(&[])
    }
}

impl blaze_borrow::lower::LowerFacts for NestedFacts<'_, '_> {
    fn call_arguments(&self) -> (&[tc::CallArgBinding], &[tc::CallArgSpec]) {
        blaze_borrow::lower::LowerFacts::call_arguments(&self.facts)
    }
    fn from_trait(&self) -> Option<tc::ItemKey> {
        blaze_borrow::lower::LowerFacts::from_trait(&self.facts)
    }
}

/// The item-relative range of the closure, async block or const block `of` is the flow of,
/// when it is a nested one (`FlowOf::is_nested`) or a const block's; `None` for the owner's
/// flow: where a refusal of that flow is (borrows.rs `BorrowVerdict::within`).
pub fn nested_range(view: &tc::BodyView<'_>, of: FlowOf) -> Option<(u32, u32)> {
    match of {
        FlowOf::Closure(e) | FlowOf::AsyncBlock(e) if of.is_nested(view) => view.expr_ranges.get(e.ix()).map(|r| (r.start, r.end)),
        FlowOf::ConstBlock(e) => view.expr_ranges.get(e.ix()).map(|r| (r.start, r.end)),
        FlowOf::Owner | FlowOf::Closure(_) | FlowOf::AsyncBlock(_) => None,
    }
}

/// The flow after `at` in the body's order: the owner's first, then each closure, async block
/// and const block in expression order. `None` after the last. One pass over the expressions in
/// all.
pub fn next_nested(view: &tc::BodyView<'_>, at: FlowOf) -> Option<FlowOf> {
    let from = match at {
        FlowOf::Owner => 0,
        FlowOf::Closure(e) | FlowOf::AsyncBlock(e) | FlowOf::ConstBlock(e) => e.ix() + 1,
    };
    for (i, expr) in view.exprs.iter().enumerate().skip(from) {
        let e = tc::ExprId(u32::try_from(i).ok()?);
        if matches!(expr, tc::Expr::Closure { .. }) {
            return Some(FlowOf::Closure(e));
        }
        if matches!(expr, tc::Expr::AsyncBlock { .. }) {
            return Some(FlowOf::AsyncBlock(e));
        }
        if matches!(expr, tc::Expr::ConstBlock { .. }) {
            return Some(FlowOf::ConstBlock(e));
        }
    }
    None
}

/// Lowers flow `of` of the body: the owner's (an `async fn`'s with its suspensions), a
/// closure's, an async block's or a const block's.
pub fn flow_of<'a>(
    of: FlowOf,
    usage: Option<ClosureEnvUse>,
    view: &tc::BodyView<'_>,
    done: &tc::Checked<'_>,
    facts: &NestedFacts<'_, '_>,
    alloc: Alloc<'a>,
) -> Result<(
    Flow<Alloc<'a>>,
    blaze_own::Vec<ParamOrigin, Alloc<'a>>,
    Option<blaze_own::Vec<(Origin, External), Alloc<'a>>>,
    Option<Refusal>,
), Refusal> {
    // With each flow, its placeholders for the body's type parameters (blaze-borrow
    // param_outlives.rs): an `UnprovenOutlives` from one is E0310 or a refusal by name. And the
    // first stricter relation it used (blaze-borrow `Lowered::coarse`): the body is refused
    // by it only on a finding.
    match of {
        FlowOf::Owner if view.coroutine.is_some() => lower_async_fn(view, done, facts, alloc).map(|l| (l.flow, l.params, None, l.coarse)),
        FlowOf::Owner => lower(view, done, facts, alloc).map(|l| (l.flow, l.params, None, l.coarse)),
        FlowOf::Closure(e) => {
            let closure = if usage == Some(ClosureEnvUse::FnOnceOnly) {
                closure_flow_of_as_fn_once(view, done, e, facts, alloc)?
            } else {
                closure_flow_of(view, done, e, facts, alloc)?
            };
            let l = closure.lowered;
            Ok((l.flow, l.params, Some(closure.externals), l.coarse))
        }
        FlowOf::AsyncBlock(e) => {
            let l = lower_async(view, done, e, facts, alloc)?;
            Ok((l.flow, l.params, of.is_nested(view).then_some(l.externals), l.coarse))
        }
        FlowOf::ConstBlock(e) => lower_const_block(view, done, e, facts, alloc).map(|l| (l.flow, l.params, None, l.coarse)),
    }
}

/// How a closure expression is consumed in its enclosing body, for deciding whether a
/// `ByMutRef` capture's per-call environment reference (`External::Env`) is actually a
/// `FnOnce`-consumed capture position (`External::Capture(pos)`) or a genuinely non-escaping
/// `Fn`/`FnMut` environment borrow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClosureEnvUse {
    /// Proven consumed at most once via `FnOnce` (never `Fn` or `FnMut`): passed directly as a
    /// by-value argument to a callee whose clauses on that parameter require `FnOnce` and no
    /// `Fn`/`FnMut`, owned-coerced to `dyn FnOnce`, or invoked immediately as an rvalue call.
    FnOnceOnly,
    /// Proven used where `Fn` or `FnMut` is required: a mutable reference reborrowed through
    /// `&'env mut self` cannot escape into an owner region (rustc: captured variable cannot
    /// escape `FnMut` closure body).
    FnOrFnMut,
    /// Usage could not be classified with certainty: stay conservative (`NestedOutlives`).
    Unknown,
}

fn unwrap_parens(view: &tc::BodyView<'_>, mut cur: tc::ExprId) -> tc::ExprId {
    for _ in 0..16 {
        let Some(&tc::Expr::Paren(inner)) = view.exprs.get(cur.ix()) else { break };
        cur = inner;
    }
    cur
}

fn adjust_range(done: &tc::Checked<'_>, e: tc::ExprId) -> (usize, usize) {
    let col = done.adjusts.column::<0>();
    let lo = col.partition_point(|x| *x < e);
    let hi = col.partition_point(|x| *x <= e);
    (lo, hi)
}

fn unadjusted_to_closure(view: &tc::BodyView<'_>, done: &tc::Checked<'_>, mut cur: tc::ExprId, closure: tc::ExprId) -> bool {
    for _ in 0..16 {
        let (lo, hi) = adjust_range(done, cur);
        if lo != hi {
            return false;
        }
        if cur == closure {
            return true;
        }
        let Some(&tc::Expr::Paren(inner)) = view.exprs.get(cur.ix()) else { return false };
        cur = inner;
    }
    false
}

fn arg_contains_closure(view: &tc::BodyView<'_>, done: &tc::Checked<'_>, args: tc::List, closure: tc::ExprId) -> bool {
    let Some(es) = view.expr_lists.get(args.range()) else {
        return false;
    };
    es.iter().any(|&a| unadjusted_to_closure(view, done, a, closure))
}

fn peel_to_dyn(tys: tc::PTys<'_>, mut ty: tc::PTy, facts: &ReadBy<'_, '_>) -> Option<tc::PTy> {
    for _ in 0..8 {
        use tc::PNode as N;
        match tys.node(ty).ok()? {
            tc::PNode::Dynamic(_) => return Some(ty),
            tc::PNode::Ref(_, inner) | tc::PNode::Ptr(_, inner) => ty = inner,
            tc::PNode::Adt(k, args) if facts.adt(k).is_some_and(|a| a.is_box) => {
                ty = *tys.list(args).ok()?.first()?;
            }
            N::Bool | N::Char | N::Int(_) | N::Uint(_) | N::Float(_) | N::Str | N::Never
            | N::Tuple(_) | N::Record(..) | N::Union(_) | N::OutRef(_) | N::Array(..) | N::Slice(_)
            | N::Pat(..) | N::Adt(..) | N::FnDef(..) | N::FnPtr(..) | N::Closure { .. } | N::Future(..)
            | N::Coroutine { .. } | N::Param(_) | N::Alias { .. } | N::Opaque(..) | N::Infer | N::Error
            | N::ConstValue { .. } | N::ConstParam(_) | N::ExTrait(..) | N::ExProj { .. } | N::ExAuto(_)
            | N::Foreign(_) => return None,
        }
    }
    None
}

/// Classifies how `closure` is used in its enclosing body (`view`/`done`), reading the callee's
/// clauses from `store` so a `ByMutRef` capture of an inline `FnOnce`-only closure (such as
/// `peer.and_then(|peer| self.ends.get_mut(peer))`) can soundly promote its `External::Env`
/// origin to its owner capture position (`External::Capture(pos)`), while an `Fn`/`FnMut`
/// closure stays non-escaping (E0521).
pub fn classify_closure_env_use<'a>(
    closure: tc::ExprId,
    view: &tc::BodyView<'_>,
    done: &tc::Checked<'_>,
    store: &super::heads::Store<'_>,
    langs: &BorrowLangs,
    facts: &ReadBy<'_, '_>,
    alloc: Alloc<'a>,
) -> ClosureEnvUse {
    let Some(row) = done.closures.column::<0>().iter().position(|&c| c == closure) else {
        return ClosureEnvUse::Unknown;
    };
    let Some(&sig_from) = done.closures.column::<4>().get(row) else {
        return ClosureEnvUse::Unknown;
    };
    let [fn_, fn_mut, fn_once] = langs.fn_traits;
    let is_fn_or_mut = |tr: tc::ItemKey| Some(tr) == fn_ || Some(tr) == fn_mut;
    let is_fn_once = |tr: tc::ItemKey| Some(tr) == fn_once;
    let check_call_fn_once_only = |expr: tc::ExprId, clause_nth: u32, expect_fn_once: bool| -> ClosureEnvUse {
        let candidate = view.exprs.get(expr.ix());
        let direct = matches!(candidate, Some(tc::Expr::MethodCall { args, .. })
            if arg_contains_closure(view, done, *args, closure))
            || matches!(candidate, Some(tc::Expr::Call { args, .. })
                if arg_contains_closure(view, done, *args, closure));
        let call_expr = direct.then_some(expr).or_else(|| {
            view.exprs.iter().enumerate().find_map(|(ix, x)| {
                let tc::Expr::Call { callee, args } = *x else { return None };
                if unwrap_parens(view, callee) != expr || !arg_contains_closure(view, done, args, closure) {
                    return None;
                }
                u32::try_from(ix).ok().map(tc::ExprId)
            })
        });
        let Some(call_expr) = call_expr else {
            return ClosureEnvUse::Unknown;
        };
        let callee_of = |e: tc::ExprId| {
            done.callees
                .column::<0>()
                .iter()
                .position(|&x| x == e)
                .and_then(|pos| done.callees.column::<1>().get(pos).copied())
        };
        let def_fn_of = |e: tc::ExprId| {
            done.expr_defs
                .column::<0>()
                .iter()
                .position(|&x| x == e)
                .and_then(|pos| {
                    let tc::Def::Fn(k) = *done.expr_defs.column::<1>().get(pos)? else { return None };
                    Some(k)
                })
        };
        let Some(callee_key) = callee_of(expr).or_else(|| callee_of(call_expr)).or_else(|| def_fn_of(expr)) else {
            return ClosureEnvUse::Unknown;
        };
        let Some(preds) = store.preds.get(&callee_key) else {
            return ClosureEnvUse::Unknown;
        };
        let tys = store.tys.view();
        let Ok(cidx) = usize::try_from(clause_nth) else {
            return ClosureEnvUse::Unknown;
        };
        let Some(&tc::PClause::Trait { trait_, args }) = preds.clauses.as_slice().get(cidx) else {
            return ClosureEnvUse::Unknown;
        };
        if expect_fn_once {
            if is_fn_or_mut(trait_) {
                return ClosureEnvUse::FnOrFnMut;
            }
            if !is_fn_once(trait_) {
                return ClosureEnvUse::Unknown;
            }
        }
        let Ok(list) = tys.list(args) else {
            return ClosureEnvUse::Unknown;
        };
        let Some(&first) = list.first() else {
            return ClosureEnvUse::Unknown;
        };
        let Ok(tc::PNode::Param(param_idx)) = tys.node(first) else {
            return ClosureEnvUse::Unknown;
        };
        // Verify EVERY clause on `Param(param_idx)` in `callee_key` (including inherited
        // impl/trait clauses): none may require `Fn` or `FnMut`, directly or via supertraits.
        let mut visited = guard(Vec::new(), alloc);
        let mut stack = guard(Vec::new(), alloc);
        for clause in preds.clauses.iter() {
            let tc::PClause::Trait { trait_: other_trait, args: other_args } = *clause else {
                continue;
            };
            let Ok(olist) = tys.list(other_args) else {
                return ClosureEnvUse::Unknown;
            };
            let Some(&ofirst) = olist.first() else {
                continue;
            };
            if !matches!(tys.node(ofirst), Ok(tc::PNode::Param(p)) if p == param_idx) {
                continue;
            }
            if is_fn_or_mut(other_trait) {
                return ClosureEnvUse::FnOrFnMut;
            }
            if is_fn_once(other_trait) || facts.trait_relates_nothing(other_trait) || facts.is_auto_trait(other_trait) {
                continue;
            }
            visited.0.clear();
            stack.0.clear();
            with alloc = alloc {
                stack.0.push(other_trait);
            }
            while let Some(t) = stack.0.pop() {
                if is_fn_or_mut(t) {
                    return ClosureEnvUse::FnOrFnMut;
                }
                if is_fn_once(t) || facts.trait_relates_nothing(t) || facts.is_auto_trait(t) {
                    continue;
                }
                if visited.0.contains(&t) {
                    continue;
                }
                if visited.0.len() >= 64 {
                    return ClosureEnvUse::Unknown;
                }
                with alloc = alloc {
                    visited.0.push(t);
                }
                let Some(def) = store.trait_defs.probe(t).loaded() else {
                    return ClosureEnvUse::Unknown;
                };
                for sc in def.supertraits.iter() {
                    if let tc::PClause::Trait { trait_: sup, args: sargs } = *sc {
                        if tys.list(sargs).ok().and_then(|l| l.first().copied()).is_some_and(|f| matches!(tys.node(f), Ok(tc::PNode::Param(0)))) {
                            with alloc = alloc {
                                stack.0.push(sup);
                            }
                        }
                    }
                }
            }
        }
        ClosureEnvUse::FnOnceOnly
    };
    let check_object_use = |allow_supertraits: bool| -> ClosureEnvUse {
        let mut cur = closure;
        let mut behind_ref = false;
        let tys = done.types.view();
        for _ in 0..8 {
            let (lo, hi) = adjust_range(done, cur);
            let adj_ty = if hi > lo {
                done.adjusts.column::<2>().get(hi.strict_sub(1)).copied()
            } else {
                done.expr_ty.get(cur.ix()).copied()
            };
            if let Some(ty) = adj_ty {
                if let Some(dyn_ty) = peel_to_dyn(tys, ty, facts) {
                    if let Ok(tc::PNode::Dynamic(preds_list)) = tys.node(dyn_ty) {
                        if let Ok(preds) = tys.list(preds_list) {
                            let mut visited = guard(Vec::new(), alloc);
                            let mut stack = guard(Vec::new(), alloc);
                            let mut saw_fn_once = false;
                            let store_tys = store.tys.view();
                            for &p in preds {
                                if let Ok(tc::PNode::ExTrait(tr, _)) = tys.node(p) {
                                    if is_fn_or_mut(tr) {
                                        return ClosureEnvUse::FnOrFnMut;
                                    }
                                    if is_fn_once(tr) {
                                        saw_fn_once = true;
                                        continue;
                                    }
                                    if !allow_supertraits {
                                        continue;
                                    }
                                    visited.0.clear();
                                    stack.0.clear();
                                    with alloc = alloc {
                                        stack.0.push(tr);
                                    }
                                    while let Some(t) = stack.0.pop() {
                                        if is_fn_or_mut(t) {
                                            return ClosureEnvUse::FnOrFnMut;
                                        }
                                        if is_fn_once(t) {
                                            saw_fn_once = true;
                                            continue;
                                        }
                                        if facts.trait_relates_nothing(t) || facts.is_auto_trait(t) || visited.0.contains(&t) {
                                            continue;
                                        }
                                        if visited.0.len() >= 64 {
                                            return ClosureEnvUse::Unknown;
                                        }
                                        with alloc = alloc {
                                            visited.0.push(t);
                                        }
                                        let Some(def) = store.trait_defs.probe(t).loaded() else {
                                            return ClosureEnvUse::Unknown;
                                        };
                                        for sc in def.supertraits.iter() {
                                            if let tc::PClause::Trait { trait_: sup, args: sargs } = *sc {
                                                if store_tys.list(sargs).ok().and_then(|l| l.first().copied()).is_some_and(|f| matches!(store_tys.node(f), Ok(tc::PNode::Param(0)))) {
                                                    with alloc = alloc {
                                                        stack.0.push(sup);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if saw_fn_once && !behind_ref {
                                return ClosureEnvUse::FnOnceOnly;
                            }
                            return ClosureEnvUse::Unknown;
                        }
                    }
                }
            }
            let parent = view.exprs.iter().enumerate().find_map(|(ix, expr)| {
                let pe = tc::ExprId(u32::try_from(ix).ok()?);
                if matches!(*expr, tc::Expr::Paren(inner) if inner == cur)
                    || matches!(*expr, tc::Expr::Cast { operand, .. } if operand == cur)
                {
                    return Some((pe, false));
                }
                if matches!(*expr, tc::Expr::Ref { operand, .. } if operand == cur) {
                    return Some((pe, true));
                }
                let tc::Expr::Call { args, .. } = *expr else { return None };
                let es = view.expr_lists.get(args.range())?;
                if es != [cur] {
                    return None;
                }
                let &pty = done.expr_ty.get(pe.ix())?;
                let Ok(tc::PNode::Adt(k, _)) = tys.node(pty) else { return None };
                facts.adt(k).is_some_and(|a| a.is_box).then_some((pe, false))
            });
            let Some((pe, is_ref)) = parent else {
                break;
            };
            behind_ref |= is_ref;
            cur = pe;
        }
        ClosureEnvUse::Unknown
    };
    match sig_from {
        tc::SigFrom::Clause { expr, nth, .. } => check_call_fn_once_only(expr, nth, true),
        tc::SigFrom::Supertrait { origin, trait_, nth, .. } => {
            let Some(preds) = store.preds.get(&trait_) else {
                return ClosureEnvUse::Unknown;
            };
            let Ok(idx) = usize::try_from(nth) else {
                return ClosureEnvUse::Unknown;
            };
            match preds.clauses.as_slice().get(idx) {
                Some(&tc::PClause::Trait { trait_: st, .. }) if is_fn_or_mut(st) => ClosureEnvUse::FnOrFnMut,
                Some(&tc::PClause::Trait { trait_: st, .. }) if is_fn_once(st) => match origin {
                    tc::SupertraitOrigin::Clause { expr, nth: root_nth } => check_call_fn_once_only(expr, root_nth, false),
                    tc::SupertraitOrigin::Object { .. } => check_object_use(true),
                    tc::SupertraitOrigin::Other => ClosureEnvUse::Unknown,
                },
                Some(tc::PClause::Trait { .. } | tc::PClause::Projection { .. } | tc::PClause::Const { .. }
                    | tc::PClause::TypeOutlives { .. } | tc::PClause::RegionOutlives { .. }
                    | tc::PClause::ForFields { .. } | tc::PClause::RowLacks { .. }) | None => ClosureEnvUse::Unknown,
            }
        }
        tc::SigFrom::Object => check_object_use(false),
        tc::SigFrom::Written | tc::SigFrom::Inferred => {
            let called_immediately = view
                .exprs
                .iter()
                .any(|expr| matches!(*expr, tc::Expr::Call { callee, .. } if unadjusted_to_closure(view, done, callee, closure)));
            if called_immediately { ClosureEnvUse::FnOnceOnly } else { ClosureEnvUse::Unknown }
        }
        tc::SigFrom::FnPtr => ClosureEnvUse::Unknown,
    }
}

/// Core alignment step shared by [`prepare_closure_env`] and its unit tests: given the ordered
/// capture modes `env_caps` of every capture that `closure.rs` `field_through` marked `env = true`
/// (`ByValue` or `ByMutRef` in a non-`FnOnce` closure), validates the capture prefix of
/// `externals`, promotes `ByMutRef` `External::Env` origins to `External::Capture(pos)` when
/// `usage == ClosureEnvUse::FnOnceOnly`, and records non-escaping `External::Env` origins (every
/// `ByValue` capture, plus `ByMutRef` captures under `ClosureEnvUse::FnOrFnMut`) into
/// `forbid_env_escape`. Returns `false` (leaving both outputs unchanged) if the prefix does not
/// align.
pub(crate) fn apply_closure_env<'a>(
    env_caps: &[tc::CaptureKind],
    usage: ClosureEnvUse,
    externals: &mut [(Origin, External)],
    forbid_env_escape: &mut Covariant<'a, Vec<Origin>>,
    alloc: Alloc<'a>,
) -> bool {
    if env_caps.is_empty() {
        return true;
    }
    let mut env_idx = 0usize;
    let mut next_cap = 0u32;
    let mut promotions = guard(Vec::new(), alloc);
    let mut forbidden = guard(Vec::new(), alloc);
    for (idx, &(orig, ext)) in externals.iter().enumerate() {
        match ext {
            External::Capture(pos) => {
                if pos != next_cap {
                    return false;
                }
                let Some(next) = next_cap.checked_add(1) else {
                    return false;
                };
                next_cap = next;
            }
            External::Env => {
                let Some(&cap) = env_caps.get(env_idx) else {
                    return false;
                };
                env_idx += 1;
                match cap {
                    tc::CaptureKind::ByMutRef => {
                        let pos = next_cap;
                        let Some(next) = next_cap.checked_add(1) else {
                            return false;
                        };
                        next_cap = next;
                        with alloc = alloc {
                            match usage {
                                ClosureEnvUse::FnOnceOnly => promotions.0.push((idx, pos)),
                                ClosureEnvUse::FnOrFnMut => forbidden.0.push(orig),
                                ClosureEnvUse::Unknown => {}
                            }
                        }
                    }
                    tc::CaptureKind::ByValue => {
                        with alloc = alloc {
                            forbidden.0.push(orig);
                        }
                    }
                    tc::CaptureKind::ByRef => return false,
                }
            }
            External::Static | External::Sig | External::SigOwner(_) | External::Late
            | External::OwnerParam(_) | External::Param(_) | External::DynPlaceholder(_) => break,
        }
    }
    if env_idx != env_caps.len() {
        return false;
    }
    for &(idx, pos) in promotions.0.iter() {
        let Some(entry) = externals.get_mut(idx) else { return false };
        entry.1 = External::Capture(pos);
    }
    with alloc = forbid_env_escape.get().1 {
        forbid_env_escape.extend_from_slice(&forbidden.0);
    }
    true
}

/// Rewrites `ByMutRef` `External::Env` entries in `externals` to `External::Capture(pos)` when
/// `closure` is proven `FnOnceOnly`, and records truly non-escaping `External::Env` origins
/// (`ByValue` captures, or `ByMutRef` captures of `FnOrFnMut` closures) into `forbid_env_escape`.
pub fn prepare_closure_env<'a>(
    closure: tc::ExprId,
    done: &tc::Checked<'_>,
    usage: ClosureEnvUse,
    externals: &mut [(Origin, External)],
    forbid_env_escape: &mut Covariant<'a, Vec<Origin>>,
    alloc: Alloc<'a>,
) {
    let Some(row) = done.closures.column::<0>().iter().position(|&c| c == closure) else {
        return;
    };
    let Some(&kind) = done.closures.column::<1>().get(row) else {
        return;
    };
    if kind == tc::ClosureKind::FnOnce {
        return;
    }
    let mut env_caps = guard(Vec::new(), alloc);
    with alloc = alloc {
        for f in done.env_fields_by::<tc::Places>(closure) {
            if matches!(f.how, tc::CaptureKind::ByValue | tc::CaptureKind::ByMutRef) {
                env_caps.0.push(f.how);
            }
        }
    }
    let _ = apply_closure_env(&env_caps.0, usage, externals, forbid_env_escape, alloc);
}

/// Whether an outlives result `from: into` of a closure's flow is an illegal escape of a
/// per-call environment reference (`External::Env` -> an owner region): either a reference
/// borrowed from a `ByValue` capture owned by the closure (dangling even for `FnOnce`), or a
/// `&mut` capture reborrowed through `&'env mut self` in a closure used as `Fn`/`FnMut`
/// (rustc: "captured variable cannot escape `FnMut` closure body").
pub fn env_escapes_closure<'a>(
    externals: &[(Origin, External)],
    known: &[(Origin, Origin)],
    forbid_env_escape: &[Origin],
    from: Origin,
    into: Origin,
    alloc: Alloc<'a>,
) -> bool {
    let end = |o: Origin| externals.iter().find(|(x, _)| *x == o).map(|&(_, w)| w);
    let owner_names = |w: Option<External>| {
        matches!(
            w,
            Some(
                External::Capture(_)
                    | External::SigOwner(_)
                    | External::Static
                    | External::OwnerParam(_)
                    | External::Param(_)
                    | External::DynPlaceholder(_)
            )
        )
    };
    if !forbid_env_escape.contains(&from) || end(from) != Some(External::Env) || !owner_names(end(into)) {
        return false;
    }
    let mut reached = guard(Vec::new(), alloc);
    with alloc = alloc {
        reached.0.push(from);
        let mut i = 0usize;
        while let Some(&cur) = reached.0.as_slice().get(i) {
            i += 1;
            for &(a, b) in known {
                if a == cur && !reached.0.contains(&b) {
                    if owner_names(end(b)) {
                        return false;
                    }
                    reached.0.push(b);
                }
            }
        }
    }
    true
}

fn owner_need_of(ext: External) -> Option<Need> {
    match ext {
        External::Capture(j) => Some(Need::Capture(j)),
        External::Static => Some(Need::Static),
        External::SigOwner(k) => Some(Need::Sig(k)),
        External::OwnerParam(i) => Some(Need::OwnerParam(i)),
        External::Param(u) => Some(Need::Param(u)),
        External::DynPlaceholder(ord) => Some(Need::DynPlaceholder(ord)),
        External::Env | External::Sig | External::Late => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BoundDirection {
    Upper,
    Lower,
}

/// Orient the graph away from `late`: reverse `a: b` for upper bounds, follow it for lower
/// bounds. In either orientation a candidate strictly dominates every candidate downstream
/// outside its own SCC. Each pass touches each vertex and edge at most once.
fn non_local_bound(
    externals: &[(Origin, External)],
    known: &[(Origin, Origin)],
    late: Origin,
    direction: BoundDirection,
) -> Option<Need> using alloc: Alloc<'_> {
    #[derive(Clone, Copy, Default)]
    struct Vertex {
        outgoing: Option<usize>,
        incoming: Option<usize>,
        need: Option<Need>,
        reached: bool,
        visited: bool,
        component: Option<usize>,
    }
    struct Edge {
        from: usize,
        to: usize,
        next_out: Option<usize>,
        next_in: Option<usize>,
    }

    // Intern only edge endpoints and the root. Prepending in reverse preserves the original
    // edge order even for sparse origin numbers, parallel edges and cycles.
    let mut ids = guard(blaze_hash::cap::OrderSet::new(), alloc);
    let mut vertices = guard(Vec::new(), alloc);
    let mut edges = guard(Vec::new(), alloc);
    let root = ids.0.insert_full(late).0;
    vertices.0.push(Vertex::default());
    for &(a, b) in known.iter().rev() {
        let (source, target) = match direction {
            BoundDirection::Upper => (b, a),
            BoundDirection::Lower => (a, b),
        };
        let from = ids.0.insert_full(source).0;
        let to = ids.0.insert_full(target).0;
        vertices.0.resize(ids.0.len(), Vertex::default());
        let index = edges.0.len();
        let next_out = vertices.0.as_mut_slice().get_mut(from)?.outgoing.replace(index);
        let next_in = vertices.0.as_mut_slice().get_mut(to)?.incoming.replace(index);
        edges.0.push(Edge { from, to, next_out, next_in });
    }
    // The first external for an origin wins, even when it is local.
    for &(origin, external) in externals.iter().rev() {
        if let Some(i) = ids.0.get_index_of(&origin) {
            vertices.0.as_mut_slice().get_mut(i)?.need = owner_need_of(external);
        }
    }

    // Keep candidates in BFS order for the final representative choice. Static wins outright
    // for lower bounds, and is the upper bound only when no non-static owner is reachable.
    let mut queue = guard(Vec::new(), alloc);
    let mut candidates = guard(Vec::new(), alloc);
    vertices.0.as_mut_slice().get_mut(root)?.reached = true;
    queue.0.push(root);
    let mut cursor = 0;
    while let Some(&u) = queue.0.as_slice().get(cursor) {
        let vertex = vertices.0.as_slice().get(u)?;
        cursor += 1;
        if let Some(need) = vertex.need {
            if need != Need::Static {
                candidates.0.push((u, need));
            } else if direction == BoundDirection::Lower {
                return Some(Need::Static);
            }
        }
        let mut next = vertex.outgoing;
        while let Some(i) = next {
            let edge = edges.0.as_slice().get(i)?;
            next = edge.next_out;
            let target = vertices.0.as_mut_slice().get_mut(edge.to)?;
            if !target.reached {
                target.reached = true;
                queue.0.push(edge.to);
            }
        }
    }
    if candidates.0.is_empty() {
        return (direction == BoundDirection::Upper).then_some(Need::Static);
    }
    if candidates.0.len() == 1 {
        return Some(candidates.0.first()?.1);
    }

    // Iterative Kosaraju, restricted to the rooted subgraph. A frame remembers the next edge
    // so returning from a child never restarts its parent's adjacency list.
    let mut frames = guard(Vec::new(), alloc);
    let mut finished = guard(Vec::new(), alloc);
    let root_vertex = vertices.0.as_mut_slice().get_mut(root)?;
    root_vertex.visited = true;
    frames.0.push((root, root_vertex.outgoing));
    while let Some((u, next)) = frames.0.pop() {
        if let Some(i) = next {
            let edge = edges.0.as_slice().get(i)?;
            frames.0.push((u, edge.next_out));
            let target = vertices.0.as_mut_slice().get_mut(edge.to)?;
            if !target.visited {
                target.visited = true;
                frames.0.push((edge.to, target.outgoing));
            }
        } else {
            finished.0.push(u);
        }
    }

    // The transpose walk visits components in topological order. Every incoming edge from a
    // different component already knows whether any candidate reaches it, including through
    // arbitrarily many local regions. Edges inside the component never imply strict domination.
    struct Component {
        dominated: bool,
        has_candidate: bool,
    }
    let mut components = guard(Vec::<Component>::new(), alloc);
    queue.0.clear();
    while let Some(start) = finished.0.pop() {
        let start_vertex = vertices.0.as_mut_slice().get_mut(start)?;
        if start_vertex.component.is_none() {
            let id = components.0.len();
            let mut component = Component { dominated: false, has_candidate: false };
            start_vertex.component = Some(id);
            queue.0.push(start);
            while let Some(u) = queue.0.pop() {
                let vertex = vertices.0.as_slice().get(u)?;
                if let Some(need) = vertex.need {
                    component.has_candidate |= need != Need::Static;
                }
                let mut next = vertex.incoming;
                while let Some(i) = next {
                    let edge = edges.0.as_slice().get(i)?;
                    next = edge.next_in;
                    let pred = vertices.0.as_mut_slice().get_mut(edge.from)?;
                    if pred.reached {
                        match pred.component {
                            None => {
                                pred.component = Some(id);
                                queue.0.push(edge.from);
                            }
                            Some(other) if other != id => {
                                let prior = components.0.as_slice().get(other)?;
                                component.dominated |= prior.dominated || prior.has_candidate;
                            }
                            Some(_) => {}
                        }
                    }
                }
            }
            components.0.push(component);
        }
    }

    let mut first = None;
    for &(u, need) in candidates.0.iter() {
        let id = vertices.0.as_slice().get(u)?.component?;
        if !components.0.as_slice().get(id)?.dominated {
            if let Some((first_id, first_need)) = first {
                if first_id != id && first_need != need {
                    return None;
                }
            } else {
                first = Some((id, need));
            }
        }
    }
    first.map(|(_, need)| need)
}

/// Maps a nested flow's unproven outlives constraint `from: into` to an owner-side
/// [`Requirement`], extending `blaze_typeck::borrow_air::requirement` with NLL closure region
/// propagation through late-bound (`External::Late`) regions:
///
/// - Owner -> Owner: direct `Requirement` (identical to `blaze_typeck::borrow_air::requirement`).
/// - Owner -> Late: propagates `into` upward to its tightest owner-side upper bound `U` in
///   `known` (`U: into`, e.g. `'env: 'scope` from `&'scope Scope<'scope, 'env>` in
///   `std::thread::scope`), or `'static` when no non-`'static` upper bound exists
///   (`∀ 'a. R: 'a ⇔ R: 'static`). Sound because `from: U` and `U: into` imply `from: into`.
/// - Late -> Owner / Late -> Late: propagates `from` downward to its loosest owner-side lower
///   bound `L` in `known` (`from: L`), returning `None` when none exists (so `escapes_closure`
///   reports E0521 for `Late -> Owner`, and unpropagatable `Late -> Late` stays `NestedOutlives`).
pub fn propagate_nested_requirement<'a>(
    externals: &[(Origin, External)],
    known: &[(Origin, Origin)],
    from: Origin,
    into: Origin,
    alloc: Alloc<'a>,
) -> Option<Requirement> {
    if let Some(direct) = blaze_typeck::borrow_air::requirement(externals, from, into) {
        return Some(direct);
    }
    let end = |o: Origin| externals.iter().find(|(x, _)| *x == o).map(|&(_, w)| w);
    let from_ext = end(from)?;
    let from_need = if let External::Late = from_ext {
        with alloc = alloc { non_local_bound(externals, known, from, BoundDirection::Lower)? }
    } else {
        owner_need_of(from_ext)?
    };
    let into_ext = end(into)?;
    let into_need = if let External::Late = into_ext {
        with alloc = alloc { non_local_bound(externals, known, into, BoundDirection::Upper)? }
    } else {
        owner_need_of(into_ext)?
    };
    Some(Requirement { from: from_need, into: into_need })
}

#[cfg(test)]
mod env_tests {
    use super::{
        Alloc, BoundDirection, ClosureEnvUse, Covariant, External, Need, Origin, Requirement, Vec,
        apply_closure_env, env_escapes_closure, guard, non_local_bound, order_nested,
        propagate_nested_requirement, tc,
    };

    #[test]
    fn nested_order_handles_overlaps_and_equal_macro_ranges() {
        let mut rows = [
            (0, 10, 10, tc::ExprId(0)),
            (0, 8, 8, tc::ExprId(1)),
            (2, 10, 8, tc::ExprId(2)),
            (2, 8, 6, tc::ExprId(3)),
            (2, 8, 6, tc::ExprId(4)),
            (7, 11, 4, tc::ExprId(5)),
            (7, 8, 1, tc::ExprId(6)),
        ];
        with alloc = Alloc::global() {
            order_nested(&mut rows);
        }
        assert_eq!(rows.map(|row| (row.3.0, row.0)), [(6, 6), (4, 3), (3, 3), (2, 1), (1, 1), (5, 0), (0, 0)]);
    }

    /// Mixed captures (`ByRef`, `ByValue` with 0 and 1 inner regions, `ByMutRef` with 0 and 1
    /// inner regions): under `FnOnceOnly`, ONLY the `ByMutRef` `Env` origins promote to their
    /// exact closure-value capture slots (`Capture(3)` and `Capture(4)`), while `ByValue` `Env`
    /// origins stay `External::Env` and are recorded in `forbid_env_escape`.
    /// Under `FnOrFnMut`, NO `Env` promotes and ALL `Env` origins are recorded in
    /// `forbid_env_escape`. Under `Unknown`, `ByMutRef` stays conservative (not promoted, not
    /// forbidden) while `ByValue` is still forbidden.
    #[test]
    fn apply_closure_env_promotes_only_fnonce_by_mut_ref_and_forbids_by_value_and_fn_mut() {
        let alloc = Alloc::global();
        let env_caps = [
            tc::CaptureKind::ByValue,  // o2: 0 inner regions -> no value slot
            tc::CaptureKind::ByValue,  // o3: 1 inner region (o4 = Capture(2)) -> no value slot
            tc::CaptureKind::ByMutRef, // o5: 0 inner regions -> value slot Capture(3)
            tc::CaptureKind::ByMutRef, // o6: 1 inner region (o7 = Capture(5)) -> value slot Capture(4)
        ];
        let base = [
            (Origin(0), External::Capture(0)),
            (Origin(1), External::Capture(1)),
            (Origin(2), External::Env),
            (Origin(3), External::Env),
            (Origin(4), External::Capture(2)),
            (Origin(5), External::Env),
            (Origin(6), External::Env),
            (Origin(7), External::Capture(5)),
            (Origin(8), External::SigOwner(0)),
        ];

        // FnOnceOnly: o5 -> Capture(3), o6 -> Capture(4); o2 and o3 stay Env and are forbidden.
        let mut ext = base;
        let mut forbid = Covariant::new(Vec::new(), alloc);
        assert!(apply_closure_env(&env_caps, ClosureEnvUse::FnOnceOnly, &mut ext, &mut forbid, alloc));
        assert_eq!(ext[2].1, External::Env);
        assert_eq!(ext[3].1, External::Env);
        assert_eq!(ext[5].1, External::Capture(3));
        assert_eq!(ext[6].1, External::Capture(4));
        assert_eq!(forbid.as_slice(), &[Origin(2), Origin(3)]);
        assert!(env_escapes_closure(&ext, &[], &forbid, Origin(2), Origin(8), alloc));
        assert!(!env_escapes_closure(&ext, &[], &forbid, Origin(5), Origin(8), alloc));

        // FnOrFnMut: nothing promoted; all 4 Env origins forbidden.
        let mut ext = base;
        let mut forbid = Covariant::new(Vec::new(), alloc);
        assert!(apply_closure_env(&env_caps, ClosureEnvUse::FnOrFnMut, &mut ext, &mut forbid, alloc));
        assert_eq!(ext[5].1, External::Env);
        assert_eq!(ext[6].1, External::Env);
        assert_eq!(forbid.as_slice(), &[Origin(2), Origin(3), Origin(5), Origin(6)]);
        assert!(env_escapes_closure(&ext, &[], &forbid, Origin(5), Origin(8), alloc));

        // Unknown: ByMutRef stays unpromoted and unforbidden (conservative NestedOutlives); ByValue still forbidden.
        let mut ext = base;
        let mut forbid = Covariant::new(Vec::new(), alloc);
        assert!(apply_closure_env(&env_caps, ClosureEnvUse::Unknown, &mut ext, &mut forbid, alloc));
        assert_eq!(ext[5].1, External::Env);
        assert_eq!(forbid.as_slice(), &[Origin(2), Origin(3)]);
        assert!(!env_escapes_closure(&ext, &[], &forbid, Origin(5), Origin(8), alloc));
        assert!(env_escapes_closure(&ext, &[], &forbid, Origin(2), Origin(8), alloc));

        // Misaligned prefix fails atomically with no mutation.
        let mut bad = base;
        bad[7].1 = External::Capture(99);
        let mut forbid = Covariant::new(Vec::new(), alloc);
        assert!(!apply_closure_env(&env_caps, ClosureEnvUse::FnOnceOnly, &mut bad, &mut forbid, alloc));
        assert_eq!(bad[5].1, External::Env);
        assert!(forbid.is_empty());
    }

    #[test]
    fn bounds_keep_bfs_representative_across_cycles_and_equal_needs() {
        let late = Origin(0);
        let a = Origin(1);
        let b = Origin(2);
        let same = Origin(3);
        let local = Origin(u32::MAX - 1);
        let ext = [
            (late, External::Late),
            (a, External::Capture(1)),
            (b, External::Capture(2)),
            (same, External::Capture(2)),
            (local, External::Env),
            (local, External::Param(3)),
        ];
        with alloc = Alloc::global() {
            let cycle = [(b, late), (a, late), (a, b), (b, a), (b, late)];
            assert_eq!(non_local_bound(&ext, &cycle, late, BoundDirection::Upper), Some(Need::Capture(2)));
            assert_eq!(non_local_bound(&ext, &cycle, late, BoundDirection::Lower), None);

            // Same Need in another minimal SCC agrees only with the first representative.
            let agree = [(b, late), (a, b), (b, a), (same, late)];
            let disagree = [(a, late), (a, b), (b, a), (same, late)];
            assert_eq!(non_local_bound(&ext, &agree, late, BoundDirection::Upper), Some(Need::Capture(2)));
            assert_eq!(non_local_bound(&ext, &disagree, late, BoundDirection::Upper), None);

            // a is found first but strictly dominated through a local vertex. An unrelated
            // incoming edge in the transpose must not introduce an unreachable candidate.
            let chain = [(a, late), (b, late), (a, local), (local, b), (b, same)];
            assert_eq!(non_local_bound(&ext, &chain, late, BoundDirection::Upper), Some(Need::Capture(2)));
            assert_eq!(non_local_bound(&ext, &[(local, late)], late, BoundDirection::Upper), Some(Need::Static));
        }
    }

    #[test]
    fn bounds_on_long_owner_chain_and_cycle() {
        let alloc = Alloc::global();
        let mut ext = guard(Vec::new(), alloc);
        let mut known = guard(Vec::new(), alloc);
        with alloc = alloc {
            ext.0.push((Origin(0), External::Late));
            for i in 1..=500u32 {
                ext.0.push((Origin(i), External::Param(i)));
                known.0.push((Origin(i), Origin(i - 1)));
            }
            assert_eq!(non_local_bound(&ext.0, &known.0, Origin(0), BoundDirection::Upper), Some(Need::Param(1)));
            known.0.push((Origin(0), Origin(500)));
            assert_eq!(non_local_bound(&ext.0, &known.0, Origin(0), BoundDirection::Upper), Some(Need::Param(1)));
            assert_eq!(non_local_bound(&ext.0, &known.0, Origin(0), BoundDirection::Lower), Some(Need::Param(500)));
            ext.0.push((Origin(501), External::Static));
            known.0.push((Origin(250), Origin(501)));
            assert_eq!(non_local_bound(&ext.0, &known.0, Origin(0), BoundDirection::Lower), Some(Need::Static));
        }
    }

    #[test]
    fn propagate_nested_requirement_handles_late_upper_and_lower_bounds_soundly() {
        let alloc = Alloc::global();
        let ext = [
            (Origin(0), External::Capture(0)),
            (Origin(1), External::Param(0)),
            (Origin(2), External::SigOwner(0)), // 'env
            (Origin(3), External::Late),        // 'scope
            (Origin(4), External::Late),        // 'other_late (unbounded)
            (Origin(5), External::OwnerParam(0)),
            (Origin(6), External::Env),
            (Origin(7), External::Static),
        ];

        // 1. std::thread::scope shape: `'env: 'scope` in `known`.
        // Capture(0): 'scope -> Capture(0): 'env; Param(0): 'scope -> Param(0): 'env.
        let scope_known = [(Origin(2), Origin(3))];
        assert_eq!(
            propagate_nested_requirement(&ext, &scope_known, Origin(0), Origin(3), alloc),
            Some(Requirement { from: Need::Capture(0), into: Need::Sig(0) }),
        );
        assert_eq!(
            propagate_nested_requirement(&ext, &scope_known, Origin(1), Origin(3), alloc),
            Some(Requirement { from: Need::Param(0), into: Need::Sig(0) }),
        );

        // 2. Domination: `'owner: 'env: 'scope` selects minimal `'env`, not `'owner` or `'static`.
        let dom_known = [(Origin(7), Origin(5)), (Origin(5), Origin(2)), (Origin(2), Origin(3))];
        assert_eq!(
            propagate_nested_requirement(&ext, &dom_known, Origin(0), Origin(3), alloc),
            Some(Requirement { from: Need::Capture(0), into: Need::Sig(0) }),
        );

        // 3. Unbounded late region (`for<'a>` with no owner upper bound):
        // `Capture(0): 'a` for all `'a` requires `Capture(0): 'static` (never silently dropped!).
        assert_eq!(
            propagate_nested_requirement(&ext, &scope_known, Origin(0), Origin(4), alloc),
            Some(Requirement { from: Need::Capture(0), into: Need::Static }),
        );
        assert_eq!(
            propagate_nested_requirement(&ext, &scope_known, Origin(1), Origin(4), alloc),
            Some(Requirement { from: Need::Param(0), into: Need::Static }),
        );

        // 4. Ambiguous incomparable upper bounds (`'env: 'scope` AND `'owner: 'scope`, unrelated):
        // stays `None` (conservative `NestedOutlives`).
        let ambig_known = [(Origin(2), Origin(3)), (Origin(5), Origin(3))];
        assert_eq!(propagate_nested_requirement(&ext, &ambig_known, Origin(0), Origin(3), alloc), None);

        // 5. NEGATIVE: `Late -> Owner` with no lower bound returns `None` (so `escapes_closure` emits E0521).
        assert_eq!(propagate_nested_requirement(&ext, &scope_known, Origin(3), Origin(0), alloc), None);
        assert!(blaze_borrow::lower::escapes_closure(&ext, &scope_known, Origin(3), Origin(0), alloc));

        // 6. NEGATIVE: `Late -> Late` with no lower bound on `from` returns `None` (never accepted).
        assert_eq!(propagate_nested_requirement(&ext, &scope_known, Origin(4), Origin(3), alloc), None);
        assert_eq!(propagate_nested_requirement(&ext, &scope_known, Origin(3), Origin(4), alloc), None);

        // 7. NEGATIVE: `Env -> Late` is never promoted when `Env` is not an owner capture.
        assert_eq!(propagate_nested_requirement(&ext, &scope_known, Origin(6), Origin(3), alloc), None);

        // 8. Symmetric lower bound: `'late: 'env` allows `'late: Capture(0)` -> `'env: Capture(0)`.
        let lower_known = [(Origin(4), Origin(2))];
        assert_eq!(
            propagate_nested_requirement(&ext, &lower_known, Origin(4), Origin(0), alloc),
            Some(Requirement { from: Need::Sig(0), into: Need::Capture(0) }),
        );
    }
}
