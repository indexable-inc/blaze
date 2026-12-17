//! A closure's body as its own flow, and an `async fn`'s body with its suspensions (the move and
//! borrow check's two nested forms: wiring/blaze-ladder/borrows-closures-async-1.md).
//!
//! The Reference, "Closure expressions": "A closure expression ... captures variables from the
//! environment"; "Capture modes": "The compiler prefers to capture a closed-over variable by
//! immutable borrow, followed by unique immutable borrow, by mutable borrow, and finally by
//! move"; "Closure types": the closure is "roughly" a struct of its captures, and "Call traits
//! and coercions": an `Fn` closure's body reads its environment through `&self`, an `FnMut`'s
//! through `&mut self`, an `FnOnce`'s owns it (`self`). The owner's side (each capture a borrow
//! or a move at the closure expression, held in the closure value's own positions, so live as
//! long as the value) is the lowering's `closure_value`; this module lowers the BODY, the type
//! checker's capture rows (`Checked::captures`) and the closure's settled kind
//! (`Checked::closures`) deciding each capture's argument:
//!
//! - by reference (`ByRef`, `ByMutRef`): an argument `&T` / `&mut T`, and the captured variable
//!   is the place `*arg` (the same form an async block's body takes, coroutine.rs `run_async`);
//! - by value in an `FnOnce` closure: an argument `T`, the variable itself, moved and dropped as
//!   the body's own;
//! - by value in an `Fn` or `FnMut` closure: an argument `&T` or `&mut T` to the environment's
//!   field, the variable the place `*arg`: a move out of it is a move out of a place behind a
//!   reference (E0507, "cannot move out of a captured variable in an `Fn(Mut)` closure"), and it
//!   is not dropped by a call.
//!
//! The closure's parameters follow the captures as arguments; its return place is the
//! signature's output, the body's value assigned to it. Every position is a placeholder. Known
//! among them: each argument's implied bounds (`&'a T` is well formed only when `T: 'a`, the
//! Reference, "Lifetime bounds"), and that two positions the expecting clause binds to one
//! variable are one region. A relation the body needs beyond these is the owner's to prove (its
//! closure requirements, the NLL RFC, "Closures"): [`lower_closure_external`] says what each
//! placeholder is in the owner ([`External`]); an outlives result between two of the closure
//! VALUE's positions (or `'static`) becomes a [`Requirement`] the owner's flow emits at the
//! closure expression ([`crate::lower::Facts::closure_requirements`]); one that names the
//! environment's reference, a region the expecting clause binds, or a signature not read
//! ([`requirement`] gives `None`) is still filed as a refusal, never as a finding.
//!
//! THE SIGNATURE'S REGIONS (D148, docs/plan/design/flow.md "Lifetimes are produced once and
//! carried beside the types", piece L5). The type check records WHERE a closure's signature was
//! expected from (`Checked::closures` column 4, `SigFrom`), never a copy of regions; this module
//! reads the region column of the expecting clause (`Lower::sig_slots`):
//!
//! - a slot the clause's `for<..>` binds (`Late`, `Fn(&T)`'s elided input and its output) is a
//!   UNIVERSAL region of the closure's body ([`SigSlot::Late`], [`External::Late`]): the body
//!   must hold for every choice of it, and a relation it needs on it is refused, never pushed
//!   on the owner (rustc reports those inside the closure: "borrowed data escapes");
//! - every other position of a clause's part (under a type parameter of the clause, a
//!   lifetime parameter of the callee, `'static`), and the output of a signature no clause
//!   expected, is the OWNER's: a position of the closure VALUE after its captures'
//!   ([`SigSlot::Owner`], [`External::SigOwner`], [`Need::Sig`]), one region per closure value,
//!   as rustc's closure type carries its signature's free regions in its substs. The owner ties
//!   them where it uses the value: a direct call relates each argument and the result with them
//!   (`Lower::closure_call_sig`, callee_value.rs); a generic call that takes the closure as a
//!   type argument relates them with the call's other type arguments and the regions the
//!   callee's clauses write (`Lower::tie_closure_sigs`, generic_call.rs), a superset of the
//!   clause's own relation (more demanded, never less) since the column holds no type;
//! - the inputs of a signature no clause expected (written, inferred, or a trait object's or a
//!   fn pointer's, not read yet) are universal, each a region of its own: a written elided
//!   `&T` is bound per call (rustc: late-bound), and the type check does not hold which
//!   inferred region a call this body does not see may choose.
//!
//! A requirement on an owner position holds only where every call binds the position to the
//! value's region. Where a call may not (a callee with a binder clause the closure was not
//! expected by, a coercion to a trait object or a fn pointer, an opaque return type) a closure
//! with such a requirement is refused by name (`Form::ClosureSigHigherRanked`,
//! `Form::ClosureSigErased`), never accepted.
//!
//! A by-reference capture is a borrow made at the closure expression whose reference is a
//! position of the closure value (lib.rs `closure_value`), so the loan is live wherever the
//! VALUE is: `let read = || v; v = 1; read();` is E0506 at `v = 1` (the call reads the value).
//!
//! An `async fn` (the Reference, "Async functions": "an async fn ... returns a future"; its body
//! runs when the future is polled, its parameters moved into it): the fn's body lowered as a fn
//! body, `.await` allowed in it (coroutine.rs `await_done`: each a suspension whose loans stay
//! live through it), the return place the written output.
//!
//! No recursion: the walk is the lowering's task stack.

use blaze_flow::flow::{FlowBuilder, Local, Origin, Place};
use blaze_flow::ScratchVec;
use blaze_own::{BTreeMap, BTreeSet, Vec};
use blaze_typeck::{BodyView, CaptureKind, Checked, ClosureKind, Expr, ExprId, ItemKey, Mutbl, PNode, PTy, PatId, SigFrom};
use core::alloc::Allocator;

use crate::lower::one_call::Production;
use crate::lower::{At, ClosureSigWhy, Facts, Form, Lower, LowerFacts, Lowered, MOST_POSITIONS, Refusal, Region, Task, TyD, Val, range_of};

/// The body of closure `closure` (an `Expr::Closure` of `body`, not `async`) as its own flow:
/// its captures, then its parameters, as the arguments (the module doc).
pub fn lower_closure<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    closure: ExprId,
    facts: &F,
    alloc: A,
) -> Result<Lowered<A>, Refusal> {
    lower_closure_external(body, ck, closure, facts, alloc).map(|c| c.lowered)
}

pub use blaze_typeck::borrow_air::{External, Need, Requirement, requirement};

/// What one position of a closure's signature (its inputs' positions, then its output's, as
/// `Lower::npos` lays each) is (`Lower::sig_slots`, the module doc).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SigSlot {
    /// The owner's: position `k` among the value's signature positions.
    Owner(u32),
    /// Universal: `Some((binder, var))` a variable of the expecting clause's binder (two
    /// positions of one variable are one region), `None` a region of its own.
    Late(Option<(u32, u32)>),
    /// Explicitly written `'static` on a closure parameter (`|lock: &'static str|`).
    Static,
    /// Bound by an inner higher-ranked binder inside a parameter or output type (such as
    /// `dyn for<'d> FnMut(&'d dyn Display)` or `for<'d> fn(&'d T)`), NOT by the closure's own
    /// call binder: laid as an existential origin in the closure body, like `universal(Late)` in
    /// a top-level fn.
    InnerBound(u32, u32),
}

/// How `PNode::Param(p)` inside a declared head-table type in `lay_sig_typed` / `normalize_sig_alias`
/// maps into `self.body.owner`'s type table (`self.tys`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum SigEnv {
    /// No type-parameter environment available.
    None,
    /// Callee or impl generic arguments in `self.tys` (index `p` gives the body type for `Param(p)`).
    List(blaze_typeck::List),
    /// Already in `self.body.owner`'s own `Param(p)` numbering (from an owner `ExProj` where-clause).
    OwnerIdentity,
}

/// A closure's flow and what each of its placeholders stands for in the owner.
pub struct ClosureFlow<A: Allocator + Copy> {
    pub lowered: Lowered<A>,
    /// `(placeholder, what it stands for)`, one row per placeholder the walk made.
    pub externals: Vec<(blaze_flow::flow::Origin, External), A>,
}

/// Whether an outlives result `from: into` of a closure's flow is rustc's E0521, "borrowed data
/// escapes outside of closure". `from` must be a region the expecting clause's `for<..>` binds
/// ([`External::Late`]): it is chosen per call, so it may be shorter than any region the owner
/// names. `into` must be a region the owner names: a capture's, a signature position the owner
/// binds, or `'static`. rustc (region_infer `try_propagate_universal_region_error`) moves such a
/// result to the owner only through a non-local region the local one is known to outlive
/// (`non_local_lower_bound`); with none, it is an error in the closure. `known` is the flow's
/// stated relations (`Flow::known`, `(a, b)` for `a: b`). A `from` known to outlive some owner
/// region is not this: that move is not made here, and the caller refuses it by name. The walk
/// visits each origin of `known` at most once.
///
/// Example: `fn on<F: FnMut(&dyn E)>(f: F)` and `on(|e| { keep = Some(e); })` with a captured
/// `keep: Option<&dyn E>`: `e`'s region (Late) must outlive the capture's. Nothing states it, so
/// this is E0521 (tempo's shape: front2_closure_sigs.rs `user_keeps`).
pub fn escapes_closure<A: Allocator>(
    externals: &[(Origin, External)],
    known: &[(Origin, Origin)],
    from: Origin,
    into: Origin,
    alloc: A,
) -> bool {
    let end = |o: Origin| externals.iter().find(|(x, _)| *x == o).map(|&(_, w)| w);
    let owner_names = |w: Option<External>| {
        matches!(w, Some(External::Capture(_) | External::SigOwner(_) | External::Static | External::OwnerParam(_) | External::Param(_) | External::DynPlaceholder(_)))
    };
    if end(from) != Some(External::Late) || !owner_names(end(into)) {
        return false;
    }
    let Some(&(_, first)) = known.iter().find(|&&(a, _)| a == from) else {
        return true;
    };
    if owner_names(end(first)) {
        return false;
    }
    if known.len() == 1 {
        return true;
    }
    // Sparse origin IDs. Keep the first external for each origin, just as `end` does.
    let mut states: BTreeMap<Origin, (bool, bool), &A> = BTreeMap::new_in(&alloc);
    for &(o, w) in externals {
        states.entry(o).or_insert((owner_names(Some(w)), o == from));
    }
    let mut edges = ScratchVec::with_capacity_in(known.len(), &alloc);
    edges.extend_from_slice(known);
    edges.sort_unstable_by_key(|&(a, _)| a);
    let mut todo = crate::lower::SmallStack::<Origin, 16, _>::new_in(&alloc);
    todo.push(from);
    while let Some(cur) = todo.pop() {
        let start = edges.partition_point(|&(a, _)| a < cur);
        for &(a, b) in &edges.as_slice()[start..] {
            if a != cur {
                break;
            }
            let (owner, reached) = states.entry(b).or_insert((false, false));
            if *owner {
                return false;
            }
            if !*reached {
                *reached = true;
                todo.push(b);
            }
        }
    }
    true
}

/// [`lower_closure`], with what each placeholder of the flow stands for in the owner
/// ([`ClosureFlow::externals`]), so the flow's outlives results among its captures become the
/// owner's requirements ([`requirement`]).
pub fn lower_closure_external<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    closure: ExprId,
    facts: &F,
    alloc: A,
) -> Result<ClosureFlow<A>, Refusal> {
    lower_closure_with_override(body, ck, closure, None, facts, alloc)
}

/// [`lower_closure_external`], overriding the closure's call kind to `kind` (for example,
/// `ClosureKind::FnOnce` when the enclosing call consumes the closure strictly as `FnOnce` even
/// though `blaze-typeck` inferred `FnMut` because captures are only reborrowed).
pub fn lower_closure_with_kind<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    closure: ExprId,
    kind: ClosureKind,
    facts: &F,
    alloc: A,
) -> Result<ClosureFlow<A>, Refusal> {
    lower_closure_with_override(body, ck, closure, Some(kind), facts, alloc)
}

/// [`lower_closure_external`] lowered as `FnOnce::call_once(self)` regardless of `Checked::closures`'
/// inferred kind: `ByValue` captures become owned argument locals (dropped at closure exit, so
/// returning a reference to a capture local itself is still rejected as a dangling local borrow,
/// while reborrowing `&mut *captured_ref` keeps its capture lifetime without `External::Env`).
pub fn lower_closure_as_fn_once<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    closure: ExprId,
    facts: &F,
    alloc: A,
) -> Result<ClosureFlow<A>, Refusal> {
    lower_closure_with_kind(body, ck, closure, ClosureKind::FnOnce, facts, alloc)
}

fn lower_closure_with_override<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    closure: ExprId,
    kind_override: Option<ClosureKind>,
    facts: &F,
    alloc: A,
) -> Result<ClosureFlow<A>, Refusal> {
    let range = range_of(body, closure);
    let (mut l, mut externals) = closure_walk(
        body, ck, closure, kind_override, facts, facts.from_trait(), facts.call_arguments().0, false, alloc,
    )?;
    l.export_universals(&mut externals);
    for (&ord, &o) in l.dyn_bound_placeholders.iter() {
        externals.push((o, External::DynPlaceholder(ord)));
    }
    let stats = l.stats;
    let flow = l.take_flow(range)?;
    l.verify_copy_unknown(&flow)?;
    let params = core::mem::replace(&mut l.param_origs, Vec::new_in(alloc));
    Ok(ClosureFlow { lowered: Lowered { flow, stats, params, coarse: l.coarse.get() }, externals })
}

/// Closure `closure`'s body lowered as [`lower_closure_external`] lowers it (its settled kind,
/// production's call rule), with the linearity check's tables kept (linear.rs `check_linear`,
/// as coroutine.rs `lower_async_linear` keeps an `async fn`'s): the lowering and its flow.
pub(crate) fn lower_closure_linear<'b, 'c, A: Allocator + Copy, F: Facts>(
    body: &'b BodyView<'b>,
    ck: &'c Checked<'c>,
    closure: ExprId,
    facts: &'b F,
    alloc: A,
) -> Result<(blaze_own::Box<Lower<'b, 'c, F, A, Production>, A>, blaze_flow::flow::Flow<A>), Refusal> {
    let range = range_of(body, closure);
    let (mut l, _) = closure_walk(body, ck, closure, None, facts, None, &[], true, alloc)?;
    let flow = l.take_flow(range)?;
    Ok((l, flow))
}

/// The walk of closure `closure`'s body (`Lower::run_closure`), the lowering kept with its flow
/// still in its builder, and what each capture's and signature position's placeholder stands for
/// in the owner. `lin`: the linearity check's tables on (`Lower::lin`).
#[expect(clippy::type_complexity, reason = "the kept lowering and its externals")]
#[expect(clippy::too_many_arguments, reason = "closure walk parameters")]
fn closure_walk<'b, 'c, A: Allocator + Copy, F: Facts>(
    body: &'b BodyView<'b>,
    ck: &'c Checked<'c>,
    closure: ExprId,
    kind_override: Option<ClosureKind>,
    facts: &'b F,
    from_trait: Option<ItemKey>,
    bindings: &'b [blaze_typeck::CallArgBinding],
    lin: bool,
    alloc: A,
) -> Result<(blaze_own::Box<Lower<'b, 'c, F, A, Production>, A>, Vec<(Origin, External), A>), Refusal> {
    let range = range_of(body, closure);
    let Some(&Expr::Closure { is_async, params, body: inner, .. }) = body.exprs.get(closure.ix()) else {
        return Err(Refusal { form: Form::Malformed, range });
    };
    if is_async {
        return Err(Refusal { form: Form::AsyncClosure, range });
    }
    let params: &[PatId] = match Lower::<F, A, Production>::indexed_slice(body.pat_lists, params) {
        Some(p) => p,
        None => return Err(Refusal { form: Form::Malformed, range }),
    };
    let row = super::first_row(ck.closures.column::<0>(), closure);
    let kind = match kind_override {
        Some(k) => k,
        None => match row.and_then(|i| ck.closures.column::<1>().get(i)) {
            Some(&k) => k,
            None => return Err(Refusal { form: Form::Malformed, range }),
        },
    };
    // The closure's signature as the type check settled it (`Checked::closures`: a fn pointer
    // type, its inputs then its output; typeck rules/closure.rs `expr_closure`): each
    // parameter's type BEFORE its pattern's peels. `pat_ty` of a parameter pattern is the type
    // after them (`|(it, _)|` met by `&&(K, V)` records `(K, V)`), so a flow local of that
    // type peels nothing and every binding below it was refused `BindingMode` (census 1118).
    let sig = match row.and_then(|i| ck.closures.column::<2>().get(i)) {
        Some(&s) => s,
        None => return Err(Refusal { form: Form::Malformed, range }),
    };
    let tys = ck.types.view();
    let Ok(PNode::FnPtr(l, _)) = tys.node(sig) else {
        return Err(Refusal { form: Form::Malformed, range });
    };
    let Ok(all) = tys.list(l) else { return Err(Refusal { form: Form::Malformed, range }) };
    let Some((&output, inputs)) = all.split_last() else {
        return Err(Refusal { form: Form::Malformed, range });
    };
    if inputs.len() != params.len() {
        return Err(Refusal { form: Form::Malformed, range });
    }
    let Some(row) = row else { return Err(Refusal { form: Form::Malformed, range }) };
    let mut l = Lower::new_nested(body, ck, facts, inner, alloc);
    l.inherit_call_bindings(bindings);
    l.from_trait = from_trait;
    if lin {
        l.lin = Some(crate::lower::linear::Hooks::new_in(alloc));
    }
    let mut externals: Vec<(Origin, External), A> = Vec::new_in(alloc);
    l.run_closure(closure, row, inner, params, (inputs, output), kind, &mut externals)?;
    Ok((l, externals))
}

/// The body of an `async fn` (`BodyView::coroutine` is `Some`) as its own flow, its `.await`s
/// suspensions (the module doc). A body that is not an `async fn`'s is refused as malformed:
/// [`crate::lower::lower`] takes it.
pub fn lower_async_fn<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    alloc: A,
) -> Result<Lowered<A>, Refusal> {
    let range = range_of(body, body.root);
    if body.coroutine.is_none() {
        return Err(Refusal { form: Form::Malformed, range });
    }
    let mut l: blaze_own::Box<Lower<'_, '_, F, A, Production>, A> = Lower::new(body, ck, facts, alloc);
    let (bindings, specs) = facts.call_arguments();
    l.set_call_bindings(bindings, specs)?;
    l.check_nested_plans(true)?;
    l.from_trait = facts.from_trait();
    l.async_root = Some(body.root);
    l.run()?;
    let suspends = l.points.len();
    let stats = l.stats;
    let flow = l.take_flow(range)?;
    l.verify_copy_unknown(&flow)?;
    let counted = flow.stmts.iter().filter(|s| matches!(s.kind, blaze_flow::flow::StmtKind::Suspend { .. })).count();
    if counted != suspends {
        return Err(Refusal { form: Form::Malformed, range });
    }
    let params = core::mem::replace(&mut l.param_origs, Vec::new_in(alloc));
    Ok(Lowered { flow, stats, params, coarse: l.coarse.get() })
}

impl<F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'_, '_, F, A, R> {
    /// A parameter's column and its captured value must have the same pre-order slot layout.
    /// Compare the entire tree before publishing any equality. In particular a projection
    /// can normalize to a reference with the same slot count but unrelated lifetimes.
    fn capture_input_matches(&self, declared: PTy, value: PTy, e: ExprId) -> Result<bool, Refusal> {
        let heads = self.facts.region_tys().unwrap_or(self.tys);
        let mut left = ScratchVec::new_in(self.alloc);
        let mut right = ScratchVec::new_in(self.alloc);
        left.push(declared);
        right.push(value);
        // Every descent spends a step, bounding depth and total work without recursion.
        let mut remaining = MOST_POSITIONS - 1;
        while let Some(d) = left.pop() {
            let Some(b) = right.pop() else { return Ok(false) };
            let dn = self.head_node(d, e)?;
            let bn = self.node(b, e)?;
            // Handles (including array lengths and pattern ranges) refer to different
            // tables. Compare only the constructor here, then all children in lockstep.
            if blaze_typeck::node_shape(dn) != blaze_typeck::node_shape(bn) {
                return Ok(false);
            }
            let children = match dn {
                PNode::Alias { .. } | PNode::Opaque(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::FnDef(..) | PNode::Closure { .. }
                | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Infer | PNode::Error => return Ok(false),
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                | PNode::Str | PNode::Never | PNode::Foreign(..) | PNode::Param(..) | PNode::ConstParam(..) => 0,
                PNode::ConstValue { .. } | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Slice(..) => 1,
                PNode::Array(..) => 2,
                PNode::Pat(_, l) => l.len.saturating_add(1),
                PNode::Tuple(l) | PNode::Union(l) | PNode::Record(_, l) | PNode::Adt(_, l) | PNode::FnPtr(l, _) => l.len,
            };
            let Some(next) = remaining.checked_sub(children) else { return self.refuse(Form::Bound, e) };
            remaining = next;
            heads.children_of(dn, &mut left).map_err(|cause| {
                Refusal::failure(self.body.owner, range_of(self.body, e), crate::lower::LowerCause::CaptureDeclared { node: d, cause })
            })?;
            self.tys.children_of(bn, &mut right).map_err(|cause| {
                Refusal::failure(self.body.owner, range_of(self.body, e), crate::lower::LowerCause::CaptureValue { node: b, cause })
            })?;
            if left.len() != right.len() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The walk of closure `closure`'s body `inner`: as `run`, with the captures then the
    /// parameters as the arguments and the signature's output as the return place.
    /// `row`: the closure's row of `Checked::closures`; `sig`: the parameters' types and the
    /// output from the closure's signature; `externals` receives what each capture's,
    /// parameter's and return place's placeholder stands for in the owner ([`External`]).

    fn run_closure(
        &mut self,
        closure: ExprId,
        row: usize,
        inner: ExprId,
        params: &[PatId],
        sig: (&[PTy], PTy),
        kind: ClosureKind,
        externals: &mut Vec<(Origin, External), A>,
    ) -> Result<(), Refusal> {
        let (inputs, output) = sig;
        let ck = self.ck;
        self.env_now.clear();
        self.captures_index.clear();
        self.field_places.clear();
        for f in crate::lower::grain::capture_fields(ck, closure) {
            self.env_now.push(f);
        }
        let Ok(nu) = u32::try_from(self.env_now.len()) else { return self.refuse(Form::Bound, closure) };
        let Ok(np) = u32::try_from(params.len()) else { return self.refuse(Form::Bound, closure) };
        let Some(locals) = nu.checked_add(np).and_then(|n| n.checked_add(1)) else {
            return self.refuse(Form::Bound, closure);
        };
        self.b = FlowBuilder::new_in(locals, locals - 1, self.alloc);
        self.nargs = locals - 1;
        self.start_body();
        // The next position of the closure value (`External::Capture`).
        let mut value_at = 0u32;
        for k in 0..self.env_now.len() {
            let f = self.env_now[k];
            let cap = f.how;
            let l = Local(1 + to_u32(k));
            let (through, env) = Self::field_through(cap, kind);
            let Ok(first) = u32::try_from(self.origs.len()) else { return self.refuse(Form::Bound, closure) };
            self.bind_upvar(closure, to_u32(k), f, through)?;
            let Ok(made) = u32::try_from(self.origs.len()) else { return self.refuse(Form::Bound, closure) };
            // A by-value capture reached through `&'env self` has the environment's reference
            // first and no position of the value for it; a `&mut` capture of an `FnMut` has its
            // reference at the value's position, but reaches it only for `'env`: neither is a
            // region the owner can state a requirement on.
            let by_value_env = env && cap == CaptureKind::ByValue;
            for o in first..made {
                let what = if env && o == first {
                    External::Env
                } else {
                    let Some(offset) = (o - first).checked_sub(u32::from(by_value_env)) else { return self.refuse(Form::Malformed, closure) };
                    let Some(index) = value_at.checked_add(offset) else { return self.refuse(Form::Bound, closure) };
                    External::Capture(index)
                };
                externals.push((self.origs[to_usize(o)], what));
            }
            // If this whole capture is an unmodified direct parameter of the enclosing owner,
            // equate its capture origin slots to the owner signature's universal regions so
            // region-aware `Copy` checks (`InstCopy::IfOutlives`) inside the closure body see
            // the owner's proven outlives bounds (e.g. `T: 'a` on `OutlivesToken<'a, T>`).
            // Every borrowed access wraps T. Even when the wrapper is a Capture rather
            // than Env it belongs to the closure, never to the owner's input type.
            let Some(val_start) = first.checked_add(u32::from(through.is_some())) else { return self.refuse(Form::Bound, closure) };
            let Some(val_len) = made.checked_sub(val_start) else { return self.refuse(Form::Malformed, closure) };
            let Some(t) = self.local_ty.get(1 + k).map(|local| local.ty) else { return self.refuse(Form::Malformed, closure) };
            let direct = val_len != 0 && f.is_whole() && self.local_is_immutable(f.base);
            let owner_input = direct.then(|| self.owner_param(f.base)).flatten().and_then(|ix| {
                let Ok(param) = u32::try_from(ix) else { return None };
                let Ok(sig) = self.facts.sig(self.body.owner) else { return None };
                Some((param, sig, sig.input(param)?))
            });
            if let Some((param32, own_sig, in_slots)) = owner_input {
                if in_slots.len() == to_usize(val_len)
                    && self.npos(t, closure)? == val_len
                    && self.capture_input_matches(self.sig_declared(own_sig, param32, closure)?, t, closure)?
                {
                    for (j, &reg) in in_slots.iter().enumerate() {
                        if matches!(reg, Region::Static | Region::Param(_)) {
                            let cap_o = self.origs[to_usize(val_start) + j];
                            let u = self.universal(reg);
                            self.b.known(cap_o, u);
                            self.b.known(u, cap_o);
                        }
                    }
                }
            }
            let Some(width) = (made - first).checked_sub(u32::from(by_value_env)) else { return self.refuse(Form::Malformed, closure) };
            let Some(next) = value_at.checked_add(width) else { return self.refuse(Form::Bound, closure) };
            value_at = next;
            self.vars.push(l);
        }
        if let Ok(outlives) = self.facts.regions().outlives(self.body.owner) {
            for &ov in outlives {
                let blaze_typeck::region_facts::Outlives::Region { long, short } = ov else { continue };
                if matches!(long, Region::Static | Region::Param(_))
                    && matches!(short, Region::Static | Region::Param(_))
                {
                    let ol = self.universal(long);
                    let os = self.universal(short);
                    self.b.known(ol, os);
                }
            }
        }
        let upvar_origins = self.origs.len();
        // What each signature position is (the module doc, THE SIGNATURE'S REGIONS). Computed
        // before creating parameter and return locals so inner higher-ranked binder slots
        // (`SigSlot::InnerBound`, e.g. `dyn for<'d> FnMut(&'d dyn Display)`) receive existential
        // origins instead of rigid placeholders.
        let mut slots: ScratchVec<SigSlot, A> = ScratchVec::new_in(self.alloc);
        self.sig_slots(row, closure, &mut slots)?;
        // Rust takes the closure's signature from the expecting object's (rustc
        // `deduce_closure_signature` on `ty::Dynamic`): only the regions its `for<..>` binds
        // (written, or elided in `Fn(&T)`) are chosen per call; a lifetime it names (`dyn
        // Fn(&S<'a>)`'s `'a`) is the owner's, one region for every call. `sig_slots` reads the
        // object from a `let`'s written type (the ZIR conversion's record, `let_sig_recorded`:
        // blaze-remote cmd.rs `let connect: Connect<'_, '_, 'a> = &mut |settings| ..`), or
        // from a struct field, a call's argument or the owner's signature
        // (`object_expectation`). With neither, it laid every input per call, which may make a
        // false "borrowed data escapes": that stricter reading is named (as is a `let`'s `'_`
        // laid per call, `object_sig_unread`), so a finding it may have made refuses the body
        // by that name. Here, in the closure's own lowering only: the owner's flow relates no
        // per-call position, so the reading makes no finding there.
        if slots.iter().any(|s| matches!(s, SigSlot::Late(_))) && self.object_sig_unread(row, inputs.len(), closure) {
            self.coarse_step(Form::ClosureObjectSigUnread, closure);
        }
        let (_, _, total) = self.sig_counts(inputs, output, closure)?;
        let expected_sig_npos = to_usize(total);
        if slots.len() != expected_sig_npos {
            return self.refuse(Form::SigPositionsUnaligned { positions: expected_sig_npos, regions: slots.len(), site: crate::lower::SigSite::ClosureSlots }, closure);
        }
        let mut inner_bound = BTreeMap::new_in(self.alloc);
        let mut slot_at = 0usize;
        // The parameters: their types in the closure's signature (before their patterns'
        // peels; `lower_closure_external`), each non-`InnerBound` position a placeholder.
        for (i, &p) in params.iter().enumerate() {
            let t = match inputs.get(i) {
                Some(&t) => TyD::of(t),
                None => return self.refuse_pat(Form::Malformed, p),
            };
            let n = to_usize(self.npos_d(t, closure)?);
            let l = Local(1 + nu + to_u32(i));
            let Some(param_slots) = slots.get(slot_at..slot_at + n) else {
                return self.refuse(Form::SigPositionsUnaligned { positions: slot_at + n, regions: slots.len(), site: crate::lower::SigSite::ClosureSlots }, closure);
            };
            self.new_closure_sig_local(t, l, param_slots, &mut inner_bound, closure)?;
            slot_at += n;
            self.vars.push(l);
        }
        // The return place: the signature's output (the body's value is assigned to it at
        // `RootEnd`, related by `assign_val`; a coercion of the value to the output is the
        // relation's, all positions made equal where the shapes differ). Its positions are the
        // signature's after the inputs', as `sig_slots` lays them.
        let out_n = to_usize(self.npos(output, closure)?);
        let Some(out_slots) = slots.get(slot_at..slot_at + out_n) else {
            return self.refuse(Form::SigPositionsUnaligned { positions: slot_at + out_n, regions: slots.len(), site: crate::lower::SigSite::ClosureSlots }, closure);
        };
        self.new_closure_sig_local(TyD::of(output), Local(0), out_slots, &mut inner_bound, closure)?;
        let all = self.origs.len();
        if slots.len() != all - upvar_origins {
            return self.refuse(Form::SigPositionsUnaligned { positions: all - upvar_origins, regions: slots.len(), site: crate::lower::SigSite::ClosureSlots }, closure);
        }
        let mut late = BTreeMap::new_in(self.alloc);
        for (j, &s) in slots.iter().enumerate() {
            let o = self.origs[upvar_origins + j];
            match s {
                SigSlot::Owner(k) => externals.push((o, External::SigOwner(k))),
                SigSlot::Late(_) => externals.push((o, External::Late)),
                SigSlot::Static => externals.push((o, External::Static)),
                SigSlot::InnerBound(..) => {}
            }
            if s == SigSlot::Static {
                let st = self.universal(Region::Static);
                self.b.known(o, st);
                self.b.known(st, o);
            }
            // Bidirectional edges to the first occurrence establish the same
            // equivalence class as a clique, even for a wide repeated binder.
            if let SigSlot::Late(Some(var)) = s {
                let p = *late.entry(var).or_insert(o);
                if p != o {
                    self.b.known(o, p);
                    self.b.known(p, o);
                }
            }
        }
        // Each argument's and the return place's implied bounds (`&'r T` implies both inner
        // lifetimes outlive `'r` and inner type parameters `P: 'r`, RFC 1214). Skip existential
        // inner-binder positions (`SigSlot::InnerBound`): they are bound inside `dyn`/`fn`, not
        // free lifetimes of the enclosing reference.
        let is_inner_bound = |orig_idx: usize| -> bool {
            orig_idx >= upvar_origins && matches!(slots.get(orig_idx - upvar_origins), Some(SigSlot::InnerBound(..)))
        };
        let mut ranges: ScratchVec<(u32, u32), A> = ScratchVec::new_in(self.alloc);
        for l in 0..=self.nargs {
            let (Some(&(start, len)), Some(&t)) = (self.local_origs.get(to_usize(l)), self.local_ty.get(to_usize(l))) else {
                return self.refuse(Form::Malformed, closure);
            };
            self.ref_ranges(t, closure, &mut ranges)?;
            self.signature_record_ref_ranges(start, len, &mut ranges, is_inner_bound, closure)?;
            self.ref_param_implied(t, start, closure)?;
        }
        // The parameters' patterns, bound as a fn body's are.
        for (i, &p) in params.iter().enumerate() {
            let l = Local(1 + nu + to_u32(i));
            let Some(&ty) = self.local_ty.get(to_usize(l.0)) else { return self.refuse(Form::Malformed, closure) };
            self.bind_argument(p, l, ty)?;
        }
        self.tasks.push(Task::RootEnd(inner));
        self.tasks.push(Task::Eval(inner, false));
        self.drain_tasks(closure)
    }

    /// Creates a closure parameter or return local whose origins follow `sig_slots`: rigid
    /// placeholders for closure-bound / owner / `'static` slots, and shared existential origins
    /// for inner higher-ranked binder slots (`SigSlot::InnerBound`).
    fn new_closure_sig_local(
        &mut self,
        t: TyD,
        l: Local,
        sig_slots: &[SigSlot],
        inner_bound: &mut BTreeMap<(u32, u32), Origin, A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let n = self.npos_d(t, e)?;
        let mut live_mask = core::mem::replace(&mut self.live_mask_scratch, ScratchVec::new_in(self.alloc));
        let mask_res = if n > 0 {
            self.origin_live_mask(t, &mut live_mask, e)
        } else {
            Ok(())
        };
        if let Err(err) = mask_res {
            self.live_mask_scratch = live_mask;
            return Err(err);
        }
        let start = self.origin_start(n, e)?;
        for k in 0..to_usize(n) {
            let o = match sig_slots.get(k).copied() {
                Some(SigSlot::InnerBound(binder, var)) => {
                    if let Some(&prev) = inner_bound.get(&(binder, var)) {
                        prev
                    } else {
                        let fresh = self.b.origin(false);
                        inner_bound.insert((binder, var), fresh);
                        self.inner_bound_origs.push(fresh);
                        fresh
                    }
                }
                Some(SigSlot::Owner(_) | SigSlot::Late(_) | SigSlot::Static) | None => self.b.origin(true),
            };
            self.push_local_origin(l, o, &live_mask, k);
        }
        self.live_mask_scratch = live_mask;
        self.set_local(l, t, start, n);
        let identity = match l {
            Local(0) => crate::lower::Identity::Return,
            a => crate::lower::Identity::Arg(a.0),
        };
        self.name_local(l, identity);
        Ok(())
    }
}

/// One structural step in an outer-to-inner path from an aggregate/container root down to an
/// expected `PNode::Dynamic` trait object. Active paths are stacks with the outermost
/// step last, so walking to a parent never shifts the entire path. Prefixes from
/// declared types and dereference lists are in traversal order (outermost first).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DynPathStep {
    RefInner,
    PtrInner,
    SliceElem,
    ArrayElem,
    TupleElem(u32),
    AdtArg(u32),
}

/// Direct parent and the child's first field, argument, tuple element or arm-body index.
/// Only shared expressions need extra edges. Local-use indexing is lazy because most
/// closure signatures never need to follow a deferred value through aliases.
pub(super) struct ExprParents<A: Allocator> {
    direct: ScratchVec<(u32, u32), A>,
    extra: ScratchVec<(ExprId, ExprId), A>,
    uses: core::cell::OnceCell<ScratchVec<(PatId, ExprId), A>>,
    statements: core::cell::OnceCell<ScratchVec<(ExprId, u32, blaze_typeck::StmtId), A>>,
}

/// Whether a slot of a clause's column is one its `for<..>` binds.
fn is_late(r: &Region) -> bool {
    matches!(r, Region::Late { .. })
}

/// A type node's kind, for a refusal that names two nodes ([`ClosureSigWhy::Shape`]).
pub(crate) fn node_kind(n: PNode) -> &'static str {
    match n {
        PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never => "scalar",
        PNode::Tuple(_) => "tuple",
        PNode::Record(..) => "record",
        PNode::Union(_) => "union",
        PNode::Ref(..) | PNode::OutRef(_) => "ref",
        PNode::Ptr(..) => "ptr",
        PNode::Array(..) => "array",
        PNode::Slice(_) => "slice",
        PNode::Pat(..) => "pattern type",
        PNode::Adt(..) => "adt",
        PNode::Foreign(_) => "extern type",
        PNode::FnDef(..) => "fn item",
        PNode::FnPtr(..) => "fn ptr",
        PNode::Closure { .. } => "closure",
        PNode::Future(..) | PNode::Coroutine { .. } => "future",
        PNode::Param(_) => "param",
        PNode::Alias { .. } => "projection",
        PNode::Opaque(..) => "opaque",
        PNode::Dynamic(_) => "dyn",
        PNode::ConstValue { .. } | PNode::ConstParam(_) => "const",
        PNode::Infer => "infer",
        PNode::Error => "error",
        PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) => "clause",
    }
}

impl<'b, 'c, F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'b, 'c, F, A, R> {
    fn sig_counts(&self, inputs: &[PTy], output: PTy, e: ExprId) -> Result<(u32, u32, u32), Refusal> {
        let mut nin = 0u32;
        for &t in inputs {
            let Some(next) = nin.checked_add(self.npos(t, e)?) else { return self.refuse(Form::Bound, e) };
            nin = next;
        }
        let nout = self.npos(output, e)?;
        let Some(total) = nin.checked_add(nout) else { return self.refuse(Form::Bound, e) };
        Ok((nin, nout, total))
    }

    /// What each position of the signature of closure row `row` (`Checked::closures`) is, into
    /// `out`: its inputs' positions, then its output's, each as `npos` counts it (the module
    /// doc, THE SIGNATURE'S REGIONS).
    ///
    /// - Expected by a clause (`SigFrom::Clause`): the inputs are aligned with the trait
    ///   clause's `Args` (its column's child 1), the output with the projection clause's term
    ///   (child 2). A part whose slots hold no binder region is the owner's whole (every region
    ///   of it is the callee's parameter, `'static`, or a type parameter's instance, which the
    ///   call fixes). A part with a binder region is aligned one slot per position, which holds
    ///   only when no type parameter of the clause holds a position of it (then the counts are
    ///   equal); else refused by name (`Form::ClosureSigUnaligned`), never guessed. An output
    ///   no projection clause of the use names is the owner's.
    /// - Otherwise (written, inferred, expected by a trait object or a fn pointer): every
    ///   input position universal, each a region of its own (a written elided `&T` is one
    ///   bound per call, and a call this body does not see may choose any region for one the
    ///   type check inferred), every output position the owner's. For a trait object whose
    ///   expecting type was not found, that is the stricter reading, noted
    ///   (`Form::ClosureObjectSigUnread`).
    /// - Expected by a fn pointer or a trait object a `let` writes (the ZIR conversion's record under
    ///   `(closure, u32::MAX)`, [`Self::let_sig_recorded`]): each position as the record says
    ///   ([`Self::lay_let_sig_part`]), the object's read before `object_expectation`'s.
    pub(crate) fn sig_slots(&self, row: usize, e: ExprId, out: &mut ScratchVec<SigSlot, A>) -> Result<(), Refusal> {
        out.clear();
        let ck: &'c Checked<'c> = self.ck;
        let (Some(&sig), Some(&from)) = (ck.closures.column::<2>().get(row), ck.closures.column::<4>().get(row)) else {
            return self.refuse(Form::Malformed, e);
        };
        let all: &'c [PTy] = if let PNode::FnPtr(l, _) = self.node(sig, e)? {
            self.list(l, e)?
        } else {
            return self.refuse(Form::Malformed, e)
        };
        let Some((&output, inputs)) = all.split_last() else { return self.refuse(Form::Malformed, e) };
        let (nin, nout, total) = self.sig_counts(inputs, output, e)?;
        if total > MOST_POSITIONS {
            return self.refuse(Form::Bound, e);
        }
        let facts: &'b F = self.facts;
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        // Each part: the clause's or expecting fn-pointer's slots over it, and its declared
        // type(s) in the heads' table.
        type InPart<'s> = Option<(&'s [Region], Option<PTy>, Option<&'s [PTy]>)>;
        type OutPart<'s> = Option<(&'s [Region], Option<PTy>)>;
        let mut outer_binder = 0u32;
        let mut static_as_static = false;
        let call_expr = match from {
            SigFrom::Clause { expr, .. }
            | SigFrom::Supertrait {
                origin: blaze_typeck::SupertraitOrigin::Clause { expr, .. } | blaze_typeck::SupertraitOrigin::Object { expr },
                ..
            } => Some(expr),
            SigFrom::Supertrait { origin: blaze_typeck::SupertraitOrigin::Other, .. }
            | SigFrom::Written | SigFrom::Inferred | SigFrom::Object | SigFrom::FnPtr => None,
        };
        let mut in_env: Option<blaze_typeck::List> = None;
        let mut out_env: Option<blaze_typeck::List> = None;
        let clause_part = |cs: &[blaze_typeck::region_facts::ClauseView<'b>], n: u32, child: u32| {
            let c = cs.iter().find(|c| c.nth == n)?;
            let slots = c.col.child(child)?;
            let declared = crate::RegionTypes::kids(&heads, c.col.ty()).ok().and_then(|k| k.get(child));
            Some((slots, declared))
        };
        let (ins, outs): (InPart<'_>, OutPart<'_>) = match from {
            SigFrom::Clause { expr, nth, output, output_trait } => {
                let (item, env) = self.clause_owner_and_env(expr, nth, e)?;
                in_env = env;
                let clauses = match facts.regions().clauses(item) {
                    Ok(c) => c,
                    Err(u) => return self.refuse(Form::RegionsUnread { item: u.item, why: u.why }, e),
                };
                let Some((in_s, in_d)) = clause_part(clauses, nth, 1) else {
                    return self.refuse(Form::ClosureClauseUnread { nth }, e);
                };
                let outs = match (output, output_trait) {
                    (Some(o), Some(ot)) => {
                        out_env = self.supertrait_env_args(expr, ot, row, e)?;
                        let out_clauses = match facts.regions().clauses(ot) {
                            Ok(c) => c,
                            Err(u) => return self.refuse(Form::RegionsUnread { item: u.item, why: u.why }, e),
                        };
                        match clause_part(out_clauses, o, 2) {
                            Some(s) => Some(s),
                            None => return self.refuse(Form::ClosureClauseUnread { nth: o }, e),
                        }
                    }
                    (Some(o), None) => {
                        out_env = in_env;
                        match clause_part(clauses, o, 2) {
                            Some(s) => Some(s),
                            None => return self.refuse(Form::ClosureClauseUnread { nth: o }, e),
                        }
                    }
                    (None, _) => None,
                };
                (Some((in_s, in_d, None)), outs)
            }
            SigFrom::Supertrait { origin, trait_, nth, output } => {
                if matches!(origin, blaze_typeck::SupertraitOrigin::Object { .. }) {
                    static_as_static = true;
                }
                if let Some(expr) = call_expr {
                    in_env = self.supertrait_env_args(expr, trait_, row, e)?;
                }
                let clauses = match facts.regions().clauses(trait_) {
                    Ok(c) => c,
                    Err(u) => return self.refuse(Form::RegionsUnread { item: u.item, why: u.why }, e),
                };
                let Some((in_s, in_d)) = clause_part(clauses, nth, 1) else {
                    return self.refuse(Form::ClosureClauseUnread { nth }, e);
                };
                let outs = match output {
                    Some((out_trait, o)) => {
                        out_env = if out_trait == trait_ {
                            in_env
                        } else if let Some(expr) = call_expr {
                            self.supertrait_env_args(expr, out_trait, row, e)?
                        } else {
                            None
                        };
                        let out_clauses = if out_trait == trait_ {
                            clauses
                        } else {
                            match facts.regions().clauses(out_trait) {
                                Ok(c) => c,
                                Err(u) => return self.refuse(Form::RegionsUnread { item: u.item, why: u.why }, e),
                            }
                        };
                        match clause_part(out_clauses, o, 2) {
                            Some(s) => Some(s),
                            None => return self.refuse(Form::ClosureClauseUnread { nth: o }, e),
                        }
                    }
                    None => None,
                };
                (Some((in_s, in_d, None)), outs)
            }
            SigFrom::FnPtr => {
                if let Some((in_s, decl_ins, out_s, decl_out, binder)) =
                    ck.closures.column::<0>().get(row).copied().and_then(|ce| self.fn_ptr_expectation(ce, inputs.len(), &heads, e))
                {
                    outer_binder = binder;
                    static_as_static = true;
                    (Some((in_s, None, Some(decl_ins))), Some((out_s, Some(decl_out))))
                } else {
                    (None, None)
                }
            }
            SigFrom::Object => {
                let ce = ck.closures.column::<0>().get(row).copied();
                if ce.map_or(false, |ce| self.let_sig_recorded(ce, from, e)) {
                    // A `let`'s written object, read below (`lay_let_sig_part`): first, since
                    // it is the closure's expected type exactly, where the owner's-signature
                    // search of `object_expectation` may match another object of the same
                    // traits.
                    (None, None)
                } else if let Some((in_s, decl_tup, out_part, binder)) = ce.and_then(|ce| self.object_expectation(ce, inputs.len(), &heads, e)) {
                    outer_binder = binder;
                    static_as_static = true;
                    (Some((in_s, Some(decl_tup), None)), out_part)
                } else {
                    // Not read: every input laid per call below, the stricter reading the
                    // closure's own lowering names (`object_sig_unread`).
                    (None, None)
                }
            }
            SigFrom::Written | SigFrom::Inferred => (None, None),
        };
        let mut owner = 0u32;
        let expectation = ck.closures.column::<0>().get(row).copied().filter(|_| {
            matches!(from, SigFrom::FnPtr | SigFrom::Object) && ins.is_none() && outs.is_none()
        });
        if let Some(ce) = expectation {
            if self.let_sig_recorded(ce, from, e) {
                // `let f: fn(..) -> .. = |..| ..;` or `let f: &dyn Fn*(..) -> .. = &|..| ..;`
                // (through a type alias, `&mut`, `Box::new`): `blaze-typeck::zir` recorded the
                // expected type's regions under `(ce, u32::MAX)` with inputs at `step(ROOT, i)`
                // and output at `step(ROOT, inputs.len())` (blaze-typeck zir.rs
                // `Types::let_closure_regions`), preserving exact elided `for<'a>` ties,
                // explicit `'static`, and named enclosing lifetimes (one region for every call:
                // the owner's, which the owner ties to the object or fn pointer it coerces to).
                for (pi, &t) in inputs.iter().enumerate() {
                    if let Some(root_path) = blaze_typeck::ClosureParamRegion::push_step(blaze_typeck::ClosureParamRegion::ROOT, to_u32(pi)) {
                        self.lay_let_sig_part(ce, root_path, t, false, &mut owner, out, e)?;
                    } else {
                        return self.refuse(Form::Bound, e);
                    }
                }
                if let Some(ret_path) = blaze_typeck::ClosureParamRegion::push_step(blaze_typeck::ClosureParamRegion::ROOT, to_u32(inputs.len())) {
                    self.lay_let_sig_part(ce, ret_path, output, true, &mut owner, out, e)?;
                } else {
                    return self.refuse(Form::Bound, e);
                }
                return Ok(());
            }
            if from == SigFrom::FnPtr && nin == 1 && nout > 0 && self.local_closure_fn_ptr_elided(ce) {
                // A closure coerced to an elided `fn(&T) -> &U` parameter of a local closure
                // (`let count = |pick: fn(&Tally) -> &AtomicU64| ..; count(|t| &t.field)`): Rust's
                // lifetime elision binds the single elided input lifetime and every elided output
                // lifetime to the same `for<'a>` late-bound region.
                let tied = SigSlot::Late(Some((u32::MAX, 0)));
                out.push(tied);
                for _ in 0..nout {
                    out.push(tied);
                }
                return Ok(());
            }
        }
        let mut pairs: ScratchVec<(PTy, PTy), A> = ScratchVec::new_in(self.alloc);
        match ins {
            Some((s, declared_tuple, declared_list)) => {
                // The declared `Args` tuple's elements (or expecting `fn` pointer's input types)
                // beside the closure's inputs.
                pairs.clear();
                let declared = declared_list.filter(|ds| ds.len() == inputs.len()).or_else(|| {
                    let d = declared_tuple?;
                    let Ok(PNode::Tuple(_)) = crate::RegionTypes::node(&heads, d) else { return None };
                    let Ok(crate::Kids::List(ds)) = crate::RegionTypes::kids(&heads, d) else { return None };
                    (ds.len() == inputs.len()).then_some(ds)
                });
                if let Some(ds) = declared {
                    for (&dk, &ik) in ds.iter().zip(inputs.iter()) {
                        pairs.push((dk, ik));
                    }
                }
                self.lay_sig_part(s, nin, 0, outer_binder, static_as_static, call_expr, in_env, &pairs, &heads, &mut owner, out, e)?
            }
            None => {
                let ce = ck.closures.column::<0>().get(row).copied();
                let written_tys = ce.and_then(|ce| {
                    let Expr::Closure { param_tys, .. } = self.body.exprs.get(ce.ix())? else { return None };
                    Self::indexed_slice(self.body.opt_types, *param_tys)
                });
                for (pi, &t) in inputs.iter().enumerate() {
                    let param_written = written_tys.and_then(|l| l.get(pi)).map_or(false, Option::is_some);
                    self.lay_written_param(ce, to_u32(pi), t, param_written, from, &mut owner, out, e)?;
                }
            }
        }
        match outs {
            Some((s, declared)) => {
                pairs.clear();
                if let Some(d) = declared {
                    pairs.push((d, output));
                }
                self.lay_sig_part(s, nout, 1, outer_binder, static_as_static, call_expr, out_env, &pairs, &heads, &mut owner, out, e)?
            }
            None => {
                for _ in 0..nout {
                    out.push(SigSlot::Owner(owner));
                    owner += 1;
                }
            }
        }
        Ok(())
    }

    /// Whether closure row `row` (of `n_inputs` inputs, expression `e`) took its signature from
    /// a trait object (`SigFrom::Object`) that `sig_slots` laid by a stricter reading than
    /// Rust's: its expecting type neither recorded by a `let` ([`Self::let_sig_recorded`]) nor
    /// found by [`Self::object_expectation`] (every input laid per call), or recorded by a
    /// `let` with a region elided outside the object's binder (`type Named<'m, 'a> = &'m mut
    /// dyn FnMut(&T<'a>)` written `Named<'_, '_>`: in a `let`'s type an inferred region,
    /// laid per call).
    fn object_sig_unread(&self, row: usize, n_inputs: usize, e: ExprId) -> bool {
        let ck: &'c Checked<'c> = self.ck;
        if ck.closures.column::<4>().get(row) != Some(&SigFrom::Object) {
            return false;
        }
        let Some(&ce) = ck.closures.column::<0>().get(row) else { return true };
        if self.let_sig_recorded(ce, SigFrom::Object, e) {
            return self
                .body
                .closure_param_regions
                .iter()
                .any(|r| r.closure == ce && r.param == u32::MAX && matches!(r.kind, blaze_typeck::WrittenRegion::Elided(_)));
        }
        let facts: &'b F = self.facts;
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        self.object_expectation(ce, n_inputs, &heads, e).is_none()
    }

    /// Whether closure `ce`, whose signature `from` says it was expected by a fn pointer or a
    /// trait object, is read from the `let` record the ZIR conversion made of the written type it
    /// initializes (`(ce, u32::MAX)`, blaze-typeck zir.rs `Types::let_closure_regions`): a
    /// record exists, and for a trait object each layer between the closure and the `let`
    /// that the written type did not spell is what the ZIR conversion took it for
    /// ([`Self::let_layers_typed`]). Otherwise the signature is laid by `sig_slots`' other
    /// readings (for a trait object, the stricter one, named).
    fn let_sig_recorded(&self, ce: ExprId, from: SigFrom, e: ExprId) -> bool {
        if !self.body.closure_param_regions.iter().any(|r| r.closure == ce && r.param == u32::MAX) {
            return false;
        }
        match from {
            SigFrom::FnPtr => true,
            SigFrom::Object => self.let_layers_typed(ce, e),
            SigFrom::Clause { .. } | SigFrom::Supertrait { .. } | SigFrom::Written | SigFrom::Inferred => false,
        }
    }

    /// Whether every call between closure `ce` and the expression it is coerced at, through
    /// parentheses, `&`/`&mut` and one-argument calls, is typed as the owned box (`Box::new(..)`:
    /// blaze-typeck's ZIR conversion records a `LetLayer::Box` for the spelling `Box::new` only, so a `Box` that
    /// names another type reads as no record). A call typed otherwise: `false`.
    fn let_layers_typed(&self, ce: ExprId, e: ExprId) -> bool {
        let facts: &'b F = self.facts;
        let mut cur = ce;
        for _ in 0..16 {
            let mut parent = None;
            let (first, extra) = self.expr_parents_of(cur);
            for pe in first.into_iter().chain(extra.iter().map(|&(_, id)| id)) {
                let Some(&expr) = self.body.exprs.get(pe.ix()) else { return false };
                if matches!(expr, Expr::Paren(inner) | Expr::Ref { operand: inner, .. } if inner == cur) {
                    parent = Some(pe);
                    break;
                } else if let Expr::Call { args, .. } = expr {
                    if !Self::indexed_slice(self.body.expr_lists, args).map_or(false, |es| matches!(es, &[a] if a == cur)) {
                        continue;
                    }
                    let boxed = self.expr_ty(pe).map_or(false, |t| matches!(self.node(t, e), Ok(PNode::Adt(k, _)) if facts.adt(k).map_or(false, |a| a.is_box)));
                    if !boxed {
                        return false;
                    }
                    parent = Some(pe);
                    break;
                }
            }
            let Some(p) = parent else { return true };
            cur = p;
        }
        // Past the bound: the ZIR conversion records at most `LetPeel::MOST` layers, so a chain this
        // long is no record's.
        false
    }

    /// Whether `ce` (a closure with `SigFrom::FnPtr`) is passed directly as an argument to a
    /// local closure whose corresponding parameter has a written `fn(...) -> ...` annotation with
    /// no explicit free (`'static` or named enclosing) lifetimes in `closure_param_regions`.
    fn local_closure_fn_ptr_elided(&self, ce: ExprId) -> bool {
        use blaze_typeck::{Pat, Stmt};
        let unwrap_parens = |mut cur: ExprId| -> ExprId {
            let max_steps = self.body.exprs.len().saturating_add(1);
            for _ in 0..max_steps {
                let Some(&Expr::Paren(inner)) = self.body.exprs.get(cur.ix()) else { break };
                cur = inner;
            }
            cur
        };
        for expr in self.body.exprs.iter() {
            let Expr::Call { callee, args } = *expr else { continue };
            let Some(es) = Self::indexed_slice(self.body.expr_lists, args) else { continue };
            let Some(arg_i) = es.iter().position(|&a| unwrap_parens(a) == ce) else { continue };
            let Some(&Expr::Local(pat)) = self.body.exprs.get(unwrap_parens(callee).ix()) else { continue };
            for stmt in self.body.stmts.iter() {
                let Stmt::Let { pat: let_pat, init: Some(init), .. } = *stmt else { continue };
                let matched = let_pat == pat && matches!(self.body.pats.get(let_pat.ix()), Some(Pat::Bind { .. }));
                if !matched {
                    continue;
                }
                let init = unwrap_parens(init);
                let Some(Expr::Closure { param_tys, .. }) = self.body.exprs.get(init.ix()) else { continue };
                let Some(written) = Self::indexed_slice(self.body.opt_types, *param_tys) else { continue };
                if written.get(arg_i).and_then(|o| *o).is_none() {
                    continue;
                }
                let p_idx = to_u32(arg_i);
                let has_explicit = self
                    .body
                    .closure_param_regions
                    .iter()
                    .any(|r| r.closure == init && r.param == p_idx && matches!(r.kind, blaze_typeck::WrittenRegion::Static | blaze_typeck::WrittenRegion::Named));
                if !has_explicit {
                    return true;
                }
            }
        }
        false
    }

    /// Whether declared type `root` in `heads` contains any `Param`, `Alias`, or `Opaque` node
    /// whose declared region slot count may differ from the substituted actual type's position
    /// count (so two differences could cancel out and make `s.len() == n` despite shifted slots).
    /// Past the walk's bound: `true` (the typed walk, which lays every slot or refuses by
    /// name). A node or its children not read: refused (`Form::SigColumnType`), never "slots
    /// aligned", which would lay the slots by count past a node that may shift them.
    fn declared_has_subst_node(&self, root: PTy, heads: &crate::Columns<'_>, e: ExprId) -> Result<bool, Refusal> {
        use crate::RegionTypes;
        let mut stack: ScratchVec<PTy, A> = ScratchVec::new_in(self.alloc);
        stack.push(root);
        let mut steps = 0u32;
        while let Some(cur) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return Ok(true);
            }
            if let PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) = self.head_node(cur, e)? {
                return Ok(true);
            }
            let Ok(kids) = heads.kids(cur) else {
                return self.refuse(Form::SigColumnType, e);
            };
            for ci in 0..kids.len() {
                if let Some(child) = kids.get(ci) {
                    stack.push(child);
                }
            }
        }
        Ok(false)
    }

    /// Resolves the expecting `fn(...) -> ...` pointer type and its region column for a closure
    /// coerced to a `fn` pointer (`SigFrom::FnPtr`): struct field initializer (`Check { run: |..| .. }`),
    /// tuple constructor argument, or direct/method call argument.
    ///
    /// Returns `(input_slots, declared_inputs, output_slots, declared_output, fn_ptr_binder)` in
    /// the heads' table when the expecting site declares a `PNode::FnPtr` of matching arity.
    fn fn_ptr_expectation<'h>(
        &self,
        ce: ExprId,
        n_inputs: usize,
        heads: &'h crate::Columns<'h>,
        e: ExprId,
    ) -> Option<(&'b [Region], &'h [PTy], &'b [Region], PTy, u32)> {
        use crate::RegionTypes;
        use blaze_typeck::Def;

        // Whether the closure is the value of the operand `from`: itself, or through
        // parentheses, a block's or an inline const's final expression, an `if`'s branches or a
        // `match`'s arms, each a coercion site the operand's expected type reaches (the
        // Reference, "Type coercions", "Coercion sites": "the final line of a block", "each
        // arm"). std's `thread_local!` writes `LocalKey::new(const { if needs_drop::<T>() {
        // |init| .. } else { |init| .. } })` (library/std/src/sys/thread_local/native/mod.rs).
        // Past the walk's bound: not found, the stricter per-call reading `sig_slots` names.
        // Walk UP from `ce` in O(depth) via `direct_expr_parent` through coercion pass-throughs
        // (`Paren`, `Block`/`ConstBlock` tail, `If` branch, `Match` arm body) instead of scanning
        // every expression in the body (`O(exprs^2)` per closure).
        let mut child = ce;
        let mut site: Option<(ExprId, ExprId)> = None;
        for _ in 0..MOST_POSITIONS {
            let Some(pe) = self.direct_expr_parent(child) else { break };
            let Some(expr) = self.body.exprs.get(pe.ix()) else { break };
            let passthrough = match *expr {
                Expr::Paren(inner)
                | Expr::Block { tail: Some(inner), .. }
                | Expr::ConstBlock { tail: Some(inner), .. } => inner == child,
                Expr::If { then, else_, .. } => then == child || else_ == Some(child),
                Expr::Match { .. } => self.operand_index(child).is_some(),
                Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Block { .. }
                | Expr::Let { .. } | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. }
                | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. } | Expr::MethodCall { .. }
                | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. }
                | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. }
                | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. }
                | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. }
                | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore
                | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. }
                | Expr::Asm { .. } => false,
            };
            if passthrough {
                child = pe;
            } else {
                site = Some((pe, child));
                break;
            }
        }

        let facts: &'b F = self.facts;
        let mut found: Option<(PTy, &'b [Region], u32)> = None;
        if let Some((pe, operand)) = site {
            let expr = self.body.exprs.get(pe.ix())?;
            match *expr {
                Expr::Struct { fields, .. } | Expr::Record { fields, .. } => {
                    let fs = Self::indexed_slice(self.body.field_inits, fields)?;
                    let f = fs.get(self.operand_index(operand)?)?;
                    let (adt, variant) = self.struct_variant(pe)?;
                    let fi = self.facts.field(adt, variant, f.name)?;
                    let Ok(col) = facts.regions().field(adt, variant, fi) else { return None };
                    found = Some((col.ty(), col.as_slice(), 0));
                }
                Expr::Call { callee, .. } => {
                    if let Some(arg_i) = self.operand_index(operand) {
                        match self.expr_def(callee) {
                            Some(Def::Ctor { adt, variant, .. }) => {
                                if let Ok(col) = facts.regions().field(adt, variant, to_u32(arg_i)) {
                                    found = Some((col.ty(), col.as_slice(), 0));
                                }
                            }
                            Some(Def::Fn(item)) => {
                                let Ok(sig) = facts.sig(item) else { return None };
                                let Ok(param_i) = u32::try_from(self.call_explicit_slot(pe, arg_i)?) else { return None };
                                let in_slots = sig.input(param_i)?;
                                let Ok(in_ty) = self.sig_declared(sig, param_i, e) else { return None };
                                let binder = self.fn_sig_param_binder(sig, param_i, heads);
                                found = Some((in_ty, in_slots, binder));
                            }
                            Some(Def::Const(_) | Def::Static(..) | Def::Adt(_) | Def::Trait(_) | Def::TyParam(_)
                            | Def::Prim(_) | Def::SelfTy | Def::Alias(_)) | None => {}
                        }
                    }
                }
                Expr::MethodCall { .. } => {
                    if let Some(arg_i) = self.operand_index(operand) {
                        let slot = self.call_explicit_slot(pe, arg_i)?.checked_add(1)?;
                        let Ok(param_i) = u32::try_from(slot) else { return None };
                        let (item, _) = self.callee_of(pe)?;
                        let Ok(sig) = facts.sig(item) else { return None };
                        let in_slots = sig.input(param_i)?;
                        let Ok(in_ty) = self.sig_declared(sig, param_i, e) else { return None };
                        let binder = self.fn_sig_param_binder(sig, param_i, heads);
                        found = Some((in_ty, in_slots, binder));
                    }
                }
                Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
                | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. }
                | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. }
                | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. }
                | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. }
                | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Index { .. }
                | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
                | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => {}
            }
        }
        let (fn_ty, fn_slots, outer_binder) = found?;
        let Ok(PNode::FnPtr(_, _)) = heads.node(fn_ty) else { return None };
        let Ok(crate::Kids::List(fn_kids)) = heads.kids(fn_ty) else { return None };
        if n_inputs >= fn_kids.len() {
            return None;
        }
        let (in_kids, rest_kids) = fn_kids.split_at(n_inputs);
        let (&out_kid, tail_kids) = rest_kids.split_first()?;
        if !tail_kids.is_empty() {
            return None;
        }
        let mut in_len = 0usize;
        for &k in in_kids {
            let Ok(c) = heads.count(k) else { return None };
            in_len = in_len.checked_add(c.len())?;
        }
        let Ok(out_c) = heads.count(out_kid) else { return None };
        if in_len.checked_add(out_c.len())? != fn_slots.len() {
            return None;
        }
        let (in_slots, out_slots) = fn_slots.split_at(in_len);
        Some((in_slots, in_kids, out_slots, out_kid, outer_binder))
    }

    fn struct_variant(&self, expr: ExprId) -> Option<(ItemKey, u32)> {
        use blaze_typeck::Def;
        let def = self.expr_def(expr)?;
        if let Def::Ctor { adt, variant, .. } = def {
            Some((adt, variant))
        } else if let Def::Adt(adt) = def {
            (!self.facts.adt(adt)?.is_enum).then_some((adt, 0))
        } else {
            None
        }
    }

    fn call_item(&self, call: ExprId, callee: ExprId) -> Option<ItemKey> {
        if let Some((item, _)) = self.callee_of(call) {
            Some(item)
        } else if let Some(blaze_typeck::Def::Fn(item)) = self.expr_def(callee) {
            Some(item)
        } else {
            None
        }
    }

    /// Resolves the expecting `dyn Fn*(Args) -> Output` trait object type and its region column
    /// for a closure coerced to a trait object (`SigFrom::Object`, e.g. `Box::new(move |data: &[u8]| ...)`
    /// coerced to `Box<dyn for<'a> Fn(&'a [u8]) -> Option<Decoded<'a>>>`) by tracking the exact
    /// structural projection path from the closure up through enclosing aggregates/calls and down
    /// through any mutated generic container back to its declared `HeadRegions`.
    ///
    /// Returns `(input_slots, declared_args_tuple, output_part, dyn_binder)` in the heads' table
    /// when the exact path lands on a matching `PNode::Dynamic` with `Fn*` predicates.

    fn object_expectation<'h>(
        &self,
        ce: ExprId,
        n_inputs: usize,
        heads: &'h crate::Columns<'h>,
        e: ExprId,
    ) -> Option<(&'b [Region], PTy, Option<(&'b [Region], Option<PTy>)>, u32)> {
        use crate::RegionTypes;
        use blaze_typeck::Def;

        let facts: &'b F = self.facts;
        // 0. Walk up from `ce` through transparent wrappers (`Paren`, `&`, `Cast`, `Def::Ctor`,
        //    or unary smart-pointer `new` whose declared signature maps input `Param(p)` uniquely
        //    into its zero-lifetime ADT return type) to find the coerced `PNode::Dynamic` target
        //    type and its exact outer-to-inner path from `target_expr`.
        let mut cur = ce;
        let mut want_dyn: Option<PTy> = None;
        let mut path: ScratchVec<DynPathStep, A> = ScratchVec::new_in(self.alloc);
        let max_wrap = self.body.exprs.len().saturating_add(1);
        let mut visited_wrap: BTreeSet<ExprId, A> = BTreeSet::new_in(self.alloc);
        for _ in 0..max_wrap {
            if !visited_wrap.insert(cur) {
                break;
            }
            if let Ok(adj) = self.adjusted_ty(cur) {
                if let Ok(Some(d)) = self.peel_body_dyn_path(adj, &mut path, e) {
                    want_dyn = Some(d);
                    break;
                }
            }
            // Start at the first parent. Shared expressions may have a later parent that
            // qualifies as a wrapper even when their first parent does not.
            let (first, extra) = self.expr_parents_of(cur);
            let mut next = None;
            for pe in first.into_iter().chain(extra.iter().map(|&(_, id)| id)) {
                let expr = *self.body.exprs.get(pe.ix())?;
                if matches!(expr, Expr::Paren(inner) | Expr::Ref { operand: inner, .. } | Expr::Cast { operand: inner, .. } if inner == cur) {
                    next = Some(pe);
                    break;
                }
                let Expr::Call { callee, args } = expr else { continue };
                if Self::indexed_slice(self.body.expr_lists, args) != Some(&[cur][..]) {
                    continue;
                }
                if matches!(self.expr_def(callee), Some(Def::Ctor { .. })) {
                    next = Some(pe);
                    break;
                }
                let Some(item) = self.call_item(pe, callee) else { continue };
                let Ok(sig) = facts.sig(item) else { continue };
                let Ok(slot) = u32::try_from(self.call_explicit_slot(pe, 0)?) else { return None };
                let Ok(in_ty) = self.sig_declared(sig, slot, e) else { continue };
                let Ok(PNode::Param(p)) = self.head_node(in_ty, e) else { continue };
                let Ok(out_ty) = self.sig_declared(sig, sig.inputs(), e) else { continue };
                let Ok(PNode::Adt(k, _)) = self.head_node(out_ty, e) else { continue };
                if facts.adt(k).map_or(false, |a| a.is_box || a.lifetimes == 0)
                    && self.find_unique_param_path(out_ty, p, heads, &mut path, e)
                {
                    next = Some(pe);
                    break;
                }
            }
            cur = next?;
        }
        let want_dyn = want_dyn?;
        let target_expr = cur;
        path.reverse();

        let mut found: Option<(PTy, &'b [Region], u32)> = None;

        // 1. Walk up from `target_expr` along the exact structural path (read the stack
        //    from `walk_cur`'s adjusted type when `walk_cur == target_expr`, or `walk_cur`'s type
        //    otherwise, down to `want_dyn`).
        let mut walk_cur = target_expr;
        let max_up = self.body.exprs.len().saturating_add(1);
        let mut visited_up: BTreeSet<ExprId, A> = BTreeSet::new_in(self.alloc);
        for _ in 0..max_up {
            if !visited_up.insert(walk_cur) {
                break;
            }
            if walk_cur != target_expr && !self.adjust_dyn_path(walk_cur, &mut path, false, heads, e) {
                break;
            }
            let parent = if walk_cur == self.body.root {
                None
            } else {
                let pe = self.direct_expr_parent(walk_cur)?;
                Some((pe, *self.body.exprs.get(pe.ix())?))
            };
            // A return expression and the body's tail both expect the owner's output.
            if parent.is_none() || matches!(parent, Some((_, Expr::Return { value: Some(i) })) if i == walk_cur) {
                let sig = facts.sig(self.body.owner).ok()?;
                let out_slots = sig.output()?;
                let out_ty = self.sig_declared(sig, sig.inputs(), e).ok()?;
                let base = self.fn_sig_param_binder(sig, sig.inputs(), heads);
                found = self.project_head_path(out_ty, out_slots, base, &path, heads, want_dyn, e).ok()?;
                break;
            }
            let (pe, expr) = parent?;
            match expr {
                Expr::Struct { fields, .. } | Expr::Record { fields, .. } => {
                    let f = Self::indexed_slice(self.body.field_inits, fields)?.get(self.operand_index(walk_cur)?)?;
                    let (adt, variant) = self.struct_variant(pe)?;
                    let fi = facts.field(adt, variant, f.name)?;
                    let col = facts.regions().field(adt, variant, fi).ok()?;
                    if let Ok(Some(m)) = self.project_head_path(col.ty(), col.as_slice(), 0, &path, heads, want_dyn, e) {
                        found = Some(m);
                        break;
                    }
                    let (param, rem) = self.match_head_path_to_param(col.ty(), &path, heads, e)?;
                    Self::replace_path_prefix(&mut path, &[DynPathStep::AdtArg(param)], rem);
                }
                Expr::Call { args, .. } | Expr::MethodCall { args, .. } => {
                    let es = Self::indexed_slice(self.body.expr_lists, args)?;
                    let arg_i = self.operand_index(walk_cur)?;
                    let (item, receiver) = if let Expr::Call { callee, .. } = expr {
                        if let Some(Def::Ctor { adt, variant, .. }) = self.expr_def(callee) {
                            let col = facts.regions().field(adt, variant, to_u32(arg_i)).ok()?;
                            if let Ok(Some(m)) = self.project_head_path(col.ty(), col.as_slice(), 0, &path, heads, want_dyn, e) {
                                found = Some(m);
                                break;
                            }
                            let (param, rem) = self.match_head_path_to_param(col.ty(), &path, heads, e)?;
                            Self::replace_path_prefix(&mut path, &[DynPathStep::AdtArg(param)], rem);
                            walk_cur = pe;
                            continue;
                        }
                        (self.call_item(pe, callee)?, None)
                    } else if let Expr::MethodCall { receiver, .. } = expr {
                        (self.callee_of(pe)?.0, Some(receiver))
                    } else {
                        return None;
                    };
                    let sig = facts.sig(item).ok()?;
                    let offset = usize::from(receiver.is_some());
                    let param_i = self.call_explicit_slot(pe, arg_i)?.checked_add(offset)?;
                    let Ok(input) = u32::try_from(param_i) else { return None };
                    let in_slots = sig.input(input)?;
                    let in_ty = self.sig_declared(sig, input, e).ok()?;
                    let base = self.fn_sig_param_binder(sig, input, heads);
                    if let Ok(Some(m)) = self.project_head_path(in_ty, in_slots, base, &path, heads, want_dyn, e) {
                        found = Some(m);
                        break;
                    }
                    // Follow the same parameter through sibling inputs (receiver first), then
                    // the output. Multiple successful siblings must agree on slots and binder.
                    let (param, rem) = self.match_head_path_to_param(in_ty, &path, heads, e)?;
                    let mut prefix = ScratchVec::new_in(self.alloc);
                    for (source, other) in receiver.into_iter().chain(es.iter().copied()).enumerate() {
                        let j = match source.checked_sub(offset) {
                            None => 0, // receiver
                            Some(i) => self.call_explicit_slot(pe, i)?.checked_add(offset)?,
                        };
                        if j == param_i {
                            continue;
                        }
                        let Ok(other_slot) = u32::try_from(j) else { return None };
                        let Ok(other_ty) = self.sig_declared(sig, other_slot, e) else { continue };
                        if !self.find_unique_param_path(other_ty, param, heads, &mut prefix, e) {
                            continue;
                        }
                        let keep = path.len().saturating_sub(rem);
                        let mut sibling = ScratchVec::with_capacity_in(keep.checked_add(prefix.len())?, self.alloc);
                        sibling.extend_from_slice(&path[..keep]);
                        Self::replace_path_prefix(&mut sibling, &prefix, 0);
                        if let Ok(Some(m)) = self.trace_dyn_path(other, sibling, None, heads, want_dyn, e) {
                            match found {
                                None => found = Some(m),
                                Some((_, slots, binder)) if slots == m.1 && binder == m.2 => {}
                                Some(_) => return None,
                            }
                        }
                    }
                    if found.is_some() {
                        break;
                    }
                    let out_ty = self.sig_declared(sig, sig.inputs(), e).ok()?;
                    if !self.find_unique_param_path(out_ty, param, heads, &mut prefix, e) {
                        return None;
                    }
                    Self::replace_path_prefix(&mut path, &prefix, rem);
                }
                Expr::Assign { lhs, rhs } if rhs == walk_cur => {
                    found = self.trace_dyn_path(lhs, path, Some(pe), heads, want_dyn, e).ok()?;
                    break;
                }
                Expr::Tuple { .. } => {
                    let ti = self.operand_index(walk_cur)?;
                    path.push(DynPathStep::TupleElem(to_u32(ti)));
                }
                // The parent table only records elements of an array.
                Expr::Array { .. } => path.push(DynPathStep::ArrayElem),
                Expr::Repeat { elem, .. } if elem == walk_cur => path.push(DynPathStep::ArrayElem),
                Expr::Ref { operand, .. } if operand == walk_cur => path.push(DynPathStep::RefInner),
                Expr::Break { value: Some(inner), target } if inner == walk_cur => {
                    walk_cur = target;
                    continue;
                }
                Expr::Paren(inner) | Expr::Block { tail: Some(inner), .. } | Expr::ConstBlock { tail: Some(inner), .. }
                    if inner == walk_cur => {}
                Expr::If { then, else_, .. } if then == walk_cur || else_ == Some(walk_cur) => {}
                Expr::Match { .. } if self.operand_index(walk_cur).is_some() => {}
                Expr::Block { .. } | Expr::ConstBlock { .. } | Expr::If { .. } | Expr::Match { .. }
                | Expr::Paren(_) | Expr::Ref { .. } | Expr::Repeat { .. } | Expr::Assign { .. } | Expr::Break { .. }
                | Expr::Missing | Expr::Lit(_) | Expr::Local(_) | Expr::Path(_) | Expr::Continue { .. }
                | Expr::Underscore | Expr::OffsetOf { .. } | Expr::Asm { .. } | Expr::Return { .. } | Expr::Become { .. }
                | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Cast { .. } | Expr::RawRef { .. }
                | Expr::OutRef { .. } | Expr::Loop { .. } | Expr::Await(_) | Expr::Do(_) | Expr::Defer(_) | Expr::Let { .. }
                | Expr::Closure { .. } | Expr::AsyncBlock { .. } | Expr::Binary { .. } | Expr::AssignOp { .. }
                | Expr::Index { .. } | Expr::FormatArgs { .. } => return None,
            }
            walk_cur = pe;
        }

        let (dyn_ty, dyn_slots, dyn_binder) = found?;
        let Ok(PNode::Dynamic(preds)) = heads.node(dyn_ty) else { return None };
        let Some(mut rest) = dyn_slots.get(1..) else { return None };
        let out_name = blaze_typeck::Name::of("Output");
        let mut args_match: Option<(PTy, &'b [Region])> = None;
        let mut out_match: Option<(&'b [Region], Option<PTy>)> = None;
        for &bound in self.head_list(preds, e).ok()? {
            let Ok(bc) = heads.count(bound) else { return None };
            if bc.len() > rest.len() {
                return None;
            }
            let (bslots, after) = rest.split_at(bc.len());
            rest = after;
            let Ok(node) = heads.node(bound) else { continue };
            if let PNode::ExTrait(tr, _) = node {
                if !facts.is_fn_trait(tr) { continue }
                let Ok(kids) = heads.kids(bound) else { continue };
                let Some(tup) = kids.get(0) else { continue };
                let Ok(PNode::Tuple(_)) = heads.node(tup) else { continue };
                let Ok(tkids) = heads.kids(tup) else { continue };
                if to_usize(tkids.len()) != n_inputs {
                    continue;
                }
                let Ok(tc) = heads.count(tup) else { return None };
                if tc.len() != bslots.len() {
                    return None;
                }
                args_match = Some((tup, bslots));
            } else if let PNode::ExProj { trait_: tr, name, term, .. } = node {
                if !facts.is_fn_trait(tr) || name != out_name { continue }
                let Ok(tc) = heads.count(term) else { return None };
                let tn = tc.len();
                let Some(oslots) = bslots.get(bslots.len().saturating_sub(tn)..) else { return None };
                if oslots.len() != tn {
                    return None;
                }
                out_match = Some((oslots, Some(term)));
            }
        }
        if !rest.is_empty() {
            return None;
        }
        let (args_tup, args_slots) = args_match?;
        Some((args_slots, args_tup, out_match, dyn_binder))
    }

    /// Replace the first `consumed` outer steps with a declared prefix.
    fn replace_path_prefix(path: &mut ScratchVec<DynPathStep, A>, prefix: &[DynPathStep], consumed: usize) {
        path.truncate(path.len().saturating_sub(consumed));
        for &step in prefix.iter().rev() {
            path.push(step);
        }
    }

    /// Peels `&`/`&mut` and zero-lifetime smart-pointer wrappers (`Box`, `Arc`, `Rc`) off `t` to
    /// find `PNode::Dynamic`, recording the outer-to-inner [`DynPathStep`]s into `out`. Bounded
    /// by visited `PTy` cycle detection and [`MOST_POSITIONS`] (refusing with [`Form::Bound`] if
    /// exceeded, never silently truncating at a small fixed cap).
    fn peel_body_dyn_path(&self, mut t: PTy, out: &mut ScratchVec<DynPathStep, A>, e: ExprId) -> Result<Option<PTy>, Refusal> {
        let facts: &'b F = self.facts;
        out.clear();
        let mut visited: BTreeSet<PTy, A> = BTreeSet::new_in(self.alloc);
        let mut steps = 0u32;
        loop {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            if !visited.insert(t) {
                return Ok(None);
            }
            match self.node(t, e)? {
                PNode::Ref(_, inner) => {
                    out.push(DynPathStep::RefInner);
                    t = inner;
                }
                PNode::Adt(k, l) if facts.adt(k).map_or(false, |a| a.lifetimes == 0) => {
                    let list = self.list(l, e)?;
                    let Some(&inner) = list.first() else { return Ok(None) };
                    if list.len() > 2 {
                        return Ok(None);
                    }
                    out.push(DynPathStep::AdtArg(0));
                    t = inner;
                }
                PNode::Dynamic(_) => return Ok(Some(t)),
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::OutRef(..)
                | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..)
                | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Ok(None),
            }
        }
    }

    /// Follow expression adjustments toward the parent or back toward the operand.
    /// A borrow adds an outer layer, a builtin dereference removes one. Walking
    /// backwards inverts these operations and the array-to-slice step.
    fn adjust_dyn_path(&self, expr: ExprId, path: &mut ScratchVec<DynPathStep, A>, reverse: bool, heads: &crate::Columns<'_>, e: ExprId) -> bool {
        use blaze_typeck::AdjustKind;
        let (lo, hi) = self.adjust_rows(expr);
        if lo == hi {
            return true;
        }
        let Ok(unadjusted) = self.expr_ty(expr) else { return false };
        let targets = self.ck.adjusts.column::<2>();
        let Some(width) = hi.checked_sub(lo) else { return false };
        for offset in 0..width {
            let idx = if reverse { hi - 1 - offset } else { lo + offset };
            let (Some(&kind), Some(&after)) = (self.ck.adjusts.column::<1>().get(idx), targets.get(idx)) else {
                return false;
            };
            let before = if idx == lo {
                unadjusted
            } else {
                let Some(&prev) = targets.get(idx - 1) else { return false };
                prev
            };
            match kind {
                AdjustKind::Borrow { raw, .. } => {
                    let step = if raw { DynPathStep::PtrInner } else { DynPathStep::RefInner };
                    if reverse {
                        if path.pop() != Some(step) {
                            return false;
                        }
                    } else {
                        path.push(step);
                    }
                }
                AdjustKind::Deref { overloaded: None } => {
                    let Ok(node) = self.node(before, e) else { return false };
                    let step = if let PNode::Ref(..) = node {
                        DynPathStep::RefInner
                    } else if let PNode::Ptr(..) = node {
                        DynPathStep::PtrInner
                    } else if matches!(node, PNode::Adt(k, _) if self.facts.adt(k).map_or(false, |a| a.is_box)) {
                        DynPathStep::AdtArg(0)
                    } else {
                        return false;
                    };
                    if reverse {
                        path.push(step);
                    } else if path.pop() != Some(step) {
                        return false;
                    }
                }
                AdjustKind::Deref { overloaded: Some(_) } => {
                    if !reverse || !self.reverse_overloaded_deref(before, path, heads, e) {
                        return false;
                    }
                }
                AdjustKind::MutToConstPointer => {}
                AdjustKind::Unsize => {
                    let (from, to) = if reverse {
                        (DynPathStep::SliceElem, DynPathStep::ArrayElem)
                    } else {
                        (DynPathStep::ArrayElem, DynPathStep::SliceElem)
                    };
                    let (Ok(PNode::Ref(_, bi)), Ok(PNode::Ref(_, ai))) = (self.node(before, e), self.node(after, e)) else {
                        return false;
                    };
                    if !matches!(self.node(bi, e), Ok(PNode::Array(..)))
                        || !matches!(self.node(ai, e), Ok(PNode::Slice(_)))
                        || path.last() != Some(&DynPathStep::RefInner)
                    {
                        return false;
                    }
                    let Some(index) = path.len().checked_sub(2) else { return false };
                    let Some(slot) = path.get_mut(index) else { return false };
                    if *slot != from { return false }
                    *slot = to;
                }
                AdjustKind::NeverToAny | AdjustKind::ReifyFnPointer | AdjustKind::ClosureFnPointer
                | AdjustKind::UnsafeFnPointer | AdjustKind::UnionInject { .. } | AdjustKind::UnionWiden
                | AdjustKind::RecordProject | AdjustKind::UniformityWiden => return false,
            }
        }
        true
    }

    /// Reverses an overloaded `Deref` step (`Adt` -> `<Adt as Deref>::Target`) on `path` using the
    /// ADT's filed `Deref` impl header and `Target` associated type.
    fn reverse_overloaded_deref(
        &self,
        adt_ty: PTy,
        path: &mut ScratchVec<DynPathStep, A>,
        heads: &crate::Columns<'_>,
        e: ExprId,
    ) -> bool {
        let Ok(PNode::Adt(k, _)) = self.node(adt_ty, e) else { return false };
        let Some(imp) = self.facts.deref_impl(k) else { return false };
        let Ok((self_col, _)) = self.facts.regions().impl_header(imp) else { return false };
        let Ok(target_col) = self.facts.regions().impl_assoc(imp, blaze_typeck::Name::of("Target")) else { return false };
        let Some((param_p, rem_start)) = self.match_head_path_to_param(target_col.ty(), path, heads, e) else {
            return false;
        };
        let mut prefix: ScratchVec<DynPathStep, A> = ScratchVec::new_in(self.alloc);
        if !self.find_unique_param_path(self_col.ty(), param_p, heads, &mut prefix, e) {
            return false;
        }
        Self::replace_path_prefix(path, &prefix, rem_start);
        true
    }

    /// Translates `path` (pointing into binding `target`) outward through destructuring pattern
    /// `root_pat` (e.g. `Holder { readers }`, `Result::Err(v)`, `(a, b)`, `&x`), resolving any
    /// concrete field declaration immediately or translating generic ADT fields through their
    /// `AdtArg(param_p)` step. Returns `Ok(Some(Some(m)))` when a concrete field resolved the
    /// target directly, `Ok(Some(None))` when `path` was translated up to `root_pat`, and
    /// `Ok(None)` when `target` is not uniquely projected by `root_pat`.

    fn trace_pat_bind(
        &self,
        root_pat: PatId,
        target: PatId,
        path: &mut ScratchVec<DynPathStep, A>,
        heads: &crate::Columns<'_>,
        want_dyn: PTy,
        e: ExprId,
    ) -> Result<Option<Option<(PTy, &'b [Region], u32)>>, Refusal> {
        use blaze_typeck::Pat;
        #[derive(Clone, Copy)]
        enum PatStep {
            Bind(PatId),
            Ref,
            Tuple(u32),
            Slice(PatId),
            AdtField { pat: PatId, adt: ItemKey, variant: u32, field: u32 },
        }
        enum Work {
            Enter(PatId, Option<PatStep>),
            Leave,
        }
        let mut cur_steps: ScratchVec<PatStep, A> = ScratchVec::new_in(self.alloc);
        let mut found_steps: Option<ScratchVec<PatStep, A>> = None;
        let mut stack: ScratchVec<Work, A> = ScratchVec::new_in(self.alloc);
        stack.push(Work::Enter(root_pat, None));
        let mut visits = 0usize;
        let max_visits = self.body.pats.len().saturating_mul(2).saturating_add(4);
        while let Some(w) = stack.pop() {
            visits += 1;
            if visits > max_visits {
                return Ok(None);
            }
            match w {
                Work::Leave => {
                    cur_steps.pop();
                }
                Work::Enter(pid, step) => {
                    if let Some(st) = step {
                        cur_steps.push(st);
                        stack.push(Work::Leave);
                    }
                    if pid == target {
                        if found_steps.is_some() {
                            return Ok(None);
                        }
                        let mut snap: ScratchVec<PatStep, A> = ScratchVec::with_capacity_in(cur_steps.len().saturating_add(1), self.alloc);
                        snap.extend_from_slice(&cur_steps);
                        snap.push(PatStep::Bind(pid));
                        found_steps = Some(snap);
                        continue;
                    }
                    let Some(&pat) = self.body.pats.get(pid.ix()) else { continue };
                    match pat {
                        Pat::Bind { sub: Some(s), .. } => {
                            stack.push(Work::Enter(s, Some(PatStep::Bind(pid))));
                        }
                        Pat::Ref { inner, .. } => {
                            stack.push(Work::Enter(inner, Some(PatStep::Ref)));
                        }
                        Pat::Tuple { elems, .. } => {
                            if let Some(es) = Self::indexed_slice(self.body.pat_lists, elems) {
                                for (j, &sp) in es.iter().enumerate().rev() {
                                    stack.push(Work::Enter(sp, Some(PatStep::Tuple(to_u32(j)))));
                                }
                            }
                        }
                        Pat::Slice { elems, .. } => {
                            if let Some(es) = Self::indexed_slice(self.body.pat_lists, elems) {
                                for &sp in es.iter().rev() {
                                    stack.push(Work::Enter(sp, Some(PatStep::Slice(pid))));
                                }
                            }
                        }
                        Pat::TupleStruct { elems, rest, .. } => {
                            let Some(es) = Self::indexed_slice(self.body.pat_lists, elems) else { return self.refuse_pat(Form::Malformed, pid) };
                            let Ok((adt, variant)) = self.variant_of(pid) else { return Ok(None) };
                            let Some(n) = self.facts.field_count(adt, variant) else { return Ok(None) };
                            if es.len() > to_usize(n) {
                                return self.refuse_pat(Form::Malformed, pid);
                            }
                            for (j, &sp) in es.iter().enumerate().rev() {
                                let Some(fi) = crate::lower::field_index(j, es.len(), to_usize(n), rest) else { return self.refuse_pat(Form::Malformed, pid) };
                                stack.push(Work::Enter(sp, Some(PatStep::AdtField { pat: pid, adt, variant, field: fi })));
                            }
                        }
                        Pat::Struct { fields, .. } => {
                            if let Some(fs) = Self::indexed_slice(self.body.field_pats, fields) {
                                let Ok((adt, variant)) = self.variant_of(pid) else { continue };
                                for f in fs.iter().rev() {
                                    if let Some(fi) = self.facts.field(adt, variant, f.name) {
                                        stack.push(Work::Enter(f.pat, Some(PatStep::AdtField { pat: pid, adt, variant, field: fi })));
                                    }
                                }
                            }
                        }
                        // Refuse `Pat::Or` so different variants/fields are never conflated.
                        Pat::Missing | Pat::Wild | Pat::Bind { .. } | Pat::Lit(..) | Pat::NegLit(..) | Pat::Path(..)
                        | Pat::Record { .. } | Pat::Or { .. } | Pat::Range { .. } | Pat::Regex { .. } => {}
                    }
                }
            }
        }
        let Some(steps) = found_steps else {
            return Ok(None);
        };
        let facts: &'b F = self.facts;
        for &st in steps.iter().rev() {
            match st {
                PatStep::Bind(bp) => {
                    if let Some(Pat::Bind { ann, .. }) = self.body.pats.get(bp.ix()) {
                        let by_ref = ann.by_ref.is_some()
                            || self.ck.local_ty.get(bp.ix()).map_or(false, |lt| self.ck.pat_ty.get(bp.ix()).map_or(false, |pt| lt != pt));
                        if by_ref {
                            if path.last() != Some(&DynPathStep::RefInner) {
                                return Ok(None);
                            }
                            path.pop();
                        }
                    }
                }
                PatStep::Ref => path.push(DynPathStep::RefInner),
                PatStep::Tuple(j) => path.push(DynPathStep::TupleElem(j)),
                PatStep::Slice(sp) => {
                    let Some(&mut_ty) = self.ck.pat_ty.get(sp.ix()) else { return Ok(None) };
                    let mut bt = mut_ty;
                    let mut derefs: ScratchVec<DynPathStep, A> = ScratchVec::new_in(self.alloc);
                    let mut elem_step = None;
                    for _ in 0..MOST_POSITIONS {
                        match self.node(bt, e)? {
                            PNode::Array(..) => {
                                elem_step = Some(DynPathStep::ArrayElem);
                                break;
                            }
                            PNode::Slice(_) => {
                                elem_step = Some(DynPathStep::SliceElem);
                                break;
                            }
                            PNode::Ref(_, inner) => {
                                derefs.push(DynPathStep::RefInner);
                                bt = inner;
                            }
                            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                            | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
                            | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                            | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                            | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                            | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
                            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Ok(None),
                        }
                    }
                    let Some(es) = elem_step else { return Ok(None) };
                    path.push(es);
                    if !derefs.is_empty() {
                        Self::replace_path_prefix(path, &derefs, 0);
                    }
                }
                PatStep::AdtField { pat: sp, adt, variant, field } => {
                    let Ok(col) = facts.regions().field(adt, variant, field) else { return Ok(None) };
                    if let Some(m) = self.project_head_path(col.ty(), col.as_slice(), 0, path, heads, want_dyn, e)? {
                        return Ok(Some(Some(m)));
                    }
                    let Some((param_p, rem_start)) = self.match_head_path_to_param(col.ty(), path, heads, e) else {
                        return Ok(None);
                    };
                    Self::replace_path_prefix(path, &[DynPathStep::AdtArg(param_p)], rem_start);
                    if let Some(&pat_ty) = self.ck.pat_ty.get(sp.ix()) {
                        let mut bt = pat_ty;
                        let mut derefs: ScratchVec<DynPathStep, A> = ScratchVec::new_in(self.alloc);
                        let mut reached = false;
                        for _ in 0..MOST_POSITIONS {
                            let node = self.node(bt, e)?;
                            if matches!(node, PNode::Adt(k, _) if k == adt) {
                                reached = true;
                                break;
                            } else if let PNode::Ref(_, inner) = node {
                                derefs.push(DynPathStep::RefInner);
                                bt = inner;
                            } else {
                                return Ok(None)
                            }
                        }
                        if !reached {
                            return Ok(None);
                        }
                        if !derefs.is_empty() {
                            Self::replace_path_prefix(path, &derefs, 0);
                        }
                    }
                }
            }
        }
        Ok(Some(None))
    }

    /// Whether an assignment LHS expression `lhs` writes to local `target`, either directly
    /// (`target = ...`), through a field/index place (`target.0 = ...`), or nested inside a
    /// destructuring assignment target (`(target, _) = ...`, `[target, _] = ...`,
    /// `S { a: target } = ...`, `Wrap(target) = ...`).
    fn assign_lhs_writes_local(&self, lhs: ExprId, target: PatId) -> bool {
        let mut stack = super::SmallStack::<ExprId, 32, A>::new_in(self.alloc);
        stack.push(lhs);
        let mut steps = 0usize;
        let max_steps = self.body.exprs.len().saturating_add(1);
        while let Some(cur) = stack.pop() {
            steps += 1;
            if steps > max_steps {
                return true;
            }
            let Some(&ex) = self.body.exprs.get(cur.ix()) else { continue };
            match ex {
                Expr::Local(q) if q == target => return true,
                Expr::Paren(i)
                | Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: i }
                | Expr::Field { base: i, .. }
                | Expr::TupleField { base: i, .. }
                | Expr::Index { base: i, .. } => stack.push(i),
                Expr::Tuple { elems } | Expr::Array { elems } => {
                    if let Some(es) = Self::indexed_slice(self.body.expr_lists, elems) {
                        stack.extend_from_slice(es);
                    }
                }
                Expr::Call { args, .. } => {
                    if let Some(es) = Self::indexed_slice(self.body.expr_lists, args) {
                        stack.extend_from_slice(es);
                    }
                }
                Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                    if let Some(fs) = Self::indexed_slice(self.body.field_inits, fields) {
                        for f in fs {
                            stack.push(f.expr);
                        }
                    }
                    if let blaze_typeck::StructBase::Expr(b) = base {
                        stack.push(b);
                    }
                }
                Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Block { .. }
                | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
                | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::MethodCall { .. }
                | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. }
                | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Repeat { .. } | Expr::Closure { .. }
                | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. }
                | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. }
                | Expr::ConstBlock { .. } | Expr::Asm { .. } => {}
            }
        }
        false
    }

    /// Whether any assignment or mutable borrow (`&mut`, `&raw mut`, or implicit mutable
    /// auto-borrow/deref adjustment) inside the subtree rooted at `root` (excluding `skip_assign`
    /// and a mutable auto-borrow on `skip_use` itself) can mutate or overwrite local `target`.
    fn expr_subtree_writes_local(
        &self,
        root: ExprId,
        target: PatId,
        skip_assign: Option<ExprId>,
        skip_use: Option<ExprId>,
    ) -> bool {
        use blaze_typeck::AdjustKind;
        let mut stack = super::SmallStack::<ExprId, 32, A>::new_in(self.alloc);
        stack.push(root);
        let mut steps = 0usize;
        let max_steps = self.body.exprs.len().saturating_add(1);
        while let Some(cur) = stack.pop() {
            steps += 1;
            if steps > max_steps {
                return true;
            }
            if skip_use != Some(cur) {
                let (lo, hi) = self.adjust_rows(cur);
                if self.ck.adjusts.column::<1>().get(lo..hi).map_or(false, |ks| {
                    ks.iter()
                        .any(|k| matches!(k, AdjustKind::Borrow { mutbl: Mutbl::Mut, .. } | AdjustKind::Deref { overloaded: Some(Mutbl::Mut) }))
                }) && self.assign_lhs_writes_local(cur, target)
                {
                    return true;
                }
            }
            let Some(&ex) = self.body.exprs.get(cur.ix()) else { continue };
            if matches!(ex, Expr::Assign { lhs, .. } | Expr::AssignOp { lhs, .. }
                if skip_assign != Some(cur) && self.assign_lhs_writes_local(lhs, target))
            {
                return true;
            }
            if matches!(ex, Expr::Ref { mutbl: Mutbl::Mut, operand }
                if self.assign_lhs_writes_local(operand, target) && !self.mut_ref_expr_is_read_only(cur))
            {
                return true;
            }
            if matches!(ex, Expr::RawRef { mutbl: Mutbl::Mut, operand }
                if self.assign_lhs_writes_local(operand, target))
            {
                return true;
            }
            if matches!(ex, Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. })
                || (matches!(ex, Expr::Closure { .. } | Expr::AsyncBlock { .. }) && !self.deferred_body_may_execute(cur))
            {
                continue;
            }
            super::visit_expr_children(self.body, ex, false, |child| stack.push(child));
        }
        false
    }

    fn enclosing_use(&self, mut top: ExprId) -> Option<(ExprId, ExprId, Expr)> {
        for _ in 0..=self.body.exprs.len() {
            let parent = self.direct_expr_parent(top)?;
            let &expr = self.body.exprs.get(parent.ix())?;
            if !matches!(expr, Expr::Paren(_)) {
                return Some((top, parent, expr));
            }
            top = parent;
        }
        None
    }

    /// Each direct block operand can occur in multiple statements. Retain statement
    /// order so a binding query uses the first let, while a discard query checks all uses.
    fn block_uses(&self, top: ExprId) -> &[(ExprId, u32, blaze_typeck::StmtId)] {
        use blaze_typeck::Stmt;
        let parents = self.expr_parents_table();
        let rows = parents.statements.get_or_init(|| {
            let mut rows = ScratchVec::new_in(self.alloc);
            for (ix, &expr) in self.body.exprs.iter().enumerate() {
                let Expr::Block { stmts, .. } = expr else { continue };
                let Some(ss) = Self::indexed_slice(self.body.stmt_lists, stmts) else { continue };
                for (i, &s) in ss.iter().enumerate() {
                    let Some(&st) = self.body.stmts.get(s.ix()) else { continue };
                    let child = match st {
                        Stmt::Expr { expr, .. } | Stmt::Let { init: Some(expr), else_: None, .. } => expr,
                        Stmt::Let { .. } | Stmt::Item => continue,
                    };
                    if parents.direct.get(child.ix()).map_or(false, |&(p, _)| p == to_u32(ix)) {
                        rows.push((child, to_u32(i), s));
                    }
                }
            }
            rows.sort_unstable_by_key(|&(child, i, _)| (child, i));
            rows
        });
        let lo = rows.partition_point(|&(child, _, _)| child < top);
        let hi = rows.partition_point(|&(child, _, _)| child <= top);
        &rows.as_slice()[lo..hi]
    }

    fn discarded_in_block(&self, top: ExprId) -> bool {
        use blaze_typeck::{Pat, Stmt};
        for &(_, _, s) in self.block_uses(top) {
            let Some(&stmt) = self.body.stmts.get(s.ix()) else { return false };
            match stmt {
                Stmt::Expr { .. } => return true,
                Stmt::Let { pat, .. } if matches!(self.body.pats.get(pat.ix()), Some(Pat::Wild)) => return true,
                Stmt::Let { .. } | Stmt::Item => {}
            }
        }
        false
    }

    fn block_binding(&self, top: ExprId) -> Option<PatId> {
        use blaze_typeck::{Pat, Stmt};
        for &(_, _, s) in self.block_uses(top) {
            if let Stmt::Let { pat, .. } = *self.body.stmts.get(s.ix())? {
                return matches!(self.body.pats.get(pat.ix()), Some(Pat::Bind { .. })).then_some(pat);
            }
        }
        None
    }

    /// Whether an expression `expr` of type `&mut T` is used strictly in a read-only position
    /// (either an immutable `&self` method call, a shared reborrow `&*expr` / `&expr`, or a
    /// discarded statement/`let _ = expr`).
    fn mut_ref_use_is_read_only(&self, expr: ExprId) -> bool {
        use blaze_typeck::{AdjustKind, UnOp};
        let Some((top, parent, pex)) = self.enclosing_use(expr) else { return false };
        match pex {
            Expr::MethodCall { receiver, .. } if receiver == top => {
                let (lo, hi) = self.adjust_rows(top);
                self.ck.adjusts.column::<1>().get(lo..hi).map_or(false, |ks| {
                    ks.iter().any(|k| matches!(k, AdjustKind::Borrow { mutbl: Mutbl::Not, raw: false, .. }))
                        && !ks.iter().any(|k| {
                            matches!(
                                k,
                                AdjustKind::Borrow { mutbl: Mutbl::Mut, .. }
                                    | AdjustKind::Borrow { raw: true, .. }
                                    | AdjustKind::Deref { overloaded: Some(Mutbl::Mut) }
                                    | AdjustKind::Unsize
                            )
                        })
                })
            }
            Expr::Ref { mutbl: Mutbl::Not, operand } if operand == top => true,
            Expr::Unary { op: UnOp::Deref, operand } if operand == top => {
                let Some(gp) = self.direct_expr_parent(parent) else { return false };
                matches!(self.body.exprs.get(gp.ix()), Some(&Expr::Ref { mutbl: Mutbl::Not, operand: op }) if op == parent)
            }
            Expr::Block { tail, .. } if tail != Some(top) => self.discarded_in_block(top),
            Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..) | Expr::Block { .. }
            | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
            | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
            | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. }
            | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. }
            | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. }
            | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. }
            | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore
            | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. }
            | Expr::Asm { .. } => false,
        }
    }

    /// Whether an `Expr::Ref { mutbl: Mutbl::Mut, .. }` expression `ref_expr` never mutates or
    /// escapes: either used directly in a read-only position (e.g. `(&mut r).len()`), or bound to
    /// a simple `let p = &mut r;` local whose every use in the body is read-only (e.g.
    /// `{ let p = &mut r; let _ = p.len(); }`).
    fn mut_ref_expr_is_read_only(&self, ref_expr: ExprId) -> bool {
        let (lo, hi) = self.adjust_rows(ref_expr);
        if self.ck.adjusts.column::<1>().get(lo..hi).map_or(false, |ks| {
            ks.iter().any(|k| {
                matches!(
                    k,
                    blaze_typeck::AdjustKind::Borrow { mutbl: Mutbl::Mut, .. }
                        | blaze_typeck::AdjustKind::Borrow { raw: true, .. }
                        | blaze_typeck::AdjustKind::Deref { overloaded: Some(Mutbl::Mut) }
                        | blaze_typeck::AdjustKind::Unsize
                )
            })
        }) {
            return false;
        }
        if self.mut_ref_use_is_read_only(ref_expr) {
            return true;
        }
        let Some((top, _, Expr::Block { tail, .. })) = self.enclosing_use(ref_expr) else { return false };
        if tail == Some(top) {
            return false;
        }
        let Some(alias_pat) = self.block_binding(top) else { return false };
        for &(_, use_e) in self.local_uses(alias_pat) {
            if !self.mut_ref_use_is_read_only(use_e) {
                return false;
            }
        }
        true
    }

    /// Whether `call_expr` (`callee(arg_expr)`) is a single-argument call to a purely parametric
    /// sink (`fn<T>(_: T) -> ()` with zero trait/outlives clauses, e.g. `core::mem::drop`), which
    /// cannot invoke or poll a closure/async-block argument and does not return it.
    fn call_is_parametric_sink(&self, call_expr: ExprId, callee: ExprId, arg_expr: ExprId, arg_top: ExprId) -> bool {
        let (alo, ahi) = self.adjust_rows(arg_expr);
        if alo != ahi {
            return false;
        }
        if arg_top != arg_expr {
            let (tlo, thi) = self.adjust_rows(arg_top);
            if tlo != thi {
                return false;
            }
        }
        let mut cal = callee;
        let max_steps = self.body.exprs.len().saturating_add(1);
        for _ in 0..max_steps {
            let Some(&Expr::Paren(inner)) = self.body.exprs.get(cal.ix()) else { break };
            cal = inner;
        }
        let Some(item) = self.call_item(call_expr, cal) else {
            return false;
        };
        if !self.ck.call_selections(call_expr).iter().all(|s| self.facts.trait_relates_nothing(s.trait_)) {
            return false;
        }
        let Ok(sig) = self.facts.regions().sig(item) else {
            return false;
        };
        if sig.params.count() != 0 {
            return false;
        }
        let heads = self.facts.region_tys().unwrap_or(self.tys);
        let Ok(PNode::FnPtr(l, _)) = heads.node(sig.col.ty()) else {
            return false;
        };
        let Ok(&[inp, out]) = heads.list(l) else {
            return false;
        };
        if !matches!(heads.node(inp), Ok(PNode::Param(0))) {
            return false;
        }
        if !matches!(heads.node(out), Ok(PNode::Tuple(el)) if heads.list(el).map_or(false, |es| es.is_empty())) {
            return false;
        }
        if !self.facts.regions().clauses(item).map_or(false, |cls| {
            cls.iter().all(|cv| {
                cv.outlives.is_none()
                    && matches!(heads.node(cv.col.ty()), Ok(PNode::ExTrait(tr, _)) if self.facts.trait_relates_nothing(tr))
            })
        }) {
            return false;
        }
        self.facts.regions().outlives(item).map_or(false, |o| o.is_empty())
    }

    /// Whether a use `use_e` of a deferred closure or async-block value is strictly discarded or
    /// passed directly to a parametric sink like `core::mem::drop`, so it can never invoke or
    /// poll the deferred body.
    fn deferred_use_never_executes(&self, use_e: ExprId) -> bool {
        let Some((top, parent, pex)) = self.enclosing_use(use_e) else { return false };
        if matches!(pex, Expr::Block { tail, .. } if tail != Some(top)) {
            self.discarded_in_block(top)
        } else if let Expr::Call { callee, args } = pex {
            Self::indexed_slice(self.body.expr_lists, args) == Some(&[top])
                && self.call_is_parametric_sink(parent, callee, use_e, top)
        } else {
            false
        }
    }

    /// If `expr` (possibly parenthesized, with no adjustments on any step) is the direct
    /// initializer of a simple `let alias = expr;` binding in an enclosing block, returns `alias`.
    fn deferred_expr_bound_local(&self, expr: ExprId) -> Option<PatId> {
        let (lo, hi) = self.adjust_rows(expr);
        if lo != hi {
            return None;
        }
        let mut top = expr;
        let max_steps = self.body.exprs.len().saturating_add(1);
        for _ in 0..max_steps {
            let p = self.direct_expr_parent(top)?;
            if matches!(self.body.exprs.get(p.ix()), Some(&Expr::Paren(_))) {
                let (plo, phi) = self.adjust_rows(p);
                if plo != phi {
                    return None;
                }
                top = p;
            } else {
                break;
            }
        }
        let parent = self.direct_expr_parent(top)?;
        let &Expr::Block { tail, .. } = self.body.exprs.get(parent.ix())? else { return None };
        if tail == Some(top) {
            return None;
        }
        self.block_binding(top)
    }

    /// Whether a deferred `Expr::Closure` or `Expr::AsyncBlock` expression `deferred_expr` may
    /// execute (invoked, polled, or escaped to unknown code). Returns `false` only when the
    /// deferred value is directly discarded/dropped or bound through zero or more simple
    /// `let alias = prev;` move aliases whose every terminal use in the body is discarded or
    /// passed directly to a parametric sink like `drop`.
    fn deferred_body_may_execute(&self, deferred_expr: ExprId) -> bool {
        if self.deferred_use_never_executes(deferred_expr) {
            return false;
        }
        let Some(first_pat) = self.deferred_expr_bound_local(deferred_expr) else {
            return true;
        };
        let mut worklist: ScratchVec<PatId, A> = ScratchVec::new_in(self.alloc);
        let mut visited: BTreeSet<PatId, A> = BTreeSet::new_in(self.alloc);
        worklist.push(first_pat);
        visited.insert(first_pat);
        let max_locals = self.body.pats.len().saturating_add(1);
        let mut steps = 0usize;
        while let Some(alias_pat) = worklist.pop() {
            steps += 1;
            if steps > max_locals {
                return true;
            }
            for &(_, use_e) in self.local_uses(alias_pat) {
                if self.deferred_use_never_executes(use_e) {
                    continue;
                }
                if let Some(next_pat) = self.deferred_expr_bound_local(use_e) {
                    if visited.insert(next_pat) {
                        worklist.push(next_pat);
                    }
                    continue;
                }
                return true;
            }
        }
        false
    }

    /// Whether a statement `stmt_id` contains an assignment or mutable borrow writing to `target`.
    fn stmt_writes_local(
        &self,
        stmt_id: blaze_typeck::StmtId,
        target: PatId,
        skip_assign: Option<ExprId>,
        skip_use: Option<ExprId>,
    ) -> bool {
        use blaze_typeck::Stmt;
        let Some(st) = self.body.stmts.get(stmt_id.ix()) else {
            return false;
        };
        match *st {
            Stmt::Let { init, else_, .. } => {
                init.map_or(false, |i| self.expr_subtree_writes_local(i, target, skip_assign, skip_use))
                    || else_.map_or(false, |el| self.expr_subtree_writes_local(el, target, skip_assign, skip_use))
            }
            Stmt::Expr { expr, .. } => self.expr_subtree_writes_local(expr, target, skip_assign, skip_use),
            Stmt::Item => false,
        }
    }

    /// Visit each edge once in parent order. Only extra edges require sorting.
    fn expr_parents_table(&self) -> &ExprParents<A> {
        self.expr_parents.get_or_init(|| {
            let body = self.body;
            let mut direct = ScratchVec::with_capacity_in(body.exprs.len(), self.alloc);
            direct.resize(body.exprs.len(), (u32::MAX, u32::MAX));
            let mut extra = ScratchVec::new_in(self.alloc);
            for (ix, &ex) in body.exprs.iter().enumerate() {
                let pe = to_u32(ix);
                let mut set = |child: ExprId, position: u32| {
                    if let Some((parent, index)) = direct.get_mut(child.ix()) {
                        if *parent == u32::MAX {
                            *parent = pe;
                        }
                        if *parent == pe {
                            if *index == u32::MAX {
                                *index = position;
                            }
                            return;
                        }
                    }
                    extra.push((child, ExprId(pe)));
                };
                // Only list operands get a position. A callee, receiver, struct base,
                // scrutinee or guard must never be mistaken for one of those operands.
                if let Expr::Call { args, .. } | Expr::MethodCall { args, .. } | Expr::Tuple { elems: args } = ex {
                    if let Expr::Call { callee, .. } | Expr::MethodCall { receiver: callee, .. } = ex {
                        set(callee, u32::MAX);
                    }
                    if let Some(es) = Self::indexed_slice(body.expr_lists, args) {
                        for (i, &arg) in es.iter().enumerate() {
                            set(arg, to_u32(i));
                        }
                    }
                } else if let Expr::Struct { fields, base, .. } | Expr::Record { fields, base } = ex {
                    if let Some(fs) = Self::indexed_slice(body.field_inits, fields) {
                        for (i, f) in fs.iter().enumerate() {
                            set(f.expr, to_u32(i));
                        }
                    }
                    if let Some(b) = base.expr() {
                        set(b, u32::MAX);
                    }
                } else if let Expr::Match { scrutinee, arms } = ex {
                    set(scrutinee, u32::MAX);
                    if let Some(rows) = Self::indexed_slice(body.arms, arms) {
                        for (i, arm) in rows.iter().enumerate() {
                            if let Some(g) = arm.guard {
                                set(g, u32::MAX);
                            }
                            set(arm.body, to_u32(i));
                        }
                    }
                } else if !matches!(ex, Expr::Asm { .. }) {
                    super::visit_expr_children(body, ex, true, |child| set(child, u32::MAX));
                }
            }
            extra.sort_unstable_by_key(|&edge| edge);
            extra.dedup();
            ExprParents {
                direct,
                extra,
                uses: core::cell::OnceCell::new(),
                statements: core::cell::OnceCell::new(),
            }
        })
    }

    /// Finds the direct parent `ExprId` of `child` in `self.body.exprs`, in `O(1)`.
    fn direct_expr_parent(&self, child: ExprId) -> Option<ExprId> {
        let &(p, _) = self.expr_parents_table().direct.get(child.ix())?;
        (p != u32::MAX).then_some(ExprId(p))
    }

    fn operand_index(&self, child: ExprId) -> Option<usize> {
        let &(_, i) = self.expr_parents_table().direct.get(child.ix())?;
        (i != u32::MAX).then_some(to_usize(i))
    }

    fn expr_parents_of(&self, child: ExprId) -> (Option<ExprId>, &[(ExprId, ExprId)]) {
        let extra = self.expr_parents_table().extra.as_slice();
        let lo = extra.partition_point(|&(c, _)| c < child);
        let hi = extra.partition_point(|&(c, _)| c <= child);
        (self.direct_expr_parent(child), &extra[lo..hi])
    }

    fn local_uses(&self, pat: PatId) -> &[(PatId, ExprId)] {
        let uses = self.expr_parents_table().uses.get_or_init(|| {
            let mut rows = ScratchVec::new_in(self.alloc);
            for (i, &expr) in self.body.exprs.iter().enumerate() {
                if let Expr::Local(p) = expr {
                    rows.push((p, ExprId(to_u32(i))));
                }
            }
            rows.sort_unstable_by_key(|&row| row);
            rows
        });
        let lo = uses.partition_point(|&(p, _)| p < pat);
        let hi = uses.partition_point(|&(p, _)| p <= pat);
        &uses.as_slice()[lo..hi]
    }

    /// Whether any assignment writing to `target` (direct or destructuring) can execute before
    /// `use_expr` (including via any enclosing loop back-edge), ignoring assignments in statements
    /// strictly after `use_expr` outside loops.
    fn local_written_before(&self, target: PatId, use_expr: ExprId, skip_assign: Option<ExprId>) -> bool {
        use blaze_typeck::Stmt;
        // Walk from `use_expr` up to `self.body.root`.
        let mut child = use_expr;
        let max_depth = self.body.exprs.len().saturating_add(1);
        let skip_use = Some(use_expr);
        for _ in 0..max_depth {
            if child == self.body.root {
                return false;
            }
            let Some(parent) = self.direct_expr_parent(child) else {
                // Unreachable from `body.root`: fall back conservatively to scanning the whole body.
                return self.expr_subtree_writes_local(self.body.root, target, skip_assign, skip_use);
            };
            let Some(&pex) = self.body.exprs.get(parent.ix()) else {
                return true;
            };
            match pex {
                Expr::Loop { .. } => {
                    // Loop back-edge: any write anywhere in the loop body can reach `use_expr`.
                    if self.expr_subtree_writes_local(parent, target, skip_assign, skip_use) {
                        return true;
                    }
                }
                Expr::Closure { .. } | Expr::AsyncBlock { .. } => {
                    // A closure/async body can run at any later point in the enclosing fn.
                    return self.expr_subtree_writes_local(self.body.root, target, skip_assign, skip_use);
                }
                Expr::Block { stmts, tail, .. } => {
                    if let Some(ss) = Self::indexed_slice(self.body.stmt_lists, stmts) {
                        if tail == Some(child) {
                            for &s in ss {
                                if self.stmt_writes_local(s, target, skip_assign, skip_use) {
                                    return true;
                                }
                            }
                        } else {
                            for &s in ss {
                                let Some(st) = self.body.stmts.get(s.ix()) else { continue };
                                match *st {
                                    Stmt::Let { init, .. } if init == Some(child) => break,
                                    Stmt::Let { init, else_, .. } if else_ == Some(child) => {
                                        if init.map_or(false, |i| self.expr_subtree_writes_local(i, target, skip_assign, skip_use)) {
                                            return true;
                                        }
                                        break;
                                    }
                                    Stmt::Expr { expr, .. } if expr == child => break,
                                    Stmt::Let { .. } | Stmt::Expr { .. } | Stmt::Item => {
                                        if self.stmt_writes_local(s, target, skip_assign, skip_use) {
                                            return true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                Expr::Binary { lhs, rhs, .. } | Expr::Index { base: lhs, index: rhs } if rhs == child => {
                    if self.expr_subtree_writes_local(lhs, target, skip_assign, skip_use) {
                        return true;
                    }
                }
                Expr::Assign { lhs, rhs } => {
                    // In Rust `lhs = rhs` evaluates `rhs` first, then `lhs`, then stores into
                    // `lhs`. The store to `lhs` itself executes after both operands, so it never
                    // precedes a use inside `rhs` or `lhs`. When `child == lhs`, `rhs` has
                    // already executed and may contain writes to `target`.
                    if lhs == child && self.expr_subtree_writes_local(rhs, target, skip_assign, skip_use) {
                        return true;
                    }
                }
                Expr::AssignOp { lhs, rhs, .. } => {
                    // Primitive compound assignments evaluate `rhs` first, then `lhs`, then store
                    // into `lhs` (matching `Expr::Assign`). Overloaded compound assignments
                    // (`AddAssign::add_assign(&mut lhs, rhs)`) evaluate `lhs` before `rhs`.
                    let primitive = |id| self.expr_ty(id).ok().and_then(|t| self.tys.node(t).ok()).map_or(false, |n| {
                        matches!(n, PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Bool)
                    });
                    let (first, second) = if self.callee_of(parent).is_none() && primitive(lhs) && primitive(rhs) {
                        (rhs, lhs)
                    } else {
                        (lhs, rhs)
                    };
                    if second == child && self.expr_subtree_writes_local(first, target, skip_assign, skip_use) {
                        return true;
                    }
                }
                Expr::Repeat { elem, count, .. } if count == Some(child) => {
                    if self.expr_subtree_writes_local(elem, target, skip_assign, skip_use) {
                        return true;
                    }
                }
                Expr::Tuple { elems } | Expr::Array { elems } | Expr::FormatArgs { args: elems, .. }
                | Expr::Call { args: elems, .. } | Expr::MethodCall { args: elems, .. } => {
                    if let Expr::Call { callee, .. } | Expr::MethodCall { receiver: callee, .. } = pex {
                        if callee == child {
                            child = parent;
                            continue;
                        }
                        if self.expr_subtree_writes_local(callee, target, skip_assign, skip_use) {
                            return true;
                        }
                    }
                    if let Some(es) = Self::indexed_slice(self.body.expr_lists, elems) {
                        for &el in es {
                            if el == child {
                                break;
                            }
                            if self.expr_subtree_writes_local(el, target, skip_assign, skip_use) {
                                return true;
                            }
                        }
                    }
                }
                Expr::Struct { fields, .. } | Expr::Record { fields, .. } => {
                    if let Some(fs) = Self::indexed_slice(self.body.field_inits, fields) {
                        for f in fs {
                            if f.expr == child {
                                break;
                            }
                            if self.expr_subtree_writes_local(f.expr, target, skip_assign, skip_use) {
                                return true;
                            }
                        }
                    }
                }
                Expr::If { cond, then, else_ } if then == child || else_ == Some(child) => {
                    if self.expr_subtree_writes_local(cond, target, skip_assign, skip_use) {
                        return true;
                    }
                }
                Expr::Match { scrutinee, arms } if scrutinee != child => {
                    if self.expr_subtree_writes_local(scrutinee, target, skip_assign, skip_use) {
                        return true;
                    }
                    if let Some(as_) = Self::indexed_slice(self.body.arms, arms) {
                        for arm in as_ {
                            if arm.body == child
                                && arm.guard.map_or(false, |g| self.expr_subtree_writes_local(g, target, skip_assign, skip_use))
                            {
                                return true;
                            }
                        }
                    }
                }
                Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..) | Expr::If { .. }
                | Expr::Let { .. } | Expr::Match { .. } | Expr::Break { .. } | Expr::Continue { .. }
                | Expr::Return { .. } | Expr::Become { .. } | Expr::Field { .. } | Expr::TupleField { .. }
                | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Ref { .. } | Expr::Cast { .. }
                | Expr::Repeat { .. } | Expr::Index { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. }
                | Expr::ConstBlock { .. } | Expr::Asm { .. } => {}
            }
            child = parent;
        }
        true
    }

    /// Traces a container expression `start` (whose adjusted type is the root of `path`) back to a
    /// declared head (`static`, `const`, struct field, callee output, or owner parameter),
    /// transforming `path` step-by-step along every resolved call, deref, field, constructor,
    /// destructuring pattern, and local binding, and projecting the root head's `HeadRegions`
    /// along the exact final path.

    fn trace_dyn_path(
        &self,
        start: ExprId,
        mut path: ScratchVec<DynPathStep, A>,
        skip_assign: Option<ExprId>,
        heads: &crate::Columns<'_>,
        want_dyn: PTy,
        e: ExprId,
    ) -> Result<Option<(PTy, &'b [Region], u32)>, Refusal> {
        use blaze_typeck::{Def, Stmt, UnOp};

        let facts: &'b F = self.facts;
        let max_steps = self.body.exprs.len().saturating_add(self.body.stmts.len()).saturating_add(16);
        let mut visited: BTreeSet<ExprId, A> = BTreeSet::new_in(self.alloc);
        let mut cur = start;
        for _ in 0..max_steps {
            if !visited.insert(cur) {
                return Ok(None);
            }
            if !self.adjust_dyn_path(cur, &mut path, true, heads, e) {
                return Ok(None);
            }
            let expr = self.expr(cur)?;
            match expr {
                Expr::Paren(i) | Expr::Block { tail: Some(i), .. } => cur = i,
                Expr::Ref { operand: i, .. } => {
                    if path.last() != Some(&DynPathStep::RefInner) {
                        return Ok(None);
                    }
                    path.pop();
                    cur = i;
                }
                Expr::Unary { op: UnOp::Deref, operand: i } => {
                    let Ok(op_ty) = self.adjusted_ty(i) else { return Ok(None) };
                    match self.node(op_ty, e)? {
                        PNode::Ref(..) => path.push(DynPathStep::RefInner),
                        PNode::Ptr(..) => path.push(DynPathStep::PtrInner),
                        PNode::Adt(k, _) if facts.adt(k).map_or(false, |a| a.is_box) => {
                            path.push(DynPathStep::AdtArg(0));
                        }
                        PNode::Adt(..) => {
                            if !self.reverse_overloaded_deref(op_ty, &mut path, heads, e) {
                                return Ok(None);
                            }
                        }
                        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                        | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::OutRef(..)
                        | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                        | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                        | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                        | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                        | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Ok(None),
                    }
                    cur = i;
                }
                Expr::Index { base, .. } => {
                    let Ok(base_ty) = self.adjusted_ty(base) else { return Ok(None) };
                    let node = self.node(base_ty, e)?;
                    if let PNode::Array(..) = node {
                        path.push(DynPathStep::ArrayElem)
                    } else if let PNode::Slice(_) = node {
                        path.push(DynPathStep::SliceElem)
                    } else {
                        return Ok(None)
                    }
                    cur = base;
                }
                Expr::Path(_) => match self.expr_def(cur) {
                    Some(Def::Static(item, _) | Def::Const(item)) => {
                        let Ok(sig) = facts.sig(item) else { return Ok(None) };
                        let Some(out_slots) = sig.output() else { return Ok(None) };
                        let Ok(out_ty) = self.sig_declared(sig, sig.inputs(), e) else { return Ok(None) };
                        let base = self.fn_sig_param_binder(sig, sig.inputs(), heads);
                        return self.project_head_path(out_ty, out_slots, base, &path, heads, want_dyn, e);
                    }
                    Some(Def::Fn(_) | Def::Ctor { .. } | Def::Adt(_) | Def::Trait(_) | Def::TyParam(_)
                    | Def::Prim(_) | Def::SelfTy | Def::Alias(_)) | None => return Ok(None),
                },
                Expr::TupleField { base, index } => {
                    path.push(DynPathStep::TupleElem(index));
                    cur = base;
                }
                Expr::Field { base, .. } => {
                    let Some(fi) = self.field_of(cur) else { return Ok(None) };
                    let Some(adt) = self.peel_field_adt(base, e)? else { return Ok(None) };
                    let Ok(col) = facts.regions().field(adt, 0, fi) else { return Ok(None) };
                    if let Some(m) = self.project_head_path(col.ty(), col.as_slice(), 0, &path, heads, want_dyn, e)? {
                        return Ok(Some(m));
                    }
                    let Some((param_p, rem_start)) = self.match_head_path_to_param(col.ty(), &path, heads, e) else {
                        return Ok(None);
                    };
                    Self::replace_path_prefix(&mut path, &[DynPathStep::AdtArg(param_p)], rem_start);
                    // Account for any auto-deref on `base` to reach `adt`.
                    let Ok(mut bt) = self.adjusted_ty(base) else { return Ok(None) };
                    let mut derefs: ScratchVec<DynPathStep, A> = ScratchVec::new_in(self.alloc);
                    let mut reached = false;
                    for _ in 0..MOST_POSITIONS {
                        match self.node(bt, e)? {
                            PNode::Adt(k, _) if k == adt => {
                                reached = true;
                                break;
                            }
                            PNode::Ref(_, inner) => {
                                derefs.push(DynPathStep::RefInner);
                                bt = inner;
                            }
                            PNode::Adt(k, l) if facts.adt(k).map_or(false, |a| a.is_box) => {
                                let Some(&inner) = self.list(l, e)?.first() else { return Ok(None) };
                                derefs.push(DynPathStep::AdtArg(0));
                                bt = inner;
                            }
                            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                            | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
                            | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..)
                            | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                            | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                            | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
                            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Ok(None),
                        }
                    }
                    if !reached {
                        return Ok(None);
                    }
                    if !derefs.is_empty() {
                        Self::replace_path_prefix(&mut path, &derefs, 0);
                    }
                    cur = base;
                }
                Expr::Struct { fields, .. } | Expr::Record { fields, .. } => {
                    let Some(&DynPathStep::AdtArg(param_p)) = path.last() else { return Ok(None) };
                    let Some((adt, variant)) = self.struct_variant(cur) else { return Ok(None) };
                    let Some(fs) = Self::indexed_slice(self.body.field_inits, fields) else { return Ok(None) };
                    let mut chosen: Option<(ExprId, ScratchVec<DynPathStep, A>)> = None;
                    let mut prefix: ScratchVec<DynPathStep, A> = ScratchVec::new_in(self.alloc);
                    for f in fs {
                        let Some(fi) = facts.field(adt, variant, f.name) else { continue };
                        let Ok(col) = facts.regions().field(adt, variant, fi) else { continue };
                        if self.find_unique_param_path(col.ty(), param_p, heads, &mut prefix, e) {
                            if chosen.is_some() {
                                return Ok(None);
                            }
                            chosen = Some((f.expr, core::mem::replace(&mut prefix, ScratchVec::new_in(self.alloc))));
                        }
                    }
                    let Some((field_expr, field_prefix)) = chosen else { return Ok(None) };
                    Self::replace_path_prefix(&mut path, &field_prefix, 1);
                    cur = field_expr;
                }
                Expr::Call { .. } | Expr::MethodCall { .. } => {
                    let (item, source) = if let Expr::Call { callee, args } = expr {
                        if let Some(Def::Ctor { adt, variant, .. }) = self.expr_def(callee) {
                            let Some(&DynPathStep::AdtArg(param_p)) = path.last() else { return Ok(None) };
                            let Some(es) = Self::indexed_slice(self.body.expr_lists, args) else { return Ok(None) };
                            let mut chosen: Option<(ExprId, ScratchVec<DynPathStep, A>)> = None;
                            let mut prefix: ScratchVec<DynPathStep, A> = ScratchVec::new_in(self.alloc);
                            for (j, &arg_e) in es.iter().enumerate() {
                                let Ok(col) = facts.regions().field(adt, variant, to_u32(j)) else { continue };
                                if self.find_unique_param_path(col.ty(), param_p, heads, &mut prefix, e) {
                                    if chosen.is_some() {
                                        return Ok(None);
                                    }
                                    chosen = Some((arg_e, core::mem::replace(&mut prefix, ScratchVec::new_in(self.alloc))));
                                }
                            }
                            let Some((arg_e, field_prefix)) = chosen else { return Ok(None) };
                            Self::replace_path_prefix(&mut path, &field_prefix, 1);
                            cur = arg_e;
                            continue;
                        }
                        let only = if let Some(&[arg]) = Self::indexed_slice(self.body.expr_lists, args) { Some(arg) } else { None };
                        (self.call_item(cur, callee), only)
                    } else if let Expr::MethodCall { receiver, .. } = expr {
                        (self.callee_of(cur).map(|(k, _)| k), Some(receiver))
                    } else {
                        return Ok(None);
                    };
                    let Some(item) = item else { return Ok(None) };
                    let Ok(sig) = facts.sig(item) else { return Ok(None) };
                    let Some(out_slots) = sig.output() else { return Ok(None) };
                    let Ok(out_ty) = self.sig_declared(sig, sig.inputs(), e) else { return Ok(None) };
                    let base = self.fn_sig_param_binder(sig, sig.inputs(), heads);
                    if let Some(m) = self.project_head_path(out_ty, out_slots, base, &path, heads, want_dyn, e)? {
                        return Ok(Some(m));
                    }
                    let Some(input) = source else { return Ok(None) };
                    let Some((param, rem)) = self.match_head_path_to_param(out_ty, &path, heads, e) else { return Ok(None) };
                    let slot = if matches!(expr, Expr::MethodCall { .. }) {
                        0
                    } else {
                        let Some(slot) = self.call_explicit_slot(cur, 0) else { return Ok(None) };
                        let Ok(slot) = u32::try_from(slot) else { return Ok(None) };
                        slot
                    };
                    let Ok(in_ty) = self.sig_declared(sig, slot, e) else { return Ok(None) };
                    let mut prefix = ScratchVec::new_in(self.alloc);
                    if !self.find_unique_param_path(in_ty, param, heads, &mut prefix, e) {
                        return Ok(None);
                    }
                    Self::replace_path_prefix(&mut path, &prefix, rem);
                    cur = input;
                }
                Expr::Match { scrutinee, arms } => {
                    let Some(arm_list) = Self::indexed_slice(self.body.arms, arms) else { return Ok(None) };
                    let mut live_arm: Option<&blaze_typeck::Arm> = None;
                    for arm in arm_list.iter() {
                        if self.expr_ty(arm.body).map_or(false, |bt| matches!(self.node(bt, e), Ok(PNode::Never))) {
                            continue;
                        }
                        if live_arm.is_some() {
                            return Ok(None);
                        }
                        live_arm = Some(arm);
                    }
                    let Some(arm) = live_arm else { return Ok(None) };
                    if let Expr::Local(v) = self.expr(arm.body)? {
                        if self.pat_contains(arm.pat, v)? {
                            match self.trace_pat_bind(arm.pat, v, &mut path, heads, want_dyn, e)? {
                                Some(Some(m)) => return Ok(Some(m)),
                                Some(None) => {
                                    cur = scrutinee;
                                    continue;
                                }
                                None => return Ok(None),
                            }
                        }
                    }
                    cur = arm.body;
                }
                Expr::Local(p) => {
                    // 1. Direct or destructured owner parameter (e.g. `Holder { readers }: Holder<Vec<Reader>>`).
                    let mut owner_param: Option<(usize, PatId)> = None;
                    for (ix, &param_pat) in self.body.params.iter().enumerate() {
                        if self.pat_contains(param_pat, p)? {
                            owner_param = Some((ix, param_pat));
                            break;
                        }
                    }
                    if let Some((param_ix, param_pat)) = owner_param {
                        match self.trace_pat_bind(param_pat, p, &mut path, heads, want_dyn, e)? {
                            Some(Some(m)) => return Ok(Some(m)),
                            Some(None) => {
                                let Ok(param32) = u32::try_from(param_ix) else { return Ok(None) };
                                let Ok(own_sig) = facts.sig(self.body.owner) else { return Ok(None) };
                                let Some(in_slots) = own_sig.input(param32) else { return Ok(None) };
                                let Ok(in_ty) = self.sig_declared(own_sig, param32, e) else { return Ok(None) };
                                let base = self.fn_sig_param_binder(own_sig, param32, heads);
                                return self.project_head_path(in_ty, in_slots, base, &path, heads, want_dyn, e);
                            }
                            None => return Ok(None),
                        }
                    }
                    // 2. Local bound by `let pat = init`, `match scrutinee { pat => .. }`, or
                    //    `if let pat = init`, provided no direct or destructuring assignment can
                    //    overwrite `p` before this use `cur` (including via any enclosing loop).
                    if self.local_written_before(p, cur, skip_assign) {
                        return Ok(None);
                    }
                    let mut source: Option<(PatId, ExprId)> = None;
                    for stmt in self.body.stmts.iter() {
                        if let Stmt::Let { pat, ty, init: Some(i), .. } = *stmt {
                            if !self.pat_contains(pat, p)? { continue }
                            if ty.is_some() || source.is_some() {
                                return Ok(None);
                            }
                            source = Some((pat, i));
                        }
                    }
                    for expr in self.body.exprs.iter() {
                        if let Expr::Let { pat, init } = *expr {
                            if !self.pat_contains(pat, p)? { continue }
                            if source.is_some() {
                                return Ok(None);
                            }
                            source = Some((pat, init));
                        } else if let Expr::Match { scrutinee, arms } = *expr {
                            if let Some(arm_list) = Self::indexed_slice(self.body.arms, arms) {
                                for arm in arm_list.iter() {
                                    if self.pat_contains(arm.pat, p)? {
                                        if source.is_some() {
                                            return Ok(None);
                                        }
                                        source = Some((arm.pat, scrutinee));
                                    }
                                }
                            }
                        }
                    }
                    let Some((bind_pat, init)) = source else { return Ok(None) };
                    match self.trace_pat_bind(bind_pat, p, &mut path, heads, want_dyn, e)? {
                        Some(Some(m)) => return Ok(Some(m)),
                        Some(None) => cur = init,
                        None => return Ok(None),
                    }
                }
                Expr::Missing | Expr::Lit(..) | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. }
                | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
                | Expr::Become { .. } | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. }
                | Expr::AssignOp { .. } | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. }
                | Expr::Repeat { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..)
                | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. }
                | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => return Ok(None),
            }
        }
        Ok(None)
    }

    /// Count binders in signature order, with a separate traversal budget per root.
    fn count_head_binders(&self, roots: &[PTy], heads: &crate::Columns<'_>) -> u32 {
        use crate::RegionTypes;
        let mut binders = 0u32;
        for &root in roots {
            // A rejected child or exhausted budget can leave siblings pending.
            // They must never consume the next root's traversal budget.
            let mut stack = super::SmallStack::<PTy, 16, A>::new_in(self.alloc);
            stack.push(root);
            let mut steps = 0u32;
            while let Some(t) = stack.pop() {
                steps += 1;
                if steps > MOST_POSITIONS {
                    break;
                }
                let Ok(n) = heads.node(t) else { break };
                if matches!(n, PNode::FnPtr(..) | PNode::Dynamic(_)) {
                    binders = binders.saturating_add(1);
                }
                if let Ok(ks) = heads.kids(t) {
                    for ci in (0..ks.len()).rev() {
                        if let Some(child) = ks.get(ci) {
                            stack.push(child);
                        }
                    }
                }
            }
        }
        binders
    }

    /// Projects head-table `(root, slots, base_binder)` along the exact outer-to-inner `path` and
    /// returns `Some((dyn_ty, dyn_slots, dyn_binder))` iff the target node is a `PNode::Dynamic`
    /// whose predicates match `want_dyn`.

    fn project_head_path(
        &self,
        root: PTy,
        slots: &'b [Region],
        base_binder: u32,
        path: &[DynPathStep],
        heads: &crate::Columns<'_>,
        want_dyn: PTy,
        e: ExprId,
    ) -> Result<Option<(PTy, &'b [Region], u32)>, Refusal> {
        use crate::RegionTypes;
        let PNode::Dynamic(want_preds) = self.node(want_dyn, e)? else { return Ok(None) };
        let want_list = self.list(want_preds, e)?;

        let mut cur = root;
        let mut cur_slots = slots;
        let mut cur_binder = base_binder;
        for &step in path.iter().rev() {
            let Ok(node) = self.head_node(cur, e) else { return Ok(None) };
            match (step, node) {
                (DynPathStep::RefInner, PNode::Ref(_, inner)) => {
                    let Some(rest) = cur_slots.get(1..) else { return Ok(None) };
                    cur = inner;
                    cur_slots = rest;
                }
                (DynPathStep::PtrInner, PNode::Ptr(_, inner))
                | (DynPathStep::SliceElem, PNode::Slice(inner))
                | (DynPathStep::ArrayElem, PNode::Array(inner, _)) => {
                    cur = inner;
                }
                (DynPathStep::TupleElem(idx), PNode::Tuple(_)) | (DynPathStep::AdtArg(idx), PNode::Adt(..)) => {
                    let Ok(own) = heads.own(cur) else { return Ok(None) };
                    let Ok(kids) = heads.kids(cur) else { return Ok(None) };
                    if idx >= kids.len() {
                        return Ok(None);
                    }
                    let Some(mut rest) = cur_slots.get(own.len()..) else { return Ok(None) };
                    for k in 0..=idx {
                        let Some(kid) = kids.get(k) else { return Ok(None) };
                        let Ok(kc) = heads.count(kid) else { return Ok(None) };
                        if kc.len() > rest.len() {
                            return Ok(None);
                        }
                        let (kslots, next_rest) = rest.split_at(kc.len());
                        rest = next_rest;
                        if k == idx {
                            cur = kid;
                            cur_slots = kslots;
                        } else {
                            cur_binder = cur_binder.saturating_add(self.count_head_binders(core::slice::from_ref(&kid), heads));
                        }
                    }
                }
                (DynPathStep::RefInner | DynPathStep::PtrInner | DynPathStep::SliceElem
                | DynPathStep::ArrayElem | DynPathStep::TupleElem(_) | DynPathStep::AdtArg(_), _) => return Ok(None),
            }
        }
        if let Ok(PNode::Dynamic(h_preds)) = self.head_node(cur, e) {
            if self.dyn_preds_match(h_preds, want_list, e)? {
                return Ok(Some((cur, cur_slots, cur_binder)));
            }
        }
        Ok(None)
    }

    /// Walks head-table `head_ty` along outer-to-inner `path`. If a prefix `0..k` lands on
    /// `PNode::Param(p)`, returns `Some((p, k))` where `k` is the number of steps consumed.
    fn match_head_path_to_param(
        &self,
        mut head_ty: PTy,
        path: &[DynPathStep],
        heads: &crate::Columns<'_>,
        e: ExprId,
    ) -> Option<(u32, usize)> {
        use crate::RegionTypes;
        for (k, &step) in path.iter().rev().enumerate() {
            let Ok(node) = self.head_node(head_ty, e) else { return None };
            if let PNode::Param(p) = node {
                return Some((p, k));
            }
            head_ty = match (step, node) {
                (DynPathStep::RefInner, PNode::Ref(_, inner))
                | (DynPathStep::PtrInner, PNode::Ptr(_, inner))
                | (DynPathStep::SliceElem, PNode::Slice(inner))
                | (DynPathStep::ArrayElem, PNode::Array(inner, _)) => inner,
                (DynPathStep::TupleElem(idx), PNode::Tuple(_)) | (DynPathStep::AdtArg(idx), PNode::Adt(..)) => {
                    heads.kids(head_ty).ok()?.get(idx)?
                }
                (DynPathStep::RefInner | DynPathStep::PtrInner | DynPathStep::SliceElem
                | DynPathStep::ArrayElem | DynPathStep::TupleElem(_) | DynPathStep::AdtArg(_), _) => return None,
            };
        }
        let Ok(PNode::Param(p)) = self.head_node(head_ty, e) else { return None };
        Some((p, path.len()))
    }

    /// Finds the unique structural path from `head_ty` down to `PNode::Param(want_param)`, writing
    /// the outer-to-inner steps into `out`. Returns `false` if `want_param` occurs 0 times or more
    /// than once (or only inside a non-structural node like `FnPtr`/`Dynamic`/`Alias`/`Opaque`).
    fn find_unique_param_path(
        &self,
        head_ty: PTy,
        want_param: u32,
        heads: &crate::Columns<'_>,
        out: &mut ScratchVec<DynPathStep, A>,
        e: ExprId,
    ) -> bool {
        use crate::RegionTypes;
        enum Work {
            Enter(PTy, Option<DynPathStep>),
            Leave,
        }
        out.clear();
        let mut found = false;
        let mut cur_path: ScratchVec<DynPathStep, A> = ScratchVec::new_in(self.alloc);
        let mut stack: ScratchVec<Work, A> = ScratchVec::new_in(self.alloc);
        stack.push(Work::Enter(head_ty, None));
        let mut steps = 0u32;
        while let Some(item) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                out.clear();
                return false;
            }
            match item {
                Work::Leave => {
                    cur_path.pop();
                }
                Work::Enter(ty, step) => {
                    if let Some(s) = step {
                        cur_path.push(s);
                        stack.push(Work::Leave);
                    }
                    let Ok(node) = self.head_node(ty, e) else { continue };
                    match node {
                        PNode::Param(p) if p == want_param => {
                            if found {
                                out.clear();
                                return false;
                            }
                            out.extend_from_slice(&cur_path);
                            found = true;
                        }
                        PNode::Ref(_, inner) => stack.push(Work::Enter(inner, Some(DynPathStep::RefInner))),
                        PNode::Ptr(_, inner) => stack.push(Work::Enter(inner, Some(DynPathStep::PtrInner))),
                        PNode::Slice(inner) => stack.push(Work::Enter(inner, Some(DynPathStep::SliceElem))),
                        PNode::Array(inner, _) => stack.push(Work::Enter(inner, Some(DynPathStep::ArrayElem))),
                        PNode::Tuple(_) => {
                            if let Ok(kids) = heads.kids(ty) {
                                for k in (0..kids.len()).rev() {
                                    if let Some(kid) = kids.get(k) {
                                        stack.push(Work::Enter(kid, Some(DynPathStep::TupleElem(k))));
                                    }
                                }
                            }
                        }
                        PNode::Adt(..) => {
                            if let Ok(kids) = heads.kids(ty) {
                                for k in (0..kids.len()).rev() {
                                    if let Some(kid) = kids.get(k) {
                                        stack.push(Work::Enter(kid, Some(DynPathStep::AdtArg(k))));
                                    }
                                }
                            }
                        }
                        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                        | PNode::Never | PNode::Record(..) | PNode::Union(..) | PNode::OutRef(..) | PNode::Pat(..)
                        | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                        | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
                        | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                        | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
                        | PNode::Foreign(..) => {}
                    }
                }
            }
        }
        found
    }

    /// Pre-order binder index of parameter `param_i`'s root node in `sig` (`sig`'s own root
    /// `FnPtr` is binder 0; each preceding `FnPtr`/`Dynamic` in inputs `0..param_i` increments it).
    fn fn_sig_param_binder(&self, sig: crate::lower::SigLife<'_>, param_i: u32, heads: &crate::Columns<'_>) -> u32 {
        use crate::{Kids, RegionTypes};
        let Ok(Kids::List(kids)) = heads.kids(sig.regions().col.ty()) else { return 1 };
        let preceding = &kids[..to_usize(param_i).min(kids.len())];
        self.count_head_binders(preceding, heads).saturating_add(1)
    }

    /// Lays `SigSlot`s for one input or output part of a closure whose signature a `let`'s
    /// written type expects (`let f: fn(..) -> .. = |..| ..;`, `let f: &mut dyn FnMut(..) =
    /// &mut |..| ..;`), reading the expected fn pointer's or object's regions recorded under
    /// `(ce, u32::MAX)` at `root_path` ([`Self::let_sig_recorded`]): `'static` as `'static`, a
    /// named (the enclosing item's) or inferred one the owner's, a late or elided one per call
    /// (one region per binder variable). A position with no record: an input per call, an
    /// output the owner's (as with no expectation read).
    fn lay_let_sig_part(
        &self,
        ce: ExprId,
        root_path: u64,
        root: PTy,
        is_output: bool,
        owner: &mut u32,
        out: &mut ScratchVec<SigSlot, A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let push_default = |n: u32, owner: &mut u32, out: &mut ScratchVec<SigSlot, A>| {
            for _ in 0..n {
                if is_output {
                    out.push(SigSlot::Owner(*owner));
                    *owner += 1;
                } else {
                    out.push(SigSlot::Late(None));
                }
            }
        };
        let push_written = |path: u64, own: u32, owner: &mut u32, out: &mut ScratchVec<SigSlot, A>| {
            match self.body.closure_param_region(ce, u32::MAX, path, own) {
                Some(blaze_typeck::WrittenRegion::Static) => out.push(SigSlot::Static),
                Some(blaze_typeck::WrittenRegion::Named | blaze_typeck::WrittenRegion::Inferred) => {
                    out.push(SigSlot::Owner(*owner));
                    *owner += 1;
                }
                Some(blaze_typeck::WrittenRegion::Late(var)) => {
                    out.push(SigSlot::Late(Some((0, var))));
                }
                Some(blaze_typeck::WrittenRegion::Elided(id)) => {
                    out.push(SigSlot::Late(Some((u32::MAX - 1, id))));
                }
                None if is_output => {
                    out.push(SigSlot::Owner(*owner));
                    *owner += 1;
                }
                None => out.push(SigSlot::Late(None)),
            }
        };
        let mut stack: ScratchVec<(PTy, Option<u64>), A> = ScratchVec::new_in(self.alloc);
        stack.push((root, Some(root_path)));
        let mut steps = 0u32;
        while let Some((t, path)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            let Some(p) = path else {
                push_default(self.npos(t, e)?, owner, out);
                continue;
            };
            // A written `_` at `p` (`let f: &dyn Fn(_) = &|v| ..`): every region its inferred
            // type has is the owner's, as `lay_written_param` lays it.
            if self.body.closure_param_region(ce, u32::MAX, p, 0) == Some(blaze_typeck::WrittenRegion::Inferred) {
                for _ in 0..self.npos(t, e)? {
                    out.push(SigSlot::Owner(*owner));
                    *owner += 1;
                }
                continue;
            }
            match self.node(t, e)? {
                PNode::Ref(_, inner) => {
                    push_written(p, 0, owner, out);
                    stack.push((inner, blaze_typeck::ClosureParamRegion::push_step(p, 0)));
                }
                PNode::Ptr(_, inner) | PNode::Slice(inner) | PNode::Array(inner, _) | PNode::Pat(inner, _) => {
                    stack.push((inner, blaze_typeck::ClosureParamRegion::push_step(p, 0)));
                }
                PNode::Tuple(l) => {
                    for (ci, &child) in self.list(l, e)?.iter().enumerate().rev() {
                        stack.push((child, blaze_typeck::ClosureParamRegion::push_step(p, to_u32(ci))));
                    }
                }
                PNode::Adt(k, l) => {
                    let nl = self.adt_facts(k, e)?.lifetimes;
                    for lt in 0..nl {
                        push_written(p, lt, owner, out);
                    }
                    for (ci, &child) in self.list(l, e)?.iter().enumerate().rev() {
                        stack.push((child, blaze_typeck::ClosureParamRegion::push_step(p, to_u32(ci))));
                    }
                }
                PNode::Alias { trait_, name, args } if <R::Grain as crate::lower::grain::Grain>::SLOTS => {
                    if let Some(nl) = self.facts.alias_lifetimes(trait_, name) {
                        for lt in 0..nl {
                            push_written(p, lt, owner, out);
                        }
                        for (ci, &child) in self.list(args, e)?.iter().enumerate().rev() {
                            stack.push((child, blaze_typeck::ClosureParamRegion::push_step(p, to_u32(ci))));
                        }
                    } else {
                        push_default(self.npos(t, e)?, owner, out);
                    }
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::Record(..) | PNode::Union(..) | PNode::OutRef(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => {
                    push_default(self.npos(t, e)?, owner, out);
                }
            }
        }
        Ok(())
    }

    /// Lays `SigSlot`s for one closure parameter `root` when no expecting clause supplies its
    /// signature regions, walking `root` in exact `npos` pre-order while tracking the structural
    /// child-index path to look up explicitly written `'static` and named enclosing lifetimes in
    /// `BodyView::closure_param_regions`.
    #[expect(clippy::too_many_arguments, reason = "closure id, param index, type, written flag, source, owner counter, output, and expr")]
    fn lay_written_param(
        &self,
        ce: Option<ExprId>,
        param: u32,
        root: PTy,
        param_written: bool,
        from: SigFrom,
        owner: &mut u32,
        out: &mut ScratchVec<SigSlot, A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let inferred_unannotated = from == SigFrom::Inferred && !param_written;
        let mut fn_ptr_slot = 0u32;
        let push_default = |n: u32, in_fn_ptr: bool, fn_ptr_slot: &mut u32, owner: &mut u32, out: &mut ScratchVec<SigSlot, A>| {
            for _ in 0..n {
                if inferred_unannotated {
                    out.push(SigSlot::Owner(*owner));
                    *owner += 1;
                } else if in_fn_ptr {
                    out.push(SigSlot::InnerBound(u32::MAX - 2, *fn_ptr_slot));
                    *fn_ptr_slot = fn_ptr_slot.saturating_add(1);
                } else {
                    out.push(SigSlot::Late(None));
                }
            }
        };
        let push_written = |path: u64, own: u32, in_fn_ptr: bool, fn_ptr_slot: &mut u32, owner: &mut u32, out: &mut ScratchVec<SigSlot, A>| {
            let written = ce.and_then(|c| self.body.closure_param_region(c, param, path, own));
            match written {
                Some(blaze_typeck::WrittenRegion::Static) => out.push(SigSlot::Static),
                Some(blaze_typeck::WrittenRegion::Named | blaze_typeck::WrittenRegion::Inferred) => {
                    out.push(SigSlot::Owner(*owner));
                    *owner += 1;
                }
                Some(blaze_typeck::WrittenRegion::Elided(id)) => {
                    if in_fn_ptr {
                        out.push(SigSlot::InnerBound(u32::MAX - 2, id));
                    } else {
                        out.push(SigSlot::Late(Some((u32::MAX - param, id))));
                    }
                }
                Some(blaze_typeck::WrittenRegion::Late(var)) => {
                    if in_fn_ptr {
                        out.push(SigSlot::InnerBound(u32::MAX - 3, var));
                    } else {
                        out.push(SigSlot::Late(None));
                    }
                }
                None if inferred_unannotated => {
                    out.push(SigSlot::Owner(*owner));
                    *owner += 1;
                }
                None if in_fn_ptr => {
                    out.push(SigSlot::InnerBound(u32::MAX - 2, *fn_ptr_slot));
                    *fn_ptr_slot = fn_ptr_slot.saturating_add(1);
                }
                None => out.push(SigSlot::Late(None)),
            }
        };
        let mut stack: ScratchVec<(PTy, Option<u64>, bool), A> = ScratchVec::new_in(self.alloc);
        stack.push((root, Some(blaze_typeck::ClosureParamRegion::ROOT), false));
        let mut steps = 0u32;
        while let Some((t, path, in_fn_ptr)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            let Some(p) = path else {
                push_default(self.npos(t, e)?, in_fn_ptr, &mut fn_ptr_slot, owner, out);
                continue;
            };
            // A written `_` placeholder at `p` (e.g. `|v: Value<_>|`): every lifetime introduced
            // by inferring `_` is an existential owner region, never a late-bound call region.
            if ce.and_then(|c| self.body.closure_param_region(c, param, p, 0))
                == Some(blaze_typeck::WrittenRegion::Inferred)
            {
                let n = self.npos(t, e)?;
                for _ in 0..n {
                    out.push(SigSlot::Owner(*owner));
                    *owner += 1;
                }
                continue;
            }
            match self.node(t, e)? {
                PNode::Ref(_, inner) => {
                    push_written(p, 0, in_fn_ptr, &mut fn_ptr_slot, owner, out);
                    stack.push((inner, blaze_typeck::ClosureParamRegion::push_step(p, 0), in_fn_ptr));
                }
                PNode::Ptr(_, inner) | PNode::Slice(inner) | PNode::Array(inner, _) | PNode::Pat(inner, _) => {
                    stack.push((inner, blaze_typeck::ClosureParamRegion::push_step(p, 0), in_fn_ptr));
                }
                PNode::Tuple(l) => {
                    for (ci, &child) in self.list(l, e)?.iter().enumerate().rev() {
                        stack.push((child, blaze_typeck::ClosureParamRegion::push_step(p, to_u32(ci)), in_fn_ptr));
                    }
                }
                PNode::Adt(k, l) => {
                    let nl = self.adt_facts(k, e)?.lifetimes;
                    for lt in 0..nl {
                        push_written(p, lt, in_fn_ptr, &mut fn_ptr_slot, owner, out);
                    }
                    for (ci, &child) in self.list(l, e)?.iter().enumerate().rev() {
                        stack.push((child, blaze_typeck::ClosureParamRegion::push_step(p, to_u32(ci)), in_fn_ptr));
                    }
                }
                PNode::Dynamic(_) => {
                    // Slot 0 is the object lifetime (`+ 'o`); slots 1.. are existential
                    // predicate slots bound by `dyn`'s own inner `for<..>` binder (e.g.
                    // `|tx: &dyn Fn(&Fixture) -> AASigned|`), so under an explicit annotation
                    // they receive `InnerBound` (existential in the closure body) rather than
                    // `Late(None)` (rigid universal).
                    let total = self.npos(t, e)?;
                    if total > 0 {
                        push_written(p, 0, in_fn_ptr, &mut fn_ptr_slot, owner, out);
                        for slot_idx in 1..total {
                            if inferred_unannotated {
                                out.push(SigSlot::Owner(*owner));
                                *owner += 1;
                            } else {
                                out.push(SigSlot::InnerBound(u32::MAX - 1, slot_idx));
                            }
                        }
                    }
                }
                PNode::Alias { trait_, name, args } if <R::Grain as crate::lower::grain::Grain>::SLOTS => {
                    if let Some(nl) = self.facts.alias_lifetimes(trait_, name) {
                        for lt in 0..nl {
                            push_written(p, lt, in_fn_ptr, &mut fn_ptr_slot, owner, out);
                        }
                        for (ci, &child) in self.list(args, e)?.iter().enumerate().rev() {
                            stack.push((child, blaze_typeck::ClosureParamRegion::push_step(p, to_u32(ci)), in_fn_ptr));
                        }
                    } else {
                        push_default(self.npos(t, e)?, in_fn_ptr, &mut fn_ptr_slot, owner, out);
                    }
                }
                PNode::FnPtr(l, _) => {
                    // Descend into `FnPtr` signature types so explicitly written named enclosing
                    // lifetimes (`fn(&'short u8)`) become `SigSlot::Owner` (rigid placeholders)
                    // while higher-ranked / elided binder lifetimes (`fn(&u8)`) become
                    // `SigSlot::InnerBound`.
                    for (ci, &child) in self.list(l, e)?.iter().enumerate().rev() {
                        stack.push((child, blaze_typeck::ClosureParamRegion::push_step(p, to_u32(ci)), true));
                    }
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::Record(..) | PNode::Union(..) | PNode::OutRef(..) | PNode::FnDef(..)
                | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                | PNode::ConstParam(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
                | PNode::Foreign(..) => {
                    push_default(self.npos(t, e)?, in_fn_ptr, &mut fn_ptr_slot, owner, out);
                }
            }
        }
        Ok(())
    }

    fn region_sig_slot(r: Region, outer_binder: u32, static_as_static: bool, owner: &mut u32) -> SigSlot {
        match r {
            Region::Late { binder, var } if binder == outer_binder => SigSlot::Late(Some((binder, var))),
            Region::Late { binder, var } => SigSlot::InnerBound(binder, var),
            Region::Static if static_as_static => SigSlot::Static,
            Region::Param(_) | Region::Static => {
                *owner += 1;
                SigSlot::Owner(*owner - 1)
            }
        }
    }

    /// Substituted arguments `[Self, A, ..]` of `trait_` recorded by typeck in `Checked::selected`
    /// at `call_expr` for closure `closure_row`, used as `root_env` when normalizing GAT /
    /// associated-type projections inside a supertrait's `Fn*` / `Output` clause.
    fn supertrait_env_args(
        &self,
        call_expr: ExprId,
        trait_: ItemKey,
        closure_row: usize,
        e: ExprId,
    ) -> Result<Option<blaze_typeck::List>, Refusal> {
        let ordinal = to_u32(closure_row);
        let mut fallback: Option<blaze_typeck::List> = None;
        for rows in [self.ck.call_selections(call_expr), self.ck.selected.as_slice()] {
            for row in rows {
                if row.trait_ != trait_ || row.name.is_some() {
                    continue;
                }
                if let Some(&first) = self.list(row.args, e)?.first() {
                    if matches!(self.node(first, e)?, PNode::Closure { owner, ordinal: o, .. } if owner == self.body.owner && o == ordinal) {
                        return Ok(Some(row.args));
                    }
                }
                if fallback.is_none() && row.expr == call_expr {
                    fallback = Some(row.args);
                }
            }
        }
        Ok(fallback)
    }

    /// One part (`part` 0 the inputs, 1 the output) of `Lower::sig_slots` from the clause's
    /// slots `s` over the part's `n` positions; `pairs`: the part's declared types (the
    /// clause's, in `heads`' table) beside the closure's own (the body's), when read.
    #[expect(clippy::too_many_arguments, reason = "the part, its declared and actual types, outer binder, static flag, call expr, root env, and the owner count")]
    fn lay_sig_part(
        &self,
        s: &[Region],
        n: u32,
        part: u32,
        outer_binder: u32,
        static_as_static: bool,
        call_expr: Option<ExprId>,
        root_env: Option<blaze_typeck::List>,
        pairs: &[(PTy, PTy)],
        heads: &crate::Columns<'_>,
        owner: &mut u32,
        out: &mut ScratchVec<SigSlot, A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        if !s.iter().any(is_late) && !(static_as_static && s.iter().any(|r| matches!(r, Region::Static))) {
            for _ in 0..n {
                out.push(SigSlot::Owner(*owner));
                *owner += 1;
            }
            return Ok(());
        }
        let mut needs_typed = to_u32(s.len()) != n;
        if !needs_typed {
            for &(d, _) in pairs {
                if self.declared_has_subst_node(d, heads, e)? {
                    needs_typed = true;
                    break;
                }
            }
        }
        if needs_typed {
            // The counts part where a type parameter or a projection of the clause stands for
            // a type with positions (`P: FnMut(&Self::Item) -> bool` with `Item = (&'a A, &'b
            // B)`: one slot, three positions; or `(&P::Cx, View<'_, 'a, L>)` where `<P as
            // Pool<'a>>::Cx = ()` drops 1 slot while `L = &ScaleLast` adds 1 position so total
            // `s.len() == n` despite shifted slots). Laid by walking the declared part beside
            // the closure's own; never guessed.
            return self.lay_sig_typed(s, n, part, outer_binder, static_as_static, call_expr, root_env, pairs, heads, owner, out, e);
        }
        for &r in s {
            out.push(Self::region_sig_slot(r, outer_binder, static_as_static, owner));
        }
        Ok(())
    }

    /// Normalizes a declared GAT/associated-type projection `d` (`PNode::Alias { trait_, name, .. }`)
    /// carrying `Late` region slots `under`, using either:
    /// 1. the impl selected by typeck at `call_expr` and its filed `impl_assoc` region column, or
    /// 2. a unique matching `ExProj` where-clause of `self.body.owner` (e.g.
    ///    `R: for<'s> Request<Answer<'s> = A>` in `Cx::run`), verifying that every `Late` slot in
    ///    `under` binds against the clause's own universal `for<..>` binder (`binder == 0`,
    ///    `var < cv.binders`) with consistent repeated-binder occurrences.
    ///
    /// Appends the normalized column's substituted regions to `slot_buf` and returns
    /// `Some((assoc_ty, new_lo, new_hi, next_env))`.
    #[expect(clippy::too_many_arguments, reason = "projection node, its slots, call site, env args, outer binder, slot buffer, heads, and expr")]
    fn normalize_sig_alias(
        &self,
        d: PTy,
        dt: ItemKey,
        dn_name: blaze_typeck::Name,
        under: &[Region],
        call_expr: Option<ExprId>,
        env_args: SigEnv,
        outer_binder: u32,
        slot_buf: &mut ScratchVec<Region, A>,
        heads: &crate::Columns<'_>,
        e: ExprId,
    ) -> Result<Option<(PTy, usize, usize, SigEnv)>, Refusal> {
        use crate::{Kids, RegionTypes};
        let Ok(Kids::List(d_kids)) = heads.kids(d) else { return Ok(None) };
        let Some(&d_self) = d_kids.first() else { return Ok(None) };
        let facts: &'b F = self.facts;
        // Without both arities a trait lifetime could be substituted as a
        // GAT binder. The caller refuses an unaligned higher-ranked alias.
        let Ok(count) = heads.own(d) else { return Ok(None) };
        let own = count.get();
        let Some(trait_lts) = facts.trait_lifetimes(dt) else { return Ok(None) };
        if own < trait_lts || to_usize(own) > under.len() {
            return Ok(None);
        }
        let Some(gat_lts) = under.get(to_usize(trait_lts)..to_usize(own)) else { return Ok(None) };
        // 1. Try the selected impl for `(dt, d_self)` at `call_expr` (or body-wide `ck.selected`).
        let mut selected_impl: Option<(ItemKey, blaze_typeck::List, bool)> = None;
        let mut ambiguous = false;
        if let Some(call_expr) = call_expr {
            for rows in [self.ck.call_selections(call_expr), self.ck.selected.as_slice()] {
                for row in rows {
                    if row.trait_ != dt {
                        continue;
                    }
                    let exact_name = row.name == Some(dn_name);
                    if !exact_name && row.name.is_some() {
                        continue;
                    }
                    let blaze_typeck::Selected::Impl { imp, args: impl_args } = row.selected else { continue };
                    let Some(&row_self) = self.list(row.args, e)?.first() else { continue };
                    if !self.sig_head_matches(d_self, env_args, row_self, false, heads, e)? {
                        continue;
                    }
                    match selected_impl {
                        None => selected_impl = Some((imp, impl_args, exact_name)),
                        Some((prev_imp, _, prev_exact)) if prev_imp == imp => {
                            if exact_name && !prev_exact {
                                selected_impl = Some((imp, impl_args, true));
                            }
                        }
                        Some((_, _, prev_exact)) if exact_name && !prev_exact => {
                            selected_impl = Some((imp, impl_args, true));
                            ambiguous = false;
                        }
                        Some((_, _, prev_exact)) if !exact_name && prev_exact => {}
                        Some(_) => ambiguous = true,
                    }
                }
                if selected_impl.is_some() || ambiguous {
                    break;
                }
            }
        }
        if ambiguous {
            return Ok(None);
        }
        let selected = selected_impl.and_then(|(imp, args, _)| {
            let Ok(col) = facts.regions().impl_assoc(imp, dn_name) else { return None };
            Some((imp, args, col))
        });
        if let Some((imp, impl_args, assoc_col)) = selected {
            // Build `Param(p) -> Region` substitution for the impl's own lifetime parameters from
            // `impl_header(imp)` matched against `under` (in case a `Late` region sits in a trait
            // lifetime or Self type argument).
            let mut param_map = BTreeMap::new_in(self.alloc);
            let mut param_conflict = false;
            let header = match facts.regions().impl_header(imp) {
                Ok(h) => Some(h),
                Err(_missing) => None,
            };
            if let Some((self_col, trait_col)) = header {
                let self_under = &under[to_usize(own)..];
                let Ok(count) = heads.count(d_self) else { return Ok(None) };
                let Some(self_slice) = self_under.get(..count.len()) else { return Ok(None) };
                if self_col.as_slice().len() == self_slice.len() {
                    for (&impl_r, &arg_r) in self_col.as_slice().iter().zip(self_slice.iter()) {
                        if let Region::Param(p) = impl_r {
                            param_conflict |= *param_map.entry(p).or_insert(arg_r) != arg_r;
                        }
                    }
                }
                if let Some(tcol) = trait_col {
                    let Some(tcol_slice) = tcol.as_slice().get(..to_usize(trait_lts)) else { return Ok(None) };
                    let under_slice = &under[..to_usize(trait_lts)];
                    for (&impl_r, &arg_r) in tcol_slice.iter().zip(under_slice.iter()) {
                        if let Region::Param(p) = impl_r {
                            param_conflict |= *param_map.entry(p).or_insert(arg_r) != arg_r;
                        }
                    }
                }
            }
            let non_gat_has_late = under.get(..to_usize(trait_lts)).map_or(false, |sl| sl.iter().any(is_late))
                || under.get(to_usize(own)..).map_or(false, |sl| sl.iter().any(is_late));
            if non_gat_has_late && param_conflict {
                return Ok(None);
            }
            let new_lo = slot_buf.len();
            for &r in assoc_col.as_slice() {
                let mapped = match r {
                    Region::Late { binder: u32::MAX, var } => {
                        let Some(&sub) = gat_lts.get(to_usize(var)) else {
                            slot_buf.truncate(new_lo);
                            return Ok(None);
                        };
                        sub
                    }
                    Region::Param(p) => match param_map.get(&p) {
                        Some(&sub) => sub,
                        None if non_gat_has_late => {
                            slot_buf.truncate(new_lo);
                            return Ok(None);
                        }
                        None => r,
                    },
                    Region::Static | Region::Late { .. } => r,
                };
                slot_buf.push(mapped);
            }
            let new_hi = slot_buf.len();
            return Ok(Some((assoc_col.ty(), new_lo, new_hi, SigEnv::List(impl_args))));
        }

        // 2. Fallback to the enclosing owner's declared `ExProj` where-clauses
        //    (e.g. `where R: for<'s> Request<Answer<'s> = A>` in `Cx::run`).
        let Ok(owner_clauses) = facts.regions().clauses(self.body.owner) else {
            return Ok(None);
        };
        let mut matched: Option<(PTy, ScratchVec<Region, A>)> = None;
        for cv in owner_clauses {
            let Ok(PNode::ExProj { trait_: ct, name: cn, .. }) = heads.node(cv.col.ty()) else {
                continue;
            };
            if ct != dt || cn != dn_name {
                continue;
            }
            let Ok(Kids::ListThen(c_args, c_term)) = heads.kids(cv.col.ty()) else {
                continue;
            };
            if c_args.len() != d_kids.len() || cv.col.own().len() != to_usize(own) {
                continue;
            }
            let mut args_match = true;
            for (&dk, &ck) in d_kids.iter().zip(c_args.iter()) {
                if !self.sig_head_matches(dk, env_args, ck, true, heads, e)? {
                    args_match = false;
                    break;
                }
            }
            if !args_match {
                continue;
            }
            let Some(c_term_slots) = cv.col.child(to_u32(c_args.len())) else {
                continue;
            };
            let cv_all = cv.col.as_slice();
            let Some(input_len) = cv_all.len().checked_sub(c_term_slots.len()) else {
                continue;
            };
            let Some(cv_input_slots) = cv_all.get(..input_len) else {
                continue;
            };
            if cv_input_slots.len() != under.len() {
                continue;
            }
            // Match the clause's universal `for<..>` binder (`binder == 0`, `var < cv.binders`)
            // against `under`. Every `Late` slot in `under` MUST be covered by a universal binder
            // of this clause (never a fixed `'a` or `'static`), and repeated uses of the same
            // binder var must agree.
            let mut late_map = BTreeMap::new_in(self.alloc);
            let mut binder_ok = true;
            for (&clause_r, &arg_r) in cv_input_slots.iter().zip(under.iter()) {
                match clause_r {
                    Region::Late { binder: 0, var } if var < cv.binders => {
                        if *late_map.entry(var).or_insert(arg_r) != arg_r {
                            binder_ok = false;
                            break;
                        }
                    }
                    Region::Static | Region::Param(_) | Region::Late { .. } => {
                        if is_late(&arg_r) {
                            binder_ok = false;
                            break;
                        }
                    }
                }
            }
            if !binder_ok {
                continue;
            }
            let mut term_out: ScratchVec<Region, A> = ScratchVec::with_capacity_in(c_term_slots.len(), self.alloc);
            let mut term_ok = true;
            for &r in c_term_slots {
                match r {
                    Region::Late { binder: 0, var } if var < cv.binders => {
                        if let Some(&sub) = late_map.get(&var) {
                            term_out.push(sub);
                        } else {
                            term_ok = false;
                            break;
                        }
                    }
                    Region::Late { binder, .. } if binder == outer_binder => {
                        // Do not conflate an unrelated inner binder in `c_term` with `outer_binder`.
                        term_ok = false;
                        break;
                    }
                    Region::Static | Region::Param(_) | Region::Late { .. } => term_out.push(r),
                }
            }
            if !term_ok {
                continue;
            }
            match &matched {
                None => matched = Some((c_term, term_out)),
                Some((prev_term, prev_slots)) if *prev_term == c_term && prev_slots.as_slice() == term_out.as_slice() => {}
                Some(_) => return Ok(None),
            }
        }
        let Some((c_term, term_out)) = matched else {
            return Ok(None);
        };
        let new_lo = slot_buf.len();
        slot_buf.extend_from_slice(term_out.as_slice());
        let new_hi = slot_buf.len();
        Ok(Some((c_term, new_lo, new_hi, SigEnv::OwnerIdentity)))
    }

    /// Compare a substituted signature head with an erased body type or an owner head.
    /// Only owner clauses can match two projections by trait, name and arguments.
    fn sig_head_matches(
        &self,
        h: PTy,
        env_args: SigEnv,
        b: PTy,
        owner_head: bool,
        heads: &crate::Columns<'_>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        use crate::{Kids, RegionTypes};
        let mut stack: ScratchVec<(PTy, PTy, bool), A> = ScratchVec::new_in(self.alloc);
        stack.push((h, b, true));
        let mut steps = 0u32;
        while let Some((x, y, x_in_heads)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return Ok(false);
            }
            let xn = if x_in_heads {
                let Ok(n) = heads.node(x) else { return Ok(false) };
                n
            } else {
                self.node(x, e)?
            };
            if let (true, PNode::Param(p)) = (x_in_heads, xn) {
                match env_args {
                    SigEnv::List(args) => {
                        let Some(&inst) = self.list(args, e)?.get(to_usize(p)) else { return Ok(false) };
                        stack.push((inst, y, false));
                        continue;
                    }
                    SigEnv::OwnerIdentity => {}
                    SigEnv::None => return Ok(false),
                }
            }
            if !owner_head && !x_in_heads && x == y {
                continue;
            }
            let yn = if owner_head {
                let Ok(n) = heads.node(y) else { return Ok(false) };
                n
            } else {
                self.node(y, e)?
            };
            match (xn, yn) {
                (PNode::Bool, PNode::Bool)
                | (PNode::Char, PNode::Char)
                | (PNode::Str, PNode::Str)
                | (PNode::Never, PNode::Never) => {}
                (PNode::Int(a), PNode::Int(b)) if a == b => {}
                (PNode::Uint(a), PNode::Uint(b)) if a == b => {}
                (PNode::Float(a), PNode::Float(b)) if a == b => {}
                (PNode::Param(a), PNode::Param(b)) if a == b => {}
                (PNode::Ref(am, ai), PNode::Ref(bm, bi)) if am == bm => stack.push((ai, bi, x_in_heads)),
                (PNode::Ptr(am, ai), PNode::Ptr(bm, bi)) if am == bm => stack.push((ai, bi, x_in_heads)),
                (PNode::Slice(ai), PNode::Slice(bi)) => stack.push((ai, bi, x_in_heads)),
                (PNode::Array(ai, al), PNode::Array(bi, bl)) if al == bl => stack.push((ai, bi, x_in_heads)),
                (PNode::Tuple(xl), PNode::Tuple(yl))
                | (PNode::Adt(_, xl), PNode::Adt(_, yl))
                | (PNode::Alias { args: xl, .. }, PNode::Alias { args: yl, .. }) => {
                    if matches!((xn, yn), (PNode::Adt(a, _), PNode::Adt(b, _)) if a != b) {
                        return Ok(false);
                    }
                    if matches!((xn, yn), (PNode::Alias { trait_: a, name: an, .. }, PNode::Alias { trait_: b, name: bn, .. })
                        if (!owner_head || a != b || an != bn))
                    {
                        return Ok(false);
                    }
                    let ys = if owner_head {
                        let Ok(Kids::List(kids)) = heads.kids(y) else { return Ok(false) };
                        kids
                    } else {
                        self.list(yl, e)?
                    };
                    let xs = if x_in_heads {
                        let Ok(Kids::List(kids)) = heads.kids(x) else { return Ok(false) };
                        kids
                    } else {
                        self.list(xl, e)?
                    };
                    if xs.len() != ys.len() {
                        return Ok(false);
                    }
                    for (&xk, &yk) in xs.iter().zip(ys.iter()) {
                        stack.push((xk, yk, x_in_heads));
                    }
                }
                (PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                 | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
                 | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
                 | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                 | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
                 | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                 | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
                 | PNode::ExAuto(..) | PNode::Foreign(..), _) => return Ok(false),
            }
        }
        Ok(true)
    }

    /// A clause part whose slots are not one per position (`Lower::lay_sig_part`): its
    /// declared types `pairs` (the clause's, in `heads`' table) walked beside the closure's
    /// (the body's), both in pre-order (a node's own slots or positions, then its children's,
    /// as `npos` and the column lay them). Where the declared type writes the structure (a
    /// reference, an ADT, a tuple, a slice, an array, a pointer), each own slot is the
    /// position's: a binder's region (`Late`) or the owner's. Where it writes a type
    /// parameter, a projection or an opaque type, the call fixes what stands there (its
    /// instance or its normalization: no binder of the clause reaches into it, the Reference,
    /// "Higher-ranked trait bounds": the binder binds lifetimes the bound writes), so every
    /// position under it is the owner's, and its own slots (a projection's trait lifetimes)
    /// must hold no binder region. When a projection carries a binder lifetime (e.g. a GAT
    /// `Q::Item<'w>` or `T::Of<'a>`), either both sides are the same projection (walked in step),
    /// or the selected impl's `impl_assoc` or a matching universal `ExProj` where-clause of the
    /// enclosing owner normalizes it with the binder lifetime substituted. Anything else, or two
    /// types that do not walk in step: refused by name (`ClosureSigUnaligned`), never guessed.
    #[expect(clippy::too_many_arguments, reason = "lay_sig_part's parts")]
    fn lay_sig_typed(
        &self,
        s: &[Region],
        n: u32,
        part: u32,
        outer_binder: u32,
        static_as_static: bool,
        call_expr: Option<ExprId>,
        root_env: Option<blaze_typeck::List>,
        pairs: &[(PTy, PTy)],
        heads: &crate::Columns<'_>,
        owner: &mut u32,
        out: &mut ScratchVec<SigSlot, A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        use crate::{Kids, RegionTypes};
        let unaligned = |why| Form::ClosureSigUnaligned { part, why };
        if pairs.is_empty() {
            return self.refuse(unaligned(ClosureSigWhy::NoDeclared), e);
        }
        let first = out.len();
        let mut slot_buf: ScratchVec<Region, A> = ScratchVec::new_in(self.alloc);
        slot_buf.extend_from_slice(s);
        let root_sig_env = match root_env {
            Some(list) => SigEnv::List(list),
            None => SigEnv::None,
        };
        // Split `s` across top-level `pairs` by `heads.count(d)`.
        let mut init_frames: ScratchVec<(PTy, PTy, usize, usize, SigEnv), A> = ScratchVec::new_in(self.alloc);
        let mut cursor = 0usize;
        for &(d, a) in pairs {
            let Ok(c) = heads.count(d) else { return self.refuse(unaligned(ClosureSigWhy::ColumnUnread), e) };
            let Some(next) = cursor.checked_add(c.len()) else { return self.refuse(Form::Bound, e) };
            if next > s.len() {
                return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
            }
            init_frames.push((d, a, cursor, next, root_sig_env));
            cursor = next;
        }
        if cursor != s.len() {
            return self.refuse(unaligned(ClosureSigWhy::CountsDiffer), e);
        }
        let mut stack: ScratchVec<(PTy, PTy, usize, usize, SigEnv), A> = ScratchVec::new_in(self.alloc);
        for &frame in init_frames.iter().rev() {
            stack.push(frame);
        }
        let mut steps = 0u32;
        while let Some((d, a, s_lo, s_hi, env_args)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            let Ok(dn) = heads.node(d) else { return self.refuse(unaligned(ClosureSigWhy::ColumnUnread), e) };
            let an = self.node(a, e)?;
            match (dn, an) {
                (PNode::Alias { trait_: dt, name: dn_name, .. }, PNode::Alias { trait_: at_, name: an_name, args: al })
                    if dt == at_ && dn_name == an_name =>
                {
                    let (Ok(own), Ok(Kids::List(ds))) = (heads.own(d), heads.kids(d)) else {
                        return self.refuse(unaligned(ClosureSigWhy::ColumnUnread), e);
                    };
                    let as_ = self.list(al, e)?;
                    if ds.len() != as_.len() || self.facts.alias_lifetimes(at_, an_name) != Some(own.get()) {
                        return self.refuse(unaligned(ClosureSigWhy::AdtDiffers), e);
                    }
                    let Some(own_end) = s_lo.checked_add(own.len()) else { return self.refuse(Form::Bound, e) };
                    let Some(own_slice) = slot_buf.get(s_lo..own_end) else {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    };
                    if own_end > s_hi {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    }
                    for &r in own_slice {
                        out.push(Self::region_sig_slot(r, outer_binder, static_as_static, owner));
                    }
                    let mut child_frames: ScratchVec<(PTy, PTy, usize, usize), A> = ScratchVec::new_in(self.alloc);
                    let mut pos = own_end;
                    for (&dk, &ak) in ds.iter().zip(as_.iter()) {
                        let Ok(kc) = heads.count(dk) else { return self.refuse(unaligned(ClosureSigWhy::ColumnUnread), e) };
                        let Some(next) = pos.checked_add(kc.len()) else { return self.refuse(Form::Bound, e) };
                        if next > s_hi {
                            return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                        }
                        child_frames.push((dk, ak, pos, next));
                        pos = next;
                    }
                    if pos != s_hi {
                        return self.refuse(unaligned(ClosureSigWhy::CountsDiffer), e);
                    }
                    for &(dk, ak, lo, hi) in child_frames.iter().rev() {
                        stack.push((dk, ak, lo, hi, env_args));
                    }
                }
                (PNode::Alias { trait_: dt, name: dn_name, .. }, _) => {
                    let Some(under_slice) = slot_buf.get(s_lo..s_hi) else {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    };
                    let has_late = under_slice.iter().any(is_late);
                    if has_late {
                        let mut under_copy: ScratchVec<Region, A> = ScratchVec::new_in(self.alloc);
                        under_copy.extend_from_slice(under_slice);
                        if let Some((norm_d, new_lo, new_hi, next_env)) =
                            self.normalize_sig_alias(d, dt, dn_name, &under_copy, call_expr, env_args, outer_binder, &mut slot_buf, heads, e)?
                        {
                            stack.push((norm_d, a, new_lo, new_hi, next_env));
                            continue;
                        }
                        return self.refuse(unaligned(ClosureSigWhy::BinderHidden), e);
                    }
                    for _ in 0..self.npos(a, e)? {
                        out.push(SigSlot::Owner(*owner));
                        *owner += 1;
                    }
                }
                (PNode::Param(_) | PNode::Opaque(..), _) => {
                    let Some(under_slice) = slot_buf.get(s_lo..s_hi) else {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    };
                    if under_slice.iter().any(is_late) {
                        return self.refuse(unaligned(ClosureSigWhy::BinderHidden), e);
                    }
                    for _ in 0..self.npos(a, e)? {
                        out.push(SigSlot::Owner(*owner));
                        *owner += 1;
                    }
                }
                // A trait object: under `grain::Slots`, its object lifetime followed by its
                // predicates' slots match `heads.count(d)` one-to-one; under `grain::Positions`,
                // only the object lifetime has a position in the flow.
                (PNode::Dynamic(_), PNode::Dynamic(_)) => {
                    let Some(under) = slot_buf.get(s_lo..s_hi) else {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    };
                    let Some((&obj_r, predicates)) = under.split_first() else {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    };
                    let an = self.npos(a, e)?;
                    if to_usize(an) == under.len() {
                        for &r in under {
                            out.push(Self::region_sig_slot(r, outer_binder, static_as_static, owner));
                        }
                    } else {
                        if predicates.iter().any(|r| matches!(r, Region::Late { binder, .. } if *binder == outer_binder)) {
                            return self.refuse(unaligned(ClosureSigWhy::BinderHidden), e);
                        }
                        out.push(Self::region_sig_slot(obj_r, outer_binder, static_as_static, owner));
                    }
                }
                (PNode::Ref(dm, di), PNode::Ref(am, ai)) if dm == am => {
                    let Some(&r) = slot_buf.get(s_lo) else {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    };
                    if s_lo >= s_hi {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    }
                    out.push(Self::region_sig_slot(r, outer_binder, static_as_static, owner));
                    stack.push((di, ai, s_lo + 1, s_hi, env_args));
                }
                (PNode::Ptr(dm, di), PNode::Ptr(am, ai)) if dm == am => stack.push((di, ai, s_lo, s_hi, env_args)),
                (PNode::Slice(di), PNode::Slice(ai)) | (PNode::Array(di, _), PNode::Array(ai, _)) | (PNode::Pat(di, _), PNode::Pat(ai, _)) => {
                    stack.push((di, ai, s_lo, s_hi, env_args));
                }
                (PNode::FnPtr(..), PNode::FnPtr(..)) => {
                    let an = self.npos(a, e)?;
                    let Some(fn_slice) = slot_buf.get(s_lo..s_hi) else {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    };
                    if to_usize(an) != fn_slice.len() {
                        return self.refuse(unaligned(ClosureSigWhy::CountsDiffer), e);
                    }
                    for &r in fn_slice {
                        out.push(Self::region_sig_slot(r, outer_binder, static_as_static, owner));
                    }
                }
                (PNode::Tuple(_), PNode::Tuple(al))
                | (PNode::Record(..), PNode::Record(_, al))
                | (PNode::Union(_), PNode::Union(al))
                | (PNode::Adt(..), PNode::Adt(_, al)) => {
                    if matches!((dn, an), (PNode::Adt(dk, _), PNode::Adt(ak, _))
                        if dk != ak)
                    {
                        return self.refuse(unaligned(ClosureSigWhy::AdtDiffers), e);
                    }
                    if matches!((dn, an), (PNode::Record(ds, _), PNode::Record(as_, _))
                        if ds != as_)
                    {
                        return self.refuse(unaligned(ClosureSigWhy::AdtDiffers), e);
                    }
                    let (Ok(own), Ok(Kids::List(ds))) = (heads.own(d), heads.kids(d)) else {
                        return self.refuse(unaligned(ClosureSigWhy::ColumnUnread), e);
                    };
                    let as_ = self.list(al, e)?;
                    if ds.len() != as_.len() {
                        return self.refuse(unaligned(ClosureSigWhy::AdtDiffers), e);
                    }
                    if matches!(an, PNode::Adt(ak, _)
                        if self.adt_facts(ak, e)?.lifetimes != own.get())
                    {
                        return self.refuse(unaligned(ClosureSigWhy::AdtDiffers), e);
                    }
                    let Some(own_end) = s_lo.checked_add(own.len()) else { return self.refuse(Form::Bound, e) };
                    let Some(own_slice) = slot_buf.get(s_lo..own_end) else {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    };
                    if own_end > s_hi {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    }
                    for &r in own_slice {
                        out.push(Self::region_sig_slot(r, outer_binder, static_as_static, owner));
                    }
                    let mut child_frames: ScratchVec<(PTy, PTy, usize, usize), A> = ScratchVec::new_in(self.alloc);
                    let mut pos = own_end;
                    for (&dk, &ak) in ds.iter().zip(as_.iter()) {
                        let Ok(kc) = heads.count(dk) else { return self.refuse(unaligned(ClosureSigWhy::ColumnUnread), e) };
                        let Some(next) = pos.checked_add(kc.len()) else { return self.refuse(Form::Bound, e) };
                        if next > s_hi {
                            return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                        }
                        child_frames.push((dk, ak, pos, next));
                        pos = next;
                    }
                    if pos != s_hi {
                        return self.refuse(unaligned(ClosureSigWhy::CountsDiffer), e);
                    }
                    for &(dk, ak, lo, hi) in child_frames.iter().rev() {
                        stack.push((dk, ak, lo, hi, env_args));
                    }
                }
                (
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never | PNode::ConstValue { .. } | PNode::ConstParam(_),
                    _,
                ) => {
                    if self.npos(a, e)? != 0 {
                        return self.refuse(unaligned(ClosureSigWhy::ScalarHolds), e);
                    }
                }
                (PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
                 | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..)
                 | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                 | PNode::Coroutine { .. } | PNode::Infer | PNode::Error | PNode::Dynamic(..)
                 | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..), _) => return self.refuse(unaligned(ClosureSigWhy::Shape { declared: node_kind(dn), closure: node_kind(an) }), e),
            }
        }
        if to_u32(out.len() - first) != n {
            return self.refuse(unaligned(ClosureSigWhy::CountsDiffer), e);
        }
        Ok(())
    }

    /// The head whose clause `nth` expected a closure's signature, by the use the type check
    /// filed the clause at (`Cause::Clause { expr, .. }`): a method call's own callee row, else
    /// the fn a value path names.
    fn clause_owner_and_env(&self, expr: ExprId, nth: u32, e: ExprId) -> Result<(ItemKey, Option<blaze_typeck::List>), Refusal> {
        if let Some((k, g)) = self.callee_of(expr) {
            return Ok((k, Some(g)));
        }
        let Some(blaze_typeck::Def::Fn(k)) = self.expr_def(expr) else {
            return self.refuse(Form::ClosureClauseUnread { nth }, e);
        };
        let g = if let Ok(PNode::FnDef(_, args)) = self.expr_ty(expr).and_then(|t| self.node(t, e)) {
            Some(args)
        } else {
            None
        };
        Ok((k, g))
    }

    /// How many positions of closure row `row`'s VALUE are its signature's (the owner's
    /// positions of `Lower::sig_slots`), after its captures'.
    pub(crate) fn owner_sig_count(&self, row: usize, e: ExprId) -> Result<u32, Refusal> {
        // The witness lowering (one_call.rs `Erased`) reads no clause: the value is laid as its
        // captures alone, the same count at every caller (`npos`, `closure_value`).
        if !R::RELATES {
            return Ok(0);
        }
        // Counting a signature can re-enter here through npos on another
        // closure. Only completed counts are reusable. An active row means
        // the type contains itself, including through a capture.
        if let Some(&count) = self.closure_counts.borrow().get(&row) {
            return match count {
                Some(n) => Ok(n),
                None => self.refuse(Form::Malformed, e),
            };
        }
        let depth = self.closure_depth.get();
        if depth >= crate::lower::grain::MOST_BODY_NEST {
            return self.refuse(Form::Bound, e);
        }
        self.closure_counts.borrow_mut().insert(row, None);
        self.closure_depth.set(depth + 1);
        let mut slots: ScratchVec<SigSlot, A> = ScratchVec::new_in(self.alloc);
        let result = self.sig_slots(row, e, &mut slots);
        self.closure_depth.set(depth);
        if let Err(err) = result {
            self.closure_counts.borrow_mut().remove(&row);
            return Err(err);
        }
        let count = to_u32(slots.iter().filter(|s| matches!(s, SigSlot::Owner(_))).count());
        self.closure_counts.borrow_mut().insert(row, Some(count));
        Ok(count)
    }

    /// Whether closure row `row`'s body needs a relation on one of its owner signature
    /// positions (a requirement with a [`Need::Sig`] end): it holds only where every call
    /// binds those positions to the value's.
    pub(crate) fn sig_needs(&self, row: usize, e: ExprId) -> Result<bool, Refusal> {
        let Some(&ce) = self.ck.closures.column::<0>().get(row) else { return self.refuse(Form::Malformed, e) };
        let facts: &'b F = self.facts;
        Ok(facts.closure_requirements(ce).iter().any(|r| r.from.is_sig() || r.into.is_sig()))
    }

    /// Whether `t`, a closure of this body, has its signature laid from the fn pointer it is
    /// expected as ([`SigFrom::FnPtr`] with [`Self::fn_ptr_expectation`] found, the reading
    /// [`Self::sig_slots`] takes first): its owner positions are then the fn pointer's own free
    /// regions (a type parameter's, `'static`) and its per-call positions the fn pointer's
    /// binder, so a coercion to that fn pointer that ties them slot by slot erases no region
    /// [`Self::closure_sig_kept`] guards. Any other type: `false`.
    pub(crate) fn sig_laid_from_fn_ptr(&self, t: PTy, e: ExprId) -> Result<bool, Refusal> {
        let PNode::Closure { owner, ordinal, .. } = self.node(t, e)? else { return Ok(false) };
        if owner != self.body.owner {
            return Ok(false);
        }
        let row = to_usize(ordinal);
        let ck: &'c Checked<'c> = self.ck;
        if ck.closures.column::<4>().get(row) != Some(&SigFrom::FnPtr) {
            return Ok(false);
        }
        let (Some(&ce), Some(&sig)) = (ck.closures.column::<0>().get(row), ck.closures.column::<2>().get(row)) else {
            return self.refuse(Form::Malformed, e);
        };
        let n_inputs = match self.node(sig, e)? {
            PNode::FnPtr(l, _) => match self.list(l, e)?.len().checked_sub(1) {
                Some(n) => n,
                None => return self.refuse(Form::Malformed, e),
            },
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
            | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
            | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
            | PNode::Adt(..) | PNode::FnDef(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
            | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
            | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return self.refuse(Form::Malformed, e),
        };
        let facts: &'b F = self.facts;
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        Ok(self.fn_ptr_expectation(ce, n_inputs, &heads, e).is_some())
    }

    /// Whether closure row `row`'s signature was expected by a clause of the call `e` itself
    /// (its method call, or the path its call names).
    pub(crate) fn sig_from_call(&self, row: usize, e: ExprId) -> Result<bool, Refusal> {
        let Some(&from) = self.ck.closures.column::<4>().get(row) else { return self.refuse(Form::Malformed, e) };
        let expr = match from {
            SigFrom::Clause { expr, .. }
            | SigFrom::Supertrait { origin: blaze_typeck::SupertraitOrigin::Clause { expr, .. }, .. } => expr,
            SigFrom::Supertrait { origin: blaze_typeck::SupertraitOrigin::Object { .. }, .. }
            | SigFrom::Supertrait { origin: blaze_typeck::SupertraitOrigin::Other, .. }
            | SigFrom::Written | SigFrom::Inferred | SigFrom::Object | SigFrom::FnPtr => return Ok(false),
        };
        Ok(expr == e || matches!(self.body.exprs.get(e.ix()), Some(Expr::Call { callee, .. }) if *callee == expr))
    }

    /// A DIRECT call of the closure value laid at `cp` (`t` its type; its first `skip`
    /// positions the reference `call_done` made to it), with `args` and result `dest`
    /// (callee_value.rs): each argument's positions related both ways with its input's
    /// signature positions, the result's with the output's. An owner position is the value's
    /// own; a binder variable is one fresh origin per call; a universal region of its own
    /// relates nothing (the body proved what it returns for every choice of it).
    pub(crate) fn closure_call_sig(&mut self, t: PTy, cp: Place, skip: u32, args: &[Val], dest: Place, e: ExprId) -> Result<(), Refusal> {
        let PNode::Closure { owner, ordinal, .. } = self.node(t, e)? else { return self.refuse(Form::Malformed, e) };
        if owner != self.body.owner {
            return self.refuse(Form::TypeNode, e);
        }
        let row = to_usize(ordinal);
        let ck: &'c Checked<'c> = self.ck;
        let Some(&sig) = ck.closures.column::<2>().get(row) else { return self.refuse(Form::Malformed, e) };
        let all: &'c [PTy] = if let PNode::FnPtr(l, _) = self.node(sig, e)? {
            self.list(l, e)?
        } else {
            return self.refuse(Form::Malformed, e)
        };
        let Some((&output, inputs)) = all.split_last() else { return self.refuse(Form::Malformed, e) };
        if inputs.len() != args.len() {
            return self.refuse(Form::ClosureCallUnaligned { arg: to_u32(args.len()) }, e);
        }
        let mut slots: ScratchVec<SigSlot, A> = ScratchVec::new_in(self.alloc);
        self.sig_slots(row, e, &mut slots)?;
        let nsig = to_u32(slots.iter().filter(|s| matches!(s, SigSlot::Owner(_))).count());
        let ci = self.info(cp);
        if !ci.exact || skip > ci.len || ci.len - skip < nsig {
            return self.refuse(Form::Malformed, e);
        }
        // The owner positions are the value's last (`closure_value`).
        let Some(end) = ci.start.checked_add(ci.len) else { return self.refuse(Form::Malformed, e) };
        if to_usize(end) > self.origs.len() {
            return self.refuse(Form::Malformed, e);
        }
        let base = end - nsig;
        let mut vars = BTreeMap::new_in(self.alloc);
        let mut shared = false;
        let mut at = 0usize;
        for i in 0..=args.len() {
            let (place, n) = if i < args.len() {
                let n = to_usize(self.npos(inputs[i], e)?);
                match args[i].at {
                    At::Place(p) => (Some(p), n),
                    At::Const => (None, n),
                }
            } else {
                (Some(dest), to_usize(self.npos(output, e)?))
            };
            let Some(next) = at.checked_add(n) else { return self.refuse(Form::Bound, e) };
            let Some(part) = slots.get(at..next) else { return self.refuse(Form::Malformed, e) };
            let binds = part.iter().any(|s| !matches!(s, SigSlot::Late(None)));
            if let (Some(p), true) = (place, binds) {
                let s = self.info(p);
                if !s.exact || to_usize(s.len) != n || s.start.checked_add(s.len).map_or(true, |end| to_usize(end) > self.origs.len()) {
                    return self.refuse(Form::ClosureCallUnaligned { arg: to_u32(i) }, e);
                }
                for (j, &slot) in part.iter().enumerate() {
                    let target = match slot {
                        SigSlot::Owner(k) if k < nsig => self.origs[to_usize(base + k)],
                        SigSlot::Owner(_) => return self.refuse(Form::Malformed, e),
                        SigSlot::Static => self.universal(Region::Static),
                        SigSlot::Late(Some(v)) => match vars.get(&v) {
                            Some(&o) => {
                                shared = true;
                                o
                            }
                            None => {
                                let o = self.b.origin(false);
                                vars.insert(v, o);
                                o
                            }
                        },
                        SigSlot::Late(None) | SigSlot::InnerBound(..) => continue,
                    };
                    let here = self.origs[to_usize(s.start + to_u32(j))];
                    self.b.subset(here, target);
                    self.b.subset(target, here);
                }
            }
            at = next;
        }
        if at != slots.len() {
            return self.refuse(Form::Malformed, e);
        }
        // A binder variable tied both ways to two or more positions makes them equal; Rust's
        // call relates each argument into it and it into the result, one way: noted.
        if shared {
            self.coarse_step(Form::Unified { why: crate::lower::Unified::ClosureCallSig }, e);
        }
        Ok(())
    }

    /// A call `e` of `callee` by its generic signature (generic_call.rs) with type arguments
    /// `args`: each closure of this body among them has its owner signature positions
    /// related, both ways, with every position of every other type argument and with the
    /// call's instance of every lifetime parameter the callee's clauses write. The callee
    /// calls the closure only with values its clauses describe, built from those (the column
    /// holds no type to say which): a superset of the clause's own relation, more demanded,
    /// never less. `origin(p, k)`: the call's origin of position `k` of type argument `p`.
    ///
    /// A closure whose signature was expected elsewhere and whose body needs a relation on an
    /// owner position is refused when a clause of the callee binds a region
    /// (`Form::ClosureSigHigherRanked`): the callee may then call it with a region of its own
    /// choosing, which no owner region stands for.
    pub(crate) fn tie_closure_sigs(
        &mut self,
        callee: ItemKey,
        args: &[PTy],
        inst: &mut BTreeMap<Region, Option<Origin>, A>,
        mut origin: impl FnMut(&mut Self, u32, u32) -> Option<Origin>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let mut written = ScratchVec::new_in(self.alloc);
        let mut by_param: BTreeMap<u32, ScratchVec<blaze_typeck::region_facts::ClauseView<'_>, A>, A> = BTreeMap::new_in(self.alloc);
        let mut binds = false;
        let mut indexed = false;
        let mut fallback = None;
        let mut multiple = false;
        for p in 0..args.len() {
            let PNode::Closure { owner, ordinal, .. } = self.node(args[p], e)? else { continue };
            if owner != self.body.owner {
                continue;
            }
            let row = to_usize(ordinal);
            let nsig = self.owner_sig_count(row, e)?;
            if nsig == 0 {
                continue;
            }
            let Some(ncap) = self.npos(args[p], e)?.checked_sub(nsig) else { return self.refuse(Form::Malformed, e) };
            if !indexed {
                let facts: &'b F = self.facts;
                let clauses = match facts.regions().clauses(callee) {
                    Ok(c) => c,
                    Err(u) => return self.refuse(Form::RegionsUnread { item: u.item, why: u.why }, e),
                };
                let arity = crate::lower::one_call::FactsArity { facts };
                let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
                let mut seen = BTreeSet::new_in(self.alloc);
                for c in clauses {
                    for &r in c.col.as_slice() {
                        binds |= is_late(&r);
                        if matches!(r, Region::Param(_)) && seen.insert(r) {
                            written.push(r);
                        }
                    }
                    let Ok(kids) = crate::RegionTypes::kids(&heads, c.col.ty()) else { continue };
                    let Some(subj) = kids.get(0) else { continue };
                    if let Ok(PNode::Param(q)) = crate::RegionTypes::node(&heads, subj) {
                        by_param.entry(q).or_insert_with(|| ScratchVec::new_in(self.alloc)).push(*c);
                    }
                }
                indexed = true;
            }
            if binds && !self.sig_from_call(row, e)? && self.sig_needs(row, e)? {
                return self.refuse(Form::ClosureSigHigherRanked { callee }, e);
            }
            if let Some(clauses) = by_param.get(&to_u32(p)) {
                if self.tie_closure_sig_exact(clauses, to_u32(p), row, ncap, nsig, args, inst, &mut origin, e)? {
                    continue;
                }
            }
            multiple = fallback.is_some();
            fallback = Some((p, ncap, nsig));
        }
        let Some((p, ncap, nsig)) = fallback else { return Ok(()) };
        // One conservative tie connects all other arguments to the closure's
        // signature. A second also connects the first closure's captures,
        // leaving a single component. With no targets, do not join siblings.
        let mut targets = ScratchVec::new_in(self.alloc);
        for (q, &ty) in args.iter().enumerate() {
            if q == p {
                continue;
            }
            for j in 0..self.npos(ty, e)? {
                let Some(a) = origin(self, to_u32(q), j) else { return self.refuse(Form::Malformed, e) };
                targets.push(a);
            }
        }
        for &r in &written {
            targets.push(self.instance(inst, r));
        }
        let Some((&anchor, rest)) = targets.split_first() else { return Ok(()) };
        if targets.len() > 1 || (multiple && ncap + nsig > 1) {
            self.coarse_step(Form::Unified { why: crate::lower::Unified::ClosureSigTies }, e);
        }
        let start = if multiple { 0 } else { ncap };
        for k in start..ncap + nsig {
            let Some(o) = origin(self, to_u32(p), k) else { return self.refuse(Form::Malformed, e) };
            self.b.subset(anchor, o);
            self.b.subset(o, anchor);
        }
        for &t in rest {
            self.b.subset(anchor, t);
            self.b.subset(t, anchor);
        }
        Ok(())
    }

    /// Attempts to tie closure `args[p]`'s owner signature slots (`0..nsig`) directly against the
    /// callee's `Fn*` and `Output` clauses for `Param(p)` (e.g. `Option::map<T, U, F: FnOnce(T) -> U>`
    /// ties `T` only to the closure input and `U` only to its output, never equating `T` and `U`).
    /// Returns `Ok(true)` when every owner slot was matched precisely; `Ok(false)` to fall back to
    /// the conservative all-arguments tie.
    #[expect(clippy::too_many_arguments, reason = "callee, closure parameter index/row/counts, call args, instances and origin lookup")]
    fn tie_closure_sig_exact(
        &mut self,
        clauses: &[blaze_typeck::region_facts::ClauseView<'_>],
        p: u32,
        row: usize,
        ncap: u32,
        nsig: u32,
        args: &[PTy],
        inst: &mut BTreeMap<Region, Option<Origin>, A>,
        origin: &mut impl FnMut(&mut Self, u32, u32) -> Option<Origin>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        let facts: &'b F = self.facts;
        let ck: &'c Checked<'c> = self.ck;
        let Some(&sig_ty) = ck.closures.column::<2>().get(row) else {
            return Ok(false);
        };
        let all: &'c [PTy] = if let PNode::FnPtr(l, _) = self.node(sig_ty, e)? {
            self.list(l, e)?
        } else {
            return Ok(false)
        };
        let Some((&act_out, act_ins)) = all.split_last() else {
            return Ok(false);
        };
        let mut cslots: ScratchVec<SigSlot, A> = ScratchVec::new_in(self.alloc);
        self.sig_slots(row, e, &mut cslots)?;
        let (nin, nout, total) = self.sig_counts(act_ins, act_out, e)?;
        if cslots.len() != to_usize(total) {
            return Ok(false);
        }
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let out_name = blaze_typeck::Name::of("Output");
        let mut args_clause: Option<(PTy, &[Region])> = None;
        let mut out_clause: Option<(PTy, &[Region])> = None;
        for c in clauses {
            let ct = c.col.ty();
            let Ok(node) = crate::RegionTypes::node(&heads, ct) else { continue };
            let term = if let PNode::ExTrait(tr, _) = node {
                if !facts.is_fn_trait(tr) { continue }
                None
            } else if let PNode::ExProj { trait_: tr, name, term, .. } = node {
                if !facts.is_fn_trait(tr) || name != out_name { continue }
                Some(term)
            } else {
                continue;
            };
            let Ok(kids) = crate::RegionTypes::kids(&heads, ct) else { return Ok(false) };
            let Some(tup) = kids.get(1) else { return Ok(false) };
            let Ok(PNode::Tuple(_)) = crate::RegionTypes::node(&heads, tup) else { return Ok(false) };
            let Ok(tkids) = crate::RegionTypes::kids(&heads, tup) else { return Ok(false) };
            if to_usize(tkids.len()) != act_ins.len() {
                continue;
            }
            // An ambiguous clause must not silently replace a previous tie.
            let (slot, ty, child) = match term {
                Some(t) => (&mut out_clause, t, 2),
                None => (&mut args_clause, tup, 1),
            };
            let Some(regions) = c.col.child(child) else { return Ok(false) };
            if slot.is_some() && *slot != Some((ty, regions)) {
                return Ok(false);
            }
            *slot = Some((ty, regions));
        }
        let Some((decl_tup, decl_tup_slots)) = args_clause else {
            return Ok(false);
        };
        let mut work: ScratchVec<(PTy, &[Region], PTy, usize, usize), A> = ScratchVec::new_in(self.alloc);
        // Push output first (so inputs pop first; order does not affect constraints).
        if nout > 0 {
            let Some((decl_out, decl_out_slots)) = out_clause else {
                return Ok(false);
            };
            work.push((decl_out, decl_out_slots, act_out, to_usize(nin), to_usize(total)));
        }
        // Push each input pair from `ArgsTuple` alongside `act_ins`.
        let Ok(tkids) = crate::RegionTypes::kids(&heads, decl_tup) else {
            return Ok(false);
        };
        let mut d_off = 0usize;
        let mut c_off = 0usize;
        for (i, &act_in) in act_ins.iter().enumerate() {
            let Some(dk) = tkids.get(to_u32(i)) else { return Ok(false) };
            let Ok(dc) = crate::RegionTypes::count(&heads, dk) else { return Ok(false) };
            let dn = to_usize(dc.get());
            let Some(d_end) = d_off.checked_add(dn) else { return Ok(false) };
            let Some(dslice) = decl_tup_slots.get(d_off..d_end) else { return Ok(false) };
            d_off = d_end;
            let cn = to_usize(self.npos(act_in, e)?);
            let Some(c_end) = c_off.checked_add(cn) else { return Ok(false) };
            work.push((dk, dslice, act_in, c_off, c_end));
            c_off = c_end;
        }
        if d_off != decl_tup_slots.len() || c_off != to_usize(nin) {
            return Ok(false);
        }
        // Collect `(owner_k, target_origin)` ties.
        let mut pairs: ScratchVec<(u32, Origin), A> = ScratchVec::new_in(self.alloc);
        let mut seen: ScratchVec<u32, A> = ScratchVec::new_in(self.alloc);
        seen.resize(to_usize(nsig), 0u32);
        // Nested type nodes cover overlapping suffixes. Prefix counts make
        // the "contains an owner" query constant-time for every subtree.
        let mut owners_before = ScratchVec::with_capacity_in(cslots.len() + 1, self.alloc);
        let mut owners = 0usize;
        owners_before.push(owners);
        for slot in &cslots {
            owners += usize::from(matches!(slot, SigSlot::Owner(_)));
            owners_before.push(owners);
        }
        let mut steps = 0u32;
        while let Some((decl, dslots, act, clo, chi)) = work.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return Ok(false);
            }
            let Some(slice) = cslots.get(clo..chi) else { return Ok(false) };
            if owners_before[chi] == owners_before[clo] {
                continue;
            }
            let Ok(dnode) = crate::RegionTypes::node(&heads, decl) else {
                return Ok(false);
            };
            match (dnode, self.node(act, e)?) {
                (PNode::Param(q), _) => {
                    let Some(&arg_ty) = args.get(to_usize(q)) else { return Ok(false) };
                    let n = self.npos(arg_ty, e)?;
                    if to_usize(n) != slice.len() {
                        return Ok(false);
                    }
                    for (j, &ss) in slice.iter().enumerate() {
                        if let SigSlot::Owner(k) = ss {
                            if k >= nsig {
                                return Ok(false);
                            }
                            let Some(t) = origin(self, q, to_u32(j)) else { return Ok(false) };
                            pairs.push((k, t));
                            seen[to_usize(k)] = seen[to_usize(k)].saturating_add(1);
                        }
                    }
                }
                (PNode::Ref(_, di), PNode::Ref(_, ai)) => {
                    let Some((&r0, rest)) = dslots.split_first() else { return Ok(false) };
                    if let Some(&SigSlot::Owner(k)) = slice.first() {
                        if k >= nsig {
                            return Ok(false);
                        }
                        let t = match r0 {
                            Region::Param(_) => self.instance(inst, r0),
                            Region::Static => self.universal(Region::Static),
                            Region::Late { .. } => return Ok(false),
                        };
                        pairs.push((k, t));
                        seen[to_usize(k)] = seen[to_usize(k)].saturating_add(1);
                    }
                    work.push((di, rest, ai, clo + 1, chi));
                }
                (PNode::Ptr(_, di), PNode::Ptr(_, ai))
                | (PNode::Slice(di), PNode::Slice(ai))
                | (PNode::Array(di, _), PNode::Array(ai, _))
                | (PNode::Pat(di, _), PNode::Pat(ai, _)) => {
                    work.push((di, dslots, ai, clo, chi));
                }
                (PNode::Tuple(_), PNode::Tuple(al)) => {
                    let Ok(dkids) = crate::RegionTypes::kids(&heads, decl) else { return Ok(false) };
                    let alist = self.list(al, e)?;
                    if to_usize(dkids.len()) != alist.len() {
                        return Ok(false);
                    }
                    let mut doff = 0usize;
                    let mut coff = clo;
                    for (i, &ak) in alist.iter().enumerate() {
                        let Some(dk) = dkids.get(to_u32(i)) else { return Ok(false) };
                        let Ok(dc) = crate::RegionTypes::count(&heads, dk) else { return Ok(false) };
                        let dn = to_usize(dc.get());
                        let Some(d_end) = doff.checked_add(dn) else { return Ok(false) };
                        let Some(ds) = dslots.get(doff..d_end) else { return Ok(false) };
                        doff = d_end;
                        let cn = to_usize(self.npos(ak, e)?);
                        let Some(c_end) = coff.checked_add(cn) else { return Ok(false) };
                        work.push((dk, ds, ak, coff, c_end));
                        coff = c_end;
                    }
                    if doff != dslots.len() || coff != chi {
                        return Ok(false);
                    }
                }
                (PNode::Adt(dk, _), PNode::Adt(ak, al)) if dk == ak => {
                    let lts = to_usize(self.adt_facts(ak, e)?.lifetimes);
                    if dslots.len() < lts || slice.len() < lts {
                        return Ok(false);
                    }
                    for i in 0..lts {
                        if let SigSlot::Owner(k) = slice[i] {
                            if k >= nsig {
                                return Ok(false);
                            }
                            let t = match dslots[i] {
                                Region::Param(_) => self.instance(inst, dslots[i]),
                                Region::Static => self.universal(Region::Static),
                                Region::Late { .. } => return Ok(false),
                            };
                            pairs.push((k, t));
                            seen[to_usize(k)] = seen[to_usize(k)].saturating_add(1);
                        }
                    }
                    let Ok(dkids) = crate::RegionTypes::kids(&heads, decl) else { return Ok(false) };
                    let alist = self.list(al, e)?;
                    if to_usize(dkids.len()) != alist.len() {
                        return Ok(false);
                    }
                    let mut doff = lts;
                    let mut coff = clo + lts;
                    for (i, &ak_ty) in alist.iter().enumerate() {
                        let Some(dk_ty) = dkids.get(to_u32(i)) else { return Ok(false) };
                        let Ok(dc) = crate::RegionTypes::count(&heads, dk_ty) else { return Ok(false) };
                        let dn = to_usize(dc.get());
                        let Some(d_end) = doff.checked_add(dn) else { return Ok(false) };
                        let Some(ds) = dslots.get(doff..d_end) else { return Ok(false) };
                        doff = d_end;
                        let cn = to_usize(self.npos(ak_ty, e)?);
                        let Some(c_end) = coff.checked_add(cn) else { return Ok(false) };
                        work.push((dk_ty, ds, ak_ty, coff, c_end));
                        coff = c_end;
                    }
                    if doff != dslots.len() || coff != chi {
                        return Ok(false);
                    }
                }
                (PNode::Alias { .. } | PNode::Opaque(..), _) => {
                    // Collect the callee type parameters inside the projection/opaque's args
                    // (e.g. `Self` in `Self::Item`), plus any non-late regions in `dslots`.
                    let mut qparams = super::one_call::Params::new_in(self.alloc);
                    let mut pstack: ScratchVec<PTy, A> = ScratchVec::new_in(self.alloc);
                    pstack.push(decl);
                    let mut psteps = 0u32;
                    while let Some(x) = pstack.pop() {
                        psteps += 1;
                        if psteps > MOST_POSITIONS {
                            return Ok(false);
                        }
                        let Ok(node) = crate::RegionTypes::node(&heads, x) else { return Ok(false) };
                        if let PNode::Param(q) = node {
                            qparams.insert(q);
                        } else {
                            let Ok(ks) = crate::RegionTypes::kids(&heads, x) else { return Ok(false) };
                            for j in 0..ks.len() {
                                let Some(kid) = ks.get(j) else { return Ok(false) };
                                pstack.push(kid);
                            }
                        }
                    }
                    // Every owner in this slice has the same targets. Tie
                    // all targets to one owner, all owners to one target.
                    let mut owners = slice.iter().filter_map(|s| {
                        if let SigSlot::Owner(k) = *s { Some(k) } else { None }
                    });
                    let Some(first) = owners.next() else { return Ok(false) };
                    if first >= nsig { return Ok(false) }
                    let begin = pairs.len();
                    for &q in &qparams.order {
                        let Some(&arg_ty) = args.get(to_usize(q)) else { return Ok(false) };
                        for j in 0..self.npos(arg_ty, e)? {
                            let Some(t) = origin(self, q, j) else { return Ok(false) };
                            pairs.push((first, t));
                        }
                    }
                    for &r in dslots {
                        if !is_late(&r) {
                            let t = if r == Region::Static { self.universal(Region::Static) } else { self.instance(inst, r) };
                            pairs.push((first, t));
                        }
                    }
                    let Some(&(_, target)) = pairs.get(begin) else { return Ok(false) };
                    seen[to_usize(first)] = seen[to_usize(first)].saturating_add(to_u32(pairs.len() - begin));
                    for k in owners {
                        if k >= nsig { return Ok(false) }
                        pairs.push((k, target));
                        seen[to_usize(k)] = seen[to_usize(k)].saturating_add(1);
                    }
                }
                (PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                 | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
                 | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
                 | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                 | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Infer | PNode::Error
                 | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                 | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..), _) => return Ok(false),
            }
        }
        // Only commit when every owner signature slot `0..nsig` was tied to at least one target.
        if seen.iter().any(|&c| c == 0) {
            return Ok(false);
        }
        if seen.iter().any(|&c| c > 1) {
            self.coarse_step(Form::Unified { why: crate::lower::Unified::ClosureSigTies }, e);
        }
        for &(k, t) in &pairs {
            let Some(o) = origin(self, p, ncap + k) else { return self.refuse(Form::Malformed, e) };
            self.b.subset(t, o);
            self.b.subset(o, t);
        }
        Ok(true)
    }

    /// Refuses a value of type `t` holding a closure of this body whose body needs a relation
    /// on an owner signature position, where the value is made into another type (a coercion
    /// to a trait object or a fn pointer, an opaque return type): its calls are then the
    /// other type's, whose signature may bind a region per call that no owner region stands
    /// for (`Form::ClosureSigErased`). A bounded walk of `t`'s parts.
    pub(crate) fn closure_sig_kept(&self, t: PTy, e: ExprId) -> Result<(), Refusal> {
        if self.needs_closure_sig_tie(t, e)? {
            return self.refuse(Form::ClosureSigErased, e);
        }
        Ok(())
    }

    /// A wrapper can hide a closure whose owner regions are needed by its body.
    /// Such a wrapper needs the selected impl's clauses at an object coercion.
    pub(crate) fn needs_closure_sig_tie(&self, t: PTy, e: ExprId) -> Result<bool, Refusal> {
        let mut stack: ScratchVec<PTy, A> = ScratchVec::new_in(self.alloc);
        stack.push(t);
        let mut steps = 0u32;
        while let Some(t) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            match self.node(t, e)? {
                PNode::Closure { owner, ordinal, .. } if owner == self.body.owner => {
                    if self.sig_needs(to_usize(ordinal), e)? {
                        return Ok(true);
                    }
                }
                PNode::Ref(_, i) | PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => stack.push(i),
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) => stack.extend_from_slice(self.list(l, e)?),
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::OutRef(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
                | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
                | PNode::Foreign(..) => {}
            }
        }
        Ok(false)
    }
}

#[inline]
fn to_u32(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

#[inline]
fn to_usize(n: u32) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}
