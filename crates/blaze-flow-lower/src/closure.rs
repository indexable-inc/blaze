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
//! closure expression ([`crate::Facts::closure_requirements`]); one that names the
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

use blaze_flow::{FlowBuilder, Local, Origin, Place, Proj};
use blaze_own::Vec;
use blaze_typeck::{BodyView, CaptureKind, Checked, ClosureKind, Expr, ExprId, ItemKey, Mutbl, PNode, PTy, Pat, PatId, SigFrom};
use core::alloc::Allocator;

use crate::{At, ClosureSigWhy, Facts, Form, Lower, Lowered, MOST_POSITIONS, Refusal, Region, Task, TyD, Val, range_of};

/// The body of closure `closure` (an `Expr::Closure` of `body`, not `async`) as its own flow:
/// its captures, then its parameters, as the arguments (the module doc).
pub fn lower_closure<A: Allocator + Copy, F: Facts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    closure: ExprId,
    facts: &F,
    alloc: A,
) -> Result<Lowered<A>, Refusal> {
    lower_closure_external(body, ck, closure, facts, alloc).map(|c| c.lowered)
}

/// What a placeholder of a closure's or an async block's flow stands for in the flow that makes
/// it (its OWNER: the fn body, or the closure or async block whose body holds the expression).
/// One table for both (lane B14): an async block's captures are laid as a closure's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum External {
    /// Position `j` of the closure VALUE, counted as the owner lays it (`Lower::npos` of the
    /// closure type: each capture in row order, a capture by reference its reference first,
    /// then the captured variable's type's positions).
    Capture(u32),
    /// `'static`.
    Static,
    /// The environment's own reference (`&'env self` of an `Fn`/`FnMut`, and the reference an
    /// `FnMut` reaches a `&mut` capture through): bound per call, no position of the value.
    Env,
    /// For an async block (coroutine.rs `LoweredAsync::externals`), a position of its output:
    /// the future's type holds no position for it (see [`requirement`]).
    Sig,
    /// Signature position `k` the OWNER binds ([`SigSlot::Owner`]): position `k` of the
    /// closure value after its captures' (`Lower::npos` of the closure type), so a relation the
    /// body needs on it is the owner's to prove ([`Need::Sig`]).
    SigOwner(u32),
    /// A signature position no owner region stands for ([`SigSlot::Late`]): a region the
    /// expecting clause's `for<..>` binds, or one every call may choose. A universal region of
    /// the body: a relation the body needs on it is refused, never pushed on the owner.
    Late,
    /// A universal lifetime parameter `Region::Param(i)` of the enclosing fn (used when a
    /// closure body proves a callee bound through an enclosing `where`-clause naming `'a`).
    OwnerParam(u32),
    /// A type parameter outlives placeholder `ρ_P` of the enclosing fn (`param_origs`).
    Param(u32),
    /// The `ordinal`-th canonical higher-ranked `dyn for<..>` placeholder (`dyn_bound_placeholders`).
    DynPlaceholder(u32),
}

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
    pub externals: Vec<(blaze_flow::Origin, External), A>,
}

/// One end of a [`Requirement`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Need {
    /// Position `j` of the closure value ([`External::Capture`]).
    Capture(u32),
    Static,
    /// Signature position `k` of the closure value, after its captures' ([`External::SigOwner`]).
    Sig(u32),
    /// Universal lifetime parameter `Region::Param(i)` of the enclosing fn ([`External::OwnerParam`]).
    OwnerParam(u32),
    /// Type parameter outlives placeholder `ρ_P` of the enclosing fn ([`External::Param`]).
    Param(u32),
    /// Canonical higher-ranked `dyn for<..>` placeholder `ordinal` ([`External::DynPlaceholder`]).
    DynPlaceholder(u32),
}

impl Need {
    /// Whether this end is a signature position ([`Need::Sig`]): a requirement on one holds
    /// only where every call binds it to the value's region (closure.rs `sig_bound_here`).
    pub fn is_sig(self) -> bool {
        matches!(self, Need::Sig(_))
    }
}

/// A closure requirement (the NLL RFC, "Closures": "the closure's creator ... must prove" the
/// relations among the closure's external regions that the closure body needs and its own
/// signature does not give): `from` outlives `into`, both regions of the closure VALUE's type
/// (or `'static`), proven where the closure is made. The owner's lowering emits it as
/// `subset(from, into)` at the closure expression ([`crate::Facts::closure_requirements`]): a
/// requirement the owner cannot prove is the owner's finding, at the closure's range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Requirement {
    pub from: Need,
    pub into: Need,
}

/// The requirement an outlives result of the closure's flow (`UnprovenOutlives { from, into }`:
/// `from: into` needed between two placeholders, not known) puts on its owner, or `None` when it
/// cannot be stated there: an end is the environment's reference (bound per call), a universal
/// signature region ([`External::Late`]: the body must hold for every choice of it), an async
/// block's output ([`External::Sig`]), or a placeholder this flow did not name. `None` stays
/// `NestedOutlives`: not checked, never accepted.
pub fn requirement(externals: &[(blaze_flow::Origin, External)], from: blaze_flow::Origin, into: blaze_flow::Origin) -> Option<Requirement> {
    let end = |o: blaze_flow::Origin| match externals.iter().find(|(x, _)| *x == o).map(|&(_, w)| w) {
        Some(External::Capture(j)) => Some(Need::Capture(j)),
        Some(External::Static) => Some(Need::Static),
        Some(External::SigOwner(k)) => Some(Need::Sig(k)),
        Some(External::OwnerParam(i)) => Some(Need::OwnerParam(i)),
        Some(External::Param(u)) => Some(Need::Param(u)),
        Some(External::DynPlaceholder(ord)) => Some(Need::DynPlaceholder(ord)),
        Some(External::Env | External::Sig | External::Late) | None => None,
    };
    Some(Requirement { from: end(from)?, into: end(into)? })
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
    let mut reached: Vec<Origin, A> = Vec::new_in(alloc);
    reached.push(from);
    let mut i = 0;
    while i < reached.len() {
        let cur = reached[i];
        i += 1;
        for &(a, b) in known {
            if a == cur && !reached.contains(&b) {
                if owner_names(end(b)) {
                    return false;
                }
                reached.push(b);
            }
        }
    }
    true
}

/// [`lower_closure`], with what each placeholder of the flow stands for in the owner
/// ([`ClosureFlow::externals`]), so the flow's outlives results among its captures become the
/// owner's requirements ([`requirement`]).
pub fn lower_closure_external<A: Allocator + Copy, F: Facts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    closure: ExprId,
    facts: &F,
    alloc: A,
) -> Result<ClosureFlow<A>, Refusal> {
    lower_closure_with_override::<A, F, crate::one_call::Production>(body, ck, closure, None, facts, false, alloc, &mut None)
}

/// [`lower_closure_external`], overriding the closure's call kind to `kind` (for example,
/// `ClosureKind::FnOnce` when the enclosing call consumes the closure strictly as `FnOnce` even
/// though `blaze-typeck` inferred `FnMut` because captures are only reborrowed).
pub fn lower_closure_with_kind<A: Allocator + Copy, F: Facts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    closure: ExprId,
    kind: ClosureKind,
    facts: &F,
    alloc: A,
) -> Result<ClosureFlow<A>, Refusal> {
    lower_closure_with_override::<A, F, crate::one_call::Production>(body, ck, closure, Some(kind), facts, false, alloc, &mut None)
}

/// [`lower_closure_external`] lowered as `FnOnce::call_once(self)` regardless of `Checked::closures`'
/// inferred kind: `ByValue` captures become owned argument locals (dropped at closure exit, so
/// returning a reference to a capture local itself is still rejected as a dangling local borrow,
/// while reborrowing `&mut *captured_ref` keeps its capture lifetime without `External::Env`).
pub fn lower_closure_as_fn_once<A: Allocator + Copy, F: Facts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    closure: ExprId,
    facts: &F,
    alloc: A,
) -> Result<ClosureFlow<A>, Refusal> {
    lower_closure_with_kind(body, ck, closure, ClosureKind::FnOnce, facts, alloc)
}

/// [`lower_closure_external`] under the call rule `R`; with `logged` (the oracle's comparing
/// lowering, lib.rs `lower_with`) each call's record into `log`, kept on a refusal too.
#[allow(dead_code)]
pub(crate) fn lower_closure_with<A: Allocator + Copy, F: Facts, R: crate::one_call::CallRule>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    closure: ExprId,
    facts: &F,
    logged: bool,
    alloc: A,
    log: &mut Option<crate::builder::Log<A>>,
) -> Result<ClosureFlow<A>, Refusal> {
    lower_closure_with_override::<A, F, R>(body, ck, closure, None, facts, logged, alloc, log)
}

#[expect(clippy::too_many_arguments, reason = "body, checked, closure id, optional kind override, facts, log flag, allocator, log sink")]
fn lower_closure_with_override<A: Allocator + Copy, F: Facts, R: crate::one_call::CallRule>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    closure: ExprId,
    kind_override: Option<ClosureKind>,
    facts: &F,
    logged: bool,
    alloc: A,
    log: &mut Option<crate::builder::Log<A>>,
) -> Result<ClosureFlow<A>, Refusal> {
    let range = range_of(body, closure);
    let (mut l, mut externals) = closure_walk::<A, F, R>(body, ck, closure, kind_override, facts, logged, false, alloc, log)?;
    // `'static` and any universal lifetime parameters of the enclosing fn met during the walk
    // (`Lower::universal`).
    for &(r, o) in l.uni.iter() {
        match r {
            Region::Static => externals.push((o, External::Static)),
            Region::Param(i) => externals.push((o, External::OwnerParam(i))),
            Region::Late { .. } => {}
        }
    }
    for p in l.param_origs.iter() {
        externals.push((p.origin, External::Param(p.param)));
    }
    for (idx, &o) in l.dyn_bound_placeholders.iter().enumerate() {
        if let Ok(ord) = u32::try_from(idx) {
            externals.push((o, External::DynPlaceholder(ord)));
        }
    }
    let stats = l.stats;
    let b = core::mem::replace(&mut l.b, crate::builder::Builder::new(crate::FlowBuilder::new_in(1, 0, alloc)));
    let flow = b.finish().map_err(|_| Refusal { form: Form::Builder, range })?;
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
) -> Result<(blaze_own::Box<Lower<'b, 'c, F, A, crate::one_call::Production>, A>, blaze_flow::Flow<A>), Refusal> {
    let range = range_of(body, closure);
    let (mut l, _) = closure_walk::<A, F, crate::one_call::Production>(body, ck, closure, None, facts, false, true, alloc, &mut None)?;
    let b = core::mem::replace(&mut l.b, crate::builder::Builder::new(crate::FlowBuilder::new_in(1, 0, alloc)));
    let flow = b.finish().map_err(|_| Refusal { form: Form::Builder, range })?;
    Ok((l, flow))
}

/// The walk of closure `closure`'s body (`Lower::run_closure`), the lowering kept with its flow
/// still in its builder, and what each capture's and signature position's placeholder stands for
/// in the owner. `lin`: the linearity check's tables on (`Lower::lin`).
#[expect(clippy::too_many_arguments, reason = "body, checked, closure id, optional kind override, facts, log flag, linearity flag, allocator, log sink")]
#[expect(clippy::type_complexity, reason = "the kept lowering and its externals")]
fn closure_walk<'b, 'c, A: Allocator + Copy, F: Facts, R: crate::one_call::CallRule>(
    body: &'b BodyView<'b>,
    ck: &'c Checked<'c>,
    closure: ExprId,
    kind_override: Option<ClosureKind>,
    facts: &'b F,
    logged: bool,
    lin: bool,
    alloc: A,
    log: &mut Option<crate::builder::Log<A>>,
) -> Result<(blaze_own::Box<Lower<'b, 'c, F, A, R>, A>, Vec<(Origin, External), A>), Refusal> {
    let range = range_of(body, closure);
    let (params, inner) = match body.exprs.get(closure.ix()) {
        Some(Expr::Closure { is_async: true, .. }) => return Err(Refusal { form: Form::AsyncClosure, range }),
        Some(Expr::Closure { params, body: inner, .. }) => (*params, *inner),
        _ => return Err(Refusal { form: Form::Malformed, range }),
    };
    let params: &[PatId] = match body.pat_lists.get(params.range()) {
        Some(p) => p,
        None => return Err(Refusal { form: Form::Malformed, range }),
    };
    let row = ck.closures.column::<0>().iter().position(|&c| c == closure);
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
    let (inputs, output): (&[PTy], PTy) = match tys.node(sig) {
        Ok(PNode::FnPtr(l, _)) => match tys.list(l) {
            Ok(all) if all.len() == params.len() + 1 => (&all[..params.len()], all[params.len()]),
            _ => return Err(Refusal { form: Form::Malformed, range }),
        },
        _ => return Err(Refusal { form: Form::Malformed, range }),
    };
    let Some(row) = row else { return Err(Refusal { form: Form::Malformed, range }) };
    let mut l: blaze_own::Box<Lower<'b, 'c, F, A, R>, A> = Lower::new_nested(body, ck, facts, inner, alloc);
    if logged {
        l.b.start_log(alloc);
        l.per_call = true;
    }
    if lin {
        l.lin = Some(crate::linear::Hooks::new_in(alloc));
    }
    let mut externals: Vec<(Origin, External), A> = Vec::new_in(alloc);
    let ran = l.run_closure(closure, row, inner, params, (inputs, output), kind, &mut externals);
    let ran = l.finish_held(ran);
    *log = l.b.take_log();
    ran?;
    Ok((l, externals))
}

/// The body of an `async fn` (`BodyView::coroutine` is `Some`) as its own flow, its `.await`s
/// suspensions (the module doc). A body that is not an `async fn`'s is refused as malformed:
/// [`crate::lower`] takes it.
pub fn lower_async_fn<A: Allocator + Copy, F: Facts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    alloc: A,
) -> Result<Lowered<A>, Refusal> {
    lower_async_fn_with::<A, F, crate::one_call::Production>(body, ck, facts, false, alloc, &mut None)
}

/// [`lower_async_fn`] under the call rule `R`, logged as [`lower_closure_with`].
pub(crate) fn lower_async_fn_with<A: Allocator + Copy, F: Facts, R: crate::one_call::CallRule>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    logged: bool,
    alloc: A,
    log: &mut Option<crate::builder::Log<A>>,
) -> Result<Lowered<A>, Refusal> {
    let range = range_of(body, body.root);
    if body.coroutine.is_none() {
        return Err(Refusal { form: Form::Malformed, range });
    }
    let mut l: blaze_own::Box<Lower<'_, '_, F, A, R>, A> = Lower::new(body, ck, facts, alloc);
    if logged {
        l.b.start_log(alloc);
        l.per_call = true;
    }
    l.async_root = Some(body.root);
    let ran = l.run();
    let ran = l.finish_held(ran);
    *log = l.b.take_log();
    ran?;
    let suspends = l.points.len();
    let stats = l.stats;
    let b = core::mem::replace(&mut l.b, crate::builder::Builder::new(crate::FlowBuilder::new_in(1, 0, alloc)));
    let flow = b.finish().map_err(|_| Refusal { form: Form::Builder, range })?;
    l.verify_copy_unknown(&flow)?;
    let counted = flow.stmts.iter().filter(|s| matches!(s.kind, blaze_flow::StmtKind::Suspend { .. })).count();
    if counted != suspends {
        return Err(Refusal { form: Form::Malformed, range });
    }
    let params = core::mem::replace(&mut l.param_origs, Vec::new_in(alloc));
    Ok(Lowered { flow, stats, params, coarse: l.coarse.get() })
}

impl<F: Facts, A: Allocator + Copy, R: crate::one_call::CallRule> Lower<'_, '_, F, A, R> {
    /// The walk of closure `closure`'s body `inner`: as `run`, with the captures then the
    /// parameters as the arguments and the signature's output as the return place.
    /// `row`: the closure's row of `Checked::closures`; `sig`: the parameters' types and the
    /// output from the closure's signature; `externals` receives what each capture's,
    /// parameter's and return place's placeholder stands for in the owner ([`External`]).
    #[allow(clippy::too_many_arguments)]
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
        self.field_places.clear();
        for f in ck.env_fields_by::<blaze_typeck::Places>(closure) {
            self.env_now.push(f);
        }
        let nu = to_u32(self.env_now.len());
        let np = to_u32(params.len());
        self.b.replace(FlowBuilder::new_in(1 + nu + np, nu + np, self.alloc));
        self.nargs = nu + np;
        let entry = self.b.block();
        self.ret_block = self.b.block();
        self.b.start(entry);
        self.scope_marks.push(0);
        self.scope_temps.push((to_u32(self.temps.len()), to_u32(self.temp_marks.len())));
        // The next position of the closure value (`External::Capture`).
        let mut value_at = 0u32;
        for k in 0..self.env_now.len() {
            let f = self.env_now[k];
            let cap = f.how;
            let l = Local(1 + to_u32(k));
            let (through, env) = Self::field_through(cap, kind);
            let first = to_u32(self.origs.len());
            if f.is_whole() {
                let p = f.base;
                let t = match ck.local_ty.get(p.ix()) {
                    Some(&t) => t,
                    None => return self.refuse_pat(Form::Malformed, p),
                };
                match through {
                    None => {
                        self.new_local_with(TyD::of(t), true, Some(l), closure)?;
                        if !self.set_pat_local(p, l.0) {
                            return self.refuse_pat(Form::Malformed, p);
                        }
                    }
                    Some(m) => {
                        let rt = TyD { wrap: Some(m), ty: t };
                        self.new_local_with(rt, true, Some(l), closure)?;
                        let at = self.place_of(l);
                        let place = self.project(at, rt, Proj::Deref, TyD::of(t), false, closure)?;
                        self.upvar_places.push((p, place, TyD::of(t)));
                    }
                }
            } else {
                self.place_upvar(closure, to_u32(k), f, through)?;
            }
            let made = to_u32(self.origs.len());
            // A by-value capture reached through `&'env self` has the environment's reference
            // first and no position of the value for it; a `&mut` capture of an `FnMut` has its
            // reference at the value's position, but reaches it only for `'env`: neither is a
            // region the owner can state a requirement on.
            let by_value_env = env && cap == CaptureKind::ByValue;
            for o in first..made {
                let what = if env && o == first {
                    External::Env
                } else {
                    External::Capture(value_at + (o - first) - u32::from(by_value_env))
                };
                externals.push((self.origs[to_usize(o)], what));
            }
            // If this whole capture is an unmodified direct parameter of the enclosing owner,
            // equate its capture origin slots to the owner signature's universal regions so
            // region-aware `Copy` checks (`InstCopy::IfOutlives`) inside the closure body see
            // the owner's proven outlives bounds (e.g. `T: 'a` on `OutlivesToken<'a, T>`).
            let val_start = first + u32::from(env);
            let val_len = made.saturating_sub(val_start);
            if f.is_whole()
                && self.local_is_immutable(f.base)
                && let Some(param_ix) = self.body.params.iter().position(|&p| p == f.base)
                && let Ok(param32) = u32::try_from(param_ix)
                && let Ok(own_sig) = self.facts.sig(self.body.owner)
                && let Some(in_slots) = own_sig.input(param32)
                && in_slots.len() == to_usize(val_len)
            {
                for (j, &reg) in in_slots.iter().enumerate() {
                    if matches!(reg, Region::Static | Region::Param(_))
                        && let Some(&cap_o) = self.origs.get(to_usize(val_start).saturating_add(j))
                    {
                        let u = self.universal(reg);
                        self.b.known(cap_o, u);
                        self.b.known(u, cap_o);
                    }
                }
            }
            value_at += (made - first) - u32::from(by_value_env);
            self.vars.push(l);
        }
        if let Ok(outlives) = self.facts.regions().outlives(self.body.owner) {
            for &ov in outlives {
                if let blaze_typeck::region_facts::Outlives::Region { long, short } = ov
                    && matches!(long, Region::Static | Region::Param(_))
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
        let mut slots: Vec<SigSlot, A> = Vec::new_in(self.alloc);
        self.sig_slots(row, closure, &mut slots)?;
        // Rust takes the closure's signature from the expecting object's (rustc
        // `deduce_closure_signature` on `ty::Dynamic`): only the regions its `for<..>` binds
        // (written, or elided in `Fn(&T)`) are chosen per call; a lifetime it names (`dyn
        // Fn(&S<'a>)`'s `'a`) is the owner's, one region for every call. `sig_slots` reads the
        // object from a `let`'s written type (blaze-lower's record, `let_sig_recorded`:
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
        let mut expected_sig_npos = 0usize;
        for &t in inputs {
            expected_sig_npos += to_usize(self.npos(t, closure)?);
        }
        expected_sig_npos += to_usize(self.npos(output, closure)?);
        if slots.len() != expected_sig_npos {
            return self.refuse(Form::SigPositionsUnaligned { positions: expected_sig_npos, regions: slots.len(), site: crate::SigSite::ClosureSlots }, closure);
        }
        if to_u64(slots.len()) * to_u64(slots.len()) > u64::from(MOST_POSITIONS) {
            return self.refuse(Form::Bound, closure);
        }
        let mut inner_bound: Vec<((u32, u32), Origin), A> = Vec::new_in(self.alloc);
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
                return self.refuse(Form::SigPositionsUnaligned { positions: slot_at + n, regions: slots.len(), site: crate::SigSite::ClosureSlots }, closure);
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
            return self.refuse(Form::SigPositionsUnaligned { positions: slot_at + out_n, regions: slots.len(), site: crate::SigSite::ClosureSlots }, closure);
        };
        self.new_closure_sig_local(TyD::of(output), Local(0), out_slots, &mut inner_bound, closure)?;
        let all = self.origs.len();
        if slots.len() != all - upvar_origins {
            return self.refuse(Form::SigPositionsUnaligned { positions: all - upvar_origins, regions: slots.len(), site: crate::SigSite::ClosureSlots }, closure);
        }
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
            // Two positions of one variable of the clause's or fn pointer's binder are one region.
            if let SigSlot::Late(Some(var)) = s {
                for (i, &t) in slots[..j].iter().enumerate() {
                    if t == SigSlot::Late(Some(var)) {
                        let p = self.origs[upvar_origins + i];
                        self.b.known(o, p);
                        self.b.known(p, o);
                    }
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
        let mut ranges: Vec<(u32, u32), A> = Vec::new_in(self.alloc);
        for l in 0..=self.nargs {
            let (start, _) = self.local_origs[to_usize(l)];
            let t = self.local_ty[to_usize(l)];
            self.ref_ranges(t, closure, &mut ranges)?;
            for j in 0..ranges.len() {
                let (at, inner_n) = ranges[j];
                let outer_idx = to_usize(start + at);
                if is_inner_bound(outer_idx) {
                    continue;
                }
                let Some(&outer) = self.origs.get(outer_idx) else {
                    continue;
                };
                for k in 1..=inner_n {
                    let o_idx = to_usize(start + at + k);
                    if is_inner_bound(o_idx) {
                        continue;
                    }
                    let Some(&o) = self.origs.get(o_idx) else {
                        continue;
                    };
                    if o != outer {
                        self.b.known(o, outer);
                    }
                }
            }
            self.ref_param_implied(t, start, closure)?;
        }
        // The parameters' patterns, bound as a fn body's are.
        for (i, &p) in params.iter().enumerate() {
            let l = Local(1 + nu + to_u32(i));
            let ty = self.local_ty[to_usize(l.0)];
            let pl = self.place_of(l);
            match self.body.pats.get(p.ix()) {
                Some(Pat::Bind { ann, sub: None, .. }) if ann.by_ref.is_none() => {
                    self.set_pat_local(p, l.0);
                }
                _ => self.bind_pattern(p, Val { at: At::Place(pl), ty })?,
            }
        }
        self.tasks.push(Task::RootEnd(inner));
        self.tasks.push(Task::Eval(inner, false));
        let body = self.body;
        let fuel = 32 * to_u64(body.exprs.len() + body.pats.len() + body.stmts.len()) + 256;
        let mut steps = 0u64;
        while let Some(t) = self.tasks.pop() {
            steps += 1;
            if steps > fuel {
                return self.refuse(Form::Bound, closure);
            }
            self.step(t)?;
        }
        Ok(())
    }

    /// Creates a closure parameter or return local whose origins follow `sig_slots`: rigid
    /// placeholders for closure-bound / owner / `'static` slots, and shared existential origins
    /// for inner higher-ranked binder slots (`SigSlot::InnerBound`).
    fn new_closure_sig_local(
        &mut self,
        t: TyD,
        l: Local,
        sig_slots: &[SigSlot],
        inner_bound: &mut Vec<((u32, u32), Origin), A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let n = self.npos_d(t, e)?;
        let mut live_mask = core::mem::replace(&mut self.live_mask_scratch, Vec::new_in(self.alloc));
        let mask_res = if n > 0 {
            self.origin_live_mask(t, &mut live_mask, e)
        } else {
            Ok(())
        };
        if let Err(err) = mask_res {
            self.live_mask_scratch = live_mask;
            return Err(err);
        }
        let start = to_u32(self.origs.len());
        for k in 0..to_usize(n) {
            let o = match sig_slots.get(k).copied() {
                Some(SigSlot::InnerBound(binder, var)) => {
                    if let Some(&(_, prev)) = inner_bound.iter().find(|&&(key, _)| key == (binder, var)) {
                        prev
                    } else {
                        let fresh = self.b.origin(false);
                        inner_bound.push(((binder, var), fresh));
                        self.inner_bound_origs.push(fresh);
                        fresh
                    }
                }
                _ => self.b.origin(true),
            };
            match live_mask.get(k).copied().unwrap_or(crate::OriginLive::Full) {
                crate::OriginLive::Full => self.b.mentions(l.0, o),
                crate::OriginLive::NoDrop => self.b.mentions_no_drop(l.0, o),
                crate::OriginLive::None => {}
            }
            self.origs.push(o);
        }
        self.live_mask_scratch = live_mask;
        self.set_local(l, t, start, n);
        let identity = match l {
            Local(0) => crate::Identity::Return,
            a => crate::Identity::Arg(a.0),
        };
        self.name_local(l, identity);
        Ok(())
    }
}

/// One structural step in an outer-to-inner path from an aggregate/container root down to an
/// expected `PNode::Dynamic` trait object.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DynPathStep {
    RefInner,
    PtrInner,
    SliceElem,
    ArrayElem,
    TupleElem(u32),
    AdtArg(u32),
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

impl<'b, 'c, F: Facts, A: Allocator + Copy, R: crate::one_call::CallRule> Lower<'b, 'c, F, A, R> {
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
    /// - Expected by a fn pointer or a trait object a `let` writes (blaze-lower's record under
    ///   `(closure, u32::MAX)`, [`Self::let_sig_recorded`]): each position as the record says
    ///   ([`Self::lay_let_sig_part`]), the object's read before `object_expectation`'s.
    pub(crate) fn sig_slots(&self, row: usize, e: ExprId, out: &mut Vec<SigSlot, A>) -> Result<(), Refusal> {
        out.clear();
        let ck: &'c Checked<'c> = self.ck;
        let (Some(&sig), Some(&from)) = (ck.closures.column::<2>().get(row), ck.closures.column::<4>().get(row)) else {
            return self.refuse(Form::Malformed, e);
        };
        let all: &'c [PTy] = match self.node(sig, e)? {
            PNode::FnPtr(l, _) => self.list(l, e)?,
            _ => return self.refuse(Form::Malformed, e),
        };
        let Some((&output, inputs)) = all.split_last() else { return self.refuse(Form::Malformed, e) };
        let mut nin = 0u32;
        for &t in inputs {
            nin += self.npos(t, e)?;
        }
        let nout = self.npos(output, e)?;
        let facts: &'b F = self.facts;
        let arity = crate::one_call::FactsArity { facts };
        let heads = blaze_borrow::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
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
            _ => None,
        };
        let mut in_env: Option<blaze_typeck::List> = None;
        let mut out_env: Option<blaze_typeck::List> = None;
        let clause_part = |cs: &[blaze_typeck::region_facts::ClauseView<'b>], n: u32, child: u32| {
            let c = cs.iter().find(|c| c.nth == n)?;
            let slots = c.col.child(child)?;
            let declared = blaze_borrow::RegionTypes::kids(&heads, c.col.ty()).ok().and_then(|k| k.get(child));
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
                if ce.is_some_and(|ce| self.let_sig_recorded(ce, from, e)) {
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
        if matches!(from, SigFrom::FnPtr | SigFrom::Object)
            && ins.is_none()
            && outs.is_none()
            && let Some(ce) = ck.closures.column::<0>().get(row).copied()
        {
            if self.let_sig_recorded(ce, from, e) {
                // `let f: fn(..) -> .. = |..| ..;` or `let f: &dyn Fn*(..) -> .. = &|..| ..;`
                // (through a type alias, `&mut`, `Box::new`): `blaze-lower` recorded the
                // expected type's regions under `(ce, u32::MAX)` with inputs at `step(ROOT, i)`
                // and output at `step(ROOT, inputs.len())` (blaze-lower typeck.rs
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
        }
        if from == SigFrom::FnPtr
            && ins.is_none()
            && outs.is_none()
            && let Some(ce) = ck.closures.column::<0>().get(row).copied()
        {
            if nin == 1 && nout > 0 && self.local_closure_fn_ptr_elided(ce) {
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
        let mut pairs: Vec<(PTy, PTy), A> = Vec::new_in(self.alloc);
        match ins {
            Some((s, declared_tuple, declared_list)) => {
                // The declared `Args` tuple's elements (or expecting `fn` pointer's input types)
                // beside the closure's inputs.
                pairs.clear();
                if let Some(ds) = declared_list
                    && ds.len() == inputs.len()
                {
                    for (&dk, &ik) in ds.iter().zip(inputs.iter()) {
                        pairs.push((dk, ik));
                    }
                } else if let Some(d) = declared_tuple
                    && let Ok(PNode::Tuple(_)) = blaze_borrow::RegionTypes::node(&heads, d)
                    && let Ok(blaze_borrow::Kids::List(ds)) = blaze_borrow::RegionTypes::kids(&heads, d)
                    && ds.len() == inputs.len()
                {
                    for (&dk, &ik) in ds.iter().zip(inputs.iter()) {
                        pairs.push((dk, ik));
                    }
                }
                self.lay_sig_part(s, nin, 0, outer_binder, static_as_static, call_expr, in_env, &pairs, &heads, &mut owner, out, e)?
            }
            None => {
                let ce = ck.closures.column::<0>().get(row).copied();
                let written_tys = ce.and_then(|ce| match self.body.exprs.get(ce.ix()) {
                    Some(Expr::Closure { param_tys, .. }) => self.body.opt_types.get(param_tys.range()),
                    _ => None,
                });
                for (pi, &t) in inputs.iter().enumerate() {
                    let param_written = written_tys.and_then(|l| l.get(pi)).is_some_and(Option::is_some);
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
        let arity = crate::one_call::FactsArity { facts };
        let heads = blaze_borrow::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        self.object_expectation(ce, n_inputs, &heads, e).is_none()
    }

    /// Whether closure `ce`, whose signature `from` says it was expected by a fn pointer or a
    /// trait object, is read from the `let` record blaze-lower made of the written type it
    /// initializes (`(ce, u32::MAX)`, blaze-lower typeck.rs `Types::let_closure_regions`): a
    /// record exists, and for a trait object each layer between the closure and the `let`
    /// that the written type did not spell is what blaze-lower took it for
    /// ([`Self::let_layers_typed`]). Otherwise the signature is laid by `sig_slots`' other
    /// readings (for a trait object, the stricter one, named).
    fn let_sig_recorded(&self, ce: ExprId, from: SigFrom, e: ExprId) -> bool {
        if !self.body.closure_param_regions.iter().any(|r| r.closure == ce && r.param == u32::MAX) {
            return false;
        }
        match from {
            SigFrom::FnPtr => true,
            SigFrom::Object => self.let_layers_typed(ce, e),
            _ => false,
        }
    }

    /// Whether every call between closure `ce` and the expression it is coerced at, through
    /// parentheses, `&`/`&mut` and one-argument calls, is typed as the owned box (`Box::new(..)`:
    /// blaze-lower records a `LetLayer::Box` for the spelling `Box::new` only, so a `Box` that
    /// names another type reads as no record). A call typed otherwise: `false`.
    fn let_layers_typed(&self, ce: ExprId, e: ExprId) -> bool {
        let facts: &'b F = self.facts;
        let mut cur = ce;
        for _ in 0..16 {
            let mut parent = None;
            for (ix, expr) in self.body.exprs.iter().enumerate() {
                let pe = ExprId(to_u32(ix));
                match *expr {
                    Expr::Paren(inner) | Expr::Ref { operand: inner, .. } if inner == cur => {
                        parent = Some(pe);
                        break;
                    }
                    Expr::Call { args, .. } if self.body.expr_lists.get(args.range()).is_some_and(|es| matches!(es, &[a] if a == cur)) => {
                        let boxed = self.expr_ty(pe).is_ok_and(|t| matches!(self.node(t, e), Ok(PNode::Adt(k, _)) if facts.adt(k).is_some_and(|a| a.is_box)));
                        if !boxed {
                            return false;
                        }
                        parent = Some(pe);
                        break;
                    }
                    _ => {}
                }
            }
            let Some(p) = parent else { return true };
            cur = p;
        }
        // Past the bound: blaze-lower records at most `LetPeel::MOST` layers, so a chain this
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
                match self.body.exprs.get(cur.ix()) {
                    Some(&Expr::Paren(inner)) => cur = inner,
                    _ => break,
                }
            }
            cur
        };
        for expr in self.body.exprs.iter() {
            let Expr::Call { callee, args } = *expr else { continue };
            let Some(es) = self.body.expr_lists.get(args.range()) else { continue };
            let Some(arg_i) = es.iter().position(|&a| unwrap_parens(a) == ce) else { continue };
            let Some(&Expr::Local(pat)) = self.body.exprs.get(unwrap_parens(callee).ix()) else { continue };
            for stmt in self.body.stmts.iter() {
                let Stmt::Let { pat: let_pat, init: Some(init), .. } = *stmt else { continue };
                let matched = match self.body.pats.get(let_pat.ix()) {
                    Some(Pat::Bind { .. }) => let_pat == pat,
                    _ => false,
                };
                if !matched {
                    continue;
                }
                let init = unwrap_parens(init);
                let Some(Expr::Closure { param_tys, .. }) = self.body.exprs.get(init.ix()) else { continue };
                let Some(written) = self.body.opt_types.get(param_tys.range()) else { continue };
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
    fn declared_has_subst_node(&self, root: PTy, heads: &blaze_borrow::Columns<'_>, e: ExprId) -> Result<bool, Refusal> {
        use blaze_borrow::RegionTypes;
        let mut stack: Vec<PTy, A> = Vec::new_in(self.alloc);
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
        heads: &'h blaze_borrow::Columns<'h>,
        e: ExprId,
    ) -> Option<(&'b [Region], &'h [PTy], &'b [Region], PTy, u32)> {
        use blaze_borrow::RegionTypes;
        use blaze_typeck::Def;

        // Whether the closure is the value of the operand `from`: itself, or through
        // parentheses, a block's or an inline const's final expression, an `if`'s branches or a
        // `match`'s arms, each a coercion site the operand's expected type reaches (the
        // Reference, "Type coercions", "Coercion sites": "the final line of a block", "each
        // arm"). std's `thread_local!` writes `LocalKey::new(const { if needs_drop::<T>() {
        // |init| .. } else { |init| .. } })` (library/std/src/sys/thread_local/native/mod.rs).
        // Past the walk's bound: not found, the stricter per-call reading `sig_slots` names.
        let reaches = |from: ExprId| -> bool {
            let mut stack: Vec<ExprId, A> = Vec::new_in(self.alloc);
            stack.push(from);
            let mut steps = 0u32;
            while let Some(cur) = stack.pop() {
                if cur == ce {
                    return true;
                }
                steps += 1;
                if steps > MOST_POSITIONS {
                    return false;
                }
                match self.body.exprs.get(cur.ix()) {
                    Some(&Expr::Paren(inner)) => stack.push(inner),
                    Some(&(Expr::Block { tail: Some(t), .. } | Expr::ConstBlock { tail: Some(t), .. })) => stack.push(t),
                    Some(&Expr::If { then, else_, .. }) => {
                        stack.push(then);
                        if let Some(x) = else_ {
                            stack.push(x);
                        }
                    }
                    Some(&Expr::Match { arms, .. }) => {
                        if let Some(rows) = self.body.arms.get(arms.range()) {
                            for arm in rows {
                                stack.push(arm.body);
                            }
                        }
                    }
                    _ => {}
                }
            }
            false
        };

        let facts: &'b F = self.facts;
        let mut found: Option<(PTy, &'b [Region], u32)> = None;
        for (ix, expr) in self.body.exprs.iter().enumerate() {
            let pe = ExprId(to_u32(ix));
            match *expr {
                Expr::Struct { fields, .. } => {
                    let Some(fs) = self.body.field_inits.get(fields.range()) else { continue };
                    let Some(f) = fs.iter().find(|f| reaches(f.expr)) else { continue };
                    let (adt, variant) = match self.expr_def(pe) {
                        Some(Def::Ctor { adt, variant, .. }) => (adt, variant),
                        Some(Def::Adt(adt)) if self.facts.adt(adt).is_some_and(|a| !a.is_enum) => (adt, 0),
                        _ => continue,
                    };
                    let Some(fi) = self.facts.field(adt, variant, f.name) else { continue };
                    if let Ok(col) = facts.regions().field(adt, variant, fi) {
                        found = Some((col.ty(), col.as_slice(), 0));
                        break;
                    }
                }
                Expr::Call { callee, args } => {
                    let Some(es) = self.body.expr_lists.get(args.range()) else { continue };
                    let Some(arg_i) = es.iter().position(|&a| reaches(a)) else { continue };
                    match self.expr_def(callee) {
                        Some(Def::Ctor { adt, variant, .. }) => {
                            if let Ok(col) = facts.regions().field(adt, variant, to_u32(arg_i)) {
                                found = Some((col.ty(), col.as_slice(), 0));
                                break;
                            }
                        }
                        Some(Def::Fn(item)) => {
                            if let Ok(sig) = facts.sig(item)
                                && let Some(in_slots) = sig.input(to_u32(arg_i))
                                && let Ok(in_ty) = self.sig_declared(sig, to_u32(arg_i), e)
                            {
                                let binder = self.fn_sig_param_binder(sig, to_u32(arg_i), heads);
                                found = Some((in_ty, in_slots, binder));
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                Expr::MethodCall { args, .. } => {
                    let Some(es) = self.body.expr_lists.get(args.range()) else { continue };
                    let Some(arg_i) = es.iter().position(|&a| reaches(a)) else { continue };
                    let param_i = to_u32(arg_i + 1);
                    if let Some(pos) = self.ck.callees.column::<0>().iter().position(|&x| x == pe)
                        && let Some(&item) = self.ck.callees.column::<1>().get(pos)
                        && let Ok(sig) = facts.sig(item)
                        && let Some(in_slots) = sig.input(param_i)
                        && let Ok(in_ty) = self.sig_declared(sig, param_i, e)
                    {
                        let binder = self.fn_sig_param_binder(sig, param_i, heads);
                        found = Some((in_ty, in_slots, binder));
                        break;
                    }
                }
                _ => {}
            }
        }
        let (fn_ty, fn_slots, outer_binder) = found?;
        let Ok(PNode::FnPtr(_, _)) = heads.node(fn_ty) else { return None };
        let Ok(blaze_borrow::Kids::List(fn_kids)) = heads.kids(fn_ty) else { return None };
        let (in_kids, rest_kids) = fn_kids.split_at_checked(n_inputs)?;
        let (&out_kid, tail_kids) = rest_kids.split_first()?;
        if !tail_kids.is_empty() {
            return None;
        }
        let mut in_len = 0usize;
        for &k in in_kids {
            let Ok(c) = heads.count(k) else { return None };
            in_len += c.len();
        }
        let Ok(out_c) = heads.count(out_kid) else { return None };
        if in_len + out_c.len() != fn_slots.len() {
            return None;
        }
        let (in_slots, out_slots) = fn_slots.split_at_checked(in_len)?;
        Some((in_slots, in_kids, out_slots, out_kid, outer_binder))
    }

    /// Resolves the expecting `dyn Fn*(Args) -> Output` trait object type and its region column
    /// for a closure coerced to a trait object (`SigFrom::Object`, e.g. `Box::new(move |data: &[u8]| ...)`
    /// coerced to `Box<dyn for<'a> Fn(&'a [u8]) -> Option<Decoded<'a>>>`) by tracking the exact
    /// structural projection path from the closure up through enclosing aggregates/calls and down
    /// through any mutated generic container back to its declared `HeadRegions`.
    ///
    /// Returns `(input_slots, declared_args_tuple, output_part, dyn_binder)` in the heads' table
    /// when the exact path lands on a matching `PNode::Dynamic` with `Fn*` predicates.
    #[allow(clippy::type_complexity)]
    fn object_expectation<'h>(
        &self,
        ce: ExprId,
        n_inputs: usize,
        heads: &'h blaze_borrow::Columns<'h>,
        e: ExprId,
    ) -> Option<(&'b [Region], PTy, Option<(&'b [Region], Option<PTy>)>, u32)> {
        use blaze_borrow::RegionTypes;
        use blaze_typeck::Def;

        let facts: &'b F = self.facts;
        // 0. Walk up from `ce` through transparent wrappers (`Paren`, `&`, `Cast`, `Def::Ctor`,
        //    or unary smart-pointer `new` whose declared signature maps input `Param(p)` uniquely
        //    into its zero-lifetime ADT return type) to find the coerced `PNode::Dynamic` target
        //    type and its exact outer-to-inner path from `target_expr`.
        let mut cur = ce;
        let mut want_dyn: Option<PTy> = None;
        let mut path: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
        let max_wrap = self.body.exprs.len().saturating_add(1);
        let mut visited_wrap: Vec<ExprId, A> = Vec::new_in(self.alloc);
        for _ in 0..max_wrap {
            if visited_wrap.scan_for(&cur).is_some() {
                break;
            }
            visited_wrap.push(cur);
            if let Ok(adj) = self.adjusted_ty(cur)
                && let Ok(Some(d)) = self.peel_body_dyn_path(adj, &mut path, e)
            {
                want_dyn = Some(d);
                break;
            }
            let mut next = None;
            for (ix, expr) in self.body.exprs.iter().enumerate() {
                let pe = ExprId(to_u32(ix));
                match *expr {
                    Expr::Paren(inner) | Expr::Ref { operand: inner, .. } | Expr::Cast { operand: inner, .. } if inner == cur => {
                        next = Some(pe);
                        break;
                    }
                    Expr::Call { callee, args } => {
                        if let Some(es) = self.body.expr_lists.get(args.range())
                            && es.len() == 1
                            && es[0] == cur
                        {
                            let ok = match self.expr_def(callee) {
                                Some(Def::Ctor { .. }) => true,
                                _ => {
                                    let callee_item = self.callee_of(pe).map(|(k, _)| k).or_else(|| match self.expr_def(callee) {
                                        Some(Def::Fn(k)) => Some(k),
                                        _ => None,
                                    });
                                    callee_item.is_some_and(|item| {
                                        if let Ok(sig) = facts.sig(item)
                                            && let Ok(in_ty) = self.sig_declared(sig, 0, e)
                                            && let Ok(PNode::Param(p)) = self.head_node(in_ty, e)
                                            && let Ok(out_ty) = self.sig_declared(sig, sig.inputs(), e)
                                            && let Ok(PNode::Adt(k, _)) = self.head_node(out_ty, e)
                                            && facts.adt(k).is_some_and(|a| a.is_box || a.lifetimes == 0)
                                        {
                                            let mut psteps: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
                                            self.find_unique_param_path(out_ty, p, heads, &mut psteps, e)
                                        } else {
                                            false
                                        }
                                    })
                                }
                            };
                            if ok {
                                next = Some(pe);
                                break;
                            }
                        }
                    }
                    _ => {}
                }
            }
            let Some(parent) = next else { break };
            cur = parent;
        }
        let want_dyn = want_dyn?;
        let target_expr = cur;

        let mut found: Option<(PTy, &'b [Region], u32)> = None;

        // 1. Walk up from `target_expr` along the exact structural path (`path` is outer-to-inner
        //    from `walk_cur`'s adjusted type when `walk_cur == target_expr`, or `walk_cur`'s type
        //    otherwise, down to `want_dyn`).
        let mut walk_cur = target_expr;
        let max_up = self.body.exprs.len().saturating_add(1);
        let mut visited_up: Vec<ExprId, A> = Vec::new_in(self.alloc);
        for _ in 0..max_up {
            if visited_up.scan_for(&walk_cur).is_some() {
                break;
            }
            visited_up.push(walk_cur);
            if walk_cur != target_expr && !self.forward_expr_adjusts(walk_cur, &mut path, e) {
                break;
            }
            if walk_cur == self.body.root {
                if let Ok(own_sig) = facts.sig(self.body.owner)
                    && let Some(out_slots) = own_sig.output()
                    && let Ok(out_ty) = self.sig_declared(own_sig, own_sig.inputs(), e)
                {
                    let base = self.fn_sig_param_binder(own_sig, own_sig.inputs(), heads);
                    if let Ok(Some(m)) = self.project_head_path(out_ty, out_slots, base, &path, heads, want_dyn, e) {
                        found = Some(m);
                    }
                }
                break;
            }
            let mut next_parent: Option<ExprId> = None;
            let mut stop = false;
            for (ix, expr) in self.body.exprs.iter().enumerate() {
                let pe = ExprId(to_u32(ix));
                match *expr {
                    Expr::Return { value: Some(inner) } if inner == walk_cur => {
                        if let Ok(own_sig) = facts.sig(self.body.owner)
                            && let Some(out_slots) = own_sig.output()
                            && let Ok(out_ty) = self.sig_declared(own_sig, own_sig.inputs(), e)
                        {
                            let base = self.fn_sig_param_binder(own_sig, own_sig.inputs(), heads);
                            if let Ok(Some(m)) = self.project_head_path(out_ty, out_slots, base, &path, heads, want_dyn, e) {
                                found = Some(m);
                            }
                        }
                        stop = true;
                        break;
                    }
                    Expr::Struct { fields, .. } => {
                        let Some(fs) = self.body.field_inits.get(fields.range()) else { continue };
                        let Some(f) = fs.iter().find(|f| f.expr == walk_cur) else { continue };
                        if let Some((adt, variant)) = match self.expr_def(pe) {
                            Some(Def::Ctor { adt, variant, .. }) => Some((adt, variant)),
                            Some(Def::Adt(adt)) if facts.adt(adt).is_some_and(|a| !a.is_enum) => Some((adt, 0)),
                            _ => None,
                        } && let Some(fi) = facts.field(adt, variant, f.name)
                            && let Ok(col) = facts.regions().field(adt, variant, fi)
                        {
                            if let Ok(Some(m)) = self.project_head_path(col.ty(), col.as_slice(), 0, &path, heads, want_dyn, e) {
                                found = Some(m);
                                stop = true;
                            } else if let Some((param_p, rem_start)) = self.match_head_path_to_param(col.ty(), &path, heads, e) {
                                Self::replace_path_prefix(&mut path, &[DynPathStep::AdtArg(param_p)], rem_start);
                                next_parent = Some(pe);
                            } else {
                                stop = true;
                            }
                        } else {
                            stop = true;
                        }
                        break;
                    }
                    Expr::Call { callee, args } => {
                        let Some(es) = self.body.expr_lists.get(args.range()) else { continue };
                        let Some(arg_i) = es.iter().position(|&a| a == walk_cur) else { continue };
                        if let Some(Def::Ctor { adt, variant, .. }) = self.expr_def(callee) {
                            if let Ok(col) = facts.regions().field(adt, variant, to_u32(arg_i)) {
                                if let Ok(Some(m)) = self.project_head_path(col.ty(), col.as_slice(), 0, &path, heads, want_dyn, e) {
                                    found = Some(m);
                                    stop = true;
                                } else if let Some((param_p, rem_start)) = self.match_head_path_to_param(col.ty(), &path, heads, e) {
                                    Self::replace_path_prefix(&mut path, &[DynPathStep::AdtArg(param_p)], rem_start);
                                    next_parent = Some(pe);
                                } else {
                                    stop = true;
                                }
                            } else {
                                stop = true;
                            }
                            break;
                        }
                        let callee_item = self.callee_of(pe).map(|(k, _)| k).or_else(|| match self.expr_def(callee) {
                            Some(Def::Fn(k)) => Some(k),
                            _ => None,
                        });
                        if let Some(item) = callee_item
                            && let Ok(sig) = facts.sig(item)
                            && let Some(in_slots) = sig.input(to_u32(arg_i))
                            && let Ok(in_ty) = self.sig_declared(sig, to_u32(arg_i), e)
                        {
                            let base = self.fn_sig_param_binder(sig, to_u32(arg_i), heads);
                            if let Ok(Some(m)) = self.project_head_path(in_ty, in_slots, base, &path, heads, want_dyn, e) {
                                found = Some(m);
                                stop = true;
                                break;
                            }
                            if let Some((param_p, rem_start)) = self.match_head_path_to_param(in_ty, &path, heads, e) {
                                // Only trace a sibling argument whose declared parameter type carries
                                // this exact `param_p` at a unique structural path (e.g. `Vec::push(&mut v, x)`).
                                let mut arg_match: Option<(PTy, &'b [Region], u32)> = None;
                                let mut ambiguous = false;
                                let mut prefix: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
                                for (j, &other) in es.iter().enumerate() {
                                    if j == arg_i {
                                        continue;
                                    }
                                    let Ok(other_ty) = self.sig_declared(sig, to_u32(j), e) else { continue };
                                    if !self.find_unique_param_path(other_ty, param_p, heads, &mut prefix, e) {
                                        continue;
                                    }
                                    let mut sib_path: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
                                    sib_path.extend_from_slice(&prefix);
                                    if let Some(tail) = path.get(rem_start..) {
                                        sib_path.extend_from_slice(tail);
                                    }
                                    if let Ok(Some(m)) = self.trace_dyn_path(other, sib_path, None, heads, want_dyn, e) {
                                        match arg_match {
                                            None => arg_match = Some(m),
                                            Some((_, prev_s, prev_b)) if prev_b == m.2 && prev_s == m.1 => {}
                                            Some(_) => {
                                                ambiguous = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                                if ambiguous {
                                    stop = true;
                                    break;
                                }
                                if let Some(m) = arg_match {
                                    found = Some(m);
                                    stop = true;
                                    break;
                                }
                                if let Ok(out_ty) = self.sig_declared(sig, sig.inputs(), e)
                                    && self.find_unique_param_path(out_ty, param_p, heads, &mut prefix, e)
                                {
                                    Self::replace_path_prefix(&mut path, &prefix, rem_start);
                                    next_parent = Some(pe);
                                    break;
                                }
                            }
                        }
                        stop = true;
                        break;
                    }
                    Expr::MethodCall { receiver, args, .. } => {
                        let Some(es) = self.body.expr_lists.get(args.range()) else { continue };
                        let Some(arg_i) = es.iter().position(|&a| a == walk_cur) else { continue };
                        let param_i = to_u32(arg_i + 1);
                        if let Some((item, _)) = self.callee_of(pe)
                            && let Ok(sig) = facts.sig(item)
                            && let Some(in_slots) = sig.input(param_i)
                            && let Ok(in_ty) = self.sig_declared(sig, param_i, e)
                        {
                            let base = self.fn_sig_param_binder(sig, param_i, heads);
                            if let Ok(Some(m)) = self.project_head_path(in_ty, in_slots, base, &path, heads, want_dyn, e) {
                                found = Some(m);
                                stop = true;
                                break;
                            }
                            if let Some((param_p, rem_start)) = self.match_head_path_to_param(in_ty, &path, heads, e) {
                                // Scan both the receiver (param 0) and every explicit sibling
                                // argument (params 1..=es.len()) whose declared parameter type
                                // carries this exact `param_p` at a unique structural path.
                                let mut arg_match: Option<(PTy, &'b [Region], u32)> = None;
                                let mut ambiguous = false;
                                let mut prefix: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
                                for cand_idx in 0..=es.len() {
                                    let (other, other_param) = if cand_idx == 0 {
                                        (receiver, 0u32)
                                    } else {
                                        let j = cand_idx - 1;
                                        if j == arg_i {
                                            continue;
                                        }
                                        let Some(&oe) = es.get(j) else { continue };
                                        (oe, to_u32(cand_idx))
                                    };
                                    let Ok(other_ty) = self.sig_declared(sig, other_param, e) else { continue };
                                    if !self.find_unique_param_path(other_ty, param_p, heads, &mut prefix, e) {
                                        continue;
                                    }
                                    let mut sib_path: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
                                    sib_path.extend_from_slice(&prefix);
                                    if let Some(tail) = path.get(rem_start..) {
                                        sib_path.extend_from_slice(tail);
                                    }
                                    if let Ok(Some(m)) = self.trace_dyn_path(other, sib_path, None, heads, want_dyn, e) {
                                        match arg_match {
                                            None => arg_match = Some(m),
                                            Some((_, prev_s, prev_b)) if prev_b == m.2 && prev_s == m.1 => {}
                                            Some(_) => {
                                                ambiguous = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                                if ambiguous {
                                    stop = true;
                                    break;
                                }
                                if let Some(m) = arg_match {
                                    found = Some(m);
                                    stop = true;
                                    break;
                                }
                                if let Ok(out_ty) = self.sig_declared(sig, sig.inputs(), e)
                                    && self.find_unique_param_path(out_ty, param_p, heads, &mut prefix, e)
                                {
                                    Self::replace_path_prefix(&mut path, &prefix, rem_start);
                                    next_parent = Some(pe);
                                    break;
                                }
                            }
                        }
                        stop = true;
                        break;
                    }
                    Expr::Assign { lhs, rhs } if rhs == walk_cur => {
                        let mut lhs_path: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
                        lhs_path.extend_from_slice(&path);
                        if let Ok(Some(m)) = self.trace_dyn_path(lhs, lhs_path, Some(pe), heads, want_dyn, e) {
                            found = Some(m);
                        }
                        stop = true;
                        break;
                    }
                    Expr::Tuple { elems } => {
                        if let Some(es) = self.body.expr_lists.get(elems.range())
                            && let Some(ti) = es.iter().position(|&x| x == walk_cur)
                        {
                            Self::prepend_path_step(&mut path, DynPathStep::TupleElem(to_u32(ti)));
                            next_parent = Some(pe);
                            break;
                        }
                    }
                    Expr::Array { elems } => {
                        if self.body.expr_lists.get(elems.range()).is_some_and(|es| es.contains(&walk_cur)) {
                            Self::prepend_path_step(&mut path, DynPathStep::ArrayElem);
                            next_parent = Some(pe);
                            break;
                        }
                    }
                    Expr::Repeat { elem, .. } if elem == walk_cur => {
                        Self::prepend_path_step(&mut path, DynPathStep::ArrayElem);
                        next_parent = Some(pe);
                        break;
                    }
                    Expr::Ref { operand: inner, .. } if inner == walk_cur => {
                        Self::prepend_path_step(&mut path, DynPathStep::RefInner);
                        next_parent = Some(pe);
                        break;
                    }
                    Expr::Paren(inner)
                    | Expr::Block { tail: Some(inner), .. }
                    | Expr::ConstBlock { tail: Some(inner), .. }
                        if inner == walk_cur =>
                    {
                        next_parent = Some(pe);
                        break;
                    }
                    Expr::Break { value: Some(inner), target } if inner == walk_cur => {
                        next_parent = Some(target);
                        break;
                    }
                    Expr::If { then, else_, .. } if then == walk_cur || else_ == Some(walk_cur) => {
                        next_parent = Some(pe);
                        break;
                    }
                    Expr::Match { arms, .. } => {
                        if self.body.arms.get(arms.range()).is_some_and(|al| al.iter().any(|arm| arm.body == walk_cur)) {
                            next_parent = Some(pe);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if stop {
                break;
            }
            let Some(parent) = next_parent else { break };
            walk_cur = parent;
        }

        let (dyn_ty, dyn_slots, dyn_binder) = found?;
        let Ok(PNode::Dynamic(preds)) = heads.node(dyn_ty) else { return None };
        let Some(mut rest) = dyn_slots.get(1..) else { return None };
        let out_name = blaze_typeck::Name::of("Output");
        let mut args_match: Option<(PTy, &'b [Region])> = None;
        let mut out_match: Option<(&'b [Region], Option<PTy>)> = None;
        for &bound in self.head_list(preds, e).ok()? {
            let Ok(bc) = heads.count(bound) else { return None };
            let Some((bslots, after)) = rest.split_at_checked(bc.len()) else { return None };
            rest = after;
            match heads.node(bound) {
                Ok(PNode::ExTrait(tr, _)) if facts.is_fn_trait(tr) => {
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
                }
                Ok(PNode::ExProj { trait_: tr, name, term, .. }) if facts.is_fn_trait(tr) && name == out_name => {
                    let Ok(tc) = heads.count(term) else { return None };
                    let tn = tc.len();
                    let Some(oslots) = bslots.get(bslots.len().saturating_sub(tn)..) else { return None };
                    if oslots.len() != tn {
                        return None;
                    }
                    out_match = Some((oslots, Some(term)));
                }
                _ => {}
            }
        }
        if !rest.is_empty() {
            return None;
        }
        let (args_tup, args_slots) = args_match?;
        Some((args_slots, args_tup, out_match, dyn_binder))
    }

    fn prepend_path_step(path: &mut Vec<DynPathStep, A>, step: DynPathStep) {
        let mut next: Vec<DynPathStep, A> = Vec::with_capacity_in(path.len() + 1, *path.allocator());
        next.push(step);
        next.extend_from_slice(path);
        *path = next;
    }

    fn replace_path_prefix(path: &mut Vec<DynPathStep, A>, prefix: &[DynPathStep], rem_start: usize) {
        let tail = path.get(rem_start..).unwrap_or(&[]);
        let mut next: Vec<DynPathStep, A> = Vec::with_capacity_in(prefix.len() + tail.len(), *path.allocator());
        next.extend_from_slice(prefix);
        next.extend_from_slice(tail);
        *path = next;
    }

    /// Peels `&`/`&mut` and zero-lifetime smart-pointer wrappers (`Box`, `Arc`, `Rc`) off `t` to
    /// find `PNode::Dynamic`, recording the outer-to-inner [`DynPathStep`]s into `out`. Bounded
    /// by visited `PTy` cycle detection and [`MOST_POSITIONS`] (refusing with [`Form::Bound`] if
    /// exceeded, never silently truncating at a small fixed cap).
    fn peel_body_dyn_path(&self, mut t: PTy, out: &mut Vec<DynPathStep, A>, e: ExprId) -> Result<Option<PTy>, Refusal> {
        let facts: &'b F = self.facts;
        out.clear();
        let mut visited: Vec<PTy, A> = Vec::new_in(self.alloc);
        let mut steps = 0u32;
        loop {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            if visited.scan_for(&t).is_some() {
                return Ok(None);
            }
            visited.push(t);
            match self.node(t, e)? {
                PNode::Ref(_, inner) => {
                    out.push(DynPathStep::RefInner);
                    t = inner;
                }
                PNode::Adt(k, l) if facts.adt(k).is_some_and(|a| a.lifetimes == 0) => {
                    let list = self.list(l, e)?;
                    let Some(&inner) = list.first() else { return Ok(None) };
                    if list.len() > 2 {
                        return Ok(None);
                    }
                    out.push(DynPathStep::AdtArg(0));
                    t = inner;
                }
                PNode::Dynamic(_) => return Ok(Some(t)),
                _ => return Ok(None),
            }
        }
    }

    /// Applies `expr`'s adjustments forward (from unadjusted `expr_ty(expr)` to `adjusted_ty(expr)`)
    /// onto an outer-to-inner `path` starting at `expr_ty(expr)`.
    fn forward_expr_adjusts(&self, expr: ExprId, path: &mut Vec<DynPathStep, A>, e: ExprId) -> bool {
        use blaze_typeck::AdjustKind;
        let (lo, hi) = self.adjust_rows(expr);
        if lo == hi {
            return true;
        }
        let Ok(mut cur_ty) = self.expr_ty(expr) else { return false };
        for idx in lo..hi {
            let (Some(&kind), Some(&after_ty)) = (self.ck.adjusts.column::<1>().get(idx), self.ck.adjusts.column::<2>().get(idx)) else {
                return false;
            };
            match kind {
                AdjustKind::Borrow { raw: false, .. } => Self::prepend_path_step(path, DynPathStep::RefInner),
                AdjustKind::Borrow { raw: true, .. } => Self::prepend_path_step(path, DynPathStep::PtrInner),
                AdjustKind::Deref { overloaded: None } => match self.node(cur_ty, e) {
                    Ok(PNode::Ref(..)) if path.first() == Some(&DynPathStep::RefInner) => {
                        Self::replace_path_prefix(path, &[], 1);
                    }
                    Ok(PNode::Ptr(..)) if path.first() == Some(&DynPathStep::PtrInner) => {
                        Self::replace_path_prefix(path, &[], 1);
                    }
                    Ok(PNode::Adt(k, _)) if self.facts.adt(k).is_some_and(|a| a.is_box) && path.first() == Some(&DynPathStep::AdtArg(0)) => {
                        Self::replace_path_prefix(path, &[], 1);
                    }
                    _ => return false,
                },
                AdjustKind::MutToConstPointer => {}
                AdjustKind::Unsize => {
                    if let (Ok(PNode::Ref(_, bi)), Ok(PNode::Ref(_, ai))) = (self.node(cur_ty, e), self.node(after_ty, e))
                        && matches!(self.node(bi, e), Ok(PNode::Array(..)))
                        && matches!(self.node(ai, e), Ok(PNode::Slice(_)))
                        && path.first() == Some(&DynPathStep::RefInner)
                        && path.get(1) == Some(&DynPathStep::ArrayElem)
                        && let Some(slot) = path.get_mut(1)
                    {
                        *slot = DynPathStep::SliceElem;
                    } else {
                        return false;
                    }
                }
                _ => return false,
            }
            cur_ty = after_ty;
        }
        true
    }

    /// Reverses `expr`'s adjustments (from `adjusted_ty(expr)` back to unadjusted `expr_ty(expr)`)
    /// on an outer-to-inner `path`.
    fn reverse_expr_adjusts(&self, expr: ExprId, path: &mut Vec<DynPathStep, A>, heads: &blaze_borrow::Columns<'_>, e: ExprId) -> bool {
        use blaze_typeck::AdjustKind;
        let (lo, hi) = self.adjust_rows(expr);
        if lo == hi {
            return true;
        }
        let Ok(unadj_ty) = self.expr_ty(expr) else { return false };
        for idx in (lo..hi).rev() {
            let (Some(&kind), Some(&after_ty)) = (self.ck.adjusts.column::<1>().get(idx), self.ck.adjusts.column::<2>().get(idx)) else {
                return false;
            };
            let before_ty = if idx == lo {
                unadj_ty
            } else {
                let Some(&prev) = self.ck.adjusts.column::<2>().get(idx - 1) else { return false };
                prev
            };
            match kind {
                AdjustKind::Borrow { raw: false, .. } => {
                    if path.first() != Some(&DynPathStep::RefInner) {
                        return false;
                    }
                    Self::replace_path_prefix(path, &[], 1);
                }
                AdjustKind::Borrow { raw: true, .. } => {
                    if path.first() != Some(&DynPathStep::PtrInner) {
                        return false;
                    }
                    Self::replace_path_prefix(path, &[], 1);
                }
                AdjustKind::Deref { overloaded: None } => match self.node(before_ty, e) {
                    Ok(PNode::Ref(..)) => Self::prepend_path_step(path, DynPathStep::RefInner),
                    Ok(PNode::Ptr(..)) => Self::prepend_path_step(path, DynPathStep::PtrInner),
                    Ok(PNode::Adt(k, _)) if self.facts.adt(k).is_some_and(|a| a.is_box) => {
                        Self::prepend_path_step(path, DynPathStep::AdtArg(0));
                    }
                    _ => return false,
                },
                AdjustKind::Deref { overloaded: Some(_) } => {
                    if !self.reverse_overloaded_deref(before_ty, path, heads, e) {
                        return false;
                    }
                }
                AdjustKind::MutToConstPointer => {}
                AdjustKind::Unsize => {
                    if let (Ok(PNode::Ref(_, bi)), Ok(PNode::Ref(_, ai))) = (self.node(before_ty, e), self.node(after_ty, e))
                        && matches!(self.node(bi, e), Ok(PNode::Array(..)))
                        && matches!(self.node(ai, e), Ok(PNode::Slice(_)))
                        && path.first() == Some(&DynPathStep::RefInner)
                        && path.get(1) == Some(&DynPathStep::SliceElem)
                        && let Some(slot) = path.get_mut(1)
                    {
                        *slot = DynPathStep::ArrayElem;
                    } else {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }

    /// Reverses an overloaded `Deref` step (`Adt` -> `<Adt as Deref>::Target`) on `path` using the
    /// ADT's filed `Deref` impl header and `Target` associated type.
    fn reverse_overloaded_deref(
        &self,
        adt_ty: PTy,
        path: &mut Vec<DynPathStep, A>,
        heads: &blaze_borrow::Columns<'_>,
        e: ExprId,
    ) -> bool {
        let Ok(PNode::Adt(k, _)) = self.node(adt_ty, e) else { return false };
        let Some(imp) = self.facts.deref_impl(k) else { return false };
        let Ok((self_col, _)) = self.facts.regions().impl_header(imp) else { return false };
        let Ok(target_col) = self.facts.regions().impl_assoc(imp, blaze_typeck::Name::of("Target")) else { return false };
        let Some((param_p, rem_start)) = self.match_head_path_to_param(target_col.ty(), path, heads, e) else {
            return false;
        };
        let mut prefix: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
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
    #[allow(clippy::type_complexity)]
    fn trace_pat_bind(
        &self,
        root_pat: PatId,
        target: PatId,
        path: &mut Vec<DynPathStep, A>,
        heads: &blaze_borrow::Columns<'_>,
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
        let mut cur_steps: Vec<PatStep, A> = Vec::new_in(self.alloc);
        let mut found_steps: Option<Vec<PatStep, A>> = None;
        let mut stack: Vec<Work, A> = Vec::new_in(self.alloc);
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
                        let mut snap: Vec<PatStep, A> = Vec::with_capacity_in(cur_steps.len().saturating_add(1), self.alloc);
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
                            if let Some(es) = self.body.pat_lists.get(elems.range()) {
                                for (j, &sp) in es.iter().enumerate().rev() {
                                    stack.push(Work::Enter(sp, Some(PatStep::Tuple(to_u32(j)))));
                                }
                            }
                        }
                        Pat::Slice { elems, .. } => {
                            if let Some(es) = self.body.pat_lists.get(elems.range()) {
                                for &sp in es.iter().rev() {
                                    stack.push(Work::Enter(sp, Some(PatStep::Slice(pid))));
                                }
                            }
                        }
                        Pat::TupleStruct { elems, rest, .. } => {
                            if let Some(es) = self.body.pat_lists.get(elems.range())
                                && let Ok((adt, variant)) = self.variant_of(pid)
                                && let Some(n) = self.facts.field_count(adt, variant)
                            {
                                for (j, &sp) in es.iter().enumerate().rev() {
                                    let fi = crate::field_index(j, es.len(), to_usize(n), rest);
                                    stack.push(Work::Enter(sp, Some(PatStep::AdtField { pat: pid, adt, variant, field: fi })));
                                }
                            }
                        }
                        Pat::Struct { fields, .. } => {
                            if let Some(fs) = self.body.field_pats.get(fields.range())
                                && let Ok((adt, variant)) = self.variant_of(pid)
                            {
                                for f in fs.iter().rev() {
                                    if let Some(fi) = self.facts.field(adt, variant, f.name) {
                                        stack.push(Work::Enter(f.pat, Some(PatStep::AdtField { pat: pid, adt, variant, field: fi })));
                                    }
                                }
                            }
                        }
                        // Refuse `Pat::Or` so different variants/fields are never conflated.
                        _ => {}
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
                            || self.ck.local_ty.get(bp.ix()).is_some_and(|lt| self.ck.pat_ty.get(bp.ix()).is_some_and(|pt| lt != pt));
                        if by_ref {
                            if path.first() != Some(&DynPathStep::RefInner) {
                                return Ok(None);
                            }
                            Self::replace_path_prefix(path, &[], 1);
                        }
                    }
                }
                PatStep::Ref => Self::prepend_path_step(path, DynPathStep::RefInner),
                PatStep::Tuple(j) => Self::prepend_path_step(path, DynPathStep::TupleElem(j)),
                PatStep::Slice(sp) => {
                    let Some(&mut_ty) = self.ck.pat_ty.get(sp.ix()) else { return Ok(None) };
                    let mut bt = mut_ty;
                    let mut derefs: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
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
                            _ => return Ok(None),
                        }
                    }
                    let Some(es) = elem_step else { return Ok(None) };
                    Self::prepend_path_step(path, es);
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
                        let mut derefs: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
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
                                _ => return Ok(None),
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
        let mut stack: Vec<ExprId, A> = Vec::new_in(self.alloc);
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
                    if let Some(es) = self.body.expr_lists.get(elems.range()) {
                        stack.extend_from_slice(es);
                    }
                }
                Expr::Call { args, .. } => {
                    if let Some(es) = self.body.expr_lists.get(args.range()) {
                        stack.extend_from_slice(es);
                    }
                }
                Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                    if let Some(fs) = self.body.field_inits.get(fields.range()) {
                        for f in fs {
                            stack.push(f.expr);
                        }
                    }
                    if let blaze_typeck::StructBase::Expr(b) = base {
                        stack.push(b);
                    }
                }
                _ => {}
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
        use blaze_typeck::{AdjustKind, Stmt};
        let mut stack: Vec<ExprId, A> = Vec::new_in(self.alloc);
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
                if self.ck.adjusts.column::<1>().get(lo..hi).is_some_and(|ks| {
                    ks.iter()
                        .any(|k| matches!(k, AdjustKind::Borrow { mutbl: Mutbl::Mut, .. } | AdjustKind::Deref { overloaded: Some(Mutbl::Mut) }))
                }) && self.assign_lhs_writes_local(cur, target)
                {
                    return true;
                }
            }
            let Some(&ex) = self.body.exprs.get(cur.ix()) else { continue };
            match ex {
                Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } => {
                    if skip_assign != Some(cur) && self.assign_lhs_writes_local(lhs, target) {
                        return true;
                    }
                    stack.push(lhs);
                    stack.push(rhs);
                }
                Expr::Ref { mutbl: Mutbl::Mut, operand } => {
                    if self.assign_lhs_writes_local(operand, target) && !self.mut_ref_expr_is_read_only(cur) {
                        return true;
                    }
                    stack.push(operand);
                }
                Expr::RawRef { mutbl: Mutbl::Mut, operand } => {
                    if self.assign_lhs_writes_local(operand, target) {
                        return true;
                    }
                    stack.push(operand);
                }
                Expr::Paren(i)
                | Expr::Field { base: i, .. }
                | Expr::TupleField { base: i, .. }
                | Expr::Unary { operand: i, .. }
                | Expr::Cast { operand: i, .. }
                | Expr::Ref { operand: i, .. }
                | Expr::RawRef { operand: i, .. }
                | Expr::Loop { body: i }
                | Expr::Await(i)
                | Expr::Do(i)
                | Expr::Defer(i)
                | Expr::Let { init: i, .. } => stack.push(i),
                Expr::Closure { body: i, .. } | Expr::AsyncBlock { body: i, .. } => {
                    if self.deferred_body_may_execute(cur) {
                        stack.push(i);
                    }
                }
                Expr::Return { value: Some(i) } | Expr::Break { value: Some(i), .. } | Expr::Become { value: i } => {
                    stack.push(i);
                }
                Expr::Binary { lhs, rhs, .. } | Expr::Index { base: lhs, index: rhs } => {
                    stack.push(lhs);
                    stack.push(rhs);
                }
                Expr::Repeat { elem, count, .. } => {
                    stack.push(elem);
                    if let Some(c) = count {
                        stack.push(c);
                    }
                }
                Expr::Tuple { elems } | Expr::Array { elems } => {
                    if let Some(es) = self.body.expr_lists.get(elems.range()) {
                        stack.extend_from_slice(es);
                    }
                }
                Expr::Call { callee, args } => {
                    stack.push(callee);
                    if let Some(es) = self.body.expr_lists.get(args.range()) {
                        stack.extend_from_slice(es);
                    }
                }
                Expr::MethodCall { receiver, args, .. } => {
                    stack.push(receiver);
                    if let Some(es) = self.body.expr_lists.get(args.range()) {
                        stack.extend_from_slice(es);
                    }
                }
                Expr::FormatArgs { args, .. } => {
                    if let Some(es) = self.body.expr_lists.get(args.range()) {
                        stack.extend_from_slice(es);
                    }
                }
                Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                    if let Some(fs) = self.body.field_inits.get(fields.range()) {
                        for f in fs {
                            stack.push(f.expr);
                        }
                    }
                    if let blaze_typeck::StructBase::Expr(b) = base {
                        stack.push(b);
                    }
                }
                Expr::If { cond, then, else_ } => {
                    stack.push(cond);
                    stack.push(then);
                    if let Some(el) = else_ {
                        stack.push(el);
                    }
                }
                Expr::Match { scrutinee, arms } => {
                    stack.push(scrutinee);
                    if let Some(as_) = self.body.arms.get(arms.range()) {
                        for arm in as_ {
                            if let Some(g) = arm.guard {
                                stack.push(g);
                            }
                            stack.push(arm.body);
                        }
                    }
                }
                Expr::Block { stmts, tail, .. } => {
                    if let Some(ss) = self.body.stmt_lists.get(stmts.range()) {
                        for &s in ss {
                            if let Some(st) = self.body.stmts.get(s.ix()) {
                                match *st {
                                    Stmt::Let { init, else_, .. } => {
                                        if let Some(i) = init {
                                            stack.push(i);
                                        }
                                        if let Some(el) = else_ {
                                            stack.push(el);
                                        }
                                    }
                                    Stmt::Expr { expr, .. } => stack.push(expr),
                                    Stmt::Item => {}
                                }
                            }
                        }
                    }
                    if let Some(t) = tail {
                        stack.push(t);
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// Whether an expression `expr` of type `&mut T` is used strictly in a read-only position
    /// (either an immutable `&self` method call, a shared reborrow `&*expr` / `&expr`, or a
    /// discarded statement/`let _ = expr`).
    fn mut_ref_use_is_read_only(&self, expr: ExprId) -> bool {
        use blaze_typeck::{AdjustKind, Pat, Stmt, UnOp};
        let mut top = expr;
        let max_steps = self.body.exprs.len().saturating_add(1);
        for _ in 0..max_steps {
            let Some(p) = self.direct_expr_parent(top) else { return false };
            if matches!(self.body.exprs.get(p.ix()), Some(&Expr::Paren(_))) {
                top = p;
            } else {
                break;
            }
        }
        let Some(parent) = self.direct_expr_parent(top) else {
            return false;
        };
        let Some(&pex) = self.body.exprs.get(parent.ix()) else {
            return false;
        };
        match pex {
            Expr::MethodCall { receiver, .. } if receiver == top => {
                let (lo, hi) = self.adjust_rows(top);
                self.ck.adjusts.column::<1>().get(lo..hi).is_some_and(|ks| {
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
            Expr::Block { stmts, tail, .. } if tail != Some(top) => {
                let Some(ss) = self.body.stmt_lists.get(stmts.range()) else { return false };
                ss.iter().any(|&s| {
                    self.body.stmts.get(s.ix()).is_some_and(|st| match *st {
                        Stmt::Expr { expr: e, .. } => e == top,
                        Stmt::Let { pat, init: Some(i), else_: None, .. } if i == top => {
                            matches!(self.body.pats.get(pat.ix()), Some(Pat::Wild))
                        }
                        _ => false,
                    })
                })
            }
            _ => false,
        }
    }

    /// Whether an `Expr::Ref { mutbl: Mutbl::Mut, .. }` expression `ref_expr` never mutates or
    /// escapes: either used directly in a read-only position (e.g. `(&mut r).len()`), or bound to
    /// a simple `let p = &mut r;` local whose every use in the body is read-only (e.g.
    /// `{ let p = &mut r; let _ = p.len(); }`).
    fn mut_ref_expr_is_read_only(&self, ref_expr: ExprId) -> bool {
        use blaze_typeck::{Pat, Stmt};
        let (lo, hi) = self.adjust_rows(ref_expr);
        if self.ck.adjusts.column::<1>().get(lo..hi).is_some_and(|ks| {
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
        let mut top = ref_expr;
        let max_steps = self.body.exprs.len().saturating_add(1);
        for _ in 0..max_steps {
            let Some(p) = self.direct_expr_parent(top) else { return false };
            if matches!(self.body.exprs.get(p.ix()), Some(&Expr::Paren(_))) {
                top = p;
            } else {
                break;
            }
        }
        let Some(parent) = self.direct_expr_parent(top) else {
            return false;
        };
        let Some(&Expr::Block { stmts, tail, .. }) = self.body.exprs.get(parent.ix()) else {
            return false;
        };
        if tail == Some(top) {
            return false;
        }
        let Some(ss) = self.body.stmt_lists.get(stmts.range()) else {
            return false;
        };
        let mut bound_pat: Option<PatId> = None;
        for &s in ss {
            if let Some(&Stmt::Let { pat, init: Some(i), else_: None, .. }) = self.body.stmts.get(s.ix())
                && i == top
            {
                if matches!(self.body.pats.get(pat.ix()), Some(Pat::Bind { .. })) {
                    bound_pat = Some(pat);
                }
                break;
            }
        }
        let Some(alias_pat) = bound_pat else {
            return false;
        };
        for (ix, ex) in self.body.exprs.iter().enumerate() {
            if matches!(*ex, Expr::Local(q) if q == alias_pat) {
                let use_e = ExprId(to_u32(ix));
                if !self.mut_ref_use_is_read_only(use_e) {
                    return false;
                }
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
            match self.body.exprs.get(cal.ix()) {
                Some(&Expr::Paren(inner)) => cal = inner,
                _ => break,
            }
        }
        let Some(item) = self.callee_of(call_expr).map(|(k, _)| k).or_else(|| match self.expr_def(cal) {
            Some(blaze_typeck::Def::Fn(k)) => Some(k),
            _ => None,
        }) else {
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
        if !matches!(heads.node(out), Ok(PNode::Tuple(el)) if heads.list(el).is_ok_and(|es| es.is_empty())) {
            return false;
        }
        if !self.facts.regions().clauses(item).is_ok_and(|cls| {
            cls.iter().all(|cv| {
                cv.outlives.is_none()
                    && matches!(heads.node(cv.col.ty()), Ok(PNode::ExTrait(tr, _)) if self.facts.trait_relates_nothing(tr))
            })
        }) {
            return false;
        }
        self.facts.regions().outlives(item).is_ok_and(|o| o.is_empty())
    }

    /// Whether a use `use_e` of a deferred closure or async-block value is strictly discarded or
    /// passed directly to a parametric sink like `core::mem::drop`, so it can never invoke or
    /// poll the deferred body.
    fn deferred_use_never_executes(&self, use_e: ExprId) -> bool {
        use blaze_typeck::{Pat, Stmt};
        let mut top = use_e;
        let max_steps = self.body.exprs.len().saturating_add(1);
        for _ in 0..max_steps {
            let Some(p) = self.direct_expr_parent(top) else { return false };
            if matches!(self.body.exprs.get(p.ix()), Some(&Expr::Paren(_))) {
                top = p;
            } else {
                break;
            }
        }
        let Some(parent) = self.direct_expr_parent(top) else {
            return false;
        };
        let Some(&pex) = self.body.exprs.get(parent.ix()) else {
            return false;
        };
        match pex {
            Expr::Block { stmts, tail, .. } if tail != Some(top) => {
                let Some(ss) = self.body.stmt_lists.get(stmts.range()) else { return false };
                ss.iter().any(|&s| {
                    self.body.stmts.get(s.ix()).is_some_and(|st| match *st {
                        Stmt::Expr { expr: e, .. } => e == top,
                        Stmt::Let { pat, init: Some(i), else_: None, .. } if i == top => {
                            matches!(self.body.pats.get(pat.ix()), Some(Pat::Wild))
                        }
                        _ => false,
                    })
                })
            }
            Expr::Call { callee, args } if self.body.expr_lists.get(args.range()) == Some(&[top]) => {
                self.call_is_parametric_sink(parent, callee, use_e, top)
            }
            _ => false,
        }
    }

    /// If `expr` (possibly parenthesized, with no adjustments on any step) is the direct
    /// initializer of a simple `let alias = expr;` binding in an enclosing block, returns `alias`.
    fn deferred_expr_bound_local(&self, expr: ExprId) -> Option<PatId> {
        use blaze_typeck::{Pat, Stmt};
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
        let &Expr::Block { stmts, tail, .. } = self.body.exprs.get(parent.ix())? else {
            return None;
        };
        if tail == Some(top) {
            return None;
        }
        let ss = self.body.stmt_lists.get(stmts.range())?;
        for &s in ss {
            if let Some(&Stmt::Let { pat, init: Some(i), else_: None, .. }) = self.body.stmts.get(s.ix())
                && i == top
            {
                return matches!(self.body.pats.get(pat.ix()), Some(Pat::Bind { .. })).then_some(pat);
            }
        }
        None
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
        let mut worklist: Vec<PatId, A> = Vec::new_in(self.alloc);
        let mut visited: Vec<PatId, A> = Vec::new_in(self.alloc);
        worklist.push(first_pat);
        visited.push(first_pat);
        let max_locals = self.body.pats.len().saturating_add(1);
        let mut steps = 0usize;
        while let Some(alias_pat) = worklist.pop() {
            steps += 1;
            if steps > max_locals {
                return true;
            }
            for (ix, ex) in self.body.exprs.iter().enumerate() {
                if matches!(*ex, Expr::Local(q) if q == alias_pat) {
                    let use_e = ExprId(to_u32(ix));
                    if self.deferred_use_never_executes(use_e) {
                        continue;
                    }
                    if let Some(next_pat) = self.deferred_expr_bound_local(use_e) {
                        if visited.scan_for(&next_pat).is_none() {
                            visited.push(next_pat);
                            worklist.push(next_pat);
                        }
                        continue;
                    }
                    return true;
                }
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
                init.is_some_and(|i| self.expr_subtree_writes_local(i, target, skip_assign, skip_use))
                    || else_.is_some_and(|el| self.expr_subtree_writes_local(el, target, skip_assign, skip_use))
            }
            Stmt::Expr { expr, .. } => self.expr_subtree_writes_local(expr, target, skip_assign, skip_use),
            Stmt::Item => false,
        }
    }

    /// Finds the direct parent `ExprId` of `child` in `self.body.exprs`, if any.
    fn direct_expr_parent(&self, child: ExprId) -> Option<ExprId> {
        use blaze_typeck::Stmt;
        for (ix, ex) in self.body.exprs.iter().enumerate() {
            let pe = ExprId(to_u32(ix));
            let has = match *ex {
                Expr::Paren(i)
                | Expr::Field { base: i, .. }
                | Expr::TupleField { base: i, .. }
                | Expr::Unary { operand: i, .. }
                | Expr::Cast { operand: i, .. }
                | Expr::Ref { operand: i, .. }
                | Expr::RawRef { operand: i, .. }
                | Expr::Loop { body: i }
                | Expr::Await(i)
                | Expr::Do(i)
                | Expr::Defer(i)
                | Expr::Let { init: i, .. }
                | Expr::Closure { body: i, .. }
                | Expr::AsyncBlock { body: i, .. }
                | Expr::Become { value: i } => i == child,
                Expr::Return { value } | Expr::Break { value, .. } => value == Some(child),
                Expr::Binary { lhs, rhs, .. }
                | Expr::Assign { lhs, rhs }
                | Expr::AssignOp { lhs, rhs, .. }
                | Expr::Index { base: lhs, index: rhs } => lhs == child || rhs == child,
                Expr::Repeat { elem, count, .. } => elem == child || count == Some(child),
                Expr::Tuple { elems } | Expr::Array { elems } => {
                    self.body.expr_lists.get(elems.range()).is_some_and(|es| es.contains(&child))
                }
                Expr::Call { callee, args } => {
                    callee == child || self.body.expr_lists.get(args.range()).is_some_and(|es| es.contains(&child))
                }
                Expr::MethodCall { receiver, args, .. } => {
                    receiver == child || self.body.expr_lists.get(args.range()).is_some_and(|es| es.contains(&child))
                }
                Expr::FormatArgs { args, .. } => {
                    self.body.expr_lists.get(args.range()).is_some_and(|es| es.contains(&child))
                }
                Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                    self.body.field_inits.get(fields.range()).is_some_and(|fs| fs.iter().any(|f| f.expr == child))
                        || matches!(base, blaze_typeck::StructBase::Expr(b) if b == child)
                }
                Expr::If { cond, then, else_ } => cond == child || then == child || else_ == Some(child),
                Expr::Match { scrutinee, arms } => {
                    scrutinee == child
                        || self.body.arms.get(arms.range()).is_some_and(|as_| {
                            as_.iter().any(|arm| arm.guard == Some(child) || arm.body == child)
                        })
                }
                Expr::Block { stmts, tail, .. } => {
                    tail == Some(child)
                        || self.body.stmt_lists.get(stmts.range()).is_some_and(|ss| {
                            ss.iter().any(|&s| {
                                self.body.stmts.get(s.ix()).is_some_and(|st| match *st {
                                    Stmt::Let { init, else_, .. } => init == Some(child) || else_ == Some(child),
                                    Stmt::Expr { expr, .. } => expr == child,
                                    Stmt::Item => false,
                                })
                            })
                        })
                }
                _ => false,
            };
            if has {
                return Some(pe);
            }
        }
        None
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
                    if let Some(ss) = self.body.stmt_lists.get(stmts.range()) {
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
                                        if init.is_some_and(|i| self.expr_subtree_writes_local(i, target, skip_assign, skip_use)) {
                                            return true;
                                        }
                                        break;
                                    }
                                    Stmt::Expr { expr, .. } if expr == child => break,
                                    _ => {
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
                    let is_primitive = self.ck.callees.column::<0>().iter().all(|&x| x != parent)
                        && self.expr_ty(lhs).ok().and_then(|t| self.tys.node(t).ok()).is_some_and(|n| {
                            matches!(n, PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Bool)
                        })
                        && self.expr_ty(rhs).ok().and_then(|t| self.tys.node(t).ok()).is_some_and(|n| {
                            matches!(n, PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Bool)
                        });
                    if is_primitive {
                        if lhs == child && self.expr_subtree_writes_local(rhs, target, skip_assign, skip_use) {
                            return true;
                        }
                    } else if rhs == child && self.expr_subtree_writes_local(lhs, target, skip_assign, skip_use) {
                        return true;
                    }
                }
                Expr::Repeat { elem, count, .. } if count == Some(child) => {
                    if self.expr_subtree_writes_local(elem, target, skip_assign, skip_use) {
                        return true;
                    }
                }
                Expr::Tuple { elems } | Expr::Array { elems } => {
                    if let Some(es) = self.body.expr_lists.get(elems.range()) {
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
                Expr::Call { callee, args } if callee != child => {
                    if self.expr_subtree_writes_local(callee, target, skip_assign, skip_use) {
                        return true;
                    }
                    if let Some(es) = self.body.expr_lists.get(args.range()) {
                        for &a in es {
                            if a == child {
                                break;
                            }
                            if self.expr_subtree_writes_local(a, target, skip_assign, skip_use) {
                                return true;
                            }
                        }
                    }
                }
                Expr::MethodCall { receiver, args, .. } if receiver != child => {
                    if self.expr_subtree_writes_local(receiver, target, skip_assign, skip_use) {
                        return true;
                    }
                    if let Some(es) = self.body.expr_lists.get(args.range()) {
                        for &a in es {
                            if a == child {
                                break;
                            }
                            if self.expr_subtree_writes_local(a, target, skip_assign, skip_use) {
                                return true;
                            }
                        }
                    }
                }
                Expr::FormatArgs { args, .. } => {
                    if let Some(es) = self.body.expr_lists.get(args.range()) {
                        for &a in es {
                            if a == child {
                                break;
                            }
                            if self.expr_subtree_writes_local(a, target, skip_assign, skip_use) {
                                return true;
                            }
                        }
                    }
                }
                Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                    if let Some(fs) = self.body.field_inits.get(fields.range()) {
                        let mut found_in_fields = false;
                        for f in fs {
                            if f.expr == child {
                                found_in_fields = true;
                                break;
                            }
                            if self.expr_subtree_writes_local(f.expr, target, skip_assign, skip_use) {
                                return true;
                            }
                        }
                        if !found_in_fields && matches!(base, blaze_typeck::StructBase::Expr(b) if b == child) {
                            // `base` evaluates after all fields (already checked above).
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
                    if let Some(as_) = self.body.arms.get(arms.range()) {
                        for arm in as_ {
                            if arm.body == child
                                && let Some(g) = arm.guard
                                && self.expr_subtree_writes_local(g, target, skip_assign, skip_use)
                            {
                                return true;
                            }
                        }
                    }
                }
                _ => {}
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
    #[allow(clippy::type_complexity)]
    fn trace_dyn_path(
        &self,
        start: ExprId,
        mut path: Vec<DynPathStep, A>,
        skip_assign: Option<ExprId>,
        heads: &blaze_borrow::Columns<'_>,
        want_dyn: PTy,
        e: ExprId,
    ) -> Result<Option<(PTy, &'b [Region], u32)>, Refusal> {
        use blaze_typeck::{Def, Stmt, UnOp};

        let facts: &'b F = self.facts;
        let max_steps = self.body.exprs.len().saturating_add(self.body.stmts.len()).saturating_add(16);
        let mut visited: Vec<ExprId, A> = Vec::new_in(self.alloc);
        let mut cur = start;
        for _ in 0..max_steps {
            if visited.scan_for(&cur).is_some() {
                return Ok(None);
            }
            visited.push(cur);
            if !self.reverse_expr_adjusts(cur, &mut path, heads, e) {
                return Ok(None);
            }
            match self.expr(cur)? {
                Expr::Paren(i) | Expr::Block { tail: Some(i), .. } => cur = i,
                Expr::Ref { operand: i, .. } => {
                    if path.first() != Some(&DynPathStep::RefInner) {
                        return Ok(None);
                    }
                    Self::replace_path_prefix(&mut path, &[], 1);
                    cur = i;
                }
                Expr::Unary { op: UnOp::Deref, operand: i } => {
                    let Ok(op_ty) = self.adjusted_ty(i) else { return Ok(None) };
                    match self.node(op_ty, e)? {
                        PNode::Ref(..) => Self::prepend_path_step(&mut path, DynPathStep::RefInner),
                        PNode::Ptr(..) => Self::prepend_path_step(&mut path, DynPathStep::PtrInner),
                        PNode::Adt(k, _) if facts.adt(k).is_some_and(|a| a.is_box) => {
                            Self::prepend_path_step(&mut path, DynPathStep::AdtArg(0));
                        }
                        PNode::Adt(..) => {
                            if !self.reverse_overloaded_deref(op_ty, &mut path, heads, e) {
                                return Ok(None);
                            }
                        }
                        _ => return Ok(None),
                    }
                    cur = i;
                }
                Expr::Index { base, .. } => {
                    let Ok(base_ty) = self.adjusted_ty(base) else { return Ok(None) };
                    match self.node(base_ty, e)? {
                        PNode::Array(..) => Self::prepend_path_step(&mut path, DynPathStep::ArrayElem),
                        PNode::Slice(_) => Self::prepend_path_step(&mut path, DynPathStep::SliceElem),
                        _ => return Ok(None),
                    }
                    cur = base;
                }
                Expr::Path(_) => match self.expr_def(cur) {
                    Some(Def::Static(item, _) | Def::Const(item)) => {
                        if let Ok(sig) = facts.sig(item)
                            && let Some(out_slots) = sig.output()
                            && let Ok(out_ty) = self.sig_declared(sig, sig.inputs(), e)
                        {
                            let base = self.fn_sig_param_binder(sig, sig.inputs(), heads);
                            return self.project_head_path(out_ty, out_slots, base, &path, heads, want_dyn, e);
                        }
                        return Ok(None);
                    }
                    _ => return Ok(None),
                },
                Expr::TupleField { base, index } => {
                    Self::prepend_path_step(&mut path, DynPathStep::TupleElem(index));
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
                    let mut derefs: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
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
                            PNode::Adt(k, l) if facts.adt(k).is_some_and(|a| a.is_box) => {
                                let Some(&inner) = self.list(l, e)?.first() else { return Ok(None) };
                                derefs.push(DynPathStep::AdtArg(0));
                                bt = inner;
                            }
                            _ => return Ok(None),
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
                Expr::Struct { fields, .. } => {
                    let Some(&DynPathStep::AdtArg(param_p)) = path.first() else { return Ok(None) };
                    let Some((adt, variant)) = (match self.expr_def(cur) {
                        Some(Def::Ctor { adt, variant, .. }) => Some((adt, variant)),
                        Some(Def::Adt(adt)) if facts.adt(adt).is_some_and(|a| !a.is_enum) => Some((adt, 0)),
                        _ => None,
                    }) else {
                        return Ok(None);
                    };
                    let Some(fs) = self.body.field_inits.get(fields.range()) else { return Ok(None) };
                    let mut chosen: Option<(ExprId, Vec<DynPathStep, A>)> = None;
                    let mut prefix: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
                    for f in fs {
                        let Some(fi) = facts.field(adt, variant, f.name) else { continue };
                        let Ok(col) = facts.regions().field(adt, variant, fi) else { continue };
                        if self.find_unique_param_path(col.ty(), param_p, heads, &mut prefix, e) {
                            if chosen.is_some() {
                                return Ok(None);
                            }
                            let mut saved: Vec<DynPathStep, A> = Vec::with_capacity_in(prefix.len(), self.alloc);
                            saved.extend_from_slice(&prefix);
                            chosen = Some((f.expr, saved));
                        }
                    }
                    let Some((field_expr, field_prefix)) = chosen else { return Ok(None) };
                    Self::replace_path_prefix(&mut path, &field_prefix, 1);
                    cur = field_expr;
                }
                Expr::Call { callee, args } => {
                    if let Some(Def::Ctor { adt, variant, .. }) = self.expr_def(callee) {
                        let Some(&DynPathStep::AdtArg(param_p)) = path.first() else { return Ok(None) };
                        let Some(es) = self.body.expr_lists.get(args.range()) else { return Ok(None) };
                        let mut chosen: Option<(ExprId, Vec<DynPathStep, A>)> = None;
                        let mut prefix: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
                        for (j, &arg_e) in es.iter().enumerate() {
                            let Ok(col) = facts.regions().field(adt, variant, to_u32(j)) else { continue };
                            if self.find_unique_param_path(col.ty(), param_p, heads, &mut prefix, e) {
                                if chosen.is_some() {
                                    return Ok(None);
                                }
                                let mut saved: Vec<DynPathStep, A> = Vec::with_capacity_in(prefix.len(), self.alloc);
                                saved.extend_from_slice(&prefix);
                                chosen = Some((arg_e, saved));
                            }
                        }
                        let Some((arg_e, field_prefix)) = chosen else { return Ok(None) };
                        Self::replace_path_prefix(&mut path, &field_prefix, 1);
                        cur = arg_e;
                        continue;
                    }
                    let callee_item = self.callee_of(cur).map(|(k, _)| k).or_else(|| match self.expr_def(callee) {
                        Some(Def::Fn(k)) => Some(k),
                        _ => None,
                    });
                    if let Some(item) = callee_item
                        && let Ok(sig) = facts.sig(item)
                        && let Some(out_slots) = sig.output()
                        && let Ok(out_ty) = self.sig_declared(sig, sig.inputs(), e)
                    {
                        let base = self.fn_sig_param_binder(sig, sig.inputs(), heads);
                        if let Some(m) = self.project_head_path(out_ty, out_slots, base, &path, heads, want_dyn, e)? {
                            return Ok(Some(m));
                        }
                        if let Some(&[only]) = self.body.expr_lists.get(args.range())
                            && let Some((param_p, rem_start)) = self.match_head_path_to_param(out_ty, &path, heads, e)
                            && let Ok(in_ty) = self.sig_declared(sig, 0, e)
                        {
                            let mut prefix: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
                            if self.find_unique_param_path(in_ty, param_p, heads, &mut prefix, e) {
                                Self::replace_path_prefix(&mut path, &prefix, rem_start);
                                cur = only;
                                continue;
                            }
                        }
                    }
                    return Ok(None);
                }
                Expr::MethodCall { receiver, .. } => {
                    if let Some((item, _)) = self.callee_of(cur)
                        && let Ok(sig) = facts.sig(item)
                        && let Some(out_slots) = sig.output()
                        && let Ok(out_ty) = self.sig_declared(sig, sig.inputs(), e)
                    {
                        let base = self.fn_sig_param_binder(sig, sig.inputs(), heads);
                        if let Some(m) = self.project_head_path(out_ty, out_slots, base, &path, heads, want_dyn, e)? {
                            return Ok(Some(m));
                        }
                        if let Some((param_p, rem_start)) = self.match_head_path_to_param(out_ty, &path, heads, e)
                            && let Ok(self_ty) = self.sig_declared(sig, 0, e)
                        {
                            let mut prefix: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
                            if self.find_unique_param_path(self_ty, param_p, heads, &mut prefix, e) {
                                Self::replace_path_prefix(&mut path, &prefix, rem_start);
                                cur = receiver;
                                continue;
                            }
                        }
                    }
                    return Ok(None);
                }
                Expr::Match { scrutinee, arms } => {
                    let Some(arm_list) = self.body.arms.get(arms.range()) else { return Ok(None) };
                    let mut live_arm: Option<&blaze_typeck::Arm> = None;
                    for arm in arm_list.iter() {
                        if let Ok(bt) = self.expr_ty(arm.body)
                            && matches!(self.node(bt, e), Ok(PNode::Never))
                        {
                            continue;
                        }
                        if live_arm.is_some() {
                            return Ok(None);
                        }
                        live_arm = Some(arm);
                    }
                    let Some(arm) = live_arm else { return Ok(None) };
                    if let Expr::Local(v) = self.expr(arm.body)?
                        && self.pat_contains(arm.pat, v)?
                    {
                        match self.trace_pat_bind(arm.pat, v, &mut path, heads, want_dyn, e)? {
                            Some(Some(m)) => return Ok(Some(m)),
                            Some(None) => {
                                cur = scrutinee;
                                continue;
                            }
                            None => return Ok(None),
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
                                if let Ok(param32) = u32::try_from(param_ix)
                                    && let Ok(own_sig) = facts.sig(self.body.owner)
                                    && let Some(in_slots) = own_sig.input(param32)
                                    && let Ok(in_ty) = self.sig_declared(own_sig, param32, e)
                                {
                                    let base = self.fn_sig_param_binder(own_sig, param32, heads);
                                    return self.project_head_path(in_ty, in_slots, base, &path, heads, want_dyn, e);
                                }
                                return Ok(None);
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
                        if let Stmt::Let { pat, ty, init: Some(i), .. } = *stmt
                            && self.pat_contains(pat, p)?
                        {
                            if ty.is_some() || source.is_some() {
                                return Ok(None);
                            }
                            source = Some((pat, i));
                        }
                    }
                    for expr in self.body.exprs.iter() {
                        match *expr {
                            Expr::Let { pat, init } if self.pat_contains(pat, p)? => {
                                if source.is_some() {
                                    return Ok(None);
                                }
                                source = Some((pat, init));
                            }
                            Expr::Match { scrutinee, arms } => {
                                if let Some(arm_list) = self.body.arms.get(arms.range()) {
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
                            _ => {}
                        }
                    }
                    let Some((bind_pat, init)) = source else { return Ok(None) };
                    match self.trace_pat_bind(bind_pat, p, &mut path, heads, want_dyn, e)? {
                        Some(Some(m)) => return Ok(Some(m)),
                        Some(None) => cur = init,
                        None => return Ok(None),
                    }
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    /// Counts pre-order binder nodes (`PNode::FnPtr` and `PNode::Dynamic`) inside head-table `root`.
    fn count_head_binders(&self, root: PTy, heads: &blaze_borrow::Columns<'_>) -> u32 {
        use blaze_borrow::RegionTypes;
        let mut binders = 0u32;
        let mut stack: Vec<PTy, A> = Vec::new_in(self.alloc);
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
        binders
    }

    /// Projects head-table `(root, slots, base_binder)` along the exact outer-to-inner `path` and
    /// returns `Some((dyn_ty, dyn_slots, dyn_binder))` iff the target node is a `PNode::Dynamic`
    /// whose predicates match `want_dyn`.
    #[allow(clippy::type_complexity)]
    fn project_head_path(
        &self,
        root: PTy,
        slots: &'b [Region],
        base_binder: u32,
        path: &[DynPathStep],
        heads: &blaze_borrow::Columns<'_>,
        want_dyn: PTy,
        e: ExprId,
    ) -> Result<Option<(PTy, &'b [Region], u32)>, Refusal> {
        use blaze_borrow::RegionTypes;
        let PNode::Dynamic(want_preds) = self.node(want_dyn, e)? else { return Ok(None) };
        let want_list = self.list(want_preds, e)?;

        let mut cur = root;
        let mut cur_slots = slots;
        let mut cur_binder = base_binder;
        for &step in path {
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
                    let Some((_, mut rest)) = cur_slots.split_at_checked(own.len()) else { return Ok(None) };
                    for k in 0..=idx {
                        let Some(kid) = kids.get(k) else { return Ok(None) };
                        let Ok(kc) = heads.count(kid) else { return Ok(None) };
                        let Some((kslots, next_rest)) = rest.split_at_checked(kc.len()) else { return Ok(None) };
                        rest = next_rest;
                        if k == idx {
                            cur = kid;
                            cur_slots = kslots;
                        } else {
                            cur_binder = cur_binder.saturating_add(self.count_head_binders(kid, heads));
                        }
                    }
                }
                _ => return Ok(None),
            }
        }
        if let Ok(PNode::Dynamic(h_preds)) = self.head_node(cur, e)
            && self.dyn_preds_match(h_preds, want_list, e)?
        {
            Ok(Some((cur, cur_slots, cur_binder)))
        } else {
            Ok(None)
        }
    }

    /// Walks head-table `head_ty` along outer-to-inner `path`. If a prefix `0..k` lands on
    /// `PNode::Param(p)`, returns `Some((p, k))` so the remaining tail is `path[k..]`.
    fn match_head_path_to_param(
        &self,
        mut head_ty: PTy,
        path: &[DynPathStep],
        heads: &blaze_borrow::Columns<'_>,
        e: ExprId,
    ) -> Option<(u32, usize)> {
        use blaze_borrow::RegionTypes;
        for (k, &step) in path.iter().enumerate() {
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
                _ => return None,
            };
        }
        match self.head_node(head_ty, e) {
            Ok(PNode::Param(p)) => Some((p, path.len())),
            _ => None,
        }
    }

    /// Finds the unique structural path from `head_ty` down to `PNode::Param(want_param)`, writing
    /// the outer-to-inner steps into `out`. Returns `false` if `want_param` occurs 0 times or more
    /// than once (or only inside a non-structural node like `FnPtr`/`Dynamic`/`Alias`/`Opaque`).
    fn find_unique_param_path(
        &self,
        head_ty: PTy,
        want_param: u32,
        heads: &blaze_borrow::Columns<'_>,
        out: &mut Vec<DynPathStep, A>,
        e: ExprId,
    ) -> bool {
        use blaze_borrow::RegionTypes;
        enum Work {
            Enter(PTy, Option<DynPathStep>),
            Leave,
        }
        out.clear();
        let mut found = false;
        let mut cur_path: Vec<DynPathStep, A> = Vec::new_in(self.alloc);
        let mut stack: Vec<Work, A> = Vec::new_in(self.alloc);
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
                        _ => {}
                    }
                }
            }
        }
        found
    }

    /// Pre-order binder index of parameter `param_i`'s root node in `sig` (`sig`'s own root
    /// `FnPtr` is binder 0; each preceding `FnPtr`/`Dynamic` in inputs `0..param_i` increments it).
    fn fn_sig_param_binder(&self, sig: crate::SigLife<'_>, param_i: u32, heads: &blaze_borrow::Columns<'_>) -> u32 {
        use blaze_borrow::{Kids, RegionTypes};
        let mut binders = 1u32;
        let mut stack: Vec<PTy, A> = Vec::new_in(self.alloc);
        let Ok(Kids::List(kids)) = heads.kids(sig.regions().col.ty()) else { return binders };
        for i in 0..to_usize(param_i) {
            let Some(&k) = kids.get(i) else { break };
            stack.push(k);
            let mut steps = 0u32;
            while let Some(t) = stack.pop() {
                steps += 1;
                if steps > MOST_POSITIONS {
                    break;
                }
                let Ok(n) = heads.node(t) else { break };
                if matches!(n, PNode::FnPtr(..) | PNode::Dynamic(_)) {
                    binders += 1;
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
        out: &mut Vec<SigSlot, A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let push_default = |n: u32, owner: &mut u32, out: &mut Vec<SigSlot, A>| {
            for _ in 0..n {
                if is_output {
                    out.push(SigSlot::Owner(*owner));
                    *owner += 1;
                } else {
                    out.push(SigSlot::Late(None));
                }
            }
        };
        let push_written = |path: u64, own: u32, owner: &mut u32, out: &mut Vec<SigSlot, A>| {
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
        let mut stack: Vec<(PTy, Option<u64>), A> = Vec::new_in(self.alloc);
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
                PNode::Alias { trait_, name, args } if <R::Grain as crate::grain::Grain>::SLOTS => {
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
                _ => {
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
        out: &mut Vec<SigSlot, A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let inferred_unannotated = from == SigFrom::Inferred && !param_written;
        let mut fn_ptr_slot = 0u32;
        let push_default = |n: u32, in_fn_ptr: bool, fn_ptr_slot: &mut u32, owner: &mut u32, out: &mut Vec<SigSlot, A>| {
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
        let push_written = |path: u64, own: u32, in_fn_ptr: bool, fn_ptr_slot: &mut u32, owner: &mut u32, out: &mut Vec<SigSlot, A>| {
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
        let mut stack: Vec<(PTy, Option<u64>, bool), A> = Vec::new_in(self.alloc);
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
                PNode::Alias { trait_, name, args } if <R::Grain as crate::grain::Grain>::SLOTS => {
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
                _ => {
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
            _ => {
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
                if let Some(&first) = self.list(row.args, e)?.first()
                    && matches!(self.node(first, e)?, PNode::Closure { owner, ordinal: o, .. } if owner == self.body.owner && o == ordinal)
                {
                    return Ok(Some(row.args));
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
        heads: &blaze_borrow::Columns<'_>,
        owner: &mut u32,
        out: &mut Vec<SigSlot, A>,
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
        slot_buf: &mut Vec<Region, A>,
        heads: &blaze_borrow::Columns<'_>,
        e: ExprId,
    ) -> Result<Option<(PTy, usize, usize, SigEnv)>, Refusal> {
        use blaze_borrow::{Kids, RegionTypes};
        let Ok(Kids::List(d_kids)) = heads.kids(d) else { return Ok(None) };
        let Some(&d_self) = d_kids.first() else { return Ok(None) };
        let facts: &'b F = self.facts;
        let own = heads.own(d).ok().map(|c| c.get()).unwrap_or(0);
        let trait_lts = facts.trait_lifetimes(dt).unwrap_or(0);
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
                    if !self.head_matches_body_erased(d_self, env_args, row_self, heads, e)? {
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
        if let Some((imp, impl_args, _)) = selected_impl
            && let Ok(assoc_col) = facts.regions().impl_assoc(imp, dn_name)
        {
            // Build `Param(p) -> Region` substitution for the impl's own lifetime parameters from
            // `impl_header(imp)` matched against `under` (in case a `Late` region sits in a trait
            // lifetime or Self type argument).
            let mut param_map: Vec<(u32, Region), A> = Vec::new_in(self.alloc);
            let mut param_conflict = false;
            let header = match facts.regions().impl_header(imp) {
                Ok(h) => Some(h),
                Err(_missing) => None,
            };
            if let Some((self_col, trait_col)) = header {
                let self_under = under.get(to_usize(own)..).unwrap_or(&[]);
                let d_self_cnt = match heads.count(d_self) {
                    Ok(c) => c.len(),
                    Err(_missing) => 0,
                };
                if let Some(self_slice) = self_under.get(..d_self_cnt)
                    && self_col.as_slice().len() == d_self_cnt
                {
                    for (&impl_r, &arg_r) in self_col.as_slice().iter().zip(self_slice.iter()) {
                        if let Region::Param(p) = impl_r {
                            match param_map.iter().find(|&&(k, _)| k == p) {
                                Some(&(_, prev)) if prev != arg_r => param_conflict = true,
                                Some(_) => {}
                                None => param_map.push((p, arg_r)),
                            }
                        }
                    }
                }
                if let Some(tcol) = trait_col
                    && let (Some(tcol_slice), Some(under_slice)) = (tcol.as_slice().get(..to_usize(trait_lts)), under.get(..to_usize(trait_lts)))
                {
                    for (&impl_r, &arg_r) in tcol_slice.iter().zip(under_slice.iter()) {
                        if let Region::Param(p) = impl_r {
                            match param_map.iter().find(|&&(k, _)| k == p) {
                                Some(&(_, prev)) if prev != arg_r => param_conflict = true,
                                Some(_) => {}
                                None => param_map.push((p, arg_r)),
                            }
                        }
                    }
                }
            }
            let non_gat_has_late = under.get(..to_usize(trait_lts)).is_some_and(|sl| sl.iter().any(is_late))
                || under.get(to_usize(own)..).is_some_and(|sl| sl.iter().any(is_late));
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
                    Region::Param(p) => match param_map.iter().find(|&&(k, _)| k == p) {
                        Some(&(_, sub)) => sub,
                        None if non_gat_has_late => {
                            slot_buf.truncate(new_lo);
                            return Ok(None);
                        }
                        None => r,
                    },
                    other => other,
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
        let mut matched: Option<(PTy, Vec<Region, A>)> = None;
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
                if !self.head_matches_owner_head(dk, env_args, ck, heads, e)? {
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
            let mut late_map: Vec<(u32, Region), A> = Vec::new_in(self.alloc);
            let mut binder_ok = true;
            for (&clause_r, &arg_r) in cv_input_slots.iter().zip(under.iter()) {
                match clause_r {
                    Region::Late { binder: 0, var } if var < cv.binders => {
                        match late_map.iter().find(|&&(k, _)| k == var) {
                            Some(&(_, prev)) if prev != arg_r => {
                                binder_ok = false;
                                break;
                            }
                            Some(_) => {}
                            None => late_map.push((var, arg_r)),
                        }
                    }
                    _ => {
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
            let mut term_out: Vec<Region, A> = Vec::with_capacity_in(c_term_slots.len(), self.alloc);
            let mut term_ok = true;
            for &r in c_term_slots {
                match r {
                    Region::Late { binder: 0, var } if var < cv.binders => {
                        if let Some(&(_, sub)) = late_map.iter().find(|&&(k, _)| k == var) {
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
                    other => term_out.push(other),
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

    /// Whether head-table type `h` (with `PNode::Param(p)` substituted via `env_args` in `self.tys`)
    /// structurally matches body-table type `b` with regions erased.
    fn head_matches_body_erased(
        &self,
        h: PTy,
        env_args: SigEnv,
        b: PTy,
        heads: &blaze_borrow::Columns<'_>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        use blaze_borrow::{Kids, RegionTypes};
        let mut stack: Vec<(PTy, PTy, bool), A> = Vec::new_in(self.alloc);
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
            if x_in_heads && let PNode::Param(p) = xn {
                match env_args {
                    SigEnv::List(args) => {
                        let Some(&inst) = self.list(args, e)?.get(to_usize(p)) else { return Ok(false) };
                        stack.push((inst, y, false));
                        continue;
                    }
                    SigEnv::OwnerIdentity => {
                        if !matches!(self.node(y, e)?, PNode::Param(q) if q == p) {
                            return Ok(false);
                        }
                        continue;
                    }
                    SigEnv::None => return Ok(false),
                }
            }
            if !x_in_heads && x == y {
                continue;
            }
            let yn = self.node(y, e)?;
            match (xn, yn) {
                (PNode::Bool, PNode::Bool)
                | (PNode::Char, PNode::Char)
                | (PNode::Str, PNode::Str)
                | (PNode::Never, PNode::Never) => {}
                (PNode::Int(a), PNode::Int(b)) if a == b => {}
                (PNode::Uint(a), PNode::Uint(b)) if a == b => {}
                (PNode::Float(a), PNode::Float(b)) if a == b => {}
                (PNode::Param(a), PNode::Param(b)) if !x_in_heads && a == b => {}
                (PNode::Ref(am, ai), PNode::Ref(bm, bi)) if am == bm => stack.push((ai, bi, x_in_heads)),
                (PNode::Ptr(am, ai), PNode::Ptr(bm, bi)) if am == bm => stack.push((ai, bi, x_in_heads)),
                (PNode::Slice(ai), PNode::Slice(bi)) => stack.push((ai, bi, x_in_heads)),
                (PNode::Array(ai, al), PNode::Array(bi, bl)) if al == bl => stack.push((ai, bi, x_in_heads)),
                (PNode::Tuple(_), PNode::Tuple(bl)) => {
                    let bs = self.list(bl, e)?;
                    if x_in_heads {
                        let Ok(Kids::List(xs)) = heads.kids(x) else { return Ok(false) };
                        if xs.len() != bs.len() {
                            return Ok(false);
                        }
                        for (&xk, &bk) in xs.iter().zip(bs.iter()) {
                            stack.push((xk, bk, true));
                        }
                    } else if let PNode::Tuple(xl) = xn {
                        let xs = self.list(xl, e)?;
                        if xs.len() != bs.len() {
                            return Ok(false);
                        }
                        for (&xk, &bk) in xs.iter().zip(bs.iter()) {
                            stack.push((xk, bk, false));
                        }
                    }
                }
                (PNode::Adt(ak, _), PNode::Adt(bk, bl)) if ak == bk => {
                    let bs = self.list(bl, e)?;
                    if x_in_heads {
                        let Ok(Kids::List(xs)) = heads.kids(x) else { return Ok(false) };
                        if xs.len() != bs.len() {
                            return Ok(false);
                        }
                        for (&xk, &bk) in xs.iter().zip(bs.iter()) {
                            stack.push((xk, bk, true));
                        }
                    } else if let PNode::Adt(_, xl) = xn {
                        let xs = self.list(xl, e)?;
                        if xs.len() != bs.len() {
                            return Ok(false);
                        }
                        for (&xk, &bk) in xs.iter().zip(bs.iter()) {
                            stack.push((xk, bk, false));
                        }
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Whether head-table type `d_ty` (with `PNode::Param(p)` substituted via `env_args` into
    /// `self.body.owner`'s numbering) structurally matches owner-clause head type `c_ty` (in
    /// `heads`, already in `self.body.owner`'s numbering) with regions erased.
    fn head_matches_owner_head(
        &self,
        d_ty: PTy,
        env_args: SigEnv,
        c_ty: PTy,
        heads: &blaze_borrow::Columns<'_>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        use blaze_borrow::{Kids, RegionTypes};
        let mut stack: Vec<(PTy, bool, PTy), A> = Vec::new_in(self.alloc);
        stack.push((d_ty, true, c_ty));
        let mut steps = 0u32;
        while let Some((x, x_in_heads, y)) = stack.pop() {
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
            if x_in_heads && let PNode::Param(p) = xn {
                match env_args {
                    SigEnv::List(args) => {
                        let Some(&inst) = self.list(args, e)?.get(to_usize(p)) else { return Ok(false) };
                        stack.push((inst, false, y));
                        continue;
                    }
                    SigEnv::OwnerIdentity => {
                        let Ok(yn) = heads.node(y) else { return Ok(false) };
                        if !matches!(yn, PNode::Param(q) if q == p) {
                            return Ok(false);
                        }
                        continue;
                    }
                    SigEnv::None => return Ok(false),
                }
            }
            let Ok(yn) = heads.node(y) else { return Ok(false) };
            match (xn, yn) {
                (PNode::Bool, PNode::Bool)
                | (PNode::Char, PNode::Char)
                | (PNode::Str, PNode::Str)
                | (PNode::Never, PNode::Never) => {}
                (PNode::Int(a), PNode::Int(b)) if a == b => {}
                (PNode::Uint(a), PNode::Uint(b)) if a == b => {}
                (PNode::Float(a), PNode::Float(b)) if a == b => {}
                (PNode::Param(a), PNode::Param(b)) if !x_in_heads && a == b => {}
                (PNode::Ref(am, ai), PNode::Ref(bm, bi)) if am == bm => stack.push((ai, x_in_heads, bi)),
                (PNode::Ptr(am, ai), PNode::Ptr(bm, bi)) if am == bm => stack.push((ai, x_in_heads, bi)),
                (PNode::Slice(ai), PNode::Slice(bi)) => stack.push((ai, x_in_heads, bi)),
                (PNode::Array(ai, al), PNode::Array(bi, bl)) if al == bl => stack.push((ai, x_in_heads, bi)),
                (PNode::Tuple(_), PNode::Tuple(_))
                | (PNode::Adt(..), PNode::Adt(..))
                | (PNode::Alias { .. }, PNode::Alias { .. }) => {
                    let same_head = match (xn, yn) {
                        (PNode::Tuple(_), PNode::Tuple(_)) => true,
                        (PNode::Adt(ak, _), PNode::Adt(bk, _)) => ak == bk,
                        (PNode::Alias { trait_: at, name: an, .. }, PNode::Alias { trait_: bt, name: bn, .. }) => {
                            at == bt && an == bn
                        }
                        _ => false,
                    };
                    if !same_head {
                        return Ok(false);
                    }
                    let Ok(Kids::List(ys)) = heads.kids(y) else { return Ok(false) };
                    if x_in_heads {
                        let Ok(Kids::List(xs)) = heads.kids(x) else { return Ok(false) };
                        if xs.len() != ys.len() {
                            return Ok(false);
                        }
                        for (&xk, &yk) in xs.iter().zip(ys.iter()) {
                            stack.push((xk, true, yk));
                        }
                    } else {
                        let xl = match xn {
                            PNode::Tuple(l) | PNode::Adt(_, l) | PNode::Alias { args: l, .. } => l,
                            _ => return Ok(false),
                        };
                        let xs = self.list(xl, e)?;
                        if xs.len() != ys.len() {
                            return Ok(false);
                        }
                        for (&xk, &yk) in xs.iter().zip(ys.iter()) {
                            stack.push((xk, false, yk));
                        }
                    }
                }
                _ => return Ok(false),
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
        heads: &blaze_borrow::Columns<'_>,
        owner: &mut u32,
        out: &mut Vec<SigSlot, A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        use blaze_borrow::{Kids, RegionTypes};
        let unaligned = |why| Form::ClosureSigUnaligned { part, why };
        if pairs.is_empty() {
            return self.refuse(unaligned(ClosureSigWhy::NoDeclared), e);
        }
        let first = out.len();
        let mut slot_buf: Vec<Region, A> = Vec::new_in(self.alloc);
        slot_buf.extend_from_slice(s);
        let root_sig_env = match root_env {
            Some(list) => SigEnv::List(list),
            None => SigEnv::None,
        };
        // Split `s` across top-level `pairs` by `heads.count(d)`.
        let mut init_frames: Vec<(PTy, PTy, usize, usize, SigEnv), A> = Vec::new_in(self.alloc);
        let mut cursor = 0usize;
        for &(d, a) in pairs {
            let Ok(c) = heads.count(d) else { return self.refuse(unaligned(ClosureSigWhy::ColumnUnread), e) };
            let next = cursor + c.len();
            if next > s.len() {
                return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
            }
            init_frames.push((d, a, cursor, next, root_sig_env));
            cursor = next;
        }
        if cursor != s.len() {
            return self.refuse(unaligned(ClosureSigWhy::CountsDiffer), e);
        }
        let mut stack: Vec<(PTy, PTy, usize, usize, SigEnv), A> = Vec::new_in(self.alloc);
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
                    let own_end = s_lo + own.len();
                    let Some(own_slice) = slot_buf.get(s_lo..own_end) else {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    };
                    if own_end > s_hi {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    }
                    for &r in own_slice {
                        out.push(Self::region_sig_slot(r, outer_binder, static_as_static, owner));
                    }
                    let mut child_frames: Vec<(PTy, PTy, usize, usize), A> = Vec::new_in(self.alloc);
                    let mut pos = own_end;
                    for (&dk, &ak) in ds.iter().zip(as_.iter()) {
                        let Ok(kc) = heads.count(dk) else { return self.refuse(unaligned(ClosureSigWhy::ColumnUnread), e) };
                        let next = pos + kc.len();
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
                        let mut under_copy: Vec<Region, A> = Vec::new_in(self.alloc);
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
                    if s_lo + 1 > s_hi {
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
                    if let (PNode::Adt(dk, _), PNode::Adt(ak, _)) = (dn, an)
                        && dk != ak
                    {
                        return self.refuse(unaligned(ClosureSigWhy::AdtDiffers), e);
                    }
                    if let (PNode::Record(ds, _), PNode::Record(as_, _)) = (dn, an)
                        && ds != as_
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
                    if let PNode::Adt(ak, _) = an
                        && self.adt_facts(ak, e)?.lifetimes != own.get()
                    {
                        return self.refuse(unaligned(ClosureSigWhy::AdtDiffers), e);
                    }
                    let own_end = s_lo + own.len();
                    let Some(own_slice) = slot_buf.get(s_lo..own_end) else {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    };
                    if own_end > s_hi {
                        return self.refuse(unaligned(ClosureSigWhy::SlotsShort), e);
                    }
                    for &r in own_slice {
                        out.push(Self::region_sig_slot(r, outer_binder, static_as_static, owner));
                    }
                    let mut child_frames: Vec<(PTy, PTy, usize, usize), A> = Vec::new_in(self.alloc);
                    let mut pos = own_end;
                    for (&dk, &ak) in ds.iter().zip(as_.iter()) {
                        let Ok(kc) = heads.count(dk) else { return self.refuse(unaligned(ClosureSigWhy::ColumnUnread), e) };
                        let next = pos + kc.len();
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
                _ => return self.refuse(unaligned(ClosureSigWhy::Shape { declared: node_kind(dn), closure: node_kind(an) }), e),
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
        match self.expr_def(expr) {
            Some(blaze_typeck::Def::Fn(k)) => {
                let g = if let Ok(t) = self.expr_ty(expr)
                    && let Ok(PNode::FnDef(_, args)) = self.node(t, e)
                {
                    Some(args)
                } else {
                    None
                };
                Ok((k, g))
            }
            _ => self.refuse(Form::ClosureClauseUnread { nth }, e),
        }
    }

    /// How many positions of closure row `row`'s VALUE are its signature's (the owner's
    /// positions of `Lower::sig_slots`), after its captures'.
    pub(crate) fn owner_sig_count(&self, row: usize, e: ExprId) -> Result<u32, Refusal> {
        // The witness lowering (one_call.rs `Erased`) reads no clause: the value is laid as its
        // captures alone, the same count at every caller (`npos`, `closure_value`).
        if !R::RELATES {
            return Ok(0);
        }
        let mut slots: Vec<SigSlot, A> = Vec::new_in(self.alloc);
        self.sig_slots(row, e, &mut slots)?;
        Ok(to_u32(slots.iter().filter(|s| matches!(s, SigSlot::Owner(_))).count()))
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
            _ => return self.refuse(Form::Malformed, e),
        };
        let facts: &'b F = self.facts;
        let arity = crate::one_call::FactsArity { facts };
        let heads = blaze_borrow::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        Ok(self.fn_ptr_expectation(ce, n_inputs, &heads, e).is_some())
    }

    /// Whether closure row `row`'s signature was expected by a clause of the call `e` itself
    /// (its method call, or the path its call names).
    pub(crate) fn sig_from_call(&self, row: usize, e: ExprId) -> Result<bool, Refusal> {
        let Some(&from) = self.ck.closures.column::<4>().get(row) else { return self.refuse(Form::Malformed, e) };
        let expr = match from {
            SigFrom::Clause { expr, .. }
            | SigFrom::Supertrait { origin: blaze_typeck::SupertraitOrigin::Clause { expr, .. }, .. } => expr,
            _ => return Ok(false),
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
        let all: &'c [PTy] = match self.node(sig, e)? {
            PNode::FnPtr(l, _) => self.list(l, e)?,
            _ => return self.refuse(Form::Malformed, e),
        };
        let Some((&output, inputs)) = all.split_last() else { return self.refuse(Form::Malformed, e) };
        if inputs.len() != args.len() {
            return self.refuse(Form::ClosureCallUnaligned { arg: to_u32(args.len()) }, e);
        }
        let mut slots: Vec<SigSlot, A> = Vec::new_in(self.alloc);
        self.sig_slots(row, e, &mut slots)?;
        let nsig = to_u32(slots.iter().filter(|s| matches!(s, SigSlot::Owner(_))).count());
        let ci = self.info(cp);
        if !ci.exact || ci.len < skip + nsig {
            return self.refuse(Form::Malformed, e);
        }
        // The owner positions are the value's last (`closure_value`).
        let base = ci.start + ci.len - nsig;
        let mut vars: Vec<((u32, u32), Origin), A> = Vec::new_in(self.alloc);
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
            let Some(part) = slots.get(at..at + n) else { return self.refuse(Form::Malformed, e) };
            let binds = part.iter().any(|s| !matches!(s, SigSlot::Late(None)));
            if let (Some(p), true) = (place, binds) {
                let s = self.info(p);
                if !s.exact || to_usize(s.len) != n {
                    return self.refuse(Form::ClosureCallUnaligned { arg: to_u32(i) }, e);
                }
                for j in 0..n {
                    let target = match slots[at + j] {
                        SigSlot::Owner(k) => self.origs[to_usize(base + k)],
                        SigSlot::Static => self.universal(Region::Static),
                        SigSlot::Late(Some(v)) => match vars.iter().find(|(w, _)| *w == v) {
                            Some(&(_, o)) => {
                                shared = true;
                                o
                            }
                            None => {
                                let o = self.b.origin(false);
                                vars.push((v, o));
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
            at += n;
        }
        if at != slots.len() {
            return self.refuse(Form::Malformed, e);
        }
        // A binder variable tied both ways to two or more positions makes them equal; Rust's
        // call relates each argument into it and it into the result, one way: noted.
        if shared {
            self.coarse_step(Form::Unified { why: crate::Unified::ClosureCallSig }, e);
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
        inst: &mut Vec<(Region, Origin), A>,
        mut origin: impl FnMut(&mut Self, u32, u32) -> Option<Origin>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let mut params: Option<Vec<Region, A>> = None;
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
            // The callee's clause regions, read once a call: the lifetime parameters they
            // write, and whether any is bound by a binder.
            let written = match params.take() {
                Some(w) => w,
                None => {
                    let facts: &'b F = self.facts;
                    let clauses = match facts.regions().clauses(callee) {
                        Ok(c) => c,
                        Err(u) => return self.refuse(Form::RegionsUnread { item: u.item, why: u.why }, e),
                    };
                    let mut w: Vec<Region, A> = Vec::new_in(self.alloc);
                    let mut binds = false;
                    for c in clauses {
                        for &r in c.col.as_slice() {
                            binds |= is_late(&r);
                            if matches!(r, Region::Param(_)) && !w.contains(&r) {
                                w.push(r);
                            }
                        }
                    }
                    // A binder region is kept as the list's marker (`Late` is never instanced).
                    if binds {
                        w.push(Region::Late { binder: 0, var: 0 });
                    }
                    w
                }
            };
            let binds = written.iter().any(is_late);
            if binds && !self.sig_from_call(row, e)? && self.sig_needs(row, e)? {
                return self.refuse(Form::ClosureSigHigherRanked { callee }, e);
            }
            if self.tie_closure_sig_exact(callee, to_u32(p), row, ncap, nsig, args, inst, &mut origin, e)? {
                params = Some(written);
                continue;
            }
            // Each owner position is tied both ways to every position below: two or more make
            // them all equal, a superset of the clause's relation: noted (not refused).
            let mut ties = 0u32;
            for q in 0..args.len() {
                if q != p {
                    ties = ties.saturating_add(self.npos(args[q], e)?);
                }
            }
            ties = ties.saturating_add(to_u32(written.iter().filter(|r| !is_late(*r)).count()));
            if ties > 1 {
                self.coarse_step(Form::Unified { why: crate::Unified::ClosureSigTies }, e);
            }
            for k in 0..nsig {
                let Some(o) = origin(self, to_u32(p), ncap + k) else { return self.refuse(Form::Malformed, e) };
                for q in 0..args.len() {
                    if q == p {
                        continue;
                    }
                    let n = self.npos(args[q], e)?;
                    for j in 0..n {
                        let Some(a) = origin(self, to_u32(q), j) else { return self.refuse(Form::Malformed, e) };
                        self.b.subset(a, o);
                        self.b.subset(o, a);
                    }
                }
                for &r in written.iter() {
                    if is_late(&r) {
                        continue;
                    }
                    let x = self.instance(inst, r);
                    self.b.subset(x, o);
                    self.b.subset(o, x);
                }
            }
            params = Some(written);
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
        callee: ItemKey,
        p: u32,
        row: usize,
        ncap: u32,
        nsig: u32,
        args: &[PTy],
        inst: &mut Vec<(Region, Origin), A>,
        origin: &mut impl FnMut(&mut Self, u32, u32) -> Option<Origin>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        let facts: &'b F = self.facts;
        let Ok(clauses) = facts.regions().clauses(callee) else {
            return Ok(false);
        };
        let ck: &'c Checked<'c> = self.ck;
        let Some(&sig_ty) = ck.closures.column::<2>().get(row) else {
            return Ok(false);
        };
        let all: &'c [PTy] = match self.node(sig_ty, e)? {
            PNode::FnPtr(l, _) => self.list(l, e)?,
            _ => return Ok(false),
        };
        let Some((&act_out, act_ins)) = all.split_last() else {
            return Ok(false);
        };
        let mut cslots: Vec<SigSlot, A> = Vec::new_in(self.alloc);
        self.sig_slots(row, e, &mut cslots)?;
        let mut nin = 0u32;
        for &t in act_ins {
            nin += self.npos(t, e)?;
        }
        let nout = self.npos(act_out, e)?;
        if cslots.len() != to_usize(nin + nout) {
            return Ok(false);
        }
        let arity = crate::one_call::FactsArity { facts };
        let heads = blaze_borrow::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let out_name = blaze_typeck::Name::of("Output");
        let mut args_clause: Option<(PTy, &[Region])> = None;
        let mut out_clause: Option<(PTy, &[Region])> = None;
        for c in clauses {
            let ct = c.col.ty();
            match blaze_borrow::RegionTypes::node(&heads, ct) {
                Ok(PNode::ExTrait(tr, _)) if facts.is_fn_trait(tr) => {
                    let Ok(kids) = blaze_borrow::RegionTypes::kids(&heads, ct) else { continue };
                    let (Some(subj), Some(tup)) = (kids.get(0), kids.get(1)) else { continue };
                    if !matches!(blaze_borrow::RegionTypes::node(&heads, subj), Ok(PNode::Param(q)) if q == p) {
                        continue;
                    }
                    let Ok(PNode::Tuple(_)) = blaze_borrow::RegionTypes::node(&heads, tup) else { continue };
                    let Ok(tkids) = blaze_borrow::RegionTypes::kids(&heads, tup) else { continue };
                    if to_usize(tkids.len()) != act_ins.len() {
                        continue;
                    }
                    if let Some(tslots) = c.col.child(1) {
                        args_clause = Some((tup, tslots));
                    }
                }
                Ok(PNode::ExProj { trait_: tr, name, term, .. }) if facts.is_fn_trait(tr) && name == out_name => {
                    let Ok(kids) = blaze_borrow::RegionTypes::kids(&heads, ct) else { continue };
                    let (Some(subj), Some(tup)) = (kids.get(0), kids.get(1)) else { continue };
                    if !matches!(blaze_borrow::RegionTypes::node(&heads, subj), Ok(PNode::Param(q)) if q == p) {
                        continue;
                    }
                    let Ok(PNode::Tuple(_)) = blaze_borrow::RegionTypes::node(&heads, tup) else { continue };
                    let Ok(tkids) = blaze_borrow::RegionTypes::kids(&heads, tup) else { continue };
                    if to_usize(tkids.len()) != act_ins.len() {
                        continue;
                    }
                    if let Some(oslots) = c.col.child(2) {
                        out_clause = Some((term, oslots));
                    }
                }
                _ => {}
            }
        }
        let Some((decl_tup, decl_tup_slots)) = args_clause else {
            return Ok(false);
        };
        let mut work: Vec<(PTy, &[Region], PTy, usize, usize), A> = Vec::new_in(self.alloc);
        // Push output first (so inputs pop first; order does not affect constraints).
        if nout > 0 {
            let Some((decl_out, decl_out_slots)) = out_clause else {
                return Ok(false);
            };
            work.push((decl_out, decl_out_slots, act_out, to_usize(nin), to_usize(nin + nout)));
        }
        // Push each input pair from `ArgsTuple` alongside `act_ins`.
        let Ok(tkids) = blaze_borrow::RegionTypes::kids(&heads, decl_tup) else {
            return Ok(false);
        };
        let mut d_off = 0usize;
        let mut c_off = 0usize;
        for (i, &act_in) in act_ins.iter().enumerate() {
            let Some(dk) = tkids.get(to_u32(i)) else { return Ok(false) };
            let Ok(dc) = blaze_borrow::RegionTypes::count(&heads, dk) else { return Ok(false) };
            let dn = to_usize(dc.get());
            let Some(dslice) = decl_tup_slots.get(d_off..d_off + dn) else { return Ok(false) };
            d_off += dn;
            let cn = to_usize(self.npos(act_in, e)?);
            work.push((dk, dslice, act_in, c_off, c_off + cn));
            c_off += cn;
        }
        if d_off != decl_tup_slots.len() || c_off != to_usize(nin) {
            return Ok(false);
        }
        // Collect `(owner_k, target_origin)` ties.
        let mut pairs: Vec<(u32, Origin), A> = Vec::new_in(self.alloc);
        let mut seen: Vec<u32, A> = Vec::new_in(self.alloc);
        seen.resize(to_usize(nsig), 0u32);
        let mut steps = 0u32;
        while let Some((decl, dslots, act, clo, chi)) = work.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return Ok(false);
            }
            let slice = &cslots[clo..chi];
            if !slice.iter().any(|s| matches!(s, SigSlot::Owner(_))) {
                continue;
            }
            let Ok(dnode) = blaze_borrow::RegionTypes::node(&heads, decl) else {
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
                    let Some(&r0) = dslots.first() else { return Ok(false) };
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
                    work.push((di, &dslots[1..], ai, clo + 1, chi));
                }
                (PNode::Ptr(_, di), PNode::Ptr(_, ai))
                | (PNode::Slice(di), PNode::Slice(ai))
                | (PNode::Array(di, _), PNode::Array(ai, _))
                | (PNode::Pat(di, _), PNode::Pat(ai, _)) => {
                    work.push((di, dslots, ai, clo, chi));
                }
                (PNode::Tuple(_), PNode::Tuple(al)) => {
                    let Ok(dkids) = blaze_borrow::RegionTypes::kids(&heads, decl) else { return Ok(false) };
                    let alist = self.list(al, e)?;
                    if to_usize(dkids.len()) != alist.len() {
                        return Ok(false);
                    }
                    let mut doff = 0usize;
                    let mut coff = clo;
                    for (i, &ak) in alist.iter().enumerate() {
                        let Some(dk) = dkids.get(to_u32(i)) else { return Ok(false) };
                        let Ok(dc) = blaze_borrow::RegionTypes::count(&heads, dk) else { return Ok(false) };
                        let dn = to_usize(dc.get());
                        let Some(ds) = dslots.get(doff..doff + dn) else { return Ok(false) };
                        doff += dn;
                        let cn = to_usize(self.npos(ak, e)?);
                        work.push((dk, ds, ak, coff, coff + cn));
                        coff += cn;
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
                    let Ok(dkids) = blaze_borrow::RegionTypes::kids(&heads, decl) else { return Ok(false) };
                    let alist = self.list(al, e)?;
                    if to_usize(dkids.len()) != alist.len() {
                        return Ok(false);
                    }
                    let mut doff = lts;
                    let mut coff = clo + lts;
                    for (i, &ak_ty) in alist.iter().enumerate() {
                        let Some(dk_ty) = dkids.get(to_u32(i)) else { return Ok(false) };
                        let Ok(dc) = blaze_borrow::RegionTypes::count(&heads, dk_ty) else { return Ok(false) };
                        let dn = to_usize(dc.get());
                        let Some(ds) = dslots.get(doff..doff + dn) else { return Ok(false) };
                        doff += dn;
                        let cn = to_usize(self.npos(ak_ty, e)?);
                        work.push((dk_ty, ds, ak_ty, coff, coff + cn));
                        coff += cn;
                    }
                    if doff != dslots.len() || coff != chi {
                        return Ok(false);
                    }
                }
                (PNode::Alias { .. } | PNode::Opaque(..), _) => {
                    // Collect the callee type parameters inside the projection/opaque's args
                    // (e.g. `Self` in `Self::Item`), plus any non-late regions in `dslots`.
                    let mut qparams: Vec<u32, A> = Vec::new_in(self.alloc);
                    let mut pstack: Vec<PTy, A> = Vec::new_in(self.alloc);
                    if let Ok(dkids) = blaze_borrow::RegionTypes::kids(&heads, decl) {
                        for j in 0..dkids.len() {
                            if let Some(kid) = dkids.get(j) {
                                pstack.push(kid);
                            }
                        }
                    }
                    let mut psteps = 0u32;
                    while let Some(x) = pstack.pop() {
                        psteps += 1;
                        if psteps > MOST_POSITIONS {
                            return Ok(false);
                        }
                        match blaze_borrow::RegionTypes::node(&heads, x) {
                            Ok(PNode::Param(q)) => {
                                if !qparams.contains(&q) {
                                    qparams.push(q);
                                }
                            }
                            Ok(_) => {
                                if let Ok(ks) = blaze_borrow::RegionTypes::kids(&heads, x) {
                                    for j in 0..ks.len() {
                                        if let Some(kid) = ks.get(j) {
                                            pstack.push(kid);
                                        }
                                    }
                                }
                            }
                            Err(_) => return Ok(false),
                        }
                    }
                    for &ss in slice {
                        let SigSlot::Owner(k) = ss else { continue };
                        if k >= nsig {
                            return Ok(false);
                        }
                        for &q in &qparams {
                            let Some(&arg_ty) = args.get(to_usize(q)) else { return Ok(false) };
                            let n = self.npos(arg_ty, e)?;
                            for j in 0..n {
                                let Some(t) = origin(self, q, j) else { return Ok(false) };
                                pairs.push((k, t));
                                seen[to_usize(k)] = seen[to_usize(k)].saturating_add(1);
                            }
                        }
                        for &r in dslots {
                            if is_late(&r) {
                                continue;
                            }
                            let t = if r == Region::Static { self.universal(Region::Static) } else { self.instance(inst, r) };
                            pairs.push((k, t));
                            seen[to_usize(k)] = seen[to_usize(k)].saturating_add(1);
                        }
                    }
                }
                _ => return Ok(false),
            }
        }
        // Only commit when every owner signature slot `0..nsig` was tied to at least one target.
        if seen.iter().any(|&c| c == 0) {
            return Ok(false);
        }
        if seen.iter().any(|&c| c > 1) {
            self.coarse_step(Form::Unified { why: crate::Unified::ClosureSigTies }, e);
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
        let mut stack: Vec<PTy, A> = Vec::new_in(self.alloc);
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
                        return self.refuse(Form::ClosureSigErased, e);
                    }
                }
                PNode::Ref(_, i) | PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => stack.push(i),
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) => stack.extend_from_slice(self.list(l, e)?),
                _ => {}
            }
        }
        Ok(())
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

#[inline]
fn to_u64(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(u64::MAX)
}
