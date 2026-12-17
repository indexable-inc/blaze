//! `become` (RFC 3407, explicit tail calls; the unstable `explicit_tail_calls` feature): rustc's
//! `check_expr_become` (rustc_hir_typeck expr.rs) and the checks of rustc_mir_build's
//! check_tail_calls.rs (`TailCallCkVisitor`) that need no MIR.
//!
//! Each is a finding at an item-relative place (rule 19), never a stop:
//! - the operand, through parentheses, is a call or a method call: `become 41` and
//!   `become a + b` (an operator is no call) are `BecomeNotACall`, at the operand;
//! - a call's callee is a fn item or a fn pointer: a closure's call, or one through an `Fn*`
//!   trait, is no direct call (`BecomeCallee`, at the callee);
//! - the `become` is in a fn's own body: not in a closure or an async block
//!   (`BecomeInClosure`; an async fn's body is its async block), not in a const's or a
//!   static's (`BecomeOutsideFn`);
//! - over the settled types, after the end sequence ([`tail_call_signatures`]): the callee's
//!   ABI is the caller's (`BecomeAbi`), and its inputs and output, regions erased, are the
//!   caller's (`BecomeSignature`). The callee's signature is its declared one at the call's
//!   arguments, never the arguments' types: a coercion at an argument does not make a match.
//!   A body that already has a finding is not compared (as rules/unsafety.rs): it is refused
//!   already, and its types may hold the error type.
//!
//! The operand is still checked against the return type as `return`'s is, so its own findings
//! come out as they would there.
//!
//! Not decided here (OWED: the pinned nightly's exact rules were not read): `#[track_caller]`
//! on the caller or the callee, C-variadic callers and callees, a tuple-struct or variant
//! constructor as the callee (no fn signature in the world: `BecomeCallee`), and arguments
//! that borrow the caller's locals or temporaries (an autoref'd receiver: the borrow
//! checker's, rustc's "dropped while still borrowed").
//!
//! [`tail_call_signatures`]: Machine::tail_call_signatures

use blaze_own::Alloc;

use crate::body::Expr;
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{Abi, ExprId, FnPtrHeader, ItemKey};
use crate::machine::{Expectation, Flow, Frame, Machine, Then};
use crate::ty::{Cause, Ty, TyList, TyView, TypeCtx};
use crate::world::World;

/// A `become`'s callee signature, noted when its operand was checked and compared with the
/// caller's over the settled types.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PendingTailCall {
    /// The `become` expression: where a mismatch is reported.
    pub at: ExprId,
    pub inputs: TyList,
    pub output: Ty,
    pub abi: Abi,
}

/// The parentheses peeled from an operand before it is no call (rule 18).
const MOST_PARENS: u32 = 256;

/// The type pairs one signature comparison walks (rule 18).
const MOST_SIG_STEPS: u32 = 1 << 16;

/// What the operand is, in the frame's `a` between the two states.
const OPERAND_NONE: u32 = 0;
const OPERAND_CALL: u32 = 1;
const OPERAND_METHOD: u32 = 2;

/// One level of a type with its children's handles blanked: two levels are the same type
/// constructor exactly when their heads are equal (the children are compared on their own).
fn head(v: TyView) -> TyView {
    const T: Ty = Ty(0);
    const L: TyList = TyList(0);
    match v {
        TyView::Tuple(_) => TyView::Tuple(L),
        TyView::Record(s, _) => TyView::Record(s, L),
        TyView::Union(_) => TyView::Union(L),
        TyView::Ref(m, _) => TyView::Ref(m, T),
        TyView::OutRef(_) => TyView::OutRef(T),
        TyView::Ptr(m, _) => TyView::Ptr(m, T),
        TyView::Array(..) => TyView::Array(T, T),
        TyView::Slice(_) => TyView::Slice(T),
        TyView::Pat(..) => TyView::Pat(T, L),
        TyView::Adt(k, _) => TyView::Adt(k, L),
        TyView::FnDef(k, _) => TyView::FnDef(k, L),
        TyView::FnPtr(_, h) => TyView::FnPtr(L, h),
        TyView::Closure(e, _) => TyView::Closure(e, T),
        TyView::ClosureOf { owner, ordinal, kind, .. } => TyView::ClosureOf { owner, ordinal, args: L, sig: T, kind, upvars: None },
        TyView::CoroutineOf { owner, ordinal, .. } => TyView::CoroutineOf { owner, ordinal, args: L, output: T, interior: T },
        TyView::Future(e, ..) => TyView::Future(e, T, T),
        TyView::Alias { trait_, name, .. } => TyView::Alias { trait_, name, args: L },
        TyView::Opaque(k, _) => TyView::Opaque(k, L),
        TyView::ConstValue { bits, .. } => TyView::ConstValue { ty: T, bits },
        TyView::Dynamic(_) => TyView::Dynamic(L),
        TyView::ExTrait(k, _) => TyView::ExTrait(k, L),
        TyView::ExProj { trait_, name, .. } => TyView::ExProj { trait_, name, args_term: L },
        TyView::Bool
        | TyView::Char
        | TyView::Int(_)
        | TyView::Uint(_)
        | TyView::Float(_)
        | TyView::Str
        | TyView::Never
        | TyView::Param(_)
        | TyView::Infer(_)
        | TyView::Error
        | TyView::ConstParam(_)
        | TyView::ConstInfer(_)
        | TyView::ExAuto(_)
        | TyView::Foreign(_) => v,
    }
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// `become value`: the context and the operand's form (state 0), the operand checked as
    /// `return value`'s is, then the callee's signature noted (state 1). Diverges (`!`).
    pub(crate) fn expr_become(&mut self, mut f: Frame, e: ExprId, value: ExprId) -> Result<Flow, Stop> {
        if f.state == 0 {
            let Some(&site) = self.ret_sites.last() else {
                return Err(CheckError::Malformed(Malformed::BreakTarget(e)).into());
            };
            let mut operand = OPERAND_NONE;
            if self.own_sig.is_none() {
                self.diag(
                    DiagCode::BecomeOutsideFn,
                    At::Expr(e),
                    About::Rule { rule: "rfc3407.become-in-fn", says: "`become` is only allowed in the body of a function." },
                );
            } else if self.ret_sites.len() > 1 {
                self.diag(
                    DiagCode::BecomeInClosure,
                    At::Expr(e),
                    About::Rule { rule: "rfc3407.become-not-in-closure", says: "`become` is not allowed in closures or async blocks." },
                );
            } else {
                let mut x = value;
                let mut peeled = 0u32;
                while let Expr::Paren(inner) = self.body.expr(x)? {
                    peeled += 1;
                    if peeled > MOST_PARENS {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    x = inner;
                }
                match self.body.expr(x)? {
                    Expr::Call { callee, .. } => {
                        operand = OPERAND_CALL;
                        f.b = callee.0;
                        f.c = x.0;
                    }
                    Expr::MethodCall { .. } => {
                        operand = OPERAND_METHOD;
                        f.c = x.0;
                    }
                    Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
                    | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. }
                    | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
                    | Expr::Become { .. } | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. }
                    | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
                    | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
                    | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. }
                    | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                    | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
                    | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => self.diag(
                        DiagCode::BecomeNotACall,
                        At::Expr(value),
                        About::Rule { rule: "rfc3407.operand-is-a-call", says: "`become` requires a function call." },
                    ),
                }
            }
            f.a = operand;
            let hint = self.coerce_many_hint(site);
            self.resume(f, 1)?;
            self.push_expr(value, Expectation::HasType(hint), Then::CoerceMany(site))?;
            return Ok(Flow::Wait);
        }
        match f.a {
            OPERAND_CALL => self.note_tail_call(e, ExprId(f.c), Some(ExprId(f.b)))?,
            OPERAND_METHOD => self.note_tail_call(e, ExprId(f.c), None)?,
            _ => {}
        }
        Ok(Flow::Done(self.common.never))
    }

    /// The signature of the call `call` (its callee expression `callee`, `None` for a method
    /// call) of the `become` at `e`, noted for [`Self::tail_call_signatures`]; a callee that is
    /// no fn item and no fn pointer is `BecomeCallee`. Nothing is noted in a body that already
    /// has a finding (the comparison does not run there).
    fn note_tail_call(&mut self, e: ExprId, call: ExprId, callee: Option<ExprId>) -> Result<(), Stop> {
        if self.errors > 0 {
            return Ok(());
        }
        let noted = match callee {
            Some(c) => {
                let t = self.expr_ty.get(c.ix()).copied().ok_or(CheckError::Malformed(Malformed::Expr(c)))?;
                match self.view(t) {
                    TyView::FnDef(k, fargs) => self.tail_fn_def(e, c, t, k, fargs)?,
                    TyView::FnPtr(l, h) => {
                        let (inputs, output) = self.fn_ptr_sig(l)?;
                        Some((inputs, output, h.abi))
                    }
                    TyView::Bool | TyView::Char | TyView::Int(..) | TyView::Uint(..) | TyView::Float(..)
                    | TyView::Str | TyView::Never | TyView::Tuple(..) | TyView::Record(..) | TyView::Union(..)
                    | TyView::Ref(..) | TyView::OutRef(..) | TyView::Ptr(..) | TyView::Array(..)
                    | TyView::Slice(..) | TyView::Pat(..) | TyView::Adt(..) | TyView::Closure(..)
                    | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. } | TyView::Future(..)
                    | TyView::Param(..) | TyView::Alias { .. } | TyView::Opaque(..) | TyView::Infer(..)
                    | TyView::Error | TyView::ConstValue { .. } | TyView::ConstParam(..) | TyView::ConstInfer(..)
                    | TyView::Dynamic(..) | TyView::ExTrait(..) | TyView::ExProj { .. } | TyView::ExAuto(..)
                    | TyView::Foreign(..) => {
                        self.diag(DiagCode::BecomeCallee, At::Expr(c), About::found(t));
                        None
                    }
                }
            }
            None => {
                let Some(&(_, k, fargs)) = self.callees.iter().rev().find(|r| r.0 == call) else {
                    return Err(CheckError::Malformed(Malformed::TailCallee(e)).into());
                };
                let t = self.expr_ty.get(call.ix()).copied().ok_or(CheckError::Malformed(Malformed::Expr(call)))?;
                self.tail_fn_def(e, call, t, k, fargs)?
            }
        };
        if let Some((inputs, output, abi)) = noted {
            with alloc = self.alloc { self.deferred.value_mut().tail_calls.try_push(PendingTailCall { at: e, inputs, output, abi }) }.map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }

    /// The fn item `k`'s declared signature at `fargs` and its ABI; `None` (with a
    /// `BecomeCallee` at `at`, about `t`) for an item the world gives no fn signature (a
    /// constructor).
    fn tail_fn_def(&mut self, e: ExprId, at: ExprId, t: Ty, k: ItemKey, fargs: TyList) -> Result<Option<(TyList, Ty, Abi)>, Stop> {
        let abi = match self.reads.fn_sig(k)? {
            Some(sig) => sig.header.abi,
            None => {
                self.diag(DiagCode::BecomeCallee, At::Expr(at), About::found(t));
                return Ok(None);
            }
        };
        let Some((inputs, output)) = self.fn_def_sig(k, fargs, Cause::Expr(e))? else {
            return Err(CheckError::Malformed(Malformed::TailCallee(e)).into());
        };
        Ok(Some((inputs, output, abi)))
    }

    /// Each noted `become`'s callee against the caller, over the settled types: the ABI, then
    /// the inputs and the output, regions erased (rustc compares `inputs_and_output` after
    /// `normalize_erasing_late_bound_regions`). Runs after the end sequence, before writeback.
    pub(crate) fn tail_call_signatures(&mut self) -> Result<(), Stop> {
        if self.errors > 0 {
            return Ok(());
        }
        let Some(first) = self.deferred.tail_calls.first().map(|call| call.at) else { return Ok(()) };
        let Some((own_inputs, own_output)) = self.own_sig else {
            return Err(CheckError::Malformed(Malformed::TailCallee(first)).into());
        };
        let own_abi = match self.reads.fn_sig(self.body.owner)? {
            Some(sig) => sig.header.abi,
            None => return Err(CheckError::Malformed(Malformed::TailCallee(first)).into()),
        };
        let mut calls = crate::scratch_vec(self.alloc);
        blaze_own::swap_linear(&mut *calls, &mut self.deferred.value_mut().tail_calls);
        for c in calls.iter() {
            let code = if c.abi != own_abi {
                DiagCode::BecomeAbi
            } else if !self.same_sig(own_inputs, own_output, c.inputs, c.output)? {
                DiagCode::BecomeSignature
            } else {
                continue;
            };
            let expected = self.sig_as_fn_ptr(own_inputs, own_output, own_abi)?;
            let found = self.sig_as_fn_ptr(c.inputs, c.output, c.abi)?;
            self.diag(code, At::Expr(c.at), About::types(expected, found));
        }
        blaze_own::swap_linear(&mut *calls, &mut self.deferred.value_mut().tail_calls);
        Ok(())
    }

    /// A signature as the fn pointer type a finding shows.
    fn sig_as_fn_ptr(&mut self, inputs: TyList, output: Ty, abi: Abi) -> Result<Ty, Stop> {
        let mut all = crate::scratch_vec::<Ty>(self.alloc);
        let n = self.ty.list_len(inputs);
        with alloc = self.alloc {
            for i in 0..n {
                all.try_push(self.ty.list_get(inputs, i)).map_err(|r| table_alloc(r.why))?;
            }
            all.try_push(output).map_err(|r| table_alloc(r.why))?;
        }
        let l = self.mk_list(&all)?;
        self.mk(TyView::FnPtr(l, FnPtrHeader { abi, ..FnPtrHeader::RUST }))
    }

    /// Whether two signatures are the same types, input by input and then the output.
    fn same_sig(&mut self, a_inputs: TyList, a_output: Ty, b_inputs: TyList, b_output: Ty) -> Result<bool, Stop> {
        let n = self.ty.list_len(a_inputs);
        if n != self.ty.list_len(b_inputs) {
            return Ok(false);
        }
        for i in 0..n {
            let x = self.ty.list_get(a_inputs, i);
            let y = self.ty.list_get(b_inputs, i);
            if !self.same_erased(x, y)? {
                return Ok(false);
            }
        }
        self.same_erased(a_output, b_output)
    }

    /// Whether `a` and `b` are one type, level by level through their views (which hold no
    /// regions: typeck erases them), each variable resolved as it is met.
    fn same_erased(&mut self, a: Ty, b: Ty) -> Result<bool, Stop> {
        let alloc: Alloc<'a> = self.alloc;
        let mut work = crate::scratch_vec::<(Ty, Ty)>(alloc);
        let mut xs = crate::scratch_vec::<Ty>(alloc);
        let mut ys = crate::scratch_vec::<Ty>(alloc);
        with alloc = alloc { work.try_push((a, b)) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0u32;
        while let Some((x, y)) = work.pop() {
            steps += 1;
            if steps > MOST_SIG_STEPS {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            let (vx, vy) = (self.view(x), self.view(y));
            if head(vx) != head(vy) {
                return Ok(false);
            }
            xs.clear();
            ys.clear();
            let remaining = blaze_own::blaze_int::idx(MOST_SIG_STEPS - steps).saturating_sub(work.len());
            self.bounded_ty_children(vx, &mut xs, remaining)?;
            self.bounded_ty_children(vy, &mut ys, remaining)?;
            if xs.len() != ys.len() {
                return Ok(false);
            }
            with alloc = alloc { work.try_extend_from_iter(xs.iter().copied().zip(ys.iter().copied())) }
                .map_err(table_alloc)?;
        }
        Ok(true)
    }
}
