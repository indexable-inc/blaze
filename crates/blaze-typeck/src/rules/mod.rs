//! The rules: one file per family of nodes, each naming at its top the rustc file it follows
//! (rustc's order of inference is the specification) and the Relax file that maps it
//! (`/Volumes/Projects/ref-relax/relax/libs/relax/types/src`). This file dispatches a frame to
//! its rule and holds what several rules share: argument checking and the `rvalue_hint`.

use blaze_own::{Alloc, Vec};
use blaze_zir::FnMode;

use crate::body::Expr;
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Stop};
use crate::ids::{ExprId, ItemKey, Mutbl};
use crate::machine::{Expectation, Flow, Frame, Machine, Then};
use crate::portable::PNode;
use crate::ty::{Ty, TyList, TyView, TypeCtx};
use crate::world::{ImplPolarity, Reads, Shape, World};

/// Cap speculative reservations from input sizes. Vectors may grow as elements are validated.
pub(super) const MAX_INITIAL_CAPACITY: usize = 1024;

pub(crate) mod adt;
pub(crate) mod alias_path;
pub(crate) mod args_inline;
pub(crate) mod assoc_args;
pub(crate) mod async_fmt;
pub(crate) mod await_impl;
pub(crate) mod async_fn;
pub(crate) mod block;
pub(crate) mod builtin_ops;
pub(crate) mod c_variadic;
#[cfg(test)]
mod c_variadic_tests;
pub(crate) mod call;
pub(crate) mod capability;
pub(crate) mod cast;
pub(crate) mod closure;
pub(crate) mod coerce;
pub(crate) mod coerce_lub;
pub(crate) mod coerce_nested;
pub(crate) mod coerce_interior;
pub mod comptime_types;
pub mod checked_arith;
pub mod effect_row;
mod termination;
pub mod named_args;
pub mod compute_contracts;
pub(crate) mod const_check;
pub mod const_requires;
pub mod const_try;
pub mod context;
#[cfg(feature = "contracts")]
pub mod contracts;
pub(crate) mod control;
pub(crate) mod coroutine;
pub(crate) mod cost;
pub(crate) mod do_expr;
#[cfg(feature = "typed-lints")]
pub(crate) mod dispatch;
#[cfg(all(test, feature = "typed-lints"))]
mod dispatch_tests;
#[cfg(feature = "typed-lints")]
mod clippy_lints;
#[cfg(feature = "typed-lints")]
mod wave2_lints;
#[cfg(feature = "typed-lints")]
mod rustc_lints;
pub mod drop_with;
pub(crate) mod expect_inputs;
pub mod explicit_variance;
pub(crate) mod fallback;
pub(crate) mod field;
pub mod immovable;
pub(crate) mod impl_sig;
pub(crate) mod legacy_const;
pub(crate) mod lit_path;
#[cfg(feature = "machine-check")]
pub mod machine_check;
pub(crate) mod match_exhaust;
pub(crate) mod method;
pub(crate) mod obligation_site;
pub(crate) mod mut_places;
pub(crate) mod op;
pub(crate) mod opaque_def;
pub mod out_init;
pub(crate) mod pat;
pub mod pattern_domain;
pub mod pod_check;
pub(crate) mod promote;
pub mod pure_inline;
pub(crate) mod qpath_defaults;
pub mod record_layout;
pub mod region_escape;
pub(crate) mod reify;
pub(crate) mod row_poly;
pub(crate) mod rpitit_use;
pub(crate) mod self_path;
pub mod semantic_lints;
pub mod smartcast;
pub mod soa_bounds;
pub(crate) mod tail_call;
pub(crate) mod target_feature;
pub mod union_try;
pub mod unsafe_contracts;
pub(crate) mod unsafety;
pub mod suggest;
pub mod uniformity;
pub(crate) mod using_regions;
pub mod verified_by;
pub mod view_types;
mod wildcard_enum_match;
pub(crate) mod writeback;

#[derive(Clone, Copy)]
enum AdtMarker {
    Drop(ItemKey),
    Try(ItemKey),
    NegativeFreeze(ItemKey),
}

#[derive(Clone, Copy)]
enum HeaderPolicy {
    Promotion,
    Exact,
    Pod,
}

/// A by-value capture must keep the receiver of either destructor intact. Use
/// the conservative nominal lookup, including blanket contextual destructors.
pub(crate) fn has_capture_destructor<W: World>(
    reads: &mut Reads<'_, '_, W>,
    adt: ItemKey,
    tr: ItemKey,
) -> Result<bool, Stop> {
    has_adt_marker(reads, adt, AdtMarker::Drop(tr), HeaderPolicy::Promotion)
}

/// Explicit impls only. Drop glue in a field says nothing about the ADT's own destructor.
/// Promotion rejects missing headers and blanket candidates, and propagates malformed
/// self types. Exact requires a nominal match and propagates malformed self types.
/// Pod counts only readable, exact nominal matches. All propagate cold reads.
fn has_adt_marker<W: World>(
    reads: &mut Reads<'_, '_, W>,
    adt: ItemKey,
    marker: AdtMarker,
    policy: HeaderPolicy,
) -> Result<bool, Stop> {
    let (tr, positive) = match marker {
        AdtMarker::Drop(tr) | AdtMarker::Try(tr) => (tr, true),
        AdtMarker::NegativeFreeze(tr) => (tr, false),
    };
    for &imp in reads.impls_of(tr, Shape::Adt(adt))? {
        let Some(h) = reads.impl_header(imp)? else {
            if matches!(policy, HeaderPolicy::Promotion) {
                return Ok(true);
            }
            continue;
        };
        if h.trait_ != Some(tr) || (h.polarity == ImplPolarity::Positive) != positive {
            continue;
        }
        match h.types.node(h.self_ty) {
            Ok(PNode::Adt(k, _)) if k == adt => return Ok(true),
            Ok(PNode::Param(_)) if matches!(policy, HeaderPolicy::Promotion) => return Ok(true),
            Err(e) if matches!(policy, HeaderPolicy::Promotion | HeaderPolicy::Exact) => return Err(e.into()),
            Ok(_) | Err(_) => {}
        }
    }
    Ok(false)
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// One step of `e`'s rule (`check_expr_kind`).
    pub(crate) fn expr_rule(&mut self, mut f: Frame, e: ExprId, expr: Expr) -> Result<Flow, Stop> {
        // These three rules reserve f.c for the enclosing const depth. A deferred
        // body starts fresh, but can itself contain another inline const.
        let boundary = matches!(expr, Expr::Closure { .. } | Expr::AsyncBlock { .. } | Expr::ConstBlock { .. });
        if boundary && f.state == 0 {
            f.c = self.const_block_depth;
            self.const_block_depth = if matches!(expr, Expr::ConstBlock { .. }) {
                f.c.checked_add(1).ok_or(CheckError::Limit(Limit::Frames))?
            } else {
                0
            };
        }
        // Both logical modes see immutable runtime snapshots. Check the operation itself, even
        // when the target is a destructuring assignment with no individual place.
        if f.state == 0 && self.mode != FnMode::Exec && matches!(
            expr,
            Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::OutRef { .. } | Expr::Asm { .. }
            | Expr::Ref { mutbl: Mutbl::Mut, .. } | Expr::RawRef { mutbl: Mutbl::Mut, .. }
        ) && !(self.mode == FnMode::Proof && self.logical_mutation_allowed(expr)?) {
            self.diag(DiagCode::ModeMutation, At::Expr(e), About::Rule {
                rule: "blaze.verify.mutation",
                says: "Specifications cannot mutate places. Proofs may mutate only logical storage. Neither may execute assembly.",
            });
        }
        let track = self.body.blaze_edition.is_some() && self.mode == FnMode::Exec;
        if f.state == 0 && matches!(expr, Expr::Let { .. } | Expr::Match { .. })
            && self.body.is_pattern_expr(e).is_some()
        {
            if !self.body.package_edition().allows_is_pattern_expr() {
                self.diag(DiagCode::Mismatch, At::Expr(e), About::Rule {
                    rule: "blaze.is-pattern",
                    says: "This edition does not support expression pattern tests.",
                });
            }
            // The generated true/false arms have an intrinsic result type, even
            // when the surrounding expression expects a wider union.
            f.expect = Expectation::HasType(self.common.bool_);
        }
        let deferred = matches!(expr, Expr::Closure { .. } | Expr::AsyncBlock { .. } | Expr::Defer(_));
        // Deferred code may run much later or repeatedly, with different captures.
        if track && deferred && f.state == 0 {
            self.smartcast_env.invalidate_aliases();
        }
        let flow = match expr {
            Expr::Missing => Ok(Flow::Done(self.common.err)),
            Expr::Lit(lit) => self.expr_lit(f, e, lit),
            Expr::Local(p) => {
                if self.mode == FnMode::Exec && self.ghost_binding(p) {
                    let ty = self.checked_local_ty(p)?;
                    self.diag(DiagCode::ModeRead, At::Expr(e), About::found(ty));
                    return Ok(Flow::Done(self.common.err));
                }
                Ok(Flow::Done(self.snapshot_local(p)?))
            }
            Expr::Path(path) => self.expr_path(f.expect, e, path),
            Expr::Paren(inner) => self.expr_paren(f, inner),
            Expr::Block { stmts, tail, scope: _ } => self.expr_block(f, e, stmts, tail),
            Expr::If { cond, then, else_ } => self.expr_if(f, e, cond, then, else_),
            Expr::Let { pat, init } => self.expr_let(f, pat, init),
            Expr::Match { scrutinee, arms } => self.expr_match(f, e, scrutinee, arms),
            Expr::Loop { body } => self.expr_loop(f, e, body),
            Expr::Break { value, target } => self.expr_break(f, e, value, target),
            Expr::Continue { target: _ } => Ok(Flow::Done(self.common.never)),
            Expr::Return { value } => self.expr_return(f, e, value),
            Expr::Become { value } => self.expr_become(f, e, value),
            Expr::Call { callee, args } => self.expr_call(f, e, callee, args),
            Expr::MethodCall { receiver, name, generic_args, args, scope } => {
                self.expr_method_call(f, e, receiver, name, generic_args, args, scope)
            }
            Expr::Field { base, name } => self.expr_field(f, e, base, name),
            Expr::TupleField { base, index } => self.expr_tuple_field(f, e, base, index),
            Expr::Unary { op, operand } => self.expr_unary(f, e, op, operand),
            Expr::Binary { op, lhs, rhs } => self.expr_binary(f, e, op, lhs, rhs),
            Expr::Assign { lhs, rhs } => self.expr_assign(f, e, lhs, rhs),
            Expr::AssignOp { op, lhs, rhs } => self.expr_assign_op(f, e, op, lhs, rhs),
            Expr::Ref { mutbl, operand } => self.expr_ref(f, e, mutbl, operand),
            Expr::Cast { operand, ty } => self.expr_cast(f, e, operand, ty),
            Expr::Tuple { elems } => self.expr_tuple(f, e, elems),
            Expr::Array { elems } => self.expr_array(f, e, elems),
            Expr::Repeat { elem, len, count } => self.expr_repeat(f, e, elem, len, count),
            Expr::Struct { path, fields, base } => self.expr_struct(f, e, path, fields, base),
            Expr::Record { fields, base } => self.expr_record(f, e, fields, base),
            Expr::Index { base, index } => self.expr_index(f, e, base, index),
            Expr::Closure { params, param_tys, ret, body, is_async, .. } => {
                if is_async && f.state == 0 {
                    self.deny_edition_async(At::Expr(e));
                }
                self.expr_closure(f, e, params, param_tys, ret, body, is_async)
            }
            Expr::FormatArgs { args, uses } => self.expr_format_args(f, e, args, uses),
            Expr::Await(operand) => self.expr_await(f, e, operand),
            Expr::Do(operand) => self.expr_do(f, e, operand),
            Expr::Defer(body) => self.expr_defer(f, e, body),
            Expr::AsyncBlock { body, capture } => self.expr_async_block(f, e, body, capture),
            Expr::Underscore => self.expr_underscore(e),
            Expr::OffsetOf { ty, fields } => self.expr_offset_of(e, ty, fields),
            Expr::RawRef { mutbl, operand } => self.expr_raw_ref(f, e, mutbl, operand),
            Expr::OutRef { operand } => self.expr_out_ref(f, e, operand),
            Expr::ConstBlock { stmts, tail, scope: _ } => self.expr_block(f, e, stmts, tail),
            Expr::Asm { operands, options, arch, .. } => self.expr_asm(f, operands, arch, options),
        }?;
        if boundary && matches!(flow, Flow::Done(_)) {
            self.const_block_depth = f.c;
        }
        if track && matches!(flow, Flow::Done(_)) {
            // An argument or RHS may have re-established facts after the initial kill.
            // Calls can mutate captures or escaped pointers, even without a visible &mut.
            // Overloaded operators and indexing are calls too.
            if deferred || self.has_callee(e) || matches!(expr, Expr::Call { .. } | Expr::MethodCall { .. }
                | Expr::Asm { .. } | Expr::Await(_))
            {
                self.smartcast_env.invalidate_aliases();
            } else if let Expr::Assign { lhs, .. } | Expr::AssignOp { lhs, .. } = expr {
                self.smartcast_on_assign(lhs)?;
            } else if let Expr::Ref { mutbl: Mutbl::Mut, operand }
                | Expr::RawRef { mutbl: Mutbl::Mut, operand } | Expr::OutRef { operand } = expr
            {
                self.smartcast_on_borrow(Mutbl::Mut, operand)?;
            }
            // Shared borrows keep the proof alive but still address the original storage.
            if let Flow::Done(ty) = flow {
                if matches!(expr, Expr::Local(_) | Expr::Field { .. } | Expr::TupleField { .. }) {
                    return Ok(Flow::Done(self.smartcast_value_ty(e, ty, f.expect.only_has_type())?));
                }
            }
        }
        Ok(flow)
    }

    /// Whether `t`'s struct tail is an unsized built-in (`str`, `[T]`, `dyn ..`, or `extern type`).
    pub(crate) fn is_unsized_tail(&mut self, t: Ty) -> Result<bool, Stop> {
        // Follow the actual tail first: a non-tail field can make the product
        // unsized, and even a sized tuple must respect the tail depth limit.
        let tail = self.struct_tail(t)?;
        if self.ty.prop_state(tail, blaze_ty::Prop::IS_SIZED) == blaze_ty::PropState::True {
            return Ok(false);
        }
        // A pattern or structural union can inherit a negative fact without
        // itself being one of the built-ins that produce an unsized hint.
        Ok(matches!(self.ty.view(tail), TyView::Str | TyView::Slice(_) | TyView::Dynamic(_) | TyView::Foreign(_)))
    }

    /// `Expectation::rvalue_hint`: an unsized expected type is only a hint. rustc
    /// (expectation.rs `rvalue_hint`) matches the type's STRUCT TAIL (`struct_tail_raw`):
    /// `ty::Slice | ty::Str | ty::Dynamic` give `ExpectRvalueLikeUnsized`. So a struct whose last
    /// field is unsized is a hint too. turso core/btree_dump.rs:51 is `Ok(Arc::new(RwLock::new(
    /// cursor)))` returning `Arc<RwLock<dyn InternalVirtualTableCursor>>`. `Arc::new`'s input,
    /// from the expected output, is `lock_api::RwLock<RawRwLock, dyn ..>`, whose tail (`data:
    /// UnsafeCell<T>`, `value: T`) is the object. Taken as `HasType`, it bound `T` to it: E0308
    /// at `RwLock::new(cursor)` and E0277 "`dyn ..: Sized`". As the hint, `T` is
    /// `RwLock<RawRwLock, BtreeDumpCursor>`, and the `Arc` coerces after (`CoerceUnsized`).
    pub(crate) fn rvalue_hint(&mut self, t: Ty) -> Result<Expectation, Stop> {
        Ok(if self.is_unsized_tail(t)? { Expectation::RvalueLikeUnsized(t) } else { Expectation::HasType(t) })
    }

    /// The type's struct tail (rustc's `struct_tail_raw`): a struct's last field at its
    /// arguments, a tuple's last element, again until neither. An enum, a union, a struct with
    /// no fields and every other type is its own tail. Bounded: a tail deeper than
    /// [`Self::TAIL_DEPTH`] structs is refused by name (rustc's recursion limit, E0275's class).
    pub(crate) fn struct_tail(&mut self, t: Ty) -> Result<Ty, Stop> {
        let mut t = self.ty.shallow_resolve(t);
        for _ in 0..Self::TAIL_DEPTH {
            let view = self.ty.view(t);
            let next = if let TyView::Tuple(l) | TyView::Record(_, l) = view {
                match self.ty.list_len(l) {
                    0 => return Ok(t),
                    n => self.ty.list_get(l, n - 1),
                }
            } else if let TyView::Adt(k, args) = view {
                let Some(adt) = self.reads.adt(k)? else { return Ok(t) };
                if adt.kind != crate::world::AdtKind::Struct {
                    return Ok(t);
                }
                let Some(v) = adt.variants.first() else { return Ok(t) };
                let Some(last) = adt.checked_fields(v)?.last().copied() else { return Ok(t) };
                self.lower(adt.types, last.ty, crate::machine::Lower::Args(args), crate::ty::Cause::Body)?
            } else {
                return Ok(t);
            };
            t = self.ty.shallow_resolve(next);
        }
        Err(crate::error::CheckError::Unported("a struct tail deeper than 64 structs (rustc's recursion limit)").into())
    }

    /// How many structs [`Self::struct_tail`] goes through.
    const TAIL_DEPTH: u32 = 64;

    /// `Expectation::adjust_for_branches`: an expected type that is still a variable, or a
    /// castable target (`if c { 8 } else { x } as u64`), is no expectation for the branches.
    pub(crate) fn adjust_for_branches(&mut self, ex: Expectation) -> Expectation {
        match ex {
            Expectation::HasType(t) => {
                let t = self.ty.shallow_resolve(t);
                if self.is_ty_var(t) { Expectation::None } else { Expectation::HasType(t) }
            }
            Expectation::RvalueLikeUnsized(t) => Expectation::RvalueLikeUnsized(t),
            Expectation::Castable(_) | Expectation::None => Expectation::None,
        }
    }

    /// `Expectation::coercion_target_type`: the expected type, or a fresh variable.
    pub(crate) fn coercion_target(&mut self, ex: Expectation) -> Result<Ty, Stop> {
        match ex.only_has_type() {
            Some(t) => Ok(t),
            None => self.fresh(),
        }
    }

    /// The next argument of `check_argument_types`, in rustc's two passes: every argument that
    /// is not a closure, then (after a selection) the closures, each checked with the formal
    /// input as its hint and coerced to it with two-phase borrows allowed.
    ///
    /// `f.l` holds the formal inputs, `f.a` the next index, `f.b` the pass. Returns `true` when
    /// it pushed an argument (the frame resumes at `state`), `false` when all are checked.
    pub(crate) fn next_arg(&mut self, mut f: Frame, args: &[ExprId], state: u8) -> Result<bool, Stop> {
        let formals = self.ty.list_len(f.l);
        // Two passes over the arguments at most.
        for _ in 0..2 {
            while let Some(&arg) = args.get(blaze_own::blaze_int::idx(f.a)) {
                let i = f.a;
                f.a = i.checked_add(1).ok_or(CheckError::Limit(Limit::Table))?;
                let is_closure = matches!(self.body.expr(arg)?, Expr::Closure { .. });
                if is_closure != (f.b == 1) {
                    continue;
                }
                let formal = if i < formals { self.ty.list_get(f.l, i) } else { self.common.err };
                // An unsized input the call's expected type gave is the argument's hint; it is
                // still coerced to the formal (rustc `check_argument_types`: `coerced_ty =
                // expectation.only_has_type().unwrap_or(formal_input_ty)`).
                let expect = match self.take_unsized_arg_hint(arg) {
                    Some(t) => Expectation::RvalueLikeUnsized(t),
                    None => self.rvalue_hint(formal)?,
                };
                self.resume(f, state)?;
                self.push_expr(arg, expect, Then::Coerce { to: formal, two_phase: true })?;
                return Ok(true);
            }
            if f.b == 1 {
                return Ok(false);
            }
            f.b = 1;
            f.a = 0;
            self.select()?;
        }
        Ok(false)
    }

    /// Starts argument checking for a callee with `inputs`: reports a wrong count (E0061),
    /// then checks the arguments. `Flow::Done(output)` when there are none to check.
    pub(crate) fn start_args(
        &mut self,
        mut f: Frame,
        e: ExprId,
        args: &[ExprId],
        inputs: TyList,
        output: Ty,
        state: u8,
        count_checked: bool,
    ) -> Result<Flow, Stop> {
        let got = crate::table_index(args.len())?;
        if count_checked && self.ty.list_len(inputs) != got {
            let count = crate::diag::About::Count { expected: self.ty.list_len(inputs), got, found: None };
            self.diag(crate::diag::DiagCode::ArgCount, crate::diag::At::Expr(e), count);
        }
        f.l = inputs;
        f.u = output;
        f.a = 0;
        f.b = 0;
        if self.next_arg(f, args, state)? { Ok(Flow::Wait) } else { Ok(Flow::Done(output)) }
    }

    /// The types of a list's elements, all the error type: the inputs of a callee that failed.
    pub(crate) fn err_list(&mut self, n: usize) -> Result<TyList, Stop> {
        if u32::try_from(n).is_err() {
            return Err(CheckError::Limit(Limit::Table).into());
        }
        let mut v: Vec<Ty, Alloc<'a>> = Vec::with_capacity_in(n.min(MAX_INITIAL_CAPACITY), self.alloc);
        v.resize(n, self.common.err);
        self.mk_list(&v)
    }
}
