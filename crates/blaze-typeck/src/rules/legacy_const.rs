//! Calls of a fn under `#[rustc_legacy_const_generics(i, ..)]`: stdarch's intrinsics, declared
//! `#[rustc_legacy_const_generics(1)] pub fn vget_lane_u64<const IMM5: i32>(v: uint64x1_t) -> u64`
//! and called as C's intrinsics are, `vget_lane_u64(v, 0)` (hashbrown's `Group::match_full`).
//!
//! The rule, from rustc (rustc_ast_lowering/src/expr.rs `lower_legacy_const_generics`, reached
//! from `ExprKind::Call` when rustc_resolve's `legacy_const_generic_args` names the callee): a
//! call whose callee is a plain path (no qualified self) to such a fn, whose last segment writes
//! no generic arguments, is the call `f::<{a_i}, ..>(rest..)`: the argument at each listed
//! position is taken out of the value arguments and becomes, in argument order, the fn's next
//! own const generic argument, an anonymous constant. A callee written with `::<..>`, through
//! parentheses or a reference, or a call with fewer arguments than a listed position, is
//! checked as written (and a wrong count is E0061 there). The attribute's own checks (one index
//! per generic parameter, only const generics, only on a free fn) are blaze-diagnostics'
//! (checks/attrs/check.rs `legacy_const_generics`).
//!
//! Here the arguments stay where they are written, so every expression of the body is typed:
//! the formal inputs get the const parameter's declared type at each listed position
//! ([`Machine::legacy_const_inputs`]), so the count matches and the argument is coerced to that
//! type as a value argument would be; once every argument is typed, each one's constant is the
//! const generic argument ([`Machine::bind_legacy_consts`]), and the record's callee is
//! `vget_lane_u64::<0>`. The code builder passes only the arguments at the other positions.
//!
//! The constant of an argument: an integer literal's value (`BodyView::call_arg_ints`, the
//! lowering's), `-` of one at a fixed-width signed type, `true`/`false`, a const parameter of
//! the body's item, or a constant item with no generics. Any other constant expression (a
//! block, arithmetic, a `const fn` call) is an anonymous constant of the body, valued by the
//! lowering's caller, the one home of written constants (`crate::zir` `Types::legacy_term`,
//! `BodyView::legacy_args`): its term, or a hole with the gap listed. A caller that resolves no
//! names gives none, and that argument is refused by name. A value that is no constant (a
//! local) is E0435 in rustc, a named gap here too until the checker has that code.

use crate::body::{Expr, Lit, UnOp};
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, IntTy, ItemKey};
use crate::machine::{Lower, Machine};
use crate::ty::{Cause, Ty, TyList, TyView, TypeCtx};
use crate::world::{Def, FnSig, World};
use blaze_own::cap::Vec;

/// The bits of `-value` at the signed type `t`, two's complement in its width (as consteval
/// writes a const value, little-endian in the low bits). `None` for `isize`, whose width is the
/// target's.
fn negated_bits(t: IntTy, value: u128) -> Option<u128> {
    let width = match t {
        IntTy::I8 => 8,
        IntTy::I16 => 16,
        IntTy::I32 => 32,
        IntTy::I64 => 64,
        IntTy::I128 => 128,
        IntTy::Bits(w) => u32::from(w.get()),
        IntTy::Isize => return None,
    };
    let neg = value.wrapping_neg();
    Some(if width == 128 { neg } else { neg & (1u128.checked_shl(width)? - 1) })
}

impl<'w, 'a, W: World, C: TypeCtx> Machine<'_, 'w, '_, 'a, W, C> {
    /// The signature of fn `k` when the call of it through `callee` with `n` arguments passes
    /// const generics by position (module doc): `k` lists positions, `callee` is a plain path
    /// whose last segment writes no arguments, every position is distinct and below `n`, and
    /// each of the first (number of positions) own parameters of `k` is a const parameter.
    /// On success, `positions` holds the validated indices in argument order.
    fn legacy_sig(
        &mut self,
        callee: ExprId,
        k: ItemKey,
        n: usize,
        positions: &mut Vec<u32>,
    ) -> Result<Option<FnSig<'w>>, Stop> {
        positions.clear();
        let Some(sig) = self.reads.fn_sig(k)? else { return Ok(None) };
        let listed = sig.legacy_const_generics;
        if listed.is_empty() {
            return Ok(None);
        }
        let Expr::Path(p) = self.body.expr(callee)? else { return Ok(None) };
        let path = self.body.path(p)?;
        if path.anchor.is_some() || path.lang.is_some() {
            return Ok(None);
        }
        let segs = self.body.segment_list(path.segments)?;
        match segs.last() {
            Some(last) if !last.has_args => {}
            Some(_) | None => return Ok(None),
        }
        // The path itself names `k` (not a value whose type derefs to it).
        if !self.defs.iter().any(|(at, def)| matches!(at, At::Expr(y) if *y == callee) && *def == Def::Fn(k)) {
            return Ok(None);
        }
        let count = crate::table_index(listed.len())?;
        let total = sig.explicit_input_count().checked_add(listed.len()).ok_or(CheckError::Limit(Limit::Table))?;
        if count > sig.own_count || listed.len() > n || listed.iter().any(|&i| crate::u32_to_usize(i) >= n.min(total)) {
            return Ok(None);
        }
        // Const parameters follow argument order, independent of attribute order.
        with alloc = self.alloc { positions.try_extend_from_slice(listed) }.map_err(table_alloc)?;
        positions.sort_unstable();
        if positions.iter().zip(positions.iter().skip(1)).any(|(a, b)| a == b) {
            return Ok(None);
        }
        let consts = self.reads.const_params(k)?;
        let end = sig.parent_count.checked_add(count).ok_or(CheckError::Limit(Limit::Table))?;
        if (sig.parent_count..end).any(|index| consts.type_of(index).is_none()) {
            return Ok(None);
        }
        Ok(Some(sig))
    }

    /// The declared type of `k`'s own const parameter `r` (its `r`th own parameter).
    fn legacy_param_ty(&mut self, k: ItemKey, sig: &FnSig<'w>, r: u32, cause: Cause) -> Result<Ty, Stop> {
        let consts = self.reads.const_params(k)?;
        let index = sig.parent_count.checked_add(r).ok_or(CheckError::Limit(Limit::Table))?;
        let Some(pt) = consts.type_of(index) else {
            let site = crate::error::ParamSite::ConstParamType { owner: k };
            return Err(CheckError::Malformed(crate::error::Malformed::Param { index, args: 0, site }).into());
        };
        let empty = self.mk_list(&[])?;
        self.lower(consts.types, pt, Lower::Args(empty), cause)
    }

    /// The formal inputs of a call of fn item `k` through `callee` with `n` arguments: for a
    /// call that passes const generics by position ([`Self::legacy_sig`]), `inputs` with the
    /// declared type of the matching const parameter inserted at each listed position;
    /// otherwise `inputs` as they are.
    pub(crate) fn legacy_const_inputs(&mut self, callee: ExprId, k: ItemKey, inputs: TyList, n: usize) -> Result<TyList, Stop> {
        let mut positions = crate::scratch_vec::<u32>(self.alloc);
        let Some(sig) = self.legacy_sig(callee, k, n, &mut positions)? else { return Ok(inputs) };
        let count = crate::table_index(positions.len())?;
        let total = self.ty.list_len(inputs).checked_add(count).ok_or(CheckError::Limit(Limit::Table))?;
        let mut all = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { all.try_reserve(crate::u32_to_usize(total).min(super::MAX_INITIAL_CAPACITY)) }.map_err(table_alloc)?;
        let mut r = 0u32;
        for i in 0..total {
            let t = if positions.get(crate::u32_to_usize(r)) == Some(&i) {
                let ty = self.legacy_param_ty(k, &sig, r, Cause::Expr(callee))?;
                r += 1;
                ty
            } else {
                let index = i - r;
                if index >= self.ty.list_len(inputs) {
                    return Err(CheckError::Malformed(Malformed::List { column: "legacy inputs", start: index, len: 1 }).into());
                }
                self.ty.list_get(inputs, index)
            };
            with alloc = self.alloc { all.try_push(t) }.map_err(|r| table_alloc(r.why))?;
        }
        self.mk_list(&all)
    }

    /// After every argument of call `e` (callee `callee`) is typed: for a call that passes const
    /// generics by position, each listed argument's constant ([`Self::legacy_term`]) is unified
    /// with the callee's matching const generic argument (a const variable the path made), so
    /// the record's callee holds the value (`vget_lane_u64::<0>`).
    pub(crate) fn bind_legacy_consts(&mut self, e: ExprId, callee: ExprId, args: &[ExprId]) -> Result<(), Stop> {
        let Some((k, fargs)) = self.last_callee(e) else {
            return Ok(());
        };
        let mut positions = crate::scratch_vec::<u32>(self.alloc);
        let Some(sig) = self.legacy_sig(callee, k, args.len(), &mut positions)? else { return Ok(()) };
        for (r, &i) in (0..sig.own_count).zip(positions.iter()) {
            let &arg = args.get(crate::u32_to_usize(i)).ok_or(CheckError::Malformed(Malformed::List {
                column: "legacy arguments", start: i, len: 1,
            }))?;
            let index = sig.parent_count.checked_add(r).ok_or(CheckError::Limit(Limit::Table))?;
            if index >= self.ty.list_len(fargs) {
                let site = crate::error::ParamSite::ExplicitArgs { item: k };
                let args_len = self.ty.list_len(fargs);
                return Err(CheckError::Malformed(crate::error::Malformed::Param { index, args: args_len, site }).into());
            }
            let param = self.ty.list_get(fargs, index);
            let declared = self.legacy_param_ty(k, &sig, r, Cause::Expr(arg))?;
            let term = self.legacy_term(arg, declared)?;
            if !self.unify(param, term)? {
                self.diag(DiagCode::Mismatch, At::Expr(arg), About::types(param, term));
            }
        }
        Ok(())
    }

    /// The constant of the argument `arg` at a listed position, as a const term of type `d`
    /// (module doc for the forms taken).
    fn legacy_term(&mut self, arg: ExprId, d: Ty) -> Result<Ty, Stop> {
        let x = self.unparen(arg)?;
        let node = self.body.expr(x)?;
        if let Expr::Lit(Lit::Int(_)) = node {
            let Some(v) = self.body.call_arg_int(x) else {
                return Err(CheckError::Unported("an integer literal passed as a legacy const generic whose value the lowering did not give (BodyView::call_arg_ints)").into());
            };
            self.mk(TyView::ConstValue { ty: d, bits: v })
        } else if let Expr::Lit(Lit::Bool(b)) = node {
            self.mk(TyView::ConstValue { ty: d, bits: u128::from(b) })
        } else if let Expr::Unary { op: UnOp::Neg, operand } = node {
            let o = self.unparen(operand)?;
            let (Expr::Lit(Lit::Int(_)), Some(v)) = (self.body.expr(o)?, self.body.call_arg_int(o)) else {
                return Err(CheckError::Unported("a negated legacy const generic argument that is no integer literal (an anonymous constant in a body)").into());
            };
            let TyView::Int(t) = self.view(d) else {
                // `-` of an unsigned (or any non-integer) value was refused where the `-` was
                // checked (rules/op.rs `expr_unary`, suite/neg_unsigned.rs).
                return Ok(self.common.err);
            };
            let Some(bits) = negated_bits(t, v) else {
                return Err(CheckError::Unported("a negative `isize` legacy const generic argument (its width is the target's)").into());
            };
            self.mk(TyView::ConstValue { ty: d, bits })
        } else if let Expr::Path(_) = node {
            match self.expr_def(x) {
                Some(Def::TyParam(j)) => self.mk(TyView::ConstParam(j)),
                Some(Def::Const(item)) if !self.const_args.iter().any(|c| c.0 == At::Expr(x)) => match self.reads.const_value(item)? {
                    Some(v) => self.mk(TyView::ConstValue { ty: d, bits: u128::from(v) }),
                    None => Err(CheckError::Unported("a constant passed as a legacy const generic whose value the world does not give").into()),
                },
                // A path that did not resolve as a value is reported where it is written.
                None => Ok(self.common.err),
                Some(Def::Fn(_) | Def::Const(_) | Def::Static(..) | Def::Ctor { .. } | Def::Adt(_) | Def::Trait(_)
                    | Def::Prim(_) | Def::SelfTy | Def::Alias(_)) => Err(CheckError::Unported("a legacy const generic argument naming a generic constant or no constant (rustc: E0435 or an anonymous constant)").into()),
            }
        } else if let Expr::Missing = node {
            Ok(self.common.err)
        } else {
            // An anonymous constant (rustc's `lower_legacy_const_generics`: `f(a, 32 - 12)` is
            // `f::<{ 32 - 12 }>(a)`; chacha20's neon `rotate_left!`), valued by the lowering's
            // caller at the parameter's type (`crate::zir` `Types::legacy_term`), keyed by the
            // argument as written. `lower_len` reads any lowered const term: a hole (a gap the
            // caller listed in `const_gaps`) is a fresh const variable. The caller unifies it
            // with the parameter (`bind_legacy_consts`).
            match self.body.legacy_arg(arg) {
                Some(t) => self.lower_len(t, At::Expr(arg)),
                None => Err(CheckError::Unported("a legacy const generic argument that is no literal, const parameter or constant (an anonymous constant in a body the lowering's caller did not value)").into()),
            }
        }
    }
}
