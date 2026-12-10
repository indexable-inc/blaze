//! Self-checked, zero-axiom Calculus of Inductive Constructions (CIC) prelude for
//! [`crate::lean_kernel::KernelEnv`].
//!
//! [`Prelude::install`] registers and kernel-checks every core logic type, `Bool`, `Nat`, `Word`,
//! `Outcome` (with CompCert/Alive2 `Outcome.Refines`), refinement predicates (`Pred.NonZero`,
//! `Pred.InRange`), polymorphic `List`, generic state-machine induction
//! (`Machine.invariant_all_runs`), and 43 constructive algebraic/boolean/bitwise/arithmetic
//! theorems directly via [`KernelEnv::check_decl`].
//!
//! Every theorem in this prelude is proved constructively with **zero axioms** (each passes
//! `env.verify_theorem(thm, &[])`) and round-trips cleanly through
//! [`KernelEnv::export_env`] / [`KernelEnv::load_export`].

use blaze_own::{AVec, Alloc};

use crate::lean_kernel::{Decl, ExprId, KernelEnv, KernelError, LevelId, NameId, RecRule};

/// Handles to every declaration registered by [`Prelude::install`].
#[derive(Clone, Copy, Debug)]
pub struct Prelude {
    // Core logic
    pub prop_true: NameId,
    pub true_intro: NameId,
    pub prop_false: NameId,
    pub false_rec: NameId,
    pub prop_not: NameId,
    pub prop_and: NameId,
    pub and_intro: NameId,
    pub and_left: NameId,
    pub and_right: NameId,
    pub prop_or: NameId,
    pub or_inl: NameId,
    pub or_inr: NameId,
    pub prop_iff: NameId,
    pub iff_intro: NameId,
    pub eq: NameId,
    pub eq_refl: NameId,
    pub eq_rec: NameId,
    pub eq_symm: NameId,
    pub eq_trans: NameId,
    pub eq_congr_arg: NameId,

    // Bool
    pub ty_bool: NameId,
    pub bool_false: NameId,
    pub bool_true: NameId,
    pub bool_rec: NameId,
    pub bool_not: NameId,
    pub bool_and: NameId,
    pub bool_or: NameId,
    pub bool_xor: NameId,
    pub bool_beq: NameId,
    pub bool_cond: NameId,

    // Nat
    pub ty_nat: NameId,
    pub nat_zero: NameId,
    pub nat_succ: NameId,
    pub nat_rec: NameId,
    pub nat_add: NameId,
    pub nat_sub: NameId,
    pub nat_mul: NameId,
    pub nat_ble: NameId,
    pub nat_blt: NameId,
    pub nat_beq: NameId,
    pub nat_le: NameId,
    pub nat_lt: NameId,

    // Word (machine value domain; constructive total definitions over Nat, 100% axiom-free)
    pub ty_word: NameId,
    pub word_mk: NameId,
    pub word_val: NameId,
    pub word_add: NameId,
    pub word_sub: NameId,
    pub word_mul: NameId,
    pub word_div: NameId,
    pub word_rem: NameId,
    pub word_and: NameId,
    pub word_or: NameId,
    pub word_xor: NameId,
    pub word_shl: NameId,
    pub word_shr: NameId,
    pub word_neg: NameId,
    pub word_not: NameId,
    pub word_eq: NameId,
    pub word_ne: NameId,
    pub word_lt: NameId,
    pub word_le: NameId,
    pub word_gt: NameId,
    pub word_ge: NameId,
    pub word_select: NameId,

    // Execution Outcome & Refinement (CompCert / Alive2)
    pub ty_outcome: NameId,
    pub outcome_ok: NameId,
    pub outcome_trap: NameId,
    pub outcome_ub: NameId,
    pub outcome_diverge: NameId,
    pub outcome_rec: NameId,
    pub outcome_refines: NameId,
    pub refines_refl: NameId,
    pub refines_trans: NameId,
    pub refines_ub: NameId,

    // Refinement predicates (for semproof / contracts)
    pub pred_non_zero: NameId,
    pub pred_in_range: NameId,

    // Generic List & State Machine Induction
    pub ty_list: NameId,
    pub list_nil: NameId,
    pub list_cons: NameId,
    pub list_rec: NameId,
    pub machine_invariant_all_runs: NameId,

    // Kernel-checked constructive algebraic/boolean/bitwise/arithmetic theorems (ZERO axioms!)
    pub thm_bool_not_not: NameId,
    pub thm_bool_and_true: NameId,
    pub thm_bool_and_false: NameId,
    pub thm_bool_or_true: NameId,
    pub thm_bool_or_false: NameId,
    pub thm_bool_xor_self: NameId,
    pub thm_bool_xor_false: NameId,
    pub thm_nat_add_zero: NameId,
    pub thm_nat_zero_add: NameId,
    pub thm_nat_add_comm: NameId,
    pub thm_nat_add_assoc: NameId,
    pub thm_nat_mul_zero: NameId,
    pub thm_nat_mul_one: NameId,
    pub thm_nat_sub_zero: NameId,
    pub thm_nat_sub_self: NameId,
    pub thm_word_add_zero: NameId,
    pub thm_word_zero_add: NameId,
    pub thm_word_add_comm: NameId,
    pub thm_word_add_assoc: NameId,
    pub thm_word_mul_zero: NameId,
    pub thm_word_mul_one: NameId,
    pub thm_word_sub_zero: NameId,
    pub thm_word_sub_self: NameId,
    pub thm_word_and_zero: NameId,
    pub thm_word_and_self: NameId,
    pub thm_word_or_zero: NameId,
    pub thm_word_or_self: NameId,
    pub thm_word_xor_zero: NameId,
    pub thm_word_xor_self: NameId,
    pub thm_word_select_true: NameId,
    pub thm_word_select_false: NameId,
    pub thm_word_select_same: NameId,
    pub thm_word_neg_neg: NameId,
    pub thm_word_not_not: NameId,
    pub thm_word_eq_refl: NameId,
    pub thm_word_eq_symm: NameId,
    pub thm_word_lt_irrefl: NameId,
    pub thm_word_rem_zero_mul_div: NameId,
}

impl Prelude {
    /// Install and kernel-check the entire zero-axiom CIC prelude into `env`.
    pub fn install<'a>(env: &mut KernelEnv<'a>) -> Result<Self, KernelError> {
        let logic = install_core_logic(env)?;
        let bools = install_bool(env, &logic)?;
        let nats = install_nat(env, &logic, &bools)?;
        let words = install_word(env, &logic, &bools, &nats)?;
        let outcomes = install_outcome(env, &logic, &words)?;
        let preds = install_preds(env, &logic, &bools, &words)?;
        let lists = install_list_and_machine(env, &logic)?;

        Ok(Self {
            prop_true: logic.prop_true,
            true_intro: logic.true_intro,
            prop_false: logic.prop_false,
            false_rec: logic.false_rec,
            prop_not: logic.prop_not,
            prop_and: logic.prop_and,
            and_intro: logic.and_intro,
            and_left: logic.and_left,
            and_right: logic.and_right,
            prop_or: logic.prop_or,
            or_inl: logic.or_inl,
            or_inr: logic.or_inr,
            prop_iff: logic.prop_iff,
            iff_intro: logic.iff_intro,
            eq: logic.eq,
            eq_refl: logic.eq_refl,
            eq_rec: logic.eq_rec,
            eq_symm: logic.eq_symm,
            eq_trans: logic.eq_trans,
            eq_congr_arg: logic.eq_congr_arg,

            ty_bool: bools.ty_bool,
            bool_false: bools.bool_false,
            bool_true: bools.bool_true,
            bool_rec: bools.bool_rec,
            bool_not: bools.bool_not,
            bool_and: bools.bool_and,
            bool_or: bools.bool_or,
            bool_xor: bools.bool_xor,
            bool_beq: bools.bool_beq,
            bool_cond: bools.bool_cond,

            ty_nat: nats.ty_nat,
            nat_zero: nats.nat_zero,
            nat_succ: nats.nat_succ,
            nat_rec: nats.nat_rec,
            nat_add: nats.nat_add,
            nat_sub: nats.nat_sub,
            nat_mul: nats.nat_mul,
            nat_ble: nats.nat_ble,
            nat_blt: nats.nat_blt,
            nat_beq: nats.nat_beq,
            nat_le: nats.nat_le,
            nat_lt: nats.nat_lt,

            ty_word: words.ty_word,
            word_mk: words.word_mk,
            word_val: words.word_val,
            word_add: words.word_add,
            word_sub: words.word_sub,
            word_mul: words.word_mul,
            word_div: words.word_div,
            word_rem: words.word_rem,
            word_and: words.word_and,
            word_or: words.word_or,
            word_xor: words.word_xor,
            word_shl: words.word_shl,
            word_shr: words.word_shr,
            word_neg: words.word_neg,
            word_not: words.word_not,
            word_eq: words.word_eq,
            word_ne: words.word_ne,
            word_lt: words.word_lt,
            word_le: words.word_le,
            word_gt: words.word_gt,
            word_ge: words.word_ge,
            word_select: words.word_select,

            ty_outcome: outcomes.ty_outcome,
            outcome_ok: outcomes.outcome_ok,
            outcome_trap: outcomes.outcome_trap,
            outcome_ub: outcomes.outcome_ub,
            outcome_diverge: outcomes.outcome_diverge,
            outcome_rec: outcomes.outcome_rec,
            outcome_refines: outcomes.outcome_refines,
            refines_refl: outcomes.refines_refl,
            refines_trans: outcomes.refines_trans,
            refines_ub: outcomes.refines_ub,

            pred_non_zero: preds.pred_non_zero,
            pred_in_range: preds.pred_in_range,

            ty_list: lists.ty_list,
            list_nil: lists.list_nil,
            list_cons: lists.list_cons,
            list_rec: lists.list_rec,
            machine_invariant_all_runs: lists.machine_invariant_all_runs,

            thm_bool_not_not: bools.thm_bool_not_not,
            thm_bool_and_true: bools.thm_bool_and_true,
            thm_bool_and_false: bools.thm_bool_and_false,
            thm_bool_or_true: bools.thm_bool_or_true,
            thm_bool_or_false: bools.thm_bool_or_false,
            thm_bool_xor_self: bools.thm_bool_xor_self,
            thm_bool_xor_false: bools.thm_bool_xor_false,

            thm_nat_add_zero: nats.thm_nat_add_zero,
            thm_nat_zero_add: nats.thm_nat_zero_add,
            thm_nat_add_comm: nats.thm_nat_add_comm,
            thm_nat_add_assoc: nats.thm_nat_add_assoc,
            thm_nat_mul_zero: nats.thm_nat_mul_zero,
            thm_nat_mul_one: nats.thm_nat_mul_one,
            thm_nat_sub_zero: nats.thm_nat_sub_zero,
            thm_nat_sub_self: nats.thm_nat_sub_self,

            thm_word_add_zero: words.thm_word_add_zero,
            thm_word_zero_add: words.thm_word_zero_add,
            thm_word_add_comm: words.thm_word_add_comm,
            thm_word_add_assoc: words.thm_word_add_assoc,
            thm_word_mul_zero: words.thm_word_mul_zero,
            thm_word_mul_one: words.thm_word_mul_one,
            thm_word_sub_zero: words.thm_word_sub_zero,
            thm_word_sub_self: words.thm_word_sub_self,
            thm_word_and_zero: words.thm_word_and_zero,
            thm_word_and_self: words.thm_word_and_self,
            thm_word_or_zero: words.thm_word_or_zero,
            thm_word_or_self: words.thm_word_or_self,
            thm_word_xor_zero: words.thm_word_xor_zero,
            thm_word_xor_self: words.thm_word_xor_self,
            thm_word_select_true: words.thm_word_select_true,
            thm_word_select_false: words.thm_word_select_false,
            thm_word_select_same: words.thm_word_select_same,
            thm_word_neg_neg: words.thm_word_neg_neg,
            thm_word_not_not: words.thm_word_not_not,
            thm_word_eq_refl: words.thm_word_eq_refl,
            thm_word_eq_symm: words.thm_word_eq_symm,
            thm_word_lt_irrefl: words.thm_word_lt_irrefl,
            thm_word_rem_zero_mul_div: words.thm_word_rem_zero_mul_div,
        })
    }

    /// Construct a `Nat` literal expression (`Literal::Nat(n)`), compatible with `lean_kernel`'s
    /// `Nat` literal iota reduction and `Nat.zero`/`Nat.succ` definitional equality.
    #[inline]
    pub fn mk_nat(&self, env: &mut KernelEnv<'_>, n: u64) -> ExprId {
        let _ = self.ty_nat;
        env.mk_lit_nat(n)
    }

    /// Construct `Bool.true` or `Bool.false`.
    #[inline]
    pub fn mk_bool(&self, env: &mut KernelEnv<'_>, b: bool) -> ExprId {
        let name = if b { self.bool_true } else { self.bool_false };
        env.mk_const(name, &[])
    }

    /// Construct `Word.mk <val>` for a machine word literal `val`.
    #[inline]
    pub fn mk_word_lit(&self, env: &mut KernelEnv<'_>, val: u64) -> ExprId {
        let n = self.mk_nat(env, val);
        let mk = env.mk_const(self.word_mk, &[]);
        env.mk_app(mk, n)
    }

    /// Construct `Eq.{level} ty lhs rhs`.
    #[inline]
    pub fn mk_eq(
        &self,
        env: &mut KernelEnv<'_>,
        level: LevelId,
        ty: ExprId,
        lhs: ExprId,
        rhs: ExprId,
    ) -> ExprId {
        let eq_c = env.mk_const(self.eq, &[level]);
        env.mk_apps(eq_c, &[ty, lhs, rhs])
    }

    /// Construct `Eq.refl.{level} ty x`.
    #[inline]
    pub fn mk_eq_refl(
        &self,
        env: &mut KernelEnv<'_>,
        level: LevelId,
        ty: ExprId,
        x: ExprId,
    ) -> ExprId {
        let refl_c = env.mk_const(self.eq_refl, &[level]);
        env.mk_apps(refl_c, &[ty, x])
    }

    /// Construct `f a b` for a monomorphic constant `f`.
    #[inline]
    pub fn mk_app2(&self, env: &mut KernelEnv<'_>, f: NameId, a: ExprId, b: ExprId) -> ExprId {
        let fc = env.mk_const(f, &[]);
        env.mk_apps(fc, &[a, b])
    }

    /// Construct `f a b c` for a monomorphic constant `f`.
    #[inline]
    pub fn mk_app3(
        &self,
        env: &mut KernelEnv<'_>,
        f: NameId,
        a: ExprId,
        b: ExprId,
        c: ExprId,
    ) -> ExprId {
        let fc = env.mk_const(f, &[]);
        env.mk_apps(fc, &[a, b, c])
    }

    /// Construct `Outcome.ok w`.
    #[inline]
    pub fn mk_outcome_ok(&self, env: &mut KernelEnv<'_>, w: ExprId) -> ExprId {
        let ok = env.mk_const(self.outcome_ok, &[]);
        env.mk_app(ok, w)
    }

    /// Construct `Outcome.Refines target source`.
    #[inline]
    pub fn mk_outcome_refines(
        &self,
        env: &mut KernelEnv<'_>,
        target: ExprId,
        source: ExprId,
    ) -> ExprId {
        self.mk_app2(env, self.outcome_refines, target, source)
    }

    /// Return all 45 public theorem [`NameId`]s registered by this prelude.
    #[must_use]
    pub const fn all_theorems(&self) -> [NameId; 45] {
        [
            self.eq_symm,
            self.eq_trans,
            self.eq_congr_arg,
            self.refines_refl,
            self.refines_trans,
            self.refines_ub,
            self.machine_invariant_all_runs,
            self.thm_bool_not_not,
            self.thm_bool_and_true,
            self.thm_bool_and_false,
            self.thm_bool_or_true,
            self.thm_bool_or_false,
            self.thm_bool_xor_self,
            self.thm_bool_xor_false,
            self.thm_nat_add_zero,
            self.thm_nat_zero_add,
            self.thm_nat_add_comm,
            self.thm_nat_add_assoc,
            self.thm_nat_mul_zero,
            self.thm_nat_mul_one,
            self.thm_nat_sub_zero,
            self.thm_nat_sub_self,
            self.thm_word_add_zero,
            self.thm_word_zero_add,
            self.thm_word_add_comm,
            self.thm_word_add_assoc,
            self.thm_word_mul_zero,
            self.thm_word_mul_one,
            self.thm_word_sub_zero,
            self.thm_word_sub_self,
            self.thm_word_and_zero,
            self.thm_word_and_self,
            self.thm_word_or_zero,
            self.thm_word_or_self,
            self.thm_word_xor_zero,
            self.thm_word_xor_self,
            self.thm_word_select_true,
            self.thm_word_select_false,
            self.thm_word_select_same,
            self.thm_word_neg_neg,
            self.thm_word_not_not,
            self.thm_word_eq_refl,
            self.thm_word_eq_symm,
            self.thm_word_lt_irrefl,
            self.thm_word_rem_zero_mul_div,
        ]
    }
}

// =================================================================================================
// Locally-Nameless CIC Term Builder Helpers
// =================================================================================================

#[derive(Clone, Copy)]
struct Var {
    id: u32,
    ty: ExprId,
    expr: ExprId,
}

#[inline]
fn fresh(env: &mut KernelEnv<'_>, ty: ExprId) -> Var {
    let (id, expr) = env.mk_fresh_fvar(ty);
    Var { id, ty, expr }
}

#[inline]
fn lam(env: &mut KernelEnv<'_>, v: Var, body: ExprId) -> Result<ExprId, KernelError> {
    let abs = env.abstract_fvar(body, v.id)?;
    Ok(env.mk_lam(v.ty, abs))
}

#[inline]
fn pi(env: &mut KernelEnv<'_>, v: Var, body: ExprId) -> Result<ExprId, KernelError> {
    let abs = env.abstract_fvar(body, v.id)?;
    Ok(env.mk_forall(v.ty, abs))
}

fn lams(env: &mut KernelEnv<'_>, vars: &[Var], mut body: ExprId) -> Result<ExprId, KernelError> {
    for &v in vars.iter().rev() {
        body = lam(env, v, body)?;
    }
    Ok(body)
}

fn pis(env: &mut KernelEnv<'_>, vars: &[Var], mut body: ExprId) -> Result<ExprId, KernelError> {
    for &v in vars.iter().rev() {
        body = pi(env, v, body)?;
    }
    Ok(body)
}

#[inline]
fn arrow(env: &mut KernelEnv<'_>, dom: ExprId, cod: ExprId) -> Result<ExprId, KernelError> {
    env.mk_arrow(dom, cod)
}

#[inline]
fn arrow2(
    env: &mut KernelEnv<'_>,
    a: ExprId,
    b: ExprId,
    c: ExprId,
) -> Result<ExprId, KernelError> {
    let bc = arrow(env, b, c)?;
    arrow(env, a, bc)
}

#[inline]
fn arrow3(
    env: &mut KernelEnv<'_>,
    a: ExprId,
    b: ExprId,
    c: ExprId,
    d: ExprId,
) -> Result<ExprId, KernelError> {
    let cd = arrow(env, c, d)?;
    arrow2(env, a, b, cd)
}

fn avec<'a, T: Copy>(alloc: Alloc<'a>, items: &[T]) -> AVec<'a, T> {
    let mut out = AVec::with_capacity_in(items.len(), alloc);
    out.extend_from_slice(items);
    out
}

fn check_def<'a>(
    env: &mut KernelEnv<'a>,
    name: NameId,
    level_params: &[NameId],
    ty: ExprId,
    value: ExprId,
    is_theorem: bool,
) -> Result<(), KernelError> {
    let alloc = env.alloc();
    env.check_decl(Decl::Def {
        name,
        level_params: avec(alloc, level_params),
        ty,
        value,
        is_theorem,
    })
}

// =================================================================================================
// Section 1: Core Logic (True, False, Not, And, Or, Iff, Eq)
// =================================================================================================

struct CoreLogic {
    prop_true: NameId,
    true_intro: NameId,
    prop_false: NameId,
    false_rec: NameId,
    prop_not: NameId,
    prop_and: NameId,
    and_intro: NameId,
    and_left: NameId,
    and_right: NameId,
    prop_or: NameId,
    or_inl: NameId,
    or_inr: NameId,
    prop_iff: NameId,
    iff_intro: NameId,
    eq: NameId,
    eq_refl: NameId,
    eq_rec: NameId,
    eq_symm: NameId,
    eq_trans: NameId,
    eq_congr_arg: NameId,
}

impl CoreLogic {
    fn eq_expr(&self, env: &mut KernelEnv<'_>, lvl: LevelId, ty: ExprId, a: ExprId, b: ExprId) -> ExprId {
        let eq_c = env.mk_const(self.eq, &[lvl]);
        env.mk_apps(eq_c, &[ty, a, b])
    }

    fn refl_expr(&self, env: &mut KernelEnv<'_>, lvl: LevelId, ty: ExprId, x: ExprId) -> ExprId {
        let refl_c = env.mk_const(self.eq_refl, &[lvl]);
        env.mk_apps(refl_c, &[ty, x])
    }

    fn symm_expr(
        &self,
        env: &mut KernelEnv<'_>,
        lvl: LevelId,
        ty: ExprId,
        a: ExprId,
        b: ExprId,
        h: ExprId,
    ) -> ExprId {
        let c = env.mk_const(self.eq_symm, &[lvl]);
        env.mk_apps(c, &[ty, a, b, h])
    }

    fn trans_expr(
        &self,
        env: &mut KernelEnv<'_>,
        lvl: LevelId,
        ty: ExprId,
        a: ExprId,
        b: ExprId,
        c: ExprId,
        hab: ExprId,
        hbc: ExprId,
    ) -> ExprId {
        let t = env.mk_const(self.eq_trans, &[lvl]);
        env.mk_apps(t, &[ty, a, b, c, hab, hbc])
    }

    fn congr_arg_expr(
        &self,
        env: &mut KernelEnv<'_>,
        u: LevelId,
        v: LevelId,
        alpha: ExprId,
        beta: ExprId,
        f: ExprId,
        a: ExprId,
        b: ExprId,
        h: ExprId,
    ) -> ExprId {
        let c = env.mk_const(self.eq_congr_arg, &[u, v]);
        env.mk_apps(c, &[alpha, beta, f, a, b, h])
    }
}

fn install_core_logic<'a>(env: &mut KernelEnv<'a>) -> Result<CoreLogic, KernelError> {
    let alloc = env.alloc();
    let u_name = env.intern_name("u");
    let v_name = env.intern_name("v");
    let u_lvl = env.mk_level_param(u_name);
    let v_lvl = env.mk_level_param(v_name);
    let zero_lvl = env.level_zero();
    let prop = env.mk_prop();
    let sort_u = env.mk_sort(u_lvl);
    let sort_v = env.mk_sort(v_lvl);

    // --- True, True.intro ---
    let prop_true = env.intern_name("True");
    let true_intro = env.intern_name("True.intro");
    let true_c = env.mk_const(prop_true, &[]);
    env.check_decl(Decl::Inductive {
        name: prop_true,
        level_params: avec(alloc, &[]),
        num_params: 0,
        ty: prop,
        ctors: avec(alloc, &[true_intro]),
    })?;
    env.check_decl(Decl::Ctor {
        name: true_intro,
        ind_name: prop_true,
        ctor_idx: 0,
        num_params: 0,
        num_fields: 0,
        level_params: avec(alloc, &[]),
        ty: true_c,
    })?;

    // --- False, False.rec.{u} ---
    let prop_false = env.intern_name("False");
    let false_rec = env.intern_name("False.rec");
    let false_c = env.mk_const(prop_false, &[]);
    env.check_decl(Decl::Inductive {
        name: prop_false,
        level_params: avec(alloc, &[]),
        num_params: 0,
        ty: prop,
        ctors: avec(alloc, &[]),
    })?;
    let false_rec_ty = {
        let m_ty = arrow(env, false_c, sort_u)?;
        let m = fresh(env, m_ty);
        let t = fresh(env, false_c);
        let mt = env.mk_app(m.expr, t.expr);
        pis(env, &[m, t], mt)?
    };
    env.check_decl(Decl::Recursor {
        name: false_rec,
        ind_name: prop_false,
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 0,
        level_params: avec(alloc, &[u_name]),
        ty: false_rec_ty,
        rules: avec(alloc, &[]),
    })?;

    // --- Not : Prop → Prop := λ P => P → False ---
    let prop_not = env.intern_name("Not");
    let not_ty = arrow(env, prop, prop)?;
    let not_val = {
        let p = fresh(env, prop);
        let body = arrow(env, p.expr, false_c)?;
        lam(env, p, body)?
    };
    check_def(env, prop_not, &[], not_ty, not_val, false)?;

    // --- And, And.intro, And.rec, And.left, And.right ---
    let prop_and = env.intern_name("And");
    let and_intro = env.intern_name("And.intro");
    let and_rec = env.intern_name("And.rec");
    let and_left = env.intern_name("And.left");
    let and_right = env.intern_name("And.right");
    let and_c = env.mk_const(prop_and, &[]);
    let prop_prop_prop = arrow2(env, prop, prop, prop)?;

    env.check_decl(Decl::Inductive {
        name: prop_and,
        level_params: avec(alloc, &[]),
        num_params: 2,
        ty: prop_prop_prop,
        ctors: avec(alloc, &[and_intro]),
    })?;
    let and_intro_ty = {
        let a = fresh(env, prop);
        let b = fresh(env, prop);
        let ha = fresh(env, a.expr);
        let hb = fresh(env, b.expr);
        let ret = env.mk_apps(and_c, &[a.expr, b.expr]);
        pis(env, &[a, b, ha, hb], ret)?
    };
    env.check_decl(Decl::Ctor {
        name: and_intro,
        ind_name: prop_and,
        ctor_idx: 0,
        num_params: 2,
        num_fields: 2,
        level_params: avec(alloc, &[]),
        ty: and_intro_ty,
    })?;
    let and_intro_c = env.mk_const(and_intro, &[]);
    let (and_rec_ty, and_rec_rhs) = {
        let a = fresh(env, prop);
        let b = fresh(env, prop);
        let and_ab = env.mk_apps(and_c, &[a.expr, b.expr]);
        let m_ty = arrow(env, and_ab, prop)?;
        let m = fresh(env, m_ty);
        let ha = fresh(env, a.expr);
        let hb = fresh(env, b.expr);
        let intro_app = env.mk_apps(and_intro_c, &[a.expr, b.expr, ha.expr, hb.expr]);
        let m_intro = env.mk_app(m.expr, intro_app);
        let minor_ty = pis(env, &[ha, hb], m_intro)?;
        let minor = fresh(env, minor_ty);
        let t = fresh(env, and_ab);
        let mt = env.mk_app(m.expr, t.expr);
        let ty = pis(env, &[a, b, m, minor, t], mt)?;

        let ha2 = fresh(env, a.expr);
        let hb2 = fresh(env, b.expr);
        let rhs_body = env.mk_apps(minor.expr, &[ha2.expr, hb2.expr]);
        let rhs = lams(env, &[a, b, m, minor, ha2, hb2], rhs_body)?;
        (ty, rhs)
    };
    env.check_decl(Decl::Recursor {
        name: and_rec,
        ind_name: prop_and,
        num_params: 2,
        num_indices: 0,
        num_motives: 1,
        num_minors: 1,
        level_params: avec(alloc, &[]),
        ty: and_rec_ty,
        rules: avec(alloc, &[RecRule { ctor_name: and_intro, nfields: 2, rhs: and_rec_rhs }]),
    })?;
    {
        let a = fresh(env, prop);
        let b = fresh(env, prop);
        let and_ab = env.mk_apps(and_c, &[a.expr, b.expr]);
        let h = fresh(env, and_ab);
        let left_ty = pis(env, &[a, b, h], a.expr)?;
        let left_body = env.mk_proj(prop_and, 0, h.expr);
        let left_val = lams(env, &[a, b, h], left_body)?;
        check_def(env, and_left, &[], left_ty, left_val, false)?;

        let right_ty = pis(env, &[a, b, h], b.expr)?;
        let right_body = env.mk_proj(prop_and, 1, h.expr);
        let right_val = lams(env, &[a, b, h], right_body)?;
        check_def(env, and_right, &[], right_ty, right_val, false)?;
    }

    // --- Or, Or.inl, Or.inr, Or.rec ---
    let prop_or = env.intern_name("Or");
    let or_inl = env.intern_name("Or.inl");
    let or_inr = env.intern_name("Or.inr");
    let or_rec = env.intern_name("Or.rec");
    let or_c = env.mk_const(prop_or, &[]);
    env.check_decl(Decl::Inductive {
        name: prop_or,
        level_params: avec(alloc, &[]),
        num_params: 2,
        ty: prop_prop_prop,
        ctors: avec(alloc, &[or_inl, or_inr]),
    })?;
    {
        let a = fresh(env, prop);
        let b = fresh(env, prop);
        let or_ab = env.mk_apps(or_c, &[a.expr, b.expr]);
        let ha = fresh(env, a.expr);
        let inl_ty = pis(env, &[a, b, ha], or_ab)?;
        env.check_decl(Decl::Ctor {
            name: or_inl,
            ind_name: prop_or,
            ctor_idx: 0,
            num_params: 2,
            num_fields: 1,
            level_params: avec(alloc, &[]),
            ty: inl_ty,
        })?;
        let hb = fresh(env, b.expr);
        let inr_ty = pis(env, &[a, b, hb], or_ab)?;
        env.check_decl(Decl::Ctor {
            name: or_inr,
            ind_name: prop_or,
            ctor_idx: 1,
            num_params: 2,
            num_fields: 1,
            level_params: avec(alloc, &[]),
            ty: inr_ty,
        })?;
    }
    let or_inl_c = env.mk_const(or_inl, &[]);
    let or_inr_c = env.mk_const(or_inr, &[]);
    let (or_rec_ty, or_inl_rhs, or_inr_rhs) = {
        let a = fresh(env, prop);
        let b = fresh(env, prop);
        let or_ab = env.mk_apps(or_c, &[a.expr, b.expr]);
        let m_ty = arrow(env, or_ab, prop)?;
        let m = fresh(env, m_ty);
        let ha = fresh(env, a.expr);
        let inl_app = env.mk_apps(or_inl_c, &[a.expr, b.expr, ha.expr]);
        let m_inl = env.mk_app(m.expr, inl_app);
        let f_inl_ty = pi(env, ha, m_inl)?;
        let f_inl = fresh(env, f_inl_ty);
        let hb = fresh(env, b.expr);
        let inr_app = env.mk_apps(or_inr_c, &[a.expr, b.expr, hb.expr]);
        let m_inr = env.mk_app(m.expr, inr_app);
        let f_inr_ty = pi(env, hb, m_inr)?;
        let f_inr = fresh(env, f_inr_ty);
        let t = fresh(env, or_ab);
        let mt = env.mk_app(m.expr, t.expr);
        let ty = pis(env, &[a, b, m, f_inl, f_inr, t], mt)?;

        let ha2 = fresh(env, a.expr);
        let inl_body = env.mk_app(f_inl.expr, ha2.expr);
        let inl_rhs = lams(env, &[a, b, m, f_inl, f_inr, ha2], inl_body)?;

        let hb2 = fresh(env, b.expr);
        let inr_body = env.mk_app(f_inr.expr, hb2.expr);
        let inr_rhs = lams(env, &[a, b, m, f_inl, f_inr, hb2], inr_body)?;
        (ty, inl_rhs, inr_rhs)
    };
    env.check_decl(Decl::Recursor {
        name: or_rec,
        ind_name: prop_or,
        num_params: 2,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        level_params: avec(alloc, &[]),
        ty: or_rec_ty,
        rules: avec(
            alloc,
            &[
                RecRule { ctor_name: or_inl, nfields: 1, rhs: or_inl_rhs },
                RecRule { ctor_name: or_inr, nfields: 1, rhs: or_inr_rhs },
            ],
        ),
    })?;

    // --- Iff, Iff.intro, Iff.mp, Iff.mpr ---
    let prop_iff = env.intern_name("Iff");
    let iff_intro = env.intern_name("Iff.intro");
    let iff_mp = env.intern_name("Iff.mp");
    let iff_mpr = env.intern_name("Iff.mpr");
    let iff_c = env.mk_const(prop_iff, &[]);
    env.check_decl(Decl::Inductive {
        name: prop_iff,
        level_params: avec(alloc, &[]),
        num_params: 2,
        ty: prop_prop_prop,
        ctors: avec(alloc, &[iff_intro]),
    })?;
    {
        let a = fresh(env, prop);
        let b = fresh(env, prop);
        let ab = arrow(env, a.expr, b.expr)?;
        let ba = arrow(env, b.expr, a.expr)?;
        let iff_ab = env.mk_apps(iff_c, &[a.expr, b.expr]);
        let mp = fresh(env, ab);
        let mpr = fresh(env, ba);
        let intro_ty = pis(env, &[a, b, mp, mpr], iff_ab)?;
        env.check_decl(Decl::Ctor {
            name: iff_intro,
            ind_name: prop_iff,
            ctor_idx: 0,
            num_params: 2,
            num_fields: 2,
            level_params: avec(alloc, &[]),
            ty: intro_ty,
        })?;

        let h = fresh(env, iff_ab);
        let mp_ty = pis(env, &[a, b, h], ab)?;
        let mp_body = env.mk_proj(prop_iff, 0, h.expr);
        let mp_val = lams(env, &[a, b, h], mp_body)?;
        check_def(env, iff_mp, &[], mp_ty, mp_val, false)?;

        let mpr_ty = pis(env, &[a, b, h], ba)?;
        let mpr_body = env.mk_proj(prop_iff, 1, h.expr);
        let mpr_val = lams(env, &[a, b, h], mpr_body)?;
        check_def(env, iff_mpr, &[], mpr_ty, mpr_val, false)?;
    }

    // --- Eq.{u}, Eq.refl.{u}, Eq.rec.{v, u} ---
    let eq = env.intern_name("Eq");
    let eq_refl = env.intern_name("Eq.refl");
    let eq_rec = env.intern_name("Eq.rec");
    let eq_ty = {
        let alpha = fresh(env, sort_u);
        let a = fresh(env, alpha.expr);
        let b = fresh(env, alpha.expr);
        pis(env, &[alpha, a, b], prop)?
    };
    env.check_decl(Decl::Inductive {
        name: eq,
        level_params: avec(alloc, &[u_name]),
        num_params: 2,
        ty: eq_ty,
        ctors: avec(alloc, &[eq_refl]),
    })?;
    let eq_u = env.mk_const(eq, &[u_lvl]);
    let eq_refl_ty = {
        let alpha = fresh(env, sort_u);
        let a = fresh(env, alpha.expr);
        let ret = env.mk_apps(eq_u, &[alpha.expr, a.expr, a.expr]);
        pis(env, &[alpha, a], ret)?
    };
    env.check_decl(Decl::Ctor {
        name: eq_refl,
        ind_name: eq,
        ctor_idx: 0,
        num_params: 2,
        num_fields: 0,
        level_params: avec(alloc, &[u_name]),
        ty: eq_refl_ty,
    })?;
    let eq_refl_u = env.mk_const(eq_refl, &[u_lvl]);
    let (eq_rec_ty, eq_rec_rhs) = {
        let alpha = fresh(env, sort_u);
        let a = fresh(env, alpha.expr);
        let x = fresh(env, alpha.expr);
        let eq_ax = env.mk_apps(eq_u, &[alpha.expr, a.expr, x.expr]);
        let hx = fresh(env, eq_ax);
        let m_ty = pis(env, &[x, hx], sort_v)?;
        let m = fresh(env, m_ty);
        let refl_a = env.mk_apps(eq_refl_u, &[alpha.expr, a.expr]);
        let minor_ty = env.mk_apps(m.expr, &[a.expr, refl_a]);
        let minor = fresh(env, minor_ty);
        let b = fresh(env, alpha.expr);
        let eq_ab = env.mk_apps(eq_u, &[alpha.expr, a.expr, b.expr]);
        let h = fresh(env, eq_ab);
        let ret = env.mk_apps(m.expr, &[b.expr, h.expr]);
        let ty = pis(env, &[alpha, a, m, minor, b, h], ret)?;
        let rhs = lams(env, &[alpha, a, m, minor], minor.expr)?;
        (ty, rhs)
    };
    env.check_decl(Decl::Recursor {
        name: eq_rec,
        ind_name: eq,
        num_params: 2,
        num_indices: 1,
        num_motives: 1,
        num_minors: 1,
        level_params: avec(alloc, &[v_name, u_name]),
        ty: eq_rec_ty,
        rules: avec(alloc, &[RecRule { ctor_name: eq_refl, nfields: 0, rhs: eq_rec_rhs }]),
    })?;

    // --- Eq.symm.{u} : ∀ (α : Sort u) (a b : α), Eq α a b → Eq α b a ---
    let eq_symm = env.intern_name("Eq.symm");
    let eq_rec_0u = env.mk_const(eq_rec, &[zero_lvl, u_lvl]);
    {
        let alpha = fresh(env, sort_u);
        let a = fresh(env, alpha.expr);
        let b = fresh(env, alpha.expr);
        let eq_ab = env.mk_apps(eq_u, &[alpha.expr, a.expr, b.expr]);
        let eq_ba = env.mk_apps(eq_u, &[alpha.expr, b.expr, a.expr]);
        let h = fresh(env, eq_ab);
        let ty = pis(env, &[alpha, a, b, h], eq_ba)?;

        let x = fresh(env, alpha.expr);
        let eq_ax = env.mk_apps(eq_u, &[alpha.expr, a.expr, x.expr]);
        let hx = fresh(env, eq_ax);
        let eq_xa = env.mk_apps(eq_u, &[alpha.expr, x.expr, a.expr]);
        let motive = lams(env, &[x, hx], eq_xa)?;
        let minor = env.mk_apps(eq_refl_u, &[alpha.expr, a.expr]);
        let body = env.mk_apps(eq_rec_0u, &[alpha.expr, a.expr, motive, minor, b.expr, h.expr]);
        let val = lams(env, &[alpha, a, b, h], body)?;
        check_def(env, eq_symm, &[u_name], ty, val, true)?;
    }

    // --- Eq.trans.{u} : ∀ (α : Sort u) (a b c : α), Eq α a b → Eq α b c → Eq α a c ---
    let eq_trans = env.intern_name("Eq.trans");
    {
        let alpha = fresh(env, sort_u);
        let a = fresh(env, alpha.expr);
        let b = fresh(env, alpha.expr);
        let c = fresh(env, alpha.expr);
        let eq_ab = env.mk_apps(eq_u, &[alpha.expr, a.expr, b.expr]);
        let eq_bc = env.mk_apps(eq_u, &[alpha.expr, b.expr, c.expr]);
        let eq_ac = env.mk_apps(eq_u, &[alpha.expr, a.expr, c.expr]);
        let hab = fresh(env, eq_ab);
        let hbc = fresh(env, eq_bc);
        let ty = pis(env, &[alpha, a, b, c, hab, hbc], eq_ac)?;

        let x = fresh(env, alpha.expr);
        let eq_bx = env.mk_apps(eq_u, &[alpha.expr, b.expr, x.expr]);
        let hx = fresh(env, eq_bx);
        let eq_ax = env.mk_apps(eq_u, &[alpha.expr, a.expr, x.expr]);
        let motive = lams(env, &[x, hx], eq_ax)?;
        let body =
            env.mk_apps(eq_rec_0u, &[alpha.expr, b.expr, motive, hab.expr, c.expr, hbc.expr]);
        let val = lams(env, &[alpha, a, b, c, hab, hbc], body)?;
        check_def(env, eq_trans, &[u_name], ty, val, true)?;
    }

    // --- Eq.congrArg.{u, v} : ∀ (α : Sort u) (β : Sort v) (f : α → β) (a b : α), Eq α a b → Eq β (f a) (f b) ---
    let eq_congr_arg = env.intern_name("Eq.congrArg");
    let eq_v = env.mk_const(eq, &[v_lvl]);
    let eq_refl_v = env.mk_const(eq_refl, &[v_lvl]);
    {
        let alpha = fresh(env, sort_u);
        let beta = fresh(env, sort_v);
        let f_ty = arrow(env, alpha.expr, beta.expr)?;
        let f = fresh(env, f_ty);
        let a = fresh(env, alpha.expr);
        let b = fresh(env, alpha.expr);
        let eq_ab = env.mk_apps(eq_u, &[alpha.expr, a.expr, b.expr]);
        let h = fresh(env, eq_ab);
        let fa = env.mk_app(f.expr, a.expr);
        let fb = env.mk_app(f.expr, b.expr);
        let eq_fa_fb = env.mk_apps(eq_v, &[beta.expr, fa, fb]);
        let ty = pis(env, &[alpha, beta, f, a, b, h], eq_fa_fb)?;

        let x = fresh(env, alpha.expr);
        let eq_ax = env.mk_apps(eq_u, &[alpha.expr, a.expr, x.expr]);
        let hx = fresh(env, eq_ax);
        let fx = env.mk_app(f.expr, x.expr);
        let eq_fa_fx = env.mk_apps(eq_v, &[beta.expr, fa, fx]);
        let motive = lams(env, &[x, hx], eq_fa_fx)?;
        let minor = env.mk_apps(eq_refl_v, &[beta.expr, fa]);
        let body = env.mk_apps(eq_rec_0u, &[alpha.expr, a.expr, motive, minor, b.expr, h.expr]);
        let val = lams(env, &[alpha, beta, f, a, b, h], body)?;
        check_def(env, eq_congr_arg, &[u_name, v_name], ty, val, true)?;
    }

    Ok(CoreLogic {
        prop_true,
        true_intro,
        prop_false,
        false_rec,
        prop_not,
        prop_and,
        and_intro,
        and_left,
        and_right,
        prop_or,
        or_inl,
        or_inr,
        prop_iff,
        iff_intro,
        eq,
        eq_refl,
        eq_rec,
        eq_symm,
        eq_trans,
        eq_congr_arg,
    })
}

// =================================================================================================
// Section 2: Bool & Constructive Boolean Theorems
// =================================================================================================

struct BoolDecls {
    ty_bool: NameId,
    bool_false: NameId,
    bool_true: NameId,
    bool_rec: NameId,
    bool_not: NameId,
    bool_and: NameId,
    bool_or: NameId,
    bool_xor: NameId,
    bool_beq: NameId,
    bool_cond: NameId,
    thm_bool_not_not: NameId,
    thm_bool_and_true: NameId,
    thm_bool_and_false: NameId,
    thm_bool_or_true: NameId,
    thm_bool_or_false: NameId,
    thm_bool_xor_self: NameId,
    thm_bool_xor_false: NameId,
}

fn prove_bool_eq<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    bool_c: ExprId,
    bool_rec_0: ExprId,
    one_lvl: LevelId,
    name: NameId,
    b: Var,
    lhs: ExprId,
    rhs: ExprId,
    pf_false: ExprId,
    pf_true: ExprId,
) -> Result<(), KernelError> {
    let eq_lr = logic.eq_expr(env, one_lvl, bool_c, lhs, rhs);
    let ty = pi(env, b, eq_lr)?;
    let motive = lam(env, b, eq_lr)?;
    let pf = env.mk_apps(bool_rec_0, &[motive, pf_false, pf_true]);
    check_def(env, name, &[], ty, pf, true)
}

fn install_bool<'a>(env: &mut KernelEnv<'a>, logic: &CoreLogic) -> Result<BoolDecls, KernelError> {
    let alloc = env.alloc();
    let u_name = env.intern_name("u");
    let u_lvl = env.mk_level_param(u_name);
    let zero_lvl = env.level_zero();
    let one_lvl = env.mk_level_nat(1);
    let type0 = env.mk_type0();
    let sort_u = env.mk_sort(u_lvl);

    let ty_bool = env.intern_name("Bool");
    let bool_false = env.intern_name("Bool.false");
    let bool_true = env.intern_name("Bool.true");
    let bool_rec = env.intern_name("Bool.rec");
    let bool_c = env.mk_const(ty_bool, &[]);
    let bf_c = env.mk_const(bool_false, &[]);
    let bt_c = env.mk_const(bool_true, &[]);

    env.check_decl(Decl::Inductive {
        name: ty_bool,
        level_params: avec(alloc, &[]),
        num_params: 0,
        ty: type0,
        ctors: avec(alloc, &[bool_false, bool_true]),
    })?;
    env.check_decl(Decl::Ctor {
        name: bool_false,
        ind_name: ty_bool,
        ctor_idx: 0,
        num_params: 0,
        num_fields: 0,
        level_params: avec(alloc, &[]),
        ty: bool_c,
    })?;
    env.check_decl(Decl::Ctor {
        name: bool_true,
        ind_name: ty_bool,
        ctor_idx: 1,
        num_params: 0,
        num_fields: 0,
        level_params: avec(alloc, &[]),
        ty: bool_c,
    })?;

    let (bool_rec_ty, bf_rhs, bt_rhs) = {
        let m_ty = arrow(env, bool_c, sort_u)?;
        let m = fresh(env, m_ty);
        let m_bf = env.mk_app(m.expr, bf_c);
        let f_case = fresh(env, m_bf);
        let m_bt = env.mk_app(m.expr, bt_c);
        let t_case = fresh(env, m_bt);
        let b = fresh(env, bool_c);
        let mb = env.mk_app(m.expr, b.expr);
        let ty = pis(env, &[m, f_case, t_case, b], mb)?;
        let r_f = lams(env, &[m, f_case, t_case], f_case.expr)?;
        let r_t = lams(env, &[m, f_case, t_case], t_case.expr)?;
        (ty, r_f, r_t)
    };
    env.check_decl(Decl::Recursor {
        name: bool_rec,
        ind_name: ty_bool,
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        level_params: avec(alloc, &[u_name]),
        ty: bool_rec_ty,
        rules: avec(
            alloc,
            &[
                RecRule { ctor_name: bool_false, nfields: 0, rhs: bf_rhs },
                RecRule { ctor_name: bool_true, nfields: 0, rhs: bt_rhs },
            ],
        ),
    })?;

    let bool_rec_1 = env.mk_const(bool_rec, &[one_lvl]);
    let bool_rec_0 = env.mk_const(bool_rec, &[zero_lvl]);
    let bool_to_bool = arrow(env, bool_c, bool_c)?;
    let bool2_to_bool = arrow2(env, bool_c, bool_c, bool_c)?;
    let const_bool_m = {
        let b = fresh(env, bool_c);
        lam(env, b, bool_c)?
    };

    // Bool.not := λ b => Bool.rec.{1} (λ _ => Bool) true false b
    let bool_not = env.intern_name("Bool.not");
    {
        let b = fresh(env, bool_c);
        let body = env.mk_apps(bool_rec_1, &[const_bool_m, bt_c, bf_c, b.expr]);
        let val = lam(env, b, body)?;
        check_def(env, bool_not, &[], bool_to_bool, val, false)?;
    }
    let bnot_c = env.mk_const(bool_not, &[]);

    // Bool.and := λ a b => Bool.rec.{1} (λ _ => Bool) false b a
    let bool_and = env.intern_name("Bool.and");
    {
        let a = fresh(env, bool_c);
        let b = fresh(env, bool_c);
        let body = env.mk_apps(bool_rec_1, &[const_bool_m, bf_c, b.expr, a.expr]);
        let val = lams(env, &[a, b], body)?;
        check_def(env, bool_and, &[], bool2_to_bool, val, false)?;
    }
    let band_c = env.mk_const(bool_and, &[]);

    // Bool.or := λ a b => Bool.rec.{1} (λ _ => Bool) b true a
    let bool_or = env.intern_name("Bool.or");
    {
        let a = fresh(env, bool_c);
        let b = fresh(env, bool_c);
        let body = env.mk_apps(bool_rec_1, &[const_bool_m, b.expr, bt_c, a.expr]);
        let val = lams(env, &[a, b], body)?;
        check_def(env, bool_or, &[], bool2_to_bool, val, false)?;
    }
    let bor_c = env.mk_const(bool_or, &[]);

    // Bool.xor := λ a b => Bool.rec.{1} (λ _ => Bool) b (Bool.not b) a
    let bool_xor = env.intern_name("Bool.xor");
    {
        let a = fresh(env, bool_c);
        let b = fresh(env, bool_c);
        let nb = env.mk_app(bnot_c, b.expr);
        let body = env.mk_apps(bool_rec_1, &[const_bool_m, b.expr, nb, a.expr]);
        let val = lams(env, &[a, b], body)?;
        check_def(env, bool_xor, &[], bool2_to_bool, val, false)?;
    }
    let bxor_c = env.mk_const(bool_xor, &[]);

    // Bool.beq := λ a b => Bool.rec.{1} (λ _ => Bool) (Bool.not b) b a
    let bool_beq = env.intern_name("Bool.beq");
    {
        let a = fresh(env, bool_c);
        let b = fresh(env, bool_c);
        let nb = env.mk_app(bnot_c, b.expr);
        let body = env.mk_apps(bool_rec_1, &[const_bool_m, nb, b.expr, a.expr]);
        let val = lams(env, &[a, b], body)?;
        check_def(env, bool_beq, &[], bool2_to_bool, val, false)?;
    }

    // Bool.cond.{u} : ∀ (α : Sort u), Bool → α → α → α := λ α b t f => Bool.rec.{u} (λ _ => α) f t b
    let bool_cond = env.intern_name("Bool.cond");
    let bool_rec_u = env.mk_const(bool_rec, &[u_lvl]);
    {
        let alpha = fresh(env, sort_u);
        let b = fresh(env, bool_c);
        let t = fresh(env, alpha.expr);
        let f = fresh(env, alpha.expr);
        let ty = pis(env, &[alpha, b, t, f], alpha.expr)?;
        let m_b = fresh(env, bool_c);
        let m = lam(env, m_b, alpha.expr)?;
        let body = env.mk_apps(bool_rec_u, &[m, f.expr, t.expr, b.expr]);
        let val = lams(env, &[alpha, b, t, f], body)?;
        check_def(env, bool_cond, &[u_name], ty, val, false)?;
    }

    let refl_f = logic.refl_expr(env, one_lvl, bool_c, bf_c);
    let refl_t = logic.refl_expr(env, one_lvl, bool_c, bt_c);

    let thm_bool_not_not = env.intern_name("Bool.not_not");
    {
        let b = fresh(env, bool_c);
        let nb = env.mk_app(bnot_c, b.expr);
        let nnb = env.mk_app(bnot_c, nb);
        prove_bool_eq(env, logic, bool_c, bool_rec_0, one_lvl, thm_bool_not_not, b, nnb, b.expr, refl_f, refl_t)?;
    }

    let thm_bool_and_true = env.intern_name("Bool.and_true");
    {
        let b = fresh(env, bool_c);
        let lhs = env.mk_apps(band_c, &[b.expr, bt_c]);
        prove_bool_eq(env, logic, bool_c, bool_rec_0, one_lvl, thm_bool_and_true, b, lhs, b.expr, refl_f, refl_t)?;
    }

    let thm_bool_and_false = env.intern_name("Bool.and_false");
    {
        let b = fresh(env, bool_c);
        let lhs = env.mk_apps(band_c, &[b.expr, bf_c]);
        prove_bool_eq(env, logic, bool_c, bool_rec_0, one_lvl, thm_bool_and_false, b, lhs, bf_c, refl_f, refl_f)?;
    }

    let thm_bool_or_true = env.intern_name("Bool.or_true");
    {
        let b = fresh(env, bool_c);
        let lhs = env.mk_apps(bor_c, &[b.expr, bt_c]);
        prove_bool_eq(env, logic, bool_c, bool_rec_0, one_lvl, thm_bool_or_true, b, lhs, bt_c, refl_t, refl_t)?;
    }

    let thm_bool_or_false = env.intern_name("Bool.or_false");
    {
        let b = fresh(env, bool_c);
        let lhs = env.mk_apps(bor_c, &[b.expr, bf_c]);
        prove_bool_eq(env, logic, bool_c, bool_rec_0, one_lvl, thm_bool_or_false, b, lhs, b.expr, refl_f, refl_t)?;
    }

    let thm_bool_xor_self = env.intern_name("Bool.xor_self");
    {
        let b = fresh(env, bool_c);
        let lhs = env.mk_apps(bxor_c, &[b.expr, b.expr]);
        prove_bool_eq(env, logic, bool_c, bool_rec_0, one_lvl, thm_bool_xor_self, b, lhs, bf_c, refl_f, refl_f)?;
    }

    let thm_bool_xor_false = env.intern_name("Bool.xor_false");
    {
        let b = fresh(env, bool_c);
        let lhs = env.mk_apps(bxor_c, &[b.expr, bf_c]);
        prove_bool_eq(env, logic, bool_c, bool_rec_0, one_lvl, thm_bool_xor_false, b, lhs, b.expr, refl_f, refl_t)?;
    }

    Ok(BoolDecls {
        ty_bool,
        bool_false,
        bool_true,
        bool_rec,
        bool_not,
        bool_and,
        bool_or,
        bool_xor,
        bool_beq,
        bool_cond,
        thm_bool_not_not,
        thm_bool_and_true,
        thm_bool_and_false,
        thm_bool_or_true,
        thm_bool_or_false,
        thm_bool_xor_self,
        thm_bool_xor_false,
    })
}

// =================================================================================================
// Section 3: Nat & Constructive Arithmetic Theorems
// =================================================================================================

struct NatDecls {
    ty_nat: NameId,
    nat_zero: NameId,
    nat_succ: NameId,
    nat_rec: NameId,
    nat_pred: NameId,
    nat_add: NameId,
    nat_sub: NameId,
    nat_mul: NameId,
    nat_ble: NameId,
    nat_blt: NameId,
    nat_beq: NameId,
    nat_le: NameId,
    nat_lt: NameId,
    nat_is_odd: NameId,
    nat_div2: NameId,
    nat_bit_op_aux: NameId,
    nat_div_fuel: NameId,
    thm_nat_add_zero: NameId,
    thm_nat_zero_add: NameId,
    thm_nat_add_comm: NameId,
    thm_nat_add_assoc: NameId,
    thm_nat_mul_zero: NameId,
    thm_nat_mul_one: NameId,
    thm_nat_sub_zero: NameId,
    thm_nat_sub_ss: NameId,
    thm_nat_sub_self: NameId,
    thm_nat_beq_refl: NameId,
    thm_nat_blt_irrefl: NameId,
}

fn install_nat<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    bools: &BoolDecls,
) -> Result<NatDecls, KernelError> {
    let alloc = env.alloc();
    let u_name = env.intern_name("u");
    let u_lvl = env.mk_level_param(u_name);
    let zero_lvl = env.level_zero();
    let one_lvl = env.mk_level_nat(1);
    let prop = env.mk_prop();
    let type0 = env.mk_type0();
    let sort_u = env.mk_sort(u_lvl);

    let bool_c = env.mk_const(bools.ty_bool, &[]);
    let bf_c = env.mk_const(bools.bool_false, &[]);
    let bt_c = env.mk_const(bools.bool_true, &[]);
    let bnot_c = env.mk_const(bools.bool_not, &[]);
    let bcond_1 = env.mk_const(bools.bool_cond, &[one_lvl]);

    let ty_nat = env.intern_name("Nat");
    let nat_zero = env.intern_name("Nat.zero");
    let nat_succ = env.intern_name("Nat.succ");
    let nat_rec = env.intern_name("Nat.rec");
    let nat_c = env.mk_const(ty_nat, &[]);
    let zero_c = env.mk_const(nat_zero, &[]);
    let succ_c = env.mk_const(nat_succ, &[]);
    let one_c = env.mk_app(succ_c, zero_c);

    env.check_decl(Decl::Inductive {
        name: ty_nat,
        level_params: avec(alloc, &[]),
        num_params: 0,
        ty: type0,
        ctors: avec(alloc, &[nat_zero, nat_succ]),
    })?;
    env.check_decl(Decl::Ctor {
        name: nat_zero,
        ind_name: ty_nat,
        ctor_idx: 0,
        num_params: 0,
        num_fields: 0,
        level_params: avec(alloc, &[]),
        ty: nat_c,
    })?;
    let nat_to_nat = arrow(env, nat_c, nat_c)?;
    env.check_decl(Decl::Ctor {
        name: nat_succ,
        ind_name: ty_nat,
        ctor_idx: 1,
        num_params: 0,
        num_fields: 1,
        level_params: avec(alloc, &[]),
        ty: nat_to_nat,
    })?;

    // Nat.rec.{u}
    let rec_u = env.mk_const(nat_rec, &[u_lvl]);
    let (nat_rec_ty, z_rhs, s_rhs) = {
        let m_ty = arrow(env, nat_c, sort_u)?;
        let m = fresh(env, m_ty);
        let m_zero = env.mk_app(m.expr, zero_c);
        let z_case = fresh(env, m_zero);
        let k = fresh(env, nat_c);
        let m_k = env.mk_app(m.expr, k.expr);
        let ih_k = fresh(env, m_k);
        let succ_k = env.mk_app(succ_c, k.expr);
        let m_succ_k = env.mk_app(m.expr, succ_k);
        let s_case_ty = pis(env, &[k, ih_k], m_succ_k)?;
        let s_case = fresh(env, s_case_ty);
        let t = fresh(env, nat_c);
        let mt = env.mk_app(m.expr, t.expr);
        let ty = pis(env, &[m, z_case, s_case, t], mt)?;

        let rz = lams(env, &[m, z_case, s_case], z_case.expr)?;

        let n = fresh(env, nat_c);
        let ih_call = env.mk_apps(rec_u, &[m.expr, z_case.expr, s_case.expr, n.expr]);
        let step_app = env.mk_apps(s_case.expr, &[n.expr, ih_call]);
        let rs = lams(env, &[m, z_case, s_case, n], step_app)?;
        (ty, rz, rs)
    };
    env.check_decl(Decl::Recursor {
        name: nat_rec,
        ind_name: ty_nat,
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        level_params: avec(alloc, &[u_name]),
        ty: nat_rec_ty,
        rules: avec(
            alloc,
            &[
                RecRule { ctor_name: nat_zero, nfields: 0, rhs: z_rhs },
                RecRule { ctor_name: nat_succ, nfields: 1, rhs: s_rhs },
            ],
        ),
    })?;

    let nat_rec_1 = env.mk_const(nat_rec, &[one_lvl]);
    let nat_rec_0 = env.mk_const(nat_rec, &[zero_lvl]);
    let nat2_to_nat = arrow2(env, nat_c, nat_c, nat_c)?;
    let nat_to_bool = arrow(env, nat_c, bool_c)?;
    let nat2_to_bool = arrow2(env, nat_c, nat_c, bool_c)?;
    let const_nat_m = {
        let n = fresh(env, nat_c);
        lam(env, n, nat_c)?
    };
    let const_bool_m = {
        let n = fresh(env, nat_c);
        lam(env, n, bool_c)?
    };
    let const_nat_to_bool_m = {
        let n = fresh(env, nat_c);
        lam(env, n, nat_to_bool)?
    };

    // Nat.pred : Nat → Nat := λ n => Nat.rec.{1} (λ _ => Nat) 0 (λ k _ => k) n
    let nat_pred = env.intern_name("Nat.pred");
    {
        let k = fresh(env, nat_c);
        let ih = fresh(env, nat_c);
        let step = lams(env, &[k, ih], k.expr)?;
        let n = fresh(env, nat_c);
        let body = env.mk_apps(nat_rec_1, &[const_nat_m, zero_c, step, n.expr]);
        let val = lam(env, n, body)?;
        check_def(env, nat_pred, &[], nat_to_nat, val, false)?;
    }
    let pred_c = env.mk_const(nat_pred, &[]);

    // Nat.add : Nat → Nat → Nat := λ m n => Nat.rec.{1} (λ _ => Nat) m (λ _ ih => Nat.succ ih) n
    let nat_add = env.intern_name("Nat.add");
    {
        let k = fresh(env, nat_c);
        let ih = fresh(env, nat_c);
        let succ_ih = env.mk_app(succ_c, ih.expr);
        let step = lams(env, &[k, ih], succ_ih)?;
        let m = fresh(env, nat_c);
        let n = fresh(env, nat_c);
        let body = env.mk_apps(nat_rec_1, &[const_nat_m, m.expr, step, n.expr]);
        let val = lams(env, &[m, n], body)?;
        check_def(env, nat_add, &[], nat2_to_nat, val, false)?;
    }
    let add_c = env.mk_const(nat_add, &[]);

    // Nat.sub : Nat → Nat → Nat := λ m n => Nat.rec.{1} (λ _ => Nat) m (λ _ ih => Nat.pred ih) n
    let nat_sub = env.intern_name("Nat.sub");
    {
        let k = fresh(env, nat_c);
        let ih = fresh(env, nat_c);
        let pred_ih = env.mk_app(pred_c, ih.expr);
        let step = lams(env, &[k, ih], pred_ih)?;
        let m = fresh(env, nat_c);
        let n = fresh(env, nat_c);
        let body = env.mk_apps(nat_rec_1, &[const_nat_m, m.expr, step, n.expr]);
        let val = lams(env, &[m, n], body)?;
        check_def(env, nat_sub, &[], nat2_to_nat, val, false)?;
    }
    let sub_c = env.mk_const(nat_sub, &[]);

    // Nat.mul : Nat → Nat → Nat := λ m n => Nat.rec.{1} (λ _ => Nat) 0 (λ _ ih => Nat.add ih m) n
    let nat_mul = env.intern_name("Nat.mul");
    {
        let m = fresh(env, nat_c);
        let n = fresh(env, nat_c);
        let k = fresh(env, nat_c);
        let ih = fresh(env, nat_c);
        let add_ih_m = env.mk_apps(add_c, &[ih.expr, m.expr]);
        let step = lams(env, &[k, ih], add_ih_m)?;
        let body = env.mk_apps(nat_rec_1, &[const_nat_m, zero_c, step, n.expr]);
        let val = lams(env, &[m, n], body)?;
        check_def(env, nat_mul, &[], nat2_to_nat, val, false)?;
    }
    let mul_c = env.mk_const(nat_mul, &[]);

    // Nat.ble : Nat → Nat → Bool
    let nat_ble = env.intern_name("Nat.ble");
    {
        let a = fresh(env, nat_c);
        let b_z = fresh(env, nat_c);
        let z_case = lam(env, b_z, bt_c)?;

        let k = fresh(env, nat_c);
        let ih = fresh(env, nat_to_bool);
        let b = fresh(env, nat_c);
        let b_pred = fresh(env, nat_c);
        let b_ih = fresh(env, bool_c);
        let ih_bpred = env.mk_app(ih.expr, b_pred.expr);
        let inner_step = lams(env, &[b_pred, b_ih], ih_bpred)?;
        let inner_rec = env.mk_apps(nat_rec_1, &[const_bool_m, bf_c, inner_step, b.expr]);
        let s_case = lams(env, &[k, ih, b], inner_rec)?;

        let body = env.mk_apps(nat_rec_1, &[const_nat_to_bool_m, z_case, s_case, a.expr]);
        let val = lam(env, a, body)?;
        check_def(env, nat_ble, &[], nat2_to_bool, val, false)?;
    }
    let ble_c = env.mk_const(nat_ble, &[]);

    // Nat.blt : Nat → Nat → Bool := λ a b => Nat.ble (Nat.succ a) b
    let nat_blt = env.intern_name("Nat.blt");
    {
        let a = fresh(env, nat_c);
        let b = fresh(env, nat_c);
        let sa = env.mk_app(succ_c, a.expr);
        let body = env.mk_apps(ble_c, &[sa, b.expr]);
        let val = lams(env, &[a, b], body)?;
        check_def(env, nat_blt, &[], nat2_to_bool, val, false)?;
    }
    let blt_c = env.mk_const(nat_blt, &[]);

    // Nat.beq : Nat → Nat → Bool
    let nat_beq = env.intern_name("Nat.beq");
    {
        let a = fresh(env, nat_c);
        let b_z = fresh(env, nat_c);
        let bz_k = fresh(env, nat_c);
        let bz_ih = fresh(env, bool_c);
        let bz_step = lams(env, &[bz_k, bz_ih], bf_c)?;
        let z_body = env.mk_apps(nat_rec_1, &[const_bool_m, bt_c, bz_step, b_z.expr]);
        let z_case = lam(env, b_z, z_body)?;

        let k = fresh(env, nat_c);
        let ih = fresh(env, nat_to_bool);
        let b = fresh(env, nat_c);
        let b_pred = fresh(env, nat_c);
        let b_ih = fresh(env, bool_c);
        let ih_bpred = env.mk_app(ih.expr, b_pred.expr);
        let inner_step = lams(env, &[b_pred, b_ih], ih_bpred)?;
        let inner_rec = env.mk_apps(nat_rec_1, &[const_bool_m, bf_c, inner_step, b.expr]);
        let s_case = lams(env, &[k, ih, b], inner_rec)?;

        let body = env.mk_apps(nat_rec_1, &[const_nat_to_bool_m, z_case, s_case, a.expr]);
        let val = lam(env, a, body)?;
        check_def(env, nat_beq, &[], nat2_to_bool, val, false)?;
    }
    let beq_c = env.mk_const(nat_beq, &[]);

    // Nat.le : Nat → Nat → Prop := λ a b => Eq Bool (Nat.ble a b) Bool.true
    let nat_le = env.intern_name("Nat.le");
    let nat2_to_prop = arrow2(env, nat_c, nat_c, prop)?;
    {
        let a = fresh(env, nat_c);
        let b = fresh(env, nat_c);
        let ble_ab = env.mk_apps(ble_c, &[a.expr, b.expr]);
        let body = logic.eq_expr(env, one_lvl, bool_c, ble_ab, bt_c);
        let val = lams(env, &[a, b], body)?;
        check_def(env, nat_le, &[], nat2_to_prop, val, false)?;
    }

    // Nat.lt : Nat → Nat → Prop := λ a b => Eq Bool (Nat.blt a b) Bool.true
    let nat_lt = env.intern_name("Nat.lt");
    {
        let a = fresh(env, nat_c);
        let b = fresh(env, nat_c);
        let blt_ab = env.mk_apps(blt_c, &[a.expr, b.expr]);
        let body = logic.eq_expr(env, one_lvl, bool_c, blt_ab, bt_c);
        let val = lams(env, &[a, b], body)?;
        check_def(env, nat_lt, &[], nat2_to_prop, val, false)?;
    }

    // Nat.isOdd : Nat → Bool := λ n => Nat.rec.{1} (λ _ => Bool) false (λ _ ih => Bool.not ih) n
    let nat_is_odd = env.intern_name("Nat.isOdd");
    {
        let k = fresh(env, nat_c);
        let ih = fresh(env, bool_c);
        let not_ih = env.mk_app(bnot_c, ih.expr);
        let step = lams(env, &[k, ih], not_ih)?;
        let n = fresh(env, nat_c);
        let body = env.mk_apps(nat_rec_1, &[const_bool_m, bf_c, step, n.expr]);
        let val = lam(env, n, body)?;
        check_def(env, nat_is_odd, &[], nat_to_bool, val, false)?;
    }
    let is_odd_c = env.mk_const(nat_is_odd, &[]);

    // Nat.div2 : Nat → Nat := λ n => Nat.rec.{1} (λ _ => Nat) 0 (λ k ih => cond (isOdd k) (succ ih) ih) n
    let nat_div2 = env.intern_name("Nat.div2");
    {
        let k = fresh(env, nat_c);
        let ih = fresh(env, nat_c);
        let odd_k = env.mk_app(is_odd_c, k.expr);
        let succ_ih = env.mk_app(succ_c, ih.expr);
        let step_body = env.mk_apps(bcond_1, &[nat_c, odd_k, succ_ih, ih.expr]);
        let step = lams(env, &[k, ih], step_body)?;
        let n = fresh(env, nat_c);
        let body = env.mk_apps(nat_rec_1, &[const_nat_m, zero_c, step, n.expr]);
        let val = lam(env, n, body)?;
        check_def(env, nat_div2, &[], nat_to_nat, val, false)?;
    }
    let div2_c = env.mk_const(nat_div2, &[]);

    // Nat.double : Nat → Nat := λ n => Nat.rec.{1} (λ _ => Nat) 0 (λ _ ih => succ (succ ih)) n
    // Linear-time doubling under call-by-name WHNF (evaluates `n` once instead of duplicating via `mul n 2`).
    let nat_double = env.intern_name("Nat.double");
    {
        let k = fresh(env, nat_c);
        let ih = fresh(env, nat_c);
        let s1 = env.mk_app(succ_c, ih.expr);
        let s2 = env.mk_app(succ_c, s1);
        let step = lams(env, &[k, ih], s2)?;
        let n = fresh(env, nat_c);
        let body = env.mk_apps(nat_rec_1, &[const_nat_m, zero_c, step, n.expr]);
        let val = lam(env, n, body)?;
        check_def(env, nat_double, &[], nat_to_nat, val, false)?;
    }
    let double_c = env.mk_const(nat_double, &[]);

    // Nat.bitOpAux : (Bool → Bool → Bool) → Nat → Nat → Nat → Nat
    // Short-circuits when `x == 0 && y == 0` and uses `Nat.double` so concrete WHNF is O(log(max(x, y))).
    let nat_bit_op_aux = env.intern_name("Nat.bitOpAux");
    {
        let b2b = arrow2(env, bool_c, bool_c, bool_c)?;
        let ty = arrow2(env, b2b, nat_c, nat2_to_nat)?;
        let f = fresh(env, b2b);
        let fuel = fresh(env, nat_c);
        let m_n = fresh(env, nat_c);
        let m = lam(env, m_n, nat2_to_nat)?;

        let z_x = fresh(env, nat_c);
        let z_y = fresh(env, nat_c);
        let z_case = lams(env, &[z_x, z_y], zero_c)?;

        let k = fresh(env, nat_c);
        let ih = fresh(env, nat2_to_nat);
        let x = fresh(env, nat_c);
        let y = fresh(env, nat_c);
        let dx = env.mk_app(div2_c, x.expr);
        let dy = env.mk_app(div2_c, y.expr);
        let rec_hi = env.mk_apps(ih.expr, &[dx, dy]);
        let hi_shifted = env.mk_app(double_c, rec_hi);
        let hi_plus_1 = env.mk_app(succ_c, hi_shifted);
        let ox = env.mk_app(is_odd_c, x.expr);
        let oy = env.mk_app(is_odd_c, y.expr);
        let bit_b = env.mk_apps(f.expr, &[ox, oy]);
        let step_val = env.mk_apps(bcond_1, &[nat_c, bit_b, hi_plus_1, hi_shifted]);
        let x_is_0 = env.mk_apps(beq_c, &[x.expr, zero_c]);
        let y_is_0 = env.mk_apps(beq_c, &[y.expr, zero_c]);
        let inner_done = env.mk_apps(bcond_1, &[nat_c, y_is_0, zero_c, step_val]);
        let combined = env.mk_apps(bcond_1, &[nat_c, x_is_0, inner_done, step_val]);
        let s_case = lams(env, &[k, ih, x, y], combined)?;

        let body = env.mk_apps(nat_rec_1, &[m, z_case, s_case, fuel.expr]);
        let val = lams(env, &[f, fuel], body)?;
        check_def(env, nat_bit_op_aux, &[], ty, val, false)?;
    }

    // Nat.divFuel : Nat → Nat → Nat → Nat
    //   divFuel fuel a b: repeated subtraction of `b` from `a` up to `fuel` steps.
    let nat_div_fuel = env.intern_name("Nat.divFuel");
    {
        let ty = arrow3(env, nat_c, nat_c, nat_c, nat_c)?;
        let fuel = fresh(env, nat_c);
        let a = fresh(env, nat_c);
        let b = fresh(env, nat_c);

        let m_n = fresh(env, nat_c);
        let m = lam(env, m_n, nat_to_nat)?;
        let z_cur = fresh(env, nat_c);
        let z_case = lam(env, z_cur, zero_c)?;

        let k = fresh(env, nat_c);
        let ih = fresh(env, nat_to_nat);
        let cur = fresh(env, nat_c);
        let cond = env.mk_apps(ble_c, &[b.expr, cur.expr]);
        let cur_sub_b = env.mk_apps(sub_c, &[cur.expr, b.expr]);
        let ih_sub = env.mk_app(ih.expr, cur_sub_b);
        let next_q = env.mk_app(succ_c, ih_sub);
        let step_body = env.mk_apps(bcond_1, &[nat_c, cond, next_q, zero_c]);
        let s_case = lams(env, &[k, ih, cur], step_body)?;

        let body = env.mk_apps(nat_rec_1, &[m, z_case, s_case, fuel.expr, a.expr]);
        let val = lams(env, &[fuel, a, b], body)?;
        check_def(env, nat_div_fuel, &[], ty, val, false)?;
    }

    // -------------------------------------------------------------------------
    // Constructive Nat Theorems (ZERO axioms)
    // -------------------------------------------------------------------------

    // 1. Nat.add_zero : ∀ n, Nat.add n 0 = n
    let thm_nat_add_zero = env.intern_name("Nat.add_zero");
    {
        let n = fresh(env, nat_c);
        let add_n_0 = env.mk_apps(add_c, &[n.expr, zero_c]);
        let eq_n = logic.eq_expr(env, one_lvl, nat_c, add_n_0, n.expr);
        let ty = pi(env, n, eq_n)?;
        let refl_n = logic.refl_expr(env, one_lvl, nat_c, n.expr);
        let pf = lam(env, n, refl_n)?;
        check_def(env, thm_nat_add_zero, &[], ty, pf, true)?;
    }

    // 2. Nat.zero_add : ∀ n, Nat.add 0 n = n
    let thm_nat_zero_add = env.intern_name("Nat.zero_add");
    {
        let n = fresh(env, nat_c);
        let add_0_n = env.mk_apps(add_c, &[zero_c, n.expr]);
        let eq_0n_n = logic.eq_expr(env, one_lvl, nat_c, add_0_n, n.expr);
        let ty = pi(env, n, eq_0n_n)?;
        let motive = lam(env, n, eq_0n_n)?;
        let base = logic.refl_expr(env, one_lvl, nat_c, zero_c);

        let k = fresh(env, nat_c);
        let add_0_k = env.mk_apps(add_c, &[zero_c, k.expr]);
        let ih_ty = logic.eq_expr(env, one_lvl, nat_c, add_0_k, k.expr);
        let ih = fresh(env, ih_ty);
        let step_body =
            logic.congr_arg_expr(env, one_lvl, one_lvl, nat_c, nat_c, succ_c, add_0_k, k.expr, ih.expr);
        let step = lams(env, &[k, ih], step_body)?;
        let pf = env.mk_apps(nat_rec_0, &[motive, base, step]);
        check_def(env, thm_nat_zero_add, &[], ty, pf, true)?;
    }
    let zero_add_c = env.mk_const(thm_nat_zero_add, &[]);

    // Helper: Nat.succ_add : ∀ m n, Nat.add (Nat.succ m) n = Nat.succ (Nat.add m n)
    let thm_nat_succ_add = env.intern_name("Nat.succ_add");
    {
        let m = fresh(env, nat_c);
        let n = fresh(env, nat_c);
        let sm = env.mk_app(succ_c, m.expr);
        let lhs = env.mk_apps(add_c, &[sm, n.expr]);
        let add_m_n = env.mk_apps(add_c, &[m.expr, n.expr]);
        let rhs = env.mk_app(succ_c, add_m_n);
        let eq_lr = logic.eq_expr(env, one_lvl, nat_c, lhs, rhs);
        let ty = pis(env, &[m, n], eq_lr)?;

        let motive = lam(env, n, eq_lr)?;
        let base = logic.refl_expr(env, one_lvl, nat_c, sm);
        let k = fresh(env, nat_c);
        let lhs_k = env.mk_apps(add_c, &[sm, k.expr]);
        let add_m_k = env.mk_apps(add_c, &[m.expr, k.expr]);
        let rhs_k = env.mk_app(succ_c, add_m_k);
        let ih_ty = logic.eq_expr(env, one_lvl, nat_c, lhs_k, rhs_k);
        let ih = fresh(env, ih_ty);
        let step_body =
            logic.congr_arg_expr(env, one_lvl, one_lvl, nat_c, nat_c, succ_c, lhs_k, rhs_k, ih.expr);
        let step = lams(env, &[k, ih], step_body)?;
        let rec_app = env.mk_apps(nat_rec_0, &[motive, base, step]);
        let pf = lam(env, m, rec_app)?;
        check_def(env, thm_nat_succ_add, &[], ty, pf, true)?;
    }
    let succ_add_c = env.mk_const(thm_nat_succ_add, &[]);

    // 3. Nat.add_comm : ∀ m n, Nat.add m n = Nat.add n m
    let thm_nat_add_comm = env.intern_name("Nat.add_comm");
    {
        let m = fresh(env, nat_c);
        let n = fresh(env, nat_c);
        let add_mn = env.mk_apps(add_c, &[m.expr, n.expr]);
        let add_nm = env.mk_apps(add_c, &[n.expr, m.expr]);
        let eq_comm = logic.eq_expr(env, one_lvl, nat_c, add_mn, add_nm);
        let ty = pis(env, &[m, n], eq_comm)?;

        let motive = lam(env, n, eq_comm)?;
        let add_0_m = env.mk_apps(add_c, &[zero_c, m.expr]);
        let zero_add_m = env.mk_app(zero_add_c, m.expr);
        let base = logic.symm_expr(env, one_lvl, nat_c, add_0_m, m.expr, zero_add_m);

        let k = fresh(env, nat_c);
        let add_mk = env.mk_apps(add_c, &[m.expr, k.expr]);
        let add_km = env.mk_apps(add_c, &[k.expr, m.expr]);
        let ih_ty = logic.eq_expr(env, one_lvl, nat_c, add_mk, add_km);
        let ih = fresh(env, ih_ty);
        let s_add_mk = env.mk_app(succ_c, add_mk);
        let s_add_km = env.mk_app(succ_c, add_km);
        let sk = env.mk_app(succ_c, k.expr);
        let add_sk_m = env.mk_apps(add_c, &[sk, m.expr]);
        let p1 = logic.congr_arg_expr(env, one_lvl, one_lvl, nat_c, nat_c, succ_c, add_mk, add_km, ih.expr);
        let p2_raw = env.mk_apps(succ_add_c, &[k.expr, m.expr]);
        let p2 = logic.symm_expr(env, one_lvl, nat_c, add_sk_m, s_add_km, p2_raw);
        let step_body = logic.trans_expr(env, one_lvl, nat_c, s_add_mk, s_add_km, add_sk_m, p1, p2);
        let step = lams(env, &[k, ih], step_body)?;
        let rec_app = env.mk_apps(nat_rec_0, &[motive, base, step]);
        let pf = lam(env, m, rec_app)?;
        check_def(env, thm_nat_add_comm, &[], ty, pf, true)?;
    }

    // 4. Nat.add_assoc : ∀ a b c, Nat.add (Nat.add a b) c = Nat.add a (Nat.add b c)
    let thm_nat_add_assoc = env.intern_name("Nat.add_assoc");
    {
        let a = fresh(env, nat_c);
        let b = fresh(env, nat_c);
        let c = fresh(env, nat_c);
        let ab = env.mk_apps(add_c, &[a.expr, b.expr]);
        let lhs = env.mk_apps(add_c, &[ab, c.expr]);
        let bc = env.mk_apps(add_c, &[b.expr, c.expr]);
        let rhs = env.mk_apps(add_c, &[a.expr, bc]);
        let eq_lr = logic.eq_expr(env, one_lvl, nat_c, lhs, rhs);
        let ty = pis(env, &[a, b, c], eq_lr)?;

        let motive = lam(env, c, eq_lr)?;
        let base = logic.refl_expr(env, one_lvl, nat_c, ab);
        let k = fresh(env, nat_c);
        let lhs_k = env.mk_apps(add_c, &[ab, k.expr]);
        let bk = env.mk_apps(add_c, &[b.expr, k.expr]);
        let rhs_k = env.mk_apps(add_c, &[a.expr, bk]);
        let ih_ty = logic.eq_expr(env, one_lvl, nat_c, lhs_k, rhs_k);
        let ih = fresh(env, ih_ty);
        let step_body =
            logic.congr_arg_expr(env, one_lvl, one_lvl, nat_c, nat_c, succ_c, lhs_k, rhs_k, ih.expr);
        let step = lams(env, &[k, ih], step_body)?;
        let rec_app = env.mk_apps(nat_rec_0, &[motive, base, step]);
        let pf = lams(env, &[a, b], rec_app)?;
        check_def(env, thm_nat_add_assoc, &[], ty, pf, true)?;
    }

    // 5. Nat.mul_zero : ∀ n, Nat.mul n 0 = 0
    let thm_nat_mul_zero = env.intern_name("Nat.mul_zero");
    {
        let n = fresh(env, nat_c);
        let lhs = env.mk_apps(mul_c, &[n.expr, zero_c]);
        let eq_0 = logic.eq_expr(env, one_lvl, nat_c, lhs, zero_c);
        let ty = pi(env, n, eq_0)?;
        let refl_0 = logic.refl_expr(env, one_lvl, nat_c, zero_c);
        let pf = lam(env, n, refl_0)?;
        check_def(env, thm_nat_mul_zero, &[], ty, pf, true)?;
    }

    // 6. Nat.mul_one : ∀ n, Nat.mul n 1 = n
    let thm_nat_mul_one = env.intern_name("Nat.mul_one");
    {
        let n = fresh(env, nat_c);
        let lhs = env.mk_apps(mul_c, &[n.expr, one_c]);
        let eq_n = logic.eq_expr(env, one_lvl, nat_c, lhs, n.expr);
        let ty = pi(env, n, eq_n)?;
        let pf_body = env.mk_app(zero_add_c, n.expr);
        let pf = lam(env, n, pf_body)?;
        check_def(env, thm_nat_mul_one, &[], ty, pf, true)?;
    }

    // 7. Nat.sub_zero : ∀ n, Nat.sub n 0 = n
    let thm_nat_sub_zero = env.intern_name("Nat.sub_zero");
    {
        let n = fresh(env, nat_c);
        let lhs = env.mk_apps(sub_c, &[n.expr, zero_c]);
        let eq_n = logic.eq_expr(env, one_lvl, nat_c, lhs, n.expr);
        let ty = pi(env, n, eq_n)?;
        let refl_n = logic.refl_expr(env, one_lvl, nat_c, n.expr);
        let pf = lam(env, n, refl_n)?;
        check_def(env, thm_nat_sub_zero, &[], ty, pf, true)?;
    }

    // Helper: Nat.sub_succ_succ : ∀ m n, Nat.sub (Nat.succ m) (Nat.succ n) = Nat.sub m n
    let thm_nat_sub_ss = env.intern_name("Nat.sub_succ_succ");
    {
        let m = fresh(env, nat_c);
        let n = fresh(env, nat_c);
        let sm = env.mk_app(succ_c, m.expr);
        let sn = env.mk_app(succ_c, n.expr);
        let lhs = env.mk_apps(sub_c, &[sm, sn]);
        let rhs = env.mk_apps(sub_c, &[m.expr, n.expr]);
        let eq_lr = logic.eq_expr(env, one_lvl, nat_c, lhs, rhs);
        let ty = pis(env, &[m, n], eq_lr)?;

        let motive = lam(env, n, eq_lr)?;
        let base = logic.refl_expr(env, one_lvl, nat_c, m.expr);
        let k = fresh(env, nat_c);
        let sk = env.mk_app(succ_c, k.expr);
        let lhs_k = env.mk_apps(sub_c, &[sm, sk]);
        let rhs_k = env.mk_apps(sub_c, &[m.expr, k.expr]);
        let ih_ty = logic.eq_expr(env, one_lvl, nat_c, lhs_k, rhs_k);
        let ih = fresh(env, ih_ty);
        let step_body =
            logic.congr_arg_expr(env, one_lvl, one_lvl, nat_c, nat_c, pred_c, lhs_k, rhs_k, ih.expr);
        let step = lams(env, &[k, ih], step_body)?;
        let rec_app = env.mk_apps(nat_rec_0, &[motive, base, step]);
        let pf = lam(env, m, rec_app)?;
        check_def(env, thm_nat_sub_ss, &[], ty, pf, true)?;
    }
    let sub_ss_c = env.mk_const(thm_nat_sub_ss, &[]);

    // 8. Nat.sub_self : ∀ n, Nat.sub n n = 0
    let thm_nat_sub_self = env.intern_name("Nat.sub_self");
    {
        let n = fresh(env, nat_c);
        let sub_nn = env.mk_apps(sub_c, &[n.expr, n.expr]);
        let eq_nn = logic.eq_expr(env, one_lvl, nat_c, sub_nn, zero_c);
        let ty = pi(env, n, eq_nn)?;
        let motive = lam(env, n, eq_nn)?;
        let base = logic.refl_expr(env, one_lvl, nat_c, zero_c);

        let k = fresh(env, nat_c);
        let sub_kk = env.mk_apps(sub_c, &[k.expr, k.expr]);
        let ih_ty = logic.eq_expr(env, one_lvl, nat_c, sub_kk, zero_c);
        let ih = fresh(env, ih_ty);
        let sk = env.mk_app(succ_c, k.expr);
        let sub_sk_sk = env.mk_apps(sub_c, &[sk, sk]);
        let p1 = env.mk_apps(sub_ss_c, &[k.expr, k.expr]);
        let step_body = logic.trans_expr(env, one_lvl, nat_c, sub_sk_sk, sub_kk, zero_c, p1, ih.expr);
        let step = lams(env, &[k, ih], step_body)?;
        let pf = env.mk_apps(nat_rec_0, &[motive, base, step]);
        check_def(env, thm_nat_sub_self, &[], ty, pf, true)?;
    }

    // Helper: Nat.beq_refl : ∀ n, Nat.beq n n = Bool.true
    let thm_nat_beq_refl = env.intern_name("Nat.beq_refl");
    {
        let n = fresh(env, nat_c);
        let beq_nn = env.mk_apps(beq_c, &[n.expr, n.expr]);
        let eq_beq = logic.eq_expr(env, one_lvl, bool_c, beq_nn, bt_c);
        let ty = pi(env, n, eq_beq)?;
        let motive = lam(env, n, eq_beq)?;
        let base = logic.refl_expr(env, one_lvl, bool_c, bt_c);
        let k = fresh(env, nat_c);
        let beq_kk = env.mk_apps(beq_c, &[k.expr, k.expr]);
        let ih_ty = logic.eq_expr(env, one_lvl, bool_c, beq_kk, bt_c);
        let ih = fresh(env, ih_ty);
        let step = lams(env, &[k, ih], ih.expr)?;
        let pf = env.mk_apps(nat_rec_0, &[motive, base, step]);
        check_def(env, thm_nat_beq_refl, &[], ty, pf, true)?;
    }

    // Helper: Nat.blt_irrefl : ∀ n, Nat.blt n n = Bool.false
    let thm_nat_blt_irrefl = env.intern_name("Nat.blt_irrefl");
    {
        let n = fresh(env, nat_c);
        let blt_nn = env.mk_apps(blt_c, &[n.expr, n.expr]);
        let eq_blt = logic.eq_expr(env, one_lvl, bool_c, blt_nn, bf_c);
        let ty = pi(env, n, eq_blt)?;
        let motive = lam(env, n, eq_blt)?;
        let base = logic.refl_expr(env, one_lvl, bool_c, bf_c);
        let k = fresh(env, nat_c);
        let blt_kk = env.mk_apps(blt_c, &[k.expr, k.expr]);
        let ih_ty = logic.eq_expr(env, one_lvl, bool_c, blt_kk, bf_c);
        let ih = fresh(env, ih_ty);
        let step = lams(env, &[k, ih], ih.expr)?;
        let pf = env.mk_apps(nat_rec_0, &[motive, base, step]);
        check_def(env, thm_nat_blt_irrefl, &[], ty, pf, true)?;
    }

    Ok(NatDecls {
        ty_nat,
        nat_zero,
        nat_succ,
        nat_rec,
        nat_pred,
        nat_add,
        nat_sub,
        nat_mul,
        nat_ble,
        nat_blt,
        nat_beq,
        nat_le,
        nat_lt,
        nat_is_odd,
        nat_div2,
        nat_bit_op_aux,
        nat_div_fuel,
        thm_nat_add_zero,
        thm_nat_zero_add,
        thm_nat_add_comm,
        thm_nat_add_assoc,
        thm_nat_mul_zero,
        thm_nat_mul_one,
        thm_nat_sub_zero,
        thm_nat_sub_ss,
        thm_nat_sub_self,
        thm_nat_beq_refl,
        thm_nat_blt_irrefl,
    })
}

// =================================================================================================
// Section 4: Word (Machine Value Domain) & 21 Constructive Word Theorems
// =================================================================================================

struct WordDecls {
    ty_word: NameId,
    word_mk: NameId,
    word_val: NameId,
    word_add: NameId,
    word_sub: NameId,
    word_mul: NameId,
    word_div: NameId,
    word_rem: NameId,
    word_and: NameId,
    word_or: NameId,
    word_xor: NameId,
    word_shl: NameId,
    word_shr: NameId,
    word_neg: NameId,
    word_not: NameId,
    word_eq: NameId,
    word_ne: NameId,
    word_lt: NameId,
    word_le: NameId,
    word_gt: NameId,
    word_ge: NameId,
    word_select: NameId,
    thm_word_add_zero: NameId,
    thm_word_zero_add: NameId,
    thm_word_add_comm: NameId,
    thm_word_add_assoc: NameId,
    thm_word_mul_zero: NameId,
    thm_word_mul_one: NameId,
    thm_word_sub_zero: NameId,
    thm_word_sub_self: NameId,
    thm_word_and_zero: NameId,
    thm_word_and_self: NameId,
    thm_word_or_zero: NameId,
    thm_word_or_self: NameId,
    thm_word_xor_zero: NameId,
    thm_word_xor_self: NameId,
    thm_word_select_true: NameId,
    thm_word_select_false: NameId,
    thm_word_select_same: NameId,
    thm_word_neg_neg: NameId,
    thm_word_not_not: NameId,
    thm_word_eq_refl: NameId,
    thm_word_eq_symm: NameId,
    thm_word_lt_irrefl: NameId,
    thm_word_rem_zero_mul_div: NameId,
}

struct WordBitSelfCtx {
    one_lvl: LevelId,
    word_c: ExprId,
    word0: ExprId,
    zero_c: ExprId,
    nat_c: ExprId,
    succ_c: ExprId,
    add_c: ExprId,
    bit_op_c: ExprId,
    beq_c: ExprId,
    beq_refl_c: ExprId,
    bool_c: ExprId,
    bt_c: ExprId,
    bcond_1: ExprId,
    eq_rec_01: ExprId,
    nat_rec_0: ExprId,
}

/// Constructive proof helper for `Word.and_self`, `Word.or_self`, and `Word.xor_self`:
/// - Base `0`: definitional `Eq.refl`.
/// - Step `succ n`: `Nat.beq (succ n) 0 ≡ false`, then rewrite `Nat.beq (succ n) (succ n) = true`
///   via `Eq.rec` + `Eq.symm (Nat.beq_refl (succ n))`.
fn prove_word_bit_self<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    ctx: &WordBitSelfCtx,
    thm_name: NameId,
    op_c: ExprId,
    bit_fn_c: ExprId,
    returns_self: bool,
) -> Result<(), KernelError> {
    let x = fresh(env, ctx.word_c);
    let rhs_x = if returns_self { x.expr } else { ctx.word0 };
    let op_xx = env.mk_apps(op_c, &[x.expr, x.expr]);
    let eq_xx = logic.eq_expr(env, ctx.one_lvl, ctx.word_c, op_xx, rhs_x);
    let ty = pi(env, x, eq_xx)?;
    let motive = lam(env, x, eq_xx)?;
    let base_val = if returns_self { ctx.zero_c } else { ctx.word0 };
    let base = logic.refl_expr(env, ctx.one_lvl, ctx.word_c, base_val);

    let n = fresh(env, ctx.nat_c);
    let sn = env.mk_app(ctx.succ_c, n.expr);
    let op_nn = env.mk_apps(op_c, &[n.expr, n.expr]);
    let ih_rhs = if returns_self { n.expr } else { ctx.word0 };
    let ih_ty = logic.eq_expr(env, ctx.one_lvl, ctx.word_c, op_nn, ih_rhs);
    let ih = fresh(env, ih_ty);

    let target_sn = if returns_self { sn } else { ctx.word0 };
    let fuel_sn = env.mk_apps(ctx.add_c, &[sn, sn]);
    let core_sn = env.mk_apps(ctx.bit_op_c, &[bit_fn_c, fuel_sn, sn, sn]);
    let beq_sn = env.mk_apps(ctx.beq_c, &[sn, sn]);
    let h_beq = env.mk_app(ctx.beq_refl_c, sn);
    let h_symm = logic.symm_expr(env, ctx.one_lvl, ctx.bool_c, beq_sn, ctx.bt_c, h_beq);

    let c_var = fresh(env, ctx.bool_c);
    let hc_ty = logic.eq_expr(env, ctx.one_lvl, ctx.bool_c, ctx.bt_c, c_var.expr);
    let hc_var = fresh(env, hc_ty);
    let cond_c = env.mk_apps(ctx.bcond_1, &[ctx.word_c, c_var.expr, target_sn, core_sn]);
    let eq_cond = logic.eq_expr(env, ctx.one_lvl, ctx.word_c, cond_c, target_sn);
    let eq_motive = lams(env, &[c_var, hc_var], eq_cond)?;
    let minor = logic.refl_expr(env, ctx.one_lvl, ctx.word_c, target_sn);
    let step_body =
        env.mk_apps(ctx.eq_rec_01, &[ctx.bool_c, ctx.bt_c, eq_motive, minor, beq_sn, h_symm]);
    let step = lams(env, &[n, ih], step_body)?;

    let pf = env.mk_apps(ctx.nat_rec_0, &[motive, base, step]);
    check_def(env, thm_name, &[], ty, pf, true)
}

fn install_word<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    bools: &BoolDecls,
    nats: &NatDecls,
) -> Result<WordDecls, KernelError> {
    let zero_lvl = env.level_zero();
    let one_lvl = env.mk_level_nat(1);
    let type0 = env.mk_type0();

    let bool_c = env.mk_const(bools.ty_bool, &[]);
    let bf_c = env.mk_const(bools.bool_false, &[]);
    let bt_c = env.mk_const(bools.bool_true, &[]);
    let bool_rec_0 = env.mk_const(bools.bool_rec, &[zero_lvl]);
    let bnot_c = env.mk_const(bools.bool_not, &[]);
    let band_c = env.mk_const(bools.bool_and, &[]);
    let bor_c = env.mk_const(bools.bool_or, &[]);
    let bxor_c = env.mk_const(bools.bool_xor, &[]);
    let bcond_1 = env.mk_const(bools.bool_cond, &[one_lvl]);

    let nat_c = env.mk_const(nats.ty_nat, &[]);
    let zero_c = env.mk_const(nats.nat_zero, &[]);
    let succ_c = env.mk_const(nats.nat_succ, &[]);
    let nat_rec_1 = env.mk_const(nats.nat_rec, &[one_lvl]);
    let nat_rec_0 = env.mk_const(nats.nat_rec, &[zero_lvl]);
    let pred_c = env.mk_const(nats.nat_pred, &[]);
    let add_c = env.mk_const(nats.nat_add, &[]);
    let sub_c = env.mk_const(nats.nat_sub, &[]);
    let mul_c = env.mk_const(nats.nat_mul, &[]);
    let ble_c = env.mk_const(nats.nat_ble, &[]);
    let blt_c = env.mk_const(nats.nat_blt, &[]);
    let beq_c = env.mk_const(nats.nat_beq, &[]);
    let is_odd_c = env.mk_const(nats.nat_is_odd, &[]);
    let div2_c = env.mk_const(nats.nat_div2, &[]);
    let bit_op_c = env.mk_const(nats.nat_bit_op_aux, &[]);
    let div_fuel_c = env.mk_const(nats.nat_div_fuel, &[]);
    let beq_refl_c = env.mk_const(nats.thm_nat_beq_refl, &[]);
    let eq_rec_01 = env.mk_const(logic.eq_rec, &[zero_lvl, one_lvl]);

    // Word : Type 0 := Nat
    let ty_word = env.intern_name("Word");
    check_def(env, ty_word, &[], type0, nat_c, false)?;
    let word_c = env.mk_const(ty_word, &[]);

    // Word.mk : Nat → Word := λ n => n
    let word_mk = env.intern_name("Word.mk");
    {
        let ty = arrow(env, nat_c, word_c)?;
        let n = fresh(env, nat_c);
        let val = lam(env, n, n.expr)?;
        check_def(env, word_mk, &[], ty, val, false)?;
    }
    let word_mk_c = env.mk_const(word_mk, &[]);

    // Word.val : Word → Nat := λ w => w
    let word_val = env.intern_name("Word.val");
    {
        let ty = arrow(env, word_c, nat_c)?;
        let w = fresh(env, word_c);
        let val = lam(env, w, w.expr)?;
        check_def(env, word_val, &[], ty, val, false)?;
    }

    let lit0 = env.mk_lit_nat(0);
    let lit1 = env.mk_lit_nat(1);
    let word0 = env.mk_app(word_mk_c, lit0);
    let word1 = env.mk_app(word_mk_c, lit1);
    let w_to_w = arrow(env, word_c, word_c)?;
    let w2_to_w = arrow2(env, word_c, word_c, word_c)?;
    let w2_to_b = arrow2(env, word_c, word_c, bool_c)?;

    // Word.add / Word.sub / Word.mul := Nat.add / Nat.sub / Nat.mul
    let word_add = env.intern_name("Word.add");
    check_def(env, word_add, &[], w2_to_w, add_c, false)?;
    let word_add_c = env.mk_const(word_add, &[]);

    let word_sub = env.intern_name("Word.sub");
    check_def(env, word_sub, &[], w2_to_w, sub_c, false)?;
    let word_sub_c = env.mk_const(word_sub, &[]);

    let word_mul = env.intern_name("Word.mul");
    check_def(env, word_mul, &[], w2_to_w, mul_c, false)?;
    let word_mul_c = env.mk_const(word_mul, &[]);

    // Word.div : Word → Word → Word := λ a b => cond (beq b 0) 0 (divFuel a a b)
    let word_div = env.intern_name("Word.div");
    {
        let a = fresh(env, word_c);
        let b = fresh(env, word_c);
        let b_is_0 = env.mk_apps(beq_c, &[b.expr, word0]);
        let q = env.mk_apps(div_fuel_c, &[a.expr, a.expr, b.expr]);
        let body = env.mk_apps(bcond_1, &[word_c, b_is_0, word0, q]);
        let val = lams(env, &[a, b], body)?;
        check_def(env, word_div, &[], w2_to_w, val, false)?;
    }
    let word_div_c = env.mk_const(word_div, &[]);

    // Word.rem : Word → Word → Word := λ a b => cond (beq b 0) a (sub a (mul (div a b) b))
    let word_rem = env.intern_name("Word.rem");
    {
        let a = fresh(env, word_c);
        let b = fresh(env, word_c);
        let b_is_0 = env.mk_apps(beq_c, &[b.expr, word0]);
        let q = env.mk_apps(word_div_c, &[a.expr, b.expr]);
        let qb = env.mk_apps(mul_c, &[q, b.expr]);
        let rem = env.mk_apps(sub_c, &[a.expr, qb]);
        let body = env.mk_apps(bcond_1, &[word_c, b_is_0, a.expr, rem]);
        let val = lams(env, &[a, b], body)?;
        check_def(env, word_rem, &[], w2_to_w, val, false)?;
    }
    let word_rem_c = env.mk_const(word_rem, &[]);

    // Word.and / Word.or / Word.xor: exact bitwise ops with fast `y == 0` and `x == y` branches
    // so both concrete evaluation AND symbolic algebraic laws are constructive and axiom-free.
    let word_and = env.intern_name("Word.and");
    {
        let x = fresh(env, word_c);
        let y = fresh(env, word_c);
        let y_is_0 = env.mk_apps(beq_c, &[y.expr, word0]);
        let x_eq_y = env.mk_apps(beq_c, &[x.expr, y.expr]);
        let fuel = env.mk_apps(add_c, &[x.expr, y.expr]);
        let core = env.mk_apps(bit_op_c, &[band_c, fuel, x.expr, y.expr]);
        let inner = env.mk_apps(bcond_1, &[word_c, x_eq_y, x.expr, core]);
        let body = env.mk_apps(bcond_1, &[word_c, y_is_0, word0, inner]);
        let val = lams(env, &[x, y], body)?;
        check_def(env, word_and, &[], w2_to_w, val, false)?;
    }
    let word_and_c = env.mk_const(word_and, &[]);

    let word_or = env.intern_name("Word.or");
    {
        let x = fresh(env, word_c);
        let y = fresh(env, word_c);
        let y_is_0 = env.mk_apps(beq_c, &[y.expr, word0]);
        let x_eq_y = env.mk_apps(beq_c, &[x.expr, y.expr]);
        let fuel = env.mk_apps(add_c, &[x.expr, y.expr]);
        let core = env.mk_apps(bit_op_c, &[bor_c, fuel, x.expr, y.expr]);
        let inner = env.mk_apps(bcond_1, &[word_c, x_eq_y, x.expr, core]);
        let body = env.mk_apps(bcond_1, &[word_c, y_is_0, x.expr, inner]);
        let val = lams(env, &[x, y], body)?;
        check_def(env, word_or, &[], w2_to_w, val, false)?;
    }
    let word_or_c = env.mk_const(word_or, &[]);

    let word_xor = env.intern_name("Word.xor");
    {
        let x = fresh(env, word_c);
        let y = fresh(env, word_c);
        let y_is_0 = env.mk_apps(beq_c, &[y.expr, word0]);
        let x_eq_y = env.mk_apps(beq_c, &[x.expr, y.expr]);
        let fuel = env.mk_apps(add_c, &[x.expr, y.expr]);
        let core = env.mk_apps(bit_op_c, &[bxor_c, fuel, x.expr, y.expr]);
        let inner = env.mk_apps(bcond_1, &[word_c, x_eq_y, word0, core]);
        let body = env.mk_apps(bcond_1, &[word_c, y_is_0, x.expr, inner]);
        let val = lams(env, &[x, y], body)?;
        check_def(env, word_xor, &[], w2_to_w, val, false)?;
    }
    let word_xor_c = env.mk_const(word_xor, &[]);

    // Word.shl : Word → Word → Word := λ a b => Nat.rec (λ _ => Word) a (λ _ ih => add ih ih) b
    let const_word_m = {
        let n = fresh(env, nat_c);
        lam(env, n, word_c)?
    };
    let word_shl = env.intern_name("Word.shl");
    {
        let a = fresh(env, word_c);
        let b = fresh(env, word_c);
        let k = fresh(env, nat_c);
        let ih = fresh(env, word_c);
        let dbl = env.mk_apps(add_c, &[ih.expr, ih.expr]);
        let step = lams(env, &[k, ih], dbl)?;
        let body = env.mk_apps(nat_rec_1, &[const_word_m, a.expr, step, b.expr]);
        let val = lams(env, &[a, b], body)?;
        check_def(env, word_shl, &[], w2_to_w, val, false)?;
    }

    // Word.shr : Word → Word → Word := λ a b => Nat.rec (λ _ => Word) a (λ _ ih => div2 ih) b
    let word_shr = env.intern_name("Word.shr");
    {
        let a = fresh(env, word_c);
        let b = fresh(env, word_c);
        let k = fresh(env, nat_c);
        let ih = fresh(env, word_c);
        let half = env.mk_app(div2_c, ih.expr);
        let step = lams(env, &[k, ih], half)?;
        let body = env.mk_apps(nat_rec_1, &[const_word_m, a.expr, step, b.expr]);
        let val = lams(env, &[a, b], body)?;
        check_def(env, word_shr, &[], w2_to_w, val, false)?;
    }

    // Word.not : Word → Word := λ x => cond (Nat.isOdd x) (Nat.pred x) (Nat.succ x)
    // Total constructive involution on `Word` (`x ^ 1`: flips bit 0, so `not (not x) = x`).
    let word_not = env.intern_name("Word.not");
    {
        let x = fresh(env, word_c);
        let odd_x = env.mk_app(is_odd_c, x.expr);
        let px = env.mk_app(pred_c, x.expr);
        let sx = env.mk_app(succ_c, x.expr);
        let body = env.mk_apps(bcond_1, &[word_c, odd_x, px, sx]);
        let val = lam(env, x, body)?;
        check_def(env, word_not, &[], w_to_w, val, false)?;
    }
    let word_not_c = env.mk_const(word_not, &[]);

    // Word.neg : Word → Word := λ x => Nat.rec (λ _ => Word) 0 (λ k _ => Nat.succ (Word.not k)) x
    // Total constructive involution fixing `0` (`neg 0 = 0`, `neg (neg x) = x`).
    let word_neg = env.intern_name("Word.neg");
    {
        let x = fresh(env, word_c);
        let k = fresh(env, nat_c);
        let ih = fresh(env, word_c);
        let not_k = env.mk_app(word_not_c, k.expr);
        let s_not_k = env.mk_app(succ_c, not_k);
        let step = lams(env, &[k, ih], s_not_k)?;
        let body = env.mk_apps(nat_rec_1, &[const_word_m, zero_c, step, x.expr]);
        let val = lam(env, x, body)?;
        check_def(env, word_neg, &[], w_to_w, val, false)?;
    }
    let word_neg_c = env.mk_const(word_neg, &[]);

    // Word comparisons & select
    let word_eq = env.intern_name("Word.eq");
    check_def(env, word_eq, &[], w2_to_b, beq_c, false)?;
    let word_eq_c = env.mk_const(word_eq, &[]);

    let word_ne = env.intern_name("Word.ne");
    {
        let a = fresh(env, word_c);
        let b = fresh(env, word_c);
        let eq_ab = env.mk_apps(beq_c, &[a.expr, b.expr]);
        let body = env.mk_app(bnot_c, eq_ab);
        let val = lams(env, &[a, b], body)?;
        check_def(env, word_ne, &[], w2_to_b, val, false)?;
    }

    let word_lt = env.intern_name("Word.lt");
    check_def(env, word_lt, &[], w2_to_b, blt_c, false)?;
    let word_lt_c = env.mk_const(word_lt, &[]);

    let word_le = env.intern_name("Word.le");
    check_def(env, word_le, &[], w2_to_b, ble_c, false)?;

    let word_gt = env.intern_name("Word.gt");
    {
        let a = fresh(env, word_c);
        let b = fresh(env, word_c);
        let body = env.mk_apps(blt_c, &[b.expr, a.expr]);
        let val = lams(env, &[a, b], body)?;
        check_def(env, word_gt, &[], w2_to_b, val, false)?;
    }

    let word_ge = env.intern_name("Word.ge");
    {
        let a = fresh(env, word_c);
        let b = fresh(env, word_c);
        let body = env.mk_apps(ble_c, &[b.expr, a.expr]);
        let val = lams(env, &[a, b], body)?;
        check_def(env, word_ge, &[], w2_to_b, val, false)?;
    }

    // Word.select : Bool → Word → Word → Word := λ c a b => Bool.cond.{1} Word c a b
    let word_select = env.intern_name("Word.select");
    {
        let ty = arrow3(env, bool_c, word_c, word_c, word_c)?;
        let c = fresh(env, bool_c);
        let a = fresh(env, word_c);
        let b = fresh(env, word_c);
        let body = env.mk_apps(bcond_1, &[word_c, c.expr, a.expr, b.expr]);
        let val = lams(env, &[c, a, b], body)?;
        check_def(env, word_select, &[], ty, val, false)?;
    }
    let word_select_c = env.mk_const(word_select, &[]);

    // -------------------------------------------------------------------------
    // Constructive Word Theorems (21 theorems, ZERO axioms)
    // -------------------------------------------------------------------------

    let thm_word_add_zero = env.intern_name("Word.add_zero");
    {
        let x = fresh(env, word_c);
        let lhs = env.mk_apps(word_add_c, &[x.expr, word0]);
        let eq_x = logic.eq_expr(env, one_lvl, word_c, lhs, x.expr);
        let ty = pi(env, x, eq_x)?;
        let pf = env.mk_const(nats.thm_nat_add_zero, &[]);
        check_def(env, thm_word_add_zero, &[], ty, pf, true)?;
    }

    let thm_word_zero_add = env.intern_name("Word.zero_add");
    {
        let x = fresh(env, word_c);
        let lhs = env.mk_apps(word_add_c, &[word0, x.expr]);
        let eq_x = logic.eq_expr(env, one_lvl, word_c, lhs, x.expr);
        let ty = pi(env, x, eq_x)?;
        let pf = env.mk_const(nats.thm_nat_zero_add, &[]);
        check_def(env, thm_word_zero_add, &[], ty, pf, true)?;
    }

    let thm_word_add_comm = env.intern_name("Word.add_comm");
    {
        let x = fresh(env, word_c);
        let y = fresh(env, word_c);
        let lhs = env.mk_apps(word_add_c, &[x.expr, y.expr]);
        let rhs = env.mk_apps(word_add_c, &[y.expr, x.expr]);
        let eq_lr = logic.eq_expr(env, one_lvl, word_c, lhs, rhs);
        let ty = pis(env, &[x, y], eq_lr)?;
        let pf = env.mk_const(nats.thm_nat_add_comm, &[]);
        check_def(env, thm_word_add_comm, &[], ty, pf, true)?;
    }

    let thm_word_add_assoc = env.intern_name("Word.add_assoc");
    {
        let x = fresh(env, word_c);
        let y = fresh(env, word_c);
        let z = fresh(env, word_c);
        let xy = env.mk_apps(word_add_c, &[x.expr, y.expr]);
        let lhs = env.mk_apps(word_add_c, &[xy, z.expr]);
        let yz = env.mk_apps(word_add_c, &[y.expr, z.expr]);
        let rhs = env.mk_apps(word_add_c, &[x.expr, yz]);
        let eq_lr = logic.eq_expr(env, one_lvl, word_c, lhs, rhs);
        let ty = pis(env, &[x, y, z], eq_lr)?;
        let pf = env.mk_const(nats.thm_nat_add_assoc, &[]);
        check_def(env, thm_word_add_assoc, &[], ty, pf, true)?;
    }

    let thm_word_mul_zero = env.intern_name("Word.mul_zero");
    {
        let x = fresh(env, word_c);
        let lhs = env.mk_apps(word_mul_c, &[x.expr, word0]);
        let eq_0 = logic.eq_expr(env, one_lvl, word_c, lhs, word0);
        let ty = pi(env, x, eq_0)?;
        let pf = env.mk_const(nats.thm_nat_mul_zero, &[]);
        check_def(env, thm_word_mul_zero, &[], ty, pf, true)?;
    }

    let thm_word_mul_one = env.intern_name("Word.mul_one");
    {
        let x = fresh(env, word_c);
        let lhs = env.mk_apps(word_mul_c, &[x.expr, word1]);
        let eq_x = logic.eq_expr(env, one_lvl, word_c, lhs, x.expr);
        let ty = pi(env, x, eq_x)?;
        let pf = env.mk_const(nats.thm_nat_mul_one, &[]);
        check_def(env, thm_word_mul_one, &[], ty, pf, true)?;
    }

    let thm_word_sub_zero = env.intern_name("Word.sub_zero");
    {
        let x = fresh(env, word_c);
        let lhs = env.mk_apps(word_sub_c, &[x.expr, word0]);
        let eq_x = logic.eq_expr(env, one_lvl, word_c, lhs, x.expr);
        let ty = pi(env, x, eq_x)?;
        let pf = env.mk_const(nats.thm_nat_sub_zero, &[]);
        check_def(env, thm_word_sub_zero, &[], ty, pf, true)?;
    }

    let thm_word_sub_self = env.intern_name("Word.sub_self");
    {
        let x = fresh(env, word_c);
        let lhs = env.mk_apps(word_sub_c, &[x.expr, x.expr]);
        let eq_0 = logic.eq_expr(env, one_lvl, word_c, lhs, word0);
        let ty = pi(env, x, eq_0)?;
        let pf = env.mk_const(nats.thm_nat_sub_self, &[]);
        check_def(env, thm_word_sub_self, &[], ty, pf, true)?;
    }

    // Word.and_zero / Word.or_zero / Word.xor_zero (definitional via `Nat.beq 0 0 = true`)
    let thm_word_and_zero = env.intern_name("Word.and_zero");
    {
        let x = fresh(env, word_c);
        let lhs = env.mk_apps(word_and_c, &[x.expr, word0]);
        let eq_0 = logic.eq_expr(env, one_lvl, word_c, lhs, word0);
        let ty = pi(env, x, eq_0)?;
        let refl_0 = logic.refl_expr(env, one_lvl, word_c, word0);
        let pf = lam(env, x, refl_0)?;
        check_def(env, thm_word_and_zero, &[], ty, pf, true)?;
    }

    let thm_word_or_zero = env.intern_name("Word.or_zero");
    {
        let x = fresh(env, word_c);
        let lhs = env.mk_apps(word_or_c, &[x.expr, word0]);
        let eq_x = logic.eq_expr(env, one_lvl, word_c, lhs, x.expr);
        let ty = pi(env, x, eq_x)?;
        let refl_x = logic.refl_expr(env, one_lvl, word_c, x.expr);
        let pf = lam(env, x, refl_x)?;
        check_def(env, thm_word_or_zero, &[], ty, pf, true)?;
    }

    let thm_word_xor_zero = env.intern_name("Word.xor_zero");
    {
        let x = fresh(env, word_c);
        let lhs = env.mk_apps(word_xor_c, &[x.expr, word0]);
        let eq_x = logic.eq_expr(env, one_lvl, word_c, lhs, x.expr);
        let ty = pi(env, x, eq_x)?;
        let refl_x = logic.refl_expr(env, one_lvl, word_c, x.expr);
        let pf = lam(env, x, refl_x)?;
        check_def(env, thm_word_xor_zero, &[], ty, pf, true)?;
    }

    let bit_ctx = WordBitSelfCtx {
        one_lvl,
        word_c,
        word0,
        zero_c,
        nat_c,
        succ_c,
        add_c,
        bit_op_c,
        beq_c,
        beq_refl_c,
        bool_c,
        bt_c,
        bcond_1,
        eq_rec_01,
        nat_rec_0,
    };

    let thm_word_and_self = env.intern_name("Word.and_self");
    prove_word_bit_self(env, logic, &bit_ctx, thm_word_and_self, word_and_c, band_c, true)?;

    let thm_word_or_self = env.intern_name("Word.or_self");
    prove_word_bit_self(env, logic, &bit_ctx, thm_word_or_self, word_or_c, bor_c, true)?;

    let thm_word_xor_self = env.intern_name("Word.xor_self");
    prove_word_bit_self(env, logic, &bit_ctx, thm_word_xor_self, word_xor_c, bxor_c, false)?;

    // Word.select_true / Word.select_false / Word.select_same
    let thm_word_select_true = env.intern_name("Word.select_true");
    {
        let a = fresh(env, word_c);
        let b = fresh(env, word_c);
        let lhs = env.mk_apps(word_select_c, &[bt_c, a.expr, b.expr]);
        let eq_a = logic.eq_expr(env, one_lvl, word_c, lhs, a.expr);
        let ty = pis(env, &[a, b], eq_a)?;
        let refl_a = logic.refl_expr(env, one_lvl, word_c, a.expr);
        let pf = lams(env, &[a, b], refl_a)?;
        check_def(env, thm_word_select_true, &[], ty, pf, true)?;
    }

    let thm_word_select_false = env.intern_name("Word.select_false");
    {
        let a = fresh(env, word_c);
        let b = fresh(env, word_c);
        let lhs = env.mk_apps(word_select_c, &[bf_c, a.expr, b.expr]);
        let eq_b = logic.eq_expr(env, one_lvl, word_c, lhs, b.expr);
        let ty = pis(env, &[a, b], eq_b)?;
        let refl_b = logic.refl_expr(env, one_lvl, word_c, b.expr);
        let pf = lams(env, &[a, b], refl_b)?;
        check_def(env, thm_word_select_false, &[], ty, pf, true)?;
    }

    let thm_word_select_same = env.intern_name("Word.select_same");
    {
        let c = fresh(env, bool_c);
        let a = fresh(env, word_c);
        let lhs = env.mk_apps(word_select_c, &[c.expr, a.expr, a.expr]);
        let eq_sel = logic.eq_expr(env, one_lvl, word_c, lhs, a.expr);
        let ty = pis(env, &[c, a], eq_sel)?;
        let motive = lam(env, c, eq_sel)?;
        let refl_a = logic.refl_expr(env, one_lvl, word_c, a.expr);
        let body = env.mk_apps(bool_rec_0, &[motive, refl_a, refl_a, c.expr]);
        let pf = lams(env, &[c, a], body)?;
        check_def(env, thm_word_select_same, &[], ty, pf, true)?;
    }

    // Helper: Word.not_not_succ_aux : ∀ (k : Nat) (b : Bool), Eq Bool (Nat.isOdd k) b → Eq Word (Word.not (Word.not (Nat.succ k))) (Nat.succ k)
    let thm_not_not_succ_aux = env.intern_name("Word.not_not_succ_aux");
    {
        let k = fresh(env, nat_c);
        let b = fresh(env, bool_c);
        let odd_k = env.mk_app(is_odd_c, k.expr);
        let sk = env.mk_app(succ_c, k.expr);
        let ssk = env.mk_app(succ_c, sk);
        let sssk = env.mk_app(succ_c, ssk);
        let not_sk = env.mk_app(word_not_c, sk);
        let not_not_sk = env.mk_app(word_not_c, not_sk);
        let goal_k = logic.eq_expr(env, one_lvl, word_c, not_not_sk, sk);
        let h_ty = logic.eq_expr(env, one_lvl, bool_c, odd_k, b.expr);
        let h = fresh(env, h_ty);
        let ty = pis(env, &[k, b, h], goal_k)?;

        let motive_b_inner = pi(env, h, goal_k)?;
        let motive_b = lam(env, b, motive_b_inner)?;

        // Shared motive `m1` for rewriting `Word.not (Nat.succ k)` using `h : isOdd k = b`:
        let c1 = fresh(env, bool_c);
        let hc1_ty = logic.eq_expr(env, one_lvl, bool_c, odd_k, c1.expr);
        let hc1 = fresh(env, hc1_ty);
        let not_c1 = env.mk_app(bnot_c, c1.expr);
        let pred_sk = env.mk_app(pred_c, sk);
        let rhs_m1 = env.mk_apps(bcond_1, &[word_c, not_c1, pred_sk, ssk]);
        let eq_m1 = logic.eq_expr(env, one_lvl, word_c, not_sk, rhs_m1);
        let m1 = lams(env, &[c1, hc1], eq_m1)?;
        let minor1 = logic.refl_expr(env, one_lvl, word_c, not_sk);

        // Branch `b = false`: `not (succ k) = k`, so `not (not (succ k)) = not k = succ k`.
        let case_false = {
            let hf_ty = logic.eq_expr(env, one_lvl, bool_c, odd_k, bf_c);
            let hf = fresh(env, hf_ty);
            let p1 = env.mk_apps(eq_rec_01, &[bool_c, odd_k, m1, minor1, bf_c, hf.expr]);
            let p2 = logic.congr_arg_expr(
                env, one_lvl, one_lvl, word_c, word_c, word_not_c, not_sk, k.expr, p1,
            );
            let not_k = env.mk_app(word_not_c, k.expr);
            let c3 = fresh(env, bool_c);
            let hc3_ty = logic.eq_expr(env, one_lvl, bool_c, odd_k, c3.expr);
            let hc3 = fresh(env, hc3_ty);
            let pk = env.mk_app(pred_c, k.expr);
            let rhs_m3 = env.mk_apps(bcond_1, &[word_c, c3.expr, pk, sk]);
            let eq_m3 = logic.eq_expr(env, one_lvl, word_c, not_k, rhs_m3);
            let m3 = lams(env, &[c3, hc3], eq_m3)?;
            let minor3 = logic.refl_expr(env, one_lvl, word_c, not_k);
            let p3 = env.mk_apps(eq_rec_01, &[bool_c, odd_k, m3, minor3, bf_c, hf.expr]);
            let body = logic.trans_expr(env, one_lvl, word_c, not_not_sk, not_k, sk, p2, p3);
            lam(env, hf, body)?
        };

        // Branch `b = true`: `not (succ k) = succ (succ k)`, so `not (not (succ k)) = not (succ (succ k)) = succ k`.
        let case_true = {
            let ht_ty = logic.eq_expr(env, one_lvl, bool_c, odd_k, bt_c);
            let ht = fresh(env, ht_ty);
            let q1 = env.mk_apps(eq_rec_01, &[bool_c, odd_k, m1, minor1, bt_c, ht.expr]);
            let q2 = logic.congr_arg_expr(
                env, one_lvl, one_lvl, word_c, word_c, word_not_c, not_sk, ssk, q1,
            );
            let not_ssk = env.mk_app(word_not_c, ssk);
            let c3 = fresh(env, bool_c);
            let hc3_ty = logic.eq_expr(env, one_lvl, bool_c, odd_k, c3.expr);
            let hc3 = fresh(env, hc3_ty);
            let not_c3 = env.mk_app(bnot_c, c3.expr);
            let not_not_c3 = env.mk_app(bnot_c, not_c3);
            let pred_ssk = env.mk_app(pred_c, ssk);
            let rhs_m3t = env.mk_apps(bcond_1, &[word_c, not_not_c3, pred_ssk, sssk]);
            let eq_m3t = logic.eq_expr(env, one_lvl, word_c, not_ssk, rhs_m3t);
            let m3t = lams(env, &[c3, hc3], eq_m3t)?;
            let minor3t = logic.refl_expr(env, one_lvl, word_c, not_ssk);
            let q3 = env.mk_apps(eq_rec_01, &[bool_c, odd_k, m3t, minor3t, bt_c, ht.expr]);
            let body = logic.trans_expr(env, one_lvl, word_c, not_not_sk, not_ssk, sk, q2, q3);
            lam(env, ht, body)?
        };

        let body = env.mk_apps(bool_rec_0, &[motive_b, case_false, case_true, b.expr, h.expr]);
        let pf = lams(env, &[k, b, h], body)?;
        check_def(env, thm_not_not_succ_aux, &[], ty, pf, true)?;
    }
    let not_not_succ_aux_c = env.mk_const(thm_not_not_succ_aux, &[]);

    // Word.not_not : ∀ (x : Word), Eq Word (Word.not (Word.not x)) x
    let thm_word_not_not = env.intern_name("Word.not_not");
    {
        let x = fresh(env, word_c);
        let not_x = env.mk_app(word_not_c, x.expr);
        let lhs = env.mk_app(word_not_c, not_x);
        let eq_nn = logic.eq_expr(env, one_lvl, word_c, lhs, x.expr);
        let ty = pi(env, x, eq_nn)?;
        let motive = lam(env, x, eq_nn)?;
        let base = logic.refl_expr(env, one_lvl, word_c, zero_c);

        let k = fresh(env, nat_c);
        let not_k = env.mk_app(word_not_c, k.expr);
        let not_not_k = env.mk_app(word_not_c, not_k);
        let ih_ty = logic.eq_expr(env, one_lvl, word_c, not_not_k, k.expr);
        let ih = fresh(env, ih_ty);
        let odd_k = env.mk_app(is_odd_c, k.expr);
        let refl_odd = logic.refl_expr(env, one_lvl, bool_c, odd_k);
        let step_body = env.mk_apps(not_not_succ_aux_c, &[k.expr, odd_k, refl_odd]);
        let step = lams(env, &[k, ih], step_body)?;
        let pf = env.mk_apps(nat_rec_0, &[motive, base, step]);
        check_def(env, thm_word_not_not, &[], ty, pf, true)?;
    }
    let word_not_not_c = env.mk_const(thm_word_not_not, &[]);

    // Word.neg_neg : ∀ (x : Word), Eq Word (Word.neg (Word.neg x)) x
    let thm_word_neg_neg = env.intern_name("Word.neg_neg");
    {
        let x = fresh(env, word_c);
        let neg_x = env.mk_app(word_neg_c, x.expr);
        let lhs = env.mk_app(word_neg_c, neg_x);
        let eq_nn = logic.eq_expr(env, one_lvl, word_c, lhs, x.expr);
        let ty = pi(env, x, eq_nn)?;
        let motive = lam(env, x, eq_nn)?;
        let base = logic.refl_expr(env, one_lvl, word_c, zero_c);

        let k = fresh(env, nat_c);
        let neg_k = env.mk_app(word_neg_c, k.expr);
        let neg_neg_k = env.mk_app(word_neg_c, neg_k);
        let ih_ty = logic.eq_expr(env, one_lvl, word_c, neg_neg_k, k.expr);
        let ih = fresh(env, ih_ty);
        let not_k = env.mk_app(word_not_c, k.expr);
        let not_not_k = env.mk_app(word_not_c, not_k);
        let pf_not_k = env.mk_app(word_not_not_c, k.expr);
        let step_body = logic.congr_arg_expr(
            env, one_lvl, one_lvl, word_c, word_c, succ_c, not_not_k, k.expr, pf_not_k,
        );
        let step = lams(env, &[k, ih], step_body)?;
        let pf = env.mk_apps(nat_rec_0, &[motive, base, step]);
        check_def(env, thm_word_neg_neg, &[], ty, pf, true)?;
    }

    // Word.eq_refl : ∀ (x : Word), Eq Bool (Word.eq x x) Bool.true
    let thm_word_eq_refl = env.intern_name("Word.eq_refl");
    {
        let x = fresh(env, word_c);
        let eq_xx = env.mk_apps(word_eq_c, &[x.expr, x.expr]);
        let eq_true = logic.eq_expr(env, one_lvl, bool_c, eq_xx, bt_c);
        let ty = pi(env, x, eq_true)?;
        let pf = beq_refl_c;
        check_def(env, thm_word_eq_refl, &[], ty, pf, true)?;
    }

    // Word.lt_irrefl : ∀ (x : Word), Eq Bool (Word.lt x x) Bool.false
    let thm_word_lt_irrefl = env.intern_name("Word.lt_irrefl");
    {
        let x = fresh(env, word_c);
        let lt_xx = env.mk_apps(word_lt_c, &[x.expr, x.expr]);
        let eq_false = logic.eq_expr(env, one_lvl, bool_c, lt_xx, bf_c);
        let ty = pi(env, x, eq_false)?;
        let pf = env.mk_const(nats.thm_nat_blt_irrefl, &[]);
        check_def(env, thm_word_lt_irrefl, &[], ty, pf, true)?;
    }

    let (thm_word_eq_symm, thm_word_rem_zero_mul_div) =
        install_word_div_theorems(env, logic, bools, nats, word_c, word0, word_eq_c, word_mul_c, word_div_c, word_rem_c)?;

    Ok(WordDecls {
        ty_word,
        word_mk,
        word_val,
        word_add,
        word_sub,
        word_mul,
        word_div,
        word_rem,
        word_and,
        word_or,
        word_xor,
        word_shl,
        word_shr,
        word_neg,
        word_not,
        word_eq,
        word_ne,
        word_lt,
        word_le,
        word_gt,
        word_ge,
        word_select,
        thm_word_add_zero,
        thm_word_zero_add,
        thm_word_add_comm,
        thm_word_add_assoc,
        thm_word_mul_zero,
        thm_word_mul_one,
        thm_word_sub_zero,
        thm_word_sub_self,
        thm_word_and_zero,
        thm_word_and_self,
        thm_word_or_zero,
        thm_word_or_self,
        thm_word_xor_zero,
        thm_word_xor_self,
        thm_word_select_true,
        thm_word_select_false,
        thm_word_select_same,
        thm_word_neg_neg,
        thm_word_not_not,
        thm_word_eq_refl,
        thm_word_eq_symm,
        thm_word_lt_irrefl,
        thm_word_rem_zero_mul_div,
    })
}

fn mk_div_fuel_zero_case<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    one_lvl: LevelId,
    nat_c: ExprId,
    zero_c: ExprId,
    bool_c: ExprId,
    bt_c: ExprId,
    mul_c: ExprId,
    ble_c: ExprId,
    zero_mul_c: ExprId,
    eq_rec_01: ExprId,
    a_e: ExprId,
    b_e: ExprId,
) -> Result<ExprId, KernelError> {
    let mul_0b = env.mk_apps(mul_c, &[zero_c, b_e]);
    let zm = env.mk_app(zero_mul_c, b_e);
    let zm_sym = logic.symm_expr(env, one_lvl, nat_c, mul_0b, zero_c, zm);
    let t_v = fresh(env, nat_c);
    let ht_ty = logic.eq_expr(env, one_lvl, nat_c, zero_c, t_v.expr);
    let ht_v = fresh(env, ht_ty);
    let ble_ta = env.mk_apps(ble_c, &[t_v.expr, a_e]);
    let m_body = logic.eq_expr(env, one_lvl, bool_c, ble_ta, bt_c);
    let m = lams(env, &[t_v, ht_v], m_body)?;
    let minor = logic.refl_expr(env, one_lvl, bool_c, bt_c);
    Ok(env.mk_apps(eq_rec_01, &[nat_c, zero_c, m, minor, mul_0b, zm_sym]))
}

/// Shared handles for constructive Euclidean division & `Word.eq` symmetry theorems.
struct WordDivCtx {
    one_lvl: LevelId,
    prop: ExprId,
    true_c: ExprId,
    true_intro_c: ExprId,
    false_c: ExprId,
    false_rec_0: ExprId,
    eq_rec_01: ExprId,
    bool_c: ExprId,
    bf_c: ExprId,
    bt_c: ExprId,
    bool_rec_0: ExprId,
    bool_rec_1: ExprId,
    bcond_1: ExprId,
    nat_c: ExprId,
    zero_c: ExprId,
    succ_c: ExprId,
    nat_rec_0: ExprId,
    add_c: ExprId,
    sub_c: ExprId,
    mul_c: ExprId,
    ble_c: ExprId,
    beq_c: ExprId,
    div_fuel_c: ExprId,
    add_comm_c: ExprId,
    add_assoc_c: ExprId,
    sub_ss_c: ExprId,
    word_c: ExprId,
    word0: ExprId,
    word_eq_c: ExprId,
    word_mul_c: ExprId,
    word_div_c: ExprId,
    word_rem_c: ExprId,
}

/// 1. `Bool.false_ne_true_elim : ∀ (P : Prop), Eq Bool Bool.false Bool.true → P`
fn install_false_ne_true<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    c: &WordDivCtx,
) -> Result<ExprId, KernelError> {
    let thm_false_ne_true = env.intern_name("Bool.false_ne_true_elim");
    let p = fresh(env, c.prop);
    let h_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, c.bf_c, c.bt_c);
    let h = fresh(env, h_ty);
    let ty = pis(env, &[p, h], p.expr)?;

    let b_m = fresh(env, c.bool_c);
    let const_prop_m = lam(env, b_m, c.prop)?;
    let b_v = fresh(env, c.bool_c);
    let hb_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, c.bf_c, b_v.expr);
    let hb_v = fresh(env, hb_ty);
    let disc_b = env.mk_apps(c.bool_rec_1, &[const_prop_m, c.true_c, c.false_c, b_v.expr]);
    let eq_motive = lams(env, &[b_v, hb_v], disc_b)?;
    let h_false = env.mk_apps(c.eq_rec_01, &[c.bool_c, c.bf_c, eq_motive, c.true_intro_c, c.bt_c, h.expr]);

    let f_v = fresh(env, c.false_c);
    let f_motive = lam(env, f_v, p.expr)?;
    let elim = env.mk_apps(c.false_rec_0, &[f_motive, h_false]);
    let pf = lams(env, &[p, h], elim)?;
    check_def(env, thm_false_ne_true, &[], ty, pf, true)?;
    Ok(env.mk_const(thm_false_ne_true, &[]))
}

/// 2. `Word.eq_symm : ∀ (a b : Word), Eq Bool (Word.eq a b) Bool.true → Eq Bool (Word.eq b a) Bool.true`
fn install_word_eq_symm<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    c: &WordDivCtx,
    fnt_c: ExprId,
) -> Result<NameId, KernelError> {
    let thm_word_eq_symm = env.intern_name("Word.eq_symm");
    let a = fresh(env, c.word_c);
    let b = fresh(env, c.word_c);
    let eq_ab = env.mk_apps(c.word_eq_c, &[a.expr, b.expr]);
    let eq_ba = env.mk_apps(c.word_eq_c, &[b.expr, a.expr]);
    let h_ab = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_ab, c.bt_c);
    let h_ba = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_ba, c.bt_c);
    let body_ab = arrow(env, h_ab, h_ba)?;
    let ty = pis(env, &[a, b], body_ab)?;

    let motive_a_body = pi(env, b, body_ab)?;
    let motive_a = lam(env, a, motive_a_body)?;

    // Base a = 0: Nat.rec on b
    let b0 = fresh(env, c.nat_c);
    let eq_0b = env.mk_apps(c.beq_c, &[c.zero_c, b0.expr]);
    let eq_b0 = env.mk_apps(c.beq_c, &[b0.expr, c.zero_c]);
    let h_0b_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_0b, c.bt_c);
    let h_b0_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_b0, c.bt_c);
    let m_b0_body = arrow(env, h_0b_ty, h_b0_ty)?;
    let m_b0 = lam(env, b0, m_b0_body)?;
    let eq_tt = logic.eq_expr(env, c.one_lvl, c.bool_c, c.bt_c, c.bt_c);
    let h_00 = fresh(env, eq_tt);
    let refl_bt = logic.refl_expr(env, c.one_lvl, c.bool_c, c.bt_c);
    let base_00 = lam(env, h_00, refl_bt)?;
    let bk = fresh(env, c.nat_c);
    let bk_eq_0 = env.mk_apps(c.beq_c, &[c.zero_c, bk.expr]);
    let bk_eq_1 = env.mk_apps(c.beq_c, &[bk.expr, c.zero_c]);
    let p_bk0 = logic.eq_expr(env, c.one_lvl, c.bool_c, bk_eq_0, c.bt_c);
    let p_bk1 = logic.eq_expr(env, c.one_lvl, c.bool_c, bk_eq_1, c.bt_c);
    let ih_bk_ty = arrow(env, p_bk0, p_bk1)?;
    let ih_bk = fresh(env, ih_bk_ty);
    let sbk = env.mk_app(c.succ_c, bk.expr);
    let beq_0_sbk = env.mk_apps(c.beq_c, &[c.zero_c, sbk]);
    let beq_sbk_0 = env.mk_apps(c.beq_c, &[sbk, c.zero_c]);
    let h_0s_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_0_sbk, c.bt_c);
    let g_s0_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_sbk_0, c.bt_c);
    let h_0s = fresh(env, h_0s_ty);
    let elim_0s = env.mk_apps(fnt_c, &[g_s0_ty, h_0s.expr]);
    let step_0s = lams(env, &[bk, ih_bk, h_0s], elim_0s)?;
    let base_a = env.mk_apps(c.nat_rec_0, &[m_b0, base_00, step_0s]);

    // Step a = succ a': Nat.rec on b
    let a_k = fresh(env, c.nat_c);
    let b_ih = fresh(env, c.nat_c);
    let ak_b = env.mk_apps(c.beq_c, &[a_k.expr, b_ih.expr]);
    let b_ak = env.mk_apps(c.beq_c, &[b_ih.expr, a_k.expr]);
    let p_ak_b = logic.eq_expr(env, c.one_lvl, c.bool_c, ak_b, c.bt_c);
    let p_b_ak = logic.eq_expr(env, c.one_lvl, c.bool_c, b_ak, c.bt_c);
    let ih_a_inner = arrow(env, p_ak_b, p_b_ak)?;
    let ih_a_ty = pi(env, b_ih, ih_a_inner)?;
    let ih_a = fresh(env, ih_a_ty);
    let sak = env.mk_app(c.succ_c, a_k.expr);

    let bs = fresh(env, c.nat_c);
    let eq_sb = env.mk_apps(c.beq_c, &[sak, bs.expr]);
    let eq_bs = env.mk_apps(c.beq_c, &[bs.expr, sak]);
    let p_sb = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_sb, c.bt_c);
    let p_bs = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_bs, c.bt_c);
    let m_bs_body = arrow(env, p_sb, p_bs)?;
    let m_bs = lam(env, bs, m_bs_body)?;

    let beq_sak_0 = env.mk_apps(c.beq_c, &[sak, c.zero_c]);
    let beq_0_sak = env.mk_apps(c.beq_c, &[c.zero_c, sak]);
    let h_s0_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_sak_0, c.bt_c);
    let g_0s_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_0_sak, c.bt_c);
    let h_s0 = fresh(env, h_s0_ty);
    let elim_s0 = env.mk_apps(fnt_c, &[g_0s_ty, h_s0.expr]);
    let base_s0 = lam(env, h_s0, elim_s0)?;

    let b2 = fresh(env, c.nat_c);
    let beq_sak_b2 = env.mk_apps(c.beq_c, &[sak, b2.expr]);
    let beq_b2_sak = env.mk_apps(c.beq_c, &[b2.expr, sak]);
    let p_sak_b2 = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_sak_b2, c.bt_c);
    let p_b2_sak = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_b2_sak, c.bt_c);
    let ih_b2_ty = arrow(env, p_sak_b2, p_b2_sak)?;
    let ih_b2 = fresh(env, ih_b2_ty);
    let sb2 = env.mk_app(c.succ_c, b2.expr);
    let beq_sak_sb2 = env.mk_apps(c.beq_c, &[sak, sb2]);
    let h_ss_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_sak_sb2, c.bt_c);
    let h_ss = fresh(env, h_ss_ty);
    let call_ih = env.mk_apps(ih_a.expr, &[b2.expr, h_ss.expr]);
    let step_ss = lams(env, &[b2, ih_b2, h_ss], call_ih)?;

    let step_a_body = env.mk_apps(c.nat_rec_0, &[m_bs, base_s0, step_ss]);
    let step_a = lams(env, &[a_k, ih_a], step_a_body)?;

    let pf = env.mk_apps(c.nat_rec_0, &[motive_a, base_a, step_a]);
    check_def(env, thm_word_eq_symm, &[], ty, pf, true)?;
    Ok(thm_word_eq_symm)
}

/// 3. `Nat.zero_mul : ∀ n, Nat.mul 0 n = 0`
fn install_nat_zero_mul<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    c: &WordDivCtx,
) -> Result<ExprId, KernelError> {
    let thm_nat_zero_mul = env.intern_name("Nat.zero_mul");
    let n = fresh(env, c.nat_c);
    let lhs = env.mk_apps(c.mul_c, &[c.zero_c, n.expr]);
    let eq_0 = logic.eq_expr(env, c.one_lvl, c.nat_c, lhs, c.zero_c);
    let ty = pi(env, n, eq_0)?;
    let motive = lam(env, n, eq_0)?;
    let base = logic.refl_expr(env, c.one_lvl, c.nat_c, c.zero_c);
    let k = fresh(env, c.nat_c);
    let mul_0k = env.mk_apps(c.mul_c, &[c.zero_c, k.expr]);
    let ih_ty = logic.eq_expr(env, c.one_lvl, c.nat_c, mul_0k, c.zero_c);
    let ih = fresh(env, ih_ty);
    let step = lams(env, &[k, ih], ih.expr)?;
    let pf = env.mk_apps(c.nat_rec_0, &[motive, base, step]);
    check_def(env, thm_nat_zero_mul, &[], ty, pf, true)?;
    Ok(env.mk_const(thm_nat_zero_mul, &[]))
}

/// 4. `Nat.succ_mul : ∀ m n, Nat.mul (Nat.succ m) n = Nat.add (Nat.mul m n) n`
fn install_nat_succ_mul<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    c: &WordDivCtx,
) -> Result<ExprId, KernelError> {
    let thm_nat_succ_mul = env.intern_name("Nat.succ_mul");
    let m = fresh(env, c.nat_c);
    let n = fresh(env, c.nat_c);
    let sm = env.mk_app(c.succ_c, m.expr);
    let lhs = env.mk_apps(c.mul_c, &[sm, n.expr]);
    let mn = env.mk_apps(c.mul_c, &[m.expr, n.expr]);
    let rhs = env.mk_apps(c.add_c, &[mn, n.expr]);
    let eq_lr = logic.eq_expr(env, c.one_lvl, c.nat_c, lhs, rhs);
    let ty = pis(env, &[m, n], eq_lr)?;

    let motive = lam(env, n, eq_lr)?;
    let base = logic.refl_expr(env, c.one_lvl, c.nat_c, c.zero_c);

    let k = fresh(env, c.nat_c);
    let sm_k = env.mk_apps(c.mul_c, &[sm, k.expr]);
    let m_k = env.mk_apps(c.mul_c, &[m.expr, k.expr]);
    let mk_plus_k = env.mk_apps(c.add_c, &[m_k, k.expr]);
    let ih_ty = logic.eq_expr(env, c.one_lvl, c.nat_c, sm_k, mk_plus_k);
    let ih = fresh(env, ih_ty);

    let z = fresh(env, c.nat_c);
    let z_plus_m = env.mk_apps(c.add_c, &[z.expr, m.expr]);
    let fn_add_m = lam(env, z, z_plus_m)?;
    let t0 = env.mk_apps(c.add_c, &[sm_k, m.expr]);
    let t1 = env.mk_apps(c.add_c, &[mk_plus_k, m.expr]);
    let p1 = logic.congr_arg_expr(env, c.one_lvl, c.one_lvl, c.nat_c, c.nat_c, fn_add_m, sm_k, mk_plus_k, ih.expr);

    let k_plus_m = env.mk_apps(c.add_c, &[k.expr, m.expr]);
    let t2 = env.mk_apps(c.add_c, &[m_k, k_plus_m]);
    let p2 = env.mk_apps(c.add_assoc_c, &[m_k, k.expr, m.expr]);

    let m_plus_k = env.mk_apps(c.add_c, &[m.expr, k.expr]);
    let t3 = env.mk_apps(c.add_c, &[m_k, m_plus_k]);
    let z2 = fresh(env, c.nat_c);
    let mk_plus_z2 = env.mk_apps(c.add_c, &[m_k, z2.expr]);
    let fn_mk_add = lam(env, z2, mk_plus_z2)?;
    let comm_km = env.mk_apps(c.add_comm_c, &[k.expr, m.expr]);
    let p3 = logic.congr_arg_expr(env, c.one_lvl, c.one_lvl, c.nat_c, c.nat_c, fn_mk_add, k_plus_m, m_plus_k, comm_km);

    let mk_plus_m = env.mk_apps(c.add_c, &[m_k, m.expr]);
    let t4 = env.mk_apps(c.add_c, &[mk_plus_m, k.expr]);
    let assoc_mk = env.mk_apps(c.add_assoc_c, &[m_k, m.expr, k.expr]);
    let p4 = logic.symm_expr(env, c.one_lvl, c.nat_c, t4, t3, assoc_mk);

    let p12 = logic.trans_expr(env, c.one_lvl, c.nat_c, t0, t1, t2, p1, p2);
    let p123 = logic.trans_expr(env, c.one_lvl, c.nat_c, t0, t2, t3, p12, p3);
    let p1234 = logic.trans_expr(env, c.one_lvl, c.nat_c, t0, t3, t4, p123, p4);
    let step_body = logic.congr_arg_expr(env, c.one_lvl, c.one_lvl, c.nat_c, c.nat_c, c.succ_c, t0, t4, p1234);

    let step = lams(env, &[k, ih], step_body)?;
    let rec_app = env.mk_apps(c.nat_rec_0, &[motive, base, step]);
    let pf = lam(env, m, rec_app)?;
    check_def(env, thm_nat_succ_mul, &[], ty, pf, true)?;
    Ok(env.mk_const(thm_nat_succ_mul, &[]))
}

/// 5. `Nat.ble_add_of_ble_sub`
fn install_nat_ble_add_of_ble_sub<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    c: &WordDivCtx,
    fnt_c: ExprId,
) -> Result<ExprId, KernelError> {
    let thm_ble_add = env.intern_name("Nat.ble_add_of_ble_sub");
    let b = fresh(env, c.nat_c);
    let a = fresh(env, c.nat_c);
    let x = fresh(env, c.nat_c);
    let ble_ba = env.mk_apps(c.ble_c, &[b.expr, a.expr]);
    let p_ba = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_ba, c.bt_c);
    let sub_ab = env.mk_apps(c.sub_c, &[a.expr, b.expr]);
    let ble_x_sub = env.mk_apps(c.ble_c, &[x.expr, sub_ab]);
    let p_sub = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_x_sub, c.bt_c);
    let add_xb = env.mk_apps(c.add_c, &[x.expr, b.expr]);
    let ble_add_a = env.mk_apps(c.ble_c, &[add_xb, a.expr]);
    let p_goal = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_add_a, c.bt_c);
    let inner = arrow2(env, p_ba, p_sub, p_goal)?;
    let body_b = pis(env, &[a, x], inner)?;
    let ty = pi(env, b, body_b)?;
    let motive_b = lam(env, b, body_b)?;

    // Base b = 0: λ a x _ h_sub => h_sub
    let a0 = fresh(env, c.nat_c);
    let x0 = fresh(env, c.nat_c);
    let ble_0_a0 = env.mk_apps(c.ble_c, &[c.zero_c, a0.expr]);
    let h0_ba_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_0_a0, c.bt_c);
    let h0_ba = fresh(env, h0_ba_ty);
    let sub_a0_0 = env.mk_apps(c.sub_c, &[a0.expr, c.zero_c]);
    let ble_x0_sub = env.mk_apps(c.ble_c, &[x0.expr, sub_a0_0]);
    let h0_sub_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_x0_sub, c.bt_c);
    let h0_sub = fresh(env, h0_sub_ty);
    let base_b = lams(env, &[a0, x0, h0_ba, h0_sub], h0_sub.expr)?;

    // Step b = succ b': Nat.rec on a
    let b_k = fresh(env, c.nat_c);
    let a_ih = fresh(env, c.nat_c);
    let x_ih = fresh(env, c.nat_c);
    let ih_b_ty = {
        let e_ba = env.mk_apps(c.ble_c, &[b_k.expr, a_ih.expr]);
        let q_ba = logic.eq_expr(env, c.one_lvl, c.bool_c, e_ba, c.bt_c);
        let e_sub0 = env.mk_apps(c.sub_c, &[a_ih.expr, b_k.expr]);
        let e_sub = env.mk_apps(c.ble_c, &[x_ih.expr, e_sub0]);
        let q_sub = logic.eq_expr(env, c.one_lvl, c.bool_c, e_sub, c.bt_c);
        let e_add0 = env.mk_apps(c.add_c, &[x_ih.expr, b_k.expr]);
        let e_add = env.mk_apps(c.ble_c, &[e_add0, a_ih.expr]);
        let q_goal = logic.eq_expr(env, c.one_lvl, c.bool_c, e_add, c.bt_c);
        let arr = arrow2(env, q_ba, q_sub, q_goal)?;
        pis(env, &[a_ih, x_ih], arr)?
    };
    let ih_b = fresh(env, ih_b_ty);
    let sbk = env.mk_app(c.succ_c, b_k.expr);

    let a_m = fresh(env, c.nat_c);
    let x_m = fresh(env, c.nat_c);
    let ma_body = {
        let e_ba = env.mk_apps(c.ble_c, &[sbk, a_m.expr]);
        let q_ba = logic.eq_expr(env, c.one_lvl, c.bool_c, e_ba, c.bt_c);
        let e_sub0 = env.mk_apps(c.sub_c, &[a_m.expr, sbk]);
        let e_sub = env.mk_apps(c.ble_c, &[x_m.expr, e_sub0]);
        let q_sub = logic.eq_expr(env, c.one_lvl, c.bool_c, e_sub, c.bt_c);
        let e_add0 = env.mk_apps(c.add_c, &[x_m.expr, sbk]);
        let e_add = env.mk_apps(c.ble_c, &[e_add0, a_m.expr]);
        let q_goal = logic.eq_expr(env, c.one_lvl, c.bool_c, e_add, c.bt_c);
        let arr = arrow2(env, q_ba, q_sub, q_goal)?;
        pi(env, x_m, arr)?
    };
    let motive_a = lam(env, a_m, ma_body)?;

    // a = 0: ble (succ b') 0 = false = true -> False.rec
    let x_a0 = fresh(env, c.nat_c);
    let ble_sbk_0 = env.mk_apps(c.ble_c, &[sbk, c.zero_c]);
    let h_ba0_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_sbk_0, c.bt_c);
    let h_ba0 = fresh(env, h_ba0_ty);
    let sub_0_sbk = env.mk_apps(c.sub_c, &[c.zero_c, sbk]);
    let ble_xa0_sub = env.mk_apps(c.ble_c, &[x_a0.expr, sub_0_sbk]);
    let h_sub0_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_xa0_sub, c.bt_c);
    let h_sub0 = fresh(env, h_sub0_ty);
    let add_xa0_sbk = env.mk_apps(c.add_c, &[x_a0.expr, sbk]);
    let ble_xa0_0 = env.mk_apps(c.ble_c, &[add_xa0_sbk, c.zero_c]);
    let g_a0 = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_xa0_0, c.bt_c);
    let elim_a0 = env.mk_apps(fnt_c, &[g_a0, h_ba0.expr]);
    let base_a = lams(env, &[x_a0, h_ba0, h_sub0], elim_a0)?;

    // a = succ a': transport h_sub along Nat.sub_succ_succ a' b', apply ih_b a' x
    let a_k = fresh(env, c.nat_c);
    let x_ih_a = fresh(env, c.nat_c);
    let ih_a_ty = {
        let e_ba = env.mk_apps(c.ble_c, &[sbk, a_k.expr]);
        let q_ba = logic.eq_expr(env, c.one_lvl, c.bool_c, e_ba, c.bt_c);
        let e_sub0 = env.mk_apps(c.sub_c, &[a_k.expr, sbk]);
        let e_sub = env.mk_apps(c.ble_c, &[x_ih_a.expr, e_sub0]);
        let q_sub = logic.eq_expr(env, c.one_lvl, c.bool_c, e_sub, c.bt_c);
        let e_add0 = env.mk_apps(c.add_c, &[x_ih_a.expr, sbk]);
        let e_add = env.mk_apps(c.ble_c, &[e_add0, a_k.expr]);
        let q_goal = logic.eq_expr(env, c.one_lvl, c.bool_c, e_add, c.bt_c);
        let arr = arrow2(env, q_ba, q_sub, q_goal)?;
        pi(env, x_ih_a, arr)?
    };
    let ih_a = fresh(env, ih_a_ty);
    let sak = env.mk_app(c.succ_c, a_k.expr);
    let x_s = fresh(env, c.nat_c);
    let ble_sbk_sak = env.mk_apps(c.ble_c, &[sbk, sak]);
    let h_bas_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_sbk_sak, c.bt_c);
    let h_bas = fresh(env, h_bas_ty);
    let sub_ss_lhs = env.mk_apps(c.sub_c, &[sak, sbk]);
    let sub_ss_rhs = env.mk_apps(c.sub_c, &[a_k.expr, b_k.expr]);
    let ble_xs_lhs = env.mk_apps(c.ble_c, &[x_s.expr, sub_ss_lhs]);
    let h_subs_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_xs_lhs, c.bt_c);
    let h_subs = fresh(env, h_subs_ty);

    let t_v = fresh(env, c.nat_c);
    let ht_ty = logic.eq_expr(env, c.one_lvl, c.nat_c, sub_ss_lhs, t_v.expr);
    let ht_v = fresh(env, ht_ty);
    let ble_xs_t = env.mk_apps(c.ble_c, &[x_s.expr, t_v.expr]);
    let eq_m_body = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_xs_t, c.bt_c);
    let eq_m = lams(env, &[t_v, ht_v], eq_m_body)?;
    let pf_sub_ss = env.mk_apps(c.sub_ss_c, &[a_k.expr, b_k.expr]);
    let h_sub_transported =
        env.mk_apps(c.eq_rec_01, &[c.nat_c, sub_ss_lhs, eq_m, h_subs.expr, sub_ss_rhs, pf_sub_ss]);
    let step_a_body = env.mk_apps(ih_b.expr, &[a_k.expr, x_s.expr, h_bas.expr, h_sub_transported]);
    let step_a = lams(env, &[a_k, ih_a, x_s, h_bas, h_subs], step_a_body)?;

    let step_b_body = env.mk_apps(c.nat_rec_0, &[motive_a, base_a, step_a]);
    let step_b = lams(env, &[b_k, ih_b], step_b_body)?;

    let pf = env.mk_apps(c.nat_rec_0, &[motive_b, base_b, step_b]);
    check_def(env, thm_ble_add, &[], ty, pf, true)?;
    Ok(env.mk_const(thm_ble_add, &[]))
}

/// 6. `Nat.divFuel_mul_ble : ∀ fuel a b, Nat.ble (Nat.mul (Nat.divFuel fuel a b) b) a = true`
fn install_nat_div_fuel_mul_ble<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    c: &WordDivCtx,
    zero_mul_c: ExprId,
    succ_mul_c: ExprId,
    ble_add_c: ExprId,
) -> Result<ExprId, KernelError> {
    let thm_div_fuel_ble = env.intern_name("Nat.divFuel_mul_ble");
    let f = fresh(env, c.nat_c);
    let a = fresh(env, c.nat_c);
    let b = fresh(env, c.nat_c);
    let q_f = env.mk_apps(c.div_fuel_c, &[f.expr, a.expr, b.expr]);
    let qb_f = env.mk_apps(c.mul_c, &[q_f, b.expr]);
    let ble_qb_a = env.mk_apps(c.ble_c, &[qb_f, a.expr]);
    let eq_f = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_qb_a, c.bt_c);
    let body_f = pis(env, &[a, b], eq_f)?;
    let ty = pi(env, f, body_f)?;
    let motive_f = lam(env, f, body_f)?;

    // Base fuel = 0
    let a0 = fresh(env, c.nat_c);
    let b0 = fresh(env, c.nat_c);
    let z0_body = mk_div_fuel_zero_case(
        env, logic, c.one_lvl, c.nat_c, c.zero_c, c.bool_c, c.bt_c, c.mul_c, c.ble_c, zero_mul_c, c.eq_rec_01,
        a0.expr, b0.expr,
    )?;
    let base_f = lams(env, &[a0, b0], z0_body)?;

    // Step fuel = succ f'
    let f_k = fresh(env, c.nat_c);
    let a_ih = fresh(env, c.nat_c);
    let b_ih = fresh(env, c.nat_c);
    let ih_f_ty = {
        let q = env.mk_apps(c.div_fuel_c, &[f_k.expr, a_ih.expr, b_ih.expr]);
        let qb = env.mk_apps(c.mul_c, &[q, b_ih.expr]);
        let ble_q = env.mk_apps(c.ble_c, &[qb, a_ih.expr]);
        let e = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_q, c.bt_c);
        pis(env, &[a_ih, b_ih], e)?
    };
    let ih_f = fresh(env, ih_f_ty);

    let a_s = fresh(env, c.nat_c);
    let b_s = fresh(env, c.nat_c);
    let ble_ba = env.mk_apps(c.ble_c, &[b_s.expr, a_s.expr]);
    let a_sub_b = env.mk_apps(c.sub_c, &[a_s.expr, b_s.expr]);
    let q_sub = env.mk_apps(c.div_fuel_c, &[f_k.expr, a_sub_b, b_s.expr]);
    let sq_sub = env.mk_app(c.succ_c, q_sub);

    // Bool.rec on `c : Bool` with hypothesis `hc : ble b a = c`
    let c_v = fresh(env, c.bool_c);
    let hc_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_ba, c_v.expr);
    let cond_c = env.mk_apps(c.bcond_1, &[c.nat_c, c_v.expr, sq_sub, c.zero_c]);
    let mul_cond = env.mk_apps(c.mul_c, &[cond_c, b_s.expr]);
    let ble_mul_a = env.mk_apps(c.ble_c, &[mul_cond, a_s.expr]);
    let goal_c = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_mul_a, c.bt_c);
    let arr_c = arrow(env, hc_ty, goal_c)?;
    let motive_c = lam(env, c_v, arr_c)?;

    // c = false: cond false sq_sub 0 ≡ 0
    let hc_f_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_ba, c.bf_c);
    let hc_f = fresh(env, hc_f_ty);
    let pf_c_false_body = mk_div_fuel_zero_case(
        env, logic, c.one_lvl, c.nat_c, c.zero_c, c.bool_c, c.bt_c, c.mul_c, c.ble_c, zero_mul_c, c.eq_rec_01,
        a_s.expr, b_s.expr,
    )?;
    let pf_c_false = lam(env, hc_f, pf_c_false_body)?;

    // c = true: cond true sq_sub 0 ≡ succ q_sub
    let hc_t_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_ba, c.bt_c);
    let hc_t = fresh(env, hc_t_ty);
    let ih_sub = env.mk_apps(ih_f.expr, &[a_sub_b, b_s.expr]);
    let qb_sub = env.mk_apps(c.mul_c, &[q_sub, b_s.expr]);
    let h_add = env.mk_apps(ble_add_c, &[b_s.expr, a_s.expr, qb_sub, hc_t.expr, ih_sub]);
    let mul_sq = env.mk_apps(c.mul_c, &[sq_sub, b_s.expr]);
    let add_qb_b = env.mk_apps(c.add_c, &[qb_sub, b_s.expr]);
    let sm_eq = env.mk_apps(succ_mul_c, &[q_sub, b_s.expr]);
    let sm_sym = logic.symm_expr(env, c.one_lvl, c.nat_c, mul_sq, add_qb_b, sm_eq);
    let t2 = fresh(env, c.nat_c);
    let ht2_ty = logic.eq_expr(env, c.one_lvl, c.nat_c, add_qb_b, t2.expr);
    let ht2 = fresh(env, ht2_ty);
    let ble_t2_a = env.mk_apps(c.ble_c, &[t2.expr, a_s.expr]);
    let m_sm_body = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_t2_a, c.bt_c);
    let m_sm = lams(env, &[t2, ht2], m_sm_body)?;
    let pf_c_true_body = env.mk_apps(c.eq_rec_01, &[c.nat_c, add_qb_b, m_sm, h_add, mul_sq, sm_sym]);
    let pf_c_true = lam(env, hc_t, pf_c_true_body)?;

    let refl_ble_ba = logic.refl_expr(env, c.one_lvl, c.bool_c, ble_ba);
    let step_f_body = env.mk_apps(c.bool_rec_0, &[motive_c, pf_c_false, pf_c_true, ble_ba, refl_ble_ba]);
    let step_f = lams(env, &[f_k, ih_f, a_s, b_s], step_f_body)?;

    let pf = env.mk_apps(c.nat_rec_0, &[motive_f, base_f, step_f]);
    check_def(env, thm_div_fuel_ble, &[], ty, pf, true)?;
    Ok(env.mk_const(thm_div_fuel_ble, &[]))
}

/// 7. `Nat.ble_sub_zero_beq`
fn install_nat_ble_sub_zero_beq<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    c: &WordDivCtx,
    fnt_c: ExprId,
) -> Result<ExprId, KernelError> {
    let thm_ble_sub_zero = env.intern_name("Nat.ble_sub_zero_beq");
    let x = fresh(env, c.nat_c);
    let y = fresh(env, c.nat_c);
    let ble_yx = env.mk_apps(c.ble_c, &[y.expr, x.expr]);
    let p_ble = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_yx, c.bt_c);
    let sub_xy = env.mk_apps(c.sub_c, &[x.expr, y.expr]);
    let beq_sub_0 = env.mk_apps(c.beq_c, &[sub_xy, c.zero_c]);
    let p_sub = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_sub_0, c.bt_c);
    let beq_yx = env.mk_apps(c.beq_c, &[y.expr, x.expr]);
    let p_eq = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_yx, c.bt_c);
    let arr_xy = arrow2(env, p_ble, p_sub, p_eq)?;
    let body_x = pi(env, y, arr_xy)?;
    let ty = pi(env, x, body_x)?;
    let motive_x = lam(env, x, body_x)?;

    // Base x = 0: Nat.rec on y
    let y0 = fresh(env, c.nat_c);
    let ble_y0_0 = env.mk_apps(c.ble_c, &[y0.expr, c.zero_c]);
    let p0_1 = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_y0_0, c.bt_c);
    let sub_0_y0 = env.mk_apps(c.sub_c, &[c.zero_c, y0.expr]);
    let beq_sub0 = env.mk_apps(c.beq_c, &[sub_0_y0, c.zero_c]);
    let p0_2 = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_sub0, c.bt_c);
    let beq_y0_0 = env.mk_apps(c.beq_c, &[y0.expr, c.zero_c]);
    let p0_3 = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_y0_0, c.bt_c);
    let m_y0_body = arrow2(env, p0_1, p0_2, p0_3)?;
    let m_y0 = lam(env, y0, m_y0_body)?;
    let eq_tt = logic.eq_expr(env, c.one_lvl, c.bool_c, c.bt_c, c.bt_c);
    let h0_1 = fresh(env, eq_tt);
    let h0_2 = fresh(env, eq_tt);
    let refl_bt = logic.refl_expr(env, c.one_lvl, c.bool_c, c.bt_c);
    let base_00 = lams(env, &[h0_1, h0_2], refl_bt)?;

    let yk = fresh(env, c.nat_c);
    let ble_yk_0 = env.mk_apps(c.ble_c, &[yk.expr, c.zero_c]);
    let qk_1 = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_yk_0, c.bt_c);
    let sub_0_yk = env.mk_apps(c.sub_c, &[c.zero_c, yk.expr]);
    let beq_sub_yk = env.mk_apps(c.beq_c, &[sub_0_yk, c.zero_c]);
    let qk_2 = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_sub_yk, c.bt_c);
    let beq_yk_0 = env.mk_apps(c.beq_c, &[yk.expr, c.zero_c]);
    let qk_3 = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_yk_0, c.bt_c);
    let ih_yk_ty = arrow2(env, qk_1, qk_2, qk_3)?;
    let ih_yk = fresh(env, ih_yk_ty);
    let syk = env.mk_app(c.succ_c, yk.expr);
    let ble_syk_0 = env.mk_apps(c.ble_c, &[syk, c.zero_c]);
    let h_ble_s0_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_syk_0, c.bt_c);
    let h_ble_s0 = fresh(env, h_ble_s0_ty);
    let sub_0_syk = env.mk_apps(c.sub_c, &[c.zero_c, syk]);
    let beq_sub_syk = env.mk_apps(c.beq_c, &[sub_0_syk, c.zero_c]);
    let h_sub_s0_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_sub_syk, c.bt_c);
    let h_sub_s0 = fresh(env, h_sub_s0_ty);
    let beq_syk_0 = env.mk_apps(c.beq_c, &[syk, c.zero_c]);
    let g_s0 = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_syk_0, c.bt_c);
    let elim_0s = env.mk_apps(fnt_c, &[g_s0, h_ble_s0.expr]);
    let step_0s = lams(env, &[yk, ih_yk, h_ble_s0, h_sub_s0], elim_0s)?;
    let base_x = env.mk_apps(c.nat_rec_0, &[m_y0, base_00, step_0s]);

    // Step x = succ x': Nat.rec on y
    let x_k = fresh(env, c.nat_c);
    let y_ih = fresh(env, c.nat_c);
    let ih_x_ty = {
        let e1 = env.mk_apps(c.ble_c, &[y_ih.expr, x_k.expr]);
        let p1 = logic.eq_expr(env, c.one_lvl, c.bool_c, e1, c.bt_c);
        let e2a = env.mk_apps(c.sub_c, &[x_k.expr, y_ih.expr]);
        let e2 = env.mk_apps(c.beq_c, &[e2a, c.zero_c]);
        let p2 = logic.eq_expr(env, c.one_lvl, c.bool_c, e2, c.bt_c);
        let e3 = env.mk_apps(c.beq_c, &[y_ih.expr, x_k.expr]);
        let p3 = logic.eq_expr(env, c.one_lvl, c.bool_c, e3, c.bt_c);
        let arr = arrow2(env, p1, p2, p3)?;
        pi(env, y_ih, arr)?
    };
    let ih_x = fresh(env, ih_x_ty);
    let sxk = env.mk_app(c.succ_c, x_k.expr);

    let ys = fresh(env, c.nat_c);
    let m_ys_body = {
        let e1 = env.mk_apps(c.ble_c, &[ys.expr, sxk]);
        let p1 = logic.eq_expr(env, c.one_lvl, c.bool_c, e1, c.bt_c);
        let e2a = env.mk_apps(c.sub_c, &[sxk, ys.expr]);
        let e2 = env.mk_apps(c.beq_c, &[e2a, c.zero_c]);
        let p2 = logic.eq_expr(env, c.one_lvl, c.bool_c, e2, c.bt_c);
        let e3 = env.mk_apps(c.beq_c, &[ys.expr, sxk]);
        let p3 = logic.eq_expr(env, c.one_lvl, c.bool_c, e3, c.bt_c);
        arrow2(env, p1, p2, p3)?
    };
    let m_ys = lam(env, ys, m_ys_body)?;

    // y = 0: sub (succ x') 0 ≡ succ x', beq (succ x') 0 ≡ false = true -> False.rec
    let ble_0_sxk = env.mk_apps(c.ble_c, &[c.zero_c, sxk]);
    let h_ble_0s_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_0_sxk, c.bt_c);
    let h_ble_0s = fresh(env, h_ble_0s_ty);
    let sub_sxk_0 = env.mk_apps(c.sub_c, &[sxk, c.zero_c]);
    let beq_sub_sxk = env.mk_apps(c.beq_c, &[sub_sxk_0, c.zero_c]);
    let h_sub_0s_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_sub_sxk, c.bt_c);
    let h_sub_0s = fresh(env, h_sub_0s_ty);
    let beq_0_sxk = env.mk_apps(c.beq_c, &[c.zero_c, sxk]);
    let g_0s = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_0_sxk, c.bt_c);
    let elim_s0 = env.mk_apps(fnt_c, &[g_0s, h_sub_0s.expr]);
    let base_s0 = lams(env, &[h_ble_0s, h_sub_0s], elim_s0)?;

    // y = succ y': transport h_sub along Nat.sub_succ_succ x' y', apply ih_x y'
    let y2 = fresh(env, c.nat_c);
    let ih_y2_ty = {
        let e1 = env.mk_apps(c.ble_c, &[y2.expr, sxk]);
        let p1 = logic.eq_expr(env, c.one_lvl, c.bool_c, e1, c.bt_c);
        let e2a = env.mk_apps(c.sub_c, &[sxk, y2.expr]);
        let e2 = env.mk_apps(c.beq_c, &[e2a, c.zero_c]);
        let p2 = logic.eq_expr(env, c.one_lvl, c.bool_c, e2, c.bt_c);
        let e3 = env.mk_apps(c.beq_c, &[y2.expr, sxk]);
        let p3 = logic.eq_expr(env, c.one_lvl, c.bool_c, e3, c.bt_c);
        arrow2(env, p1, p2, p3)?
    };
    let ih_y2 = fresh(env, ih_y2_ty);
    let sy2 = env.mk_app(c.succ_c, y2.expr);
    let ble_sy2_sxk = env.mk_apps(c.ble_c, &[sy2, sxk]);
    let h_ble_ss_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, ble_sy2_sxk, c.bt_c);
    let h_ble_ss = fresh(env, h_ble_ss_ty);
    let sub_ss_lhs = env.mk_apps(c.sub_c, &[sxk, sy2]);
    let sub_ss_rhs = env.mk_apps(c.sub_c, &[x_k.expr, y2.expr]);
    let beq_sub_ss = env.mk_apps(c.beq_c, &[sub_ss_lhs, c.zero_c]);
    let h_sub_ss_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_sub_ss, c.bt_c);
    let h_sub_ss = fresh(env, h_sub_ss_ty);

    let t_v = fresh(env, c.nat_c);
    let ht_ty = logic.eq_expr(env, c.one_lvl, c.nat_c, sub_ss_lhs, t_v.expr);
    let ht_v = fresh(env, ht_ty);
    let beq_t_0 = env.mk_apps(c.beq_c, &[t_v.expr, c.zero_c]);
    let eq_m_body = logic.eq_expr(env, c.one_lvl, c.bool_c, beq_t_0, c.bt_c);
    let eq_m = lams(env, &[t_v, ht_v], eq_m_body)?;
    let pf_ss = env.mk_apps(c.sub_ss_c, &[x_k.expr, y2.expr]);
    let h_sub_tr = env.mk_apps(c.eq_rec_01, &[c.nat_c, sub_ss_lhs, eq_m, h_sub_ss.expr, sub_ss_rhs, pf_ss]);
    let call_ih_x = env.mk_apps(ih_x.expr, &[y2.expr, h_ble_ss.expr, h_sub_tr]);
    let step_ss = lams(env, &[y2, ih_y2, h_ble_ss, h_sub_ss], call_ih_x)?;

    let step_x_body = env.mk_apps(c.nat_rec_0, &[m_ys, base_s0, step_ss]);
    let step_x = lams(env, &[x_k, ih_x], step_x_body)?;

    let pf = env.mk_apps(c.nat_rec_0, &[motive_x, base_x, step_x]);
    check_def(env, thm_ble_sub_zero, &[], ty, pf, true)?;
    Ok(env.mk_const(thm_ble_sub_zero, &[]))
}

/// 8. `Word.rem_zero_mul_div`
fn install_word_rem_zero_mul_div<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    c: &WordDivCtx,
    fnt_c: ExprId,
    div_fuel_ble_c: ExprId,
    ble_sub_zero_c: ExprId,
) -> Result<NameId, KernelError> {
    let thm_word_rem_zero_mul_div = env.intern_name("Word.rem_zero_mul_div");
    let a = fresh(env, c.word_c);
    let b = fresh(env, c.word_c);
    let rem_ab = env.mk_apps(c.word_rem_c, &[a.expr, b.expr]);
    let div_ab = env.mk_apps(c.word_div_c, &[a.expr, b.expr]);
    let mul_qb = env.mk_apps(c.word_mul_c, &[div_ab, b.expr]);
    let eq_rem_0 = env.mk_apps(c.word_eq_c, &[rem_ab, c.word0]);
    let eq_mul_a = env.mk_apps(c.word_eq_c, &[mul_qb, a.expr]);
    let p_rem = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_rem_0, c.bt_c);
    let p_mul = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_mul_a, c.bt_c);
    let inner = arrow(env, p_rem, p_mul)?;
    let ty = pis(env, &[a, b], inner)?;

    let motive_b = lam(env, b, inner)?;

    // Case b = 0: Nat.rec on a
    let a_m = fresh(env, c.nat_c);
    let rem_a0 = env.mk_apps(c.word_rem_c, &[a_m.expr, c.zero_c]);
    let div_a0 = env.mk_apps(c.word_div_c, &[a_m.expr, c.zero_c]);
    let mul_a0 = env.mk_apps(c.word_mul_c, &[div_a0, c.zero_c]);
    let eq_rem_a0 = env.mk_apps(c.word_eq_c, &[rem_a0, c.word0]);
    let eq_mul_a0 = env.mk_apps(c.word_eq_c, &[mul_a0, a_m.expr]);
    let p_rem_a0 = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_rem_a0, c.bt_c);
    let p_mul_a0 = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_mul_a0, c.bt_c);
    let m_a0_body = arrow(env, p_rem_a0, p_mul_a0)?;
    let m_a0 = lam(env, a_m, m_a0_body)?;
    let eq_tt = logic.eq_expr(env, c.one_lvl, c.bool_c, c.bt_c, c.bt_c);
    let h_00 = fresh(env, eq_tt);
    let refl_bt = logic.refl_expr(env, c.one_lvl, c.bool_c, c.bt_c);
    let base_a0 = lam(env, h_00, refl_bt)?;

    let a_k = fresh(env, c.nat_c);
    let ih_ak_ty = {
        let r = env.mk_apps(c.word_rem_c, &[a_k.expr, c.zero_c]);
        let d = env.mk_apps(c.word_div_c, &[a_k.expr, c.zero_c]);
        let m = env.mk_apps(c.word_mul_c, &[d, c.zero_c]);
        let er = env.mk_apps(c.word_eq_c, &[r, c.word0]);
        let em = env.mk_apps(c.word_eq_c, &[m, a_k.expr]);
        let pr = logic.eq_expr(env, c.one_lvl, c.bool_c, er, c.bt_c);
        let pm = logic.eq_expr(env, c.one_lvl, c.bool_c, em, c.bt_c);
        arrow(env, pr, pm)?
    };
    let ih_ak = fresh(env, ih_ak_ty);
    let sak = env.mk_app(c.succ_c, a_k.expr);
    let rem_sa0 = env.mk_apps(c.word_rem_c, &[sak, c.zero_c]);
    let eq_rem_sa0 = env.mk_apps(c.word_eq_c, &[rem_sa0, c.word0]);
    let h_sa0_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_rem_sa0, c.bt_c);
    let h_sa0 = fresh(env, h_sa0_ty);
    let div_sa0 = env.mk_apps(c.word_div_c, &[sak, c.zero_c]);
    let mul_sa0 = env.mk_apps(c.word_mul_c, &[div_sa0, c.zero_c]);
    let eq_mul_sa0 = env.mk_apps(c.word_eq_c, &[mul_sa0, sak]);
    let g_sa0 = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_mul_sa0, c.bt_c);
    let elim_sa0 = env.mk_apps(fnt_c, &[g_sa0, h_sa0.expr]);
    let step_a0 = lams(env, &[a_k, ih_ak, h_sa0], elim_sa0)?;
    let base_b = env.mk_apps(c.nat_rec_0, &[m_a0, base_a0, step_a0, a.expr]);

    // Case b = succ b': directly apply `Nat.ble_sub_zero_beq a (mul q (succ b')) (Nat.divFuel_mul_ble a a (succ b')) h_rem`!
    let b_k = fresh(env, c.nat_c);
    let ih_bk_ty = {
        let r = env.mk_apps(c.word_rem_c, &[a.expr, b_k.expr]);
        let d = env.mk_apps(c.word_div_c, &[a.expr, b_k.expr]);
        let m = env.mk_apps(c.word_mul_c, &[d, b_k.expr]);
        let er = env.mk_apps(c.word_eq_c, &[r, c.word0]);
        let em = env.mk_apps(c.word_eq_c, &[m, a.expr]);
        let pr = logic.eq_expr(env, c.one_lvl, c.bool_c, er, c.bt_c);
        let pm = logic.eq_expr(env, c.one_lvl, c.bool_c, em, c.bt_c);
        arrow(env, pr, pm)?
    };
    let ih_bk = fresh(env, ih_bk_ty);
    let sbk = env.mk_app(c.succ_c, b_k.expr);
    let rem_as = env.mk_apps(c.word_rem_c, &[a.expr, sbk]);
    let eq_rem_as = env.mk_apps(c.word_eq_c, &[rem_as, c.word0]);
    let h_rem_s_ty = logic.eq_expr(env, c.one_lvl, c.bool_c, eq_rem_as, c.bt_c);
    let h_rem_s = fresh(env, h_rem_s_ty);
    let q_s = env.mk_apps(c.div_fuel_c, &[a.expr, a.expr, sbk]);
    let qb_s = env.mk_apps(c.mul_c, &[q_s, sbk]);
    let h_ble_s = env.mk_apps(div_fuel_ble_c, &[a.expr, a.expr, sbk]);
    let pf_s = env.mk_apps(ble_sub_zero_c, &[a.expr, qb_s, h_ble_s, h_rem_s.expr]);
    let step_b = lams(env, &[b_k, ih_bk, h_rem_s], pf_s)?;

    let rec_b = env.mk_apps(c.nat_rec_0, &[motive_b, base_b, step_b]);
    let pf = lam(env, a, rec_b)?;
    check_def(env, thm_word_rem_zero_mul_div, &[], ty, pf, true)?;
    Ok(thm_word_rem_zero_mul_div)
}

/// Constructive, zero-axiom Euclidean division & `Word.eq` symmetry theorems:
/// - `Word.eq_symm : ∀ a b, Word.eq a b = true → Word.eq b a = true`
/// - `Word.rem_zero_mul_div : ∀ a b, Word.eq (Word.rem a b) 0 = true → Word.eq (Word.mul (Word.div a b) b) a = true`
#[expect(clippy::too_many_arguments, reason = "explicit CIC prelude decl handles passed from install_word")]
fn install_word_div_theorems<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    bools: &BoolDecls,
    nats: &NatDecls,
    word_c: ExprId,
    word0: ExprId,
    word_eq_c: ExprId,
    word_mul_c: ExprId,
    word_div_c: ExprId,
    word_rem_c: ExprId,
) -> Result<(NameId, NameId), KernelError> {
    let zero_lvl = env.level_zero();
    let one_lvl = env.mk_level_nat(1);
    let ctx = WordDivCtx {
        one_lvl,
        prop: env.mk_prop(),
        true_c: env.mk_const(logic.prop_true, &[]),
        true_intro_c: env.mk_const(logic.true_intro, &[]),
        false_c: env.mk_const(logic.prop_false, &[]),
        false_rec_0: env.mk_const(logic.false_rec, &[zero_lvl]),
        eq_rec_01: env.mk_const(logic.eq_rec, &[zero_lvl, one_lvl]),
        bool_c: env.mk_const(bools.ty_bool, &[]),
        bf_c: env.mk_const(bools.bool_false, &[]),
        bt_c: env.mk_const(bools.bool_true, &[]),
        bool_rec_0: env.mk_const(bools.bool_rec, &[zero_lvl]),
        bool_rec_1: env.mk_const(bools.bool_rec, &[one_lvl]),
        bcond_1: env.mk_const(bools.bool_cond, &[one_lvl]),
        nat_c: env.mk_const(nats.ty_nat, &[]),
        zero_c: env.mk_const(nats.nat_zero, &[]),
        succ_c: env.mk_const(nats.nat_succ, &[]),
        nat_rec_0: env.mk_const(nats.nat_rec, &[zero_lvl]),
        add_c: env.mk_const(nats.nat_add, &[]),
        sub_c: env.mk_const(nats.nat_sub, &[]),
        mul_c: env.mk_const(nats.nat_mul, &[]),
        ble_c: env.mk_const(nats.nat_ble, &[]),
        beq_c: env.mk_const(nats.nat_beq, &[]),
        div_fuel_c: env.mk_const(nats.nat_div_fuel, &[]),
        add_comm_c: env.mk_const(nats.thm_nat_add_comm, &[]),
        add_assoc_c: env.mk_const(nats.thm_nat_add_assoc, &[]),
        sub_ss_c: env.mk_const(nats.thm_nat_sub_ss, &[]),
        word_c,
        word0,
        word_eq_c,
        word_mul_c,
        word_div_c,
        word_rem_c,
    };

    let fnt_c = install_false_ne_true(env, logic, &ctx)?;
    let thm_word_eq_symm = install_word_eq_symm(env, logic, &ctx, fnt_c)?;
    let zero_mul_c = install_nat_zero_mul(env, logic, &ctx)?;
    let succ_mul_c = install_nat_succ_mul(env, logic, &ctx)?;
    let ble_add_c = install_nat_ble_add_of_ble_sub(env, logic, &ctx, fnt_c)?;
    let div_fuel_ble_c = install_nat_div_fuel_mul_ble(env, logic, &ctx, zero_mul_c, succ_mul_c, ble_add_c)?;
    let ble_sub_zero_c = install_nat_ble_sub_zero_beq(env, logic, &ctx, fnt_c)?;
    let thm_word_rem_zero_mul_div =
        install_word_rem_zero_mul_div(env, logic, &ctx, fnt_c, div_fuel_ble_c, ble_sub_zero_c)?;

    Ok((thm_word_eq_symm, thm_word_rem_zero_mul_div))
}

// =================================================================================================
// Section 5: Execution Outcome & Refinement (CompCert / Alive2)
// =================================================================================================

struct OutcomeDecls {
    ty_outcome: NameId,
    outcome_ok: NameId,
    outcome_trap: NameId,
    outcome_ub: NameId,
    outcome_diverge: NameId,
    outcome_rec: NameId,
    outcome_refines: NameId,
    refines_refl: NameId,
    refines_trans: NameId,
    refines_ub: NameId,
}

struct OutcomeTransCtx {
    outcome_c: ExprId,
    word_c: ExprId,
    ok_c: ExprId,
    trap_c: ExprId,
    ub_c: ExprId,
    div_c: ExprId,
    refines_c: ExprId,
    o_rec_0: ExprId,
    false_c: ExprId,
    false_rec_0: ExprId,
}

fn mk_false_elim<'a>(
    env: &mut KernelEnv<'a>,
    false_c: ExprId,
    false_rec_0: ExprId,
    target_prop: ExprId,
    h_false: ExprId,
) -> Result<ExprId, KernelError> {
    let fv = fresh(env, false_c);
    let m = lam(env, fv, target_prop)?;
    Ok(env.mk_apps(false_rec_0, &[m, h_false]))
}

fn mk_absurd_a_case<'a>(
    env: &mut KernelEnv<'a>,
    refines_c: ExprId,
    ok_wb: ExprId,
    ok_wc: ExprId,
    ctor_c: ExprId,
) -> Result<ExprId, KernelError> {
    let h1_ty = env.mk_apps(refines_c, &[ctor_c, ok_wb]);
    let h1 = fresh(env, h1_ty);
    let h2_ty = env.mk_apps(refines_c, &[ok_wb, ok_wc]);
    let h2 = fresh(env, h2_ty);
    lams(env, &[h1, h2], h1.expr)
}

fn mk_absurd_b_case<'a>(
    env: &mut KernelEnv<'a>,
    ctx: &OutcomeTransCtx,
    c_target: ExprId,
    b_ctor: ExprId,
) -> Result<ExprId, KernelError> {
    let a2 = fresh(env, ctx.outcome_c);
    let h1_ty = env.mk_apps(ctx.refines_c, &[a2.expr, b_ctor]);
    let h1 = fresh(env, h1_ty);
    let h2_ty = env.mk_apps(ctx.refines_c, &[b_ctor, c_target]);
    let h2 = fresh(env, h2_ty);
    let goal = env.mk_apps(ctx.refines_c, &[a2.expr, c_target]);
    let elim = mk_false_elim(env, ctx.false_c, ctx.false_rec_0, goal, h2.expr)?;
    lams(env, &[a2, h1, h2], elim)
}

fn mk_singleton_trans_case<'a>(
    env: &mut KernelEnv<'a>,
    ctx: &OutcomeTransCtx,
    c_ctor: ExprId,
    is_trap: bool,
) -> Result<ExprId, KernelError> {
    let bv = fresh(env, ctx.outcome_c);
    let av = fresh(env, ctx.outcome_c);
    let hab_v_ty = env.mk_apps(ctx.refines_c, &[av.expr, bv.expr]);
    let hab_v = fresh(env, hab_v_ty);
    let hbc_v_ty = env.mk_apps(ctx.refines_c, &[bv.expr, c_ctor]);
    let hbc_v = fresh(env, hbc_v_ty);
    let goal_v = env.mk_apps(ctx.refines_c, &[av.expr, c_ctor]);
    let motive_b_inner = pis(env, &[av, hab_v, hbc_v], goal_v)?;
    let motive_b = lam(env, bv, motive_b_inner)?;

    let b_ok = {
        let wb = fresh(env, ctx.word_c);
        let ok_wb = env.mk_app(ctx.ok_c, wb.expr);
        let a2 = fresh(env, ctx.outcome_c);
        let h1_ty = env.mk_apps(ctx.refines_c, &[a2.expr, ok_wb]);
        let h1 = fresh(env, h1_ty);
        let h2_ty = env.mk_apps(ctx.refines_c, &[ok_wb, c_ctor]);
        let h2 = fresh(env, h2_ty);
        let goal = env.mk_apps(ctx.refines_c, &[a2.expr, c_ctor]);
        let elim = mk_false_elim(env, ctx.false_c, ctx.false_rec_0, goal, h2.expr)?;
        lams(env, &[wb, a2, h1, h2], elim)?
    };
    let b_same = {
        let a2 = fresh(env, ctx.outcome_c);
        let h1_ty = env.mk_apps(ctx.refines_c, &[a2.expr, c_ctor]);
        let h1 = fresh(env, h1_ty);
        let h2_ty = env.mk_apps(ctx.refines_c, &[c_ctor, c_ctor]);
        let h2 = fresh(env, h2_ty);
        lams(env, &[a2, h1, h2], h1.expr)?
    };

    let b_trap = if is_trap { b_same } else { mk_absurd_b_case(env, ctx, c_ctor, ctx.trap_c)? };
    let b_ub = mk_absurd_b_case(env, ctx, c_ctor, ctx.ub_c)?;
    let b_div = if is_trap { mk_absurd_b_case(env, ctx, c_ctor, ctx.div_c)? } else { b_same };

    let a_arg = fresh(env, ctx.outcome_c);
    let b_arg = fresh(env, ctx.outcome_c);
    let rec_app = env.mk_apps(
        ctx.o_rec_0,
        &[motive_b, b_ok, b_trap, b_ub, b_div, b_arg.expr, a_arg.expr],
    );
    lams(env, &[a_arg, b_arg], rec_app)
}

fn install_outcome<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    words: &WordDecls,
) -> Result<OutcomeDecls, KernelError> {
    let alloc = env.alloc();
    let u_name = env.intern_name("u");
    let u_lvl = env.mk_level_param(u_name);
    let zero_lvl = env.level_zero();
    let one_lvl = env.mk_level_nat(1);
    let prop = env.mk_prop();
    let type0 = env.mk_type0();
    let sort_u = env.mk_sort(u_lvl);

    let true_c = env.mk_const(logic.prop_true, &[]);
    let true_intro_c = env.mk_const(logic.true_intro, &[]);
    let false_c = env.mk_const(logic.prop_false, &[]);
    let false_rec_0 = env.mk_const(logic.false_rec, &[zero_lvl]);
    let word_c = env.mk_const(words.ty_word, &[]);

    let ty_outcome = env.intern_name("Outcome");
    let outcome_ok = env.intern_name("Outcome.ok");
    let outcome_trap = env.intern_name("Outcome.trap");
    let outcome_ub = env.intern_name("Outcome.ub");
    let outcome_diverge = env.intern_name("Outcome.diverge");
    let outcome_rec = env.intern_name("Outcome.rec");
    let outcome_c = env.mk_const(ty_outcome, &[]);
    let ok_c = env.mk_const(outcome_ok, &[]);
    let trap_c = env.mk_const(outcome_trap, &[]);
    let ub_c = env.mk_const(outcome_ub, &[]);
    let div_c = env.mk_const(outcome_diverge, &[]);

    env.check_decl(Decl::Inductive {
        name: ty_outcome,
        level_params: avec(alloc, &[]),
        num_params: 0,
        ty: type0,
        ctors: avec(alloc, &[outcome_ok, outcome_trap, outcome_ub, outcome_diverge]),
    })?;
    let ok_ty = arrow(env, word_c, outcome_c)?;
    env.check_decl(Decl::Ctor {
        name: outcome_ok,
        ind_name: ty_outcome,
        ctor_idx: 0,
        num_params: 0,
        num_fields: 1,
        level_params: avec(alloc, &[]),
        ty: ok_ty,
    })?;
    env.check_decl(Decl::Ctor {
        name: outcome_trap,
        ind_name: ty_outcome,
        ctor_idx: 1,
        num_params: 0,
        num_fields: 0,
        level_params: avec(alloc, &[]),
        ty: outcome_c,
    })?;
    env.check_decl(Decl::Ctor {
        name: outcome_ub,
        ind_name: ty_outcome,
        ctor_idx: 2,
        num_params: 0,
        num_fields: 0,
        level_params: avec(alloc, &[]),
        ty: outcome_c,
    })?;
    env.check_decl(Decl::Ctor {
        name: outcome_diverge,
        ind_name: ty_outcome,
        ctor_idx: 3,
        num_params: 0,
        num_fields: 0,
        level_params: avec(alloc, &[]),
        ty: outcome_c,
    })?;

    let (rec_ty, r_ok, r_trap, r_ub, r_div) = {
        let m_ty = arrow(env, outcome_c, sort_u)?;
        let m = fresh(env, m_ty);
        let w = fresh(env, word_c);
        let ok_w = env.mk_app(ok_c, w.expr);
        let m_ok_w = env.mk_app(m.expr, ok_w);
        let f_ok_ty = pi(env, w, m_ok_w)?;
        let f_ok = fresh(env, f_ok_ty);
        let m_trap = env.mk_app(m.expr, trap_c);
        let f_trap = fresh(env, m_trap);
        let m_ub = env.mk_app(m.expr, ub_c);
        let f_ub = fresh(env, m_ub);
        let m_div = env.mk_app(m.expr, div_c);
        let f_div = fresh(env, m_div);
        let o = fresh(env, outcome_c);
        let mo = env.mk_app(m.expr, o.expr);
        let ty = pis(env, &[m, f_ok, f_trap, f_ub, f_div, o], mo)?;

        let w2 = fresh(env, word_c);
        let ok_body = env.mk_app(f_ok.expr, w2.expr);
        let rhs_ok = lams(env, &[m, f_ok, f_trap, f_ub, f_div, w2], ok_body)?;
        let rhs_trap = lams(env, &[m, f_ok, f_trap, f_ub, f_div], f_trap.expr)?;
        let rhs_ub = lams(env, &[m, f_ok, f_trap, f_ub, f_div], f_ub.expr)?;
        let rhs_div = lams(env, &[m, f_ok, f_trap, f_ub, f_div], f_div.expr)?;
        (ty, rhs_ok, rhs_trap, rhs_ub, rhs_div)
    };
    env.check_decl(Decl::Recursor {
        name: outcome_rec,
        ind_name: ty_outcome,
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 4,
        level_params: avec(alloc, &[u_name]),
        ty: rec_ty,
        rules: avec(
            alloc,
            &[
                RecRule { ctor_name: outcome_ok, nfields: 1, rhs: r_ok },
                RecRule { ctor_name: outcome_trap, nfields: 0, rhs: r_trap },
                RecRule { ctor_name: outcome_ub, nfields: 0, rhs: r_ub },
                RecRule { ctor_name: outcome_diverge, nfields: 0, rhs: r_div },
            ],
        ),
    })?;

    let o_rec_1 = env.mk_const(outcome_rec, &[one_lvl]);
    let o_rec_0 = env.mk_const(outcome_rec, &[zero_lvl]);
    let const_prop_m = {
        let o = fresh(env, outcome_c);
        lam(env, o, prop)?
    };

    // Outcome.Refines : Outcome → Outcome → Prop (target refines source)
    let outcome_refines = env.intern_name("Outcome.Refines");
    {
        let ty = arrow2(env, outcome_c, outcome_c, prop)?;
        let target = fresh(env, outcome_c);
        let source = fresh(env, outcome_c);

        let s_val = fresh(env, word_c);
        let t_val = fresh(env, word_c);
        let eq_t_s = logic.eq_expr(env, one_lvl, word_c, t_val.expr, s_val.expr);
        let ok_t_case = lam(env, t_val, eq_t_s)?;
        let src_ok_body =
            env.mk_apps(o_rec_1, &[const_prop_m, ok_t_case, false_c, false_c, false_c, target.expr]);
        let when_src_ok = lam(env, s_val, src_ok_body)?;

        let dummy_w = fresh(env, word_c);
        let const_false_w = lam(env, dummy_w, false_c)?;
        let when_src_trap =
            env.mk_apps(o_rec_1, &[const_prop_m, const_false_w, true_c, false_c, false_c, target.expr]);
        let when_src_div =
            env.mk_apps(o_rec_1, &[const_prop_m, const_false_w, false_c, false_c, true_c, target.expr]);

        let body = env.mk_apps(
            o_rec_1,
            &[const_prop_m, when_src_ok, when_src_trap, true_c, when_src_div, source.expr],
        );
        let val = lams(env, &[target, source], body)?;
        check_def(env, outcome_refines, &[], ty, val, false)?;
    }
    let refines_c = env.mk_const(outcome_refines, &[]);

    // Outcome.refines_refl : ∀ (o : Outcome), Outcome.Refines o o
    let refines_refl = env.intern_name("Outcome.refines_refl");
    {
        let o = fresh(env, outcome_c);
        let ref_oo = env.mk_apps(refines_c, &[o.expr, o.expr]);
        let ty = pi(env, o, ref_oo)?;
        let motive = lam(env, o, ref_oo)?;
        let w = fresh(env, word_c);
        let refl_w = logic.refl_expr(env, one_lvl, word_c, w.expr);
        let c_ok = lam(env, w, refl_w)?;
        let pf = env.mk_apps(o_rec_0, &[motive, c_ok, true_intro_c, true_intro_c, true_intro_c]);
        check_def(env, refines_refl, &[], ty, pf, true)?;
    }

    // Outcome.refines_ub : ∀ (target : Outcome), Outcome.Refines target Outcome.ub
    let refines_ub = env.intern_name("Outcome.refines_ub");
    {
        let target = fresh(env, outcome_c);
        let ref_ub = env.mk_apps(refines_c, &[target.expr, ub_c]);
        let ty = pi(env, target, ref_ub)?;
        let pf = lam(env, target, true_intro_c)?;
        check_def(env, refines_ub, &[], ty, pf, true)?;
    }

    // Outcome.refines_trans : ∀ (a b c : Outcome), Refines a b → Refines b c → Refines a c
    let refines_trans = env.intern_name("Outcome.refines_trans");
    {
        let ctx = OutcomeTransCtx {
            outcome_c,
            word_c,
            ok_c,
            trap_c,
            ub_c,
            div_c,
            refines_c,
            o_rec_0,
            false_c,
            false_rec_0,
        };

        let a = fresh(env, outcome_c);
        let b = fresh(env, outcome_c);
        let c = fresh(env, outcome_c);
        let hab_ty = env.mk_apps(refines_c, &[a.expr, b.expr]);
        let hab = fresh(env, hab_ty);
        let hbc_ty = env.mk_apps(refines_c, &[b.expr, c.expr]);
        let hbc = fresh(env, hbc_ty);
        let goal_ac = env.mk_apps(refines_c, &[a.expr, c.expr]);
        let ty = pis(env, &[a, b, c, hab, hbc], goal_ac)?;

        // Motive over `c`: `∀ (a b : Outcome), Refines a b → Refines b c → Refines a c`.
        let c_m = fresh(env, outcome_c);
        let a_m = fresh(env, outcome_c);
        let b_m = fresh(env, outcome_c);
        let hab_m_ty = env.mk_apps(refines_c, &[a_m.expr, b_m.expr]);
        let hab_m = fresh(env, hab_m_ty);
        let hbc_m_ty = env.mk_apps(refines_c, &[b_m.expr, c_m.expr]);
        let hbc_m = fresh(env, hbc_m_ty);
        let goal_m = env.mk_apps(refines_c, &[a_m.expr, c_m.expr]);
        let motive_c_inner = pis(env, &[a_m, b_m, hab_m, hbc_m], goal_m)?;
        let motive_c = lam(env, c_m, motive_c_inner)?;

        // Case `c = Outcome.ok wc`:
        let case_c_ok = {
            let wc = fresh(env, word_c);
            let ok_wc = env.mk_app(ok_c, wc.expr);

            let bv = fresh(env, outcome_c);
            let av = fresh(env, outcome_c);
            let hab_v_ty = env.mk_apps(refines_c, &[av.expr, bv.expr]);
            let hab_v = fresh(env, hab_v_ty);
            let hbc_v_ty = env.mk_apps(refines_c, &[bv.expr, ok_wc]);
            let hbc_v = fresh(env, hbc_v_ty);
            let goal_v = env.mk_apps(refines_c, &[av.expr, ok_wc]);
            let motive_b_inner = pis(env, &[av, hab_v, hbc_v], goal_v)?;
            let motive_b = lam(env, bv, motive_b_inner)?;

            // Subcase `b = Outcome.ok wb`:
            let b_ok = {
                let wb = fresh(env, word_c);
                let ok_wb = env.mk_app(ok_c, wb.expr);
                let av2 = fresh(env, outcome_c);
                let hab2_ty = env.mk_apps(refines_c, &[av2.expr, ok_wb]);
                let hab2 = fresh(env, hab2_ty);
                let hbc2_ty = env.mk_apps(refines_c, &[ok_wb, ok_wc]);
                let hbc2 = fresh(env, hbc2_ty);
                let goal2 = env.mk_apps(refines_c, &[av2.expr, ok_wc]);
                let motive_a_inner = pis(env, &[hab2, hbc2], goal2)?;
                let motive_a = lam(env, av2, motive_a_inner)?;

                let wa = fresh(env, word_c);
                let ok_wa = env.mk_app(ok_c, wa.expr);
                let hab_a_ty = env.mk_apps(refines_c, &[ok_wa, ok_wb]);
                let hab_a = fresh(env, hab_a_ty);
                let hbc_a_ty = env.mk_apps(refines_c, &[ok_wb, ok_wc]);
                let hbc_a = fresh(env, hbc_a_ty);
                let trans_pf =
                    logic.trans_expr(env, one_lvl, word_c, wa.expr, wb.expr, wc.expr, hab_a.expr, hbc_a.expr);
                let a_ok = lams(env, &[wa, hab_a, hbc_a], trans_pf)?;

                let a_trap = mk_absurd_a_case(env, refines_c, ok_wb, ok_wc, trap_c)?;
                let a_ub = mk_absurd_a_case(env, refines_c, ok_wb, ok_wc, ub_c)?;
                let a_div = mk_absurd_a_case(env, refines_c, ok_wb, ok_wc, div_c)?;

                let rec_a = env.mk_apps(o_rec_0, &[motive_a, a_ok, a_trap, a_ub, a_div]);
                lam(env, wb, rec_a)?
            };

            let b_trap = mk_absurd_b_case(env, &ctx, ok_wc, trap_c)?;
            let b_ub = mk_absurd_b_case(env, &ctx, ok_wc, ub_c)?;
            let b_div = mk_absurd_b_case(env, &ctx, ok_wc, div_c)?;

            let a_arg = fresh(env, outcome_c);
            let b_arg = fresh(env, outcome_c);
            let rec_app = env.mk_apps(o_rec_0, &[motive_b, b_ok, b_trap, b_ub, b_div, b_arg.expr, a_arg.expr]);
            lams(env, &[wc, a_arg, b_arg], rec_app)?
        };

        let case_c_trap = mk_singleton_trans_case(env, &ctx, trap_c, true)?;
        let case_c_ub = {
            let a2 = fresh(env, outcome_c);
            let b2 = fresh(env, outcome_c);
            let h1_ty = env.mk_apps(refines_c, &[a2.expr, b2.expr]);
            let h1 = fresh(env, h1_ty);
            let h2_ty = env.mk_apps(refines_c, &[b2.expr, ub_c]);
            let h2 = fresh(env, h2_ty);
            lams(env, &[a2, b2, h1, h2], true_intro_c)?
        };
        let case_c_div = mk_singleton_trans_case(env, &ctx, div_c, false)?;

        let body = env.mk_apps(
            o_rec_0,
            &[motive_c, case_c_ok, case_c_trap, case_c_ub, case_c_div, c.expr, a.expr, b.expr, hab.expr, hbc.expr],
        );
        let pf = lams(env, &[a, b, c, hab, hbc], body)?;
        check_def(env, refines_trans, &[], ty, pf, true)?;
    }

    Ok(OutcomeDecls {
        ty_outcome,
        outcome_ok,
        outcome_trap,
        outcome_ub,
        outcome_diverge,
        outcome_rec,
        outcome_refines,
        refines_refl,
        refines_trans,
        refines_ub,
    })
}

// =================================================================================================
// Section 6: Refinement Predicates (`Pred.NonZero`, `Pred.InRange`)
// =================================================================================================

struct PredDecls {
    pred_non_zero: NameId,
    pred_in_range: NameId,
}

fn install_preds<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
    bools: &BoolDecls,
    words: &WordDecls,
) -> Result<PredDecls, KernelError> {
    let one_lvl = env.mk_level_nat(1);
    let prop = env.mk_prop();
    let bool_c = env.mk_const(bools.ty_bool, &[]);
    let bt_c = env.mk_const(bools.bool_true, &[]);
    let and_c = env.mk_const(logic.prop_and, &[]);
    let word_c = env.mk_const(words.ty_word, &[]);
    let word_mk_c = env.mk_const(words.word_mk, &[]);
    let word_ne_c = env.mk_const(words.word_ne, &[]);
    let word_le_c = env.mk_const(words.word_le, &[]);
    let lit0 = env.mk_lit_nat(0);
    let word0 = env.mk_app(word_mk_c, lit0);

    // Pred.NonZero : Word → Prop := λ w => Eq Bool (Word.ne w (Word.mk 0)) Bool.true
    let pred_non_zero = env.intern_name("Pred.NonZero");
    {
        let ty = arrow(env, word_c, prop)?;
        let w = fresh(env, word_c);
        let ne_w_0 = env.mk_apps(word_ne_c, &[w.expr, word0]);
        let body = logic.eq_expr(env, one_lvl, bool_c, ne_w_0, bt_c);
        let val = lam(env, w, body)?;
        check_def(env, pred_non_zero, &[], ty, val, false)?;
    }

    // Pred.InRange : Word → Word → Word → Prop :=
    //   λ lo hi w => And (Eq Bool (Word.le lo w) Bool.true) (Eq Bool (Word.le w hi) Bool.true)
    let pred_in_range = env.intern_name("Pred.InRange");
    {
        let ty = arrow3(env, word_c, word_c, word_c, prop)?;
        let lo = fresh(env, word_c);
        let hi = fresh(env, word_c);
        let w = fresh(env, word_c);
        let le_lo_w = env.mk_apps(word_le_c, &[lo.expr, w.expr]);
        let le_lo = logic.eq_expr(env, one_lvl, bool_c, le_lo_w, bt_c);
        let le_w_hi = env.mk_apps(word_le_c, &[w.expr, hi.expr]);
        let le_hi = logic.eq_expr(env, one_lvl, bool_c, le_w_hi, bt_c);
        let body = env.mk_apps(and_c, &[le_lo, le_hi]);
        let val = lams(env, &[lo, hi, w], body)?;
        check_def(env, pred_in_range, &[], ty, val, false)?;
    }

    Ok(PredDecls { pred_non_zero, pred_in_range })
}

// =================================================================================================
// Section 7: Generic List & State-Machine Induction (`Machine.invariant_all_runs`)
// =================================================================================================

struct ListMachineDecls {
    ty_list: NameId,
    list_nil: NameId,
    list_cons: NameId,
    list_rec: NameId,
    machine_invariant_all_runs: NameId,
}

fn install_list_and_machine<'a>(
    env: &mut KernelEnv<'a>,
    logic: &CoreLogic,
) -> Result<ListMachineDecls, KernelError> {
    let alloc = env.alloc();
    let u_name = env.intern_name("u");
    let v_name = env.intern_name("v");
    let u_lvl = env.mk_level_param(u_name);
    let v_lvl = env.mk_level_param(v_name);
    let su_lvl = env.mk_level_succ(u_lvl);
    let zero_lvl = env.level_zero();
    let one_lvl = env.mk_level_nat(1);
    let prop = env.mk_prop();
    let type0 = env.mk_type0();
    let type_u = env.mk_sort(su_lvl);
    let sort_v = env.mk_sort(v_lvl);

    let true_c = env.mk_const(logic.prop_true, &[]);
    let and_c = env.mk_const(logic.prop_and, &[]);
    let and_left_c = env.mk_const(logic.and_left, &[]);
    let and_right_c = env.mk_const(logic.and_right, &[]);

    // List.{u} : Type u → Type u
    let ty_list = env.intern_name("List");
    let list_nil = env.intern_name("List.nil");
    let list_cons = env.intern_name("List.cons");
    let list_rec = env.intern_name("List.rec");
    let list_ty = arrow(env, type_u, type_u)?;

    env.check_decl(Decl::Inductive {
        name: ty_list,
        level_params: avec(alloc, &[u_name]),
        num_params: 1,
        ty: list_ty,
        ctors: avec(alloc, &[list_nil, list_cons]),
    })?;

    let list_u = env.mk_const(ty_list, &[u_lvl]);
    let nil_ty = {
        let alpha = fresh(env, type_u);
        let list_a = env.mk_app(list_u, alpha.expr);
        pi(env, alpha, list_a)?
    };
    env.check_decl(Decl::Ctor {
        name: list_nil,
        ind_name: ty_list,
        ctor_idx: 0,
        num_params: 1,
        num_fields: 0,
        level_params: avec(alloc, &[u_name]),
        ty: nil_ty,
    })?;

    let cons_ty = {
        let alpha = fresh(env, type_u);
        let list_a = env.mk_app(list_u, alpha.expr);
        let head = fresh(env, alpha.expr);
        let tail = fresh(env, list_a);
        pis(env, &[alpha, head, tail], list_a)?
    };
    env.check_decl(Decl::Ctor {
        name: list_cons,
        ind_name: ty_list,
        ctor_idx: 1,
        num_params: 1,
        num_fields: 2,
        level_params: avec(alloc, &[u_name]),
        ty: cons_ty,
    })?;

    // List.rec.{v, u}
    let nil_u = env.mk_const(list_nil, &[u_lvl]);
    let cons_u = env.mk_const(list_cons, &[u_lvl]);
    let rec_vu = env.mk_const(list_rec, &[v_lvl, u_lvl]);
    let (list_rec_ty, nil_rhs, cons_rhs) = {
        let alpha = fresh(env, type_u);
        let list_a = env.mk_app(list_u, alpha.expr);
        let m_ty = arrow(env, list_a, sort_v)?;
        let m = fresh(env, m_ty);
        let nil_a = env.mk_app(nil_u, alpha.expr);
        let m_nil_a = env.mk_app(m.expr, nil_a);
        let f_nil = fresh(env, m_nil_a);

        let h = fresh(env, alpha.expr);
        let t = fresh(env, list_a);
        let m_t = env.mk_app(m.expr, t.expr);
        let ih_t = fresh(env, m_t);
        let cons_ht = env.mk_apps(cons_u, &[alpha.expr, h.expr, t.expr]);
        let m_cons_ht = env.mk_app(m.expr, cons_ht);
        let f_cons_ty = pis(env, &[h, t, ih_t], m_cons_ht)?;
        let f_cons = fresh(env, f_cons_ty);

        let l = fresh(env, list_a);
        let ml = env.mk_app(m.expr, l.expr);
        let ty = pis(env, &[alpha, m, f_nil, f_cons, l], ml)?;

        let r_nil = lams(env, &[alpha, m, f_nil, f_cons], f_nil.expr)?;

        let h2 = fresh(env, alpha.expr);
        let t2 = fresh(env, list_a);
        let ih_call = env.mk_apps(rec_vu, &[alpha.expr, m.expr, f_nil.expr, f_cons.expr, t2.expr]);
        let cons_body = env.mk_apps(f_cons.expr, &[h2.expr, t2.expr, ih_call]);
        let r_cons = lams(env, &[alpha, m, f_nil, f_cons, h2, t2], cons_body)?;
        (ty, r_nil, r_cons)
    };
    env.check_decl(Decl::Recursor {
        name: list_rec,
        ind_name: ty_list,
        num_params: 1,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        level_params: avec(alloc, &[v_name, u_name]),
        ty: list_rec_ty,
        rules: avec(
            alloc,
            &[
                RecRule { ctor_name: list_nil, nfields: 0, rhs: nil_rhs },
                RecRule { ctor_name: list_cons, nfields: 2, rhs: cons_rhs },
            ],
        ),
    })?;

    // --- Machine.run : ∀ (S E : Type 0) (step : S → E → S) (s0 : S) (evs : List.{0} E), S ---
    let list_0 = env.mk_const(ty_list, &[zero_lvl]);
    let list_rec_10 = env.mk_const(list_rec, &[one_lvl, zero_lvl]);
    let list_rec_00 = env.mk_const(list_rec, &[zero_lvl, zero_lvl]);
    let nil_0 = env.mk_const(list_nil, &[zero_lvl]);
    let cons_0 = env.mk_const(list_cons, &[zero_lvl]);

    let machine_run = env.intern_name("Machine.run");
    {
        let s_ty = fresh(env, type0);
        let e_ty = fresh(env, type0);
        let step_ty = arrow2(env, s_ty.expr, e_ty.expr, s_ty.expr)?;
        let step = fresh(env, step_ty);
        let s0 = fresh(env, s_ty.expr);
        let list_e = env.mk_app(list_0, e_ty.expr);
        let evs = fresh(env, list_e);
        let ty = pis(env, &[s_ty, e_ty, step, s0, evs], s_ty.expr)?;

        let s_to_s = arrow(env, s_ty.expr, s_ty.expr)?;
        let m_l = fresh(env, list_e);
        let motive = lam(env, m_l, s_to_s)?;
        let s_id = fresh(env, s_ty.expr);
        let nil_fn = lam(env, s_id, s_id.expr)?;
        let e = fresh(env, e_ty.expr);
        let rest = fresh(env, list_e);
        let ih = fresh(env, s_to_s);
        let s = fresh(env, s_ty.expr);
        let next_s = env.mk_apps(step.expr, &[s.expr, e.expr]);
        let ih_next = env.mk_app(ih.expr, next_s);
        let cons_fn = lams(env, &[e, rest, ih, s], ih_next)?;

        let body = env.mk_apps(list_rec_10, &[e_ty.expr, motive, nil_fn, cons_fn, evs.expr, s0.expr]);
        let val = lams(env, &[s_ty, e_ty, step, s0, evs], body)?;
        check_def(env, machine_run, &[], ty, val, false)?;
    }
    let machine_run_c = env.mk_const(machine_run, &[]);

    // --- Machine.AllAllowed : ∀ (S E : Type 0) (allows : S → E → Prop) (step : S → E → S) (s0 : S) (evs : List.{0} E), Prop ---
    let machine_all_allowed = env.intern_name("Machine.AllAllowed");
    {
        let s_ty = fresh(env, type0);
        let e_ty = fresh(env, type0);
        let allows_ty = arrow2(env, s_ty.expr, e_ty.expr, prop)?;
        let step_ty = arrow2(env, s_ty.expr, e_ty.expr, s_ty.expr)?;
        let allows = fresh(env, allows_ty);
        let step = fresh(env, step_ty);
        let s0 = fresh(env, s_ty.expr);
        let list_e = env.mk_app(list_0, e_ty.expr);
        let evs = fresh(env, list_e);
        let ty = pis(env, &[s_ty, e_ty, allows, step, s0, evs], prop)?;

        let s_to_prop = arrow(env, s_ty.expr, prop)?;
        let m_l = fresh(env, list_e);
        let motive = lam(env, m_l, s_to_prop)?;
        let s_nil = fresh(env, s_ty.expr);
        let nil_fn = lam(env, s_nil, true_c)?;
        let e = fresh(env, e_ty.expr);
        let rest = fresh(env, list_e);
        let ih = fresh(env, s_to_prop);
        let s = fresh(env, s_ty.expr);
        let allow_se = env.mk_apps(allows.expr, &[s.expr, e.expr]);
        let next_s = env.mk_apps(step.expr, &[s.expr, e.expr]);
        let ih_next = env.mk_app(ih.expr, next_s);
        let and_allow_ih = env.mk_apps(and_c, &[allow_se, ih_next]);
        let cons_fn = lams(env, &[e, rest, ih, s], and_allow_ih)?;

        let body = env.mk_apps(list_rec_10, &[e_ty.expr, motive, nil_fn, cons_fn, evs.expr, s0.expr]);
        let val = lams(env, &[s_ty, e_ty, allows, step, s0, evs], body)?;
        check_def(env, machine_all_allowed, &[], ty, val, false)?;
    }
    let all_allowed_c = env.mk_const(machine_all_allowed, &[]);

    // --- Machine.invariant_all_runs ---
    // ∀ (S E : Type 0) (wf : S → Prop) (allows : S → E → Prop) (step : S → E → S) (prop : S → Prop)
    //   (s0 : S) (evs : List.{0} E),
    //   wf s0 →
    //   (∀ s e, wf s → allows s e → wf (step s e)) →
    //   (∀ s, wf s → prop s) →
    //   Machine.AllAllowed S E allows step s0 evs →
    //   prop (Machine.run S E step s0 evs)
    let machine_invariant_all_runs = env.intern_name("Machine.invariant_all_runs");
    {
        let s_ty = fresh(env, type0);
        let e_ty = fresh(env, type0);
        let s_to_prop = arrow(env, s_ty.expr, prop)?;
        let allows_ty = arrow2(env, s_ty.expr, e_ty.expr, prop)?;
        let step_ty = arrow2(env, s_ty.expr, e_ty.expr, s_ty.expr)?;
        let wf = fresh(env, s_to_prop);
        let allows = fresh(env, allows_ty);
        let step = fresh(env, step_ty);
        let inv_prop = fresh(env, s_to_prop);
        let s0 = fresh(env, s_ty.expr);
        let list_e = env.mk_app(list_0, e_ty.expr);
        let evs = fresh(env, list_e);

        let wf_s0 = env.mk_app(wf.expr, s0.expr);
        let h_init = fresh(env, wf_s0);

        let h_pres_ty = {
            let s = fresh(env, s_ty.expr);
            let e = fresh(env, e_ty.expr);
            let wf_s = env.mk_app(wf.expr, s.expr);
            let h_wf = fresh(env, wf_s);
            let al_se = env.mk_apps(allows.expr, &[s.expr, e.expr]);
            let h_al = fresh(env, al_se);
            let next_s = env.mk_apps(step.expr, &[s.expr, e.expr]);
            let wf_next = env.mk_app(wf.expr, next_s);
            pis(env, &[s, e, h_wf, h_al], wf_next)?
        };
        let h_pres = fresh(env, h_pres_ty);

        let h_impl_ty = {
            let s = fresh(env, s_ty.expr);
            let wf_s = env.mk_app(wf.expr, s.expr);
            let h_wf = fresh(env, wf_s);
            let prop_s = env.mk_app(inv_prop.expr, s.expr);
            pis(env, &[s, h_wf], prop_s)?
        };
        let h_impl = fresh(env, h_impl_ty);

        let all_s0_evs =
            env.mk_apps(all_allowed_c, &[s_ty.expr, e_ty.expr, allows.expr, step.expr, s0.expr, evs.expr]);
        let h_all = fresh(env, all_s0_evs);
        let run_s0_evs = env.mk_apps(machine_run_c, &[s_ty.expr, e_ty.expr, step.expr, s0.expr, evs.expr]);
        let goal = env.mk_app(inv_prop.expr, run_s0_evs);

        let ty = pis(
            env,
            &[s_ty, e_ty, wf, allows, step, inv_prop, s0, evs, h_init, h_pres, h_impl, h_all],
            goal,
        )?;

        // Induction on `evs` with generalized state `s : S`:
        //   motive xs := ∀ (s : S), wf s → AllAllowed S E allows step s xs → wf (run S E step s xs)
        let xs = fresh(env, list_e);
        let s_m = fresh(env, s_ty.expr);
        let wf_sm = env.mk_app(wf.expr, s_m.expr);
        let hwf_m = fresh(env, wf_sm);
        let hall_m_ty =
            env.mk_apps(all_allowed_c, &[s_ty.expr, e_ty.expr, allows.expr, step.expr, s_m.expr, xs.expr]);
        let hall_m = fresh(env, hall_m_ty);
        let run_m = env.mk_apps(machine_run_c, &[s_ty.expr, e_ty.expr, step.expr, s_m.expr, xs.expr]);
        let wf_run_m = env.mk_app(wf.expr, run_m);
        let motive_inner = pis(env, &[s_m, hwf_m, hall_m], wf_run_m)?;
        let motive = lam(env, xs, motive_inner)?;

        // Base case (`xs = nil`):
        let nil_case = {
            let s = fresh(env, s_ty.expr);
            let wf_s = env.mk_app(wf.expr, s.expr);
            let h_wf = fresh(env, wf_s);
            let nil_e = env.mk_app(nil_0, e_ty.expr);
            let h_a_ty =
                env.mk_apps(all_allowed_c, &[s_ty.expr, e_ty.expr, allows.expr, step.expr, s.expr, nil_e]);
            let h_a = fresh(env, h_a_ty);
            lams(env, &[s, h_wf, h_a], h_wf.expr)?
        };

        // Inductive step (`xs = cons e rest`):
        let cons_case = {
            let e = fresh(env, e_ty.expr);
            let rest = fresh(env, list_e);
            let s_ih = fresh(env, s_ty.expr);
            let wf_s_ih = env.mk_app(wf.expr, s_ih.expr);
            let hwf_ih = fresh(env, wf_s_ih);
            let hall_ih_ty = env.mk_apps(
                all_allowed_c,
                &[s_ty.expr, e_ty.expr, allows.expr, step.expr, s_ih.expr, rest.expr],
            );
            let hall_ih = fresh(env, hall_ih_ty);
            let run_ih =
                env.mk_apps(machine_run_c, &[s_ty.expr, e_ty.expr, step.expr, s_ih.expr, rest.expr]);
            let wf_run_ih = env.mk_app(wf.expr, run_ih);
            let ih_ty = pis(env, &[s_ih, hwf_ih, hall_ih], wf_run_ih)?;
            let ih = fresh(env, ih_ty);

            let s = fresh(env, s_ty.expr);
            let wf_s = env.mk_app(wf.expr, s.expr);
            let h_wf = fresh(env, wf_s);
            let cons_e_rest = env.mk_apps(cons_0, &[e_ty.expr, e.expr, rest.expr]);
            let h_a_ty = env.mk_apps(
                all_allowed_c,
                &[s_ty.expr, e_ty.expr, allows.expr, step.expr, s.expr, cons_e_rest],
            );
            let h_a = fresh(env, h_a_ty);
            let p_allow = env.mk_apps(allows.expr, &[s.expr, e.expr]);
            let s_next = env.mk_apps(step.expr, &[s.expr, e.expr]);
            let p_rest = env.mk_apps(
                all_allowed_c,
                &[s_ty.expr, e_ty.expr, allows.expr, step.expr, s_next, rest.expr],
            );
            let h_allow = env.mk_apps(and_left_c, &[p_allow, p_rest, h_a.expr]);
            let h_rest = env.mk_apps(and_right_c, &[p_allow, p_rest, h_a.expr]);
            let h_wf_next = env.mk_apps(h_pres.expr, &[s.expr, e.expr, h_wf.expr, h_allow]);
            let step_body = env.mk_apps(ih.expr, &[s_next, h_wf_next, h_rest]);
            lams(env, &[e, rest, ih, s, h_wf, h_a], step_body)?
        };

        let h_wf_end = env.mk_apps(
            list_rec_00,
            &[e_ty.expr, motive, nil_case, cons_case, evs.expr, s0.expr, h_init.expr, h_all.expr],
        );
        let body = env.mk_apps(h_impl.expr, &[run_s0_evs, h_wf_end]);
        let pf = lams(
            env,
            &[s_ty, e_ty, wf, allows, step, inv_prop, s0, evs, h_init, h_pres, h_impl, h_all],
            body,
        )?;
        check_def(env, machine_invariant_all_runs, &[], ty, pf, true)?;
    }

    Ok(ListMachineDecls { ty_list, list_nil, list_cons, list_rec, machine_invariant_all_runs })
}

// =================================================================================================
// Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;

    use super::Prelude;
    use crate::lean_kernel::{DEFAULT_ALLOWED_AXIOMS, KernelEnv};

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn prelude_installs_and_all_theorems_verify_with_zero_axioms() {
        let mut env = KernelEnv::new_in(alloc());
        let prelude = Prelude::install(&mut env).expect("Prelude::install must succeed");

        // Every single theorem in `Prelude` MUST verify with ZERO axioms (`&[]`).
        for thm in prelude.all_theorems() {
            let report = env
                .verify_theorem(thm, &[])
                .expect("every prelude theorem must verify with zero axioms");
            assert!(
                report.used_axioms.is_empty(),
                "theorem {} unexpectedly used axioms",
                env.name_str(thm),
            );
        }

        // Spot-check concrete reductions of Word arithmetic, bitwise ops, comparisons, and Outcome.
        let w6 = prelude.mk_word_lit(&mut env, 6);
        let w3 = prelude.mk_word_lit(&mut env, 3);
        let w2 = prelude.mk_word_lit(&mut env, 2);
        let w5 = prelude.mk_word_lit(&mut env, 5);
        let w7 = prelude.mk_word_lit(&mut env, 7);
        let w1 = prelude.mk_word_lit(&mut env, 1);
        let w0 = prelude.mk_word_lit(&mut env, 0);

        let and_6_3 = prelude.mk_app2(&mut env, prelude.word_and, w6, w3);
        assert!(env.is_def_eq(and_6_3, w2).unwrap());

        let or_6_3 = prelude.mk_app2(&mut env, prelude.word_or, w6, w3);
        assert!(env.is_def_eq(or_6_3, w7).unwrap());

        let xor_6_3 = prelude.mk_app2(&mut env, prelude.word_xor, w6, w3);
        assert!(env.is_def_eq(xor_6_3, w5).unwrap());

        let div_7_2 = prelude.mk_app2(&mut env, prelude.word_div, w7, w2);
        assert!(env.is_def_eq(div_7_2, w3).unwrap());

        let rem_7_2 = prelude.mk_app2(&mut env, prelude.word_rem, w7, w2);
        assert!(env.is_def_eq(rem_7_2, w1).unwrap());

        let div_7_0 = prelude.mk_app2(&mut env, prelude.word_div, w7, w0);
        assert!(env.is_def_eq(div_7_0, w0).unwrap());

        let shl_3_1 = prelude.mk_app2(&mut env, prelude.word_shl, w3, w1);
        assert!(env.is_def_eq(shl_3_1, w6).unwrap());

        let shr_6_1 = prelude.mk_app2(&mut env, prelude.word_shr, w6, w1);
        assert!(env.is_def_eq(shr_6_1, w3).unwrap());

        // Check `Pred.NonZero` and `Pred.InRange` on concrete words.
        let one_lvl = env.mk_level_nat(1);
        let bool_c = env.mk_const(prelude.ty_bool, &[]);
        let bt = prelude.mk_bool(&mut env, true);
        let refl_true = prelude.mk_eq_refl(&mut env, one_lvl, bool_c, bt);
        let pred_nz_c = env.mk_const(prelude.pred_non_zero, &[]);
        let nz_5 = env.mk_app(pred_nz_c, w5);
        let refl_ty = env.infer_type(refl_true).unwrap();
        assert!(env.is_def_eq(refl_ty, nz_5).unwrap());

        // Check `Outcome.Refines (Outcome.ok 5) Outcome.ub ≡ True`.
        let ok5 = prelude.mk_outcome_ok(&mut env, w5);
        let ub = env.mk_const(prelude.outcome_ub, &[]);
        let ref_ok_ub = prelude.mk_outcome_refines(&mut env, ok5, ub);
        let true_c = env.mk_const(prelude.prop_true, &[]);
        assert!(env.is_def_eq(ref_ok_ub, true_c).unwrap());
    }

    #[test]
    fn prelude_export_round_trips_in_fresh_kernel_with_zero_axioms() {
        let mut env = KernelEnv::new_in(alloc());
        let prelude = Prelude::install(&mut env).expect("Prelude::install must succeed");

        let exported = env.export_env().expect("export_env must succeed");
        let exported_again = env.export_env().expect("second export_env must succeed");
        assert_eq!(exported.as_str(), exported_again.as_str());

        let mut fresh = KernelEnv::new_in(alloc());
        fresh
            .load_export(exported.as_str())
            .expect("fresh KernelEnv must accept exported prelude");

        for thm in prelude.all_theorems() {
            let name = env.name_str(thm);
            let fresh_id = fresh
                .lookup_name(name)
                .unwrap_or_else(|| panic!("missing theorem {name} after load_export"));
            let report = fresh
                .verify_theorem(fresh_id, &[])
                .unwrap_or_else(|e| panic!("re-verification of {name} failed: {e:?}"));
            assert!(report.used_axioms.is_empty());
        }

        // Also test standalone self-contained theorem certificate round-trip for
        // `Machine.invariant_all_runs` and `Word.not_not`.
        for target in [prelude.machine_invariant_all_runs, prelude.thm_word_not_not] {
            let target_name = env.name_str(target);
            let cert = env
                .export_theorem_cert(target)
                .expect("export_theorem_cert must succeed");
            let mut cert_env = KernelEnv::new_in(alloc());
            cert_env
                .load_export(cert.as_str())
                .expect("fresh KernelEnv must accept theorem cert");
            let fresh_id = cert_env.lookup_name(target_name).expect("theorem name present");
            let report = cert_env
                .verify_theorem(fresh_id, &DEFAULT_ALLOWED_AXIOMS)
                .expect("verify_theorem on standalone cert must succeed");
            assert!(report.used_axioms.is_empty());
        }
    }
}
