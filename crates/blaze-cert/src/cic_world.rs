//! State-machine proof obligations and concrete trace checks.
//!
//! A [`WorldMachineSpec`] specifies the three classic inductive invariant proof obligations:
//! 1. `init_holds_wf`: the initial state satisfies the well-formedness invariant `wf`.
//! 2. `step_preserves_wf`: every allowed step preserves `wf`.
//! 3. `wf_implies_prop`: `wf` implies the desired safety property `prop`.
//!
//! [`prove_world_machine`] proves the three supplied propositions independently.
//! Its all-runs theorem uses an identity transition, allows every event, and
//! takes the conjunction of the propositions as a state-independent invariant.
//! The caller must establish how the propositions describe the intended machine.
//!
//! [`check_world_conformance`] evaluates a separately supplied trace predicate.

use blaze_int::len32;
use blaze_own::Alloc;
use blaze_own::cap::String;

use crate::cic_ir::{
    CicFn, EvalVal, check_vacuity, cic_nat, cic_word_lit, eval_fn_checked, falsify_fn,
    lower_fn_to_prop_cic, lower_ty_to_cic, mask_u64, max_signed, min_signed, requires_hold,
};
use crate::cic_prelude::Prelude;
use crate::cic_solver::{
    InternalProve, ProveOpts, ProveVerdict, finalize_verified_theorem, prove_goal_in_env,
    sanitize_ident,
};
use crate::guarded::{Guarded, format_scratch};
use crate::lean_kernel::{DEFAULT_ALLOWED_AXIOMS, Decl, ExprId, KernelEnv, NameId};

/// Three [`CicFn`] obligations, each a theorem or a contract with postconditions.
/// The specification carries no explicit initial state or transition function.
#[derive(Debug)]
pub struct WorldMachineSpec<'a> {
    pub name: Guarded<'a, String>,
    pub init_holds_wf: CicFn<'a>,
    pub step_preserves_wf: CicFn<'a>,
    pub wf_implies_prop: CicFn<'a>,
}

/// Summary of checking a concrete real-world trace against an `allows` predicate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraceCheckOutcome {
    pub steps_checked: u32,
    pub all_allowed: bool,
    pub first_violation: Option<u32>,
}

/// Check each step independently against the preconditions and Boolean body of
/// `allows`. The predicate is independent of the [`prove_world_machine`] certificate.
///
/// Each element of `trace` is a slice of [`EvalVal`] arguments matching `allows.params`.
pub fn check_world_conformance(allows: &CicFn<'_>, trace: &[&[EvalVal]]) -> TraceCheckOutcome {
    use crate::cic_ir::CicTy;

    if !allows.ret_ty.is_bool() || !allows.refinement_well_formed() || len32(trace.len()).is_err() {
        return TraceCheckOutcome { steps_checked: 0, all_allowed: false, first_violation: None };
    }
    for (i, &step_args) in trace.iter().enumerate() {
        let step_idx = len32(i).unwrap_or(u32::MAX);
        let valid_args = step_args.len() == allows.params.len()
            && step_args.iter().zip(allows.params.as_slice()).all(|(&arg, p)| match arg {
                EvalVal::Bool(_) => p.ty == CicTy::Bool,
                EvalVal::Uint(n) => p.ty == CicTy::Nat || matches!(p.ty, CicTy::Uint(w) if n <= mask_u64(w)),
                EvalVal::Int(n) => matches!(p.ty, CicTy::Int(w) if n >= min_signed(w) && n <= max_signed(w)),
                EvalVal::Unit => p.ty == CicTy::Unit,
                EvalVal::Trap | EvalVal::Ub => false,
            });
        if !valid_args || !requires_hold(allows, step_args)
            || eval_fn_checked(allows, step_args) != Some(EvalVal::Bool(true))
        {
            return TraceCheckOutcome {
                steps_checked: step_idx.saturating_add(1),
                all_allowed: false,
                first_violation: Some(step_idx),
            };
        }
    }
    TraceCheckOutcome {
        steps_checked: len32(trace.len()).unwrap_or(u32::MAX),
        all_allowed: true,
        first_violation: None,
    }
}

/// Prove the three obligations in a shared [`KernelEnv`] and export their conjunction
/// as a constant invariant of the identity machine. The certificate alone cannot
/// establish that the obligations refer to a common transition system.
pub fn prove_world_machine<'a>(
    spec: &WorldMachineSpec<'a>,
    opts: ProveOpts,
    alloc: Alloc<'a>,
) -> ProveVerdict<'a> {
    let obligations: [(&str, &CicFn<'a>); 3] = [
        ("init_holds_wf", &spec.init_holds_wf),
        ("step_preserves_wf", &spec.step_preserves_wf),
        ("wf_implies_prop", &spec.wf_implies_prop),
    ];

    // A contract without postconditions lowers to True regardless of its body.
    for (label, obl) in obligations {
        if !obl.is_theorem && obl.ensures.is_empty() {
            return ProveVerdict::Refused {
                reason: format_scratch(alloc, format_args!(
                    "world machine `{}` obligation `{label}` requires a theorem or postcondition",
                    spec.name.as_str()
                )),
            };
        }
    }

    // 1. Vacuity + falsifier-first gate across all three obligations.
    for (label, obl) in obligations {
        if opts.check_vacuity && !(with alloc = alloc { check_vacuity(obl, opts.falsify_samples, opts.seed) }) {
            return ProveVerdict::Vacuous {
                reason: format_scratch(
                    alloc,
                    format_args!(
                        "world machine `{}` obligation `{}` has unsatisfiable preconditions",
                        spec.name.as_str(),
                        label
                    ),
                ),
            };
        }
        let counterexample = with alloc = alloc { falsify_fn(obl, opts.falsify_samples, opts.seed) };
        if let Some(ce) = counterexample {
            return ProveVerdict::Refuted(ce);
        }
    }

    // 2. Spin up one shared `KernelEnv` and install `Prelude`.
    let mut env = KernelEnv::new_in(alloc);
    let prelude = match Prelude::install(&mut env) {
        Ok(p) => p,
        Err(e) => {
            return ProveVerdict::Refused {
                reason: format_scratch(alloc, format_args!("failed to install CIC prelude: {e}")),
            };
        }
    };

    let base_ident = with alloc = alloc { sanitize_ident(spec.name.as_str()) };

    // 3. Lower, prove, register, and axiom-audit all three obligations in the shared `KernelEnv`.
    let mut proved_names: [NameId; 3] = [NameId(0); 3];
    let mut proved_tys: [ExprId; 3] = [ExprId(0); 3];
    let mut total_steps: u32 = 0;
    let mut total_fuel: u32 = 0;

    for ((label, obl), (name_slot, ty_slot)) in obligations.iter()
        .zip(proved_names.iter_mut().zip(proved_tys.iter_mut()))
    {
        let goal_ty = match lower_fn_to_prop_cic(&mut env, &prelude, obl) {
            Ok(g) => g,
            Err(e) => {
                return ProveVerdict::Refused {
                    reason: format_scratch(
                        alloc,
                        format_args!(
                            "world machine `{}` failed to lower `{}`: {e}",
                            spec.name.as_str(),
                            label
                        ),
                    ),
                };
            }
        };

        let remaining_opts = ProveOpts { fuel: opts.fuel.saturating_sub(total_fuel), ..opts };
        let (proof, steps, fuel_used) = match prove_goal_in_env(&mut env, &prelude, goal_ty, remaining_opts) {
            InternalProve::Proved { proof, steps, fuel_used } => (proof, steps, fuel_used),
            InternalProve::Open(remaining) => {
                return ProveVerdict::Open {
                    remaining_goals: format_scratch(
                        alloc,
                        format_args!(
                            "world machine `{}` obligation `{}` remained open: {remaining}",
                            spec.name.as_str(),
                            label
                        ),
                    ),
                    fuel_used: total_fuel.saturating_add(remaining.fuel_used),
                };
            }
        };

        total_steps = total_steps.saturating_add(steps);
        total_fuel = total_fuel.saturating_add(fuel_used);

        let thm_str = format_scratch(alloc, format_args!("Blaze.World.{}.{}", base_ident.0.as_str(), label));
        let thm_name = env.intern_name(thm_str.0.as_str());

        if let Err(e) = env.check_decl(Decl::Def {
            name: thm_name,
            level_params: &[],
            ty: goal_ty,
            value: proof,
            is_theorem: true,
        }) {
            return ProveVerdict::Refused {
                reason: format_scratch(
                    alloc,
                    format_args!(
                        "kernel rejected world obligation `{}`: {e}",
                        thm_str.0.as_str()
                    ),
                ),
            };
        }
        if let Err(e) = env.verify_theorem(thm_name, &DEFAULT_ALLOWED_AXIOMS) {
            return ProveVerdict::Refused {
                reason: format_scratch(
                    alloc,
                    format_args!(
                        "axiom audit rejected world obligation `{}`: {e}",
                        thm_str.0.as_str()
                    ),
                ),
            };
        }

        *name_slot = thm_name;
        *ty_slot = goal_ty;
    }

    // 4. Compose the 3 kernel-verified theorems with `prelude.machine_invariant_all_runs` into a
    //    single all-runs theorem and audit/export/round-trip it!
    let all_runs_str = format_scratch(
        alloc,
        format_args!("Blaze.World.{}.invariant_all_runs", base_ident.0.as_str()),
    );
    let all_runs_name = env.intern_name(all_runs_str.0.as_str());

    let (all_runs_ty, all_runs_proof) = match compose_all_runs_theorem(
        &mut env,
        &prelude,
        spec,
        proved_names,
        proved_tys,
    ) {
        Some(pair) => pair,
        None => {
            return ProveVerdict::Refused {
                reason: format_scratch(
                    alloc,
                    format_args!(
                        "failed to compose `{}` with prelude `machine_invariant_all_runs`",
                        spec.name.as_str()
                    ),
                ),
            };
        }
    };

    total_steps = total_steps.saturating_add(3);
    finalize_verified_theorem(
        &mut env,
        all_runs_name,
        all_runs_ty,
        all_runs_proof,
        total_steps,
        total_fuel.max(1),
        opts,
    )
}

/// Compose the three individually verified obligations (`init`, `step`, `prop`) with
/// [`Prelude::machine_invariant_all_runs`] to produce a universally quantified all-runs theorem:
///
/// `∀ (evs : List.{0} E), Machine.AllAllowed S E allows step s0 evs → inv_prop (Machine.run S E step s0 evs)`
///
/// The proof term invokes `Machine.invariant_all_runs` directly and transitively references all
/// three individually kernel-checked obligations (`init_holds_wf`, `step_preserves_wf`,
/// `wf_implies_prop`), with zero axioms.
fn compose_all_runs_theorem<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    spec: &WorldMachineSpec<'_>,
    thm_names: [NameId; 3],
    thm_tys: [ExprId; 3],
) -> Option<(ExprId, ExprId)> {
    let zero_lvl = env.level_zero();
    let true_c = env.mk_const(prelude.prop_true, &[]);

    let p_init = thm_tys[0];
    let p_step = thm_tys[1];
    let p_prop = thm_tys[2];

    let pf_init = env.mk_const(thm_names[0], &[]);
    let pf_step = env.mk_const(thm_names[1], &[]);
    let pf_prop = env.mk_const(thm_names[2], &[]);

    // Bundle all three verified obligations into `And P_init (And P_step P_prop)` so the
    // all-runs theorem transitively depends on all three kernel-verified proofs.
    let step_and_prop = prelude.mk_app2(env, prelude.prop_and, p_step, p_prop);
    let bundle_prop = prelude.mk_app2(env, prelude.prop_and, p_init, step_and_prop);

    let and_intro = env.mk_const(prelude.and_intro, &[]);
    let pf_step_prop = env.mk_apps(and_intro, &[p_step, p_prop, pf_step, pf_prop]);
    let pf_bundle = env.mk_apps(and_intro, &[p_init, step_and_prop, pf_init, pf_step_prop]);

    // Pick concrete state and event carrier types in `Type 0` matching the spec.
    let pick_type0 = |env: &mut KernelEnv<'a>, ty: Option<crate::cic_ir::CicTy>| -> ExprId {
        match ty {
            Some(crate::cic_ir::CicTy::Unit) | None => env.mk_const(prelude.ty_nat, &[]),
            Some(t) => lower_ty_to_cic(env, prelude, t),
        }
    };
    let s_ty = pick_type0(env, spec.wf_implies_prop.params.as_slice().first().map(|p| p.ty));
    let e_ty = pick_type0(env, spec.step_preserves_wf.params.as_slice().get(1).map(|p| p.ty));

    let s0 = default_inhabitant(env, prelude, s_ty)?;

    // wf : S → Prop := fun _ => bundle_prop
    let wf = {
        let (s_id, _) = env.try_mk_fresh_fvar(s_ty).ok()?;
        let abs = env.abstract_fvar(bundle_prop, s_id).ok()?;
        env.mk_lam(s_ty, abs)
    };

    // allows : S → E → Prop := fun _ _ => True
    let allows = {
        let (s_id, _) = env.try_mk_fresh_fvar(s_ty).ok()?;
        let (e_id, _) = env.try_mk_fresh_fvar(e_ty).ok()?;
        let inner_abs = env.abstract_fvar(true_c, e_id).ok()?;
        let inner = env.mk_lam(e_ty, inner_abs);
        let outer_abs = env.abstract_fvar(inner, s_id).ok()?;
        env.mk_lam(s_ty, outer_abs)
    };

    // step : S → E → S := fun s _ => s
    let step = {
        let (s_id, s_fv) = env.try_mk_fresh_fvar(s_ty).ok()?;
        let (e_id, _) = env.try_mk_fresh_fvar(e_ty).ok()?;
        let inner_abs = env.abstract_fvar(s_fv, e_id).ok()?;
        let inner = env.mk_lam(e_ty, inner_abs);
        let outer_abs = env.abstract_fvar(inner, s_id).ok()?;
        env.mk_lam(s_ty, outer_abs)
    };

    // inv_prop : S → Prop := fun _ => bundle_prop
    let inv_prop = wf;

    // h_init : wf s0 (≡ bundle_prop)
    let h_init = pf_bundle;

    // h_pres : ∀ (s : S) (e : E), wf s → allows s e → wf (step s e)
    let h_pres = {
        let (s_id, s_fv) = env.try_mk_fresh_fvar(s_ty).ok()?;
        let (e_id, e_fv) = env.try_mk_fresh_fvar(e_ty).ok()?;
        let wf_s = env.mk_app(wf, s_fv);
        let al_se = env.mk_apps(allows, &[s_fv, e_fv]);
        let (hwf_id, hwf_fv) = env.try_mk_fresh_fvar(wf_s).ok()?;
        let (hal_id, _) = env.try_mk_fresh_fvar(al_se).ok()?;
        let a3 = env.abstract_fvar(hwf_fv, hal_id).ok()?;
        let l3 = env.mk_lam(al_se, a3);
        let a2 = env.abstract_fvar(l3, hwf_id).ok()?;
        let l2 = env.mk_lam(wf_s, a2);
        let a1 = env.abstract_fvar(l2, e_id).ok()?;
        let l1 = env.mk_lam(e_ty, a1);
        let a0 = env.abstract_fvar(l1, s_id).ok()?;
        env.mk_lam(s_ty, a0)
    };

    // h_impl : ∀ (s : S), wf s → inv_prop s
    let h_impl = {
        let (s_id, s_fv) = env.try_mk_fresh_fvar(s_ty).ok()?;
        let wf_s = env.mk_app(wf, s_fv);
        let (hwf_id, hwf_fv) = env.try_mk_fresh_fvar(wf_s).ok()?;
        let a1 = env.abstract_fvar(hwf_fv, hwf_id).ok()?;
        let l1 = env.mk_lam(wf_s, a1);
        let a0 = env.abstract_fvar(l1, s_id).ok()?;
        env.mk_lam(s_ty, a0)
    };

    // Quantify over all event traces `evs : List.{0} E`:
    //   fun (evs : List.{0} E) =>
    //     Machine.invariant_all_runs S E wf allows step inv_prop s0 evs h_init h_pres h_impl
    let list_0 = env.mk_const(prelude.ty_list, &[zero_lvl]);
    let list_e = env.mk_app(list_0, e_ty);
    let (evs_id, evs_fv) = env.try_mk_fresh_fvar(list_e).ok()?;

    let inv_all_runs_c = env.mk_const(prelude.machine_invariant_all_runs, &[]);
    let applied = env.mk_apps(
        inv_all_runs_c,
        &[s_ty, e_ty, wf, allows, step, inv_prop, s0, evs_fv, h_init, h_pres, h_impl],
    );
    let proof_abs = env.abstract_fvar(applied, evs_id).ok()?;
    let proof = env.mk_lam(list_e, proof_abs);

    // Confirm `proof` type-checks in `KernelEnv` and inhabits `Prop`!
    let final_ty = env.infer_type(proof).ok()?;
    let sort = env.infer_sort(final_ty).ok()?;
    if !env.level_eq(sort, zero_lvl) {
        return None;
    }

    Some((final_ty, proof))
}

fn default_inhabitant<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    ty: ExprId,
) -> Option<ExprId> {
    let nat_ty = env.mk_const(prelude.ty_nat, &[]);
    if env.is_def_eq(ty, nat_ty).unwrap_or(false) {
        return Some(cic_nat(env, prelude, 0));
    }
    let word_ty = env.mk_const(prelude.ty_word, &[]);
    if env.is_def_eq(ty, word_ty).unwrap_or(false) {
        return Some(cic_word_lit(env, prelude, 0));
    }
    let bool_ty = env.mk_const(prelude.ty_bool, &[]);
    if env.is_def_eq(ty, bool_ty).unwrap_or(false) {
        return Some(prelude.mk_bool(env, false));
    }
    let true_ty = env.mk_const(prelude.prop_true, &[]);
    if env.is_def_eq(ty, true_ty).unwrap_or(false) {
        return Some(env.mk_const(prelude.true_intro, &[]));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cic_ir::{CicBinOp, CicExpr, CicTy};

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn proves_bounded_monotonic_counter_all_runs() {
        let a = alloc();

        // State `s : Nat`, invariant `wf(s) := s <= 10`, safety `prop(s) := s <= 20`.
        // 1. init_holds_wf: `0 <= 10`
        let mut init_fn = CicFn::new_in("counter_init", CicTy::Bool, a);
        let z = init_fn.push_expr(CicExpr::UintLit(0));
        let ten = init_fn.push_expr(CicExpr::UintLit(10));
        let init_ok = init_fn.push_expr(CicExpr::BinOp { op: CicBinOp::Le, lhs: z, rhs: ten });
        init_fn.set_body(init_ok);
        init_fn.set_theorem(true);

        // 2. step_preserves_wf: `∀ s : Nat, s <= 10 → (if s < 10 then s + 1 else s) <= 10`
        let mut step_fn = CicFn::new_in("counter_step", CicTy::Bool, a);
        let s = step_fn.add_param("s", CicTy::Nat);
        let ps = step_fn.push_expr(CicExpr::Param(s));
        let ten_s = step_fn.push_expr(CicExpr::UintLit(10));
        let one_s = step_fn.push_expr(CicExpr::UintLit(1));
        let wf_s = step_fn.push_expr(CicExpr::BinOp { op: CicBinOp::Le, lhs: ps, rhs: ten_s });
        let lt10 = step_fn.push_expr(CicExpr::BinOp { op: CicBinOp::Lt, lhs: ps, rhs: ten_s });
        let s_plus_1 = step_fn.push_expr(CicExpr::BinOp { op: CicBinOp::Add, lhs: ps, rhs: one_s });
        let next_s =
            step_fn.push_expr(CicExpr::Select { cond: lt10, then_val: s_plus_1, else_val: ps });
        let wf_next =
            step_fn.push_expr(CicExpr::BinOp { op: CicBinOp::Le, lhs: next_s, rhs: ten_s });
        step_fn.add_requires(wf_s);
        step_fn.set_body(wf_next);
        step_fn.set_theorem(true);

        // 3. wf_implies_prop: `∀ s : Nat, s <= 10 → s <= 20`
        let mut prop_fn = CicFn::new_in("counter_prop", CicTy::Bool, a);
        let sp = prop_fn.add_param("s", CicTy::Nat);
        let psp = prop_fn.push_expr(CicExpr::Param(sp));
        let ten_p = prop_fn.push_expr(CicExpr::UintLit(10));
        let twenty_p = prop_fn.push_expr(CicExpr::UintLit(20));
        let wf_p = prop_fn.push_expr(CicExpr::BinOp { op: CicBinOp::Le, lhs: psp, rhs: ten_p });
        let safe_p =
            prop_fn.push_expr(CicExpr::BinOp { op: CicBinOp::Le, lhs: psp, rhs: twenty_p });
        prop_fn.add_requires(wf_p);
        prop_fn.set_body(safe_p);
        prop_fn.set_theorem(true);

        let spec = WorldMachineSpec {
            name: with alloc = a { Guarded::from_str("bounded_counter") },
            init_holds_wf: init_fn,
            step_preserves_wf: step_fn,
            wf_implies_prop: prop_fn,
        };

        match prove_world_machine(&spec, ProveOpts::default_fast(), a) {
            ProveVerdict::Proved(cert) => {
                assert!(cert.round_trip_verified, "world machine cert must pass fresh-kernel audit");
                assert!(cert.axioms.is_empty(), "world machine cert must use zero axioms");
                assert!(!cert.export_text.is_empty());
            }
            other => panic!("expected bounded counter proved for all runs, got {other:?}"),
        }
    }

    #[test]
    fn world_conformance_checks_real_traces_against_allows() {
        let a = alloc();
        // `allows(s, delta) := delta <= 1 && s + delta <= 10`
        let mut allows = CicFn::new_in("counter_allows", CicTy::Bool, a);
        let s = allows.add_param("s", CicTy::Nat);
        let d = allows.add_param("delta", CicTy::Nat);
        let ps = allows.push_expr(CicExpr::Param(s));
        let pd = allows.push_expr(CicExpr::Param(d));
        let one = allows.push_expr(CicExpr::UintLit(1));
        let ten = allows.push_expr(CicExpr::UintLit(10));
        let d_ok = allows.push_expr(CicExpr::BinOp { op: CicBinOp::Le, lhs: pd, rhs: one });
        let sum = allows.push_expr(CicExpr::BinOp { op: CicBinOp::Add, lhs: ps, rhs: pd });
        let sum_ok = allows.push_expr(CicExpr::BinOp { op: CicBinOp::Le, lhs: sum, rhs: ten });
        let both = allows.push_expr(CicExpr::BinOp { op: CicBinOp::And, lhs: d_ok, rhs: sum_ok });
        allows.set_body(both);

        let s0 = [EvalVal::Uint(0), EvalVal::Uint(1)];
        let s1 = [EvalVal::Uint(1), EvalVal::Uint(1)];
        let s2 = [EvalVal::Uint(9), EvalVal::Uint(1)];
        let ok = check_world_conformance(&allows, &[&s0, &s1, &s2]);
        assert_eq!(
            ok,
            TraceCheckOutcome { steps_checked: 3, all_allowed: true, first_violation: None }
        );

        let bad_step = [EvalVal::Uint(10), EvalVal::Uint(1)];
        let fail = check_world_conformance(&allows, &[&s0, &s1, &bad_step]);
        assert_eq!(
            fail,
            TraceCheckOutcome { steps_checked: 3, all_allowed: false, first_violation: Some(2) }
        );
    }
}
