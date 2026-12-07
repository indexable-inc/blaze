//! Proof-producing LCF verification solver for Blaze's in-process Lean 4 CIC kernel
//! ([`crate::lean_kernel::KernelEnv`]).
//!
//! # Architecture (Zero TCB Expansion)
//! 1. **Falsify-first & vacuity controls:** before spending proof fuel, every query runs
//!    [`crate::cic_ir::check_vacuity`] and [`crate::cic_ir::falsify_fn`] /
//!    [`crate::cic_ir::falsify_refinement`], immediately returning `Vacuous` or `Refuted`
//!    with an exact concrete [`Counterexample`].
//! 2. **Proof-producing CIC normalizer:** walks algebraic, bitwise, boolean, and conditional
//!    expressions bottom-up, emitting concrete CIC equality proofs (`Eq lhs norm`) from
//!    `Eq.refl`, `Eq.rec`, and `Prelude`'s kernel-checked `thm_*` lemmas.
//! 3. **Bounded & linear arithmetic / finite case-splitting engine:** performs `Bool.rec`
//!    splitting, `Word.rec` unpacking, `Nat.rec` bounded peeling (`x < K`, `x <= K`,
//!    `x >= L`), and structural `Nat` induction, discharging impossible branches via pure-CIC
//!    constructor discrimination (`False.rec`) with zero axioms.
//! 4. **Portfolio LCF prover:** falls back cleanly to [`crate::lean_auto::auto_prove_portfolio`]
//!    for general congruence closure, lemma rewriting, backward chaining, and induction.
//! 5. **Strict kernel + fresh-kernel `.export` audit:** every [`ProveVerdict::Proved`] is
//!    registered via `KernelEnv::check_decl(Decl::Def { is_theorem: true, .. })`, audited by
//!    `KernelEnv::verify_theorem(..., &DEFAULT_ALLOWED_AXIOMS)` (rejecting `sorryAx` and any
//!    rogue axiom), exported via `KernelEnv::export_theorem_cert`, and (when
//!    `opts.round_trip_export` is set) re-loaded and re-verified in a brand-new `KernelEnv`.

use core::cmp::Ordering;
use core::fmt;

use blaze_int::idx;
use blaze_own::cap::{String, Vec};
use blaze_own::{AString, AVec, Alloc, format_in};

use crate::cic_ir::{
    CicBinOp, CicExpr, CicFn, Counterexample, bool_expr_to_prop, check_vacuity, cic_app2,
    cic_bool, cic_congr_arg, cic_ctor_ne_false, cic_eq, cic_eq_refl, cic_eq_subst, cic_eq_symm,
    cic_eq_trans, cic_false_elim, cic_nat, cic_outcome_ok, cic_outcome_refines, cic_refines_refl,
    cic_refines_ub, cic_word_lit, falsify_fn, falsify_refinement, lower_expr_to_cic,
    lower_fn_to_outcome_cic, lower_fn_to_prop_cic, lower_params, lower_ty_to_cic,
};
use crate::cic_prelude::Prelude;
use crate::guarded::{Guarded, guard};
use crate::lean_auto::{AutoOutcome, FailureReason, auto_prove_portfolio};
use crate::lean_kernel::{
    DEFAULT_ALLOWED_AXIOMS, Decl, DeclKind, Expr, ExprId, KernelEnv, KernelError, Literal, NameId,
};

/// Maximum concrete bound `K` for `Nat.rec` bounded-peeling proofs.
const MAX_PEEL_BOUND: u32 = 64;

/// Maximum `Bool.rec` nested case-split depth.
const MAX_BOOL_SPLIT_DEPTH: u32 = 6;

/// Deterministic solver configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProveOpts {
    pub fuel: u32,
    pub seed: u64,
    pub check_vacuity: bool,
    pub round_trip_export: bool,
    pub falsify_samples: u32,
}

impl ProveOpts {
    /// Fast deterministic defaults with vacuity checks and fresh-kernel `.export` round-trip.
    #[must_use]
    pub const fn default_fast() -> Self {
        Self {
            fuel: 8_000,
            seed: 0,
            check_vacuity: true,
            round_trip_export: true,
            falsify_samples: 256,
        }
    }
}

impl Default for ProveOpts {
    fn default() -> Self {
        Self::default_fast()
    }
}

/// Kernel-verified proof certificate backed by a checked CIC theorem and portable `.export` text.
#[derive(Debug)]
pub struct ProofCertificate<'a> {
    pub theorem_name: AString<'a>,
    pub export_text: AString<'a>,
    pub axioms: AVec<'a, AString<'a>>,
    pub proof_steps: u32,
    pub fuel_used: u32,
    pub round_trip_verified: bool,
    pub fingerprint: u64,
}

/// Outcome of a proof-carrying verification request.
#[derive(Debug)]
pub enum ProveVerdict<'a> {
    Proved(ProofCertificate<'a>),
    Refuted(Counterexample<'a>),
    Vacuous { reason: AString<'a> },
    Open { remaining_goals: AString<'a>, fuel_used: u32 },
    Refused { reason: AString<'a> },
}

/// Refinement fact kind certified for optimizer consumption (e.g. `semproof`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ParamFactKind {
    NonZero,
    InRange { lo: u64, hi: u64 },
}

// =================================================================================================
// Public Entry Points
// =================================================================================================

/// Verify a [`CicFn`] theorem or `requires`/`ensures` contract inside `KernelEnv`.
pub fn prove_fn<'a>(func: &CicFn<'a>, opts: ProveOpts, alloc: Alloc<'a>) -> ProveVerdict<'a> {
    // 1. Vacuity control (before spending proof fuel).
    if opts.check_vacuity && !check_vacuity(func, opts.falsify_samples, opts.seed, alloc) {
        return ProveVerdict::Vacuous {
            reason: format_in!(
                alloc,
                "preconditions of `{}` appear unsatisfiable across {} samples",
                func.name.as_str(),
                opts.falsify_samples.max(256)
            ),
        };
    }

    // 2. Falsify-first gate.
    if let Some(ce) = falsify_fn(func, opts.falsify_samples, opts.seed, alloc) {
        return ProveVerdict::Refuted(ce);
    }

    // 3. Spin up fresh kernel + zero-axiom prelude.
    let mut env = KernelEnv::new_in(alloc);
    let prelude = match Prelude::install(&mut env) {
        Ok(p) => p,
        Err(e) => {
            return ProveVerdict::Refused {
                reason: format_in!(alloc, "failed to install CIC prelude: {e}"),
            };
        }
    };

    let goal_ty = match lower_fn_to_prop_cic(&mut env, &prelude, func) {
        Ok(g) => g,
        Err(e) => {
            return ProveVerdict::Refused {
                reason: format_in!(alloc, "failed to lower `{}` to CIC: {e}", func.name.as_str()),
            };
        }
    };

    let ident = with alloc = alloc { sanitize_ident(func.name.as_str()) };
    let thm_str = format_in!(alloc, "Blaze.Cert.{}", ident.0.as_str());
    let thm_name = env.intern_name(thm_str.as_str());

    match prove_goal_in_env(&mut env, &prelude, goal_ty, opts) {
        InternalProve::Proved { proof, steps, fuel_used } => {
            finalize_verified_theorem(&mut env, thm_name, goal_ty, proof, steps, fuel_used, opts, alloc)
        }
        InternalProve::Open(remaining) => ProveVerdict::Open {
            remaining_goals: format_in!(alloc, "{remaining}"),
            fuel_used: remaining.fuel_used,
        },
    }
}

/// Prove symbolic universal refinement `∀ args, Outcome.Refines (after args) (before args)`
/// covering all inputs inside `KernelEnv`.
pub fn prove_refinement<'a>(
    name: &str,
    before: &CicFn<'a>,
    after: &CicFn<'a>,
    opts: ProveOpts,
    alloc: Alloc<'a>,
) -> ProveVerdict<'a> {
    if before.params.len() != after.params.len() {
        return ProveVerdict::Refused {
            reason: format_in!(
                alloc,
                "refinement `{}` arity mismatch: before has {}, after has {}",
                name,
                before.params.len(),
                after.params.len()
            ),
        };
    }

    // 1. Vacuity check if `before` has preconditions.
    if opts.check_vacuity
        && !before.requires.is_empty()
        && !check_vacuity(before, opts.falsify_samples, opts.seed, alloc)
    {
        return ProveVerdict::Vacuous {
            reason: format_in!(
                alloc,
                "preconditions of refinement `{}` appear unsatisfiable",
                name
            ),
        };
    }

    // 2. Falsify-first gate.
    if let Some(ce) = falsify_refinement(before, after, opts.falsify_samples, opts.seed, alloc) {
        return ProveVerdict::Refuted(ce);
    }

    // 3. Spin up kernel + prelude.
    let mut env = KernelEnv::new_in(alloc);
    let prelude = match Prelude::install(&mut env) {
        Ok(p) => p,
        Err(e) => {
            return ProveVerdict::Refused {
                reason: format_in!(alloc, "failed to install CIC prelude: {e}"),
            };
        }
    };

    // Build parameter FVars.
    let params = lower_params(&mut env, &prelude, before);
    let fvar_exprs = params.exprs();

    let val_ty = lower_ty_to_cic(&mut env, &prelude, before.ret_ty);
    let before_out = match lower_fn_to_outcome_cic(&mut env, &prelude, before, fvar_exprs)
    {
        Ok(o) => o,
        Err(e) => {
            return ProveVerdict::Refused {
                reason: format_in!(alloc, "failed to lower `before` outcome: {e}"),
            };
        }
    };
    let after_out = match lower_fn_to_outcome_cic(&mut env, &prelude, after, fvar_exprs) {
        Ok(o) => o,
        Err(e) => {
            return ProveVerdict::Refused {
                reason: format_in!(alloc, "failed to lower `after` outcome: {e}"),
            };
        }
    };
    let refines_body =
        match cic_outcome_refines(&mut env, &prelude, val_ty, after_out, before_out) {
            Ok(r) => r,
            Err(e) => {
                return ProveVerdict::Refused {
                    reason: format_in!(alloc, "failed to construct Outcome.Refines: {e}"),
                };
            }
        };

    // Wrap `before.requires` implications.
    let mut goal_open = refines_body;
    let mut req_storage = with alloc = alloc {
        guard(Vec::with_capacity(before.requires.len()), alloc)
    };
    let req_props = &mut req_storage.0;
    for &req in before.requires.as_slice() {
        let req_b = match lower_expr_to_cic(&mut env, &prelude, before, req, fvar_exprs, None)
        {
            Ok(b) => b,
            Err(e) => {
                return ProveVerdict::Refused {
                    reason: format_in!(alloc, "failed to lower refinement precondition: {e}"),
                };
            }
        };
        let req_p = match bool_expr_to_prop(&mut env, &prelude, req_b) {
            Ok(p) => p,
            Err(e) => {
                return ProveVerdict::Refused {
                    reason: format_in!(alloc, "failed to construct precondition Prop: {e}"),
                };
            }
        };
        with alloc = alloc {
            req_props.push(req_p);
        }
    }
    for &req_p in req_props.as_slice().iter().rev() {
        goal_open = match env.mk_arrow(req_p, goal_open) {
            Ok(a) => a,
            Err(e) => {
                return ProveVerdict::Refused {
                    reason: format_in!(alloc, "failed to wrap refinement precondition: {e}"),
                };
            }
        };
    }

    // Abstract all parameters into outer `ForallE` binders.
    let mut goal_ty = goal_open;
    for &(id, ty) in params.binders().iter().rev() {
        let abs = match env.abstract_fvar(goal_ty, id) {
            Ok(a) => a,
            Err(e) => {
                return ProveVerdict::Refused {
                    reason: format_in!(alloc, "failed to abstract parameter: {e}"),
                };
            }
        };
        goal_ty = env.mk_forall(ty, abs);
    }

    let ident = with alloc = alloc { sanitize_ident(name) };
    let thm_str = format_in!(alloc, "Blaze.Refines.{}", ident.0.as_str());
    let thm_name = env.intern_name(thm_str.as_str());

    // Fast path: direct algebraic/bitwise/conditional normalization proof for Refinement!
    if let Some((proof, steps, fuel_used)) = try_prove_refinement_direct(
        &mut env,
        &prelude,
        before,
        after,
        val_ty,
        params.binders(),
        fvar_exprs,
        req_props.as_slice(),
        after_out,
        before_out,
        opts.fuel,
    ) {
        if verify_term_matches(&mut env, proof, goal_ty) {
            return finalize_verified_theorem(
                &mut env, thm_name, goal_ty, proof, steps, fuel_used, opts, alloc,
            );
        }
    }

    // General path: unified CIC goal prover + `lean_auto::auto_prove_portfolio`.
    match prove_goal_in_env(&mut env, &prelude, goal_ty, opts) {
        InternalProve::Proved { proof, steps, fuel_used } => {
            finalize_verified_theorem(&mut env, thm_name, goal_ty, proof, steps, fuel_used, opts, alloc)
        }
        InternalProve::Open(remaining) => ProveVerdict::Open {
            remaining_goals: format_in!(alloc, "{remaining}"),
            fuel_used: remaining.fuel_used,
        },
    }
}

/// Prove a parameter refinement fact (`NonZero` or `InRange { lo, hi }`) implied by
/// `func.requires`, returning a kernel-verified [`ProofCertificate`].
pub fn prove_param_refinement<'a>(
    func: &CicFn<'a>,
    param_idx: u32,
    kind: ParamFactKind,
    opts: ProveOpts,
    alloc: Alloc<'a>,
) -> ProveVerdict<'a> {
    if idx(param_idx) >= func.params.len() {
        return ProveVerdict::Refused {
            reason: format_in!(
                alloc,
                "param_idx {} out of range for `{}` (arity {})",
                param_idx,
                func.name.as_str(),
                func.params.len()
            ),
        };
    }

    // 1. Vacuity check.
    if opts.check_vacuity && !check_vacuity(func, opts.falsify_samples, opts.seed, alloc) {
        return ProveVerdict::Vacuous {
            reason: format_in!(
                alloc,
                "preconditions of `{}` appear unsatisfiable",
                func.name.as_str()
            ),
        };
    }

    // 2. Falsify-first via synthetic theorem expressing `kind` on `Param(param_idx)`.
    let synth = build_param_fact_check_fn(func, param_idx, kind, alloc);
    if let Some(ce) = falsify_fn(&synth, opts.falsify_samples, opts.seed, alloc) {
        return ProveVerdict::Refuted(ce);
    }

    // 3. Spin up kernel + prelude and build the exact `NonZero` / `InRange` CIC theorem.
    let mut env = KernelEnv::new_in(alloc);
    let prelude = match Prelude::install(&mut env) {
        Ok(p) => p,
        Err(e) => {
            return ProveVerdict::Refused {
                reason: format_in!(alloc, "failed to install CIC prelude: {e}"),
            };
        }
    };

    let params = lower_params(&mut env, &prelude, func);
    let target_fv = params.exprs()[idx(param_idx)];
    let (_, target_ty) = params.binders()[idx(param_idx)];
    let conclusion = match build_param_pred_prop(&mut env, &prelude, target_fv, target_ty, kind) {
        Ok(c) => c,
        Err(e) => {
            return ProveVerdict::Refused {
                reason: format_in!(alloc, "failed to build parameter predicate: {e}"),
            };
        }
    };

    let mut goal_ty = conclusion;
    for &req in func.requires.as_slice().iter().rev() {
        let req_b = match lower_expr_to_cic(&mut env, &prelude, func, req, params.exprs(), None)
        {
            Ok(b) => b,
            Err(e) => {
                return ProveVerdict::Refused {
                    reason: format_in!(alloc, "failed to lower precondition: {e}"),
                };
            }
        };
        let req_p = match bool_expr_to_prop(&mut env, &prelude, req_b) {
            Ok(p) => p,
            Err(e) => {
                return ProveVerdict::Refused {
                    reason: format_in!(alloc, "failed to build precondition Prop: {e}"),
                };
            }
        };
        goal_ty = match env.mk_arrow(req_p, goal_ty) {
            Ok(a) => a,
            Err(e) => {
                return ProveVerdict::Refused {
                    reason: format_in!(alloc, "failed to build arrow: {e}"),
                };
            }
        };
    }

    for &(id, ty) in params.binders().iter().rev() {
        let abs = match env.abstract_fvar(goal_ty, id) {
            Ok(a) => a,
            Err(e) => {
                return ProveVerdict::Refused {
                    reason: format_in!(alloc, "failed to abstract parameter: {e}"),
                };
            }
        };
        goal_ty = env.mk_forall(ty, abs);
    }

    let suffix = match kind {
        ParamFactKind::NonZero => format_in!(alloc, "p{}_non_zero", param_idx),
        ParamFactKind::InRange { lo, hi } => format_in!(alloc, "p{}_in_range_{}_{}", param_idx, lo, hi),
    };
    let ident = with alloc = alloc { sanitize_ident(func.name.as_str()) };
    let thm_str = format_in!(
        alloc,
        "Blaze.Param.{}.{}",
        ident.0.as_str(),
        suffix.as_str()
    );
    let thm_name = env.intern_name(thm_str.as_str());

    match prove_goal_in_env(&mut env, &prelude, goal_ty, opts) {
        InternalProve::Proved { proof, steps, fuel_used } => {
            finalize_verified_theorem(&mut env, thm_name, goal_ty, proof, steps, fuel_used, opts, alloc)
        }
        InternalProve::Open(remaining) => ProveVerdict::Open {
            remaining_goals: format_in!(alloc, "{remaining}"),
            fuel_used: remaining.fuel_used,
        },
    }
}

fn build_param_fact_check_fn<'a>(
    func: &CicFn<'a>,
    param_idx: u32,
    kind: ParamFactKind,
    alloc: Alloc<'a>,
) -> CicFn<'a> {
    let mut synth = CicFn::new_in(func.name.as_str(), crate::cic_ir::CicTy::Bool, alloc);
    for p in func.params.as_slice() {
        synth.add_param(p.name, p.ty);
    }
    for &e in func.exprs.as_slice() {
        synth.push_expr(e);
    }
    for &r in func.requires.as_slice() {
        synth.add_requires(r);
    }
    let p_expr = synth.push_expr(CicExpr::Param(param_idx));
    let body = match kind {
        ParamFactKind::NonZero => {
            let z = synth.push_expr(CicExpr::UintLit(0));
            synth.push_expr(CicExpr::BinOp { op: CicBinOp::Ne, lhs: p_expr, rhs: z })
        }
        ParamFactKind::InRange { lo, hi } => {
            let lo_e = synth.push_expr(CicExpr::UintLit(lo));
            let hi_e = synth.push_expr(CicExpr::UintLit(hi));
            let ge_lo = synth.push_expr(CicExpr::BinOp { op: CicBinOp::Ge, lhs: p_expr, rhs: lo_e });
            let le_hi = synth.push_expr(CicExpr::BinOp { op: CicBinOp::Le, lhs: p_expr, rhs: hi_e });
            synth.push_expr(CicExpr::BinOp { op: CicBinOp::And, lhs: ge_lo, rhs: le_hi })
        }
    };
    synth.set_body(body);
    synth.set_theorem(true);
    synth
}

/// Construct `Pred.NonZero w` or `Pred.InRange lo hi w` matching `cic_prelude`.
fn build_param_pred_prop<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    param_expr: ExprId,
    param_ty: ExprId,
    kind: ParamFactKind,
) -> Result<ExprId, KernelError> {
    let word_ty = env.mk_const(prelude.ty_word, &[]);
    let nat_ty = env.mk_const(prelude.ty_nat, &[]);

    let word_arg = if env.is_def_eq(param_ty, word_ty).unwrap_or(false) {
        param_expr
    } else if env.is_def_eq(param_ty, nat_ty).unwrap_or(false) {
        let mk_c = env.mk_const(prelude.word_mk, &[]);
        env.mk_app(mk_c, param_expr)
    } else {
        param_expr
    };

    match kind {
        ParamFactKind::NonZero => {
            let c = env.mk_const(prelude.pred_non_zero, &[]);
            Ok(env.mk_app(c, word_arg))
        }
        ParamFactKind::InRange { lo, hi } => {
            let lo_e = cic_word_lit(env, prelude, lo);
            let hi_e = cic_word_lit(env, prelude, hi);
            let c = env.mk_const(prelude.pred_in_range, &[]);
            Ok(env.mk_apps(c, &[lo_e, hi_e, word_arg]))
        }
    }
}

// =================================================================================================
// Shared LCF Certificate Finalization & Fresh-Kernel `.export` Round-Trip Gate
// =================================================================================================

pub(crate) enum InternalProve {
    Proved { proof: ExprId, steps: u32, fuel_used: u32 },
    Open(OpenGoal),
}

pub(crate) struct OpenGoal {
    reason: FailureReason,
    pub(crate) fuel_used: u32,
    fuel_limit: u32,
}

impl fmt::Display for OpenGoal {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            out,
            "goal remained open ({:?}, fuel_used={}/{})",
            self.reason, self.fuel_used, self.fuel_limit
        )
    }
}

/// Register `proof : goal_ty` as a checked `Theorem`, verify its axioms against
/// [`DEFAULT_ALLOWED_AXIOMS`], export its self-contained `.export` certificate, and
/// (when `opts.round_trip_export` is true) independently re-verify it in a fresh [`KernelEnv`].
pub(crate) fn finalize_verified_theorem<'a>(
    env: &mut KernelEnv<'a>,
    thm_name: NameId,
    goal_ty: ExprId,
    proof: ExprId,
    proof_steps: u32,
    fuel_used: u32,
    opts: ProveOpts,
    alloc: Alloc<'a>,
) -> ProveVerdict<'a> {
    if let Err(e) = env.check_decl(Decl::Def {
        name: thm_name,
        level_params: AVec::new_in(alloc),
        ty: goal_ty,
        value: proof,
        is_theorem: true,
    }) {
        return ProveVerdict::Refused {
            reason: format_in!(alloc, "kernel rejected proof term for `{}`: {e}", env.name_str(thm_name)),
        };
    }

    let vt = match env.verify_theorem(thm_name, &DEFAULT_ALLOWED_AXIOMS) {
        Ok(v) => v,
        Err(e) => {
            return ProveVerdict::Refused {
                reason: format_in!(
                    alloc,
                    "kernel theorem/axiom audit failed for `{}`: {e}",
                    env.name_str(thm_name)
                ),
            };
        }
    };

    let mut axioms = AVec::with_capacity_in(vt.used_axioms.len(), alloc);
    for &ax in vt.used_axioms.as_slice() {
        axioms.push(AString::from_str_in(env.name_str(ax), alloc));
    }

    let export_text = match env.export_theorem_cert(thm_name) {
        Ok(txt) => txt,
        Err(e) => {
            return ProveVerdict::Refused {
                reason: format_in!(alloc, "failed to export certificate for `{}`: {e}", env.name_str(thm_name)),
            };
        }
    };

    let thm_str = AString::from_str_in(env.name_str(thm_name), alloc);
    let mut round_trip_verified = false;
    if opts.round_trip_export {
        let mut fresh = KernelEnv::new_in(alloc);
        if let Err(e) = fresh.load_export(export_text.as_str()) {
            return ProveVerdict::Refused {
                reason: format_in!(
                    alloc,
                    "fresh-kernel .export load failed for `{}`: {e}",
                    thm_str.as_str()
                ),
            };
        }
        let Some(fresh_name) = fresh.lookup_name(thm_str.as_str()) else {
            return ProveVerdict::Refused {
                reason: format_in!(
                    alloc,
                    "fresh-kernel .export did not define theorem `{}`",
                    thm_str.as_str()
                ),
            };
        };
        if let Err(e) = fresh.verify_theorem(fresh_name, &DEFAULT_ALLOWED_AXIOMS) {
            return ProveVerdict::Refused {
                reason: format_in!(
                    alloc,
                    "fresh-kernel .export verification failed for `{}`: {e}",
                    thm_str.as_str()
                ),
            };
        }
        round_trip_verified = true;
    }

    let fingerprint = compute_cert_fingerprint(thm_str.as_str(), export_text.as_str());

    ProveVerdict::Proved(ProofCertificate {
        theorem_name: thm_str,
        export_text,
        axioms,
        proof_steps,
        fuel_used,
        round_trip_verified,
        fingerprint,
    })
}

fn compute_cert_fingerprint(name: &str, export_text: &str) -> u64 {
    // Deterministic 64-bit FNV-1a + SplitMix64 finalizer over theorem name and .export bytes.
    let mut h: u64 = 0xCBF2_9CE4_8422_2325;
    for &b in name.as_bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01B3);
    }
    h ^= 0xFF;
    h = h.wrapping_mul(0x0000_0100_0000_01B3);
    for &b in export_text.as_bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01B3);
    }
    h = (h ^ (h >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h = (h ^ (h >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    h ^ (h >> 31)
}

pub(crate) fn sanitize_ident<'a>(raw: &str) -> Guarded<'a, String> using alloc: Alloc<'a> {
    let mut storage = guard(String::with_capacity(raw.len().max(1)), alloc);
    let out = &mut storage.0;
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        out.push_str("thm");
    }
    storage
}

fn verify_term_matches<'a>(env: &mut KernelEnv<'a>, proof: ExprId, expected_ty: ExprId) -> bool {
    let Ok(inferred) = env.infer_type(proof) else {
        return false;
    };
    env.is_def_eq(inferred, expected_ty).unwrap_or(false)
}

// =================================================================================================
// Proof-Producing Algebraic / Bitwise / Boolean / Conditional Normalizer
// =================================================================================================

struct NormBudget {
    fuel: u32,
    steps: u32,
}

impl NormBudget {
    fn new(fuel: u32) -> Self {
        Self { fuel, steps: 0 }
    }

    fn tick(&mut self) -> bool {
        if self.fuel == 0 {
            return false;
        }
        self.fuel -= 1;
        true
    }
}

fn unpack_app<'a>(env: &KernelEnv<'a>, mut e: ExprId) -> (ExprId, Guarded<'a, Vec<ExprId>>) {
    with alloc = env.alloc() {
        let mut args = guard(Vec::new(), alloc);
        while let Expr::App(f, a) = env.expr(e) {
            args.0.push(a);
            e = f;
        }
        args.0.reverse();
        (e, args)
    }
}

fn expr_has_fvar(env: &KernelEnv<'_>, e: ExprId, depth: u32) -> bool {
    if depth > 64 {
        return true;
    }
    match env.expr(e) {
        Expr::FVar { .. } => true,
        Expr::BVar(_) | Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => false,
        Expr::App(f, a) => expr_has_fvar(env, f, depth + 1) || expr_has_fvar(env, a, depth + 1),
        Expr::Lam { binder_ty, body } | Expr::ForallE { binder_ty, body } => {
            expr_has_fvar(env, binder_ty, depth + 1) || expr_has_fvar(env, body, depth + 1)
        }
        Expr::LetE { ty, val, body } => {
            expr_has_fvar(env, ty, depth + 1)
                || expr_has_fvar(env, val, depth + 1)
                || expr_has_fvar(env, body, depth + 1)
        }
        Expr::Proj { expr: inner, .. } => expr_has_fvar(env, inner, depth + 1),
    }
}

/// Deterministic structural ordering on CIC expressions for commutative canonicalization.
fn cmp_expr(env: &KernelEnv<'_>, a: ExprId, b: ExprId, depth: u32) -> Ordering {
    if a == b || depth > 32 {
        return a.0.cmp(&b.0);
    }
    match (env.expr(a), env.expr(b)) {
        (Expr::FVar { id: i, .. }, Expr::FVar { id: j, .. }) => i.cmp(&j),
        (Expr::FVar { .. }, _) => Ordering::Less,
        (_, Expr::FVar { .. }) => Ordering::Greater,
        (Expr::Const { name: n1, .. }, Expr::Const { name: n2, .. }) => n1.cmp(&n2),
        (Expr::Lit(l1), Expr::Lit(l2)) => l1.cmp(&l2),
        (Expr::App(f1, a1), Expr::App(f2, a2)) => cmp_expr(env, f1, f2, depth + 1)
            .then_with(|| cmp_expr(env, a1, a2, depth + 1)),
        _ => a.0.cmp(&b.0),
    }
}

/// Decompose `Eq ty lhs rhs` (unfolding `whnf` if needed).
fn decompose_eq_expr<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    prop: ExprId,
) -> Option<(ExprId, ExprId, ExprId)> {
    let try_one = |env: &KernelEnv<'a>, e: ExprId| -> Option<(ExprId, ExprId, ExprId)> {
        let (head, args) = unpack_app(env, e);
        let args = args.0.as_slice();
        if args.len() == 3
            && matches!(env.expr(head), Expr::Const { name, .. } if name == prelude.eq)
        {
            return Some((args[0], args[1], args[2]));
        }
        None
    };
    if let Some(r) = try_one(env, prop) {
        return Some(r);
    }
    let w = env.whnf(prop).ok()?;
    if w != prop { try_one(env, w) } else { None }
}

fn decompose_and_expr<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    prop: ExprId,
) -> Option<(ExprId, ExprId)> {
    let try_one = |env: &KernelEnv<'a>, e: ExprId| -> Option<(ExprId, ExprId)> {
        let (head, args) = unpack_app(env, e);
        let args = args.0.as_slice();
        if args.len() == 2
            && matches!(env.expr(head), Expr::Const { name, .. } if name == prelude.prop_and)
        {
            return Some((args[0], args[1]));
        }
        None
    };
    if let Some(r) = try_one(env, prop) {
        return Some(r);
    }
    let w = env.whnf(prop).ok()?;
    if w != prop { try_one(env, w) } else { None }
}

/// Apply a kernel-checked equality lemma `thm_name` to `thm_args`, automatically checking
/// whether its conclusion matches `cur = target` or `target = cur` (wrapping with `symm`).
fn apply_eq_lemma<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    cur: ExprId,
    thm_name: NameId,
    thm_args: &[ExprId],
) -> Option<(ExprId, ExprId)> {
    let c = env.mk_const(thm_name, &[]);
    let pf = env.mk_apps(c, thm_args);
    let ty = env.infer_type(pf).ok()?;
    let (eq_ty, lhs, rhs) = decompose_eq_expr(env, prelude, ty)?;
    if env.is_def_eq(lhs, cur).unwrap_or(false) {
        Some((rhs, pf))
    } else if env.is_def_eq(rhs, cur).unwrap_or(false) {
        let sym = cic_eq_symm(env, prelude, eq_ty, lhs, rhs, pf).ok()?;
        Some((lhs, sym))
    } else {
        None
    }
}

/// Normalize `expr` bottom-up, returning `(norm, proof : Eq ty expr norm)` backed by
/// concrete CIC proof terms (`Eq.refl`, `Eq.rec`, and `Prelude`'s `thm_*` lemmas).
fn normalize_with_proof<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    expr: ExprId,
    budget: &mut NormBudget,
    depth: u32,
) -> Option<(ExprId, ExprId)> {
    if depth > 48 || !budget.tick() {
        let ty = env.infer_type(expr).ok()?;
        let rfl = cic_eq_refl(env, prelude, ty, expr).ok()?;
        return Some((expr, rfl));
    }

    let orig_ty = env.infer_type(expr).ok()?;

    // 1. Constant folding for closed subexpressions (definitional via `Eq.refl`).
    if !expr_has_fvar(env, expr, 0) {
        if let Ok(w) = env.whnf(expr)
            && w != expr
            && env.is_def_eq(expr, w).unwrap_or(false)
        {
            let rfl = cic_eq_refl(env, prelude, orig_ty, expr).ok()?;
            budget.steps = budget.steps.saturating_add(1);
            return Some((w, rfl));
        }
    }

    // 2. Bottom-up normalization of application arguments with congruence proofs.
    let (head, mut args) = unpack_app(env, expr);
    let cur_args = &mut args.0;
    let mut cur = expr;
    let mut cur_pf = cic_eq_refl(env, prelude, orig_ty, expr).ok()?;

    if !cur_args.is_empty() && matches!(env.expr(head), Expr::Const { .. }) {
        let mut rebuilt = head;

        for i in 0..cur_args.len() {
            let arg_i = cur_args[i];
            let (norm_i, pf_i) = normalize_with_proof(env, prelude, arg_i, budget, depth + 1)?;
            if norm_i != arg_i && !env.is_def_eq(arg_i, norm_i).unwrap_or(false) {
                let arg_ty = env.infer_type(arg_i).ok()?;
                // Build function `fun x : arg_ty => head cur_args[..i] x cur_args[i+1..]`
                let (x_id, x_fv) = env.mk_fresh_fvar(arg_ty);
                let mut app = rebuilt;
                app = env.mk_app(app, x_fv);
                for &rest_arg in &cur_args.as_slice()[i + 1..] {
                    app = env.mk_app(app, rest_arg);
                }
                let abs = env.abstract_fvar(app, x_id).ok()?;
                let ctx_fn = env.mk_lam(arg_ty, abs);
                let step_pf = cic_congr_arg(env, prelude, arg_ty, ctx_fn, arg_i, norm_i, pf_i).ok()?;

                let mut next_expr = rebuilt;
                next_expr = env.mk_app(next_expr, norm_i);
                for &rest_arg in &cur_args.as_slice()[i + 1..] {
                    next_expr = env.mk_app(next_expr, rest_arg);
                }
                cur_pf = cic_eq_trans(env, prelude, orig_ty, expr, cur, next_expr, cur_pf, step_pf)
                    .ok()?;
                cur = next_expr;
                cur_args[i] = norm_i;
                budget.steps = budget.steps.saturating_add(1);
            } else if norm_i != arg_i {
                // Definitionally equal argument change: rebuild `cur` with no extra proof step.
                cur_args[i] = norm_i;
                cur = env.mk_apps(head, cur_args.as_slice());
            }
            rebuilt = env.mk_app(rebuilt, cur_args[i]);
        }
    }

    // 3. Root rewrite fixed-point loop using `Prelude`'s kernel-checked `thm_*` lemmas.
    for _ in 0..24 {
        if !budget.tick() {
            break;
        }
        // Closed constant folding after subterms normalized.
        if !expr_has_fvar(env, cur, 0)
            && let Ok(w) = env.whnf(cur)
            && w != cur
            && env.is_def_eq(cur, w).unwrap_or(false)
        {
            cur = w;
            budget.steps = budget.steps.saturating_add(1);
            continue;
        }

        let Some((next, step_pf)) = try_single_root_rewrite(env, prelude, cur) else {
            break;
        };
        if next == cur {
            break;
        }
        if let Ok(chained) = cic_eq_trans(env, prelude, orig_ty, expr, cur, next, cur_pf, step_pf) {
            cur = next;
            cur_pf = chained;
            budget.steps = budget.steps.saturating_add(1);
        } else {
            break;
        }
    }

    Some((cur, cur_pf))
}

fn try_single_root_rewrite<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    cur: ExprId,
) -> Option<(ExprId, ExprId)> {
    let (head, args) = unpack_app(env, cur);
    let args = args.0.as_slice();
    let Expr::Const { name, .. } = env.expr(head) else {
        return None;
    };

    let b_true = cic_bool(env, prelude, true);
    let b_false = cic_bool(env, prelude, false);
    let nat_0 = cic_nat(env, prelude, 0);
    let nat_1 = cic_nat(env, prelude, 1);
    let w_0 = cic_word_lit(env, prelude, 0);
    let w_1 = cic_word_lit(env, prelude, 1);

    // Unary rewrites
    if args.len() == 1 {
        let a = args[0];
        let (ah, aargs) = unpack_app(env, a);
        let aargs = aargs.0.as_slice();
        if name == prelude.bool_not
            && aargs.len() == 1
            && matches!(env.expr(ah), Expr::Const { name: n, .. } if n == prelude.bool_not)
        {
            return apply_eq_lemma(env, prelude, cur, prelude.thm_bool_not_not, &[aargs[0]]);
        }
        if name == prelude.word_neg
            && aargs.len() == 1
            && matches!(env.expr(ah), Expr::Const { name: n, .. } if n == prelude.word_neg)
        {
            return apply_eq_lemma(env, prelude, cur, prelude.thm_word_neg_neg, &[aargs[0]]);
        }
        if name == prelude.word_not
            && aargs.len() == 1
            && matches!(env.expr(ah), Expr::Const { name: n, .. } if n == prelude.word_not)
        {
            return apply_eq_lemma(env, prelude, cur, prelude.thm_word_not_not, &[aargs[0]]);
        }
        return None;
    }

    // Binary rewrites
    if args.len() == 2 {
        let a = args[0];
        let b = args[1];

        // Bool binary rules
        if name == prelude.bool_and {
            if env.is_def_eq(b, b_true).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_bool_and_true, &[a]);
            }
            if env.is_def_eq(b, b_false).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_bool_and_false, &[a]);
            }
            if env.is_def_eq(a, b_true).unwrap_or(false) {
                let ty = env.infer_type(cur).ok()?;
                if env.is_def_eq(cur, b).unwrap_or(false) {
                    return Some((b, cic_eq_refl(env, prelude, ty, cur).ok()?));
                }
            }
            if env.is_def_eq(a, b_false).unwrap_or(false) {
                let ty = env.infer_type(cur).ok()?;
                if env.is_def_eq(cur, b_false).unwrap_or(false) {
                    return Some((b_false, cic_eq_refl(env, prelude, ty, cur).ok()?));
                }
            }
        }
        if name == prelude.bool_or {
            if env.is_def_eq(b, b_true).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_bool_or_true, &[a]);
            }
            if env.is_def_eq(b, b_false).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_bool_or_false, &[a]);
            }
            if env.is_def_eq(a, b_true).unwrap_or(false) {
                let ty = env.infer_type(cur).ok()?;
                if env.is_def_eq(cur, b_true).unwrap_or(false) {
                    return Some((b_true, cic_eq_refl(env, prelude, ty, cur).ok()?));
                }
            }
            if env.is_def_eq(a, b_false).unwrap_or(false) {
                let ty = env.infer_type(cur).ok()?;
                if env.is_def_eq(cur, b).unwrap_or(false) {
                    return Some((b, cic_eq_refl(env, prelude, ty, cur).ok()?));
                }
            }
        }
        if name == prelude.bool_xor {
            if env.is_def_eq(a, b).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_bool_xor_self, &[a]);
            }
            if env.is_def_eq(b, b_false).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_bool_xor_false, &[a]);
            }
        }

        // Nat binary rules
        if name == prelude.nat_add {
            if env.is_def_eq(b, nat_0).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_nat_add_zero, &[a]);
            }
            if env.is_def_eq(a, nat_0).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_nat_zero_add, &[b]);
            }
            let (ah, aargs) = unpack_app(env, a);
            let aargs = aargs.0.as_slice();
            if aargs.len() == 2
                && matches!(env.expr(ah), Expr::Const { name: n, .. } if n == prelude.nat_add)
            {
                return apply_eq_lemma(
                    env,
                    prelude,
                    cur,
                    prelude.thm_nat_add_assoc,
                    &[aargs[0], aargs[1], b],
                );
            }
            if cmp_expr(env, a, b, 0) == Ordering::Greater {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_nat_add_comm, &[a, b]);
            }
        }
        if name == prelude.nat_mul {
            if env.is_def_eq(b, nat_0).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_nat_mul_zero, &[a]);
            }
            if env.is_def_eq(b, nat_1).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_nat_mul_one, &[a]);
            }
        }
        if name == prelude.nat_sub {
            if env.is_def_eq(b, nat_0).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_nat_sub_zero, &[a]);
            }
            if env.is_def_eq(a, b).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_nat_sub_self, &[a]);
            }
        }

        // Word binary rules
        if name == prelude.word_add {
            if env.is_def_eq(b, w_0).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_add_zero, &[a]);
            }
            if env.is_def_eq(a, w_0).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_zero_add, &[b]);
            }
            let (ah, aargs) = unpack_app(env, a);
            let aargs = aargs.0.as_slice();
            if aargs.len() == 2
                && matches!(env.expr(ah), Expr::Const { name: n, .. } if n == prelude.word_add)
            {
                return apply_eq_lemma(
                    env,
                    prelude,
                    cur,
                    prelude.thm_word_add_assoc,
                    &[aargs[0], aargs[1], b],
                );
            }
            if cmp_expr(env, a, b, 0) == Ordering::Greater {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_add_comm, &[a, b]);
            }
        }
        if name == prelude.word_mul {
            if env.is_def_eq(b, w_0).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_mul_zero, &[a]);
            }
            if env.is_def_eq(b, w_1).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_mul_one, &[a]);
            }
        }
        if name == prelude.word_sub {
            if env.is_def_eq(b, w_0).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_sub_zero, &[a]);
            }
            if env.is_def_eq(a, b).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_sub_self, &[a]);
            }
        }
        if name == prelude.word_and {
            if env.is_def_eq(b, w_0).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_and_zero, &[a]);
            }
            if env.is_def_eq(a, b).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_and_self, &[a]);
            }
        }
        if name == prelude.word_or {
            if env.is_def_eq(b, w_0).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_or_zero, &[a]);
            }
            if env.is_def_eq(a, b).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_or_self, &[a]);
            }
        }
        if name == prelude.word_xor {
            if env.is_def_eq(b, w_0).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_xor_zero, &[a]);
            }
            if env.is_def_eq(a, b).unwrap_or(false) {
                return apply_eq_lemma(env, prelude, cur, prelude.thm_word_xor_self, &[a]);
            }
        }
        if name == prelude.word_eq && env.is_def_eq(a, b).unwrap_or(false) {
            return apply_eq_lemma(env, prelude, cur, prelude.thm_word_eq_refl, &[a]);
        }
        if name == prelude.word_lt && env.is_def_eq(a, b).unwrap_or(false) {
            return apply_eq_lemma(env, prelude, cur, prelude.thm_word_lt_irrefl, &[a]);
        }
        return None;
    }

    // Ternary rewrites (`word_select`)
    if args.len() == 3 && name == prelude.word_select {
        let c = args[0];
        let t = args[1];
        let e = args[2];
        if env.is_def_eq(c, b_true).unwrap_or(false) {
            return apply_eq_lemma(env, prelude, cur, prelude.thm_word_select_true, &[t, e]);
        }
        if env.is_def_eq(c, b_false).unwrap_or(false) {
            return apply_eq_lemma(env, prelude, cur, prelude.thm_word_select_false, &[t, e]);
        }
        if env.is_def_eq(t, e).unwrap_or(false) {
            return apply_eq_lemma(env, prelude, cur, prelude.thm_word_select_same, &[c, t]);
        }
    }

    None
}

// =================================================================================================
// Direct Refinement Proof Construction (`Outcome.Refines`)
// =================================================================================================

fn try_prove_refinement_direct<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    before: &CicFn<'_>,
    after: &CicFn<'_>,
    val_ty: ExprId,
    fvar_binders: &[(u32, ExprId)],
    fvar_exprs: &[ExprId],
    req_props: &[ExprId],
    after_out: ExprId,
    before_out: ExprId,
    fuel: u32,
) -> Option<(ExprId, u32, u32)> {
    let mut budget = NormBudget::new(fuel);

    let body_pf = match (before.expr(before.body), after.expr(after.body)) {
        // Any `after` refines `before = Ub` directly via `refines_ub`.
        (Some(CicExpr::Ub), _) => {
            budget.steps = 1;
            cic_refines_ub(env, prelude, val_ty, after_out).ok()?
        }
        // `Trap` refines `Trap` directly via `refines_refl`.
        (Some(CicExpr::Trap), Some(CicExpr::Trap)) => {
            budget.steps = 1;
            cic_refines_refl(env, prelude, val_ty, before_out).ok()?
        }
        _ => {
            if env.is_def_eq(after_out, before_out).unwrap_or(false) {
                budget.steps = 1;
                cic_refines_refl(env, prelude, val_ty, after_out).ok()?
            } else {
                let v_before =
                    lower_expr_to_cic(env, prelude, before, before.body, fvar_exprs, None).ok()?;
                let v_after =
                    lower_expr_to_cic(env, prelude, after, after.body, fvar_exprs, None).ok()?;
                let (nb, pf_b) = normalize_with_proof(env, prelude, v_before, &mut budget, 0)?;
                let (na, pf_a) = normalize_with_proof(env, prelude, v_after, &mut budget, 0)?;
                if !env.is_def_eq(na, nb).unwrap_or(false) {
                    return None;
                }
                let actual_v_ty = env.infer_type(v_after).ok()?;
                let pf_b_sym =
                    cic_eq_symm(env, prelude, actual_v_ty, v_before, nb, pf_b).ok()?;
                let eq_after_before = cic_eq_trans(
                    env,
                    prelude,
                    actual_v_ty,
                    v_after,
                    na,
                    v_before,
                    pf_a,
                    pf_b_sym,
                )
                .ok()?;

                // Lift `Eq v_after v_before` through `Outcome.ok` and transport `refines_refl`.
                let (x_id, x_fv) = env.mk_fresh_fvar(actual_v_ty);
                let ok_x = cic_outcome_ok(env, prelude, val_ty, x_fv).ok()?;
                let ok_x_abs = env.abstract_fvar(ok_x, x_id).ok()?;
                let ok_fn = env.mk_lam(actual_v_ty, ok_x_abs);
                let eq_out = cic_congr_arg(
                    env,
                    prelude,
                    actual_v_ty,
                    ok_fn,
                    v_after,
                    v_before,
                    eq_after_before,
                )
                .ok()?;

                // Transport `refines_refl before_out` along `symm eq_out : Eq before_out after_out`.
                let out_ty = env.infer_type(before_out).ok()?;
                let eq_before_after =
                    cic_eq_symm(env, prelude, out_ty, after_out, before_out, eq_out).ok()?;
                let (o_id, o_fv) = env.mk_fresh_fvar(out_ty);
                let ref_o_before =
                    cic_outcome_refines(env, prelude, val_ty, o_fv, before_out).ok()?;
                let motive_abs = env.abstract_fvar(ref_o_before, o_id).ok()?;
                let motive_fn = env.mk_lam(out_ty, motive_abs);
                let refl_before = cic_refines_refl(env, prelude, val_ty, before_out).ok()?;
                budget.steps = budget.steps.saturating_add(3);
                cic_eq_subst(
                    env,
                    prelude,
                    out_ty,
                    before_out,
                    after_out,
                    eq_before_after,
                    motive_fn,
                    refl_before,
                )
                .ok()?
            }
        }
    };

    // Wrap unused precondition lambdas `fun (_ : req_p) => ...`.
    let mut pf = body_pf;
    for &req_p in req_props.iter().rev() {
        let (h_id, _) = env.mk_fresh_fvar(req_p);
        let abs = env.abstract_fvar(pf, h_id).ok()?;
        pf = env.mk_lam(req_p, abs);
    }

    // Abstract all parameter FVars into outer lambdas.
    for &(id, ty) in fvar_binders.iter().rev() {
        let abs = env.abstract_fvar(pf, id).ok()?;
        pf = env.mk_lam(ty, abs);
    }

    let used = fuel.saturating_sub(budget.fuel).max(1);
    Some((pf, budget.steps.max(1), used))
}

// =================================================================================================
// Unified In-Environment Goal Prover (Normalizer + Bool Split + Word/Nat Peeling + lean_auto)
// =================================================================================================

#[derive(Clone, Copy)]
struct LocalHyp {
    fvar_id: Option<u32>,
    expr: ExprId,
    ty: ExprId,
}

pub(crate) fn prove_goal_in_env<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    goal_ty: ExprId,
    opts: ProveOpts,
) -> InternalProve {
    let alloc = env.alloc();
    let mut budget = NormBudget::new(opts.fuel);
    // 1. Direct proof-producing solver (normalizer, And-split, Bool.rec, Word.rec + Nat.rec peeling).
    let direct = with alloc = alloc {
        let mut hyps = guard(Vec::new(), alloc);
        prove_open_goal(env, prelude, &mut hyps.0, goal_ty, &mut budget, 0, 0)
    };
    if let Some(pf) = direct {
        if verify_term_matches(env, pf, goal_ty) {
            let fuel_used = opts.fuel.saturating_sub(budget.fuel).max(1);
            return InternalProve::Proved {
                proof: pf,
                steps: budget.steps.max(1),
                fuel_used,
            };
        }
    }

    // 2. Fallback to deterministic seeded `lean_auto::auto_prove_portfolio`.
    match auto_prove_portfolio(env, goal_ty, opts.fuel, opts.seed, 4) {
        AutoOutcome::Proved(ap) => InternalProve::Proved {
            proof: ap.proof,
            steps: ap.tactic_steps.max(1),
            fuel_used: ap.fuel_used.max(1),
        },
        AutoOutcome::Failed(fail) => InternalProve::Open(OpenGoal {
            reason: fail.reason,
            fuel_used: fail.fuel_used,
            fuel_limit: fail.fuel_limit,
        }),
    }
}

fn prove_open_goal<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    hyps: &mut Vec<LocalHyp>,
    goal: ExprId,
    budget: &mut NormBudget,
    depth: u32,
    bool_splits: u32,
) -> Option<ExprId> using alloc: Alloc<'_> {
    if depth > 40 || !budget.tick() {
        return None;
    }

    // 0. Fast direct closures (`True`, `rfl`, direct hypothesis, absurd hypothesis).
    if let Some(pf) = try_close_directly(env, prelude, hyps.as_slice(), goal, budget) {
        return Some(pf);
    }

    let goal_w = env.whnf(goal).ok()?;

    // 1. Introduce `ForallE` binders (`∀ x : A, B` or `P → Q`).
    if let Expr::ForallE { binder_ty, body } = env.expr(goal_w) {
        let (fv_id, fv) = env.mk_fresh_fvar(binder_ty);
        let body_inst = env.instantiate(body, fv).ok()?;
        let mark = hyps.len();
        hyps.push(LocalHyp { fvar_id: Some(fv_id), expr: fv, ty: binder_ty });
        let res = prove_open_goal(env, prelude, hyps, body_inst, budget, depth + 1, bool_splits);
        hyps.truncate(mark);
        if let Some(sub_pf) = res {
            let abs = env.abstract_fvar(sub_pf, fv_id).ok()?;
            budget.steps = budget.steps.saturating_add(1);
            return Some(env.mk_lam(binder_ty, abs));
        }
        return None;
    }

    // 2. Unpack `And A B` goals.
    if let Some((a, b)) = decompose_and_expr(env, prelude, goal_w) {
        let pa = prove_open_goal(env, prelude, hyps, a, budget, depth + 1, bool_splits)?;
        let pb = prove_open_goal(env, prelude, hyps, b, budget, depth + 1, bool_splits)?;
        let intro = env.mk_const(prelude.and_intro, &[]);
        budget.steps = budget.steps.saturating_add(1);
        return Some(env.mk_apps(intro, &[a, b, pa, pb]));
    }

    // 3. Split conjunctive boolean goal `Eq Bool (bool_and A B) Bool.true` into `A = true` & `B = true`!
    if let Some((eq_ty, lhs, rhs)) = decompose_eq_expr(env, prelude, goal_w) {
        let bool_ty = env.mk_const(prelude.ty_bool, &[]);
        let b_true = cic_bool(env, prelude, true);
        if env.is_def_eq(eq_ty, bool_ty).unwrap_or(false)
            && env.is_def_eq(rhs, b_true).unwrap_or(false)
        {
            let lw = env.whnf(lhs).unwrap_or(lhs);
            let (lh, largs) = unpack_app(env, lw);
            let largs = largs.0.as_slice();
            if largs.len() == 2
                && matches!(env.expr(lh), Expr::Const { name, .. } if name == prelude.bool_and)
            {
                let a = largs[0];
                let b = largs[1];
                let ga = cic_eq(env, prelude, bool_ty, a, b_true).ok()?;
                let gb = cic_eq(env, prelude, bool_ty, b, b_true).ok()?;
                if let (Some(pa), Some(pb)) = (
                    prove_open_goal(env, prelude, hyps, ga, budget, depth + 1, bool_splits),
                    prove_open_goal(env, prelude, hyps, gb, budget, depth + 1, bool_splits),
                ) {
                    // Build `Eq Bool (bool_and a b) true` from `pa : a = true` and `pb : b = true`:
                    // `congr_arg (fun x => bool_and x b) pa : bool_and a b = bool_and true b (≡ b)`
                    // chained with `pb : b = true`!
                    let (x_id, x_fv) = env.mk_fresh_fvar(bool_ty);
                    let and_x_b = cic_app2(env, prelude.bool_and, x_fv, b);
                    let f_abs = env.abstract_fvar(and_x_b, x_id).ok()?;
                    let f_lam = env.mk_lam(bool_ty, f_abs);
                    let step1 = cic_congr_arg(env, prelude, bool_ty, f_lam, a, b_true, pa).ok()?;
                    let mid = cic_app2(env, prelude.bool_and, b_true, b);
                    if let Ok(full) =
                        cic_eq_trans(env, prelude, bool_ty, lhs, mid, b_true, step1, pb)
                    {
                        budget.steps = budget.steps.saturating_add(2);
                        return Some(full);
                    }
                }
            }
        }
    }

    // 4. `Word.rec` unpacking for any `Word`-typed local variable `w` when `Word` is a 1-ctor inductive.
    if let Some(pf) = try_unpack_word_var(env, prelude, hyps, goal, budget, depth, bool_splits) {
        return Some(pf);
    }

    // 5. Bounded `Nat.rec` peeling & 1-step `Nat.rec` structural induction on `Nat`-typed local variables!
    if let Some(pf) = try_nat_peel_or_induction(env, prelude, hyps, goal, budget, depth, bool_splits)
    {
        return Some(pf);
    }

    // 6. Finite `Bool.rec` case-splitting on `Bool`-typed local variables.
    if bool_splits < MAX_BOOL_SPLIT_DEPTH
        && let Some(pf) = try_bool_case_split(env, prelude, hyps, goal, budget, depth, bool_splits)
    {
        return Some(pf);
    }

    None
}

fn try_close_directly<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    hyps: &[LocalHyp],
    goal: ExprId,
    budget: &mut NormBudget,
) -> Option<ExprId> {
    let goal_w = env.whnf(goal).ok()?;

    // 1. `True` -> `True.intro`
    if matches!(env.expr(goal_w), Expr::Const { name, .. } if name == prelude.prop_true) {
        budget.steps = budget.steps.saturating_add(1);
        return Some(env.mk_const(prelude.true_intro, &[]));
    }

    // 2. Direct hypothesis match or `False` hypothesis or absurd constructor equality hypothesis.
    for &h in hyps {
        if env.is_def_eq(h.ty, goal).unwrap_or(false) {
            budget.steps = budget.steps.saturating_add(1);
            return Some(h.expr);
        }
        if let Ok(hw) = env.whnf(h.ty) {
            if matches!(env.expr(hw), Expr::Const { name, .. } if name == prelude.prop_false) {
                if let Ok(pf) = cic_false_elim(env, prelude, h.expr, goal) {
                    budget.steps = budget.steps.saturating_add(1);
                    return Some(pf);
                }
            }
            if let Some((eq_ty, l, r)) = decompose_eq_expr(env, prelude, hw) {
                if let Some(fp) = cic_ctor_ne_false(env, prelude, eq_ty, l, r, h.expr) {
                    if let Ok(pf) = cic_false_elim(env, prelude, fp, goal) {
                        budget.steps = budget.steps.saturating_add(2);
                        return Some(pf);
                    }
                }
                // Also handle `Word.mk (succ m) = Word.mk 0` via `congr_arg Word.val`!
                let word_ty = env.mk_const(prelude.ty_word, &[]);
                if env.is_def_eq(eq_ty, word_ty).unwrap_or(false) {
                    let val_c = env.mk_const(prelude.word_val, &[]);
                    let nat_ty = env.mk_const(prelude.ty_nat, &[]);
                    if let Ok(nat_eq) = cic_congr_arg(env, prelude, word_ty, val_c, l, r, h.expr) {
                        let vl = env.mk_app(val_c, l);
                        let vr = env.mk_app(val_c, r);
                        if let Some(fp) = cic_ctor_ne_false(env, prelude, nat_ty, vl, vr, nat_eq) {
                            if let Ok(pf) = cic_false_elim(env, prelude, fp, goal) {
                                budget.steps = budget.steps.saturating_add(3);
                                return Some(pf);
                            }
                        }
                    }
                }
            }
        }
    }

    // 3. `Eq α a b` closed by `is_def_eq`, Euclidean division lemmas, OR `normalize_with_proof`!
    if let Some((eq_ty, lhs, rhs)) = decompose_eq_expr(env, prelude, goal_w) {
        if env.is_def_eq(lhs, rhs).unwrap_or(false) {
            budget.steps = budget.steps.saturating_add(1);
            return cic_eq_refl(env, prelude, eq_ty, lhs).ok();
        }
        if let Some(pf) = try_close_euclidean_div(env, prelude, hyps, eq_ty, lhs, rhs, goal, budget)
        {
            return Some(pf);
        }
        if let (Some((nl, pf_l)), Some((nr, pf_r))) = (
            normalize_with_proof(env, prelude, lhs, budget, 0),
            normalize_with_proof(env, prelude, rhs, budget, 0),
        ) && env.is_def_eq(nl, nr).unwrap_or(false)
        {
            let pf_r_sym = cic_eq_symm(env, prelude, eq_ty, rhs, nr, pf_r).ok()?;
            if let Ok(full) = cic_eq_trans(env, prelude, eq_ty, lhs, nl, rhs, pf_l, pf_r_sym) {
                budget.steps = budget.steps.saturating_add(2);
                return Some(full);
            }
        }
    }

    None
}

/// Close `Eq Bool (Word.eq (Word.mul (Word.div a b) b) a) Bool.true` (or its symmetric
/// orientation `Word.eq a (Word.mul (Word.div a b) b)`) directly from a local hypothesis
/// `Eq Bool (Word.eq (Word.rem a b) 0) Bool.true` (or `Word.eq 0 (Word.rem a b)`) via
/// the kernel-checked zero-axiom theorem `Word.rem_zero_mul_div`.
fn try_close_euclidean_div<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    hyps: &[LocalHyp],
    eq_ty: ExprId,
    lhs: ExprId,
    rhs: ExprId,
    goal: ExprId,
    budget: &mut NormBudget,
) -> Option<ExprId> {
    let bool_ty = env.mk_const(prelude.ty_bool, &[]);
    let b_true = cic_bool(env, prelude, true);
    let w_zero = cic_word_lit(env, prelude, 0);
    if !env.is_def_eq(eq_ty, bool_ty).unwrap_or(false)
        || !env.is_def_eq(rhs, b_true).unwrap_or(false)
    {
        return None;
    }

    let (lh, largs) = unpack_app(env, lhs);
    let largs = largs.0.as_slice();
    if largs.len() != 2
        || !matches!(env.expr(lh), Expr::Const { name, .. } if name == prelude.word_eq)
    {
        return None;
    }

    // Match either `(Word.mul (Word.div a b) b, a)` or `(a, Word.mul (Word.div a b) b)`.
    let mut match_mul_div = |mul_side: ExprId, a_side: ExprId| -> Option<(ExprId, ExprId)> {
        let (mh, margs) = unpack_app(env, mul_side);
        let margs = margs.0.as_slice();
        if margs.len() != 2
            || !matches!(env.expr(mh), Expr::Const { name, .. } if name == prelude.word_mul)
        {
            return None;
        }
        let (dh, dargs) = unpack_app(env, margs[0]);
        let dargs = dargs.0.as_slice();
        if dargs.len() == 2
            && matches!(env.expr(dh), Expr::Const { name, .. } if name == prelude.word_div)
            && env.is_def_eq(dargs[0], a_side).unwrap_or(false)
            && env.is_def_eq(dargs[1], margs[1]).unwrap_or(false)
        {
            return Some((a_side, margs[1]));
        }
        None
    };

    let (a, b, swapped) = if let Some((a, b)) = match_mul_div(largs[0], largs[1]) {
        (a, b, false)
    } else if let Some((a, b)) = match_mul_div(largs[1], largs[0]) {
        (a, b, true)
    } else {
        return None;
    };

    // Find a matching `Word.eq (Word.rem a b) 0 = true` (or `Word.eq 0 (Word.rem a b) = true`) hyp.
    for &h in hyps {
        let Some((h_eq_ty, h_lhs, h_rhs)) = decompose_eq_expr(env, prelude, h.ty) else {
            continue;
        };
        if !env.is_def_eq(h_eq_ty, bool_ty).unwrap_or(false)
            || !env.is_def_eq(h_rhs, b_true).unwrap_or(false)
        {
            continue;
        }
        let (hh, hargs) = unpack_app(env, h_lhs);
        let hargs = hargs.0.as_slice();
        if hargs.len() != 2
            || !matches!(env.expr(hh), Expr::Const { name, .. } if name == prelude.word_eq)
        {
            continue;
        }

        let mut match_rem = |rem_side: ExprId, zero_side: ExprId| -> bool {
            if !env.is_def_eq(zero_side, w_zero).unwrap_or(false) {
                return false;
            }
            let (rh, rargs) = unpack_app(env, rem_side);
            let rargs = rargs.0.as_slice();
            rargs.len() == 2
                && matches!(env.expr(rh), Expr::Const { name, .. } if name == prelude.word_rem)
                && env.is_def_eq(rargs[0], a).unwrap_or(false)
                && env.is_def_eq(rargs[1], b).unwrap_or(false)
        };

        let h_rem_pf = if match_rem(hargs[0], hargs[1]) {
            h.expr
        } else if match_rem(hargs[1], hargs[0]) {
            let sym_c = env.mk_const(prelude.thm_word_eq_symm, &[]);
            env.mk_apps(sym_c, &[hargs[0], hargs[1], h.expr])
        } else {
            continue;
        };

        let thm_c = env.mk_const(prelude.thm_word_rem_zero_mul_div, &[]);
        let base_pf = env.mk_apps(thm_c, &[a, b, h_rem_pf]);
        let full_pf = if swapped {
            let div_ab = cic_app2(env, prelude.word_div, a, b);
            let mul_qb = cic_app2(env, prelude.word_mul, div_ab, b);
            let sym_c = env.mk_const(prelude.thm_word_eq_symm, &[]);
            env.mk_apps(sym_c, &[mul_qb, a, base_pf])
        } else {
            base_pf
        };
        if verify_term_matches(env, full_pf, goal) {
            budget.steps = budget.steps.saturating_add(1);
            return Some(full_pf);
        }
    }

    None
}

// =================================================================================================
// Finite `Bool.rec` Case-Splitting
// =================================================================================================

fn try_bool_case_split<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    hyps: &mut Vec<LocalHyp>,
    goal: ExprId,
    budget: &mut NormBudget,
    depth: u32,
    bool_splits: u32,
) -> Option<ExprId> using alloc: Alloc<'_> {
    let bool_ty = env.mk_const(prelude.ty_bool, &[]);
    let b_false = cic_bool(env, prelude, false);
    let b_true = cic_bool(env, prelude, true);

    // Find a `Bool`-typed local FVar occurring in `goal` or a hypothesis.
    let mut candidate: Option<(usize, u32, ExprId)> = None;
    for (i, h) in hyps.as_slice().iter().enumerate() {
        if let Some(fv_id) = h.fvar_id
            && env.is_def_eq(h.ty, bool_ty).unwrap_or(false)
        {
            candidate = Some((i, fv_id, h.expr));
            break;
        }
    }
    let (hyp_idx, fv_id, fv_expr) = candidate?;

    // Abstract ALL dependent hypotheses occurring after `hyp_idx` into the motive so substituting
    // `b = false` / `b = true` updates hypotheses too!
    let tail_hyps = collect_tail_hyps(env, hyps.as_slice(), hyp_idx + 1, fv_id);
    let tail_hyps = tail_hyps.0.as_slice();
    let full_goal = wrap_tail_hyps_as_arrows(env, tail_hyps, goal)?;

    let abs_goal = env.abstract_fvar(full_goal, fv_id).ok()?;
    let motive = env.mk_lam(bool_ty, abs_goal);
    let g_false = env.instantiate(abs_goal, b_false).ok()?;
    let g_true = env.instantiate(abs_goal, b_true).ok()?;

    let mut base_hyps = collect_split_base_hyps(hyps.as_slice(), tail_hyps, hyp_idx);

    let pf_false =
        prove_open_goal(env, prelude, &mut base_hyps.0, g_false, budget, depth + 1, bool_splits + 1)?;
    let pf_true =
        prove_open_goal(env, prelude, &mut base_hyps.0, g_true, budget, depth + 1, bool_splits + 1)?;

    let prop_lvl = env.level_zero();
    let rec_c = match env.decl_level_params(prelude.bool_rec).len() {
        1 => env.mk_const(prelude.bool_rec, &[prop_lvl]),
        _ => env.mk_const(prelude.bool_rec, &[]),
    };
    let false_is_first = matches!(
        env.decl_kind(prelude.bool_false),
        Some(DeclKind::Ctor { ctor_idx: 0, .. })
    );
    let (m0, m1) = if false_is_first { (pf_false, pf_true) } else { (pf_true, pf_false) };
    let mut pf = env.mk_apps(rec_c, &[motive, m0, m1, fv_expr]);
    for &(_, h_expr) in tail_hyps {
        pf = env.mk_app(pf, h_expr);
    }
    budget.steps = budget.steps.saturating_add(1);
    Some(pf)
}

// =================================================================================================
// `Word.rec` Unpacking & Bounded `Nat.rec` Peeling / Structural Induction
// =================================================================================================

fn find_recursor_for(env: &KernelEnv<'_>, ind_target: NameId) -> Option<NameId> {
    let names = env.decl_names();
    for &n in names.as_slice() {
        if let Some(DeclKind::Recursor { ind_name, .. }) = env.decl_kind(n)
            && ind_name == ind_target
        {
            return Some(n);
        }
    }
    None
}

fn try_unpack_word_var<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    hyps: &mut Vec<LocalHyp>,
    goal: ExprId,
    budget: &mut NormBudget,
    depth: u32,
    bool_splits: u32,
) -> Option<ExprId> using alloc: Alloc<'_> {
    let word_ty = env.mk_const(prelude.ty_word, &[]);
    let nat_ty = env.mk_const(prelude.ty_nat, &[]);
    let word_rec_n = find_recursor_for(env, prelude.ty_word)?;
    // Verify `Word.rec` is a 1-minor non-indexed recursor taking `(motive, mk_minor, w)`.
    let Some(DeclKind::Recursor { num_params: 0, num_indices: 0, num_motives: 1, num_minors: 1, .. }) =
        env.decl_kind(word_rec_n)
    else {
        return None;
    };

    let mut candidate: Option<(usize, u32, ExprId)> = None;
    for (i, h) in hyps.as_slice().iter().enumerate() {
        if let Some(fv_id) = h.fvar_id
            && env.is_def_eq(h.ty, word_ty).unwrap_or(false)
        {
            candidate = Some((i, fv_id, h.expr));
            break;
        }
    }
    let (hyp_idx, fv_id, fv_expr) = candidate?;

    let tail_hyps = collect_tail_hyps(env, hyps.as_slice(), hyp_idx + 1, fv_id);
    let tail_hyps = tail_hyps.0.as_slice();
    let full_goal = wrap_tail_hyps_as_arrows(env, tail_hyps, goal)?;

    let abs_goal = env.abstract_fvar(full_goal, fv_id).ok()?;
    let motive = env.mk_lam(word_ty, abs_goal);

    // Build `minor : ∀ (n : Nat), motive (Word.mk n)`
    let (n_id, n_fv) = env.mk_fresh_fvar(nat_ty);
    let mk_c = env.mk_const(prelude.word_mk, &[]);
    let w_n = env.mk_app(mk_c, n_fv);
    let sub_goal = env.instantiate(abs_goal, w_n).ok()?;

    let mut base_hyps = collect_split_base_hyps(hyps.as_slice(), tail_hyps, hyp_idx);
    base_hyps.0.push(LocalHyp { fvar_id: Some(n_id), expr: n_fv, ty: nat_ty });

    let sub_pf =
        prove_open_goal(env, prelude, &mut base_hyps.0, sub_goal, budget, depth + 1, bool_splits)?;
    let minor_abs = env.abstract_fvar(sub_pf, n_id).ok()?;
    let minor = env.mk_lam(nat_ty, minor_abs);

    let prop_lvl = env.level_zero();
    let rec_c = match env.decl_level_params(word_rec_n).len() {
        1 => env.mk_const(word_rec_n, &[prop_lvl]),
        _ => env.mk_const(word_rec_n, &[]),
    };
    let mut pf = env.mk_apps(rec_c, &[motive, minor, fv_expr]);
    for &(_, h_expr) in tail_hyps {
        pf = env.mk_app(pf, h_expr);
    }
    budget.steps = budget.steps.saturating_add(1);
    Some(pf)
}

fn try_nat_peel_or_induction<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    hyps: &mut Vec<LocalHyp>,
    goal: ExprId,
    budget: &mut NormBudget,
    depth: u32,
    bool_splits: u32,
) -> Option<ExprId> using alloc: Alloc<'_> {
    let nat_ty = env.mk_const(prelude.ty_nat, &[]);

    // Find a `Nat`-typed local FVar.
    let mut candidate: Option<(usize, u32, ExprId)> = None;
    for (i, h) in hyps.as_slice().iter().enumerate() {
        if let Some(fv_id) = h.fvar_id
            && env.is_def_eq(h.ty, nat_ty).unwrap_or(false)
        {
            candidate = Some((i, fv_id, h.expr));
            break;
        }
    }
    let (hyp_idx, fv_id, fv_expr) = candidate?;

    let tail_hyps = collect_tail_hyps(env, hyps.as_slice(), hyp_idx + 1, fv_id);
    let tail_hyps = tail_hyps.0.as_slice();
    let full_goal = wrap_tail_hyps_as_arrows(env, tail_hyps, goal)?;
    let abs_goal = env.abstract_fvar(full_goal, fv_id).ok()?;

    let mut base_hyps = collect_split_base_hyps(hyps.as_slice(), tail_hyps, hyp_idx);

    // Strategy A: Detect a small concrete bound `K <= MAX_PEEL_BOUND` in hypotheses on `fv_id`
    // and build a `K`-step peeled `Nat.rec` proof!
    let mut bound = detect_nat_peel_bound(env, prelude, hyps.as_slice(), fv_id);
    if bound.is_none() {
        // Also check if `goal` itself mentions a small concrete constant (e.g. `n >= 0`, `NonZero`).
        bound = detect_nat_peel_bound_in_expr(env, prelude, goal, fv_id);
    }

    if let Some(peel_k) = bound
        && peel_k <= MAX_PEEL_BOUND
    {
        if let Some(peel_fn_pf) =
            peel_nat_proof(env, prelude, &mut base_hyps.0, abs_goal, peel_k, budget, depth + 1, bool_splits)
        {
            let mut pf = env.mk_app(peel_fn_pf, fv_expr);
            for &(_, h_expr) in tail_hyps {
                pf = env.mk_app(pf, h_expr);
            }
            return Some(pf);
        }
    }

    // Strategy B: Direct 1-step structural `Nat.rec` induction (`P 0` and `∀ k, P k → P (succ k)`).
    if let Some(ind_pf) =
        try_nat_structural_induction(env, prelude, &mut base_hyps.0, abs_goal, budget, depth + 1, bool_splits)
    {
        let mut pf = env.mk_app(ind_pf, fv_expr);
        for &(_, h_expr) in tail_hyps {
            pf = env.mk_app(pf, h_expr);
        }
        return Some(pf);
    }

    None
}

/// Build a closed proof of `∀ (n : Nat), body_abs[0 := n]` by peeling `peel_k` concrete cases
/// (`0, 1, ..., peel_k - 1`) via `Nat.rec`, then discharging the universal tail `∀ m, body_abs[0 := succ^peel_k m]`.
fn peel_nat_proof<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    base_hyps: &mut Vec<LocalHyp>,
    body_abs: ExprId,
    peel_k: u32,
    budget: &mut NormBudget,
    depth: u32,
    bool_splits: u32,
) -> Option<ExprId> using alloc: Alloc<'_> {
    let nat_ty = env.mk_const(prelude.ty_nat, &[]);
    let zero_c = env.mk_const(prelude.nat_zero, &[]);
    let succ_c = env.mk_const(prelude.nat_succ, &[]);

    if peel_k == 0 {
        // Tail case: `∀ m : Nat, body_abs[0 := m]` — prove directly (usually `ex falso` from
        // `blt (succ^K m) K = false = true`, or `rfl` for lower-bound conclusions like `NonZero`!).
        let (m_id, m_fv) = env.mk_fresh_fvar(nat_ty);
        let inst = env.instantiate(body_abs, m_fv).ok()?;
        let mark = base_hyps.len();
        base_hyps.push(LocalHyp { fvar_id: None, expr: m_fv, ty: nat_ty });
        let pf_m = prove_open_goal(env, prelude, base_hyps, inst, budget, depth + 1, bool_splits);
        base_hyps.truncate(mark);
        if let Some(pm) = pf_m {
            let abs = env.abstract_fvar(pm, m_id).ok()?;
            return Some(env.mk_lam(nat_ty, abs));
        }
        // Try 1-step structural induction on the tail `m` (e.g., `∀ m, m + 1 > m`).
        if let Some(ind) =
            try_nat_structural_induction(env, prelude, base_hyps, body_abs, budget, depth + 1, bool_splits)
        {
            return Some(ind);
        }
        return None;
    }

    // Zero case: `body_abs[0 := Nat.zero]`
    let g_zero = env.instantiate(body_abs, zero_c).ok()?;
    let pf_zero = prove_open_goal(env, prelude, base_hyps, g_zero, budget, depth + 1, bool_splits)?;

    // Shifted successor body: `body_succ(m) := body_abs[0 := Nat.succ m]`
    let (m_id, m_fv) = env.mk_fresh_fvar(nat_ty);
    let succ_m = env.mk_app(succ_c, m_fv);
    let body_succ_open = env.instantiate(body_abs, succ_m).ok()?;
    let body_succ_abs = env.abstract_fvar(body_succ_open, m_id).ok()?;

    // Recursively build `tail_fn : ∀ (m : Nat), body_abs[0 := Nat.succ m]`.
    // Keep search `depth` unchanged across linear peel steps (`peel_k` is bounded by `MAX_PEEL_BOUND`).
    let tail_fn = peel_nat_proof(
        env,
        prelude,
        base_hyps,
        body_succ_abs,
        peel_k - 1,
        budget,
        depth,
        bool_splits,
    )?;

    // Build `succ_minor : ∀ (m : Nat) (_ih : motive m), motive (Nat.succ m) := fun m _ => tail_fn m`
    let motive = env.mk_lam(nat_ty, body_abs);
    let (k_id, k_fv) = env.mk_fresh_fvar(nat_ty);
    let ih_ty = env.instantiate(body_abs, k_fv).ok()?;
    let (ih_id, _) = env.mk_fresh_fvar(ih_ty);
    let tail_k = env.mk_app(tail_fn, k_fv);
    let inner_abs = env.abstract_fvar(tail_k, ih_id).ok()?;
    let inner_lam = env.mk_lam(ih_ty, inner_abs);
    let succ_abs = env.abstract_fvar(inner_lam, k_id).ok()?;
    let succ_minor = env.mk_lam(nat_ty, succ_abs);

    let prop_lvl = env.level_zero();
    let rec_c = match env.decl_level_params(prelude.nat_rec).len() {
        1 => env.mk_const(prelude.nat_rec, &[prop_lvl]),
        _ => env.mk_const(prelude.nat_rec, &[]),
    };
    budget.steps = budget.steps.saturating_add(1);
    Some(env.mk_apps(rec_c, &[motive, pf_zero, succ_minor]))
}

fn try_nat_structural_induction<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    base_hyps: &mut Vec<LocalHyp>,
    body_abs: ExprId,
    budget: &mut NormBudget,
    depth: u32,
    bool_splits: u32,
) -> Option<ExprId> using alloc: Alloc<'_> {
    let nat_ty = env.mk_const(prelude.ty_nat, &[]);
    let zero_c = env.mk_const(prelude.nat_zero, &[]);
    let succ_c = env.mk_const(prelude.nat_succ, &[]);

    let g_zero = env.instantiate(body_abs, zero_c).ok()?;
    let pf_zero = prove_open_goal(env, prelude, base_hyps, g_zero, budget, depth + 1, bool_splits)?;

    let (k_id, k_fv) = env.mk_fresh_fvar(nat_ty);
    let ih_ty = env.instantiate(body_abs, k_fv).ok()?;
    let (ih_id, ih_fv) = env.mk_fresh_fvar(ih_ty);
    let succ_k = env.mk_app(succ_c, k_fv);
    let g_succ = env.instantiate(body_abs, succ_k).ok()?;

    let mark = base_hyps.len();
    base_hyps.push(LocalHyp { fvar_id: None, expr: k_fv, ty: nat_ty });
    base_hyps.push(LocalHyp { fvar_id: None, expr: ih_fv, ty: ih_ty });
    let pf_succ = prove_open_goal(env, prelude, base_hyps, g_succ, budget, depth + 1, bool_splits);
    base_hyps.truncate(mark);
    let pf_succ = pf_succ?;

    let inner_abs = env.abstract_fvar(pf_succ, ih_id).ok()?;
    let inner_lam = env.mk_lam(ih_ty, inner_abs);
    let succ_abs = env.abstract_fvar(inner_lam, k_id).ok()?;
    let succ_minor = env.mk_lam(nat_ty, succ_abs);
    let motive = env.mk_lam(nat_ty, body_abs);

    let prop_lvl = env.level_zero();
    let rec_c = match env.decl_level_params(prelude.nat_rec).len() {
        1 => env.mk_const(prelude.nat_rec, &[prop_lvl]),
        _ => env.mk_const(prelude.nat_rec, &[]),
    };
    budget.steps = budget.steps.saturating_add(2);
    Some(env.mk_apps(rec_c, &[motive, pf_zero, succ_minor]))
}

/// Inspect hypotheses to detect a concrete small `Nat` peel bound (`<= MAX_PEEL_BOUND`) for `fv_id`.
fn detect_nat_peel_bound<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    hyps: &[LocalHyp],
    fv_id: u32,
) -> Option<u32> {
    let mut best: Option<u32> = None;
    for &h in hyps {
        if let Some(k) = detect_nat_peel_bound_in_expr(env, prelude, h.ty, fv_id) {
            best = Some(best.map_or(k, |prev| prev.max(k)));
        }
    }
    best
}

fn detect_nat_peel_bound_in_expr<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    expr: ExprId,
    fv_id: u32,
) -> Option<u32> {
    let mut best: Option<u32> = None;
    let w = env.whnf(expr).unwrap_or(expr);
    scan_bound_expr(env, prelude, expr, fv_id, &mut best, 0);
    if w != expr {
        scan_bound_expr(env, prelude, w, fv_id, &mut best, 0);
    }
    best
}

fn extract_concrete_nat(env: &KernelEnv<'_>, mut e: ExprId, prelude: &Prelude) -> Option<u32> {
    let mut count = 0u32;
    loop {
        if count > MAX_PEEL_BOUND + 4 {
            return None;
        }
        match env.expr(e) {
            Expr::Lit(Literal::Nat(n)) => {
                let small = u32::try_from(n).ok()?;
                return count.checked_add(small);
            }
            Expr::Const { name, .. } if name == prelude.nat_zero => return Some(count),
            Expr::App(f, a) => match env.expr(f) {
                Expr::Const { name, .. } if name == prelude.nat_succ => {
                    count = count.saturating_add(1);
                    e = a;
                }
                Expr::Const { name, .. } if name == prelude.word_mk => {
                    e = a;
                }
                _ => return None,
            },
            _ => return None,
        }
    }
}

fn is_var_or_word_of(env: &KernelEnv<'_>, e: ExprId, fv_id: u32, prelude: &Prelude) -> bool {
    match env.expr(e) {
        Expr::FVar { id, .. } => id == fv_id,
        Expr::App(f, a) => {
            matches!(env.expr(f), Expr::Const { name, .. } if name == prelude.word_mk || name == prelude.word_val)
                && is_var_or_word_of(env, a, fv_id, prelude)
        }
        _ => false,
    }
}

fn scan_bound_expr<'a>(
    env: &KernelEnv<'a>,
    prelude: &Prelude,
    e: ExprId,
    fv_id: u32,
    best: &mut Option<u32>,
    depth: u32,
) {
    if depth > 24 {
        return;
    }
    let (head, args) = unpack_app(env, e);
    let args = args.0.as_slice();
    if args.len() == 2
        && let Expr::Const { name, .. } = env.expr(head)
    {
        let a = args[0];
        let b = args[1];
        let mut record = |k: u32| {
            if k <= MAX_PEEL_BOUND {
                *best = Some(best.map_or(k, |prev| prev.max(k)));
            }
        };

        // `x < K` or `K > x` -> peel `K`
        if name == prelude.nat_blt || name == prelude.word_lt {
            if is_var_or_word_of(env, a, fv_id, prelude)
                && let Some(k) = extract_concrete_nat(env, b, prelude)
            {
                record(k);
            }
            if is_var_or_word_of(env, b, fv_id, prelude)
                && let Some(k) = extract_concrete_nat(env, a, prelude)
            {
                record(k.saturating_add(1));
            }
        }
        // `x <= K` or `K >= x` -> peel `K + 1`; `L <= x` -> peel `L`
        if name == prelude.nat_ble || name == prelude.word_le {
            if is_var_or_word_of(env, a, fv_id, prelude)
                && let Some(k) = extract_concrete_nat(env, b, prelude)
            {
                record(k.saturating_add(1));
            }
            if is_var_or_word_of(env, b, fv_id, prelude)
                && let Some(k) = extract_concrete_nat(env, a, prelude)
            {
                record(k);
            }
        }
        // `x > L` -> peel `L + 1`; `K > x` -> peel `K`
        if name == prelude.word_gt {
            if is_var_or_word_of(env, a, fv_id, prelude)
                && let Some(k) = extract_concrete_nat(env, b, prelude)
            {
                record(k.saturating_add(1));
            }
            if is_var_or_word_of(env, b, fv_id, prelude)
                && let Some(k) = extract_concrete_nat(env, a, prelude)
            {
                record(k);
            }
        }
        // `x >= L` -> peel `L`; `K >= x` -> peel `K + 1`
        if name == prelude.word_ge {
            if is_var_or_word_of(env, a, fv_id, prelude)
                && let Some(k) = extract_concrete_nat(env, b, prelude)
            {
                record(k);
            }
            if is_var_or_word_of(env, b, fv_id, prelude)
                && let Some(k) = extract_concrete_nat(env, a, prelude)
            {
                record(k.saturating_add(1));
            }
        }
        // `x == K` / `x != K` -> peel `K + 1`
        if name == prelude.nat_beq || name == prelude.word_eq || name == prelude.word_ne {
            if is_var_or_word_of(env, a, fv_id, prelude)
                && let Some(k) = extract_concrete_nat(env, b, prelude)
            {
                record(k.saturating_add(1));
            }
            if is_var_or_word_of(env, b, fv_id, prelude)
                && let Some(k) = extract_concrete_nat(env, a, prelude)
            {
                record(k.saturating_add(1));
            }
        }
    }

    match env.expr(e) {
        Expr::App(f, a) => {
            scan_bound_expr(env, prelude, f, fv_id, best, depth + 1);
            scan_bound_expr(env, prelude, a, fv_id, best, depth + 1);
        }
        Expr::ForallE { binder_ty, body } | Expr::Lam { binder_ty, body } => {
            scan_bound_expr(env, prelude, binder_ty, fv_id, best, depth + 1);
            scan_bound_expr(env, prelude, body, fv_id, best, depth + 1);
        }
        _ => {}
    }
}

fn expr_mentions_fvar(env: &KernelEnv<'_>, e: ExprId, target: u32, depth: u32) -> bool {
    if depth > 64 {
        return true;
    }
    match env.expr(e) {
        Expr::FVar { id, .. } => id == target,
        Expr::BVar(_) | Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => false,
        Expr::App(f, a) => {
            expr_mentions_fvar(env, f, target, depth + 1)
                || expr_mentions_fvar(env, a, target, depth + 1)
        }
        Expr::Lam { binder_ty, body } | Expr::ForallE { binder_ty, body } => {
            expr_mentions_fvar(env, binder_ty, target, depth + 1)
                || expr_mentions_fvar(env, body, target, depth + 1)
        }
        Expr::LetE { ty, val, body } => {
            expr_mentions_fvar(env, ty, target, depth + 1)
                || expr_mentions_fvar(env, val, target, depth + 1)
                || expr_mentions_fvar(env, body, target, depth + 1)
        }
        Expr::Proj { expr: inner, .. } => expr_mentions_fvar(env, inner, target, depth + 1),
    }
}

fn collect_tail_hyps<'a>(
    env: &KernelEnv<'_>,
    hyps: &[LocalHyp],
    start: usize,
    fv_id: u32,
) -> Guarded<'a, Vec<(usize, ExprId)>> using alloc: Alloc<'a> {
    let mut out = guard(Vec::new(), alloc);
    for (i, h) in hyps.iter().enumerate().skip(start) {
        if expr_mentions_fvar(env, h.ty, fv_id, 0) {
            out.0.push((i, h.expr));
        }
    }
    out
}

fn collect_split_base_hyps<'a>(
    hyps: &[LocalHyp],
    tail_hyps: &[(usize, ExprId)],
    split_idx: usize,
) -> Guarded<'a, Vec<LocalHyp>> using alloc: Alloc<'a> {
    let mut out = guard(Vec::new(), alloc);
    for (i, &hyp) in hyps.iter().enumerate() {
        if i != split_idx && !tail_hyps.iter().any(|&(ti, _)| ti == i) {
            out.0.push(hyp);
        }
    }
    out
}

fn wrap_tail_hyps_as_arrows<'a>(
    env: &mut KernelEnv<'a>,
    tail: &[(usize, ExprId)],
    mut goal: ExprId,
) -> Option<ExprId> {
    for &(_, h_expr) in tail.iter().rev() {
        let h_ty = env.infer_type(h_expr).ok()?;
        goal = env.mk_arrow(h_ty, goal).ok()?;
    }
    Some(goal)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cic_ir::{CicTy, CicUnOp};

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn refutes_false_theorem_x_gt_x() {
        let a = alloc();
        let mut f = CicFn::new_in("grows", CicTy::Bool, a);
        let x = f.add_param("x", CicTy::Int(32));
        let px = f.push_expr(CicExpr::Param(x));
        let gt = f.push_expr(CicExpr::BinOp { op: CicBinOp::Gt, lhs: px, rhs: px });
        f.set_body(gt);
        f.set_theorem(true);

        match prove_fn(&f, ProveOpts::default_fast(), a) {
            ProveVerdict::Refuted(ce) => {
                assert_eq!(ce.output, crate::cic_ir::EvalVal::Bool(false));
            }
            other => panic!("expected Refuted for x > x, got {other:?}"),
        }
    }

    #[test]
    fn flags_vacuous_precondition() {
        let a = alloc();
        let mut f = CicFn::new_in("impossible_req", CicTy::Uint(64), a);
        let x = f.add_param("x", CicTy::Uint(64));
        let px = f.push_expr(CicExpr::Param(x));
        let ten = f.push_expr(CicExpr::UintLit(10));
        let five = f.push_expr(CicExpr::UintLit(5));
        let gt10 = f.push_expr(CicExpr::BinOp { op: CicBinOp::Gt, lhs: px, rhs: ten });
        let lt5 = f.push_expr(CicExpr::BinOp { op: CicBinOp::Lt, lhs: px, rhs: five });
        let req = f.push_expr(CicExpr::BinOp { op: CicBinOp::And, lhs: gt10, rhs: lt5 });
        f.add_requires(req);
        f.set_body(px);

        match prove_fn(&f, ProveOpts::default_fast(), a) {
            ProveVerdict::Vacuous { .. } => {}
            other => panic!("expected Vacuous for x > 10 && x < 5, got {other:?}"),
        }
    }

    #[test]
    fn proves_bounded_contract_with_fresh_kernel_round_trip() {
        let a = alloc();
        let mut f = CicFn::new_in("inc_small", CicTy::Nat, a);
        let x = f.add_param("x", CicTy::Nat);
        let px = f.push_expr(CicExpr::Param(x));
        let ten = f.push_expr(CicExpr::UintLit(10));
        let one = f.push_expr(CicExpr::UintLit(1));
        let req = f.push_expr(CicExpr::BinOp { op: CicBinOp::Lt, lhs: px, rhs: ten });
        let body = f.push_expr(CicExpr::BinOp { op: CicBinOp::Add, lhs: px, rhs: one });
        let res = f.push_expr(CicExpr::Result);
        let ens = f.push_expr(CicExpr::BinOp { op: CicBinOp::Gt, lhs: res, rhs: px });
        f.add_requires(req);
        f.set_body(body);
        f.add_ensures(ens);

        match prove_fn(&f, ProveOpts::default_fast(), a) {
            ProveVerdict::Proved(cert) => {
                assert!(cert.round_trip_verified, "must pass fresh-kernel .export round-trip");
                assert!(cert.axioms.is_empty(), "must use zero axioms");
                assert!(!cert.export_text.is_empty());
            }
            other => panic!("expected Proved for requires x < 10 ensures x + 1 > x, got {other:?}"),
        }
    }

    #[test]
    fn proves_algebraic_bitwise_select_and_ub_refinements() {
        let a = alloc();

        // 1. x + 0 == x
        let mut b1 = CicFn::new_in("add_zero_before", CicTy::Uint(64), a);
        let x1 = b1.add_param("x", CicTy::Uint(64));
        let px1 = b1.push_expr(CicExpr::Param(x1));
        let z1 = b1.push_expr(CicExpr::UintLit(0));
        let add0 = b1.push_expr(CicExpr::BinOp { op: CicBinOp::Add, lhs: px1, rhs: z1 });
        b1.set_body(add0);

        let mut a1 = CicFn::new_in("add_zero_after", CicTy::Uint(64), a);
        let x1a = a1.add_param("x", CicTy::Uint(64));
        let px1a = a1.push_expr(CicExpr::Param(x1a));
        a1.set_body(px1a);

        match prove_refinement("add_zero", &b1, &a1, ProveOpts::default_fast(), a) {
            ProveVerdict::Proved(c) => {
                assert!(c.round_trip_verified);
                assert!(c.axioms.is_empty());
            }
            other => panic!("x + 0 == x failed: {other:?}"),
        }

        // 2. x ^ x == 0
        let mut b2 = CicFn::new_in("xor_self_before", CicTy::Uint(64), a);
        let x2 = b2.add_param("x", CicTy::Uint(64));
        let px2 = b2.push_expr(CicExpr::Param(x2));
        let xself = b2.push_expr(CicExpr::BinOp { op: CicBinOp::BitXor, lhs: px2, rhs: px2 });
        b2.set_body(xself);

        let mut a2 = CicFn::new_in("xor_self_after", CicTy::Uint(64), a);
        let _x2a = a2.add_param("x", CicTy::Uint(64));
        let z2 = a2.push_expr(CicExpr::UintLit(0));
        a2.set_body(z2);

        match prove_refinement("xor_self", &b2, &a2, ProveOpts::default_fast(), a) {
            ProveVerdict::Proved(c) => {
                assert!(c.round_trip_verified);
                assert!(c.axioms.is_empty());
            }
            other => panic!("x ^ x == 0 failed: {other:?}"),
        }

        // 3. x + y == y + x
        let mut b3 = CicFn::new_in("add_comm_before", CicTy::Uint(64), a);
        let x3 = b3.add_param("x", CicTy::Uint(64));
        let y3 = b3.add_param("y", CicTy::Uint(64));
        let px3 = b3.push_expr(CicExpr::Param(x3));
        let py3 = b3.push_expr(CicExpr::Param(y3));
        let xy = b3.push_expr(CicExpr::BinOp { op: CicBinOp::Add, lhs: px3, rhs: py3 });
        b3.set_body(xy);

        let mut a3 = CicFn::new_in("add_comm_after", CicTy::Uint(64), a);
        let x3a = a3.add_param("x", CicTy::Uint(64));
        let y3a = a3.add_param("y", CicTy::Uint(64));
        let px3a = a3.push_expr(CicExpr::Param(x3a));
        let py3a = a3.push_expr(CicExpr::Param(y3a));
        let yx = a3.push_expr(CicExpr::BinOp { op: CicBinOp::Add, lhs: py3a, rhs: px3a });
        a3.set_body(yx);

        match prove_refinement("add_comm", &b3, &a3, ProveOpts::default_fast(), a) {
            ProveVerdict::Proved(c) => {
                assert!(c.round_trip_verified);
                assert!(c.axioms.is_empty());
            }
            other => panic!("x + y == y + x failed: {other:?}"),
        }

        // 4. select(c, a, a) == a
        let mut b4 = CicFn::new_in("sel_same_before", CicTy::Uint(64), a);
        let c4 = b4.add_param("c", CicTy::Bool);
        let v4 = b4.add_param("v", CicTy::Uint(64));
        let pc4 = b4.push_expr(CicExpr::Param(c4));
        let pv4 = b4.push_expr(CicExpr::Param(v4));
        let sel = b4.push_expr(CicExpr::Select { cond: pc4, then_val: pv4, else_val: pv4 });
        b4.set_body(sel);

        let mut a4 = CicFn::new_in("sel_same_after", CicTy::Uint(64), a);
        let _c4a = a4.add_param("c", CicTy::Bool);
        let v4a = a4.add_param("v", CicTy::Uint(64));
        let pv4a = a4.push_expr(CicExpr::Param(v4a));
        a4.set_body(pv4a);

        match prove_refinement("select_same", &b4, &a4, ProveOpts::default_fast(), a) {
            ProveVerdict::Proved(c) => {
                assert!(c.round_trip_verified);
                assert!(c.axioms.is_empty());
            }
            other => panic!("select(c, a, a) == a failed: {other:?}"),
        }

        // 5. after refines Ub
        let mut b5 = CicFn::new_in("ub_before", CicTy::Uint(64), a);
        let _x5 = b5.add_param("x", CicTy::Uint(64));
        let ub5 = b5.push_expr(CicExpr::Ub);
        b5.set_body(ub5);

        let mut a5 = CicFn::new_in("ub_after", CicTy::Uint(64), a);
        let x5a = a5.add_param("x", CicTy::Uint(64));
        let px5a = a5.push_expr(CicExpr::Param(x5a));
        let neg = a5.push_expr(CicExpr::UnOp { op: CicUnOp::Neg, arg: px5a });
        a5.set_body(neg);

        match prove_refinement("refine_ub", &b5, &a5, ProveOpts::default_fast(), a) {
            ProveVerdict::Proved(c) => {
                assert!(c.round_trip_verified);
                assert!(c.axioms.is_empty());
            }
            other => panic!("after refines Ub failed: {other:?}"),
        }
    }

    #[test]
    fn proves_param_non_zero_and_in_range() {
        let a = alloc();

        // requires x >= 1 => NonZero(x)
        let mut f_nz = CicFn::new_in("div_by_pos", CicTy::Uint(64), a);
        let x = f_nz.add_param("x", CicTy::Uint(64));
        let px = f_nz.push_expr(CicExpr::Param(x));
        let one = f_nz.push_expr(CicExpr::UintLit(1));
        let ge1 = f_nz.push_expr(CicExpr::BinOp { op: CicBinOp::Ge, lhs: px, rhs: one });
        f_nz.add_requires(ge1);
        f_nz.set_body(px);

        match prove_param_refinement(&f_nz, 0, ParamFactKind::NonZero, ProveOpts::default_fast(), a)
        {
            ProveVerdict::Proved(c) => {
                assert!(c.round_trip_verified);
                assert!(c.axioms.is_empty());
            }
            other => panic!("expected NonZero proved, got {other:?}"),
        }

        // requires x >= 5 && x <= 10 => InRange { lo: 1, hi: 20 }
        let mut f_rng = CicFn::new_in("bounded_param", CicTy::Uint(64), a);
        let x2 = f_rng.add_param("x", CicTy::Uint(64));
        let px2 = f_rng.push_expr(CicExpr::Param(x2));
        let five = f_rng.push_expr(CicExpr::UintLit(5));
        let ten = f_rng.push_expr(CicExpr::UintLit(10));
        let ge5 = f_rng.push_expr(CicExpr::BinOp { op: CicBinOp::Ge, lhs: px2, rhs: five });
        let le10 = f_rng.push_expr(CicExpr::BinOp { op: CicBinOp::Le, lhs: px2, rhs: ten });
        let both = f_rng.push_expr(CicExpr::BinOp { op: CicBinOp::And, lhs: ge5, rhs: le10 });
        f_rng.add_requires(both);
        f_rng.set_body(px2);

        match prove_param_refinement(
            &f_rng,
            0,
            ParamFactKind::InRange { lo: 1, hi: 20 },
            ProveOpts::default_fast(),
            a,
        ) {
            ProveVerdict::Proved(c) => {
                assert!(c.round_trip_verified);
                assert!(c.axioms.is_empty());
            }
            other => panic!("expected InRange proved, got {other:?}"),
        }
    }
}
