//! Self-Certifying LIR Optimizer (`blaze_lir::simplify::certified_opt`).
//!
//! Runs Blaze's real LIR optimization pipeline ([`apply_semantic_proofs`] followed by
//! [`aegraph_optimize`]) and immediately validates `(original, optimized)` via the exact
//! 2's-complement Bitvector CDCL+LRAT + `BLAZE-PCC-V1` translation validator
//! ([`super::cert_validate::validate_pass_bv_lrat_with_proofs`]), removing the entire optimizer
//! from the Trusted Computing Base (Rule 74: verify-once).
//!
//! Also provides [`verify_optimizer_rewrite_suite`] and [`verify_optimizer_rewrite_suite_for_width`],
//! which formally certify core 2's-complement algebraic, bitwise, shift, select, and min/max LIR
//! rewrite rules across ALL scalar integer widths (`i8`, `i16`, `i32`, `i64`) and verify planted
//! subtle 2's-complement miscompilation controls are caught with exact counterexamples at every
//! width.
//!
//! Pure sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, deterministic, explicit allocator only.

use core::alloc::Allocator;
use core::fmt::Write as _;

use blaze_cert::bv_lrat::{BvCounterexample, BvOpts};
use blaze_cert::pcc::{VerifiedArtifact, serialize_envelope};
use blaze_own::{AString, AVec, Alloc, Vec, format_in};

use super::{
    SimplifyError,
    cert_validate::{
        BvTranslationCert, BvTranslationVerdict, validate_pass_bv_lrat,
        validate_pass_bv_lrat_with_proofs,
    },
    egraph::aegraph_optimize,
    semproof::{CertifiedParamProof, ParamProof, SemProofStats, apply_semantic_proofs},
};
use crate::{
    BlockKind, BuildError, Builder, Flags, Full, Func, IntCond, Op, Ty, Value, View,
    builder::{Param, Variadic},
    func::Conv,
};

/// Certified output of [`optimize_and_certify`], pairing the optimized LIR with its
/// cryptographically sealed `BLAZE-PCC-V1` / Bitvector LRAT translation certificate.
#[derive(Debug)]
pub struct CertifiedOptResult<'a, A: Allocator> {
    pub func: Func<A>,
    pub cert: BvTranslationCert<'a>,
    pub stats: SemProofStats,
}

/// Verdict returned by [`optimize_and_certify`].
#[derive(Debug)]
pub enum CertifiedOptVerdict<'a, A: Allocator> {
    /// Optimizer ran AND the exact 2's-complement BitVec LRAT + `BLAZE-PCC-V1` checker
    /// independently proved `optimized` refines `original` across all `2^64` inputs.
    Certified(CertifiedOptResult<'a, A>),
    /// Optimizer produced a miscompilation — caught with an exact bit-level counterexample.
    Miscompiled { func: Func<A>, counterexample: BvCounterexample<'a> },
    /// Optimizer ran, but verification refused or exceeded the conflict budget.
    Unverified { func: Func<A>, reason: AString<'a> },
}

impl<A: Allocator> CertifiedOptVerdict<'_, A> {
    /// `true` iff optimization was independently certified by the BitVec LRAT + `BLAZE-PCC-V1` gate.
    #[inline]
    pub fn is_certified(&self) -> bool {
        matches!(self, CertifiedOptVerdict::Certified(_))
    }

    /// `true` iff the exact bitvector checker refuted the optimization with a counterexample.
    #[inline]
    pub fn is_miscompiled(&self) -> bool {
        matches!(self, CertifiedOptVerdict::Miscompiled { .. })
    }
}

/// Runs Blaze's real optimizer pipeline ([`apply_semantic_proofs`] + [`aegraph_optimize`]) and
/// immediately validates `(original, optimized)` via [`validate_pass_bv_lrat_with_proofs`],
/// removing the entire optimizer from the Trusted Computing Base.
pub fn optimize_and_certify<'a, A: Allocator + Copy>(
    pass_name: &str,
    original: View<'_>,
    proofs: &[CertifiedParamProof<'a>],
    opts: BvOpts,
    lir_alloc: A,
    cert_alloc: Alloc<'a>,
) -> Result<CertifiedOptVerdict<'a, A>, SimplifyError> {
    let scratch_allocator = blaze_own::Erased::new(lir_alloc);
    let scratch_alloc = scratch_allocator.handle();
    let mut raw_proofs = blaze_own::LinearGuard::new(
        with alloc = scratch_alloc { blaze_own::cap::Vec::with_capacity(proofs.len()) },
        move |v: blaze_own::cap::Vec<ParamProof>| with alloc = scratch_alloc { v.free() },
    );
    for certified in proofs {
        let param_proof = certified.param_proof();
        with alloc = scratch_alloc { raw_proofs.push(param_proof) };
    }

    let sem_out = apply_semantic_proofs(original, &raw_proofs, |_| false, lir_alloc)?;
    let opt_out = aegraph_optimize(sem_out.func.view(), lir_alloc)?;

    let verdict = validate_pass_bv_lrat_with_proofs(
        pass_name,
        original,
        opt_out.func.view(),
        &raw_proofs,
        opts,
        cert_alloc,
    );

    match verdict {
        BvTranslationVerdict::Certified(cert) => {
            Ok(CertifiedOptVerdict::Certified(CertifiedOptResult {
                func: opt_out.func,
                cert,
                stats: sem_out.stats,
            }))
        }
        BvTranslationVerdict::Miscompiled(counterexample) => {
            Ok(CertifiedOptVerdict::Miscompiled { func: opt_out.func, counterexample })
        }
        BvTranslationVerdict::BudgetExceeded { conflicts } => {
            let reason = format_in!(
                cert_alloc,
                "bv-lrat conflict budget exceeded for `{pass_name}` after {conflicts} conflicts"
            );
            Ok(CertifiedOptVerdict::Unverified { func: opt_out.func, reason })
        }
        BvTranslationVerdict::Refused { reason } => {
            Ok(CertifiedOptVerdict::Unverified { func: opt_out.func, reason })
        }
    }
}

/// Certification report for one LIR rewrite rule or planted miscompilation control in
/// [`verify_optimizer_rewrite_suite`].
#[derive(Debug)]
pub struct RewriteRuleReport<'a> {
    pub name: AString<'a>,
    pub is_planted_control: bool,
    pub passed: bool,
    pub summary: AString<'a>,
    pub verified: Option<VerifiedArtifact<'a>>,
    pub pcc_wire: Option<AString<'a>>,
}

fn format_counterexample<'a>(
    prefix: &str,
    ce: &BvCounterexample<'_>,
    alloc: Alloc<'a>,
) -> AString<'a> {
    let mut out = format_in!(alloc, "{prefix}: counterexample [");
    let mut first = true;
    for (name, width, val) in ce.bv_values.as_slice() {
        if !first {
            out.push_str(", ");
        }
        first = false;
        let _ = write!(&mut out, "{}:bv{}=0x{:x}", name.as_str(), width, val);
    }
    for (name, val) in ce.bool_values.as_slice() {
        if !first {
            out.push_str(", ");
        }
        first = false;
        let _ = write!(&mut out, "{}:bool={}", name.as_str(), val);
    }
    out.push(']');
    out
}

fn build_lir_fn<'a>(
    params: &[Ty],
    ret: Ty,
    alloc: Alloc<'a>,
    body: impl FnOnce(&mut Builder<Alloc<'a>, Full>, &[Value]),
) -> Result<Func<Alloc<'a>>, BuildError> {
    let mut b = Builder::<Alloc<'a>, Full>::new_in(64, alloc);
    let mut sig_params = blaze_own::LinearGuard::new(
        with alloc = alloc { blaze_own::cap::Vec::with_capacity(params.len()) },
        move |v: blaze_own::cap::Vec<Param>| with alloc = alloc { v.free() },
    );
    for &ty in params {
        with alloc = alloc { sig_params.push(Param::of(ty)) };
    }
    let sig = b.sig(Conv::C, Variadic::No, sig_params.as_slice(), &[Param::of(ret)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let mut pvals = blaze_own::LinearGuard::new(
        with alloc = alloc { blaze_own::cap::Vec::with_capacity(params.len()) },
        move |v: blaze_own::cap::Vec<Value>| with alloc = alloc { v.free() },
    );
    for &ty in params {
        let pv = b.param(ty);
        with alloc = alloc { pvals.push(pv) };
    }
    body(&mut b, pvals.as_slice());
    b.finish_checked()
}

fn check_rewrite_rule<'a>(
    name: &str,
    is_planted_control: bool,
    params: &[Ty],
    ret: Ty,
    opts: BvOpts,
    alloc: Alloc<'a>,
    build_before: impl FnOnce(&mut Builder<Alloc<'a>, Full>, &[Value]),
    build_after: impl FnOnce(&mut Builder<Alloc<'a>, Full>, &[Value]),
) -> RewriteRuleReport<'a> {
    let name_owned = AString::from_str_in(name, alloc);
    let before = match build_lir_fn(params, ret, alloc, build_before) {
        Ok(f) => f,
        Err(err) => {
            let summary = format_in!(alloc, "failed to build `before` LIR for `{name}`: {err}");
            return RewriteRuleReport {
                name: name_owned,
                is_planted_control,
                passed: false,
                summary,
                verified: None,
                pcc_wire: None,
            };
        }
    };
    let after = match build_lir_fn(params, ret, alloc, build_after) {
        Ok(f) => f,
        Err(err) => {
            let summary = format_in!(alloc, "failed to build `after` LIR for `{name}`: {err}");
            return RewriteRuleReport {
                name: name_owned,
                is_planted_control,
                passed: false,
                summary,
                verified: None,
                pcc_wire: None,
            };
        }
    };

    let verdict = validate_pass_bv_lrat(name, before.view(), after.view(), opts, alloc);

    if is_planted_control {
        match verdict {
            BvTranslationVerdict::Miscompiled(ce) => {
                let summary = format_counterexample("planted miscompilation refuted", &ce, alloc);
                RewriteRuleReport {
                    name: name_owned,
                    is_planted_control: true,
                    passed: true,
                    summary,
                    verified: None,
                    pcc_wire: None,
                }
            }
            BvTranslationVerdict::Certified(cert) => {
                let steps = cert.verified.checked_steps();
                let summary = format_in!(
                    alloc,
                    "SOUNDNESS FAILURE: planted control `{name}` was erroneously certified ({steps} LRAT steps)"
                );
                RewriteRuleReport {
                    name: name_owned,
                    is_planted_control: true,
                    passed: false,
                    summary,
                    verified: None,
                    pcc_wire: None,
                }
            }
            BvTranslationVerdict::BudgetExceeded { conflicts } => {
                let summary = format_in!(
                    alloc,
                    "planted control `{name}` exceeded conflict budget after {conflicts} conflicts"
                );
                RewriteRuleReport {
                    name: name_owned,
                    is_planted_control: true,
                    passed: false,
                    summary,
                    verified: None,
                    pcc_wire: None,
                }
            }
            BvTranslationVerdict::Refused { reason } => {
                let summary =
                    format_in!(alloc, "planted control `{name}` refused: {}", reason.as_str());
                RewriteRuleReport {
                    name: name_owned,
                    is_planted_control: true,
                    passed: false,
                    summary,
                    verified: None,
                    pcc_wire: None,
                }
            }
        }
    } else {
        match verdict {
            BvTranslationVerdict::Certified(cert) => {
                let pcc_wire = serialize_envelope(&cert.envelope, alloc);
                let summary = format_in!(
                    alloc,
                    "certified ({} vars, {} clauses, {} LRAT steps, fresh={})",
                    cert.lrat_cert.num_vars,
                    cert.lrat_cert.num_orig_clauses,
                    cert.verified.checked_steps(),
                    cert.lrat_cert.fresh_verified,
                );
                RewriteRuleReport {
                    name: name_owned,
                    is_planted_control: false,
                    passed: true,
                    summary,
                    verified: Some(cert.verified),
                    pcc_wire: Some(pcc_wire),
                }
            }
            BvTranslationVerdict::Miscompiled(ce) => {
                let summary = format_counterexample("unexpected miscompilation", &ce, alloc);
                RewriteRuleReport {
                    name: name_owned,
                    is_planted_control: false,
                    passed: false,
                    summary,
                    verified: None,
                    pcc_wire: None,
                }
            }
            BvTranslationVerdict::BudgetExceeded { conflicts } => {
                let summary = format_in!(
                    alloc,
                    "conflict budget exceeded for `{name}` after {conflicts} conflicts"
                );
                RewriteRuleReport {
                    name: name_owned,
                    is_planted_control: false,
                    passed: false,
                    summary,
                    verified: None,
                    pcc_wire: None,
                }
            }
            BvTranslationVerdict::Refused { reason } => {
                let summary = format_in!(alloc, "refused `{name}`: {}", reason.as_str());
                RewriteRuleReport {
                    name: name_owned,
                    is_planted_control: false,
                    passed: false,
                    summary,
                    verified: None,
                    pcc_wire: None,
                }
            }
        }
    }
}

/// All fixed-width scalar integer types certified by [`verify_optimizer_rewrite_suite`].
pub const SCALAR_INT_WIDTHS: [(Ty, &str); 4] = [
    (Ty::I8, "i8"),
    (Ty::I16, "i16"),
    (Ty::I32, "i32"),
    (Ty::I64, "i64"),
];

fn push_width_rewrite_rules<'a>(
    ty: Ty,
    w: &str,
    opts: BvOpts,
    alloc: Alloc<'a>,
    reports: &mut AVec<'a, RewriteRuleReport<'a>>,
) {
    // 1. add_zero: x + 0 -> x
    let name = format_in!(alloc, "add_zero_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let z = b.iconst(ty, 0);
            let sum = b.binary(Op::Add, Flags::NONE, p[0], z);
            b.ret(&[sum]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 2. sub_zero: x - 0 -> x
    let name = format_in!(alloc, "sub_zero_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let z = b.iconst(ty, 0);
            let diff = b.binary(Op::Sub, Flags::NONE, p[0], z);
            b.ret(&[diff]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 3. sub_self: x - x -> 0
    let name = format_in!(alloc, "sub_self_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let diff = b.binary(Op::Sub, Flags::NONE, p[0], p[0]);
            b.ret(&[diff]);
        },
        |b, _p| {
            let z = b.iconst(ty, 0);
            b.ret(&[z]);
        },
    );
    reports.push(r);

    // 4. add_sub_cancel: (x + y) - y -> x
    let name = format_in!(alloc, "add_sub_cancel_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty, ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let sum = b.binary(Op::Add, Flags::NONE, p[0], p[1]);
            let diff = b.binary(Op::Sub, Flags::NONE, sum, p[1]);
            b.ret(&[diff]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 5. sub_add_cancel: (x - y) + y -> x
    let name = format_in!(alloc, "sub_add_cancel_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty, ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let diff = b.binary(Op::Sub, Flags::NONE, p[0], p[1]);
            let sum = b.binary(Op::Add, Flags::NONE, diff, p[1]);
            b.ret(&[sum]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 6. add_comm: x + y -> y + x
    let name = format_in!(alloc, "add_comm_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty, ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let sum = b.binary(Op::Add, Flags::NONE, p[0], p[1]);
            b.ret(&[sum]);
        },
        |b, p| {
            let sum = b.binary(Op::Add, Flags::NONE, p[1], p[0]);
            b.ret(&[sum]);
        },
    );
    reports.push(r);

    // 7. neg_neg: -(-x) -> x
    let name = format_in!(alloc, "neg_neg_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let n1 = b.unary(Op::Neg, Flags::NONE, p[0]);
            let n2 = b.unary(Op::Neg, Flags::NONE, n1);
            b.ret(&[n2]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 8. sub_as_add_neg: x - y -> x + (-y)
    let name = format_in!(alloc, "sub_as_add_neg_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty, ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let diff = b.binary(Op::Sub, Flags::NONE, p[0], p[1]);
            b.ret(&[diff]);
        },
        |b, p| {
            let ny = b.unary(Op::Neg, Flags::NONE, p[1]);
            let sum = b.binary(Op::Add, Flags::NONE, p[0], ny);
            b.ret(&[sum]);
        },
    );
    reports.push(r);

    // 9. mul_two_to_shl: x * 2 -> x << 1
    let name = format_in!(alloc, "mul_two_to_shl_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let two = b.iconst(ty, 2);
            let prod = b.binary(Op::Mul, Flags::NONE, p[0], two);
            b.ret(&[prod]);
        },
        |b, p| {
            let one = b.iconst(ty, 1);
            let shifted = b.binary(Op::Shl, Flags::NONE, p[0], one);
            b.ret(&[shifted]);
        },
    );
    reports.push(r);

    // 10. mul_two_to_add: x * 2 -> x + x
    let name = format_in!(alloc, "mul_two_to_add_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let two = b.iconst(ty, 2);
            let prod = b.binary(Op::Mul, Flags::NONE, p[0], two);
            b.ret(&[prod]);
        },
        |b, p| {
            let doubled = b.binary(Op::Add, Flags::NONE, p[0], p[0]);
            b.ret(&[doubled]);
        },
    );
    reports.push(r);

    // 11. and_zero: x & 0 -> 0
    let name = format_in!(alloc, "and_zero_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let z = b.iconst(ty, 0);
            let masked = b.binary(Op::And, Flags::NONE, p[0], z);
            b.ret(&[masked]);
        },
        |b, _p| {
            let z = b.iconst(ty, 0);
            b.ret(&[z]);
        },
    );
    reports.push(r);

    // 12. and_self: x & x -> x
    let name = format_in!(alloc, "and_self_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let res = b.binary(Op::And, Flags::NONE, p[0], p[0]);
            b.ret(&[res]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 13. or_zero: x | 0 -> x
    let name = format_in!(alloc, "or_zero_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let z = b.iconst(ty, 0);
            let res = b.binary(Op::Or, Flags::NONE, p[0], z);
            b.ret(&[res]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 14. or_self: x | x -> x
    let name = format_in!(alloc, "or_self_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let res = b.binary(Op::Or, Flags::NONE, p[0], p[0]);
            b.ret(&[res]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 15. xor_zero: x ^ 0 -> x
    let name = format_in!(alloc, "xor_zero_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let z = b.iconst(ty, 0);
            let res = b.binary(Op::Xor, Flags::NONE, p[0], z);
            b.ret(&[res]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 16. xor_self: x ^ x -> 0
    let name = format_in!(alloc, "xor_self_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let res = b.binary(Op::Xor, Flags::NONE, p[0], p[0]);
            b.ret(&[res]);
        },
        |b, _p| {
            let z = b.iconst(ty, 0);
            b.ret(&[z]);
        },
    );
    reports.push(r);

    // 17. xor_cancel: (x ^ y) ^ y -> x
    let name = format_in!(alloc, "xor_cancel_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty, ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let t = b.binary(Op::Xor, Flags::NONE, p[0], p[1]);
            let res = b.binary(Op::Xor, Flags::NONE, t, p[1]);
            b.ret(&[res]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 18. not_not: !(!x) -> x
    let name = format_in!(alloc, "not_not_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let n1 = b.unary(Op::Not, Flags::NONE, p[0]);
            let n2 = b.unary(Op::Not, Flags::NONE, n1);
            b.ret(&[n2]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 19. de_morgan_and: !(x & y) -> (!x) | (!y)
    let name = format_in!(alloc, "de_morgan_and_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty, ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let both = b.binary(Op::And, Flags::NONE, p[0], p[1]);
            let res = b.unary(Op::Not, Flags::NONE, both);
            b.ret(&[res]);
        },
        |b, p| {
            let nx = b.unary(Op::Not, Flags::NONE, p[0]);
            let ny = b.unary(Op::Not, Flags::NONE, p[1]);
            let res = b.binary(Op::Or, Flags::NONE, nx, ny);
            b.ret(&[res]);
        },
    );
    reports.push(r);

    // 20. bit_partition: (x & y) | (x & !y) -> x
    let name = format_in!(alloc, "bit_partition_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty, ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let lhs = b.binary(Op::And, Flags::NONE, p[0], p[1]);
            let ny = b.unary(Op::Not, Flags::NONE, p[1]);
            let rhs = b.binary(Op::And, Flags::NONE, p[0], ny);
            let res = b.binary(Op::Or, Flags::NONE, lhs, rhs);
            b.ret(&[res]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // 21. select_same: select(c, x, x) -> x
    let name = format_in!(alloc, "select_same_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[Ty::I1, ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let res = b.select(Flags::NONE, p[0], p[1], p[1]);
            b.ret(&[res]);
        },
        |b, p| {
            b.ret(&[p[1]]);
        },
    );
    reports.push(r);

    // 22. umin_comm: umin(x, y) -> umin(y, x)
    let name = format_in!(alloc, "umin_comm_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty, ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let res = b.binary(Op::Umin, Flags::NONE, p[0], p[1]);
            b.ret(&[res]);
        },
        |b, p| {
            let res = b.binary(Op::Umin, Flags::NONE, p[1], p[0]);
            b.ret(&[res]);
        },
    );
    reports.push(r);

    // 23. smax_self: smax(x, x) -> x
    let name = format_in!(alloc, "smax_self_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        false,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let res = b.binary(Op::Smax, Flags::NONE, p[0], p[0]);
            b.ret(&[res]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // -------------------------------------------------------------------------
    // Planted subtle 2's-complement miscompilation controls at width `w`
    // -------------------------------------------------------------------------

    // Planted 1: (x + 1) >u x -> true (refuted at u<w>::MAX)
    let name = format_in!(alloc, "planted::add1_gt_true_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        true,
        &[ty],
        Ty::I1,
        opts,
        alloc,
        |b, p| {
            let one = b.iconst(ty, 1);
            let sum = b.binary(Op::Add, Flags::NONE, p[0], one);
            let gt = b.icmp(IntCond::Ugt, sum, p[0]);
            b.ret(&[gt]);
        },
        |b, _p| {
            let t = b.iconst(Ty::I1, 1);
            b.ret(&[t]);
        },
    );
    reports.push(r);

    // Planted 2: (x * 2) /u 2 -> x (refuted when MSB of x is 1)
    let name = format_in!(alloc, "planted::mul2_div2_cancel_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        true,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let two = b.iconst(ty, 2);
            let prod = b.binary(Op::Mul, Flags::NONE, p[0], two);
            let q = b.binary(Op::Udiv, Flags::NONE, prod, two);
            b.ret(&[q]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // Planted 3: (x >>u 1) << 1 -> x (refuted when LSB of x is 1, i.e. odd x)
    let name = format_in!(alloc, "planted::shr1_shl1_cancel_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        true,
        &[ty],
        ty,
        opts,
        alloc,
        |b, p| {
            let one = b.iconst(ty, 1);
            let r = b.binary(Op::Lshr, Flags::NONE, p[0], one);
            let s = b.binary(Op::Shl, Flags::NONE, r, one);
            b.ret(&[s]);
        },
        |b, p| {
            b.ret(&[p[0]]);
        },
    );
    reports.push(r);

    // Planted 4: (-x) <s 0 -> x >s 0 (refuted at i<w>::MIN)
    let name = format_in!(alloc, "planted::neg_lt_zero_{w}");
    let r = check_rewrite_rule(
        name.as_str(),
        true,
        &[ty],
        Ty::I1,
        opts,
        alloc,
        |b, p| {
            let zero = b.iconst(ty, 0);
            let nx = b.unary(Op::Neg, Flags::NONE, p[0]);
            let lt = b.icmp(IntCond::Slt, nx, zero);
            b.ret(&[lt]);
        },
        |b, p| {
            let zero = b.iconst(ty, 0);
            let gt = b.icmp(IntCond::Sgt, p[0], zero);
            b.ret(&[gt]);
        },
    );
    reports.push(r);
}

/// Certifies all 23 width-polymorphic 2's-complement scalar integer rewrite rules PLUS 4 planted
/// subtle 2's-complement miscompilation controls for a specific scalar integer width
/// (`Ty::I8`, `Ty::I16`, `Ty::I32`, or `Ty::I64`).
pub fn verify_optimizer_rewrite_suite_for_width<'a>(
    ty: Ty,
    width_tag: &str,
    alloc: Alloc<'a>,
) -> AVec<'a, RewriteRuleReport<'a>> {
    let opts = BvOpts::default_fast();
    let mut reports: AVec<'a, RewriteRuleReport<'a>> = AVec::with_capacity_in(27, alloc);
    push_width_rewrite_rules(ty, width_tag, opts, alloc, &mut reports);
    reports
}

/// Width-independent scalar rewrite certification suite: certifies all 23 width-polymorphic
/// 2's-complement LIR algebraic, bitwise, shift, select, and min/max rewrite rules across ALL
/// scalar integer widths (`i8`, `i16`, `i32`, `i64` -> 92 rules) plus `add_assoc_i8` (93 total
/// certified rules, each backed by the zero-TCB LRAT checker + `BLAZE-PCC-V1`
/// [`VerifiedArtifact`]), PLUS 4 planted subtle 2's-complement miscompilation controls at every
/// width (`16` total planted controls that MUST be refuted with concrete counterexamples).
pub fn verify_optimizer_rewrite_suite<'a>(alloc: Alloc<'a>) -> AVec<'a, RewriteRuleReport<'a>> {
    let opts = BvOpts::default_fast();
    let mut reports: AVec<'a, RewriteRuleReport<'a>> = AVec::with_capacity_in(109, alloc);

    for (ty, width_tag) in SCALAR_INT_WIDTHS {
        push_width_rewrite_rules(ty, width_tag, opts, alloc, &mut reports);
    }

    // 3-operand exact 2's-complement associativity: (x + y) + z -> x + (y + z)
    let r = check_rewrite_rule(
        "add_assoc_i8",
        false,
        &[Ty::I8, Ty::I8, Ty::I8],
        Ty::I8,
        opts,
        alloc,
        |b, p| {
            let xy = b.binary(Op::Add, Flags::NONE, p[0], p[1]);
            let res = b.binary(Op::Add, Flags::NONE, xy, p[2]);
            b.ret(&[res]);
        },
        |b, p| {
            let yz = b.binary(Op::Add, Flags::NONE, p[1], p[2]);
            let res = b.binary(Op::Add, Flags::NONE, p[0], yz);
            b.ret(&[res]);
        },
    );
    reports.push(r);

    reports
}

#[cfg(test)]
mod tests {
    use blaze_cert::bv_lrat::{BvBuilder, BvCmp};
    use blaze_cert::pcc::{EffectManifest, verify_pcc_wire};
    use blaze_own::{Erased, testing::TestHeap};

    use super::*;

    #[test]
    fn optimizer_rewrite_suite_certifies_all_widths_and_catches_planted_miscompiles() {
        let erased = Erased::new(TestHeap);
        let alloc = erased.handle();
        let reports = verify_optimizer_rewrite_suite(alloc);

        assert_eq!(
            reports.len(),
            109,
            "expected 93 certified rules across i8/i16/i32/i64 + 16 planted controls"
        );

        let effects = EffectManifest::pure_total();
        let mut certified_count: usize = 0;
        let mut planted_count: usize = 0;

        for report in reports.as_slice() {
            assert!(
                report.passed,
                "rule `{}` failed (planted={}): {}",
                report.name.as_str(),
                report.is_planted_control,
                report.summary.as_str(),
            );
            if report.is_planted_control {
                planted_count += 1;
                assert!(
                    report.verified.is_none(),
                    "planted control `{}` must not produce a VerifiedArtifact",
                    report.name.as_str(),
                );
                assert!(
                    report.pcc_wire.is_none(),
                    "planted control `{}` must not produce a PCC wire envelope",
                    report.name.as_str(),
                );
            } else {
                certified_count += 1;
                let artifact = report.verified.as_ref().expect("positive rule must be verified");
                assert!(
                    artifact.checked_steps() > 0,
                    "rule `{}` must report > 0 checked LRAT steps",
                    report.name.as_str(),
                );
                let wire = report.pcc_wire.as_ref().expect("positive rule must carry PCC wire");
                let wire_verified = verify_pcc_wire(wire.as_str(), &effects, alloc)
                    .expect("PCC wire must verify cleanly");
                assert!(
                    wire_verified.checked_steps() > 0,
                    "rule `{}` wire-verified artifact must report > 0 checked steps",
                    report.name.as_str(),
                );
            }
        }

        assert_eq!(certified_count, 93, "expected 93 positive certified rewrite rules");
        assert_eq!(planted_count, 16, "expected 16 planted miscompilation controls");
    }

    #[test]
    fn width_independent_rewrite_suite_covers_i8_i16_i32_i64() {
        let erased = Erased::new(TestHeap);
        let alloc = erased.handle();
        for (ty, width_tag) in SCALAR_INT_WIDTHS {
            let reports = verify_optimizer_rewrite_suite_for_width(ty, width_tag, alloc);
            assert_eq!(
                reports.len(),
                27,
                "width `{width_tag}` must check 23 positive rules + 4 planted controls"
            );
            let mut pos = 0usize;
            let mut planted = 0usize;
            for report in reports.as_slice() {
                assert!(
                    report.passed,
                    "width `{width_tag}` rule `{}` failed: {}",
                    report.name.as_str(),
                    report.summary.as_str()
                );
                assert!(
                    report.name.as_str().ends_with(width_tag),
                    "rule `{}` must carry width suffix `{width_tag}`",
                    report.name.as_str()
                );
                if report.is_planted_control {
                    planted += 1;
                } else {
                    pos += 1;
                }
            }
            assert_eq!(pos, 23, "width `{width_tag}` must certify 23 positive rules");
            assert_eq!(planted, 4, "width `{width_tag}` must refute 4 planted controls");
        }
    }

    #[test]
    fn optimize_and_certify_runs_real_aegraph_and_semproof_with_pcc() {
        let erased = Erased::new(TestHeap);
        let alloc = erased.handle();

        // Mint a kernel-verified NonZero proof for param 0 (`x`) via exact BitVec LRAT + PCC.
        let mut bvb = BvBuilder::new_in(alloc);
        let x_bv = bvb.add_bv_var("x", 64);
        let one_bv = bvb.bv_const(1, 64);
        let x_ge_1 = bvb.cmp(BvCmp::Uge, x_bv, one_bv);
        bvb.add_assume(x_ge_1);
        let (nz_proof, nz_artifact) = CertifiedParamProof::certify_non_zero_from_bv(
            "opt_certify_nonzero_x",
            0,
            x_bv,
            &mut bvb,
            BvOpts::default_fast(),
            alloc,
        )
        .expect("x >=u 1 must certify NonZero via BitVec LRAT + PCC");
        assert!(nz_artifact.checked_steps() > 0, "NonZero proof must have > 0 checked steps");

        // Build a messy 64-bit LIR function with a NonZero guard + redundant arithmetic:
        //   if x == 0 { trap } else { return (x + 0) ^ (y ^ y) }
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let trap_blk = b.create_block(BlockKind::Cold);
        let work_blk = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(IntCond::Eq, x, zero);
        b.br(Flags::NONE, is_zero, (trap_blk, &[]), (work_blk, &[]));

        b.begin(trap_blk);
        b.trap(1);

        b.begin(work_blk);
        let x_plus_0 = b.binary(Op::Add, Flags::NONE, x, zero);
        let y_xor_y = b.binary(Op::Xor, Flags::NONE, y, y);
        let res = b.binary(Op::Xor, Flags::NONE, x_plus_0, y_xor_y);
        b.ret(&[res]);

        let original = b.finish_checked().expect("valid messy LIR function");

        let verdict = optimize_and_certify(
            "semproof_plus_aegraph",
            original.view(),
            &[nz_proof],
            BvOpts::default_fast(),
            TestHeap,
            alloc,
        )
        .expect("optimize_and_certify must succeed");

        match verdict {
            CertifiedOptVerdict::Certified(out) => {
                assert!(
                    out.stats.nonzero_guards_elided >= 1,
                    "semproof must elide at least one NonZero guard"
                );
                assert!(
                    out.func.view().len() < original.view().len(),
                    "optimized function must shrink (before={}, after={})",
                    original.view().len(),
                    out.func.view().len(),
                );
                assert!(
                    out.cert.verified.checked_steps() > 0,
                    "VerifiedArtifact must report > 0 checked LRAT steps"
                );
                assert!(
                    out.cert.lrat_cert.fresh_verified,
                    "fresh independent LRAT check must pass"
                );

                let effects = EffectManifest::pure_total();
                let wire = serialize_envelope(&out.cert.envelope, alloc);
                let round_tripped = verify_pcc_wire(wire.as_str(), &effects, alloc)
                    .expect("serialized BLAZE-PCC-V1 envelope must verify from wire");
                assert!(
                    round_tripped.checked_steps() > 0,
                    "wire-verified artifact must report > 0 checked steps"
                );
            }
            other => panic!("expected CertifiedOptVerdict::Certified, got {other:?}"),
        }
    }
}
