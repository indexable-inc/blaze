//! Self-Certifying LIR Optimizer Rewrite Verification Suite (`blaze_lir::simplify::certified_opt`).
//!
//! Provides [`verify_optimizer_rewrite_suite`] and [`verify_optimizer_rewrite_suite_for_width`],
//! which formally certify core 2's-complement algebraic, bitwise, shift, select, and min/max LIR
//! rewrite rules across ALL scalar integer widths (`i8`, `i16`, `i32`, `i64`) via the exact
//! 2's-complement Bitvector CDCL+LRAT + `BLAZE-PCC-V1` translation validator and verify planted
//! subtle 2's-complement miscompilation controls are caught with exact counterexamples at every
//! width.
//!
//! Pure sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, deterministic, explicit allocator only.

use core::fmt::Write as _;

use blaze_cert::bv_lrat::{BvCounterexample, BvOpts};
use blaze_cert::pcc::{VerifiedArtifact, serialize_envelope};
use blaze_cert::Guarded;
use blaze_own::{Alloc, cap::{String, Vec}};

use super::cert_text;

use super::cert_validate::{BvTranslationVerdict, validate_pass_bv_lrat};
use crate::{
    BlockKind, BuildError, Builder, Flags, Full, Func, IntCond, Op, Scalar, Ty, Value,
    builder::{Param, Variadic},
    func::Conv,
    ty::Form,
};

/// Certification report for one LIR rewrite rule or planted miscompilation control in
/// [`verify_optimizer_rewrite_suite`].
#[derive(Debug)]
pub struct RewriteRuleReport<'a> {
    pub name: Guarded<'a, String>,
    pub is_planted_control: bool,
    pub passed: bool,
    pub summary: Guarded<'a, String>,
    pub verified: Option<VerifiedArtifact<'a>>,
    pub pcc_wire: Option<Guarded<'a, String>>,
}

fn format_counterexample<'a>(
    prefix: &str,
    ce: &BvCounterexample<'_>,
    alloc: Alloc<'a>,
) -> Guarded<'a, String> {
    let mut out = cert_text(alloc, format_args!("{prefix}: counterexample ["));
    let mut first = true;
    for (name, width, val) in ce.bv_values.as_slice() {
        if !first {
            out.write_str(", ").expect("writing separator");
        }
        first = false;
        write!(&mut out, "{}:bv{}=0x{:x}", name.as_str(), width, val).expect("writing counterexample");
    }
    for (name, val) in ce.bool_values.as_slice() {
        if !first {
            out.write_str(", ").expect("writing separator");
        }
        first = false;
        write!(&mut out, "{}:bool={}", name.as_str(), val).expect("writing counterexample");
    }
    out.write_char(']').expect("writing counterexample");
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
    name_owned: Guarded<'a, String>,
    is_planted_control: bool,
    params: &[Ty],
    ret: Ty,
    opts: BvOpts,
    alloc: Alloc<'a>,
    build_before: impl FnOnce(&mut Builder<Alloc<'a>, Full>, &[Value]),
    build_after: impl FnOnce(&mut Builder<Alloc<'a>, Full>, &[Value]),
) -> RewriteRuleReport<'a> {
    let name = name_owned.as_str();
    let before = match build_lir_fn(params, ret, alloc, build_before) {
        Ok(f) => f,
        Err(err) => {
            let summary = cert_text(alloc, format_args!(
                "failed to build `before` LIR for `{name}`: {err}"
            ));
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
            let summary = cert_text(alloc, format_args!(
                "failed to build `after` LIR for `{name}`: {err}"
            ));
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
                let summary = cert_text(alloc, format_args!(
                    "SOUNDNESS FAILURE: planted control `{name}` was erroneously certified ({steps} LRAT steps)"
                ));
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
                let summary = cert_text(alloc, format_args!(
                    "planted control `{name}` exceeded conflict budget after {conflicts} conflicts"
                ));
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
                let summary = cert_text(alloc, format_args!(
                    "planted control `{name}` refused: {}", reason.as_str()
                ));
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
                let pcc_wire = with alloc = alloc { serialize_envelope(&cert.envelope) };
                let summary = cert_text(alloc, format_args!(
                    "certified ({} vars, {} clauses, {} LRAT steps, fresh={})",
                    cert.lrat_cert.num_vars,
                    cert.lrat_cert.num_orig_clauses,
                    cert.verified.checked_steps(),
                    cert.lrat_cert.fresh_verified,
                ));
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
                let summary = cert_text(alloc, format_args!(
                    "conflict budget exceeded for `{name}` after {conflicts} conflicts"
                ));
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
                let summary = cert_text(alloc, format_args!("refused `{name}`: {}", reason.as_str()));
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
pub const SCALAR_INT_TYS: [Ty; 4] = [Ty::I8, Ty::I16, Ty::I32, Ty::I64];

/// Diagnostic width tag for a fixed-width scalar integer type.
pub const fn scalar_int_width_tag(ty: Ty) -> &'static str {
    match ty.form() {
        Form::Scalar => match ty.elem() {
            Scalar::I8 => "i8",
            Scalar::I16 => "i16",
            Scalar::I32 => "i32",
            Scalar::I64 => "i64",
            Scalar::None | Scalar::I1 | Scalar::I128 | Scalar::F16 | Scalar::F32
            | Scalar::F64 | Scalar::F128 | Scalar::Ptr | Scalar::Tex2d | Scalar::Sampler
            | Scalar::Tlas => "int",
        },
        Form::Vector | Form::Scalable | Form::Compound => "int",
    }
}

fn push_width_rewrite_rules<'a>(
    ty: Ty,
    w: &str,
    opts: BvOpts,
    alloc: Alloc<'a>,
    mut emit: impl FnMut(RewriteRuleReport<'a>),
) {
    // 1. add_zero: x + 0 -> x
    let name = cert_text(alloc, format_args!("add_zero_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 2. sub_zero: x - 0 -> x
    let name = cert_text(alloc, format_args!("sub_zero_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 3. sub_self: x - x -> 0
    let name = cert_text(alloc, format_args!("sub_self_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 4. add_sub_cancel: (x + y) - y -> x
    let name = cert_text(alloc, format_args!("add_sub_cancel_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 5. sub_add_cancel: (x - y) + y -> x
    let name = cert_text(alloc, format_args!("sub_add_cancel_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 6. add_comm: x + y -> y + x
    let name = cert_text(alloc, format_args!("add_comm_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 7. neg_neg: -(-x) -> x
    let name = cert_text(alloc, format_args!("neg_neg_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 8. sub_as_add_neg: x - y -> x + (-y)
    let name = cert_text(alloc, format_args!("sub_as_add_neg_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 9. mul_two_to_shl: x * 2 -> x << 1
    let name = cert_text(alloc, format_args!("mul_two_to_shl_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 10. mul_two_to_add: x * 2 -> x + x
    let name = cert_text(alloc, format_args!("mul_two_to_add_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 11. and_zero: x & 0 -> 0
    let name = cert_text(alloc, format_args!("and_zero_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 12. and_self: x & x -> x
    let name = cert_text(alloc, format_args!("and_self_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 13. or_zero: x | 0 -> x
    let name = cert_text(alloc, format_args!("or_zero_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 14. or_self: x | x -> x
    let name = cert_text(alloc, format_args!("or_self_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 15. xor_zero: x ^ 0 -> x
    let name = cert_text(alloc, format_args!("xor_zero_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 16. xor_self: x ^ x -> 0
    let name = cert_text(alloc, format_args!("xor_self_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 17. xor_cancel: (x ^ y) ^ y -> x
    let name = cert_text(alloc, format_args!("xor_cancel_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 18. not_not: !(!x) -> x
    let name = cert_text(alloc, format_args!("not_not_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 19. de_morgan_and: !(x & y) -> (!x) | (!y)
    let name = cert_text(alloc, format_args!("de_morgan_and_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 20. bit_partition: (x & y) | (x & !y) -> x
    let name = cert_text(alloc, format_args!("bit_partition_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 21. select_same: select(c, x, x) -> x
    let name = cert_text(alloc, format_args!("select_same_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 22. umin_comm: umin(x, y) -> umin(y, x)
    let name = cert_text(alloc, format_args!("umin_comm_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // 23. smax_self: smax(x, x) -> x
    let name = cert_text(alloc, format_args!("smax_self_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // -------------------------------------------------------------------------
    // Planted subtle 2's-complement miscompilation controls at width `w`
    // -------------------------------------------------------------------------

    // Planted 1: (x + 1) >u x -> true (refuted at u<w>::MAX)
    let name = cert_text(alloc, format_args!("planted::add1_gt_true_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // Planted 2: (x * 2) /u 2 -> x (refuted when MSB of x is 1)
    let name = cert_text(alloc, format_args!("planted::mul2_div2_cancel_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // Planted 3: (x >>u 1) << 1 -> x (refuted when LSB of x is 1, i.e. odd x)
    let name = cert_text(alloc, format_args!("planted::shr1_shl1_cancel_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);

    // Planted 4: (-x) <s 0 -> x >s 0 (refuted at i<w>::MIN)
    let name = cert_text(alloc, format_args!("planted::neg_lt_zero_{w}"));
    let r = check_rewrite_rule(
        name,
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
    emit(r);
}

/// Certifies all 23 width-polymorphic 2's-complement scalar integer rewrite rules PLUS 4 planted
/// subtle 2's-complement miscompilation controls for a specific scalar integer width
/// (`Ty::I8`, `Ty::I16`, `Ty::I32`, or `Ty::I64`).
pub fn verify_optimizer_rewrite_suite_for_width<'a>(
    ty: Ty,
    width_tag: &str,
) -> Vec<RewriteRuleReport<'a>> using alloc: Alloc<'a> {
    let opts = BvOpts::default_fast();
    let mut reports = crate::guard_vec(Vec::with_capacity(27), alloc);
    push_width_rewrite_rules(ty, width_tag, opts, alloc, |r| {
        with alloc = alloc { reports.push(r) };
    });
    reports.into_inner()
}

/// Width-independent scalar rewrite certification suite: certifies all 23 width-polymorphic
/// 2's-complement LIR algebraic, bitwise, shift, select, and min/max rewrite rules across ALL
/// scalar integer widths (`i8`, `i16`, `i32`, `i64` -> 92 rules) plus `add_assoc_i8` (93 total
/// certified rules, each backed by the zero-TCB LRAT checker + `BLAZE-PCC-V1`
/// [`VerifiedArtifact`]), PLUS 4 planted subtle 2's-complement miscompilation controls at every
/// width (`16` total planted controls that MUST be refuted with concrete counterexamples).
pub fn verify_optimizer_rewrite_suite<'a>() -> Vec<RewriteRuleReport<'a>> using alloc: Alloc<'a> {
    let opts = BvOpts::default_fast();
    let mut reports = crate::guard_vec(Vec::with_capacity(109), alloc);

    for ty in SCALAR_INT_TYS {
        push_width_rewrite_rules(ty, scalar_int_width_tag(ty), opts, alloc, |r| {
            with alloc = alloc { reports.push(r) };
        });
    }

    // 3-operand exact 2's-complement associativity: (x + y) + z -> x + (y + z)
    let r = check_rewrite_rule(
        Guarded::from_str("add_assoc_i8"),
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

    reports.into_inner()
}

#[cfg(test)]
mod tests {
    use blaze_cert::pcc::{EffectManifest, verify_pcc_wire};
    use blaze_own::{Erased, testing::TestHeap};

    use super::*;

    #[test]
    fn optimizer_rewrite_suite_certifies_all_widths_and_catches_planted_miscompiles() {
        let erased = Erased::new(TestHeap);
        let alloc = erased.handle();
        let reports = crate::guard_vec(with alloc = alloc { verify_optimizer_rewrite_suite() }, alloc);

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
        for ty in SCALAR_INT_TYS {
            let width_tag = scalar_int_width_tag(ty);
            let reports = crate::guard_vec(
                with alloc = alloc { verify_optimizer_rewrite_suite_for_width(ty, width_tag) },
                alloc,
            );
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
}
