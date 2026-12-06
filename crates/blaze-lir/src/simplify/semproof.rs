//! Rust-Semantic Type Proofs & Pure-Call Optimization (`blaze_lir::semproof`).
//!
//! Exploits high-level Rust semantic invariants that the front end knows statically and lowers
//! into explicit [`ParamProof`] metadata:
//!
//! 1. **Range & `NonZero` Folding**:
//!    - Propagates `NonZero` and unsigned inclusive `[lo, hi]` value ranges from entry block
//!      parameters through value-preserving operations (`Op::Zext`, `Op::Freeze`).
//!    - Folds `Op::Icmp` comparisons implied or refuted by `NonZero` (including pointer `null`
//!      checks) or by `[lo, hi]` range bounds directly to `Op::Iconst(I1, 0/1)`.
//! 2. **Enum-Range Switch Default Elision**:
//!    - When an `Op::Switch` scrutinizes a value (or `Zext` of one) with proven range `[lo, hi]`
//!      and every integer in `lo..=hi` is explicitly handled by a case, redirects the switch's
//!      default edge to a `BlockKind::Cold` block containing only `Op::Unreachable` so backends
//!      drop the out-of-range check and jump-table guard completely.
//! 3. **Pure / `#![blaze::sans_io]` Call GVN + Loop-Invariant Call Hoisting (LICM)**:
//!    - Deduplicates identical pure `Op::Call`s (`(ref_id, sig_id, args...)`) dominated by an
//!      earlier identical call (same block, entry block `0`, or any dominating block along the
//!      dominator tree).
//!    - Detects simple natural loops (header `h` with a single outside preheader `pre` and at
//!      least one back-edge from a block dominated by `h`) and hoists pure calls in `h` or its
//!      unconditional body block whose arguments are all defined strictly outside the loop
//!      directly into `pre` right before `pre`'s terminator.
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, deterministic (Rule 25), explicit allocator only.

use core::alloc::Allocator;
use core::fmt::Write as _;

use blaze_cert::bv_lrat::{
    BvBuilder, BvCmp, BvCounterexample, BvId, BvOpts, BvVerdict, prove_bv,
};
use blaze_cert::cic_ir::CicFn;
use blaze_cert::cic_solver::{
    ParamFactKind, ProofCertificate, ProveOpts, ProveVerdict, prove_param_refinement,
};
use blaze_cert::pcc::{
    EffectManifest, VerifiedArtifact, seal_bitvec_lrat, serialize_envelope, verify_pcc_envelope,
};
use blaze_own::{AString, AVec, Alloc, Vec, format_in};

use super::{
    SimplifyError,
    cert_validate::{self, CertValidateOpts, LirCertOutcome},
    dce::{Item, NONE, dead, each, filled},
};
use crate::{
    Block, BlockKind, Func, IntCond, Op, Ty, View,
    arith::{iconst_value, wide_value},
    cfg::CfgAnalysis,
    func::{ParamKind, SigId},
    op::{Field, Layout},
    verify,
};

/// Semantic proof attached to an entry parameter of a function.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct ParamProof {
    /// Zero-based index into entry block `0`'s `Op::Param`s.
    pub param_idx: usize,
    /// Proven non-zero (e.g. `NonZero<T>`, `NonNull<T>`, `&T`, `&mut T`).
    pub non_zero: bool,
    /// Proven inclusive unsigned value range `[lo, hi]` (e.g. enum discriminant niche).
    pub range: Option<(u64, u64)>,
    /// Proven unaliased pointer (`&mut T`, `Box<T>`).
    pub no_alias: bool,
}

/// Telemetry from [`apply_semantic_proofs`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct SemProofStats {
    pub nonzero_guards_elided: u32,
    pub range_checks_elided: u32,
    pub switch_defaults_elided: u32,
    pub pure_calls_deduped: u32,
    pub pure_calls_hoisted: u32,
}

/// Output of [`apply_semantic_proofs`].
#[derive(Debug)]
pub struct SemProofOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: SemProofStats,
}

/// Kernel-minted parameter proof (Rule 74: `verify-once`).
///
/// The inner [`ParamProof`] is private and can **only** be minted when either:
/// - `blaze_cert::cic_solver::prove_param_refinement` produces a `KernelEnv`-verified
///   [`ProofCertificate`] with zero rogue axioms, or
/// - `blaze_cert::bv_lrat::prove_bv` + `blaze_cert::pcc::verify_pcc_envelope` produces a
///   `BLAZE-PCC-V1` [`VerifiedArtifact`].
#[derive(Debug)]
pub struct CertifiedParamProof<'a> {
    proof: ParamProof,
    cert: ProofCertificate<'a>,
    pcc_envelope_blake3: Option<[u8; 32]>,
}

#[inline]
const fn bv_width_mask(width: u8) -> u64 {
    if width == 0 {
        0
    } else if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
const fn bv_signed_bounds(width: u8) -> (i64, i64) {
    if width == 0 {
        (0, 0)
    } else if width >= 64 {
        (i64::MIN, i64::MAX)
    } else {
        let half = 1i64 << (width - 1);
        (-half, half - 1)
    }
}

fn format_bv_counterexample<'a>(
    item_name: &str,
    fact_desc: &str,
    cex: &BvCounterexample<'_>,
    alloc: Alloc<'a>,
) -> AString<'a> {
    let mut msg =
        format_in!(alloc, "bv-lrat refuted {fact_desc} for `{item_name}`: counterexample [");
    let mut first = true;
    for (name, width, val) in cex.bv_values.as_slice() {
        if !first {
            msg.push_str(", ");
        }
        first = false;
        let _ = write!(&mut msg, "{}:bv{}={}", name.as_str(), width, val);
    }
    for (name, val) in cex.bool_values.as_slice() {
        if !first {
            msg.push_str(", ");
        }
        first = false;
        let _ = write!(&mut msg, "{}:bool={}", name.as_str(), val);
    }
    msg.push(']');
    msg
}

fn seal_and_mint_bv_proof<'a>(
    item_name: &str,
    fact_desc: &str,
    spec_desc: &str,
    proof: ParamProof,
    builder: &BvBuilder<'a>,
    opts: BvOpts,
    alloc: Alloc<'a>,
) -> Result<(CertifiedParamProof<'a>, VerifiedArtifact<'a>), AString<'a>> {
    match prove_bv(builder, opts, alloc) {
        BvVerdict::Proved(lrat) => {
            let effects = EffectManifest::pure_total();
            let envelope = seal_bitvec_lrat(
                item_name,
                effects,
                spec_desc.as_bytes(),
                lrat.cnf_text.as_bytes(),
                lrat.cnf_text.as_str(),
                lrat.lrat_text.as_str(),
                alloc,
            );
            let verified = verify_pcc_envelope(&envelope, &effects, alloc)?;
            let wire_text = serialize_envelope(&envelope, alloc);
            let env_hash = verified.envelope_blake3();
            let fingerprint = u64::from_le_bytes([
                env_hash[0],
                env_hash[1],
                env_hash[2],
                env_hash[3],
                env_hash[4],
                env_hash[5],
                env_hash[6],
                env_hash[7],
            ]);
            let cert = ProofCertificate {
                theorem_name: AString::from_str_in(item_name, alloc),
                export_text: wire_text,
                axioms: AVec::new_in(alloc),
                proof_steps: verified.checked_steps(),
                fuel_used: lrat.conflicts,
                round_trip_verified: true,
                fingerprint,
            };
            let certified = CertifiedParamProof {
                proof,
                cert,
                pcc_envelope_blake3: Some(env_hash),
            };
            Ok((certified, verified))
        }
        BvVerdict::Refuted(cex) => Err(format_bv_counterexample(item_name, fact_desc, &cex, alloc)),
        BvVerdict::BudgetExceeded { conflicts } => Err(format_in!(
            alloc,
            "bv-lrat budget exceeded while proving {fact_desc} for `{item_name}` after {conflicts} conflicts"
        )),
        BvVerdict::Refused { reason } => Err(format_in!(
            alloc,
            "bv-lrat refused {fact_desc} for `{item_name}`: {}",
            reason.as_str()
        )),
    }
}

impl<'a> CertifiedParamProof<'a> {
    /// Certifies that entry parameter `param_idx` of `func` is always non-zero under `func`'s
    /// preconditions inside `KernelEnv`.
    pub fn certify_non_zero(
        func: &CicFn<'a>,
        param_idx: usize,
        opts: ProveOpts,
        alloc: Alloc<'a>,
    ) -> Result<Self, ProveVerdict<'a>> {
        let Ok(idx_u32) = u32::try_from(param_idx) else {
            return Err(ProveVerdict::Refused {
                reason: AString::from_str_in("param_idx overflows u32", alloc),
            });
        };
        match prove_param_refinement(func, idx_u32, ParamFactKind::NonZero, opts, alloc) {
            ProveVerdict::Proved(cert) => Ok(Self {
                proof: ParamProof { param_idx, non_zero: true, range: None, no_alias: false },
                cert,
                pcc_envelope_blake3: None,
            }),
            other => Err(other),
        }
    }

    /// Certifies that entry parameter `param_idx` of `func` always lies in inclusive unsigned
    /// range `[lo, hi]` under `func`'s preconditions inside `KernelEnv`.
    pub fn certify_range(
        func: &CicFn<'a>,
        param_idx: usize,
        lo: u64,
        hi: u64,
        opts: ProveOpts,
        alloc: Alloc<'a>,
    ) -> Result<Self, ProveVerdict<'a>> {
        if lo > hi {
            return Err(ProveVerdict::Refused {
                reason: AString::from_str_in("invalid empty range lo > hi", alloc),
            });
        }
        let Ok(idx_u32) = u32::try_from(param_idx) else {
            return Err(ProveVerdict::Refused {
                reason: AString::from_str_in("param_idx overflows u32", alloc),
            });
        };
        match prove_param_refinement(func, idx_u32, ParamFactKind::InRange { lo, hi }, opts, alloc)
        {
            ProveVerdict::Proved(cert) => Ok(Self {
                proof: ParamProof {
                    param_idx,
                    non_zero: false,
                    range: Some((lo, hi)),
                    no_alias: false,
                },
                cert,
                pcc_envelope_blake3: None,
            }),
            other => Err(other),
        }
    }

    /// Certifies that `param_bv` is always non-zero under `builder`'s bitvector assumptions
    /// via exact 2's-complement Bitvector CDCL+LRAT and `BLAZE-PCC-V1` envelope auditing
    /// (Rule 74: minted ONLY after `prove_bv` and `verify_pcc_envelope` return `Ok`).
    pub fn certify_non_zero_from_bv(
        item_name: &str,
        param_idx: u32,
        param_bv: BvId,
        builder: &mut BvBuilder<'a>,
        opts: BvOpts,
        alloc: Alloc<'a>,
    ) -> Result<(Self, VerifiedArtifact<'a>), AString<'a>> {
        let Ok(param_idx_usize) = usize::try_from(param_idx) else {
            return Err(format_in!(
                alloc,
                "param_idx {param_idx} overflows usize for `{item_name}`"
            ));
        };
        let width = builder.term_width(param_bv);
        if width == 0 || width > 64 {
            return Err(format_in!(
                alloc,
                "invalid bitvector width {width} for param {param_idx} of `{item_name}` (must be 1..=64)"
            ));
        }
        let zero = builder.bv_const(0, width);
        let goal = builder.cmp(BvCmp::Ne, param_bv, zero);
        builder.set_goal(goal);

        let fact_desc = format_in!(alloc, "param[{param_idx}]:bv{width} != 0");
        let spec_desc = format_in!(
            alloc,
            "semproof:v1:item={item_name}:param={param_idx}:width={width}:fact=NonZero"
        );
        let proof = ParamProof {
            param_idx: param_idx_usize,
            non_zero: true,
            range: None,
            no_alias: false,
        };
        seal_and_mint_bv_proof(
            item_name,
            fact_desc.as_str(),
            spec_desc.as_str(),
            proof,
            builder,
            opts,
            alloc,
        )
    }

    /// Certifies that `param_bv` always lies in inclusive range `[lo, hi]` (`Sge`/`Sle` when
    /// `signed`, `Uge`/`Ule` when `!signed` with `lo >= 0 && hi >= lo`) under `builder`'s
    /// bitvector assumptions via exact 2's-complement Bitvector CDCL+LRAT and `BLAZE-PCC-V1`
    /// envelope auditing (Rule 74: minted ONLY after `prove_bv` and `verify_pcc_envelope`
    /// return `Ok`).
    pub fn certify_range_from_bv(
        item_name: &str,
        param_idx: u32,
        param_bv: BvId,
        lo: i64,
        hi: i64,
        signed: bool,
        builder: &mut BvBuilder<'a>,
        opts: BvOpts,
        alloc: Alloc<'a>,
    ) -> Result<(Self, VerifiedArtifact<'a>), AString<'a>> {
        let Ok(param_idx_usize) = usize::try_from(param_idx) else {
            return Err(format_in!(
                alloc,
                "param_idx {param_idx} overflows usize for `{item_name}`"
            ));
        };
        if lo > hi {
            return Err(format_in!(
                alloc,
                "invalid empty range {lo}..={hi} for param {param_idx} of `{item_name}`"
            ));
        }
        let width = builder.term_width(param_bv);
        if width == 0 || width > 64 {
            return Err(format_in!(
                alloc,
                "invalid bitvector width {width} for param {param_idx} of `{item_name}` (must be 1..=64)"
            ));
        }

        let mask = bv_width_mask(width);
        let (lo_bits, hi_bits, cmp_ge, cmp_le, param_range) = if signed {
            let (min_s, max_s) = bv_signed_bounds(width);
            if lo < min_s || hi > max_s {
                return Err(format_in!(
                    alloc,
                    "signed range {lo}..={hi} out of bv{width} bounds {min_s}..={max_s} for `{item_name}`"
                ));
            }
            let lo_u = lo.cast_unsigned() & mask;
            let hi_u = hi.cast_unsigned() & mask;
            let unsigned_range = if lo >= 0 || hi < 0 { Some((lo_u, hi_u)) } else { None };
            (lo_u, hi_u, BvCmp::Sge, BvCmp::Sle, unsigned_range)
        } else {
            let (Ok(lo_u), Ok(hi_u)) = (u64::try_from(lo), u64::try_from(hi)) else {
                return Err(format_in!(
                    alloc,
                    "unsigned range {lo}..={hi} requires lo >= 0 and hi >= lo for `{item_name}`"
                ));
            };
            if hi_u > mask {
                return Err(format_in!(
                    alloc,
                    "unsigned range {lo_u}..={hi_u} exceeds bv{width} max {mask} for `{item_name}`"
                ));
            }
            (lo_u, hi_u, BvCmp::Uge, BvCmp::Ule, Some((lo_u, hi_u)))
        };

        let lo_bv = builder.bv_const(lo_bits, width);
        let hi_bv = builder.bv_const(hi_bits, width);
        let ge = builder.cmp(cmp_ge, param_bv, lo_bv);
        let le = builder.cmp(cmp_le, param_bv, hi_bv);
        let goal = builder.pred_and(ge, le);
        builder.set_goal(goal);

        let sign_tag = if signed { "signed" } else { "unsigned" };
        let fact_desc = format_in!(alloc, "param[{param_idx}]:bv{width} in {sign_tag} {lo}..={hi}");
        let spec_desc = format_in!(
            alloc,
            "semproof:v1:item={item_name}:param={param_idx}:width={width}:fact=Range({sign_tag},{lo}..={hi})"
        );
        let proof = ParamProof {
            param_idx: param_idx_usize,
            non_zero: false,
            range: param_range,
            no_alias: false,
        };
        seal_and_mint_bv_proof(
            item_name,
            fact_desc.as_str(),
            spec_desc.as_str(),
            proof,
            builder,
            opts,
            alloc,
        )
    }

    /// Extracts the kernel-certified [`ParamProof`].
    #[inline]
    pub fn param_proof(&self) -> ParamProof {
        self.proof
    }

    /// Returns the underlying `KernelEnv`-verified or `BLAZE-PCC-V1`-verified [`ProofCertificate`].
    #[inline]
    pub fn certificate(&self) -> &ProofCertificate<'a> {
        &self.cert
    }

    /// Returns the `BLAZE-PCC-V1` cryptographic envelope BLAKE3 digest when this proof was minted
    /// through the Bitvector LRAT + [`VerifiedArtifact`] gate.
    #[inline]
    pub fn pcc_envelope_blake3(&self) -> Option<[u8; 32]> {
        self.pcc_envelope_blake3
    }
}

/// Output of [`apply_certified_semantic_proofs`], pairing the optimized LIR with its symbolic
/// translation validation certificate.
#[derive(Debug)]
pub struct CertifiedSemProofOutput<'a, A: Allocator> {
    pub func: Func<A>,
    pub stats: SemProofStats,
    pub cert: LirCertOutcome<'a>,
}

/// Applies kernel-certified parameter proofs via [`apply_semantic_proofs`] and symbolically
/// certifies the optimized LIR against `view` via [`cert_validate`].
pub fn apply_certified_semantic_proofs<'a, A: Allocator + Copy>(
    view: View<'_>,
    proofs: &[CertifiedParamProof<'a>],
    opts: CertValidateOpts,
    lir_alloc: A,
    cert_alloc: Alloc<'a>,
) -> Result<CertifiedSemProofOutput<'a, A>, SimplifyError> {
    let scratch_allocator = blaze_own::Erased::new(lir_alloc);
    let scratch_alloc = scratch_allocator.handle();
    let mut raw_proofs = blaze_own::LinearGuard::new(
        with alloc = scratch_alloc { blaze_own::cap::Vec::with_capacity(proofs.len()) },
        move |v: blaze_own::cap::Vec<ParamProof>| with alloc = scratch_alloc { v.free() },
    );
    for certified in proofs {
        with alloc = scratch_alloc { raw_proofs.push(certified.param_proof()) };
    }
    let out = apply_semantic_proofs(view, &raw_proofs, |_| false, lir_alloc)?;
    let cert = cert_validate::certify_lir_equivalence_with_proofs(
        "semproof",
        view,
        out.func.view(),
        &raw_proofs,
        opts,
        cert_alloc,
    );
    Ok(CertifiedSemProofOutput { func: out.func, stats: out.stats, cert })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FoldKind {
    NonZero,
    Range,
}

#[inline]
fn swap_cond(c: IntCond) -> IntCond {
    match c {
        IntCond::Eq => IntCond::Eq,
        IntCond::Ne => IntCond::Ne,
        IntCond::Ult => IntCond::Ugt,
        IntCond::Ugt => IntCond::Ult,
        IntCond::Ule => IntCond::Uge,
        IntCond::Uge => IntCond::Ule,
        IntCond::Slt => IntCond::Sgt,
        IntCond::Sgt => IntCond::Slt,
        IntCond::Sle => IntCond::Sge,
        IntCond::Sge => IntCond::Sle,
    }
}

#[inline]
fn to_idx(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

#[inline]
fn to_u32(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn at_u32(s: &[u32], i: usize) -> u32 { s.get(i).copied().unwrap_or(0) }
#[inline]
fn at_u16(s: &[u16], i: usize) -> u16 { s.get(i).copied().unwrap_or(0) }

#[inline]
fn at_u8(s: &[u8], i: usize) -> u8 {
    s.get(i).copied().unwrap_or(0)
}

#[inline]
fn at_bool(s: &[bool], i: usize) -> bool {
    s.get(i).copied().unwrap_or(false)
}

#[inline]
fn set_at<T>(s: &mut [T], i: usize, v: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = v;
    }
}

#[inline]
fn block_kind_byte(kind: BlockKind) -> u8 {
    BlockKind::ALL.iter().position(|&k| k == kind).and_then(|i| u8::try_from(i).ok()).unwrap_or(0)
}

/// If `inst` is a scalar integer constant (or `Op::Null` for pointer equality checks), returns its
/// unsigned value.
#[inline]
fn const_zero_or_int(view: &View<'_>, inst: usize) -> Option<(u128, bool)> {
    let op = view.op(inst);
    if op == Op::Null {
        return Some((0, true));
    }
    let ty = Ty(view.tys.get(inst).copied()?);
    if !ty.is_scalar() || !ty.is_int() {
        return None;
    }
    let width = ty.bits(view.head.ptr_bits);
    let v = match op {
        Op::Iconst => iconst_value(view.data.get(inst).copied()?, width),
        Op::IconstWide => {
            let at = to_idx(view.data.get(inst).copied()?);
            let end = at.checked_add(to_idx(ty.const_words()))?;
            wide_value(view.extra.get(at..end)?, width)
        }
        _ => return None,
    };
    Some((v, false))
}

/// Evaluates `var <cond> k` using `non_zero` and inclusive unsigned `range`.
#[inline]
fn eval_semantic_icmp(
    non_zero: bool,
    range: Option<(u64, u64)>,
    cond: IntCond,
    k: u128,
    is_ptr: bool,
) -> Option<(bool, FoldKind)> {
    if non_zero && k == 0 {
        let folded = match cond {
            IntCond::Eq => Some(false),
            IntCond::Ne => Some(true),
            IntCond::Ugt if !is_ptr => Some(true),
            IntCond::Ule if !is_ptr => Some(false),
            _ => None,
        };
        if let Some(res) = folded {
            return Some((res, FoldKind::NonZero));
        }
    }
    if !is_ptr && let Some((lo, hi)) = range {
        let lo = u128::from(lo);
        let hi = u128::from(hi);
        let folded = match cond {
            IntCond::Ult if hi < k => Some(true),
            IntCond::Ult if lo >= k => Some(false),
            IntCond::Ule if hi <= k => Some(true),
            IntCond::Ule if lo > k => Some(false),
            IntCond::Uge if lo >= k => Some(true),
            IntCond::Uge if hi < k => Some(false),
            IntCond::Ugt if lo > k => Some(true),
            IntCond::Ugt if hi <= k => Some(false),
            IntCond::Eq if k < lo || k > hi => Some(false),
            IntCond::Eq if lo == hi && lo == k => Some(true),
            IntCond::Ne if k < lo || k > hi => Some(true),
            IntCond::Ne if lo == hi && lo == k => Some(false),
            _ => None,
        };
        if let Some(res) = folded {
            return Some((res, FoldKind::Range));
        }
    }
    None
}

/// Checks whether instruction `inst` is a verified `#[blaze::pure]` (`Flags::PURE`) non-void,
/// non-sret direct `Op::Call` taking zero pointer/compound arguments (total, non-trapping, and
/// completely independent of memory state — safe to CSE, hoist across arbitrary stores, and
/// hoist out of any loop body block).
#[inline]
fn is_verified_total_pure_call(view: &View<'_>, inst: usize) -> bool {
    if view.op(inst) != Op::Call {
        return false;
    }
    if !crate::Flags(at_u8(view.flags, inst)).contains(crate::Flags::PURE) {
        return false;
    }
    if Ty(at_u16(view.tys, inst)).is_none() {
        return false;
    }
    let at = to_idx(at_u32(view.data, inst));
    let sig_id = at_u32(view.extra, at + 1);
    let sig = view.sig(SigId(sig_id));
    if sig.params.iter().any(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Sret)) {
        return false;
    }
    !call_takes_ptr(view, inst)
}

/// Checks whether instruction `inst` is a pure, non-void, non-sret direct `Op::Call` (either
/// carrying `Flags::PURE` minted from `PureProof`/`FnAttrs::PURE` or approved by `is_pure_callee`).
#[inline]
fn is_eligible_pure_call(view: &View<'_>, inst: usize, is_pure_callee: &impl Fn(u32) -> bool) -> bool {
    if view.op(inst) != Op::Call {
        return false;
    }
    if Ty(at_u16(view.tys, inst)).is_none() {
        return false;
    }
    let at = to_idx(at_u32(view.data, inst));
    let ref_id = at_u32(view.extra, at);
    let sig_id = at_u32(view.extra, at + 1);
    let has_pure_flag = crate::Flags(at_u8(view.flags, inst)).contains(crate::Flags::PURE);
    if !has_pure_flag && !is_pure_callee(ref_id) {
        return false;
    }
    let sig = view.sig(SigId(sig_id));
    !sig.params.iter().any(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Sret))
}

/// Returns `true` if `Op::Call` at `inst` passes any pointer or compound argument (so the pure
/// callee may read memory through that pointer/compound and depends on memory state).
#[inline]
fn call_takes_ptr(view: &View<'_>, inst: usize) -> bool {
    let at = to_idx(at_u32(view.data, inst));
    let argc = to_idx(at_u32(view.extra, at + 2));
    for k in 0..argc {
        let arg = to_idx(at_u32(view.extra, at + 3 + k));
        let ty = Ty(at_u16(view.tys, arg));
        if ty.is_ptr() || (!ty.is_scalar() && !ty.is_vector()) {
            return true;
        }
    }
    false
}

/// Conservative check for any instruction that may modify memory or synchronize, invalidating
/// cached results of memory-reading pure calls.
#[inline]
fn op_may_write_mem(view: &View<'_>, inst: usize, is_pure_callee: &impl Fn(u32) -> bool) -> bool {
    let op = view.op(inst);
    match op {
        Op::Store
        | Op::Memcpy
        | Op::Memmove
        | Op::Memset
        | Op::MaskedStore
        | Op::Scatter
        | Op::CallIndirect
        | Op::Invoke
        | Op::InvokeIndirect
        | Op::TailCall
        | Op::TailCallIndirect
        | Op::AtomicLoad
        | Op::AtomicStore
        | Op::AtomicRmw
        | Op::Cmpxchg
        | Op::Fence
        | Op::Asm
        | Op::AsmBr
        | Op::TargetIntrinsic
        | Op::Suspend
        | Op::SlotLive
        | Op::SlotDead => true,
        Op::Load => crate::Flags(at_u8(view.flags, inst)).contains(crate::Flags::VOLATILE),
        Op::Call => {
            let at = to_idx(at_u32(view.data, inst));
            let ref_id = at_u32(view.extra, at);
            let sig_id = at_u32(view.extra, at + 1);
            let sig = view.sig(SigId(sig_id));
            let has_sret =
                sig.params.iter().any(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Sret));
            let has_pure_flag =
                crate::Flags(at_u8(view.flags, inst)).contains(crate::Flags::PURE) && !has_sret;
            !has_pure_flag && !is_pure_callee(ref_id)
        }
        _ => false,
    }
}

/// Returns `true` if `op` may trap, panic, diverge, or perform UB before a later instruction in
/// the same block (preventing non-speculative hoisting of calls past it).
#[inline]
fn op_may_trap_or_diverge(op: Op) -> bool {
    matches!(
        op,
        Op::Udiv
            | Op::Sdiv
            | Op::Urem
            | Op::Srem
            | Op::Call
            | Op::CallIndirect
            | Op::Invoke
            | Op::InvokeIndirect
            | Op::TailCall
            | Op::TailCallIndirect
            | Op::Load
            | Op::Store
            | Op::Memcpy
            | Op::Memmove
            | Op::Memset
            | Op::Memcmp
            | Op::MaskedLoad
            | Op::MaskedStore
            | Op::Gather
            | Op::Scatter
            | Op::AtomicLoad
            | Op::AtomicStore
            | Op::AtomicRmw
            | Op::Cmpxchg
            | Op::Asm
            | Op::AsmBr
            | Op::TargetIntrinsic
            | Op::Suspend
            | Op::Assume
            | Op::Trap
            | Op::Unreachable
            | Op::Resume
            | Op::Cancelled
    )
}

/// Returns whether two `Op::Call` instructions have identical `(ref_id, sig_id, resolved args...)`.
fn same_call_signature_and_args(view: &View<'_>, a: usize, b: usize, alias: &[u32]) -> bool {
    let at_a = to_idx(at_u32(view.data, a));
    let at_b = to_idx(at_u32(view.data, b));
    if at_u32(view.extra, at_a) != at_u32(view.extra, at_b)
        || at_u32(view.extra, at_a + 1) != at_u32(view.extra, at_b + 1)
    {
        return false;
    }
    let argc_a = to_idx(at_u32(view.extra, at_a + 2));
    let argc_b = to_idx(at_u32(view.extra, at_b + 2));
    if argc_a != argc_b {
        return false;
    }
    for k in 0..argc_a {
        let va = resolve_alias(alias, at_u32(view.extra, at_a + 3 + k));
        let vb = resolve_alias(alias, at_u32(view.extra, at_b + 3 + k));
        if va != vb {
            return false;
        }
    }
    true
}

#[inline]
fn resolve_alias(alias: &[u32], mut v: u32) -> u32 {
    for _ in 0..alias.len() {
        let next = at_u32(alias, to_idx(v));
        if next == NONE || next == v {
            return v;
        }
        v = next;
    }
    v
}

/// Returns whether a block contains only a single `Op::Unreachable` instruction (and 0 params).
#[inline]
fn is_unreachable_only_block(view: &View<'_>, blk: u32) -> bool {
    let range = view.block(Block(blk));
    range.len() == 1 && view.op(range.start) == Op::Unreachable
}

/// Checks if `Op::Switch` at `inst` covers every integer in `lo..=hi` with explicit cases.
fn switch_covers_range<A: Allocator + Copy>(
    view: &View<'_>,
    inst: usize,
    lo: u64,
    hi: u64,
    alloc: &A,
) -> bool {
    if lo > hi {
        return false;
    }
    let span = u128::from(hi) - u128::from(lo) + 1;
    let at = to_idx(at_u32(view.data, inst));
    let scrutinee = to_idx(at_u32(view.extra, at));
    let def_argc = to_idx(at_u32(view.extra, at + 2));
    let cases_at = at + 3 + def_argc;
    let n_cases = to_idx(at_u32(view.extra, cases_at));
    let Ok(n_cases_u128) = u128::try_from(n_cases) else {
        return false;
    };
    if n_cases_u128 < span {
        return false;
    }
    // Since `span <= n_cases`, `span` fits cleanly in a `usize`.
    let Ok(span_usize) = usize::try_from(span) else {
        return false;
    };
    let mut covered = filled(span_usize, false, alloc);
    let width = to_idx(Ty(at_u16(view.tys, scrutinee)).const_words());
    let mut p = cases_at + 1;
    let lo128 = u128::from(lo);
    let hi128 = u128::from(hi);
    for _ in 0..n_cases {
        let mut case_val = 0u128;
        for k in (0..width).rev() {
            case_val = (case_val << 32) | u128::from(at_u32(view.extra, p + k));
        }
        p += width;
        let tgt_argc = to_idx(at_u32(view.extra, p + 1));
        p += 2 + tgt_argc;
        if case_val >= lo128 && case_val <= hi128 {
            if let Ok(off) = usize::try_from(case_val - lo128) {
                set_at(&mut covered, off, true);
            }
        }
    }
    covered.iter().all(|&c| c)
}

/// Returns the block where value `v` is defined (handling `Invoke`/`InvokeIndirect`/`AsmBr`
/// whose result is defined at the head of their normal target block).
#[inline]
fn def_block_of(view: &View<'_>, block_of: &[u32], v: usize) -> u32 {
    let op = view.op(v);
    if matches!(op, Op::Invoke | Op::InvokeIndirect | Op::AsmBr) {
        let at = to_idx(at_u32(view.data, v));
        // Invoke/InvokeIndirect: [Ref/Value, Sig, NormalBlock, UnwindBlock, Values]
        // AsmBr: [Asm, FallthroughBlock, Blocks, Values]
        if op == Op::AsmBr { at_u32(view.extra, at + 1) } else { at_u32(view.extra, at + 2) }
    } else {
        at_u32(block_of, v)
    }
}

/// Extracts entry [`ParamProof`]s directly from LIR's verified signature `param_facts` and
/// `ranges` tables (`ParamFactsRec::NONNULL`, `ParamFactsRec::NOALIAS`, non-wrapping `RangeRec`).
pub fn extract_param_proofs_from_view<A: Allocator + Copy>(
    view: &View<'_>,
    alloc: A,
) -> Vec<ParamProof, A> {
    let mut out: Vec<ParamProof, A> = Vec::new_in(alloc);
    if view.blocks() == 0 {
        return out;
    }
    let sig = view.sig(SigId(view.head.sig));
    let entry_params = view.params(Block(0)).len();
    for (param_idx, prec) in sig.params.iter().enumerate() {
        if param_idx >= entry_params {
            break;
        }
        let Some(fact_idx) = prec.facts.checked_sub(1) else {
            continue;
        };
        let Some(&facts) = view.param_facts.get(to_idx(fact_idx)) else {
            continue;
        };
        let mut non_zero = (facts.bits & crate::func::ParamFactsRec::NONNULL) != 0;
        let no_alias = (facts.bits & crate::func::ParamFactsRec::NOALIAS) != 0;
        let range = facts
            .range
            .checked_sub(1)
            .and_then(|ri| view.ranges.get(to_idx(ri)))
            .and_then(|r| {
                if r.start <= r.end {
                    let lo = u64::try_from(r.start).ok()?;
                    let hi = u64::try_from(r.end).ok()?;
                    if lo >= 1 {
                        non_zero = true;
                    }
                    Some((lo, hi))
                } else {
                    None
                }
            });
        if non_zero || no_alias || range.is_some() {
            out.push(ParamProof { param_idx, non_zero, range, no_alias });
        }
    }
    out
}

/// Applies Rust-semantic parameter proofs automatically extracted from LIR's `param_facts` table
/// together with verified `Flags::PURE` (`#[blaze::pure]` `PureProof`) call GVN + LICM.
pub fn apply_semantic_proofs_auto<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<SemProofOutput<A>, SimplifyError> {
    let proofs = extract_param_proofs_from_view(&view, alloc);
    apply_semantic_proofs(view, proofs.as_slice(), |_| false, alloc)
}

/// Applies Rust-semantic parameter proofs (`NonZero`, enum niche `[lo, hi]` ranges, `NoAlias`)
/// and pure / `#![blaze::sans_io]` call GVN + LICM, then runs `dead` and `verify`.
pub fn apply_semantic_proofs<A: Allocator + Copy>(
    view: View<'_>,
    proofs: &[ParamProof],
    is_pure_callee: impl Fn(u32) -> bool,
    alloc: A,
) -> Result<SemProofOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();
    if blocks == 0 || len == 0 {
        return Ok(SemProofOutput {
            func: view.to_func_in(alloc),
            stats: SemProofStats::default(),
        });
    }

    let mut stats = SemProofStats::default();

    // Map each instruction to its owning block.
    let mut block_of = filled(len, 0u32, &alloc);
    for b in 0..blocks {
        let b32 = to_u32(b);
        for inst in view.block(Block(b32)) {
            set_at(&mut block_of, inst, b32);
        }
    }

    // Build exact dominator tree + predecessor/successor lists.
    let dom = CfgAnalysis::build(&view, alloc);

    // -------------------------------------------------------------------------
    // Phase 1: Seed entry parameter proofs & propagate through `Zext`/`Freeze`.
    // -------------------------------------------------------------------------
    let mut val_non_zero = filled(len, false, &alloc);
    let mut val_range: Vec<Option<(u64, u64)>, A> = filled(len, None, &alloc);
    let mut val_no_alias = filled(len, false, &alloc);

    let entry_params = view.params(Block(0));
    for proof in proofs {
        if proof.param_idx >= entry_params.len() {
            continue;
        }
        let p_inst = entry_params.start + proof.param_idx;
        if proof.non_zero {
            set_at(&mut val_non_zero, p_inst, true);
        }
        if let Some((lo, hi)) = proof.range
            && lo <= hi
        {
            let existing = val_range.get(p_inst).copied().flatten();
            let merged = match existing {
                Some((elo, ehi)) => {
                    let nlo = elo.max(lo);
                    let nhi = ehi.min(hi);
                    if nlo <= nhi { Some((nlo, nhi)) } else { Some((lo, hi)) }
                }
                None => Some((lo, hi)),
            };
            set_at(&mut val_range, p_inst, merged);
        }
        if proof.no_alias {
            set_at(&mut val_no_alias, p_inst, true);
        }
    }

    // Bounded fixed-point propagation through `Op::Zext` and `Op::Freeze`.
    let _ = &val_no_alias;
    for _ in 0..blocks.max(1) + 2 {
        let mut changed = false;
        for inst in 0..len {
            let op = view.op(inst);
            if !matches!(op, Op::Zext | Op::Freeze) {
                continue;
            }
            let src = to_idx(at_u32(view.data, inst));
            if at_bool(&val_non_zero, src) && !at_bool(&val_non_zero, inst) {
                set_at(&mut val_non_zero, inst, true);
                changed = true;
            }
            if let Some(r) = val_range.get(src).copied().flatten()
                && val_range.get(inst).copied().flatten() != Some(r)
            {
                set_at(&mut val_range, inst, Some(r));
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // -------------------------------------------------------------------------
    // Phase 2: Fold `Op::Icmp` using `NonZero` and `[lo, hi]` proofs, and mark
    // exhaustive `Op::Switch` defaults for elision.
    // -------------------------------------------------------------------------
    let mut folded_icmp: Vec<Option<bool>, A> = filled(len, None, &alloc);
    let mut elide_switch_default = filled(len, false, &alloc);

    for b in 0..blocks {
        let b32 = to_u32(b);
        if !dom.is_reachable(b32) {
            continue;
        }
        for inst in view.block(Block(b32)) {
            match view.op(inst) {
                Op::Icmp => {
                    let at = to_idx(at_u32(view.data, inst));
                    let Some(cond) = IntCond::from_word(at_u32(view.extra, at)) else {
                        continue;
                    };
                    let lhs = to_idx(at_u32(view.extra, at + 1));
                    let rhs = to_idx(at_u32(view.extra, at + 2));
                    let eval_pair = if let Some((k, is_ptr)) = const_zero_or_int(&view, rhs) {
                        eval_semantic_icmp(
                            at_bool(&val_non_zero, lhs),
                            val_range.get(lhs).copied().flatten(),
                            cond,
                            k,
                            is_ptr,
                        )
                    } else if let Some((k, is_ptr)) = const_zero_or_int(&view, lhs) {
                        eval_semantic_icmp(
                            at_bool(&val_non_zero, rhs),
                            val_range.get(rhs).copied().flatten(),
                            swap_cond(cond),
                            k,
                            is_ptr,
                        )
                    } else {
                        None
                    };
                    if let Some((res, kind)) = eval_pair {
                        set_at(&mut folded_icmp, inst, Some(res));
                        match kind {
                            FoldKind::NonZero => stats.nonzero_guards_elided += 1,
                            FoldKind::Range => stats.range_checks_elided += 1,
                        }
                    }
                }
                Op::Switch => {
                    let at = to_idx(at_u32(view.data, inst));
                    let scrutinee = to_idx(at_u32(view.extra, at));
                    let def_blk = at_u32(view.extra, at + 1);
                    if is_unreachable_only_block(&view, def_blk) {
                        continue;
                    }
                    if let Some((lo, hi)) = val_range.get(scrutinee).copied().flatten()
                        && switch_covers_range(&view, inst, lo, hi, &alloc)
                    {
                        set_at(&mut elide_switch_default, inst, true);
                        stats.switch_defaults_elided += 1;
                    }
                }
                _ => {}
            }
        }
    }

    // -------------------------------------------------------------------------
    // Phase 3: Pure / `#![blaze::sans_io]` Call GVN (same block + dominators).
    // -------------------------------------------------------------------------
    let mut alias = filled(len, NONE, &alloc);
    let mut removed = filled(len, false, &alloc);

    // Collect pure calls per block in deterministic instruction order.
    let mut block_pure_calls: Vec<Vec<u32, A>, A> = Vec::with_capacity_in(blocks, alloc);
    for _ in 0..blocks {
        block_pure_calls.push(Vec::new_in(alloc));
    }

    // Build dominator-tree preorder so every dominator is processed before its dominated blocks.
    let mut dom_order = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut dstack = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    with alloc = wave_alloc { dstack.push(0) };
    while let Some(b) = dstack.pop() {
        with alloc = wave_alloc { dom_order.push(b) };
        for &child in dom.dom_children(b).iter().rev() {
            with alloc = wave_alloc { dstack.push(child) };
        }
    }

    let mut local_mem_pure_calls = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    for &b in dom_order.iter() {
        local_mem_pure_calls.clear();
        for inst in view.block(Block(b)) {
            if op_may_write_mem(&view, inst, &is_pure_callee) {
                local_mem_pure_calls.clear();
            }
            if !is_eligible_pure_call(&view, inst, &is_pure_callee) {
                continue;
            }
            if call_takes_ptr(&view, inst) {
                // Memory-reading pure calls may only GVN against an identical earlier call in the
                // same block with NO intervening memory write!
                let mut found = NONE;
                for &prev in local_mem_pure_calls.iter() {
                    if same_call_signature_and_args(&view, to_idx(prev), inst, &alias) {
                        found = prev;
                        break;
                    }
                }
                if found != NONE {
                    set_at(&mut alias, inst, found);
                    set_at(&mut removed, inst, true);
                    stats.pure_calls_deduped += 1;
                } else {
                    with alloc = wave_alloc { local_mem_pure_calls.push(to_u32(inst)) };
                }
                continue;
            }
            // Value-only pure calls (zero pointer arguments) depend solely on their SSA operands:
            // walk up the dominator chain starting at `b` to find an identical earlier pure call.
            let mut found = NONE;
            let mut cur = b;
            for _ in 0..blocks {
                if let Some(prevs) = block_pure_calls.get(to_idx(cur)) {
                    for &prev in prevs {
                        if same_call_signature_and_args(&view, to_idx(prev), inst, &alias) {
                            found = prev;
                            break;
                        }
                    }
                }
                if found != NONE || cur == 0 {
                    break;
                }
                cur = at_u32(&dom.idom, to_idx(cur));
            }
            if found != NONE {
                set_at(&mut alias, inst, found);
                set_at(&mut removed, inst, true);
                stats.pure_calls_deduped += 1;
            } else if let Some(bpc) = block_pure_calls.get_mut(to_idx(b)) {
                bpc.push(to_u32(inst));
            }
        }
    }

    // -------------------------------------------------------------------------
    // Phase 4: Non-Speculative Pure-Call LICM (natural loop header -> Jump preheader).
    // -------------------------------------------------------------------------
    // Per block `pre`, list of original instruction indices to hoist right before `pre`'s terminator.
    let mut hoist_into: Vec<Vec<u32, A>, A> = Vec::with_capacity_in(blocks, alloc);
    for _ in 0..blocks {
        hoist_into.push(Vec::new_in(alloc));
    }
    // Original block or hoisted target block of each instruction (updated as instructions hoist).
    let mut effective_block = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(len) },
        move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
    );
    for v in 0..len {
        with alloc = wave_alloc { effective_block.push(def_block_of(&view, &block_of, v)) };
    }
    let mut hoisted = filled(len, false, &alloc);

    for h in 1..blocks {
        let h_u32 = to_u32(h);
        if !dom.is_reachable(h_u32) {
            continue;
        }
        // Identify back-edges (preds dominated by `h`) and outside entry edges.
        let mut back_preds = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
        );
        let mut outside_pre = NONE;
        let mut multiple_outside = false;
        for &p in dom.preds(h_u32) {
            if !dom.is_reachable(p) {
                continue;
            }
            if dom.dominates(h_u32, p) {
                with alloc = wave_alloc { back_preds.push(p) };
            } else if outside_pre == NONE {
                outside_pre = p;
            } else {
                multiple_outside = true;
                break;
            }
        }
        if back_preds.is_empty() || outside_pre == NONE || multiple_outside {
            continue;
        }
        if !dom.dominates(outside_pre, h_u32) {
            continue;
        }
        let pre = to_idx(outside_pre);
        let pre_term = view.terminator(Block(outside_pre));
        // Require unconditional `Jump` from `outside_pre` into `h_u32` so hoisting into
        // `outside_pre` is NEVER speculative across a conditional branch!
        if view.op(pre_term) != Op::Jump {
            continue;
        }

        // Compute the natural loop body by backward walk from `back_preds` stopping at `h`.
        let mut in_loop = filled(blocks, false, &alloc);
        let mut lwork = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
        );
        set_at(&mut in_loop, h, true);
        for &bp in back_preds.iter() {
            let bpi = to_idx(bp);
            if !at_bool(&in_loop, bpi) {
                set_at(&mut in_loop, bpi, true);
                with alloc = wave_alloc { lwork.push(bp) };
            }
        }
        let mut reducible = true;
        while let Some(cur) = lwork.pop() {
            if !dom.dominates(h_u32, cur) {
                reducible = false;
                break;
            }
            for &p in dom.preds(cur) {
                if !dom.is_reachable(p) {
                    continue;
                }
                let pi = to_idx(p);
                if !at_bool(&in_loop, pi) {
                    set_at(&mut in_loop, pi, true);
                    with alloc = wave_alloc { lwork.push(p) };
                }
            }
        }
        if !reducible {
            continue;
        }

        // Check whether ANY instruction in the loop body may write memory (blocking LICM for
        // pointer-taking pure calls).
        let mut loop_writes_mem = false;
        'mem_scan: for b_idx in 0..blocks {
            if !at_bool(&in_loop, b_idx) {
                continue;
            }
            for inst in view.block(Block(to_u32(b_idx))) {
                if op_may_write_mem(&view, inst, &is_pure_callee) {
                    loop_writes_mem = true;
                    break 'mem_scan;
                }
            }
        }

        // Only hoist calls from header `h_u32` (guaranteed to execute unconditionally on every
        // entry from `outside_pre`), and stop scanning at the first instruction that may trap,
        // diverge, or depend on an earlier check/side-effect. NEVER speculatively hoist a
        // potentially-trapping or pointer-reading call out of a 0-trip loop body!
        for inst in view.block(Block(h_u32)) {
            if at_bool(&removed, inst) || at_bool(&hoisted, inst) {
                continue;
            }
            if !is_eligible_pure_call(&view, inst, &is_pure_callee) {
                if op_may_trap_or_diverge(view.op(inst)) {
                    break;
                }
                continue;
            }
            let takes_ptr = call_takes_ptr(&view, inst);
            if takes_ptr && loop_writes_mem {
                // Can't hoist a memory-reading call out of a loop that writes memory, and because
                // the call itself may trap, stop hoisting later calls past it.
                break;
            }
            let at = to_idx(at_u32(view.data, inst));
            let argc = to_idx(at_u32(view.extra, at + 2));
            let mut all_invariant = true;
            for k in 0..argc {
                let arg = to_idx(resolve_alias(&alias, at_u32(view.extra, at + 3 + k)));
                let arg_blk = at_u32(&effective_block, arg);
                if at_bool(&in_loop, to_idx(arg_blk)) {
                    all_invariant = false;
                    break;
                }
                // Ensure `arg` is defined strictly before `pre`'s terminator so hoisting into
                // `pre` preserves SSA dominance.
                if arg_blk == outside_pre {
                    if !at_bool(&hoisted, arg) && arg >= pre_term {
                        all_invariant = false;
                        break;
                    }
                } else if !dom.dominates(arg_blk, outside_pre) {
                    all_invariant = false;
                    break;
                }
            }
            if !all_invariant {
                // This pure call stays in `h_u32` and may trap; do not hoist later calls past it.
                break;
            }

            // If an identical value-only pure call already exists in `pre` (or was already hoisted
            // into `pre`), deduplicate against it instead of emitting a duplicate.
            let mut dup_in_pre = NONE;
            if !takes_ptr && let Some(pre_calls) = block_pure_calls.get(pre) {
                for &prev in pre_calls {
                    if same_call_signature_and_args(&view, to_idx(prev), inst, &alias) {
                        dup_in_pre = prev;
                        break;
                    }
                }
            }
            if dup_in_pre != NONE {
                set_at(&mut alias, inst, dup_in_pre);
                set_at(&mut removed, inst, true);
                stats.pure_calls_deduped += 1;
            } else {
                set_at(&mut hoisted, inst, true);
                set_at(&mut effective_block, inst, outside_pre);
                if let Some(hi_vec) = hoist_into.get_mut(pre) {
                    hi_vec.push(to_u32(inst));
                }
                if !takes_ptr && let Some(bpc) = block_pure_calls.get_mut(pre) {
                    bpc.push(to_u32(inst));
                }
                stats.pure_calls_hoisted += 1;
            }
        }

        // Phase 4b: Verified `#[blaze::pure]` (`Flags::PURE`) value-only calls are total
        // (`EffectSet::PURE`: zero panic/trap, zero diverge, zero memory reads/writes), so they
        // hoist safely out of ANY block in the natural loop body even across arbitrary memory
        // stores!
        for b_idx in 0..blocks {
            if !at_bool(&in_loop, b_idx) {
                continue;
            }
            for inst in view.block(Block(to_u32(b_idx))) {
                if at_bool(&removed, inst) || at_bool(&hoisted, inst) {
                    continue;
                }
                if !is_verified_total_pure_call(&view, inst) {
                    continue;
                }
                let at = to_idx(at_u32(view.data, inst));
                let argc = to_idx(at_u32(view.extra, at + 2));
                let mut all_invariant = true;
                for k in 0..argc {
                    let arg = to_idx(resolve_alias(&alias, at_u32(view.extra, at + 3 + k)));
                    let arg_blk = at_u32(&effective_block, arg);
                    if at_bool(&in_loop, to_idx(arg_blk)) {
                        all_invariant = false;
                        break;
                    }
                    if arg_blk == outside_pre {
                        if !at_bool(&hoisted, arg) && arg >= pre_term {
                            all_invariant = false;
                            break;
                        }
                    } else if !dom.dominates(arg_blk, outside_pre) {
                        all_invariant = false;
                        break;
                    }
                }
                if !all_invariant {
                    continue;
                }
                let mut dup_in_pre = NONE;
                if let Some(pre_calls) = block_pure_calls.get(pre) {
                    for &prev in pre_calls {
                        if same_call_signature_and_args(&view, to_idx(prev), inst, &alias) {
                            dup_in_pre = prev;
                            break;
                        }
                    }
                }
                if dup_in_pre != NONE {
                    set_at(&mut alias, inst, dup_in_pre);
                    set_at(&mut removed, inst, true);
                    stats.pure_calls_deduped += 1;
                } else {
                    set_at(&mut hoisted, inst, true);
                    set_at(&mut effective_block, inst, outside_pre);
                    if let Some(hi_vec) = hoist_into.get_mut(pre) {
                        hi_vec.push(to_u32(inst));
                    }
                    if let Some(bpc) = block_pure_calls.get_mut(pre) {
                        bpc.push(to_u32(inst));
                    }
                    stats.pure_calls_hoisted += 1;
                }
            }
        }
    }

    let any_change = stats.nonzero_guards_elided > 0
        || stats.range_checks_elided > 0
        || stats.switch_defaults_elided > 0
        || stats.pure_calls_deduped > 0
        || stats.pure_calls_hoisted > 0;
    if !any_change {
        return Ok(SemProofOutput {
            func: view.to_func_in(alloc),
            stats,
        });
    }

    // -------------------------------------------------------------------------
    // Phase 5: Rebuild `Func<A>` with folded `Icmp`s, elided `Switch` defaults,
    // removed duplicate calls, and hoisted loop-invariant pure calls.
    // -------------------------------------------------------------------------
    let mut func = view.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();

    let need_cold_unreach = stats.switch_defaults_elided > 0;
    let cold_unreach_blk = to_u32(blocks);

    let mut val_map = filled(len, NONE, &alloc);
    // Fixups for any value reference whose target hasn't been emitted yet (non-RPO layouts):
    // `(index_in_column, in_data_col, original_val_id)`.
    let mut val_fixups: Vec<(usize, bool, u32), A> = Vec::new_in(alloc);

    for b in 0..blocks {
        let b32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at_u8(view.block_kinds, b));
        let range = view.block(Block(b32));
        let term = range.end - 1;

        for inst in range {
            // Emit any calls hoisted into `b` right before `b`'s terminator.
            if inst == term {
                if let Some(hb) = hoist_into.get(b) {
                    for &h_inst in hb {
                        let hi = to_idx(h_inst);
                        let new_idx = emit_copied_inst(
                            &view,
                            hi,
                            &alias,
                            &val_map,
                            &mut val_fixups,
                            &mut func,
                        );
                        set_at(&mut val_map, hi, new_idx);
                    }
                }
            }

            if at_bool(&removed, inst) || at_bool(&hoisted, inst) {
                continue;
            }

            if let Some(res) = folded_icmp.get(inst).copied().flatten() {
                let idx = to_u32(func.ops.len());
                func.ops.push(Op::Iconst.to_byte());
                func.flags.push(0);
                func.tys.push(Ty::I1.0);
                func.data.push(u32::from(res));
                func.attrs.push(0);
                func.locs.push(at_u32(view.locs, inst));
                set_at(&mut val_map, inst, idx);
                continue;
            }

            if at_bool(&elide_switch_default, inst) {
                let idx = emit_switch_with_unreachable_default(
                    &view,
                    inst,
                    cold_unreach_blk,
                    &alias,
                    &val_map,
                    &mut val_fixups,
                    &mut func,
                );
                set_at(&mut val_map, inst, idx);
                continue;
            }

            let mapped = emit_copied_inst(&view, inst, &alias, &val_map, &mut val_fixups, &mut func);
            set_at(&mut val_map, inst, mapped);
        }
    }

    if need_cold_unreach {
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(block_kind_byte(BlockKind::Cold));
        func.ops.push(Op::Unreachable.to_byte());
        func.flags.push(0);
        func.tys.push(Ty::NONE.0);
        func.data.push(0);
        func.attrs.push(0);
        func.locs.push(0);
    }

    // Patch any deferred value fixups.
    for &(place, in_data, orig_v) in &val_fixups {
        let resolved = resolve_alias(&alias, orig_v);
        let mapped = at_u32(&val_map, to_idx(resolved));
        if mapped == NONE {
            return Err(SimplifyError::Refused {
                inst: to_idx(orig_v),
                what: "unresolved value reference after semantic proof rewrite",
            });
        }
        if in_data {
            set_at(&mut func.data, place, mapped);
        } else {
            set_at(&mut func.extra, place, mapped);
        }
    }

    crate::verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    let cleaned = dead(func.view(), alloc)?;
    crate::verify::verify_in(cleaned.view(), cleaned.allocator()).map_err(SimplifyError::Verify)?;
    Ok(SemProofOutput { func: cleaned, stats })
}

#[inline]
fn map_val_or_fixup<A: Allocator>(
    orig_v: u32,
    alias: &[u32],
    val_map: &[u32],
    val_fixups: &mut Vec<(usize, bool, u32), A>,
    place: usize,
    in_data: bool,
) -> u32 {
    let resolved = resolve_alias(alias, orig_v);
    let mapped = at_u32(val_map, to_idx(resolved));
    if mapped == NONE {
        val_fixups.push((place, in_data, resolved));
        0
    } else {
        mapped
    }
}

fn emit_copied_inst<A: Allocator>(
    view: &View<'_>,
    inst: usize,
    alias: &[u32],
    val_map: &[u32],
    val_fixups: &mut Vec<(usize, bool, u32), A>,
    func: &mut Func<A>,
) -> u32 {
    let op = view.op(inst);
    let op_raw = at_u8(view.ops, inst);
    let flags = at_u8(view.flags, inst);
    let ty = at_u16(view.tys, inst);
    let attr = at_u32(view.attrs, inst);
    let loc = at_u32(view.locs, inst);
    let inst_data = at_u32(view.data, inst);
    let next_idx = func.ops.len();
    let data = match op.info().layout {
        Layout::None => 0,
        Layout::Data(Field::Value) => {
            map_val_or_fixup(inst_data, alias, val_map, val_fixups, next_idx, true)
        }
        Layout::Data(_) => inst_data,
        Layout::Extra(fields) => {
            let src = to_idx(inst_data);
            let dst = to_u32(func.extra.len());
            let mut p = src;
            let mut scrutinee = None;
            for &f in fields {
                match f {
                    Field::Value => {
                        let ev = at_u32(view.extra, p);
                        scrutinee = Some(ev);
                        let place = func.extra.len();
                        let mv = map_val_or_fixup(ev, alias, val_map, val_fixups, place, false);
                        func.extra.push(mv);
                        p += 1;
                    }
                    Field::Values => {
                        let n_u32 = at_u32(view.extra, p);
                        let n = to_idx(n_u32);
                        func.extra.push(n_u32);
                        p += 1;
                        for k in 0..n {
                            let place = func.extra.len();
                            let mv = map_val_or_fixup(
                                at_u32(view.extra, p + k),
                                alias,
                                val_map,
                                val_fixups,
                                place,
                                false,
                            );
                            func.extra.push(mv);
                        }
                        p += n;
                    }
                    Field::Blocks => {
                        let n_u32 = at_u32(view.extra, p);
                        let n = to_idx(n_u32);
                        func.extra.push(n_u32);
                        p += 1;
                        for k in 0..n {
                            func.extra.push(at_u32(view.extra, p + k));
                        }
                        p += n;
                    }
                    Field::Target => {
                        func.extra.push(at_u32(view.extra, p));
                        let n_u32 = at_u32(view.extra, p + 1);
                        let n = to_idx(n_u32);
                        func.extra.push(n_u32);
                        p += 2;
                        for k in 0..n {
                            let place = func.extra.len();
                            let mv = map_val_or_fixup(
                                at_u32(view.extra, p + k),
                                alias,
                                val_map,
                                val_fixups,
                                place,
                                false,
                            );
                            func.extra.push(mv);
                        }
                        p += n;
                    }
                    Field::Cases => {
                        let n_u32 = at_u32(view.extra, p);
                        let n = to_idx(n_u32);
                        func.extra.push(n_u32);
                        p += 1;
                        let s_val = scrutinee.unwrap_or_else(|| at_u32(view.extra, src));
                        let w = to_idx(Ty(at_u16(view.tys, to_idx(s_val))).const_words());
                        for _ in 0..n {
                            for k in 0..w {
                                func.extra.push(at_u32(view.extra, p + k));
                            }
                            p += w;
                            func.extra.push(at_u32(view.extra, p));
                            let an_u32 = at_u32(view.extra, p + 1);
                            let an = to_idx(an_u32);
                            func.extra.push(an_u32);
                            p += 2;
                            for k in 0..an {
                                let place = func.extra.len();
                                let mv = map_val_or_fixup(
                                    at_u32(view.extra, p + k),
                                    alias,
                                    val_map,
                                    val_fixups,
                                    place,
                                    false,
                                );
                                func.extra.push(mv);
                            }
                            p += an;
                        }
                    }
                    Field::Mask => {
                        let n_u32 = at_u32(view.extra, p);
                        let n = to_idx(n_u32);
                        func.extra.push(n_u32);
                        p += 1;
                        for k in 0..n {
                            func.extra.push(at_u32(view.extra, p + k));
                        }
                        p += n;
                    }
                    Field::Const => {
                        let w = to_idx(Ty(ty).const_words());
                        for k in 0..w {
                            func.extra.push(at_u32(view.extra, p + k));
                        }
                        p += w;
                    }
                    _ => {
                        func.extra.push(at_u32(view.extra, p));
                        p += 1;
                    }
                }
            }
            dst
        }
    };
    let idx = to_u32(func.ops.len());
    func.ops.push(op_raw);
    func.flags.push(flags);
    func.tys.push(ty);
    func.data.push(data);
    func.attrs.push(attr);
    func.locs.push(loc);
    idx
}

/// Emits `Op::Switch` at `inst` with its default target redirected to `(cold_unreach_blk, &[])`.
fn emit_switch_with_unreachable_default<A: Allocator>(
    view: &View<'_>,
    inst: usize,
    cold_unreach_blk: u32,
    alias: &[u32],
    val_map: &[u32],
    val_fixups: &mut Vec<(usize, bool, u32), A>,
    func: &mut Func<A>,
) -> u32 {
    let src = to_idx(at_u32(view.data, inst));
    let dst = to_u32(func.extra.len());
    let scrutinee = at_u32(view.extra, src);
    let place = func.extra.len();
    let mv_scrut = map_val_or_fixup(scrutinee, alias, val_map, val_fixups, place, false);
    func.extra.push(mv_scrut);

    // Replace default target with `(cold_unreach_blk, 0 args)`.
    let old_def_argc = to_idx(at_u32(view.extra, src + 2));
    func.extra.push(cold_unreach_blk);
    func.extra.push(0);

    // Copy all explicit cases verbatim with remapped argument values.
    let mut p = src + 3 + old_def_argc;
    let n_cases_u32 = at_u32(view.extra, p);
    let n_cases = to_idx(n_cases_u32);
    func.extra.push(n_cases_u32);
    p += 1;
    let w = to_idx(Ty(at_u16(view.tys, to_idx(scrutinee))).const_words());
    for _ in 0..n_cases {
        for k in 0..w {
            func.extra.push(at_u32(view.extra, p + k));
        }
        p += w;
        func.extra.push(at_u32(view.extra, p));
        let an_u32 = at_u32(view.extra, p + 1);
        let an = to_idx(an_u32);
        func.extra.push(an_u32);
        p += 2;
        for k in 0..an {
            let ap = func.extra.len();
            let mv = map_val_or_fixup(at_u32(view.extra, p + k), alias, val_map, val_fixups, ap, false);
            func.extra.push(mv);
        }
        p += an;
    }

    let idx = to_u32(func.ops.len());
    func.ops.push(Op::Switch.to_byte());
    func.flags.push(at_u8(view.flags, inst));
    func.tys.push(at_u16(view.tys, inst));
    func.data.push(dst);
    func.attrs.push(at_u32(view.attrs, inst));
    func.locs.push(at_u32(view.locs, inst));
    idx
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;
    use core::cell::Cell;

    use super::*;
    use crate::{
        Flags,
        builder::{Builder, Full, Param, Variadic},
        eval::{self, Bodies, BodyId, Outcome, Val},
        func::{BlockKind, Conv, RefId, RefKind},
    };

    #[test]
    fn nonzero_and_enum_range_eliminate_guards_and_make_switch_exhaustive() {
        // Function taking `(nz: i64 [NonZero], tag: i8 [0..=3]) -> i64`:
        //   if nz == 0 { trap(1); }
        //   let q = 100 / nz;
        //   let tag64 = zext tag as i64;
        //   if tag64 > 3 { trap(2); }
        //   match tag64 { 0 => q + 10, 1 => q + 20, 2 => q + 30, 3 => q + 40, _ => trap(3) }
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I8)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [
            entry,
            trap_zero,
            after_div,
            trap_range,
            do_switch,
            arm0,
            arm1,
            arm2,
            arm3,
            arm_def,
        ] = [(); 10].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let nz = b.param(Ty::I64);
        let tag = b.param(Ty::I8);
        let z64 = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(IntCond::Eq, nz, z64);
        b.br(Flags::NONE, is_zero, (trap_zero, &[]), (after_div, &[]));

        b.begin(trap_zero);
        b.trap(1);

        b.begin(after_div);
        let k100 = b.iconst(Ty::I64, 100);
        let q = b.binary(Op::Udiv, Flags::NONE, k100, nz);
        let tag64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, tag);
        let k3 = b.iconst(Ty::I64, 3);
        let oob = b.icmp(IntCond::Ugt, tag64, k3);
        b.br(Flags::NONE, oob, (trap_range, &[]), (do_switch, &[]));

        b.begin(trap_range);
        b.trap(2);

        b.begin(do_switch);
        b.switch(
            tag64,
            (arm_def, &[]),
            &[
                (0, (arm0, &[])),
                (1, (arm1, &[])),
                (2, (arm2, &[])),
                (3, (arm3, &[])),
            ],
        );

        b.begin(arm0);
        let k10 = b.iconst(Ty::I64, 10);
        let r0 = b.binary(Op::Add, Flags::NONE, q, k10);
        b.ret(&[r0]);

        b.begin(arm1);
        let k20 = b.iconst(Ty::I64, 20);
        let r1 = b.binary(Op::Add, Flags::NONE, q, k20);
        b.ret(&[r1]);

        b.begin(arm2);
        let k30 = b.iconst(Ty::I64, 30);
        let r2 = b.binary(Op::Add, Flags::NONE, q, k30);
        b.ret(&[r2]);

        b.begin(arm3);
        let k40 = b.iconst(Ty::I64, 40);
        let r3 = b.binary(Op::Add, Flags::NONE, q, k40);
        b.ret(&[r3]);

        b.begin(arm_def);
        b.trap(3);

        let func = b.finish_checked().unwrap();

        let proofs = [
            ParamProof { param_idx: 0, non_zero: true, range: None, no_alias: false },
            ParamProof { param_idx: 1, non_zero: false, range: Some((0, 3)), no_alias: false },
        ];
        let out = apply_semantic_proofs(func.view(), &proofs, |_| false, TestHeap).unwrap();

        assert_eq!(out.stats.nonzero_guards_elided, 1, "NonZero guard must be elided");
        assert_eq!(out.stats.range_checks_elided, 1, "enum range check must be elided");
        assert_eq!(out.stats.switch_defaults_elided, 1, "4-case enum switch default must become Unreachable");

        let ov = out.func.view();
        assert!(
            !(0..ov.len()).any(|i| ov.op(i) == Op::Trap),
            "all div-by-zero, range, and default traps must be eliminated"
        );

        // Verify the surviving `Op::Switch`'s default points to a `BlockKind::Cold` `Unreachable`-only block.
        let sw_inst = (0..ov.len()).find(|&i| ov.op(i) == Op::Switch).expect("switch remains");
        let def_blk = ov.extra[ov.data[sw_inst] as usize + 1];
        assert_eq!(ov.block_kind(Block(def_blk)), BlockKind::Cold);
        let def_range = ov.block(Block(def_blk));
        assert_eq!(def_range.len(), 1);
        assert_eq!(ov.op(def_range.start), Op::Unreachable);

        // Semantic equivalence verified via `eval::run_in` across valid inputs.
        for &nz_v in &[1u128, 2, 4, 5, 10, 25] {
            for tag_v in 0u128..=3 {
                let Outcome::Returned(orig) =
                    eval::run_in(func.view(), &[Val::Int(nz_v), Val::Int(tag_v)], 10_000, TestHeap).unwrap()
                else {
                    panic!("orig did not return");
                };
                let Outcome::Returned(opt) =
                    eval::run_in(ov, &[Val::Int(nz_v), Val::Int(tag_v)], 10_000, TestHeap).unwrap()
                else {
                    panic!("opt did not return");
                };
                assert_eq!(orig, opt, "mismatch for nz={nz_v}, tag={tag_v}");
            }
        }
    }

    #[test]
    fn pure_call_gvn_and_licm_hoist_out_of_loop() {
        const ROOT: BodyId = BodyId([1; 32]);
        const PURE_F: BodyId = BodyId([2; 32]);

        // Pure callee `f(x: i64) -> i64 = x * 3 + 7`.
        let mut fb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let f_sig = fb.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        fb.set_signature(f_sig);
        let f_entry = fb.create_block(BlockKind::Normal);
        fb.begin(f_entry);
        let fx = fb.param(Ty::I64);
        let k3 = fb.iconst(Ty::I64, 3);
        let k7 = fb.iconst(Ty::I64, 7);
        let mul = fb.binary(Op::Mul, Flags::NONE, fx, k3);
        let res = fb.binary(Op::Add, Flags::NONE, mul, k7);
        fb.ret(&[res]);
        let pure_f = fb.finish_checked().unwrap();

        // Caller `caller(x: i64, n: i64) -> i64` (rotated loop with preheader guard `0 < n`):
        //   let mut acc = 0;
        //   if 0 < n {
        //       // preheader -> do-while header:
        //       do {
        //           let a = f(x);
        //           let b = f(x);
        //           acc += a + b;
        //           i += 1;
        //       } while i < n;
        //   }
        //   acc
        let mut cb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let c_sig = cb.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        cb.set_signature(c_sig);
        let callee_sig = cb.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let f_ref = cb.reference(RefKind::Func, 0);
        let [entry, preheader, header, exit] = [(); 4].map(|_| cb.create_block(BlockKind::Normal));

        cb.begin(entry);
        let x = cb.param(Ty::I64);
        let n = cb.param(Ty::I64);
        let zero = cb.iconst(Ty::I64, 0);
        let has_trips = cb.icmp(IntCond::Ult, zero, n);
        cb.br(Flags::NONE, has_trips, (preheader, &[]), (exit, &[zero]));

        cb.begin(preheader);
        cb.jump((header, &[zero, zero]));

        cb.begin(header);
        let i = cb.param(Ty::I64);
        let acc = cb.param(Ty::I64);
        let c1 = cb.call(Flags::NONE, f_ref, callee_sig, &[x]);
        let c2 = cb.call(Flags::NONE, f_ref, callee_sig, &[x]);
        let pair = cb.binary(Op::Add, Flags::NONE, c1, c2);
        let acc2 = cb.binary(Op::Add, Flags::NONE, acc, pair);
        let one = cb.iconst(Ty::I64, 1);
        let i2 = cb.binary(Op::Add, Flags::NONE, i, one);
        let keep = cb.icmp(IntCond::Ult, i2, n);
        cb.br(Flags::NONE, keep, (header, &[i2, acc2]), (exit, &[acc2]));

        cb.begin(exit);
        let out_acc = cb.param(Ty::I64);
        cb.ret(&[out_acc]);

        let caller = cb.finish_checked().unwrap();

        let out = apply_semantic_proofs(caller.view(), &[], |r| r == f_ref.0, TestHeap).unwrap();
        assert_eq!(out.stats.pure_calls_deduped, 1, "duplicate pure call must be deduped by GVN");
        assert_eq!(out.stats.pure_calls_hoisted, 1, "loop-invariant pure call must be hoisted to preheader");

        let ov = out.func.view();
        let mut calls: Vec<usize, TestHeap> = Vec::new_in(TestHeap);
        for k in 0..ov.len() {
            if ov.op(k) == Op::Call {
                calls.push(k);
            }
        }
        assert_eq!(calls.len(), 1, "exactly one pure call must remain");
        assert!(ov.block(Block(1)).contains(&calls[0]), "surviving pure call must be hoisted into preheader");

        // Verify via `eval::run_calls_in` that values match AND `f(x)` runs 0 times for n=0, ONCE for n>0!
        struct CountingBodies<'a> {
            pure_f: &'a Func<TestHeap>,
            calls: Cell<u32>,
        }
        impl Bodies for CountingBodies<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                if from == ROOT && reference == RefId(0) {
                    self.calls.set(self.calls.get() + 1);
                    Some((PURE_F, self.pure_f.view()))
                } else {
                    None
                }
            }
        }

        for &(xv, nv) in &[(10u128, 0u128), (10, 5), (4, 8), (0, 3), (7, 1)] {
            let orig_bodies = CountingBodies { pure_f: &pure_f, calls: Cell::new(0) };
            let Outcome::Returned(orig_ret) =
                eval::run_calls_in(caller.view(), ROOT, &[Val::Int(xv), Val::Int(nv)], 100_000, &orig_bodies, TestHeap)
                    .unwrap()
            else {
                panic!("orig did not return");
            };
            assert_eq!(orig_bodies.calls.get(), (2 * nv) as u32, "orig must execute f(x) 2*N times");

            let opt_bodies = CountingBodies { pure_f: &pure_f, calls: Cell::new(0) };
            let Outcome::Returned(opt_ret) =
                eval::run_calls_in(ov, ROOT, &[Val::Int(xv), Val::Int(nv)], 100_000, &opt_bodies, TestHeap)
                    .unwrap()
            else {
                panic!("opt did not return");
            };
            assert_eq!(opt_ret, orig_ret, "hoisted result mismatch for x={xv}, n={nv}");
            let want_calls = if nv == 0 { 0 } else { 1 };
            assert_eq!(opt_bodies.calls.get(), want_calls, "hoisted loop must execute f(x) {want_calls} time(s)");
        }
    }

    #[test]
    fn certified_non_zero_elides_zero_guard_only_after_kernel_proof() {
        use blaze_cert::cic_ir::{CicBinOp, CicExpr, CicFn, CicTy};
        use blaze_cert::lean_kernel::DEFAULT_ALLOWED_AXIOMS;
        use blaze_own::Erased;

        let erased = Erased::new(TestHeap);
        let cert_alloc = erased.handle();

        // 1. Negative control: without `requires x >= 1`, `KernelEnv` MUST refuse to mint `NonZero`.
        let mut unconstrained = CicFn::new_in("unconstrained", CicTy::Uint(64), cert_alloc);
        let up0 = unconstrained.add_param("x", CicTy::Uint(64));
        let ux = unconstrained.push_expr(CicExpr::Param(up0));
        unconstrained.set_body(ux);
        let bad = CertifiedParamProof::certify_non_zero(
            &unconstrained,
            0,
            ProveOpts::default_fast(),
            cert_alloc,
        );
        assert!(
            matches!(bad, Err(ProveVerdict::Refuted(_))),
            "unconstrained x must be refuted for NonZero, got {bad:?}"
        );

        // 2. Positive proof: `requires x >= 1 => NonZero(x)` verified by `KernelEnv`.
        let mut constrained = CicFn::new_in("requires_ge_one", CicTy::Uint(64), cert_alloc);
        let p0 = constrained.add_param("x", CicTy::Uint(64));
        let x = constrained.push_expr(CicExpr::Param(p0));
        let one = constrained.push_expr(CicExpr::UintLit(1));
        let ge_one = constrained.push_expr(CicExpr::BinOp { op: CicBinOp::Ge, lhs: x, rhs: one });
        constrained.add_requires(ge_one);
        constrained.set_body(x);

        let certified = CertifiedParamProof::certify_non_zero(
            &constrained,
            0,
            ProveOpts::default_fast(),
            cert_alloc,
        )
        .expect("KernelEnv must prove requires x >= 1 => NonZero(x)");
        assert!(certified.param_proof().non_zero);
        assert!(certified.certificate().round_trip_verified);
        for ax in certified.certificate().axioms.iter() {
            assert!(
                DEFAULT_ALLOWED_AXIOMS.contains(&ax.as_str()),
                "rogue axiom `{ax}` in NonZero certificate"
            );
        }

        // 3. Build LIR: `if nz == 0 { trap(1); } return 100 / nz;` and run certified `semproof`.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, trap_zero, body] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let nz = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(IntCond::Eq, nz, z);
        b.br(Flags::NONE, is_zero, (trap_zero, &[]), (body, &[]));
        b.begin(trap_zero);
        b.trap(1);
        b.begin(body);
        let k100 = b.iconst(Ty::I64, 100);
        let q = b.binary(Op::Udiv, Flags::NONE, k100, nz);
        b.ret(&[q]);
        let func = b.finish_checked().unwrap();

        let out = apply_certified_semantic_proofs(
            func.view(),
            &[certified],
            CertValidateOpts::default_fast(),
            TestHeap,
            cert_alloc,
        )
        .unwrap();

        assert_eq!(out.stats.nonzero_guards_elided, 1, "certified NonZero guard must be elided");
        let ov = out.func.view();
        assert!(
            !(0..ov.len()).any(|i| ov.op(i) == Op::Trap),
            "explicit zero-guard Op::Trap must be eliminated"
        );
        match &out.cert {
            LirCertOutcome::Certified(cert) => {
                assert!(cert.round_trip_verified, "fresh-kernel .export round-trip must pass");
                assert!(!cert.export_text.is_empty());
            }
            other => panic!("expected certified semproof equivalence, got {other:?}"),
        }
    }

    #[test]
    fn certified_range_elides_bounds_check_and_rejects_tighter_range() {
        use blaze_cert::cic_ir::{CicBinOp, CicExpr, CicFn, CicTy};
        use blaze_own::Erased;

        let erased = Erased::new(TestHeap);
        let cert_alloc = erased.handle();

        // Function with `requires tag <= 3`.
        let mut cic = CicFn::new_in("tag_le_3", CicTy::Uint(64), cert_alloc);
        let p0 = cic.add_param("tag", CicTy::Uint(64));
        let tag = cic.push_expr(CicExpr::Param(p0));
        let three = cic.push_expr(CicExpr::UintLit(3));
        let le_three = cic.push_expr(CicExpr::BinOp { op: CicBinOp::Le, lhs: tag, rhs: three });
        cic.add_requires(le_three);
        cic.set_body(tag);

        // Negative control: `InRange { lo: 0, hi: 2 }` fails on `tag = 3`.
        let bad = CertifiedParamProof::certify_range(
            &cic,
            0,
            0,
            2,
            ProveOpts::default_fast(),
            cert_alloc,
        );
        assert!(
            matches!(bad, Err(ProveVerdict::Refuted(_))),
            "tag <= 3 must refute InRange(0..=2), got {bad:?}"
        );

        // Positive proof: `InRange { lo: 0, hi: 3 }`.
        let certified = CertifiedParamProof::certify_range(
            &cic,
            0,
            0,
            3,
            ProveOpts::default_fast(),
            cert_alloc,
        )
        .expect("KernelEnv must prove requires tag <= 3 => InRange(0..=3)");
        assert_eq!(certified.param_proof().range, Some((0, 3)));

        // Build LIR: `if tag > 3 { unreachable; } return tag + 1;`
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, oob_blk, ok_blk] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let t = b.param(Ty::I64);
        let k3 = b.iconst(Ty::I64, 3);
        let oob = b.icmp(IntCond::Ugt, t, k3);
        b.br(Flags::NONE, oob, (oob_blk, &[]), (ok_blk, &[]));
        b.begin(oob_blk);
        b.unreachable();
        b.begin(ok_blk);
        let k1 = b.iconst(Ty::I64, 1);
        let res = b.binary(Op::Add, Flags::NONE, t, k1);
        b.ret(&[res]);
        let func = b.finish_checked().unwrap();

        let out = apply_certified_semantic_proofs(
            func.view(),
            &[certified],
            CertValidateOpts::default_fast(),
            TestHeap,
            cert_alloc,
        )
        .unwrap();

        assert_eq!(out.stats.range_checks_elided, 1, "certified range check must be elided");
        let ov = out.func.view();
        assert!(
            !(0..ov.len()).any(|i| ov.op(i) == Op::Unreachable),
            "dead OOB unreachable block must be eliminated"
        );
        assert!(
            out.cert.is_certified(),
            "certified range optimization must be symbolically verified, got {:?}",
            out.cert
        );
    }

    #[test]
    fn bv_lrat_certifies_bitmask_non_zero_and_feeds_semproof() {
        use blaze_cert::bv_lrat::{BvBinOp, BvBuilder, BvCmp, BvOpts};
        use blaze_cert::pcc::{CertKind, EffectManifest};
        use blaze_own::Erased;

        let erased = Erased::new(TestHeap);
        let cert_alloc = erased.handle();

        // Precondition: `(x & 1) == 1` on `u32` (odd number => guaranteed non-zero).
        let mut bv = BvBuilder::new_in(cert_alloc);
        let x = bv.add_bv_var("x", 32);
        let one = bv.bv_const(1, 32);
        let lsb = bv.bv_bin(BvBinOp::BitAnd, x, one);
        let is_odd = bv.cmp(BvCmp::Eq, lsb, one);
        bv.add_assume(is_odd);

        let (certified, verified) = CertifiedParamProof::certify_non_zero_from_bv(
            "odd_u32_nonzero",
            0,
            x,
            &mut bv,
            BvOpts::default_fast(),
            cert_alloc,
        )
        .expect("BV-LRAT + BLAZE-PCC-V1 must certify `(x & 1) == 1 => x != 0`");

        assert_eq!(verified.item(), "odd_u32_nonzero");
        assert_eq!(verified.kind(), CertKind::BitVecLrat);
        assert_eq!(verified.effects(), EffectManifest::pure_total());
        assert!(verified.checked_steps() > 0, "LRAT TCB checker must check proof steps");
        assert!(certified.param_proof().non_zero);
        assert_eq!(certified.param_proof().param_idx, 0);
        assert!(certified.certificate().round_trip_verified);
        assert!(certified.certificate().axioms.is_empty());
        assert_eq!(certified.pcc_envelope_blake3(), Some(verified.envelope_blake3()));

        // Build LIR: `if x == 0 { trap(1); } return 100 / x;` on `i32` and feed LRAT proof token.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let [entry, trap_zero, body] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let px = b.param(Ty::I32);
        let z = b.iconst(Ty::I32, 0);
        let is_zero = b.icmp(IntCond::Eq, px, z);
        b.br(Flags::NONE, is_zero, (trap_zero, &[]), (body, &[]));
        b.begin(trap_zero);
        b.trap(1);
        b.begin(body);
        let k100 = b.iconst(Ty::I32, 100);
        let q = b.binary(Op::Udiv, Flags::NONE, k100, px);
        b.ret(&[q]);
        let func = b.finish_checked().unwrap();

        let out = apply_certified_semantic_proofs(
            func.view(),
            &[certified],
            CertValidateOpts::default_fast(),
            TestHeap,
            cert_alloc,
        )
        .unwrap();

        assert_eq!(out.stats.nonzero_guards_elided, 1, "BV-LRAT NonZero guard must be elided");
        let ov = out.func.view();
        assert!(
            !(0..ov.len()).any(|i| ov.op(i) == Op::Trap),
            "div-by-zero Op::Trap must be deleted using BV-LRAT proof"
        );
        assert!(
            out.cert.is_certified(),
            "semproof rewrite consuming BV-LRAT NonZero proof must certify, got {:?}",
            out.cert
        );

        for &odd_v in &[1u128, 3, 5, 7, 99, 101] {
            let Outcome::Returned(orig) =
                eval::run_in(func.view(), &[Val::Int(odd_v)], 10_000, TestHeap).unwrap()
            else {
                panic!("orig did not return for x={odd_v}");
            };
            let Outcome::Returned(opt) =
                eval::run_in(ov, &[Val::Int(odd_v)], 10_000, TestHeap).unwrap()
            else {
                panic!("opt did not return for x={odd_v}");
            };
            assert_eq!(orig, opt, "mismatch for odd x={odd_v}");
        }
    }

    #[test]
    fn bv_lrat_rejects_false_non_zero_and_certifies_exact_range() {
        use blaze_cert::bv_lrat::{BvBinOp, BvBuilder, BvCmp, BvOpts};
        use blaze_cert::pcc::{CertKind, EffectManifest};
        use blaze_own::Erased;

        let erased = Erased::new(TestHeap);
        let cert_alloc = erased.handle();

        // 1. Negative control: `(x & 1) == 0` (even) allows `x == 0`, so NonZero MUST be rejected.
        let mut bv_even = BvBuilder::new_in(cert_alloc);
        let xe = bv_even.add_bv_var("x", 32);
        let one_e = bv_even.bv_const(1, 32);
        let zero_e = bv_even.bv_const(0, 32);
        let lsb_e = bv_even.bv_bin(BvBinOp::BitAnd, xe, one_e);
        let is_even = bv_even.cmp(BvCmp::Eq, lsb_e, zero_e);
        bv_even.add_assume(is_even);

        let false_nz = CertifiedParamProof::certify_non_zero_from_bv(
            "even_u32_not_nonzero",
            0,
            xe,
            &mut bv_even,
            BvOpts::default_fast(),
            cert_alloc,
        );
        let err = false_nz.expect_err("even precondition `(x & 1) == 0` must reject NonZero");
        assert!(
            err.as_str().contains("refuted") && err.as_str().contains("x:bv32=0"),
            "expected counterexample x:bv32=0 in error, got `{}`",
            err.as_str()
        );

        // 2. Range negative controls: tighter range `10..=199` and invalid negative unsigned bound.
        let mut bv_tight = BvBuilder::new_in(cert_alloc);
        let xt = bv_tight.add_bv_var("x", 32);
        let t10 = bv_tight.bv_const(10, 32);
        let t200 = bv_tight.bv_const(200, 32);
        let t_ge = bv_tight.cmp(BvCmp::Uge, xt, t10);
        let t_le = bv_tight.cmp(BvCmp::Ule, xt, t200);
        let t_in = bv_tight.pred_and(t_ge, t_le);
        bv_tight.add_assume(t_in);
        let bad_tight = CertifiedParamProof::certify_range_from_bv(
            "u32_range_too_tight",
            0,
            xt,
            10,
            199,
            false,
            &mut bv_tight,
            BvOpts::default_fast(),
            cert_alloc,
        );
        assert!(bad_tight.is_err(), "10..=200 must reject tighter range 10..=199");

        let bad_neg = CertifiedParamProof::certify_range_from_bv(
            "u32_range_neg_lo",
            0,
            xt,
            -1,
            200,
            false,
            &mut bv_tight,
            BvOpts::default_fast(),
            cert_alloc,
        );
        assert!(bad_neg.is_err(), "unsigned range must reject lo < 0");

        // 3. Exact unsigned range proof: `x >= 10 && x <= 200` on `u32`.
        let mut bv_range = BvBuilder::new_in(cert_alloc);
        let xr = bv_range.add_bv_var("x", 32);
        let k10 = bv_range.bv_const(10, 32);
        let k200 = bv_range.bv_const(200, 32);
        let ge10 = bv_range.cmp(BvCmp::Uge, xr, k10);
        let le200 = bv_range.cmp(BvCmp::Ule, xr, k200);
        let in_bounds = bv_range.pred_and(ge10, le200);
        bv_range.add_assume(in_bounds);

        let (certified, verified) = CertifiedParamProof::certify_range_from_bv(
            "u32_range_10_200",
            0,
            xr,
            10,
            200,
            false,
            &mut bv_range,
            BvOpts::default_fast(),
            cert_alloc,
        )
        .expect("BV-LRAT + BLAZE-PCC-V1 must certify `10 <= x <= 200`");

        assert_eq!(verified.item(), "u32_range_10_200");
        assert_eq!(verified.kind(), CertKind::BitVecLrat);
        assert_eq!(verified.effects(), EffectManifest::pure_total());
        assert!(verified.checked_steps() > 0, "LRAT TCB checker must check proof steps");
        assert_eq!(certified.param_proof().range, Some((10, 200)));
        assert_eq!(certified.pcc_envelope_blake3(), Some(verified.envelope_blake3()));

        // Feed the LRAT-minted range token into `apply_certified_semantic_proofs` on `i32` LIR:
        //   if x < 10 { unreachable; }
        //   if x > 200 { unreachable; }
        //   return x + 1;
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let [entry, lo_oob, check_hi, hi_oob, ok_blk] =
            [(); 5].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let px = b.param(Ty::I32);
        let c10 = b.iconst(Ty::I32, 10);
        let below = b.icmp(IntCond::Ult, px, c10);
        b.br(Flags::NONE, below, (lo_oob, &[]), (check_hi, &[]));
        b.begin(lo_oob);
        b.unreachable();
        b.begin(check_hi);
        let c200 = b.iconst(Ty::I32, 200);
        let above = b.icmp(IntCond::Ugt, px, c200);
        b.br(Flags::NONE, above, (hi_oob, &[]), (ok_blk, &[]));
        b.begin(hi_oob);
        b.unreachable();
        b.begin(ok_blk);
        let c1 = b.iconst(Ty::I32, 1);
        let res = b.binary(Op::Add, Flags::NONE, px, c1);
        b.ret(&[res]);
        let func = b.finish_checked().unwrap();

        let out = apply_certified_semantic_proofs(
            func.view(),
            &[certified],
            CertValidateOpts::default_fast(),
            TestHeap,
            cert_alloc,
        )
        .unwrap();

        assert_eq!(out.stats.range_checks_elided, 2, "both lower and upper bounds checks must elide");
        let ov = out.func.view();
        assert!(
            !(0..ov.len()).any(|i| ov.op(i) == Op::Unreachable),
            "dead OOB unreachable blocks must be eliminated"
        );
        assert!(
            out.cert.is_certified(),
            "semproof rewrite consuming BV-LRAT range proof must certify, got {:?}",
            out.cert
        );

        for &v in &[10u128, 42, 100, 200] {
            let Outcome::Returned(orig) =
                eval::run_in(func.view(), &[Val::Int(v)], 10_000, TestHeap).unwrap()
            else {
                panic!("orig did not return for x={v}");
            };
            let Outcome::Returned(opt) =
                eval::run_in(ov, &[Val::Int(v)], 10_000, TestHeap).unwrap()
            else {
                panic!("opt did not return for x={v}");
            };
            assert_eq!(orig, opt, "mismatch for in-range x={v}");
        }

        // 4. Signed range proof: `x >= 1 && x <= 100` using signed 2's-complement predicates.
        let mut bv_signed = BvBuilder::new_in(cert_alloc);
        let xs = bv_signed.add_bv_var("x", 32);
        let s1 = bv_signed.bv_const(1, 32);
        let s100 = bv_signed.bv_const(100, 32);
        let sge = bv_signed.cmp(BvCmp::Sge, xs, s1);
        let sle = bv_signed.cmp(BvCmp::Sle, xs, s100);
        let s_in = bv_signed.pred_and(sge, sle);
        bv_signed.add_assume(s_in);

        let (cert_s, ver_s) = CertifiedParamProof::certify_range_from_bv(
            "i32_signed_range_1_100",
            0,
            xs,
            1,
            100,
            true,
            &mut bv_signed,
            BvOpts::default_fast(),
            cert_alloc,
        )
        .expect("BV-LRAT + BLAZE-PCC-V1 must certify signed `1 <= x <= 100`");
        assert!(ver_s.checked_steps() > 0);
        assert_eq!(cert_s.param_proof().range, Some((1, 100)));
    }
}
