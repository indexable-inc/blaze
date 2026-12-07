//! Regression tests for the `hmac 0.12` + `sha2 0.10` (`CoreWrapper` / `HmacCore` /
//! `CtVariableCoreWrapper` / `typenum::IsLess<U256>`) trait solver step exhaustion (`4,194,304`
//! steps in `NormalizesTo` / `DynCompatible`).
//!
//! When both `sha2::Digest` and `hmac::Mac` are in scope, `mac.update(msg)` previously hit two
//! compounding bugs:
//! 1. `rules/method.rs` eagerly called `failed_impl_clause` (`why_chain`) on the failing
//!    `Digest::update` candidate during `pick_pass`, even though `Mac::update` succeeded in the
//!    same probe group.
//! 2. `blaze-solve`'s `Solver::why_no` disabled the global cache for all nested subgoals under
//!    `why_on`, causing the shared `CoreWrapper`/`HmacCore`/`CtVariableCoreWrapper`/`typenum`
//!    sub-DAG to be re-solved exponentially past `MAX_STEPS` (`4,194,304`).

use crate::asks::Solve;
use crate::diag::{Because, DiagCode};
use crate::fixture::{Bb, Fx};
use crate::ids::{ItemKey, LangItem, Mutbl};
use crate::infer::InferCtx;
use crate::world::{Def, Needs, PClause};
use crate::{Outcome, check};

struct HmacWorld {
    fx: Fx,
    hmac_update_both: ItemKey,
    hmac_update_digest_only: ItemKey,
    hmac_need_digest: ItemKey,
    digest: ItemKey,
}

fn uint_bits(fx: &mut Fx, uterm: ItemKey, b0: ItemKey, b1: ItemKey, uint: ItemKey, bits: &[bool]) -> crate::portable::PTy {
    let mut cur = fx.adt(uterm, &[]);
    let t0 = fx.adt(b0, &[]);
    let t1 = fx.adt(b1, &[]);
    for &bit in bits {
        let b = if bit { t1 } else { t0 };
        cur = fx.adt(uint, &[cur, b]);
    }
    cur
}

fn build_world(include_mac_in_scope: bool) -> HmacWorld {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let clone = fx.tr("Clone", 1, Default::default(), &[]);
    let default = fx.tr("Default", 1, Default::default(), &[]);

    let p0 = fx.param(0);
    let p1 = fx.param(1);
    let p2 = fx.param(2);
    let unit = fx.unit();
    let u8_ = fx.u8();

    // typenum binary integers & comparisons
    let uterm = fx.strukt("UTerm", 0, &[]);
    let b0 = fx.strukt("B0", 0, &[]);
    let b1 = fx.strukt("B1", 0, &[]);
    let uint = fx.strukt("UInt", 2, &[]);
    let less = fx.strukt("Less", 0, &[]);
    let equal = fx.strukt("Equal", 0, &[]);
    let greater = fx.strukt("Greater", 0, &[]);
    let true_ = fx.strukt("True", 0, &[]);
    let false_ = fx.strukt("False", 0, &[]);

    let t_uterm = fx.adt(uterm, &[]);
    let t_b0 = fx.adt(b0, &[]);
    let t_b1 = fx.adt(b1, &[]);
    let t_less = fx.adt(less, &[]);
    let t_equal = fx.adt(equal, &[]);
    let t_greater = fx.adt(greater, &[]);
    let t_true = fx.adt(true_, &[]);
    let t_false = fx.adt(false_, &[]);

    let non_zero = fx.tr("NonZero", 1, Default::default(), &[]);
    fx.imp("impl NonZero for True", 0, t_true, Some((non_zero, &[])), &[], Default::default());

    let pcmp = fx.tr("PrivateCmp", 3, Default::default(), &["Output"]);
    fx.imp("impl<S> PrivateCmp<UTerm, S> for UTerm", 1, t_uterm, Some((pcmp, &[t_uterm, p0])), &[("Output", p0)], Default::default());
    let uint_p0_p1 = fx.adt(uint, &[p0, p1]);
    fx.imp("impl<U, B, S> PrivateCmp<UInt<U, B>, S> for UTerm", 3, t_uterm, Some((pcmp, &[uint_p0_p1, p2])), &[("Output", t_less)], Default::default());
    fx.imp("impl<U, B, S> PrivateCmp<UTerm, S> for UInt<U, B>", 3, uint_p0_p1, Some((pcmp, &[t_uterm, p2])), &[("Output", t_greater)], Default::default());

    let ul_b0 = fx.adt(uint, &[p0, t_b0]);
    let ur_b0 = fx.adt(uint, &[p1, t_b0]);
    let ul_b1 = fx.adt(uint, &[p0, t_b1]);
    let ur_b1 = fx.adt(uint, &[p1, t_b1]);
    let rec_same = fx.alias(pcmp, "Output", &[p0, p1, p2]);
    let c_same = fx.bound(pcmp, &[p0, p1, p2]);
    fx.imp("impl<Ul, Ur, S> PrivateCmp<UInt<Ur, B0>, S> for UInt<Ul, B0>", 3, ul_b0, Some((pcmp, &[ur_b0, p2])), &[("Output", rec_same)], [c_same].into_iter().collect());
    fx.imp("impl<Ul, Ur, S> PrivateCmp<UInt<Ur, B1>, S> for UInt<Ul, B1>", 3, ul_b1, Some((pcmp, &[ur_b1, p2])), &[("Output", rec_same)], [c_same].into_iter().collect());
    let rec_less = fx.alias(pcmp, "Output", &[p0, p1, t_less]);
    let c_less = fx.bound(pcmp, &[p0, p1, t_less]);
    fx.imp("impl<Ul, Ur, S> PrivateCmp<UInt<Ur, B1>, S> for UInt<Ul, B0>", 3, ul_b0, Some((pcmp, &[ur_b1, p2])), &[("Output", rec_less)], [c_less].into_iter().collect());
    let rec_gt = fx.alias(pcmp, "Output", &[p0, p1, t_greater]);
    let c_gt = fx.bound(pcmp, &[p0, p1, t_greater]);
    fx.imp("impl<Ul, Ur, S> PrivateCmp<UInt<Ur, B0>, S> for UInt<Ul, B1>", 3, ul_b1, Some((pcmp, &[ur_b0, p2])), &[("Output", rec_gt)], [c_gt].into_iter().collect());

    let is_less_priv = fx.tr("IsLessPrivate", 3, Default::default(), &["Output"]);
    fx.imp("impl<A, B> IsLessPrivate<B, Less> for A", 2, p0, Some((is_less_priv, &[p1, t_less])), &[("Output", t_true)], Default::default());
    fx.imp("impl<A, B> IsLessPrivate<B, Equal> for A", 2, p0, Some((is_less_priv, &[p1, t_equal])), &[("Output", t_false)], Default::default());
    fx.imp("impl<A, B> IsLessPrivate<B, Greater> for A", 2, p0, Some((is_less_priv, &[p1, t_greater])), &[("Output", t_false)], Default::default());

    let is_less = fx.tr("IsLess", 2, Default::default(), &["Output"]);
    let cmp_eq = fx.alias(pcmp, "Output", &[p0, p1, t_equal]);
    let il_out = fx.alias(is_less_priv, "Output", &[p0, p1, cmp_eq]);
    let il_c0 = fx.bound(pcmp, &[p0, p1, t_equal]);
    let il_c1 = fx.bound(is_less_priv, &[p0, p1, cmp_eq]);
    fx.imp("impl<A, B> IsLess<B> for A", 2, p0, Some((is_less, &[p1])), &[("Output", il_out)], [il_c0, il_c1].into_iter().collect());

    let is_le_priv = fx.tr("IsLessOrEqualPrivate", 3, Default::default(), &["Output"]);
    fx.imp("impl<A, B> IsLessOrEqualPrivate<B, Less> for A", 2, p0, Some((is_le_priv, &[p1, t_less])), &[("Output", t_true)], Default::default());
    fx.imp("impl<A, B> IsLessOrEqualPrivate<B, Equal> for A", 2, p0, Some((is_le_priv, &[p1, t_equal])), &[("Output", t_true)], Default::default());
    fx.imp("impl<A, B> IsLessOrEqualPrivate<B, Greater> for A", 2, p0, Some((is_le_priv, &[p1, t_greater])), &[("Output", t_false)], Default::default());

    let is_le = fx.tr("IsLessOrEqual", 2, Default::default(), &["Output"]);
    let ile_out = fx.alias(is_le_priv, "Output", &[p0, p1, cmp_eq]);
    let ile_c1 = fx.bound(is_le_priv, &[p0, p1, cmp_eq]);
    fx.imp("impl<A, B> IsLessOrEqual<B> for A", 2, p0, Some((is_le, &[p1])), &[("Output", ile_out)], [il_c0, ile_c1].into_iter().collect());

    // U32 = 0b100000, U64 = 0b1000000, U256 = 0b100000000
    let u32_ty = uint_bits(&mut fx, uterm, b0, b1, uint, &[true, false, false, false, false, false]);
    let u64_ty = uint_bits(&mut fx, uterm, b0, b1, uint, &[true, false, false, false, false, false, false]);
    let u256_ty = uint_bits(&mut fx, uterm, b0, b1, uint, &[true, false, false, false, false, false, false, false, false]);

    // digest + hmac types & traits
    let eager = fx.strukt("Eager", 0, &[]);
    let t_eager = fx.adt(eager, &[]);
    let sha_var = fx.strukt("Sha256VarCore", 0, &[]);
    let t_sha_var = fx.adt(sha_var, &[]);
    let ct_var = fx.strukt("CtVariableCoreWrapper", 2, &[]);
    let core_wrap = fx.strukt("CoreWrapper", 1, &[]);
    let hmac_core = fx.strukt("HmacCore", 1, &[]);

    let hash_marker = fx.tr("HashMarker", 1, Default::default(), &[]);
    let mac_marker = fx.tr("MacMarker", 1, Default::default(), &[]);
    let block_size = fx.tr("BlockSizeUser", 1, Default::default(), &["BlockSize"]);
    let output_size = fx.tr("OutputSizeUser", 1, Default::default(), &["OutputSize"]);
    let sup_bs = fx.bound(block_size, &[p0]);
    let buf_kind = fx.tr("BufferKindUser", 1, [sup_bs].into_iter().collect(), &["BufferKind"]);
    let core_proxy = fx.tr("CoreProxy", 1, Default::default(), &["Core"]);
    let update_core = fx.tr("UpdateCore", 1, [sup_bs].into_iter().collect(), &[]);
    let sup_uc = fx.bound(update_core, &[p0]);
    let sup_os = fx.bound(output_size, &[p0]);
    let sup_bk = fx.bound(buf_kind, &[p0]);
    let fixed_core = fx.tr("FixedOutputCore", 1, [sup_uc, sup_os].into_iter().collect(), &[]);
    let var_core = fx.tr("VariableOutputCore", 1, [sup_uc, sup_os, sup_bk].into_iter().collect(), &[]);
    let update = fx.tr("Update", 1, Default::default(), &[]);
    let fixed_out = fx.tr("FixedOutput", 1, [sup_os].into_iter().collect(), &[]);
    let digest = fx.tr("Digest", 1, [sup_os].into_iter().collect(), &[]);
    let mac = fx.tr("Mac", 1, [sup_os].into_iter().collect(), &[]);

    let mut_p0 = fx.r(Mutbl::Mut, p0);
    fx.trait_fn(digest, "update", true, &[mut_p0, u8_], unit);
    fx.trait_fn(mac, "update", true, &[mut_p0, u8_], unit);

    // Register `Digest` BEFORE `Mac` so `pick_pass` probes the failing `Digest` candidate first!
    fx.use_trait(digest);
    if include_mac_in_scope {
        fx.use_trait(mac);
    }

    // Sha256VarCore impls
    fx.imp("impl HashMarker for Sha256VarCore", 0, t_sha_var, Some((hash_marker, &[])), &[], Default::default());
    fx.imp("impl Clone for Sha256VarCore", 0, t_sha_var, Some((clone, &[])), &[], Default::default());
    fx.imp("impl Default for Sha256VarCore", 0, t_sha_var, Some((default, &[])), &[], Default::default());
    fx.imp("impl BlockSizeUser for Sha256VarCore", 0, t_sha_var, Some((block_size, &[])), &[("BlockSize", u64_ty)], Default::default());
    fx.imp("impl OutputSizeUser for Sha256VarCore", 0, t_sha_var, Some((output_size, &[])), &[("OutputSize", u32_ty)], Default::default());
    fx.imp("impl BufferKindUser for Sha256VarCore", 0, t_sha_var, Some((buf_kind, &[])), &[("BufferKind", t_eager)], Default::default());
    fx.imp("impl UpdateCore for Sha256VarCore", 0, t_sha_var, Some((update_core, &[])), &[], Default::default());
    fx.imp("impl VariableOutputCore for Sha256VarCore", 0, t_sha_var, Some((var_core, &[])), &[], Default::default());

    // CtVariableCoreWrapper<T, OutSize> impls
    let ct_ty = fx.adt(ct_var, &[p0, p1]);
    let t_bs = fx.alias(block_size, "BlockSize", &[p0]);
    let t_os = fx.alias(output_size, "OutputSize", &[p0]);
    let t_bk = fx.alias(buf_kind, "BufferKind", &[p0]);
    let t_bs_lt = fx.alias(is_less, "Output", &[t_bs, u256_ty]);
    let out_le = fx.alias(is_le, "Output", &[p1, t_os]);
    let ct_where = |fx: &mut Fx, extra: Option<PClause>| {
        extra.into_iter().chain([
            fx.bound(var_core, &[p0]),
            fx.bound(is_le, &[p1, t_os]),
            fx.bound(non_zero, &[out_le]),
            fx.bound(is_less, &[t_bs, u256_ty]),
            fx.bound(non_zero, &[t_bs_lt]),
        ])
    };
    let c_hm = fx.bound(hash_marker, &[p0]);
    let w = ct_where(&mut fx, Some(c_hm)).collect();
    fx.imp("impl<T, O> HashMarker for CtVariableCoreWrapper<T, O>", 2, ct_ty, Some((hash_marker, &[])), &[], w);
    let c_cl = fx.bound(clone, &[p0]);
    let w = ct_where(&mut fx, Some(c_cl)).collect();
    fx.imp("impl<T, O> Clone for CtVariableCoreWrapper<T, O>", 2, ct_ty, Some((clone, &[])), &[], w);
    let w = ct_where(&mut fx, None).collect();
    fx.imp("impl<T, O> Default for CtVariableCoreWrapper<T, O>", 2, ct_ty, Some((default, &[])), &[], w);
    let w = ct_where(&mut fx, None).collect();
    fx.imp("impl<T, O> BlockSizeUser for CtVariableCoreWrapper<T, O>", 2, ct_ty, Some((block_size, &[])), &[("BlockSize", t_bs)], w);
    let w = ct_where(&mut fx, None).collect();
    fx.imp("impl<T, O> OutputSizeUser for CtVariableCoreWrapper<T, O>", 2, ct_ty, Some((output_size, &[])), &[("OutputSize", p1)], w);
    let w = ct_where(&mut fx, None).collect();
    fx.imp("impl<T, O> BufferKindUser for CtVariableCoreWrapper<T, O>", 2, ct_ty, Some((buf_kind, &[])), &[("BufferKind", t_bk)], w);
    let w = ct_where(&mut fx, None).collect();
    fx.imp("impl<T, O> UpdateCore for CtVariableCoreWrapper<T, O>", 2, ct_ty, Some((update_core, &[])), &[], w);
    let w = ct_where(&mut fx, None).collect();
    fx.imp("impl<T, O> FixedOutputCore for CtVariableCoreWrapper<T, O>", 2, ct_ty, Some((fixed_core, &[])), &[], w);

    // CoreWrapper<T> impls
    let cw_ty = fx.adt(core_wrap, &[p0]);
    let cw_where = |fx: &mut Fx, extras: [Option<PClause>; 2]| {
        extras.into_iter().flatten().chain([
            fx.bound(buf_kind, &[p0]),
            fx.bound(is_less, &[t_bs, u256_ty]),
            fx.bound(non_zero, &[t_bs_lt]),
        ])
    };
    let w = cw_where(&mut fx, [None, None]).collect();
    fx.imp("impl<T> CoreProxy for CoreWrapper<T>", 1, cw_ty, Some((core_proxy, &[])), &[("Core", p0)], w);
    let c_hm = fx.bound(hash_marker, &[p0]);
    let w = cw_where(&mut fx, [Some(c_hm), None]).collect();
    fx.imp("impl<T> HashMarker for CoreWrapper<T>", 1, cw_ty, Some((hash_marker, &[])), &[], w);
    let c_mm = fx.bound(mac_marker, &[p0]);
    let w = cw_where(&mut fx, [Some(c_mm), None]).collect();
    fx.imp("impl<T> MacMarker for CoreWrapper<T>", 1, cw_ty, Some((mac_marker, &[])), &[], w);
    let c_def = fx.bound(default, &[p0]);
    let w = cw_where(&mut fx, [Some(c_def), None]).collect();
    fx.imp("impl<T> Default for CoreWrapper<T>", 1, cw_ty, Some((default, &[])), &[], w);
    let c_os = fx.bound(output_size, &[p0]);
    let w = cw_where(&mut fx, [Some(c_os), None]).collect();
    fx.imp("impl<T> OutputSizeUser for CoreWrapper<T>", 1, cw_ty, Some((output_size, &[])), &[("OutputSize", t_os)], w);
    let c_uc = fx.bound(update_core, &[p0]);
    let w = cw_where(&mut fx, [Some(c_uc), None]).collect();
    fx.imp("impl<T> Update for CoreWrapper<T>", 1, cw_ty, Some((update, &[])), &[], w);
    let c_fc = fx.bound(fixed_core, &[p0]);
    let c_bk_eq = fx.proj(buf_kind, &[p0], "BufferKind", t_eager);
    let w = cw_where(&mut fx, [Some(c_fc), Some(c_bk_eq)]).collect();
    fx.imp("impl<T> FixedOutput for CoreWrapper<T>", 1, cw_ty, Some((fixed_out, &[])), &[], w);

    // HmacCore<D> impls (intentionally lacks `Default` and `HashMarker`, like real `hmac 0.12`)
    let hc_ty = fx.adt(hmac_core, &[p0]);
    let d_core = fx.alias(core_proxy, "Core", &[p0]);
    let dc_bs = fx.alias(block_size, "BlockSize", &[d_core]);
    let dc_os = fx.alias(output_size, "OutputSize", &[d_core]);
    let dc_bs_lt = fx.alias(is_less, "Output", &[dc_bs, u256_ty]);
    let hmac_where = |fx: &mut Fx| {
        [
            fx.bound(core_proxy, &[p0]),
            fx.bound(hash_marker, &[d_core]),
            fx.bound(update_core, &[d_core]),
            fx.bound(fixed_core, &[d_core]),
            fx.bound(buf_kind, &[d_core]),
            fx.proj(buf_kind, &[d_core], "BufferKind", t_eager),
            fx.bound(default, &[d_core]),
            fx.bound(clone, &[d_core]),
            fx.bound(is_less, &[dc_bs, u256_ty]),
            fx.bound(non_zero, &[dc_bs_lt]),
        ]
        .into_iter()
    };
    let w = hmac_where(&mut fx).collect();
    fx.imp("impl<D> MacMarker for HmacCore<D>", 1, hc_ty, Some((mac_marker, &[])), &[], w);
    let w = hmac_where(&mut fx).collect();
    fx.imp("impl<D> BufferKindUser for HmacCore<D>", 1, hc_ty, Some((buf_kind, &[])), &[("BufferKind", t_eager)], w);
    let w = hmac_where(&mut fx).collect();
    fx.imp("impl<D> BlockSizeUser for HmacCore<D>", 1, hc_ty, Some((block_size, &[])), &[("BlockSize", dc_bs)], w);
    let w = hmac_where(&mut fx).collect();
    fx.imp("impl<D> OutputSizeUser for HmacCore<D>", 1, hc_ty, Some((output_size, &[])), &[("OutputSize", dc_os)], w);
    let w = hmac_where(&mut fx).collect();
    fx.imp("impl<D> UpdateCore for HmacCore<D>", 1, hc_ty, Some((update_core, &[])), &[], w);
    let w = hmac_where(&mut fx).collect();
    fx.imp("impl<D> FixedOutputCore for HmacCore<D>", 1, hc_ty, Some((fixed_core, &[])), &[], w);

    // Blanket impls for Digest & Mac
    let d_fo = fx.bound(fixed_out, &[p0]);
    let d_def = fx.bound(default, &[p0]);
    let d_up = fx.bound(update, &[p0]);
    let d_hm = fx.bound(hash_marker, &[p0]);
    let d_mm = fx.bound(mac_marker, &[p0]);
    let imp_digest = fx.imp("impl<D: FixedOutput + Default + Update + HashMarker> Digest for D", 1, p0, Some((digest, &[])), &[], [d_fo, d_def, d_up, d_hm].into_iter().collect());
    fx.impl_fn(imp_digest, "update", true, &[mut_p0, u8_], unit);
    let imp_mac = fx.imp("impl<T: Update + FixedOutput + MacMarker> Mac for T", 1, p0, Some((mac, &[])), &[], [d_up, d_fo, d_mm].into_iter().collect());
    fx.impl_fn(imp_mac, "update", true, &[mut_p0, u8_], unit);

    // Concrete Hmac<Sha256> = CoreWrapper<HmacCore<CoreWrapper<CtVariableCoreWrapper<Sha256VarCore, U32>>>>
    let ct_sha = fx.adt(ct_var, &[t_sha_var, u32_ty]);
    let sha256 = fx.adt(core_wrap, &[ct_sha]);
    let hc_sha = fx.adt(hmac_core, &[sha256]);
    let hmac_sha = fx.adt(core_wrap, &[hc_sha]);

    // Helper `fn need_digest<D: Digest>(_: D)`
    let c_dig = fx.bound(digest, &[p0]);
    let need_digest = fx.func("need_digest", 1, &[p0], unit, [c_dig].into_iter().collect());
    fx.use_path("need_digest", Def::Fn(need_digest));

    let hmac_update_both = fx.func("hmac_update_both", 0, &[hmac_sha, u8_], unit, Default::default());
    let hmac_update_digest_only = fx.func("hmac_update_digest_only", 0, &[hmac_sha, u8_], unit, Default::default());
    let hmac_need_digest = fx.func("hmac_need_digest", 0, &[hmac_sha], unit, Default::default());

    fx.finish();
    HmacWorld { fx, hmac_update_both, hmac_update_digest_only, hmac_need_digest, digest }
}

/// With both `Digest` (first in scope) and `Mac` in scope, `mac.update(msg)` resolves cleanly to
/// `Mac::update` with zero diagnostics, zero `why_no` blowup, and bounded solver steps (Rule 23).
#[test]
fn hmac_sha2_update_with_digest_and_mac_in_scope_stays_bounded() {
    let w = build_world(true);
    let mut b = Bb::new();
    let mac_p = b.param("mac");
    let msg_p = b.param("msg");
    let recv = b.local(mac_p);
    let arg = b.local(msg_p);
    let call = b.method(recv, "update", &[arg]);
    let root = b.block(&[], Some(call));

    let alloc = blaze_own::testing::heap().alloc();
    let bv = b.view(w.hmac_update_both, root);
    let mut ty = InferCtx::new_in(alloc);
    let c = match check(&bv, &w.fx, &mut ty, &Needs::new_in(alloc), alloc) {
        Ok(Outcome::Done(c)) => c,
        Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
        Err(e) => panic!("check failed (must not exhaust MAX_STEPS): {e}"),
    };
    let mut solve = Solve::default();
    ty.add_solver_counts(&mut solve);
    let steps = solve.stats.frames + solve.stats.candidates + solve.stats.reruns;
    assert!(c.diags.is_empty(), "expected 0 diagnostics, got {:?}", c.diags);
    assert!(solve.stats.cache_hits > 0, "expected solver cache hits > 0 (Rule 23), got {:?}", solve.stats);
    assert!(steps < 2_500, "expected < 2,500 solver steps (was 4,194,304+ blowup), got {steps}: {:?}", solve.stats);
}

/// When only `Digest` is in scope, `mac.update(msg)` reports E0599 (`NoMethod`) naming the unmet
/// `Digest` impl clause via `first_unmet_candidate` + `why_no`, without exhausting `MAX_STEPS`.
#[test]
fn hmac_sha2_missing_method_digest_only_reports_e0599_bounded() {
    let w = build_world(false);
    let mut b = Bb::new();
    let mac_p = b.param("mac");
    let msg_p = b.param("msg");
    let recv = b.local(mac_p);
    let arg = b.local(msg_p);
    let call = b.method(recv, "update", &[arg]);
    let root = b.block(&[], Some(call));

    let alloc = blaze_own::testing::heap().alloc();
    let bv = b.view(w.hmac_update_digest_only, root);
    let mut ty = InferCtx::new_in(alloc);
    let c = match check(&bv, &w.fx, &mut ty, &Needs::new_in(alloc), alloc) {
        Ok(Outcome::Done(c)) => c,
        Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
        Err(e) => panic!("check failed (must not exhaust MAX_STEPS): {e}"),
    };
    let mut solve = Solve::default();
    ty.add_solver_counts(&mut solve);
    let steps = solve.stats.frames + solve.stats.candidates + solve.stats.reruns;
    assert!(
        c.diags.len() == 1 && c.diags[0].code == DiagCode::NoMethod,
        "expected single E0599, got {:?}",
        c.diags
    );
    let Some(Because::Unmet { goal: crate::diag::UnmetGoal::Trait { trait_, .. }, leaf: Some(_) }) = c.diags[0].because else {
        panic!("expected E0599 with unmet Digest bound and failing leaf clause, got {:?}", c.diags[0].because);
    };
    assert!(trait_ == w.digest, "expected unmet Digest trait");
    assert!(solve.stats.cache_hits > 0, "expected solver cache hits > 0 (Rule 23), got {:?}", solve.stats);
    assert!(steps < 5_000, "expected < 5,000 solver steps on E0599 why_no walk, got {steps}: {:?}", solve.stats);
}

/// Calling `need_digest(mac)` triggers an E0277 (`Unsatisfied`) diagnostic whose `why_no` walk
/// reuses cached `Yes` subgoals and stays well below `MAX_STEPS`.
#[test]
fn hmac_sha2_unsatisfied_digest_bound_reports_e0277_bounded() {
    let w = build_world(true);
    let mut b = Bb::new();
    let mac_p = b.param("mac");
    let callee = b.path(&["need_digest"]);
    let arg = b.local(mac_p);
    let call = b.call(callee, &[arg]);
    let root = b.block(&[], Some(call));

    let alloc = blaze_own::testing::heap().alloc();
    let bv = b.view(w.hmac_need_digest, root);
    let mut ty = InferCtx::new_in(alloc);
    let c = match check(&bv, &w.fx, &mut ty, &Needs::new_in(alloc), alloc) {
        Ok(Outcome::Done(c)) => c,
        Ok(Outcome::Need(n)) => panic!("unexpected Need: {:?}", n.questions),
        Err(e) => panic!("check failed (must not exhaust MAX_STEPS): {e}"),
    };
    let mut solve = Solve::default();
    ty.add_solver_counts(&mut solve);
    let steps = solve.stats.frames + solve.stats.candidates + solve.stats.reruns;
    assert!(
        c.diags.len() == 1 && c.diags[0].code == DiagCode::Unsatisfied,
        "expected single E0277, got {:?}",
        c.diags
    );
    assert!(solve.stats.cache_hits > 0, "expected solver cache hits > 0 (Rule 23), got {:?}", solve.stats);
    assert!(steps < 5_000, "expected < 5,000 solver steps on E0277 why_no walk, got {steps}: {:?}", solve.stats);
}
