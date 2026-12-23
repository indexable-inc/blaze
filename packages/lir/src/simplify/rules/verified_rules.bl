// @generated table synchronized 1-to-1 with packages/proofs/BlazeSemantics/RewriteVerify.lean
// (zero-TCB Lean 4 verified; master theorem: `BlazeSemantics.RewriteVerify.verifiedRules_all_sound`).
//! Unified Lean-4-verified AIR/LIR rewrite table and zero-allocation rewrite driver.
//!
//! Single canonical home (Rule 30) for all 30 machine-checked rewrite rules in
//! `packages/proofs/BlazeSemantics/RewriteVerify.lean` (`verifiedRules`):
//! - Master soundness theorem: [`MASTER_SOUNDNESS_THEOREM`]
//! - Termination theorem: [`TERMINATION_THEOREM`]
//! - Strong normalization theorem: [`STRONG_NORMALIZATION_THEOREM`]
//! - Compositionality theorem: [`COMPOSITIONALITY_THEOREM`]
//!
//! Wired directly into [`crate::simplify::rules`] via [`apply_verified_rules`], replacing
//! hand-coded duplicate peephole patterns with one Lean-certified table.
#![blaze::sans_io]

use crate::{Flags, IntCond, Op, Value, View};

use super::width_mask;

/// Master Lean 4 soundness theorem covering every rule in [`VERIFIED_AIR_REWRITE_RULES`].
const MASTER_SOUNDNESS_THEOREM: &str = "BlazeSemantics.RewriteVerify.verifiedRules_all_sound";

/// Decidable strict polynomial termination theorem (`rhs.weight < lhs.weight`).
const TERMINATION_THEOREM: &str =
    "BlazeSemantics.RewriteVerify.verifiedRules_strictly_terminating";

/// Instantiated strong normalization theorem (zero rewrite cycles for all substitutions).
const STRONG_NORMALIZATION_THEOREM: &str =
    "BlazeSemantics.RewriteVerify.verifiedRules_instantiate_weight_lt";

/// Contextual congruence and arbitrary-length chaining soundness theorem.
const COMPOSITIONALITY_THEOREM: &str = "BlazeSemantics.RewriteVerify.compose_sound";

/// Exact declarative `.blzrules` rendering of `BlazeSemantics.RewriteVerify.verifiedRules`.
const VERIFIED_RULES_BLZRULES: &str = include_str!("verified_rules.blzrules");

/// One entry in the Lean-generated declarative rewrite table (`renderBlazeComptimeTable`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct VerifiedRewriteSpec {
    name: &'static str,
    category: &'static str,
    lhs: &'static str,
    rhs: &'static str,
    precond: &'static str,
    cost_delta: u32,
    lean_proof: &'static str,
}

/// Authoritative 30-rule declarative table matching `BlazeSemantics.RewriteVerify.verifiedRules`
/// 1-to-1 (`verifiedRules_count : verifiedRules.length = 30`).
const VERIFIED_AIR_REWRITE_RULES: &[VerifiedRewriteSpec] = &[
    VerifiedRewriteSpec {
        name: "add_zero",
        category: "algebra",
        lhs: "(add ?0 0)",
        rhs: "?0",
        precond: "none",
        cost_delta: 1000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_add_zero_sound",
    },
    VerifiedRewriteSpec {
        name: "sub_zero",
        category: "algebra",
        lhs: "(sub ?0 0)",
        rhs: "?0",
        precond: "none",
        cost_delta: 1000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_sub_zero_sound",
    },
    VerifiedRewriteSpec {
        name: "sub_self",
        category: "algebra",
        lhs: "(sub ?0 ?0)",
        rhs: "0",
        precond: "none",
        cost_delta: 1500,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_sub_self_sound",
    },
    VerifiedRewriteSpec {
        name: "mul_zero",
        category: "algebra",
        lhs: "(mul ?0 0)",
        rhs: "0",
        precond: "none",
        cost_delta: 2000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_mul_zero_sound",
    },
    VerifiedRewriteSpec {
        name: "mul_one",
        category: "algebra",
        lhs: "(mul ?0 1)",
        rhs: "?0",
        precond: "none",
        cost_delta: 2000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_mul_one_sound",
    },
    VerifiedRewriteSpec {
        name: "add_const_reassoc",
        category: "algebra",
        lhs: "(add (add ?0 ?c0) ?c1)",
        rhs: "(add ?0 (add ?c0 ?c1))",
        precond: "none",
        cost_delta: 1500,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_add_const_reassoc_sound",
    },
    VerifiedRewriteSpec {
        name: "sub_const_reassoc",
        category: "algebra",
        lhs: "(sub (sub ?0 ?c0) ?c1)",
        rhs: "(sub ?0 (add ?c0 ?c1))",
        precond: "none",
        cost_delta: 1500,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_sub_const_reassoc_sound",
    },
    VerifiedRewriteSpec {
        name: "add_sub_cancel",
        category: "algebra",
        lhs: "(sub (add ?0 ?1) ?1)",
        rhs: "?0",
        precond: "none",
        cost_delta: 2000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_add_sub_cancel_sound",
    },
    VerifiedRewriteSpec {
        name: "sub_add_cancel",
        category: "algebra",
        lhs: "(add (sub ?0 ?1) ?1)",
        rhs: "?0",
        precond: "none",
        cost_delta: 2000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_sub_add_cancel_sound",
    },
    VerifiedRewriteSpec {
        name: "xor_self",
        category: "bitwise",
        lhs: "(xor ?0 ?0)",
        rhs: "0",
        precond: "none",
        cost_delta: 1500,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_xor_self_sound",
    },
    VerifiedRewriteSpec {
        name: "xor_zero",
        category: "bitwise",
        lhs: "(xor ?0 0)",
        rhs: "?0",
        precond: "none",
        cost_delta: 1000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_xor_zero_sound",
    },
    VerifiedRewriteSpec {
        name: "and_self",
        category: "bitwise",
        lhs: "(and ?0 ?0)",
        rhs: "?0",
        precond: "none",
        cost_delta: 1000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_and_self_sound",
    },
    VerifiedRewriteSpec {
        name: "or_self",
        category: "bitwise",
        lhs: "(or ?0 ?0)",
        rhs: "?0",
        precond: "none",
        cost_delta: 1000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_or_self_sound",
    },
    VerifiedRewriteSpec {
        name: "and_zero",
        category: "bitwise",
        lhs: "(and ?0 0)",
        rhs: "0",
        precond: "none",
        cost_delta: 1000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_and_zero_sound",
    },
    VerifiedRewriteSpec {
        name: "or_allones",
        category: "bitwise",
        lhs: "(or ?0 (not 0))",
        rhs: "(not 0)",
        precond: "none",
        cost_delta: 1000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_or_allones_sound",
    },
    VerifiedRewriteSpec {
        name: "and_or_not_select",
        category: "bitwise",
        lhs: "(or (and ?0 ?1) (and ?0 (not ?1)))",
        rhs: "?0",
        precond: "none",
        cost_delta: 2500,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_and_or_not_select_sound",
    },
    VerifiedRewriteSpec {
        name: "demorgan_and",
        category: "bitwise",
        lhs: "(not (and (not ?0) (not ?1)))",
        rhs: "(or ?0 ?1)",
        precond: "none",
        cost_delta: 3000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_demorgan_and_sound",
    },
    VerifiedRewriteSpec {
        name: "demorgan_or",
        category: "bitwise",
        lhs: "(not (or (not ?0) (not ?1)))",
        rhs: "(and ?0 ?1)",
        precond: "none",
        cost_delta: 3000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_demorgan_or_sound",
    },
    VerifiedRewriteSpec {
        name: "mul_pow2_to_shl",
        category: "strength_reduce",
        lhs: "(mul ?0 (shl 1 ?c0))",
        rhs: "(shl ?0 ?c0)",
        precond: "lt64(?c0)",
        cost_delta: 2500,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_mul_pow2_to_shl_sound",
    },
    VerifiedRewriteSpec {
        name: "udiv_pow2_to_lshr",
        category: "strength_reduce",
        lhs: "(udiv ?0 (shl 1 ?c0))",
        rhs: "(lshr ?0 ?c0)",
        precond: "lt64(?c0)",
        cost_delta: 4000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_udiv_pow2_to_lshr_sound",
    },
    VerifiedRewriteSpec {
        name: "urem_pow2_to_and",
        category: "strength_reduce",
        lhs: "(urem ?0 (shl 1 ?c0))",
        rhs: "(and ?0 (sub (shl 1 ?c0) 1))",
        precond: "lt64(?c0)",
        cost_delta: 4000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_urem_pow2_to_and_sound",
    },
    VerifiedRewriteSpec {
        name: "shl_shl_fold",
        category: "shift",
        lhs: "(shl (shl ?0 ?c0) ?c1)",
        rhs: "(shl ?0 (add ?c0 ?c1))",
        precond: "lt64(?c0+?c1)",
        cost_delta: 2000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_shl_shl_fold_sound",
    },
    VerifiedRewriteSpec {
        name: "lshr_lshr_fold",
        category: "shift",
        lhs: "(lshr (lshr ?0 ?c0) ?c1)",
        rhs: "(lshr ?0 (add ?c0 ?c1))",
        precond: "lt64(?c0+?c1)",
        cost_delta: 2000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_lshr_lshr_fold_sound",
    },
    VerifiedRewriteSpec {
        name: "shl_mask_redundant",
        category: "shift",
        lhs: "(and (shl ?0 ?c0) (shl (not 0) ?c0))",
        rhs: "(shl ?0 ?c0)",
        precond: "lt64(?c0)",
        cost_delta: 2000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_shl_mask_redundant_sound",
    },
    VerifiedRewriteSpec {
        name: "select_same_arms",
        category: "select",
        lhs: "(select ?0 ?1 ?1)",
        rhs: "?1",
        precond: "none",
        cost_delta: 2000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_select_same_arms_sound",
    },
    VerifiedRewriteSpec {
        name: "select_const_true",
        category: "select",
        lhs: "(select 1 ?0 ?1)",
        rhs: "?0",
        precond: "none",
        cost_delta: 2000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_select_const_true_sound",
    },
    VerifiedRewriteSpec {
        name: "select_const_false",
        category: "select",
        lhs: "(select 0 ?0 ?1)",
        rhs: "?1",
        precond: "none",
        cost_delta: 2000,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_select_const_false_sound",
    },
    VerifiedRewriteSpec {
        name: "assume_bce_elim",
        category: "bounds",
        lhs: "(assume (cmp_ult ?0 ?1) (cmp_ult ?0 ?1))",
        rhs: "(assume (cmp_ult ?0 ?1) 1)",
        precond: "none",
        cost_delta: 3500,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_assume_bce_elim_sound",
    },
    VerifiedRewriteSpec {
        name: "add_nuw_drop_flag",
        category: "overflow",
        lhs: "(add_nuw ?0 ?1)",
        rhs: "(add ?0 ?1)",
        precond: "none",
        cost_delta: 500,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_add_nuw_drop_flag_sound",
    },
    VerifiedRewriteSpec {
        name: "add_nuw_zero",
        category: "overflow",
        lhs: "(add_nuw ?0 0)",
        rhs: "?0",
        precond: "none",
        cost_delta: 1500,
        lean_proof: "BlazeSemantics.RewriteVerify.rule_add_nuw_zero_sound",
    },
];

/// Dense typed handle for each of the 30 Lean-verified rules in [`VERIFIED_AIR_REWRITE_RULES`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
enum VerifiedRuleId {
    AddZero = 0,
    SubZero = 1,
    SubSelf = 2,
    MulZero = 3,
    MulOne = 4,
    AddConstReassoc = 5,
    SubConstReassoc = 6,
    AddSubCancel = 7,
    SubAddCancel = 8,
    XorSelf = 9,
    XorZero = 10,
    AndSelf = 11,
    OrSelf = 12,
    AndZero = 13,
    OrAllones = 14,
    AndOrNotSelect = 15,
    DemorganAnd = 16,
    DemorganOr = 17,
    MulPow2ToShl = 18,
    UdivPow2ToLshr = 19,
    UremPow2ToAnd = 20,
    ShlShlFold = 21,
    LshrLshrFold = 22,
    ShlMaskRedundant = 23,
    SelectSameArms = 24,
    SelectConstTrue = 25,
    SelectConstFalse = 26,
    AssumeBceElim = 27,
    AddNuwDropFlag = 28,
    AddNuwZero = 29,
}

impl VerifiedRuleId {
    /// Total number of Lean-verified rules (`verifiedRules_count`).
    const COUNT: usize = 30;
}

/// Compile-time invariant check enforcing 1-to-1 parity between `VERIFIED_AIR_REWRITE_RULES`,
/// `verified_rules.blzrules`, and `BlazeSemantics.RewriteVerify.verifiedRules`.
const _: () = {
    const fn starts_with(haystack: &[u8], prefix: &[u8]) -> bool {
        if haystack.len() < prefix.len() {
            return false;
        }
        let mut rest = haystack;
        let mut expected = prefix;
        while let [head, tail @ ..] = expected {
            let [actual, next @ ..] = rest else { return false };
            if *head != *actual {
                return false;
            }
            rest = next;
            expected = tail;
        }
        true
    }

    const fn ends_with(haystack: &[u8], suffix: &[u8]) -> bool {
        haystack.len() >= suffix.len()
            && starts_with(haystack.split_at(haystack.len() - suffix.len()).1, suffix)
    }

    assert!(VERIFIED_AIR_REWRITE_RULES.len() == VerifiedRuleId::COUNT);
    assert!(starts_with(MASTER_SOUNDNESS_THEOREM.as_bytes(), b"BlazeSemantics.RewriteVerify."));
    assert!(starts_with(TERMINATION_THEOREM.as_bytes(), b"BlazeSemantics.RewriteVerify."));
    assert!(starts_with(STRONG_NORMALIZATION_THEOREM.as_bytes(), b"BlazeSemantics.RewriteVerify."));
    assert!(starts_with(COMPOSITIONALITY_THEOREM.as_bytes(), b"BlazeSemantics.RewriteVerify."));

    // A collision-free hash for this generated table. Fail closed on new collisions.
    let mut seen = [false; 1024];
    let mut remaining = VERIFIED_AIR_REWRITE_RULES;
    while let [r, rest @ ..] = remaining {
        remaining = rest;
        assert!(!r.name.is_empty());
        assert!(!r.category.is_empty() && !r.lhs.is_empty() && !r.rhs.is_empty());
        assert!(!r.precond.is_empty() && r.cost_delta > 0);
        assert!(starts_with(r.lean_proof.as_bytes(), b"BlazeSemantics.RewriteVerify.rule_"));
        assert!(ends_with(r.lean_proof.as_bytes(), b"_sound"));
        let mut slot = 0usize;
        let mut name = r.name.as_bytes();
        while let [byte, rest @ ..] = name {
            slot = (slot * 31 + super::rule_data::byte_to_usize(*byte)) % seen.len();
            name = rest;
        }
        let (_, bucket) = seen.split_at_mut(slot);
        assert!(matches!(bucket, [false, ..]), "duplicate verified rule name or name hash collision");
        if let [entry, ..] = bucket {
            *entry = true;
        }
    }

    // Verify `verified_rules.blzrules` has exactly 30 `rule ` lines in 1-to-1 name order.
    let mut bytes = VERIFIED_RULES_BLZRULES.as_bytes();
    let mut rules = VERIFIED_AIR_REWRITE_RULES;
    while !bytes.is_empty() {
        let mut rest = bytes;
        while let [byte, next @ ..] = rest {
            if *byte == b'\n' {
                break;
            }
            rest = next;
        }
        let (line, tail) = bytes.split_at(bytes.len() - rest.len());
        bytes = match tail {
            [_, next @ ..] => next,
            [] => tail,
        };
        let line = if let [content @ .., b'\r'] = line { content } else { line };
        if starts_with(line, b"rule ") {
            assert!(!rules.is_empty());
            if let [rule, next @ ..] = rules {
                let name = rule.name.as_bytes();
                let after_prefix = line.split_at(5).1;
                assert!(starts_with(after_prefix, name));
                assert!(matches!(after_prefix.split_at(name.len()).1, [b' ', ..]));
                assert!(ends_with(line, rule.lean_proof.as_bytes()));
                rules = next;
            }
        }
    }
    assert!(rules.is_empty());
};

/// Read-only environment supplied by `simplify::rules` so [`apply_verified_rules`] performs
/// zero heap allocations and stays decoupled from pass-local arrays.
pub(super) trait VerifiedRuleEnv: super::rule_data::RuleMatchEnv {
    /// Extracts `(inner_lhs, const_rhs)` if `v` is (or is planned as) `expected_op(x, c)`.
    fn match_binary_const(&self, v: u32, expected_op: Op) -> Option<(u32, u128)>;
    /// Checks whether a dominating `Op::Assume(icmp(Ult, lhs, rhs))` holds at the current site.
    fn is_assumed_ult(&self, lhs: u32, rhs: u32) -> (bool, bool);
}

/// Rewrite action produced by [`apply_verified_rules`] with zero heap allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum VerifiedRewriteAction {
    /// Replace every use with an existing dominating SSA value.
    Alias(u32),
    /// Replace with an integer constant of the instruction's result type.
    ConstInt(u128),
    /// Replace with `op(lhs, iconst(rhs_const))`.
    BinaryWithConst { op: Op, lhs: u32, rhs_const: u128 },
    /// Replace with `op(lhs, rhs)` (flagless canonical binary instruction).
    Binary { op: Op, lhs: u32, rhs: u32 },
}

/// Successful match of one Lean-verified rule at an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct VerifiedRewriteHit {
    rule: VerifiedRuleId,
    pub(super) action: VerifiedRewriteAction,
    pub(super) used_color: bool,
}

/// Live, zero-allocation verified rewrite driver backed by [`VERIFIED_AIR_REWRITE_RULES`].
///
/// Matches the instruction at `inst` against the 30 Lean-proved rules from
/// `BlazeSemantics.RewriteVerify.verifiedRules` (soundness: `verifiedRules_all_sound`,
/// strong normalization: `verifiedRules_instantiate_weight_lt`).
#[inline]
pub(super) fn apply_verified_rules<E: VerifiedRuleEnv>(
    view: View<'_>,
    inst: usize,
    env: &E,
) -> Option<VerifiedRewriteHit> {
    // Preserve standalone NUW facts during optimization. Algebraic eliminations
    // such as add_nuw_zero can still consume the flagged instruction.
    match_verified_rule(view, inst, env).filter(|hit| hit.rule != VerifiedRuleId::AddNuwDropFlag)
}

fn match_verified_rule<E: VerifiedRuleEnv>(
    view: View<'_>,
    inst: usize,
    env: &E,
) -> Option<VerifiedRewriteHit> {
    let Ok(inst_id) = u32::try_from(inst) else { return None };
    let op = view.op(inst);
    let ty = view.ty(Value(inst_id));
    if !ty.is_scalar() || !ty.is_int() {
        return None;
    }

    // Rule 28 (`assume_bce_elim`): `assume (i <u n) (i <u n) => assume (i <u n) 1`.
    if op == Op::Icmp {
        let mut o = view.operands(inst);
        let cond = o.int_cond();
        if cond == IntCond::Ult {
            let a = env.resolve_alias(o.value().0);
            let b = env.resolve_alias(o.value().0);
            let a_ty = view.ty(Value(a));
            if a_ty.is_scalar() && a_ty.is_int() {
                let (assumed, col) = env.is_assumed_ult(a, b);
                if assumed {
                    return Some(VerifiedRewriteHit {
                        rule: VerifiedRuleId::AssumeBceElim,
                        action: VerifiedRewriteAction::ConstInt(1),
                        used_color: col,
                    });
                }
            }
        }
        return None;
    }

    let width = ty.bits(view.head.ptr_bits);
    let max_verified_shift = width.min(64);
    let wmask = width_mask(width);
    let mut o = view.operands(inst);

    match op {
        Op::Add => {
            let a = env.resolve_alias(o.value().0);
            let b = env.resolve_alias(o.value().0);
            let (ca_opt, ca_col) = env.resolve_const(a);
            let (cb_opt, cb_col) = env.resolve_const(b);
            let ca = ca_opt.map(|(c, _)| c & wmask);
            let cb = cb_opt.map(|(c, _)| c & wmask);
            let has_nuw = view.flags(inst).contains(Flags::NUW);

            // Commutative constant canonicalization.
            let (lhs, rconst, rconst_col) = if ca.is_some() && cb.is_none() {
                (b, ca, ca_col)
            } else {
                (a, cb, cb_col)
            };

            // Rules 1 & 30: `x + 0 => x` / `add_nuw x 0 => x`.
            if rconst == Some(0) {
                return Some(VerifiedRewriteHit {
                    rule: if has_nuw {
                        VerifiedRuleId::AddNuwZero
                    } else {
                        VerifiedRuleId::AddZero
                    },
                    action: VerifiedRewriteAction::Alias(lhs),
                    used_color: rconst_col,
                });
            }

            // Rule 6: `(x + c0) + c1 => x + (c0 + c1)`.
            if let Some(c1) = rconst {
                if let Some((x, c0)) = env.match_binary_const(lhs, Op::Add) {
                    let sum = c0.wrapping_add(c1) & wmask;
                    let action = if sum == 0 {
                        VerifiedRewriteAction::Alias(x)
                    } else {
                        VerifiedRewriteAction::BinaryWithConst {
                            op: Op::Add,
                            lhs: x,
                            rhs_const: sum,
                        }
                    };
                    return Some(VerifiedRewriteHit {
                        rule: VerifiedRuleId::AddConstReassoc,
                        action,
                        used_color: rconst_col,
                    });
                }
            }

            // Rule 9: `(x - y) + y => x` (both commutative orders).
            if let Some((x, col)) = match_sub_add_cancel(view, a, b, env) {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::SubAddCancel,
                    action: VerifiedRewriteAction::Alias(x),
                    used_color: col,
                });
            }
            if let Some((x, col)) = match_sub_add_cancel(view, b, a, env) {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::SubAddCancel,
                    action: VerifiedRewriteAction::Alias(x),
                    used_color: col,
                });
            }

            // Rule 29: `add_nuw x y => x + y`.
            if has_nuw {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::AddNuwDropFlag,
                    action: VerifiedRewriteAction::Binary { op: Op::Add, lhs: a, rhs: b },
                    used_color: false,
                });
            }
            None
        }
        Op::Sub => {
            let a = env.resolve_alias(o.value().0);
            let b = env.resolve_alias(o.value().0);
            let (cb_opt, cb_col) = env.resolve_const(b);
            let cb = cb_opt.map(|(c, _)| c & wmask);

            // Rule 2: `x - 0 => x`.
            if cb == Some(0) {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::SubZero,
                    action: VerifiedRewriteAction::Alias(a),
                    used_color: cb_col,
                });
            }

            // Rule 3: `x - x => 0`.
            let (same, same_col) = env.vars_equal(a, b);
            if same {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::SubSelf,
                    action: VerifiedRewriteAction::ConstInt(0),
                    used_color: same_col,
                });
            }

            // Rule 7: `(x - c0) - c1 => x - (c0 + c1)`.
            if let Some(c1) = cb {
                if let Some((x, c0)) = env.match_binary_const(a, Op::Sub) {
                    let sum = c0.wrapping_add(c1) & wmask;
                    let action = if sum == 0 {
                        VerifiedRewriteAction::Alias(x)
                    } else {
                        VerifiedRewriteAction::BinaryWithConst {
                            op: Op::Sub,
                            lhs: x,
                            rhs_const: sum,
                        }
                    };
                    return Some(VerifiedRewriteHit {
                        rule: VerifiedRuleId::SubConstReassoc,
                        action,
                        used_color: cb_col,
                    });
                }
            }

            // Rule 8: `(x + y) - y => x` (including commutative `(y + x) - y => x`).
            if let Some((x, col)) = match_add_sub_cancel(view, a, b, cb, cb_col, wmask, env) {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::AddSubCancel,
                    action: VerifiedRewriteAction::Alias(x),
                    used_color: col,
                });
            }
            None
        }
        Op::Mul => {
            let a = env.resolve_alias(o.value().0);
            let b = env.resolve_alias(o.value().0);
            let (ca_opt, ca_col) = env.resolve_const(a);
            let (cb_opt, cb_col) = env.resolve_const(b);
            let ca = ca_opt.map(|(c, _)| c & wmask);
            let cb = cb_opt.map(|(c, _)| c & wmask);
            let (lhs, rconst, rconst_col) = if ca.is_some() && cb.is_none() {
                (b, ca, ca_col)
            } else {
                (a, cb, cb_col)
            };

            match rconst {
                // Rule 4: `x * 0 => 0`.
                Some(0) => Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::MulZero,
                    action: VerifiedRewriteAction::ConstInt(0),
                    used_color: rconst_col,
                }),
                // Rule 5: `x * 1 => x`.
                Some(1) => Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::MulOne,
                    action: VerifiedRewriteAction::Alias(lhs),
                    used_color: rconst_col,
                }),
                // Rule 19: `x * (1 << k) => x << k` for `k < min(width, 64)` (`lt64`).
                Some(c) if c > 1 && c.is_power_of_two() => {
                    let k = c.trailing_zeros();
                    if k < max_verified_shift {
                        Some(VerifiedRewriteHit {
                            rule: VerifiedRuleId::MulPow2ToShl,
                            action: VerifiedRewriteAction::BinaryWithConst {
                                op: Op::Shl,
                                lhs,
                                rhs_const: u128::from(k),
                            },
                            used_color: rconst_col,
                        })
                    } else {
                        None
                    }
                }
                Some(_) | None => None,
            }
        }
        Op::Udiv => {
            let a = env.resolve_alias(o.value().0);
            let b = env.resolve_alias(o.value().0);
            let (cb_opt, cb_col) = env.resolve_const(b);
            if let Some((raw_c, _)) = cb_opt {
                let c = raw_c & wmask;
                // Rule 20: `x /u (1 << k) => x >>u k` for `k < min(width, 64)` (`lt64`).
                if c > 1 && c.is_power_of_two() {
                    let k = c.trailing_zeros();
                    if k < max_verified_shift {
                        return Some(VerifiedRewriteHit {
                            rule: VerifiedRuleId::UdivPow2ToLshr,
                            action: VerifiedRewriteAction::BinaryWithConst {
                                op: Op::Lshr,
                                lhs: a,
                                rhs_const: u128::from(k),
                            },
                            used_color: cb_col,
                        });
                    }
                }
            }
            None
        }
        Op::Urem => {
            let a = env.resolve_alias(o.value().0);
            let b = env.resolve_alias(o.value().0);
            let (cb_opt, cb_col) = env.resolve_const(b);
            if let Some((raw_c, _)) = cb_opt {
                let c = raw_c & wmask;
                // Rule 21: `x %u (1 << k) => x & ((1 << k) - 1)` for `k < min(width, 64)` (`lt64`).
                if c > 1 && c.is_power_of_two() && c.trailing_zeros() < max_verified_shift {
                    return Some(VerifiedRewriteHit {
                        rule: VerifiedRuleId::UremPow2ToAnd,
                        action: VerifiedRewriteAction::BinaryWithConst {
                            op: Op::And,
                            lhs: a,
                            rhs_const: c - 1,
                        },
                        used_color: cb_col,
                    });
                }
            }
            None
        }
        Op::Xor => {
            let a = env.resolve_alias(o.value().0);
            let b = env.resolve_alias(o.value().0);
            let (ca_opt, ca_col) = env.resolve_const(a);
            let (cb_opt, cb_col) = env.resolve_const(b);
            let ca = ca_opt.map(|(c, _)| c & wmask);
            let cb = cb_opt.map(|(c, _)| c & wmask);
            let (lhs, rconst, rconst_col) = if ca.is_some() && cb.is_none() {
                (b, ca, ca_col)
            } else {
                (a, cb, cb_col)
            };

            // Rule 11: `x ^ 0 => x`.
            if rconst == Some(0) {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::XorZero,
                    action: VerifiedRewriteAction::Alias(lhs),
                    used_color: rconst_col,
                });
            }
            // Rule 10: `x ^ x => 0`.
            let (same, same_col) = env.vars_equal(a, b);
            if same {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::XorSelf,
                    action: VerifiedRewriteAction::ConstInt(0),
                    used_color: same_col,
                });
            }
            None
        }
        Op::And => {
            let a = env.resolve_alias(o.value().0);
            let b = env.resolve_alias(o.value().0);
            let (ca_opt, ca_col) = env.resolve_const(a);
            let (cb_opt, cb_col) = env.resolve_const(b);
            let ca = ca_opt.map(|(c, _)| c & wmask);
            let cb = cb_opt.map(|(c, _)| c & wmask);
            let (lhs, rconst, rconst_col) = if ca.is_some() && cb.is_none() {
                (b, ca, ca_col)
            } else {
                (a, cb, cb_col)
            };

            // Rule 14: `x & 0 => 0`.
            if rconst == Some(0) {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::AndZero,
                    action: VerifiedRewriteAction::ConstInt(0),
                    used_color: rconst_col,
                });
            }
            // Rule 12: `x & x => x`.
            let (same, same_col) = env.vars_equal(a, b);
            if same {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::AndSelf,
                    action: VerifiedRewriteAction::Alias(a),
                    used_color: same_col,
                });
            }
            // Rule 24: `(x << k) & (~0 << k) => x << k` for `k < min(width, 64)` (`lt64`).
            if let Some(mask_val) = rconst {
                if let Some((_x, k)) = env.match_binary_const(lhs, Op::Shl) {
                    if k < u128::from(max_verified_shift) {
                        let expected_mask = (wmask << k) & wmask;
                        if mask_val == expected_mask {
                            return Some(VerifiedRewriteHit {
                                rule: VerifiedRuleId::ShlMaskRedundant,
                                action: VerifiedRewriteAction::Alias(lhs),
                                used_color: rconst_col,
                            });
                        }
                    }
                }
            }
            None
        }
        Op::Or => {
            let a = env.resolve_alias(o.value().0);
            let b = env.resolve_alias(o.value().0);
            let (ca_opt, ca_col) = env.resolve_const(a);
            let (cb_opt, cb_col) = env.resolve_const(b);
            let ca = ca_opt.map(|(c, _)| c & wmask);
            let cb = cb_opt.map(|(c, _)| c & wmask);
            let (rconst, rconst_col) = if ca.is_some() && cb.is_none() {
                (ca, ca_col)
            } else {
                (cb, cb_col)
            };

            // Rule 15: `x | ~0 => ~0`.
            if rconst == Some(wmask) {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::OrAllones,
                    action: VerifiedRewriteAction::ConstInt(wmask),
                    used_color: rconst_col,
                });
            }
            // Rule 13: `x | x => x`.
            let (same, same_col) = env.vars_equal(a, b);
            if same {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::OrSelf,
                    action: VerifiedRewriteAction::Alias(a),
                    used_color: same_col,
                });
            }
            // Rule 16: `(x & y) | (x & ~y) => x`.
            if let Some((x, col)) = match_and_or_not_select(view, a, b, env) {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::AndOrNotSelect,
                    action: VerifiedRewriteAction::Alias(x),
                    used_color: col,
                });
            }
            None
        }
        Op::Shl => {
            let a = env.resolve_alias(o.value().0);
            let b = env.resolve_alias(o.value().0);
            let (cb_opt, cb_col) = env.resolve_const(b);
            if let Some((raw_c1, _)) = cb_opt {
                let c1 = raw_c1 & wmask;
                // Rule 22: `(x << c0) << c1 => x << (c0 + c1)` for `c0 + c1 < min(width, 64)`.
                if let Some((x, c0)) = env.match_binary_const(a, Op::Shl) {
                    let lim = u128::from(max_verified_shift);
                    if c0 < lim && c1 < lim && c0 + c1 < lim {
                        return Some(VerifiedRewriteHit {
                            rule: VerifiedRuleId::ShlShlFold,
                            action: VerifiedRewriteAction::BinaryWithConst {
                                op: Op::Shl,
                                lhs: x,
                                rhs_const: c0 + c1,
                            },
                            used_color: cb_col,
                        });
                    }
                }
            }
            None
        }
        Op::Lshr => {
            let a = env.resolve_alias(o.value().0);
            let b = env.resolve_alias(o.value().0);
            let (cb_opt, cb_col) = env.resolve_const(b);
            if let Some((raw_c1, _)) = cb_opt {
                let c1 = raw_c1 & wmask;
                // Rule 23: `(x >>u c0) >>u c1 => x >>u (c0 + c1)` for `c0 + c1 < min(width, 64)`.
                if let Some((x, c0)) = env.match_binary_const(a, Op::Lshr) {
                    let lim = u128::from(max_verified_shift);
                    if c0 < lim && c1 < lim && c0 + c1 < lim {
                        return Some(VerifiedRewriteHit {
                            rule: VerifiedRuleId::LshrLshrFold,
                            action: VerifiedRewriteAction::BinaryWithConst {
                                op: Op::Lshr,
                                lhs: x,
                                rhs_const: c0 + c1,
                            },
                            used_color: cb_col,
                        });
                    }
                }
            }
            None
        }
        Op::Not => {
            let inner = env.resolve_alias(o.value().0);
            let Ok(inner) = usize::try_from(inner) else { return None };
            let inner_op = view.op(inner);
            // Rules 17 & 18: De Morgan's laws `~(~x & ~y) => x | y` and `~(~x | ~y) => x & y`.
            if matches!(inner_op, Op::And | Op::Or) {
                let mut io = view.operands(inner);
                let l = env.resolve_alias(io.value().0);
                let r = env.resolve_alias(io.value().0);
                let Ok(l) = usize::try_from(l) else { return None };
                let Ok(r) = usize::try_from(r) else { return None };
                if view.op(l) == Op::Not && view.op(r) == Op::Not {
                    let x = env.resolve_alias(view.operands(l).value().0);
                    let y = env.resolve_alias(view.operands(r).value().0);
                    let (rule, out_op) = if inner_op == Op::And {
                        (VerifiedRuleId::DemorganAnd, Op::Or)
                    } else {
                        (VerifiedRuleId::DemorganOr, Op::And)
                    };
                    return Some(VerifiedRewriteHit {
                        rule,
                        action: VerifiedRewriteAction::Binary { op: out_op, lhs: x, rhs: y },
                        used_color: false,
                    });
                }
            }
            None
        }
        Op::Select => {
            let c = env.resolve_alias(o.value().0);
            let t = env.resolve_alias(o.value().0);
            let f = env.resolve_alias(o.value().0);

            // Rule 25: `select c x x => x`.
            let (same_arms, same_col) = env.vars_equal(t, f);
            if same_arms {
                return Some(VerifiedRewriteHit {
                    rule: VerifiedRuleId::SelectSameArms,
                    action: VerifiedRewriteAction::Alias(t),
                    used_color: same_col,
                });
            }

            // Rules 26 & 27: `select 1 x y => x` and `select 0 x y => y`.
            let (cc_opt, cc_col) = env.resolve_const(c);
            if let Some((cv, _)) = cc_opt {
                return Some(if cv != 0 {
                    VerifiedRewriteHit {
                        rule: VerifiedRuleId::SelectConstTrue,
                        action: VerifiedRewriteAction::Alias(t),
                        used_color: cc_col,
                    }
                } else {
                    VerifiedRewriteHit {
                        rule: VerifiedRuleId::SelectConstFalse,
                        action: VerifiedRewriteAction::Alias(f),
                        used_color: cc_col,
                    }
                });
            }
            None
        }
        Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
         | Op::Uninit | Op::Neg | Op::Sdiv | Op::Srem | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi
         | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax
         | Op::Smin | Op::Smax | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
         | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev
         | Op::Icmp | Op::Fcmp | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi
         | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv
         | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg
         | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma
         | Op::Fmuladd | Op::Freeze | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed
         | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive
         | Op::SlotDead | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
         | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat
         | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul
         | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin
         | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask
         | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call | Op::CallIndirect
         | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress | Op::ReturnAddress
         | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable | Op::Trap
         | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr
         | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp
         | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::DynAlloca
         | Op::StackSave | Op::StackRestore => None,
    }
}

fn match_sub_add_cancel<E: VerifiedRuleEnv>(
    view: View<'_>,
    sub_cand: u32,
    other: u32,
    env: &E,
) -> Option<(u32, bool)> {
    let Ok(sub_cand) = usize::try_from(sub_cand) else { return None };
    if view.op(sub_cand) != Op::Sub {
        return None;
    }
    let mut so = view.operands(sub_cand);
    let sx = env.resolve_alias(so.value().0);
    let sy = env.resolve_alias(so.value().0);
    let (eq, col) = env.vars_equal(sy, other);
    if eq { Some((sx, col)) } else { None }
}

fn match_add_sub_cancel<E: VerifiedRuleEnv>(
    view: View<'_>,
    add_cand: u32,
    sub_rhs: u32,
    sub_rhs_const: Option<u128>,
    sub_rhs_const_col: bool,
    wmask: u128,
    env: &E,
) -> Option<(u32, bool)> {
    if let Some(c1) = sub_rhs_const {
        if let Some((x, c0)) = env.match_binary_const(add_cand, Op::Add) {
            if (c0 & wmask) == c1 {
                return Some((x, sub_rhs_const_col));
            }
        }
    }
    let Ok(add_cand) = usize::try_from(add_cand) else { return None };
    if view.op(add_cand) != Op::Add {
        return None;
    }
    let mut ao = view.operands(add_cand);
    let ax = env.resolve_alias(ao.value().0);
    let ay = env.resolve_alias(ao.value().0);
    let (eq_y, col_y) = env.vars_equal(ay, sub_rhs);
    if eq_y {
        return Some((ax, col_y));
    }
    let (eq_x, col_x) = env.vars_equal(ax, sub_rhs);
    if eq_x {
        return Some((ay, col_x));
    }
    None
}

fn match_and_or_not_select<E: VerifiedRuleEnv>(
    view: View<'_>,
    a: u32,
    b: u32,
    env: &E,
) -> Option<(u32, bool)> {
    let Ok(a) = usize::try_from(a) else { return None };
    let Ok(b) = usize::try_from(b) else { return None };
    if view.op(a) != Op::And || view.op(b) != Op::And {
        return None;
    }
    let mut ao = view.operands(a);
    let a0 = env.resolve_alias(ao.value().0);
    let a1 = env.resolve_alias(ao.value().0);
    let mut bo = view.operands(b);
    let b0 = env.resolve_alias(bo.value().0);
    let b1 = env.resolve_alias(bo.value().0);

    // Check all 4 pairings of `(x, y)` from `a = (a0 & a1)` and `(x', ~y')` from `b = (b0 & b1)`.
    let pairs = [
        (a0, a1, b0, b1),
        (a0, a1, b1, b0),
        (a1, a0, b0, b1),
        (a1, a0, b1, b0),
    ];
    for (x, y, x2, y2) in pairs {
        let (x_eq, x_col) = env.vars_equal(x, x2);
        if !x_eq {
            continue;
        }
        let Ok(y2_idx) = usize::try_from(y2) else { return None };
        if view.op(y2_idx) == Op::Not {
            let y2_inner = env.resolve_alias(view.operands(y2_idx).value().0);
            let (y_eq, y_col) = env.vars_equal(y, y2_inner);
            if y_eq {
                return Some((x, x_col || y_col));
            }
        }
        let Ok(y_idx) = usize::try_from(y) else { return None };
        if view.op(y_idx) == Op::Not {
            let y_inner = env.resolve_alias(view.operands(y_idx).value().0);
            let (y_eq, y_col) = env.vars_equal(y2, y_inner);
            if y_eq {
                return Some((x, x_col || y_col));
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{MASTER_SOUNDNESS_THEOREM, VERIFIED_AIR_REWRITE_RULES};
    use crate::simplify::sound_tests::must_ok_msg;
    use crate::builder::{Builder, Param, Variadic};
    use crate::eval::{Outcome as LirOutcome, Val as LirVal, run_in as lir_run_in};
    use crate::func::{BlockKind, Conv};
    use crate::{Flags, IntCond, Op, Ty};
    use blaze_own::testing::heap;

    use super::super::{RuleFuel, apply_rules_owned as apply_rules};

    #[test]
    fn verified_table_has_30_rules_with_lean_provenance() {
        assert_eq!(VERIFIED_AIR_REWRITE_RULES.len(), 30);
        assert_eq!(MASTER_SOUNDNESS_THEOREM, "BlazeSemantics.RewriteVerify.verifiedRules_all_sound");
        for (idx, spec) in VERIFIED_AIR_REWRITE_RULES.iter().enumerate() {
            assert!(!spec.name.is_empty(), "rule {idx} has empty name");
            assert!(
                spec.lean_proof.starts_with("BlazeSemantics.RewriteVerify.rule_"),
                "rule `{}` missing RewriteVerify proof provenance",
                spec.name
            );
        }
    }

    #[test]
    fn egraph_fires_verified_rules_end_to_end_with_exact_semantics() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        // Exercise multiple verified rules in one function:
        // 1. `mul_pow2_to_shl`: x * 8 -> x << 3
        // 2. `shl_mask_redundant`: (x << 3) & (~0 << 3) -> x << 3
        // 3. `and_or_not_select`: ((x << 3) & y) | ((x << 3) & ~y) -> x << 3
        // 4. `add_nuw_zero`: add_nuw(v, 0) -> v
        let eight = b.iconst(Ty::I64, 8);
        let mul8 = b.binary(Op::Mul, Flags::NONE, x, eight);
        let mask = b.iconst(Ty::I64, u128::from(!0u64 << 3));
        let masked = b.binary(Op::And, Flags::NONE, mul8, mask);
        let ny = b.unary(Op::Not, Flags::NONE, y);
        let lhs_and = b.binary(Op::And, Flags::NONE, masked, y);
        let rhs_and = b.binary(Op::And, Flags::NONE, masked, ny);
        let recombined = b.binary(Op::Or, Flags::NONE, lhs_and, rhs_and);
        let zero = b.iconst(Ty::I64, 0);
        let res = b.binary(Op::Add, Flags::NUW, recombined, zero);
        b.ret(&[res]);
        let func = must_ok_msg(b.finish_verified(), "valid func").into_func();

        let out = must_ok_msg(apply_rules(func.view(), RuleFuel::default(), alloc), "apply_rules");
        assert!(out.changed, "verified rules must fire");
        assert!(
            out.stats.verified_rules_applied >= 4,
            "expected >= 4 Lean-verified rules applied, got {}",
            out.stats.verified_rules_applied
        );

        let cases: &[(u64, u64)] = &[
            (0, 0),
            (1, 0xFFFF),
            (0x1234_5678_9ABC_DEF0, 0xAAAA_5555_AAAA_5555),
            (u64::MAX, 42),
        ];
        for &(vx, vy) in cases {
            let args = [LirVal::Int(u128::from(vx)), LirVal::Int(u128::from(vy))];
            let before = must_ok_msg(lir_run_in(func.view(), &args, 10_000, alloc), "eval before");
            let after = must_ok_msg(lir_run_in(out.func.view(), &args, 10_000, alloc), "eval after");
            assert_eq!(before, after);
            match after {
                LirOutcome::Returned(vals) => {
                    assert_eq!(vals[0], LirVal::Int(u128::from(vx.wrapping_shl(3))));
                }
                other @ (LirOutcome::Trapped(_) | LirOutcome::Undefined { .. } | LirOutcome::OutOfFuel) => {
                    panic!("unexpected outcome: {other:?}")
                }
            }
        }
    }

    #[test]
    fn egraph_fires_assume_bce_elim_rule_28() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I1)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let i = b.param(Ty::I64);
        let n = b.param(Ty::I64);
        let assume_cmp = b.icmp(IntCond::Ult, i, n);
        b.assume(assume_cmp);
        let checked_cmp = b.icmp(IntCond::Ult, i, n);
        b.ret(&[checked_cmp]);
        let func = must_ok_msg(b.finish_verified(), "valid assume func").into_func();

        let out = must_ok_msg(apply_rules(func.view(), RuleFuel::default(), alloc), "apply_rules");
        assert!(out.changed);
        assert!(out.stats.verified_rules_applied >= 1);
        let args = [LirVal::Int(3), LirVal::Int(10)];
        assert_eq!(
            must_ok_msg(lir_run_in(func.view(), &args, 10_000, alloc), "eval before"),
            must_ok_msg(lir_run_in(out.func.view(), &args, 10_000, alloc), "eval after"),
        );
    }
}
