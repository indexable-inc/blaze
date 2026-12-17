//! Borrowed facts from a lowered function head. Source and persisted heads
//! use the same parameter names, effect bounds and trailing capability slots.

use blaze_air::const_eval_seam::{ConstPurityVerdict, ConstUsingCaps, evaluate_const_call_purity};
use blaze_effects::{Declared, EffectSet, ItemRow, MarkError};
use blaze_ty::effect_ty::{EffectRow, EffectVar};
use blaze_typeck::{Name, UsingParam};

use crate::edition::UnitDriverConfig;

/// A complete head. Absence of a head is different from a head with no marks.
#[derive(Clone, Copy, Debug)]
pub struct FrontFunction<'a> {
    pub param_names: &'a [Option<Name>],
    pub effects: ItemRow,
    /// The concrete part before the marks checker widens an open signature.
    pub open_effect_base: Option<EffectSet>,
    pub using_params: &'a [UsingParam],
    pub is_const_fn: bool,
    pub is_unsafe: bool,
    pub is_initializer: bool,
}

impl<'a> FrontFunction<'a> {
    pub fn fn_param_names(&self) -> &'a [Option<Name>] {
        self.param_names
    }

    fn fn_effect_row(&self, callee_edition: UnitDriverConfig) -> Result<EffectRow, MarkError> {
        let edition = callee_edition.effect_edition();
        let declared = self.effects.effective_for_edition(edition)?;
        if let Some(base) = self.open_effect_base {
            // Each signature binds one local variable. Typeck freshens it at each call.
            return Ok(EffectRow::poly(base, EffectVar(0)));
        }
        Ok(EffectRow::concrete(match declared {
            Some(Declared::Exact(row) | Declared::Bound(row)) => row,
            None => edition.unmarked_default(),
        }))
    }

    pub fn fn_using_caps(&self) -> ConstUsingCaps {
        self.using_params.iter().fold(declared_caps(self.effects), |caps, param| {
            caps.union(capability(param.name))
        })
    }

    /// An unsafe function needs an explicit const qualifier. Withhold the
    /// capability proof so typeck cannot infer const eligibility from purity.
    pub fn const_using_caps(&self) -> Option<ConstUsingCaps> {
        (!self.is_unsafe || self.is_const_fn).then(|| self.fn_using_caps())
    }

    /// Typeck asks for initializer identity independently of scalar evaluation.
    /// In particular, a const fn is not itself a constant initializer.
    pub fn const_(&self) -> Option<()> {
        self.is_initializer.then_some(())
    }
}

/// Preserve packed capabilities before CTFE projects the row onto intrinsics.
/// A trusted exemption belongs to the body. Only the bound reaches callers.
pub fn declared_caps(effects: ItemRow) -> ConstUsingCaps {
    let row = match effects {
        ItemRow::Declared(Declared::Exact(row) | Declared::Bound(row)) => row,
        ItemRow::Trusted { bound, .. } => bound,
        ItemRow::Unmarked | ItemRow::Malformed(_) => return ConstUsingCaps::EMPTY,
    };
    let mut caps = ConstUsingCaps::EMPTY;
    for (bit, cap) in [
        (EffectSet::ALLOC, ConstUsingCaps::ALLOC),
        (EffectSet::FS, ConstUsingCaps::FS),
        (EffectSet::NET, ConstUsingCaps::NET),
    ] {
        if row.contains(bit) {
            caps = caps.union(cap);
        }
    }
    caps
}

/// Persisted names are stable hashes, with no source text required for lookup.
/// Unknown names (including unnamed inputs) cannot grant arena authority.
pub fn capability(name: Name) -> ConstUsingCaps {
    const HOST: [(Name, ConstUsingCaps); 7] = [
        (Name::of("fs"), ConstUsingCaps::FS),
        (Name::of("net"), ConstUsingCaps::NET),
        (Name::of("clock"), ConstUsingCaps::CLOCK),
        (Name::of("env"), ConstUsingCaps::ENV),
        (Name::of("rand"), ConstUsingCaps::RAND),
        (Name::of("out"), ConstUsingCaps::OUT),
        (Name::of("cx"), ConstUsingCaps::CX),
    ];
    if name == UsingParam::ALLOC_NAME {
        return ConstUsingCaps::ALLOC;
    }
    HOST.into_iter().find(|(key, _)| *key == name)
        .map_or(ConstUsingCaps::OTHER_HOST, |(_, cap)| cap)
}

/// Keep malformed marks distinct from a well-formed, impure declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstCallDecision {
    Evaluated(ConstPurityVerdict),
    Malformed(MarkError),
    OpenRow,
    UnsafeUnmarked,
}

impl ConstCallDecision {
    /// Only a proof by purity can promote a previously unmarked callee.
    pub fn is_pure_consteval(self) -> bool {
        matches!(self, Self::Evaluated(ConstPurityVerdict::AllowedByPurity))
    }

    /// Legacy rejection stays with the evaluator's ordinary const fn gate.
    pub fn const_purity_denied(self) -> bool {
        matches!(self, Self::Evaluated(ConstPurityVerdict::RejectedImpure { .. })
            | Self::Malformed(_) | Self::OpenRow | Self::UnsafeUnmarked)
    }
}

impl UnitDriverConfig {
    /// Use the defining unit's guarantee. While the marks checker diagnoses
    /// a malformed row, typeck must conservatively assume all intrinsic effects.
    pub fn callee_effect_row(self, head: FrontFunction<'_>) -> EffectRow {
        match head.fn_effect_row(self) {
            Ok(row) => row,
            Err(_) => EffectRow::concrete(EffectSet::INTRINSIC_MASK),
        }
    }

    /// The caller selects the policy. A legacy call never promotes an unmarked
    /// function and never revokes an existing const qualifier based on effects.
    pub fn const_eval_call_decision(
        self,
        callee_edition: UnitDriverConfig,
        callee: FrontFunction<'_>,
    ) -> ConstCallDecision {
        let pure_is_ctfe = self.pure_is_ctfe();
        let (effects, caps) = if pure_is_ctfe {
            let effects = match callee.fn_effect_row(callee_edition) {
                Ok(EffectRow::Concrete(row)) => row,
                Ok(EffectRow::Poly { .. }) => return ConstCallDecision::OpenRow,
                Err(error) => return ConstCallDecision::Malformed(error),
            };
            let Some(caps) = callee.const_using_caps() else {
                return ConstCallDecision::UnsafeUnmarked;
            };
            (effects, caps)
        } else {
            (EffectSet::PURE, ConstUsingCaps::EMPTY)
        };
        ConstCallDecision::Evaluated(evaluate_const_call_purity(
            pure_is_ctfe,
            callee.is_const_fn,
            effects.ctfe_blocking_effects().bits(),
            caps,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::{ConstCallDecision, FrontFunction, UnitDriverConfig};
    use ::edition::BlazeEdition;
    use blaze_air::const_eval_seam::{ConstPurityVerdict, ConstUsingCaps};
    use blaze_effects::{CapSet, Declared, EffectSet, ItemRow, MarkError, check_ctfe_eligibility};
    use blaze_ty::effect_ty::{EffectRow, EffectVar};
    use blaze_typeck::{Mutbl, Name, UsingParam};

    const FUNCTION: FrontFunction<'static> = FrontFunction {
        param_names: &[],
        effects: ItemRow::Unmarked,
        open_effect_base: None,
        using_params: &[],
        is_const_fn: false,
        is_unsafe: false,
        is_initializer: false,
    };

    fn param(name: &str, param_index: u32) -> UsingParam {
        UsingParam { name: Name::of(name), mutbl: Mutbl::Not, param_index }
    }

    #[test]
    fn head_queries_keep_names_and_initializer_identity() {
        let names = [None, Some(Name::of("n"))];
        let head = FrontFunction {
            param_names: &names,
            is_const_fn: true,
            effects: ItemRow::Declared(Declared::Bound(EffectSet::STATE)),
            ..FUNCTION
        };
        assert_eq!(head.fn_param_names(), names.as_slice());
        assert_eq!(UnitDriverConfig::new(None).callee_effect_row(head), EffectRow::concrete(EffectSet::STATE));
        assert_eq!(head.const_(), None);
        assert_eq!(FrontFunction { is_initializer: true, ..FUNCTION }.const_(), Some(()));
    }

    #[test]
    fn capability_names_agree_with_air_and_unknowns_fail_closed() {
        assert_eq!(FUNCTION.fn_using_caps(), ConstUsingCaps::EMPTY);
        for word in ["alloc", "fs", "net", "clock", "env", "rand", "out", "cx", "unknown", ""] {
            let params = [param("alloc", 0), param(word, 1)];
            let head = FrontFunction { using_params: &params, ..FUNCTION };
            assert_eq!(head.fn_using_caps(), ConstUsingCaps::ALLOC.union(ConstUsingCaps::from_cap_name(word)));
            assert_eq!(head.fn_using_caps().is_consteval_compatible(), word == "alloc");
        }
    }

    #[test]
    fn legacy_capabilities_survive_intrinsic_projection_without_using_params() {
        let blaze = UnitDriverConfig::new(Some(BlazeEdition::Blaze2026_11));
        let legacy = UnitDriverConfig::new(None);
        for (row, host_caps) in [(EffectSet::FS, ConstUsingCaps::FS), (EffectSet::NET, ConstUsingCaps::NET)] {
            for declared in [Declared::Exact(row), Declared::Bound(row)] {
                let head = FrontFunction { effects: ItemRow::Declared(declared), ..FUNCTION };
                assert_eq!(head.fn_using_caps(), host_caps);
                assert_eq!(
                    blaze.const_eval_call_decision(legacy, head),
                    ConstCallDecision::Evaluated(ConstPurityVerdict::RejectedImpure {
                        intrinsic_effect_bits: 0,
                        host_caps,
                    }),
                );
            }
        }
        let arena = FrontFunction {
            effects: ItemRow::Declared(Declared::Exact(EffectSet::ALLOC)),
            ..FUNCTION
        };
        assert_eq!(arena.fn_using_caps(), ConstUsingCaps::ALLOC);
        assert!(blaze.const_eval_call_decision(legacy, arena).is_pure_consteval());
    }

    #[test]
    fn unmarked_guarantees_come_from_the_defining_unit() {
        let blaze = UnitDriverConfig::new(Some(BlazeEdition::Blaze2026_11));
        let legacy = UnitDriverConfig::new(None);
        assert_eq!(legacy.callee_effect_row(FUNCTION), EffectRow::concrete(EffectSet::HOST_ALL));
        assert_eq!(blaze.callee_effect_row(FUNCTION), EffectRow::PURE);
        assert!(blaze.const_eval_call_decision(legacy, FUNCTION).const_purity_denied());
        assert!(blaze.const_eval_call_decision(blaze, FUNCTION).is_pure_consteval());
        assert_eq!(
            legacy.const_eval_call_decision(blaze, FUNCTION),
            ConstCallDecision::Evaluated(ConstPurityVerdict::RejectedLegacyNotConst),
        );
    }

    #[test]
    fn open_rows_preserve_the_binder_and_cannot_certify_purity() {
        let blaze = UnitDriverConfig::new(Some(BlazeEdition::Blaze2026_11));
        for base in [EffectSet::PURE, EffectSet::STATE] {
            let head = FrontFunction {
                effects: ItemRow::Declared(Declared::Bound(EffectSet::INTRINSIC_HOST_ALL)),
                open_effect_base: Some(base),
                ..FUNCTION
            };
            assert_eq!(blaze.callee_effect_row(head), EffectRow::poly(base, EffectVar(0)));
            let decision = blaze.const_eval_call_decision(blaze, head);
            assert_eq!(decision, ConstCallDecision::OpenRow);
            assert!(decision.const_purity_denied());
        }
    }

    #[test]
    fn caller_policy_distinguishes_promotion_and_revocation() {
        let blaze = UnitDriverConfig::new(Some(BlazeEdition::Blaze2026_11));
        let legacy = UnitDriverConfig::new(None);
        for is_const_fn in [true, false] {
            for (name, domain) in [("alloc", CapSet::ALLOC), ("fs", CapSet::FS), ("net", CapSet::NET)] {
                let params = [param(name, 0)];
                for row in [EffectSet::PURE, EffectSet::STATE, EffectSet::PANIC] {
                    let head = FrontFunction {
                        using_params: &params,
                        effects: ItemRow::Declared(Declared::Exact(row)),
                        is_const_fn,
                        ..FUNCTION
                    };
                    let expected = check_ctfe_eligibility(row, domain).is_ok();
                    let decision = blaze.const_eval_call_decision(blaze, head);
                    assert_eq!(decision.is_pure_consteval(), expected);
                    assert_eq!(decision.const_purity_denied(), !expected);
                    let old = legacy.const_eval_call_decision(blaze, head);
                    assert!(!old.is_pure_consteval() && !old.const_purity_denied());
                    assert_eq!(old, ConstCallDecision::Evaluated(if is_const_fn {
                        ConstPurityVerdict::AllowedByConstFn
                    } else {
                        ConstPurityVerdict::RejectedLegacyNotConst
                    }));
                }
            }
        }
    }

    #[test]
    fn malformed_or_unsafe_heads_do_not_gain_implicit_const() {
        let config = UnitDriverConfig::new(Some(BlazeEdition::Blaze2026_11));
        let malformed = ItemRow::Malformed(MarkError::UnknownWord);
        for head in [
            FrontFunction { effects: malformed, is_const_fn: true, ..FUNCTION },
            FrontFunction { is_unsafe: true, ..FUNCTION },
        ] {
            let decision = config.const_eval_call_decision(config, head);
            assert!(decision.const_purity_denied());
            assert!(!decision.is_pure_consteval());
        }
        let unsafe_fn = FrontFunction { is_unsafe: true, ..FUNCTION };
        assert_eq!(unsafe_fn.const_using_caps(), None);
        let explicit = FrontFunction { is_const_fn: true, ..unsafe_fn };
        assert_eq!(explicit.const_using_caps(), Some(ConstUsingCaps::EMPTY));
        assert!(config.const_eval_call_decision(config, explicit).is_pure_consteval());
    }
}
