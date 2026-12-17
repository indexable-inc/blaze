//! Borrowed facts from a lowered function head. Source and persisted heads
//! use the same parameter names, effect bounds and trailing capability slots.

use blaze_air::const_eval_seam::{ConstPurityVerdict, ConstUsingCaps, evaluate_const_call_purity};
use blaze_effects::{Declared, EffectSet, ItemRow, MarkError};
use blaze_ty::effect_ty::{EffectRow, EffectVar};
use blaze_typeck::{Name, UsingParam};

use crate::edition::{CalleeEdition, CallerEdition};

/// The owned trailing slots used by both source and persisted heads.
pub type UsingParams<'a> = blaze_own::Vec<UsingParam, blaze_own::Alloc<'a>>;

// Only these representations guarantee that shared access always yields the
// same slots. Keep the trait private to prevent downstream implementations.
mod sealed {
    use super::{UsingParam, UsingParams};

    pub trait Column: Clone {
        fn params(&self) -> &[UsingParam];
    }

    impl Column for &[UsingParam] {
        fn params(&self) -> &[UsingParam] {
            self
        }
    }

    impl Column for UsingParams<'_> {
        fn params(&self) -> &[UsingParam] {
            self.as_slice()
        }
    }
}

/// Keep the trailing signature slots and their CTFE summary inseparable.
/// The column is immutable after lowering, including across specialization.
#[derive(Debug)]
pub struct FnAuthority<P> {
    effects: ItemRow,
    open_effect_base: Option<EffectSet>,
    explicit_empty_using: bool,
    using_caps: ConstUsingCaps,
    using_params: P,
}

impl<P: sealed::Column> FnAuthority<P> {
    pub fn from_head(
        effects: ItemRow,
        open_effect_base: Option<EffectSet>,
        using_params: P,
        explicit_empty_using: bool,
    ) -> Self {
        let using_caps = using_params.params().iter().fold(declared_caps(effects), |caps, param| {
            caps.union(capability(param.name))
        });
        Self { effects, open_effect_base, using_caps, using_params, explicit_empty_using }
    }

    pub fn inherit_from(source: &Self) -> Self {
        Self::from_head(
            source.effects,
            source.open_effect_base,
            source.using_params.clone(),
            source.explicit_empty_using,
        )
    }

    pub fn using_params(&self) -> &[UsingParam] {
        self.using_params.params()
    }
}

impl<P> FnAuthority<P> {
    pub fn effects(&self) -> ItemRow {
        self.effects
    }

    /// Concrete part before the marks checker widens an open signature.
    pub fn open_effect_base(&self) -> Option<EffectSet> {
        self.open_effect_base
    }

    pub fn explicit_empty_using(&self) -> bool {
        self.explicit_empty_using
    }

    pub fn using_caps(&self) -> ConstUsingCaps {
        self.using_caps
    }
}

/// A complete head. Absence of a head is different from a head with no marks.
#[derive(Debug)]
pub struct FrontFunction<'a, P> {
    pub param_names: &'a [Option<Name>],
    pub authority: &'a FnAuthority<P>,
    pub is_const_fn: bool,
    pub is_unsafe: bool,
    pub is_initializer: bool,
}

impl<P> Copy for FrontFunction<'_, P> {}

impl<P> Clone for FrontFunction<'_, P> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'a, P> FrontFunction<'a, P> {
    pub fn fn_param_names(&self) -> &'a [Option<Name>] {
        self.param_names
    }

    fn fn_effect_row(&self, callee_edition: CalleeEdition) -> Result<EffectRow, MarkError> {
        let edition = callee_edition.config().effect_edition();
        let declared = self.authority.effects().effective_for_edition(edition)?;
        if let Some(base) = self.authority.open_effect_base() {
            // Each signature binds one local variable. Typeck freshens it at each call.
            return Ok(EffectRow::poly(base, EffectVar(0)));
        }
        Ok(EffectRow::concrete(match declared {
            Some(Declared::Exact(row) | Declared::Bound(row)) => row,
            None => edition.unmarked_default(),
        }))
    }

    pub fn fn_using_caps(&self) -> ConstUsingCaps {
        self.authority.using_caps()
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
    blaze_typeck::effect_row::const_using_caps(row, ConstUsingCaps::EMPTY)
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

impl CalleeEdition {
    /// Use the defining unit's guarantee. While the marks checker diagnoses
    /// a malformed row, typeck must conservatively assume all intrinsic effects.
    pub fn callee_effect_row<P>(self, head: FrontFunction<'_, P>) -> EffectRow {
        match head.fn_effect_row(self) {
            Ok(row) => row,
            Err(_) => EffectRow::concrete(EffectSet::INTRINSIC_MASK),
        }
    }
}

impl CallerEdition {
    /// The caller selects the policy. A legacy call never promotes an unmarked
    /// function and never revokes an existing const qualifier based on effects.
    pub fn const_eval_call_decision<P>(
        self,
        callee_edition: CalleeEdition,
        callee: FrontFunction<'_, P>,
    ) -> ConstCallDecision {
        let pure_is_ctfe = self.config().pure_is_ctfe();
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
    use super::{CalleeEdition, CallerEdition, ConstCallDecision, FnAuthority, FrontFunction};
    use crate::edition::UnitDriverConfig;
    use ::edition::BlazeEdition;
    use blaze_air::const_eval_seam::{ConstPurityVerdict, ConstUsingCaps};
    use blaze_effects::{CapSet, Declared, EffectSet, ItemRow, MarkError, check_ctfe_eligibility};
    use blaze_ty::effect_ty::{EffectRow, EffectVar};
    use blaze_typeck::{Mutbl, Name, UsingParam};

    fn function<P>(authority: &FnAuthority<P>) -> FrontFunction<'_, P> {
        FrontFunction {
            param_names: &[],
            authority,
            is_const_fn: false,
            is_unsafe: false,
            is_initializer: false,
        }
    }

    const NO_PARAMS: &[UsingParam] = &[];

    #[test]
    fn owned_parameter_view_is_copy() {
        fn _assert_copy<T: Copy>() {}
        _assert_copy::<FrontFunction<'static, super::UsingParams<'static>>>();
    }

    fn unmarked() -> FnAuthority<&'static [UsingParam]> {
        FnAuthority::from_head(ItemRow::Unmarked, None, NO_PARAMS, false)
    }

    fn param(name: &str, param_index: u32) -> UsingParam {
        UsingParam { name: Name::of(name), mutbl: Mutbl::Not, param_index }
    }

    #[test]
    fn head_queries_keep_names_and_initializer_identity() {
        let names = [None, Some(Name::of("n"))];
        let authority = FnAuthority::from_head(ItemRow::Declared(Declared::Bound(EffectSet::STATE)), None, NO_PARAMS, false);
        let head = FrontFunction { param_names: &names, is_const_fn: true, ..function(&authority) };
        assert_eq!(head.fn_param_names(), names.as_slice());
        assert_eq!(CalleeEdition::new(UnitDriverConfig::new(None)).callee_effect_row(head), EffectRow::concrete(EffectSet::STATE));
        assert_eq!(head.const_(), None);
        assert_eq!(FrontFunction { is_initializer: true, ..head }.const_(), Some(()));
    }

    #[test]
    fn specialization_preserves_an_explicit_empty_using_clause() {
        let source = FnAuthority::from_head(ItemRow::Unmarked, None, NO_PARAMS, true);
        let inherited = FnAuthority::inherit_from(&source);
        assert!(inherited.explicit_empty_using());
        assert!(!unmarked().explicit_empty_using());
    }

    #[test]
    fn capability_names_agree_with_air_and_unknowns_fail_closed() {
        assert_eq!(unmarked().using_caps(), ConstUsingCaps::EMPTY);
        for word in ["alloc", "fs", "net", "clock", "env", "rand", "out", "cx", "unknown", ""] {
            let params = [param("alloc", 0), param(word, 1)];
            let source = FnAuthority::from_head(ItemRow::Unmarked, None, params.as_slice(), false);
            let inherited = FnAuthority::inherit_from(&source);
            assert_eq!(inherited.using_params(), params.as_slice());
            let head = function(&inherited);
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
                let authority = FnAuthority::from_head(ItemRow::Declared(declared), None, NO_PARAMS, false);
                let head = function(&authority);
                assert_eq!(head.fn_using_caps(), host_caps);
                assert_eq!(
                    CallerEdition::new(blaze).const_eval_call_decision(CalleeEdition::new(legacy), head),
                    ConstCallDecision::Evaluated(ConstPurityVerdict::RejectedImpure {
                        intrinsic_effect_bits: 0,
                        host_caps,
                    }),
                );
            }
        }
        let authority = FnAuthority::from_head(ItemRow::Declared(Declared::Exact(EffectSet::ALLOC)), None, NO_PARAMS, false);
        let arena = function(&authority);
        assert_eq!(arena.fn_using_caps(), ConstUsingCaps::ALLOC);
        assert!(CallerEdition::new(blaze).const_eval_call_decision(CalleeEdition::new(legacy), arena).is_pure_consteval());
    }

    #[test]
    fn unmarked_guarantees_come_from_the_defining_unit() {
        let blaze = UnitDriverConfig::new(Some(BlazeEdition::Blaze2026_11));
        let legacy = UnitDriverConfig::new(None);
        let authority = unmarked();
        let head = function(&authority);
        assert_eq!(CalleeEdition::new(legacy).callee_effect_row(head), EffectRow::concrete(EffectSet::HOST_ALL));
        assert_eq!(CalleeEdition::new(blaze).callee_effect_row(head), EffectRow::PURE);
        assert!(CallerEdition::new(blaze).const_eval_call_decision(CalleeEdition::new(legacy), head).const_purity_denied());
        assert!(CallerEdition::new(blaze).const_eval_call_decision(CalleeEdition::new(blaze), head).is_pure_consteval());
        assert_eq!(
            CallerEdition::new(legacy).const_eval_call_decision(CalleeEdition::new(blaze), head),
            ConstCallDecision::Evaluated(ConstPurityVerdict::RejectedLegacyNotConst),
        );
    }

    #[test]
    fn open_rows_preserve_the_binder_and_cannot_certify_purity() {
        let blaze = UnitDriverConfig::new(Some(BlazeEdition::Blaze2026_11));
        for base in [EffectSet::PURE, EffectSet::STATE] {
            let authority = FnAuthority::from_head(ItemRow::Declared(Declared::Bound(EffectSet::INTRINSIC_HOST_ALL)), Some(base), NO_PARAMS, false);
            let inherited = FnAuthority::inherit_from(&authority);
            let head = function(&inherited);
            assert_eq!(CalleeEdition::new(blaze).callee_effect_row(head), EffectRow::poly(base, EffectVar(0)));
            let decision = CallerEdition::new(blaze).const_eval_call_decision(CalleeEdition::new(blaze), head);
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
                    let authority = FnAuthority::from_head(ItemRow::Declared(Declared::Exact(row)), None, params.as_slice(), false);
                    let head = FrontFunction { is_const_fn, ..function(&authority) };
                    let expected = check_ctfe_eligibility(row, domain).is_ok();
                    let decision = CallerEdition::new(blaze).const_eval_call_decision(CalleeEdition::new(blaze), head);
                    assert_eq!(decision.is_pure_consteval(), expected);
                    assert_eq!(decision.const_purity_denied(), !expected);
                    let old = CallerEdition::new(legacy).const_eval_call_decision(CalleeEdition::new(blaze), head);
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
        let bad = FnAuthority::from_head(malformed, None, NO_PARAMS, false);
        let authority = unmarked();
        let head = function(&authority);
        for head in [
            FrontFunction { is_const_fn: true, ..function(&bad) },
            FrontFunction { is_unsafe: true, ..head },
        ] {
            let decision = CallerEdition::new(config).const_eval_call_decision(CalleeEdition::new(config), head);
            assert!(decision.const_purity_denied());
            assert!(!decision.is_pure_consteval());
        }
        let unsafe_fn = FrontFunction { is_unsafe: true, ..head };
        assert_eq!(unsafe_fn.const_using_caps(), None);
        let explicit = FrontFunction { is_const_fn: true, ..unsafe_fn };
        assert_eq!(explicit.const_using_caps(), Some(ConstUsingCaps::EMPTY));
        assert!(CallerEdition::new(config).const_eval_call_decision(CalleeEdition::new(config), explicit).is_pure_consteval());
    }
}
