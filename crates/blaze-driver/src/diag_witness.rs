//! Typed findings and persisted codes share one rule and message table.
//! Witnesses borrow the evidence so callers can inspect it without parsing text.

use blaze_air::const_eval_seam::{
    ConstPurityVerdict, ConstTryDischarge, ConstTryFailure, ConstUsingCaps, RequiresFailureWitness,
};
use blaze_effects::EffectSet;
use blaze_lint::Rule;
use blaze_typeck::{Because, Diag, DiagCode, Name};
use core::fmt;

/// Only a lint can be refiled under a configurable rule. Edition errors
/// retain their type-checker code even when a lint covers similar syntax.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FindingKind {
    Lint(Rule),
    EditionError,
    TypeError,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Classification {
    pub code: DiagCode,
    pub kind: FindingKind,
    pub message: &'static str,
}

const CLASSES: [Classification; 6] = [
    Classification {
        code: DiagCode::BlazeEditionForget,
        kind: FindingKind::Lint(Rule::BlazeEditionForget),
        message: "Blaze editions require explicit consumption instead of `mem::forget`",
    },
    Classification {
        code: DiagCode::BlazeEditionAsyncDenied,
        kind: FindingKind::EditionError,
        message: "Use the suspend effect and .do in place of async and .await.",
    },
    Classification {
        code: DiagCode::ConstBlockRuntimeLocal,
        kind: FindingKind::TypeError,
        message: "a const block cannot capture a runtime local",
    },
    Classification {
        code: DiagCode::ConstRequiresViolated,
        kind: FindingKind::TypeError,
        message: "the compile-time arguments violate the callee's precondition",
    },
    Classification {
        code: DiagCode::ConstCallImpure,
        kind: FindingKind::TypeError,
        message: "constant evaluation requires a closed pure effect row and only optional allocator access",
    },
    Classification {
        code: DiagCode::EffectRowViolation,
        kind: FindingKind::TypeError,
        message: "the call exceeds the caller's declared effect row",
    },
];

pub fn classify(code: DiagCode) -> Option<Classification> {
    CLASSES.into_iter().find(|class| class.code == code)
}

/// Only the driver-specific codes above are unique. General type errors may share an E-code.
pub fn classify_code(code: &str) -> Option<Classification> {
    CLASSES.into_iter().find(|class| class.code.code() == code)
}

/// Prefer the checker's specific reason over a generic explanation.
pub fn describe(diag: &Diag) -> Option<Witness<'static>> {
    let class = classify(diag.code)?;
    if let Some(Because::Reference { says, .. }) = diag.because {
        return Some(Witness::Message(says));
    }
    if diag.code == DiagCode::EffectRowViolation
        && let Some(name) = diag.name
        && let Some(&(word, _)) = EffectSet::WORDS.iter().find(|&&(word, _)| Name::of(word) == name)
    {
        return Some(Witness::MissingEffect(word));
    }
    Some(Witness::Message(class.message))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Witness<'a> {
    Message(&'a str),
    MissingEffect(&'a str),
    TryFailure(&'a ConstTryFailure),
    TryDischarge(&'a ConstTryDischarge),
    Requires(&'a RequiresFailureWitness),
    Purity(ConstPurityVerdict),
}

impl fmt::Display for Witness<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Message(message) => f.write_str(message),
            Self::MissingEffect(word) => write!(f, "the caller's effect row does not permit `{word}`"),
            Self::TryFailure(failure) => fmt::Display::fmt(failure, f),
            Self::TryDischarge(site) => {
                let kind = if site.is_option { "Option" } else { "Result" };
                write!(f, "compile-time `?` on {kind} at {}..{}", site.span_start, site.span_end)
            }
            Self::Requires(witness) => fmt::Display::fmt(witness, f),
            Self::Purity(verdict) => match verdict {
                ConstPurityVerdict::AllowedByConstFn => f.write_str("declared const fn"),
                ConstPurityVerdict::AllowedByPurity => f.write_str("pure compile-time call"),
                ConstPurityVerdict::RejectedLegacyNotConst => f.write_str("this edition requires a const fn"),
                ConstPurityVerdict::RejectedImpure { intrinsic_effect_bits, host_caps } => {
                    let effects = EffectSet::from_bits(intrinsic_effect_bits);
                    f.write_str("constant evaluation denied for using ")?;
                    if host_caps == ConstUsingCaps::EMPTY {
                        fmt::Display::fmt(&host_caps, f)?;
                    } else {
                        write!(f, "({host_caps})")?;
                    }
                    write!(f, " {effects}")?;
                    let unknown = intrinsic_effect_bits & !effects.bits();
                    if unknown != 0 {
                        write!(f, " with unknown effects {unknown:#x}")?;
                    }
                    Ok(())
                }
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{CLASSES, FindingKind, Witness, classify, classify_code};
    use blaze_air::const_eval_seam::{
        ConstPurityVerdict, ConstTryDischarge, ConstTryFailure, ConstTryPayload, ConstUsingCaps,
        RequiresArgBinding, RequiresConstVal, RequiresFailureWitness,
    };
    use blaze_effects::EffectSet;
    use blaze_lint::Rule;
    use blaze_own::TextHead;
    use blaze_typeck::DiagCode;

    #[test]
    fn stored_codes_recover_the_same_classification() {
        for class in CLASSES {
            assert_eq!(classify(class.code), Some(class));
            assert_eq!(classify_code(class.code.code()), Some(class));
        }
        assert_eq!(classify(DiagCode::BlazeEditionAsyncDenied).map(|d| d.kind), Some(FindingKind::EditionError));
        assert_eq!(classify_code("blaze-edition-async-denied").map(|d| d.kind), Some(FindingKind::EditionError));
        assert_eq!(classify(DiagCode::BlazeEditionForget).map(|d| d.kind), Some(FindingKind::Lint(Rule::BlazeEditionForget)));
        assert_eq!(classify_code("E0308"), None);
    }

    fn check(witness: Witness<'_>, expected: &str) {
        let shown = TextHead::<255>::shown(&witness);
        assert!(!shown.is_cut());
        assert_eq!(shown.kept(), expected);
    }

    #[test]
    fn witnesses_keep_the_site_payload_arguments_and_effects() {
        let site = ConstTryDischarge { expr_index: 3, span_start: 4, span_end: 10, is_option: false };
        check(Witness::TryDischarge(&site), "compile-time `?` on Result at 4..10");
        let failure = ConstTryFailure::result_err(3, 4, 10, ConstTryPayload::Int(-7));
        check(Witness::TryFailure(&failure), "compile-time `?` failed in const context at 4..10: Err(-7)");
        let args = [RequiresArgBinding { param_name: "n", value: RequiresConstVal::Int(-1) }];
        let requires = RequiresFailureWitness::from_parts(4, 5, "positive", &args);
        check(Witness::Requires(&requires),
            "compile-time requires(...) violated: predicate `positive` evaluated to false for (n = -1)");
        check(Witness::MissingEffect("panic"), "the caller's effect row does not permit `panic`");
        check(Witness::Purity(ConstPurityVerdict::RejectedImpure {
            intrinsic_effect_bits: EffectSet::STATE.bits(), host_caps: ConstUsingCaps::EMPTY,
        }), "constant evaluation denied for using () / {state}");
        check(Witness::Purity(ConstPurityVerdict::RejectedImpure {
            intrinsic_effect_bits: EffectSet::STATE.bits(), host_caps: ConstUsingCaps::FS,
        }), "constant evaluation denied for using (fs) / {state}");
    }
}
