//! Deterministic Lawful Trait & Pattern-Domain Verification (`blaze-verify::laws`).
//!
//! Unifies behavioral trait laws (`Ord`, `Eq`, `Hash`) and extensible `PatternDomain<T>` laws
//! (`subset_sound`, `exhaustive_sound`) under one zero-runtime-overhead verification surface:
//!
//! - **Deterministic fuel only** ([`LawFuel`]): zero wall-clock timeouts, 100% reproducible
//!   outcomes across runs and machines (Rule 25).
//! - **In-process algebraic & congruence discharge** ([`check_law_obligation`]): lowers closed-form
//!   ordering, congruence (`a == b => hash(a) == hash(b)`), and interval/domain subset &
//!   exhaustiveness laws straight into [`VerifyIr`] and proves them via [`crate::solver::prove_pred`].
//! - **Bounded counterexample falsifiers** ([`falsify_ord_laws`], [`falsify_hash_eq_laws`],
//!   [`falsify_pattern_domain_laws`]): immediately surface exact violating `(a, b)` / `(a, b, c)`
//!   witnesses on buggy comparators (e.g. `NaN`-like non-reflexive / non-antisymmetric /
//!   non-transitive `Ord`, inconsistent `Hash`/`Eq`, or unsound `PatternDomain` implementations).
//! - **Zero-TCB Lean 4 `v4.35.0` obligation emitter** ([`emit_lean_law_obligation`]): emits
//!   isolated `set_option maxHeartbeats 200000` proof obligations for `proof name = lean:...;`
//!   references.

#![blaze::sans_io]

use core::cmp::Ordering;
use core::fmt::{self, Write};

use blaze_blake3::Hasher;
use blaze_own::planted::Plants;
use blaze_own::{Alloc, BrandedAlloc, LinearGuard, TextHead};

use crate::ProofHint;
use crate::ir::{FuncArity, IntSort, VerifyError, VerifyIr, VerifyLimits};
use crate::solver::{ProofDigest, Verdict, prove_pred};

const LAW_OBLIGATION_DOMAIN: &str = "blaze-verify v1 law-obligation";
const LAW_FALSIFIER_DOMAIN: &str = "blaze-verify v1 law-falsifier-pass";

/// Deterministic verification fuel (ZERO wall-clock timeouts).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LawFuel {
    /// Maximum concrete test vectors evaluated by bounded falsifiers.
    pub max_vectors: u32,
    /// Maximum solver step budget for in-process deductive discharge.
    pub max_steps: u32,
}

impl LawFuel {
    /// Default deterministic fuel for interactive / CI trait-law checking.
    pub const DEFAULT: LawFuel = LawFuel { max_vectors: 4_096, max_steps: 4_096 };
    /// Tight fuel for unit / simulation tests.
    pub const TIGHT: LawFuel = LawFuel { max_vectors: 256, max_steps: 1_024 };
}

/// Validated zero-TCB Lean 4 theorem reference (e.g. `BlazeLir.LawfulTraits.nat_ord_refl`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LeanTheorem {
    path: TextHead<128>,
}

/// Error returned when parsing an invalid Lean theorem reference.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LeanTheoremError {
    /// Path was empty or exceeded 128 bytes.
    InvalidLength,
    /// Path contained an empty or non-identifier segment.
    InvalidSegment,
    /// Theorem reference must be module-qualified (`Module.theorem`).
    Unqualified,
}

impl LeanTheorem {
    /// Validates and constructs a [`LeanTheorem`] from a dotted Lean 4 name
    /// (e.g. `"BlazeLir.LawfulTraits.nat_ord_refl"`).
    pub fn parse(raw: &str) -> Result<Self, LeanTheoremError> {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.len() > 128 {
            return Err(LeanTheoremError::InvalidLength);
        }
        let mut segments = 0u32;
        for seg in trimmed.split('.') {
            let bytes = seg.as_bytes();
            let Some(&first) = bytes.first() else {
                return Err(LeanTheoremError::InvalidSegment);
            };
            if !(first.is_ascii_alphabetic() || first == b'_') {
                return Err(LeanTheoremError::InvalidSegment);
            }
            if !bytes.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'') {
                return Err(LeanTheoremError::InvalidSegment);
            }
            segments += 1;
        }
        if segments < 2 {
            return Err(LeanTheoremError::Unqualified);
        }
        let head = TextHead::of(trimmed);
        if head.is_cut() {
            return Err(LeanTheoremError::InvalidLength);
        }
        Ok(Self { path: head })
    }

    /// Returns the validated dotted Lean 4 theorem path.
    #[inline]
    pub fn as_str(&self) -> &str {
        self.path.kept()
    }
}

impl fmt::Display for LeanTheorem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Canonical law family supported by Blaze's lawful trait verifier.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LawKind {
    /// `cmp(a, a) == Ordering::Equal`.
    OrdReflexive,
    /// `cmp(a, b) == cmp(b, a).reverse()`.
    OrdAntisymmetric,
    /// `cmp(a, b) <= Equal && cmp(b, c) <= Equal => cmp(a, c) <= Equal`.
    OrdTransitive,
    /// `eq(a, a)`.
    EqReflexive,
    /// `eq(a, b) == eq(b, a)`.
    EqSymmetric,
    /// `eq(a, b) && eq(b, c) => eq(a, c)`.
    EqTransitive,
    /// `eq(a, b) => hash(a) == hash(b)`.
    HashEqConsistent,
    /// `is_subset(a, b) && matches(a, x) => matches(b, x)`.
    PatternSubsetSound,
    /// `missing_witness(u, arms).is_none() && matches(u, x) => exists i. matches(arms[i], x)`.
    PatternExhaustiveSound,
    /// User-defined trait law outside the canonical algebraic families.
    Custom,
}

impl LawKind {
    /// Canonical law identifier name.
    #[inline]
    pub const fn canonical_name(self) -> &'static str {
        match self {
            LawKind::OrdReflexive => "reflexive",
            LawKind::OrdAntisymmetric => "antisymmetric",
            LawKind::OrdTransitive => "transitive",
            LawKind::EqReflexive => "eq_reflexive",
            LawKind::EqSymmetric => "eq_symmetric",
            LawKind::EqTransitive => "eq_transitive",
            LawKind::HashEqConsistent => "hash_eq_consistent",
            LawKind::PatternSubsetSound => "subset_sound",
            LawKind::PatternExhaustiveSound => "exhaustive_sound",
            LawKind::Custom => "custom",
        }
    }

    /// Number of universally quantified arguments in this law.
    #[inline]
    pub const fn arity(self) -> u8 {
        match self {
            LawKind::OrdReflexive | LawKind::EqReflexive => 1,
            LawKind::OrdAntisymmetric | LawKind::EqSymmetric | LawKind::HashEqConsistent => 2,
            LawKind::OrdTransitive
            | LawKind::EqTransitive
            | LawKind::PatternSubsetSound
            | LawKind::PatternExhaustiveSound => 3,
            LawKind::Custom => 1,
        }
    }

    /// Stable 1-byte discriminant tag for deterministic digest hashing (zero `as` casts).
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            LawKind::OrdReflexive => 0,
            LawKind::OrdAntisymmetric => 1,
            LawKind::OrdTransitive => 2,
            LawKind::EqReflexive => 3,
            LawKind::EqSymmetric => 4,
            LawKind::EqTransitive => 5,
            LawKind::HashEqConsistent => 6,
            LawKind::PatternSubsetSound => 7,
            LawKind::PatternExhaustiveSound => 8,
            LawKind::Custom => 9,
        }
    }

    /// Classifies a canonical law name (as written in `law <name>(...): ...;`).
    #[inline]
    pub fn from_law_name(name: &str) -> Self {
        match name {
            "reflexive" => LawKind::OrdReflexive,
            "antisymmetric" => LawKind::OrdAntisymmetric,
            "transitive" => LawKind::OrdTransitive,
            "eq_reflexive" => LawKind::EqReflexive,
            "eq_symmetric" => LawKind::EqSymmetric,
            "eq_transitive" => LawKind::EqTransitive,
            "hash_eq_consistent" => LawKind::HashEqConsistent,
            "subset_sound" => LawKind::PatternSubsetSound,
            "exhaustive_sound" => LawKind::PatternExhaustiveSound,
            _ => LawKind::Custom,
        }
    }
}

/// Declaration of a single trait law (`law <name>(<params>): <expr>;`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TraitLaw {
    pub trait_name: TextHead<64>,
    pub law_name: TextHead<64>,
    pub kind: LawKind,
    pub arity: u8,
}

impl TraitLaw {
    /// Builds a canonical [`TraitLaw`] from trait name and [`LawKind`].
    pub fn canonical(trait_name: &str, kind: LawKind) -> Self {
        Self {
            trait_name: TextHead::of(trait_name),
            law_name: TextHead::of(kind.canonical_name()),
            kind,
            arity: kind.arity(),
        }
    }

    /// Builds a named [`TraitLaw`] with explicit arity.
    pub fn named(trait_name: &str, law_name: &str, kind: LawKind, arity: u8) -> Self {
        Self {
            trait_name: TextHead::of(trait_name),
            law_name: TextHead::of(law_name),
            kind,
            arity,
        }
    }
}

/// Recognized closed-form implementation semantics eligible for automatic in-process SMT/IDL
/// discharge via [`crate::solver::prove_pred`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AlgebraicLawForm {
    /// Natural total order on integers (`a.cmp(b)`).
    NaturalIntOrd,
    /// Reversed total order on integers (`a.cmp(b).reverse()`).
    ReverseIntOrd,
    /// Pure key-based equality & hashing (`eq(a, b)` implies `hash(a) == hash(b)` by congruence).
    UninterpretedHashEq,
    /// Closed integer interval inclusion (`lo_b <= lo_a && hi_a <= hi_b && lo_a <= x <= hi_a => lo_b <= x <= hi_b`).
    IntervalSubset,
    /// Two-arm contiguous interval partition exhaustiveness over `[u_lo, u_hi]`.
    IntervalTwoArmExhaustive,
    /// Intentionally broken comparator model (`a < a` fails reflexivity) for counterexample tests.
    BrokenNonReflexiveOrd,
}

impl AlgebraicLawForm {
    /// Stable 1-byte discriminant tag for deterministic digest hashing (zero `as` casts).
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            AlgebraicLawForm::NaturalIntOrd => 0,
            AlgebraicLawForm::ReverseIntOrd => 1,
            AlgebraicLawForm::UninterpretedHashEq => 2,
            AlgebraicLawForm::IntervalSubset => 3,
            AlgebraicLawForm::IntervalTwoArmExhaustive => 4,
            AlgebraicLawForm::BrokenNonReflexiveOrd => 5,
        }
    }
}

/// Proof hint supplied by an `impl` block (`proof <name> = ...;`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LawProofHint {
    /// No explicit proof item supplied; try automatic discharge.
    Auto,
    /// External Lean 4 theorem reference (`proof name = lean:Module.theorem;`).
    LeanRef(LeanTheorem),
    /// Inline proof expression extracted from `proof name = <expr>;` (requires solver/Lean check).
    InlineExpr(TextHead<128>),
    /// Explicitly marked as requiring external proof discharge.
    ExternalRequired,
}

/// One law verification obligation generated when checking `impl Trait for Target`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LawObligation {
    pub law: TraitLaw,
    pub impl_target: TextHead<64>,
    pub proof_hint: LawProofHint,
    pub algebraic_form: Option<AlgebraicLawForm>,
}

impl LawObligation {
    /// Deterministic BLAKE3 digest uniquely identifying this obligation (Rule 21 & Rule 25),
    /// covering trait/law/target names, law kind, arity, algebraic form, and proof hint.
    pub fn digest(&self) -> ProofDigest {
        let mut h = Hasher::new();
        h.update(LAW_OBLIGATION_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(self.law.trait_name.kept().as_bytes());
        h.update(&[0u8]);
        h.update(self.law.law_name.kept().as_bytes());
        h.update(&[0u8]);
        h.update(self.impl_target.kept().as_bytes());
        h.update(&[
            self.law.kind.tag(),
            self.law.arity,
            self.algebraic_form.map_or(0xFF, AlgebraicLawForm::tag),
        ]);
        match self.proof_hint {
            LawProofHint::Auto => {
                h.update(&[0u8]);
            }
            LawProofHint::LeanRef(thm) => {
                h.update(&[1u8]);
                h.update(thm.as_str().as_bytes());
            }
            LawProofHint::InlineExpr(expr) => {
                h.update(&[2u8]);
                h.update(expr.kept().as_bytes());
            }
            LawProofHint::ExternalRequired => {
                h.update(&[3u8]);
            }
        }
        ProofDigest(h.finalize())
    }
}

/// Reason a concrete counterexample falsified a trait law.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WitnessReason {
    /// `cmp(a, a) != Ordering::Equal`.
    OrdNotReflexive,
    /// `cmp(a, b) != cmp(b, a).reverse()`.
    OrdNotAntisymmetric,
    /// `cmp(a, b) <= Equal && cmp(b, c) <= Equal` but `cmp(a, c) == Greater` (or strict violation).
    OrdNotTransitive,
    /// `eq(a, a)` returned `false`.
    EqNotReflexive,
    /// `eq(a, b) != eq(b, a)`.
    EqNotSymmetric,
    /// `eq(a, b) && eq(b, c)` but `!eq(a, c)`.
    EqNotTransitive,
    /// `eq(a, b)` returned `true` while `hash(a) != hash(b)`.
    HashEqMismatch,
    /// `is_subset(a, b)` returned `true`, `matches(a, x)` is `true`, but `matches(b, x)` is `false`.
    PatternSubsetUnsound,
    /// `missing_witness(u, arms)` returned `None`, yet `matches(u, x)` is `true` and no arm matches `x`.
    PatternExhaustiveUnsound,
    /// `missing_witness(u, arms)` returned `Some(w)`, yet `w` is not in `u` or IS matched by an arm.
    PatternWitnessInvalid,
    /// In-process deductive solver refuted the law obligation with a concrete model.
    SolverCounterexample,
}

/// Concrete violating input witness returned by [`LawCheckResult::Counterexample`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Witness {
    pub law_name: TextHead<64>,
    pub reason: WitnessReason,
    /// Concrete violating values `(a, b, c)` (first `arity` slots populated).
    pub values: [i128; 3],
    pub arity: u8,
    /// Deterministic number of candidate vectors inspected before finding this witness.
    pub vectors_tested: u32,
}

impl Witness {
    /// Returns the active slice of violating values (`values[..arity]`).
    #[inline]
    pub fn args(&self) -> &[i128] {
        self.values.get(..usize::from(self.arity)).unwrap_or(&self.values)
    }
}

/// Why a law obligation could not be discharged automatically and requires a Lean proof.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NeedsProofReason {
    /// Implementation has no closed-form algebraic lowering; supply `proof <name> = lean:...;`.
    NoAlgebraicForm,
    /// In-process solver returned `Unknown` within the deterministic step budget.
    SolverUnknown,
    /// Bounded falsifier ran out of deterministic [`LawFuel`] or received empty samples.
    FuelExhausted,
    /// Caller explicitly marked this obligation as requiring an external Lean proof.
    ExternalProofRequested,
}

/// Outcome of checking one trait law obligation or running a bounded law falsifier.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LawCheckResult {
    /// Discharged automatically by the in-process deductive solver.
    DischargedAuto { digest: ProofDigest, steps_used: u32 },
    /// Discharged by an isolated zero-TCB Lean 4 theorem reference.
    DischargedProofRef(LeanTheorem),
    /// Falsified with an exact concrete violating witness `(a, b[, c])`.
    Counterexample(Witness),
    /// Could not be proved automatically and no falsifier counterexample was found within fuel.
    NeedsProof {
        obligation_digest: ProofDigest,
        reason: NeedsProofReason,
        hint: Option<ProofHint>,
    },
}

/// Typed planted-bug seam for `blaze-sim` soundness oracle controls over trait-law checks (Rule 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LawPlant {
    /// Normal behavior — no planted bug.
    None,
    /// Skips the antisymmetry check `cmp(a, b) == cmp(b, a).reverse()`.
    SkipAntisymmetryCheck,
    /// Skips the transitivity check for `Ord`.
    SkipTransitivityCheck,
    /// Skips the `eq(a, b) => hash(a) == hash(b)` consistency check.
    SkipHashEqCheck,
    /// Skips verifying that `missing_witness == None` actually covers every element of `universe`.
    SkipExhaustiveWitnessCheck,
}

impl Plants for LawPlant {}

/// Checks a [`LawObligation`] using deterministic [`LawFuel`] (zero wall-clock timeouts).
///
/// 1. External theorem names and unparsed expressions require independent verification.
/// 2. If the obligation carries a recognized [`AlgebraicLawForm`], constructs the exact [`VerifyIr`]
///    predicate and discharges it via [`crate::solver::prove_pred`].
/// 3. Otherwise returns [`LawCheckResult::NeedsProof`] with the obligation's deterministic digest.
pub fn check_law_obligation<'id>(
    ob: &LawObligation,
    fuel: LawFuel,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<LawCheckResult, VerifyError> {
    match ob.proof_hint {
        LawProofHint::LeanRef(_) | LawProofHint::InlineExpr(_) | LawProofHint::ExternalRequired => {
            return Ok(LawCheckResult::NeedsProof {
                obligation_digest: ob.digest(),
                reason: NeedsProofReason::ExternalProofRequested,
                hint: None,
            });
        }
        LawProofHint::Auto => {}
    }

    let Some(form) = ob.algebraic_form.filter(|_| {
        ob.law.arity == ob.law.kind.arity()
            && !ob.law.law_name.is_cut()
            && ob.law.law_name.kept() == ob.law.kind.canonical_name()
            && !ob.law.trait_name.is_cut()
            && !ob.impl_target.is_cut()
            && !ob.law.trait_name.kept().trim().is_empty()
            && !ob.impl_target.kept().trim().is_empty()
            && !ob.law.trait_name.kept().as_bytes().contains(&0)
            && !ob.impl_target.kept().as_bytes().contains(&0)
    }) else {
        return Ok(LawCheckResult::NeedsProof {
            obligation_digest: ob.digest(),
            reason: NeedsProofReason::NoAlgebraicForm,
            hint: None,
        });
    };

    let mut limits = VerifyLimits::SHIPPED;
    limits.max_steps = fuel.max_steps;
    let mut ir = LinearGuard::new(VerifyIr::new(limits), |x: VerifyIr<'_>| x.free(alloc));

    let Some((pred, witness_vars, arity)) = build_algebraic_law_pred(&mut ir, ob.law.kind, form, alloc)?
    else {
        return Ok(LawCheckResult::NeedsProof {
            obligation_digest: ob.digest(),
            reason: NeedsProofReason::NoAlgebraicForm,
            hint: None,
        });
    };

    let verdict = LinearGuard::new(prove_pred(&ir, pred, alloc), |v: Verdict<'_>| v.free(alloc));
    match &*verdict {
        Verdict::Proved(proof) => Ok(LawCheckResult::DischargedAuto {
            digest: ob.digest(),
            steps_used: proof.steps_used(),
        }),
        Verdict::Counterexample { model, steps_used, .. } => {
            let mut values = [0i128; 3];
            for (slot, &var) in values.iter_mut().zip(witness_vars.iter()).take(usize::from(arity)) {
                *slot = model.var_value(var).unwrap_or(0);
            }
            Ok(LawCheckResult::Counterexample(Witness {
                law_name: ob.law.law_name,
                reason: WitnessReason::SolverCounterexample,
                values,
                arity,
                vectors_tested: *steps_used,
            }))
        }
        Verdict::Unknown { hint, .. } => Ok(LawCheckResult::NeedsProof {
            obligation_digest: ob.digest(),
            reason: NeedsProofReason::SolverUnknown,
            hint: Some(*hint),
        }),
    }
}

fn build_algebraic_law_pred<'id>(
    ir: &mut VerifyIr<'id>,
    kind: LawKind,
    form: AlgebraicLawForm,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<Option<(crate::ir::PredId, [crate::ir::VarId; 3], u8)>, VerifyError> {
    let a = ir.add_var("a", IntSort::Int, alloc)?;
    let b = ir.add_var("b", IntSort::Int, alloc)?;
    let c = ir.add_var("c", IntSort::Int, alloc)?;
    let ea = ir.var(a, alloc)?;
    let eb = ir.var(b, alloc)?;
    let ec = ir.var(c, alloc)?;

    match (form, kind) {
        (AlgebraicLawForm::NaturalIntOrd, LawKind::OrdReflexive | LawKind::EqReflexive) => {
            let p = ir.eq(ea, ea, alloc)?;
            Ok(Some((p, [a, b, c], 1)))
        }
        (AlgebraicLawForm::NaturalIntOrd, LawKind::OrdAntisymmetric) => {
            // (a <= b && b <= a) ==> a == b
            let le1 = ir.le(ea, eb, alloc)?;
            let le2 = ir.le(eb, ea, alloc)?;
            let both = ir.and(le1, le2, alloc)?;
            let eq = ir.eq(ea, eb, alloc)?;
            let p = ir.implies(both, eq, alloc)?;
            Ok(Some((p, [a, b, c], 2)))
        }
        (AlgebraicLawForm::NaturalIntOrd, LawKind::OrdTransitive) => {
            // (a <= b && b <= c) ==> a <= c
            let le1 = ir.le(ea, eb, alloc)?;
            let le2 = ir.le(eb, ec, alloc)?;
            let both = ir.and(le1, le2, alloc)?;
            let le3 = ir.le(ea, ec, alloc)?;
            let p = ir.implies(both, le3, alloc)?;
            Ok(Some((p, [a, b, c], 3)))
        }
        (AlgebraicLawForm::NaturalIntOrd, LawKind::EqSymmetric) => {
            let eq1 = ir.eq(ea, eb, alloc)?;
            let eq2 = ir.eq(eb, ea, alloc)?;
            let p = ir.implies(eq1, eq2, alloc)?;
            Ok(Some((p, [a, b, c], 2)))
        }
        (AlgebraicLawForm::NaturalIntOrd, LawKind::EqTransitive) => {
            let eq1 = ir.eq(ea, eb, alloc)?;
            let eq2 = ir.eq(eb, ec, alloc)?;
            let both = ir.and(eq1, eq2, alloc)?;
            let eq3 = ir.eq(ea, ec, alloc)?;
            let p = ir.implies(both, eq3, alloc)?;
            Ok(Some((p, [a, b, c], 3)))
        }
        (AlgebraicLawForm::ReverseIntOrd, LawKind::OrdReflexive | LawKind::EqReflexive) => {
            let p = ir.ge(ea, ea, alloc)?;
            Ok(Some((p, [a, b, c], 1)))
        }
        (AlgebraicLawForm::ReverseIntOrd, LawKind::OrdAntisymmetric) => {
            // (a >= b && b >= a) ==> a == b
            let ge1 = ir.ge(ea, eb, alloc)?;
            let ge2 = ir.ge(eb, ea, alloc)?;
            let both = ir.and(ge1, ge2, alloc)?;
            let eq = ir.eq(ea, eb, alloc)?;
            let p = ir.implies(both, eq, alloc)?;
            Ok(Some((p, [a, b, c], 2)))
        }
        (AlgebraicLawForm::ReverseIntOrd, LawKind::OrdTransitive) => {
            // (a >= b && b >= c) ==> a >= c
            let ge1 = ir.ge(ea, eb, alloc)?;
            let ge2 = ir.ge(eb, ec, alloc)?;
            let both = ir.and(ge1, ge2, alloc)?;
            let ge3 = ir.ge(ea, ec, alloc)?;
            let p = ir.implies(both, ge3, alloc)?;
            Ok(Some((p, [a, b, c], 3)))
        }
        (AlgebraicLawForm::UninterpretedHashEq, LawKind::HashEqConsistent) => {
            // a == b ==> hash(a) == hash(b) (discharged by congruence closure!)
            let hash_fn = ir.add_func("hash", FuncArity::UNARY, alloc)?;
            let ha = ir.app(hash_fn, ea, alloc)?;
            let hb = ir.app(hash_fn, eb, alloc)?;
            let eq_ab = ir.eq(ea, eb, alloc)?;
            let eq_h = ir.eq(ha, hb, alloc)?;
            let p = ir.implies(eq_ab, eq_h, alloc)?;
            Ok(Some((p, [a, b, c], 2)))
        }
        (AlgebraicLawForm::IntervalSubset, LawKind::PatternSubsetSound) => {
            // (lo_b <= lo_a && hi_a <= hi_b && lo_a <= x && x <= hi_a) ==> (lo_b <= x && x <= hi_b)
            let lo_a = ir.add_var("lo_a", IntSort::Int, alloc)?;
            let hi_a = ir.add_var("hi_a", IntSort::Int, alloc)?;
            let lo_b = ir.add_var("lo_b", IntSort::Int, alloc)?;
            let hi_b = ir.add_var("hi_b", IntSort::Int, alloc)?;
            let x = ir.add_var("x", IntSort::Int, alloc)?;

            let ela = ir.var(lo_a, alloc)?;
            let eha = ir.var(hi_a, alloc)?;
            let elb = ir.var(lo_b, alloc)?;
            let ehb = ir.var(hi_b, alloc)?;
            let ex = ir.var(x, alloc)?;

            let sub_lo = ir.le(elb, ela, alloc)?;
            let sub_hi = ir.le(eha, ehb, alloc)?;
            let sub = ir.and(sub_lo, sub_hi, alloc)?;

            let in_a_lo = ir.le(ela, ex, alloc)?;
            let in_a_hi = ir.le(ex, eha, alloc)?;
            let in_a = ir.and(in_a_lo, in_a_hi, alloc)?;

            let prem = ir.and(sub, in_a, alloc)?;

            let in_b_lo = ir.le(elb, ex, alloc)?;
            let in_b_hi = ir.le(ex, ehb, alloc)?;
            let in_b = ir.and(in_b_lo, in_b_hi, alloc)?;

            let p = ir.implies(prem, in_b, alloc)?;
            Ok(Some((p, [lo_a, hi_a, x], 3)))
        }
        (AlgebraicLawForm::IntervalTwoArmExhaustive, LawKind::PatternExhaustiveSound) => {
            // (u_lo <= x <= u_hi && a_lo <= u_lo && u_hi <= b_hi && b_lo <= a_hi + 1)
            //   ==> ((a_lo <= x <= a_hi) || (b_lo <= x <= b_hi))
            let u_lo = ir.add_var("u_lo", IntSort::Int, alloc)?;
            let u_hi = ir.add_var("u_hi", IntSort::Int, alloc)?;
            let a_lo = ir.add_var("a_lo", IntSort::Int, alloc)?;
            let a_hi = ir.add_var("a_hi", IntSort::Int, alloc)?;
            let b_lo = ir.add_var("b_lo", IntSort::Int, alloc)?;
            let b_hi = ir.add_var("b_hi", IntSort::Int, alloc)?;
            let x = ir.add_var("x", IntSort::Int, alloc)?;

            let eul = ir.var(u_lo, alloc)?;
            let euh = ir.var(u_hi, alloc)?;
            let eal = ir.var(a_lo, alloc)?;
            let eah = ir.var(a_hi, alloc)?;
            let ebl = ir.var(b_lo, alloc)?;
            let ebh = ir.var(b_hi, alloc)?;
            let ex = ir.var(x, alloc)?;
            let one = ir.const_int(1, alloc)?;
            let a_hi_plus_1 = ir.add(eah, one, alloc)?;

            let in_u1 = ir.le(eul, ex, alloc)?;
            let in_u2 = ir.le(ex, euh, alloc)?;
            let in_u = ir.and(in_u1, in_u2, alloc)?;

            let c1 = ir.le(eal, eul, alloc)?;
            let c2 = ir.le(euh, ebh, alloc)?;
            let c3 = ir.le(ebl, a_hi_plus_1, alloc)?;
            let c12 = ir.and(c1, c2, alloc)?;
            let cov = ir.and(c12, c3, alloc)?;
            let prem = ir.and(in_u, cov, alloc)?;

            let in_a1 = ir.le(eal, ex, alloc)?;
            let in_a2 = ir.le(ex, eah, alloc)?;
            let in_a = ir.and(in_a1, in_a2, alloc)?;

            let in_b1 = ir.le(ebl, ex, alloc)?;
            let in_b2 = ir.le(ex, ebh, alloc)?;
            let in_b = ir.and(in_b1, in_b2, alloc)?;

            let covered_x = ir.or(in_a, in_b, alloc)?;
            let p = ir.implies(prem, covered_x, alloc)?;
            Ok(Some((p, [u_lo, u_hi, x], 3)))
        }
        (AlgebraicLawForm::BrokenNonReflexiveOrd, LawKind::OrdReflexive) => {
            // Claim `a < a` (always false!) to verify solver returns a concrete counterexample.
            let p = ir.lt(ea, ea, alloc)?;
            Ok(Some((p, [a, b, c], 1)))
        }
        // All other form-kind combinations lack a corresponding algebraic lowering.
        (
            AlgebraicLawForm::NaturalIntOrd | AlgebraicLawForm::ReverseIntOrd
            | AlgebraicLawForm::UninterpretedHashEq | AlgebraicLawForm::IntervalSubset
            | AlgebraicLawForm::IntervalTwoArmExhaustive | AlgebraicLawForm::BrokenNonReflexiveOrd,
            LawKind::OrdReflexive | LawKind::OrdAntisymmetric | LawKind::OrdTransitive
            | LawKind::EqReflexive | LawKind::EqSymmetric | LawKind::EqTransitive
            | LawKind::HashEqConsistent | LawKind::PatternSubsetSound
            | LawKind::PatternExhaustiveSound | LawKind::Custom,
        ) => Ok(None),
    }
}

fn falsifier_pass_digest(tag: &str, vectors_tested: u32) -> ProofDigest {
    let mut h = Hasher::new();
    h.update(LAW_FALSIFIER_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(tag.as_bytes());
    h.update(&vectors_tested.to_le_bytes());
    ProofDigest(h.finalize())
}

/// Deterministic bounded falsifier for `Ord` laws (reflexive, antisymmetric, transitive) over
/// `samples` within `fuel.max_vectors`.
///
/// Any buggy comparator (e.g. `f32`-style `NaN` comparator, non-antisymmetric, or non-transitive
/// cycle) returns [`LawCheckResult::Counterexample`] naming the exact violating `(a, b)` or
/// `(a, b, c)`!
pub fn falsify_ord_laws<F>(cmp: F, samples: &[i64], fuel: LawFuel) -> LawCheckResult
where
    F: Fn(i64, i64) -> Ordering,
{
    falsify_ord_laws_planted(cmp, samples, fuel, LawPlant::None)
}

/// Planted-bug variant of [`falsify_ord_laws`] for `blaze-sim` soundness oracle controls.
pub fn falsify_ord_laws_planted<F>(
    cmp: F,
    samples: &[i64],
    fuel: LawFuel,
    plant: LawPlant,
) -> LawCheckResult
where
    F: Fn(i64, i64) -> Ordering,
{
    if samples.is_empty() || fuel.max_vectors == 0 {
        return LawCheckResult::NeedsProof {
            obligation_digest: falsifier_pass_digest("ord_empty_or_zero_fuel", 0),
            reason: NeedsProofReason::FuelExhausted,
            hint: None,
        };
    }
    let mut tested = 0u32;
    let mut exhausted = false;

    // 1. Reflexivity: cmp(a, a) == Equal.
    for &a in samples {
        if tested >= fuel.max_vectors {
            exhausted = true;
            break;
        }
        tested += 1;
        if cmp(a, a) != Ordering::Equal {
            return LawCheckResult::Counterexample(Witness {
                law_name: TextHead::of("reflexive"),
                reason: WitnessReason::OrdNotReflexive,
                values: [i128::from(a), i128::from(a), 0],
                arity: 2,
                vectors_tested: tested,
            });
        }
    }

    // 2. Antisymmetry: cmp(a, b) == cmp(b, a).reverse().
    if plant != LawPlant::SkipAntisymmetryCheck && !exhausted {
        'antisym: for &a in samples {
            for &b in samples {
                if tested >= fuel.max_vectors {
                    exhausted = true;
                    break 'antisym;
                }
                tested += 1;
                if cmp(a, b) != cmp(b, a).reverse() {
                    return LawCheckResult::Counterexample(Witness {
                        law_name: TextHead::of("antisymmetric"),
                        reason: WitnessReason::OrdNotAntisymmetric,
                        values: [i128::from(a), i128::from(b), 0],
                        arity: 2,
                        vectors_tested: tested,
                    });
                }
            }
        }
    }

    // 3. Transitivity:
    //    - a <= b && b <= c => a <= c
    //    - (a < b && b <= c) || (a <= b && b < c) => a < c
    if plant != LawPlant::SkipTransitivityCheck && !exhausted {
        'trans: for &a in samples {
            for &b in samples {
                if tested >= fuel.max_vectors {
                    exhausted = true;
                    break 'trans;
                }
                let ab = cmp(a, b);
                if ab == Ordering::Greater {
                    continue;
                }
                for &c in samples {
                    if tested >= fuel.max_vectors {
                        exhausted = true;
                        break 'trans;
                    }
                    tested += 1;
                    let bc = cmp(b, c);
                    if bc == Ordering::Greater {
                        continue;
                    }
                    let ac = cmp(a, c);
                    let violated = match (ab, bc) {
                        (Ordering::Equal, Ordering::Equal) => ac != Ordering::Equal,
                        (Ordering::Less, Ordering::Less | Ordering::Equal | Ordering::Greater)
                        | (Ordering::Equal | Ordering::Greater, Ordering::Less) => ac != Ordering::Less,
                        (Ordering::Greater, Ordering::Equal | Ordering::Greater)
                        | (Ordering::Equal, Ordering::Greater) => false,
                    };
                    if violated {
                        return LawCheckResult::Counterexample(Witness {
                            law_name: TextHead::of("transitive"),
                            reason: WitnessReason::OrdNotTransitive,
                            values: [i128::from(a), i128::from(b), i128::from(c)],
                            arity: 3,
                            vectors_tested: tested,
                        });
                    }
                }
            }
        }
    }

    if exhausted {
        return LawCheckResult::NeedsProof {
            obligation_digest: falsifier_pass_digest("ord_fuel_exhausted", tested),
            reason: NeedsProofReason::FuelExhausted,
            hint: None,
        };
    }

    // The sample set carries no evidence of complete domain coverage.
    LawCheckResult::NeedsProof {
        obligation_digest: falsifier_pass_digest("ord", tested),
        reason: NeedsProofReason::NoAlgebraicForm,
        hint: None,
    }
}

/// Deterministic bounded falsifier for `Eq` (reflexive, symmetric, transitive) and `Hash`
/// (`eq(a, b) => hash(a) == hash(b)`) laws over `samples` within `fuel.max_vectors`.
pub fn falsify_hash_eq_laws<EqF, HashF>(
    eq: EqF,
    hash: HashF,
    samples: &[i64],
    fuel: LawFuel,
) -> LawCheckResult
where
    EqF: Fn(i64, i64) -> bool,
    HashF: Fn(i64) -> u64,
{
    falsify_hash_eq_laws_planted(eq, hash, samples, fuel, LawPlant::None)
}

/// Planted-bug variant of [`falsify_hash_eq_laws`] for `blaze-sim` soundness oracle controls.
pub fn falsify_hash_eq_laws_planted<EqF, HashF>(
    eq: EqF,
    hash: HashF,
    samples: &[i64],
    fuel: LawFuel,
    plant: LawPlant,
) -> LawCheckResult
where
    EqF: Fn(i64, i64) -> bool,
    HashF: Fn(i64) -> u64,
{
    if samples.is_empty() || fuel.max_vectors == 0 {
        return LawCheckResult::NeedsProof {
            obligation_digest: falsifier_pass_digest("hash_eq_empty_or_zero_fuel", 0),
            reason: NeedsProofReason::FuelExhausted,
            hint: None,
        };
    }
    let mut tested = 0u32;
    let mut exhausted = false;

    // 1. Eq reflexivity.
    for &a in samples {
        if tested >= fuel.max_vectors {
            exhausted = true;
            break;
        }
        tested += 1;
        if !eq(a, a) {
            return LawCheckResult::Counterexample(Witness {
                law_name: TextHead::of("eq_reflexive"),
                reason: WitnessReason::EqNotReflexive,
                values: [i128::from(a), 0, 0],
                arity: 1,
                vectors_tested: tested,
            });
        }
    }

    // 2. Eq symmetry + Hash consistency (`eq(a, b) => hash(a) == hash(b)`).
    if !exhausted {
        'sym: for &a in samples {
            for &b in samples {
                if tested >= fuel.max_vectors {
                    exhausted = true;
                    break 'sym;
                }
                tested += 1;
                let ab = eq(a, b);
                let ba = eq(b, a);
                if ab != ba {
                    return LawCheckResult::Counterexample(Witness {
                        law_name: TextHead::of("eq_symmetric"),
                        reason: WitnessReason::EqNotSymmetric,
                        values: [i128::from(a), i128::from(b), 0],
                        arity: 2,
                        vectors_tested: tested,
                    });
                }
                if plant != LawPlant::SkipHashEqCheck && ab && hash(a) != hash(b) {
                    return LawCheckResult::Counterexample(Witness {
                        law_name: TextHead::of("hash_eq_consistent"),
                        reason: WitnessReason::HashEqMismatch,
                        values: [i128::from(a), i128::from(b), 0],
                        arity: 2,
                        vectors_tested: tested,
                    });
                }
            }
        }
    }

    // 3. Eq transitivity.
    if !exhausted {
        'trans: for &a in samples {
            for &b in samples {
                if tested >= fuel.max_vectors {
                    exhausted = true;
                    break 'trans;
                }
                if !eq(a, b) {
                    continue;
                }
                for &c in samples {
                    if tested >= fuel.max_vectors {
                        exhausted = true;
                        break 'trans;
                    }
                    tested += 1;
                    if eq(b, c) && !eq(a, c) {
                        return LawCheckResult::Counterexample(Witness {
                            law_name: TextHead::of("eq_transitive"),
                            reason: WitnessReason::EqNotTransitive,
                            values: [i128::from(a), i128::from(b), i128::from(c)],
                            arity: 3,
                            vectors_tested: tested,
                        });
                    }
                }
            }
        }
    }

    if exhausted {
        return LawCheckResult::NeedsProof {
            obligation_digest: falsifier_pass_digest("hash_eq_fuel_exhausted", tested),
            reason: NeedsProofReason::FuelExhausted,
            hint: None,
        };
    }

    // The sample set carries no evidence of complete domain coverage.
    LawCheckResult::NeedsProof {
        obligation_digest: falsifier_pass_digest("hash_eq", tested),
        reason: NeedsProofReason::NoAlgebraicForm,
        hint: None,
    }
}

/// Deterministic bounded falsifier for `PatternDomain` laws (`subset_sound` & `exhaustive_sound`)
/// over integer-indexed patterns `pats` and probe values `samples` within `fuel.max_vectors`.
pub fn falsify_pattern_domain_laws<P, M, S, W>(
    pats: &[P],
    universe: &P,
    arms: &[P],
    samples: &[i64],
    matches_fn: M,
    is_subset_fn: S,
    missing_witness_fn: W,
    fuel: LawFuel,
) -> LawCheckResult
where
    M: Fn(&P, i64) -> bool,
    S: Fn(&P, &P) -> bool,
    W: Fn(&P, &[P]) -> Option<i64>,
{
    falsify_pattern_domain_laws_planted(
        pats,
        universe,
        arms,
        samples,
        matches_fn,
        is_subset_fn,
        missing_witness_fn,
        fuel,
        LawPlant::None,
    )
}

/// Planted-bug variant of [`falsify_pattern_domain_laws`] (`LawPlant::SkipExhaustiveWitnessCheck`).
pub fn falsify_pattern_domain_laws_planted<P, M, S, W>(
    pats: &[P],
    universe: &P,
    arms: &[P],
    samples: &[i64],
    matches_fn: M,
    is_subset_fn: S,
    missing_witness_fn: W,
    fuel: LawFuel,
    plant: LawPlant,
) -> LawCheckResult
where
    M: Fn(&P, i64) -> bool,
    S: Fn(&P, &P) -> bool,
    W: Fn(&P, &[P]) -> Option<i64>,
{
    if pats.is_empty() || samples.is_empty() || fuel.max_vectors == 0 {
        return LawCheckResult::NeedsProof {
            obligation_digest: falsifier_pass_digest("pattern_domain_empty_or_zero_fuel", 0),
            reason: NeedsProofReason::FuelExhausted,
            hint: None,
        };
    }
    let mut tested = 0u32;
    let mut exhausted = false;

    // 1. `subset_sound`: is_subset(a, b) && matches(a, x) => matches(b, x).
    'sub: for (ai, a) in pats.iter().enumerate() {
        for (bi, b) in pats.iter().enumerate() {
            if tested >= fuel.max_vectors {
                exhausted = true;
                break 'sub;
            }
            if !is_subset_fn(a, b) {
                // A rejected pair still consumed one probe, even without a sample scan.
                tested += 1;
                continue;
            }
            for &x in samples {
                if tested >= fuel.max_vectors {
                    exhausted = true;
                    break 'sub;
                }
                tested += 1;
                if matches_fn(a, x) && !matches_fn(b, x) {
                    return LawCheckResult::Counterexample(Witness {
                        law_name: TextHead::of("subset_sound"),
                        reason: WitnessReason::PatternSubsetUnsound,
                        values: [
                            i128::try_from(ai).unwrap_or(0),
                            i128::try_from(bi).unwrap_or(0),
                            i128::from(x),
                        ],
                        arity: 3,
                        vectors_tested: tested,
                    });
                }
            }
        }
    }

    // 2. `exhaustive_sound`:
    //    - if `missing_witness(universe, arms)` is `None`, EVERY `x` matching `universe` MUST match
    //      some arm in `arms`.
    //    - if `missing_witness(universe, arms)` is `Some(w)`, `w` MUST match `universe` AND match
    //      NO arm in `arms`.
    // Either outcome needs at least one vector (samples is nonempty).
    let check_witness = plant != LawPlant::SkipExhaustiveWitnessCheck;
    if check_witness && tested >= fuel.max_vectors {
        exhausted = true;
    }
    if check_witness && !exhausted {
        match missing_witness_fn(universe, arms) {
            None => {
                for &x in samples {
                    if tested >= fuel.max_vectors {
                        exhausted = true;
                        break;
                    }
                    tested += 1;
                    if matches_fn(universe, x) && !arms.iter().any(|arm| matches_fn(arm, x)) {
                        return LawCheckResult::Counterexample(Witness {
                            law_name: TextHead::of("exhaustive_sound"),
                            reason: WitnessReason::PatternExhaustiveUnsound,
                            values: [i128::from(x), 0, 0],
                            arity: 1,
                            vectors_tested: tested,
                        });
                    }
                }
            }
            Some(w) => {
                tested += 1;
                let in_u = matches_fn(universe, w);
                let in_any = arms.iter().any(|arm| matches_fn(arm, w));
                if !in_u || in_any {
                    return LawCheckResult::Counterexample(Witness {
                        law_name: TextHead::of("exhaustive_sound"),
                        reason: WitnessReason::PatternWitnessInvalid,
                        values: [i128::from(w), i128::from(in_u), i128::from(in_any)],
                        arity: 3,
                        vectors_tested: tested,
                    });
                }
            }
        }
    }

    if exhausted {
        return LawCheckResult::NeedsProof {
            obligation_digest: falsifier_pass_digest("pattern_domain_fuel_exhausted", tested),
            reason: NeedsProofReason::FuelExhausted,
            hint: None,
        };
    }

    // The sample set carries no evidence of complete domain coverage.
    LawCheckResult::NeedsProof {
        obligation_digest: falsifier_pass_digest("pattern_domain", tested),
        reason: NeedsProofReason::NoAlgebraicForm,
        hint: None,
    }
}

/// Emits an isolated, zero-TCB Lean 4 `v4.35.0` proof obligation (`set_option maxHeartbeats 200000`)
/// into `out` when an `impl` references or requires a Lean proof for [`LawObligation`].
pub fn emit_lean_law_obligation<W: fmt::Write>(ob: &LawObligation, out: &mut W) -> fmt::Result {
    let trait_name = ob.law.trait_name.kept();
    let law_name = ob.law.law_name.kept();
    let target = ob.impl_target.kept();
    if ob.law.trait_name.is_cut() || ob.law.law_name.is_cut() || ob.impl_target.is_cut()
        || ob.law.arity != ob.law.kind.arity() || law_name != ob.law.kind.canonical_name()
        || [trait_name, target].iter().any(|s| {
            s.trim().is_empty() || s.contains("-/") || s.contains("/-") || s.chars().any(char::is_control)
        })
    {
        return Err(fmt::Error);
    }
    let theorem_leaf = match &ob.proof_hint {
        LawProofHint::LeanRef(thm) => thm.as_str().rsplit('.').next().unwrap_or(law_name),
        LawProofHint::Auto | LawProofHint::InlineExpr(_) | LawProofHint::ExternalRequired => {
            law_name
        }
    };

    writeln!(out, "/-! Isolated zero-TCB Lean 4 v4.35.0 proof obligation for `{trait_name}` on `{target}`. -/")?;
    writeln!(out, "set_option maxHeartbeats 200000")?;
    writeln!(out, "namespace BlazeLir.LawfulTraits")?;
    match ob.law.kind {
        // A generic comparator with the law itself as a hypothesis is circular.
        LawKind::OrdReflexive | LawKind::OrdAntisymmetric | LawKind::OrdTransitive
        | LawKind::EqReflexive | LawKind::EqSymmetric | LawKind::EqTransitive
        | LawKind::Custom => return Err(fmt::Error),
        LawKind::HashEqConsistent => {
            writeln!(
                out,
                "theorem {theorem_leaf} (hash : Int → Nat) (a b : Int) (h : a = b) : hash a = hash b := by rw [h]"
            )?;
        }
        LawKind::PatternSubsetSound => {
            writeln!(
                out,
                "theorem {theorem_leaf} (lo_a hi_a lo_b hi_b x : Int) (hsub : lo_b ≤ lo_a ∧ hi_a ≤ hi_b) (hin : lo_a ≤ x ∧ x ≤ hi_a) : lo_b ≤ x ∧ x ≤ hi_b := by omega"
            )?;
        }
        LawKind::PatternExhaustiveSound => {
            writeln!(
                out,
                "theorem {theorem_leaf} (u_lo u_hi a_lo a_hi b_lo b_hi x : Int) (hu : u_lo ≤ x ∧ x ≤ u_hi) (hc : a_lo ≤ u_lo ∧ u_hi ≤ b_hi ∧ b_lo ≤ a_hi + 1) : (a_lo ≤ x ∧ x ≤ a_hi) ∨ (b_lo ≤ x ∧ x ≤ b_hi) := by omega"
            )?;
        }
    }
    writeln!(out, "end BlazeLir.LawfulTraits")
}

#[cfg(test)]
mod tests {
    use super::{
        AlgebraicLawForm, LawCheckResult, LawFuel, LawKind, LawObligation, LawPlant, LawProofHint,
        LeanTheorem, NeedsProofReason, TraitLaw, Witness, WitnessReason, check_law_obligation,
        emit_lean_law_obligation, falsify_hash_eq_laws, falsify_ord_laws, falsify_pattern_domain_laws,
        falsify_pattern_domain_laws_planted,
    };
    use crate::ProofHint;
    use core::cmp::Ordering;
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{Alloc, BrandedAlloc, Erased, FixedString, TextHead};
    use blaze_sim::{Config, Tape, broke, check};

    fn run_leak_checked<R>(f: impl for<'id, 'a> FnOnce(&BrandedAlloc<'id, Alloc<'a>>) -> R) -> R {
        let erased = Erased::new(Counting::new(TestHeap));
        let out = BrandedAlloc::scope(Alloc::of(&erased), f);
        erased.inner().assert_empty();
        out
    }

    #[test]
    fn solver_unknown_retains_the_law_proof_hint() {
        run_leak_checked(|alloc| {
            let ob = LawObligation {
                law: TraitLaw::canonical("OrdStrategy", LawKind::OrdTransitive),
                impl_target: TextHead::of("i64"),
                proof_hint: LawProofHint::Auto,
                algebraic_form: Some(AlgebraicLawForm::NaturalIntOrd),
            };
            let fuel = LawFuel { max_steps: 1, ..LawFuel::DEFAULT };
            assert!(matches!(
                check_law_obligation(&ob, fuel, alloc),
                Ok(LawCheckResult::NeedsProof {
                    reason: NeedsProofReason::SolverUnknown,
                    hint: Some(ProofHint::FuelExhausted { used_steps: 1, limit_steps: 1, .. }),
                    ..
                })
            ));
        });
    }

    #[test]
    fn discharges_ord_hash_and_pattern_domain_laws_automatically_via_solver() {
        run_leak_checked(|alloc| {
            let cases = [
                (
                    TraitLaw::canonical("OrdStrategy", LawKind::OrdReflexive),
                    AlgebraicLawForm::NaturalIntOrd,
                ),
                (
                    TraitLaw::canonical("OrdStrategy", LawKind::OrdAntisymmetric),
                    AlgebraicLawForm::NaturalIntOrd,
                ),
                (
                    TraitLaw::canonical("OrdStrategy", LawKind::OrdTransitive),
                    AlgebraicLawForm::NaturalIntOrd,
                ),
                (
                    TraitLaw::canonical("OrdStrategy", LawKind::OrdAntisymmetric),
                    AlgebraicLawForm::ReverseIntOrd,
                ),
                (
                    TraitLaw::canonical("OrdStrategy", LawKind::OrdTransitive),
                    AlgebraicLawForm::ReverseIntOrd,
                ),
                (
                    TraitLaw::canonical("HashStrategy", LawKind::HashEqConsistent),
                    AlgebraicLawForm::UninterpretedHashEq,
                ),
                (
                    TraitLaw::canonical("PatternDomain", LawKind::PatternSubsetSound),
                    AlgebraicLawForm::IntervalSubset,
                ),
                (
                    TraitLaw::canonical("PatternDomain", LawKind::PatternExhaustiveSound),
                    AlgebraicLawForm::IntervalTwoArmExhaustive,
                ),
            ];

            for (law, form) in cases {
                let ob = LawObligation {
                    law,
                    impl_target: TextHead::of("i64"),
                    proof_hint: LawProofHint::Auto,
                    algebraic_form: Some(form),
                };
                let res = check_law_obligation(&ob, LawFuel::DEFAULT, alloc);
                assert!(
                    matches!(res, Ok(LawCheckResult::DischargedAuto { .. })),
                    "expected DischargedAuto for {:?}/{:?}, got {:?}",
                    law.kind,
                    form,
                    res
                );
            }

            // Broken comparator model is refuted with a concrete Counterexample!
            let broken = LawObligation {
                law: TraitLaw::canonical("OrdStrategy", LawKind::OrdReflexive),
                impl_target: TextHead::of("BrokenOrd"),
                proof_hint: LawProofHint::Auto,
                algebraic_form: Some(AlgebraicLawForm::BrokenNonReflexiveOrd),
            };
            let res = check_law_obligation(&broken, LawFuel::DEFAULT, alloc);
            assert!(matches!(
                res,
                Ok(LawCheckResult::Counterexample(Witness {
                    reason: WitnessReason::SolverCounterexample,
                    ..
                }))
            ));
        });
    }

    #[test]
    fn buggy_nan_and_nontransitive_ord_fail_with_exact_violating_witness() {
        let samples = [-10, -1, 0, 1, 2, 99];

        // 1. Valid total orders pass!
        assert!(matches!(
            falsify_ord_laws(|a, b| a.cmp(&b), &samples, LawFuel::DEFAULT),
            LawCheckResult::NeedsProof { reason: NeedsProofReason::NoAlgebraicForm, .. }
        ));
        assert!(matches!(
            falsify_ord_laws(|a, b| a.cmp(&b).reverse(), &samples, LawFuel::DEFAULT),
            LawCheckResult::NeedsProof { reason: NeedsProofReason::NoAlgebraicForm, .. }
        ));

        // 2. Buggy `f32`-style `NaN` comparator (sentinel 99 always returns `Less`!):
        //    MUST fail with exact Counterexample naming `(99, 99)` (non-reflexive)!
        let nan_cmp = |a: i64, b: i64| -> Ordering {
            if a == 99 || b == 99 { Ordering::Less } else { a.cmp(&b) }
        };
        assert!(matches!(
            falsify_ord_laws(nan_cmp, &samples, LawFuel::DEFAULT),
            LawCheckResult::Counterexample(w)
                if w.reason == WitnessReason::OrdNotReflexive && w.args() == &[99, 99]
        ));

        // 3. Buggy non-antisymmetric comparator (reflexive on diagonal, but `(1, 2)` and `(2, 1)`
        //    both return `Less`!): MUST fail naming `(1, 2)`!
        let non_antisym = |a: i64, b: i64| -> Ordering {
            if a == b {
                Ordering::Equal
            } else if (a == 1 && b == 2) || (a == 2 && b == 1) {
                Ordering::Less
            } else {
                a.cmp(&b)
            }
        };
        assert!(matches!(
            falsify_ord_laws(non_antisym, &samples, LawFuel::DEFAULT),
            LawCheckResult::Counterexample(w)
                if w.reason == WitnessReason::OrdNotAntisymmetric && w.args() == &[1, 2]
        ));

        // 4. Buggy non-transitive rock-paper-scissors comparator (`0 < 1 < 2 < 0`):
        let rps = |a: i64, b: i64| -> Ordering {
            match (a, b) {
                (0, 1) | (1, 2) | (2, 0) => Ordering::Less,
                (1, 0) | (2, 1) | (0, 2) => Ordering::Greater,
                _ => a.cmp(&b),
            }
        };
        assert!(matches!(
            falsify_ord_laws(rps, &[0, 1, 2], LawFuel::DEFAULT),
            LawCheckResult::Counterexample(w)
                if w.reason == WitnessReason::OrdNotTransitive && w.args() == &[0, 1, 2]
        ));
    }

    #[test]
    fn hash_eq_inconsistency_and_lean_proof_ref_emission() {
        let samples = [0, 1, 2, 3, 4];

        // Consistent mod-2 equivalence + mod-2 hash passes!
        assert!(matches!(
            falsify_hash_eq_laws(
                |a, b| (a & 1) == (b & 1),
                |a| u64::from((a & 1) != 0),
                &samples,
                LawFuel::TIGHT,
            ),
            LawCheckResult::NeedsProof { reason: NeedsProofReason::NoAlgebraicForm, .. }
        ));

        // Broken: mod-2 equality, identity hash -> `eq(0, 2) == true` but `hash(0) != hash(2)`!
        assert!(matches!(
            falsify_hash_eq_laws(
                |a, b| (a & 1) == (b & 1),
                |a| u64::from_le_bytes(a.to_le_bytes()),
                &samples,
                LawFuel::TIGHT,
            ),
            LawCheckResult::Counterexample(w)
                if w.reason == WitnessReason::HashEqMismatch && w.args() == &[0, 2]
        ));

        // Unverified Lean proof reference + isolated Lean 4 v4.35.0 obligation emission.
        run_leak_checked(|alloc| {
            let Ok(thm) = LeanTheorem::parse("BlazeLir.LawfulTraits.int_interval_subset_sound") else {
                panic!("invalid Lean theorem name");
            };
            let ob = LawObligation {
                law: TraitLaw::canonical("PatternDomain", LawKind::PatternSubsetSound),
                impl_target: TextHead::of("IntIntervalDomain"),
                proof_hint: LawProofHint::LeanRef(thm),
                algebraic_form: None,
            };
            let res = check_law_obligation(&ob, LawFuel::TIGHT, alloc);
            assert!(matches!(res, Ok(LawCheckResult::NeedsProof {
                reason: NeedsProofReason::ExternalProofRequested, ..
            })));

            let mut buf = FixedString::<1024>::new();
            assert_eq!(emit_lean_law_obligation(&ob, &mut buf), Ok(()));
            let Ok(emitted) = buf.text() else { panic!("Lean obligation exceeds buffer") };
            assert!(emitted.contains("set_option maxHeartbeats 200000"));
            assert!(emitted.contains("namespace BlazeLir.LawfulTraits"));
            assert!(emitted.contains("theorem int_interval_subset_sound"));
        });
    }

    #[test]
    fn pattern_witness_requires_a_remaining_vector() {
        for subset in [true, false] {
            for max_vectors in [1, 2] {
                let called = core::cell::Cell::new(false);
                let result = falsify_pattern_domain_laws(
                    &[0], &0, &[], &[0],
                    |_, _| true,
                    |_, _| subset,
                    |_, _| {
                        called.set(true);
                        Some(0)
                    },
                    LawFuel { max_vectors, ..LawFuel::TIGHT },
                );
                assert_eq!(called.get(), max_vectors == 2);
                if max_vectors == 1 {
                    assert!(matches!(result, LawCheckResult::NeedsProof {
                        reason: NeedsProofReason::FuelExhausted, ..
                    }));
                } else {
                    assert!(matches!(result, LawCheckResult::NeedsProof {
                        reason: NeedsProofReason::NoAlgebraicForm, ..
                    }));
                }
            }
        }
    }

    #[test]
    fn planted_bug_controls_are_caught_by_sim_oracle() {
        // Planted SkipExhaustiveWitnessCheck MUST be caught by the oracle!
        let check_with_plant = |tape: &Tape, plant: LawPlant| -> Result<(), blaze_sim::Broke> {
            let universe = (0i64, 10i64);
            let last = tape.int_in(0i64..=9, "last covered value");
            let arm = (0i64, last);
            let samples = [0, 1, last, last + 1, 4, 5, 6, 10];
            // Intentionally buggy `missing_witness` that falsely claims exhaustive (`None`)!
            let res = falsify_pattern_domain_laws_planted(
                &[universe, arm],
                &universe,
                &[arm],
                &samples,
                |&(lo, hi), x| lo <= x && x <= hi,
                |&(a_lo, a_hi), &(b_lo, b_hi)| b_lo <= a_lo && a_hi <= b_hi,
                |_u, _arms| None,
                LawFuel::TIGHT,
                plant,
            );
            if !matches!(
                res,
                LawCheckResult::Counterexample(Witness {
                    reason: WitnessReason::PatternExhaustiveUnsound,
                    values: [x, ..],
                    arity: 1,
                    ..
                }) if i128::from(last) < x && x <= i128::from(universe.1)
            ) {
                return Err(broke!(oracle: "missed unsound exhaustive claim"));
            }
            Ok(())
        };

        // Clean implementation catches the unsound exhaustive claim 100% of the time.
        check(Config::cases(16), |tape| check_with_plant(tape, LawPlant::None));

        // Planted `SkipExhaustiveWitnessCheck` is caught immediately!
        let planted_outcome = blaze_sim::search(Config::cases(16), |tape| {
            check_with_plant(tape, LawPlant::SkipExhaustiveWitnessCheck)
        });
        assert!(
            matches!(planted_outcome, blaze_sim::Verdict::Failed(_)),
            "oracle MUST catch LawPlant::SkipExhaustiveWitnessCheck"
        );
    }
}
