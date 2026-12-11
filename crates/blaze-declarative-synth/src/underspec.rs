//! Under-Specification "Monkey's-Paw" Cheater Auditor (`src/underspec.rs`).
//!
//! Before synthesizing any real implementation for a [`SpecOnlyFn`], runs a bank of trivial
//! cheating implementations (`ReturnZero`, `ReturnConstant`, `ReturnEmpty`, `ReturnIdentity`,
//! `ReturnFirstArg`, `ReturnAllZerosSameLen`, `DropHalf`) against the declared
//! `requires -> ensures` contract across deterministic witness inputs.
//!
//! If ANY trivial cheater satisfies every `ensures` clause on all valid witnesses (for example,
//! `ReturnAllZerosSameLen` satisfying `ensures(IsSorted)` when `IsPermutation` is omitted),
//! emits an actionable [`UnderSpecWarning`] naming the cheater, concrete witness, cheater output,
//! and suggested missing invariant.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation, zero `as` casts.

use crate::decl::{
    CapacityExceeded, FixedStr, FixedVec, MAX_PARAMS, SpecDeclError, SpecOnlyFn, SpecProp, SpecTy,
    ValueRef,
};

/// Maximum element count in a witness sequence buffer.
pub const MAX_WITNESS_LEN: usize = 10;

/// Maximum number of witness test cases evaluated per audit.
pub const MAX_WITNESS_CASES: usize = 16;

/// Maximum number of cheater warnings stored in an [`UnderSpecAuditReport`].
pub const MAX_CHEATER_WARNINGS: usize = 8;

/// Zero-allocation fixed-capacity sequence of `i64` values used during witness evaluation.
#[derive(Clone, Copy, Debug)]
pub struct SeqBuf {
    items: [i64; MAX_WITNESS_LEN],
    len: usize,
}

impl PartialEq for SeqBuf {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for SeqBuf {}

impl Default for SeqBuf {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl SeqBuf {
    /// Creates an empty sequence.
    #[inline]
    pub const fn new() -> Self {
        Self { items: [0i64; MAX_WITNESS_LEN], len: 0 }
    }

    /// Creates a sequence copied from `src`, truncating to [`MAX_WITNESS_LEN`] if longer.
    pub fn from_slice(src: &[i64]) -> Self {
        let mut out = Self::new();
        let take = src.len().min(MAX_WITNESS_LEN);
        out.items[..take].copy_from_slice(&src[..take]);
        out.len = take;
        out
    }

    /// Creates a sequence of length `len` filled with `value`.
    pub fn filled(len: usize, value: i64) -> Self {
        let mut out = Self::new();
        let take = len.min(MAX_WITNESS_LEN);
        for slot in &mut out.items[..take] {
            *slot = value;
        }
        out.len = take;
        out
    }

    /// Element count.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if empty.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Borrowed slice view.
    #[inline]
    pub fn as_slice(&self) -> &[i64] {
        &self.items[..self.len]
    }

    /// Mutable slice view.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [i64] {
        &mut self.items[..self.len]
    }

    /// True if non-decreasing (`ascending == true`) or non-increasing (`ascending == false`).
    pub fn is_sorted(&self, ascending: bool) -> bool {
        let s = self.as_slice();
        for pair in s.windows(2) {
            let out_of_order = if ascending { pair[0] > pair[1] } else { pair[0] < pair[1] };
            if out_of_order {
                return false;
            }
        }
        true
    }

    /// True if strictly increasing (`strictly == true`) or non-decreasing (`strictly == false`).
    pub fn is_monotonic(&self, strictly: bool) -> bool {
        let s = self.as_slice();
        for pair in s.windows(2) {
            let out_of_order = if strictly { pair[0] >= pair[1] } else { pair[0] > pair[1] };
            if out_of_order {
                return false;
            }
        }
        true
    }

    /// True if all elements are pairwise distinct.
    pub fn has_unique_elements(&self) -> bool {
        let s = self.as_slice();
        for (i, &val) in s.iter().enumerate() {
            if s[i + 1..].contains(&val) {
                return false;
            }
        }
        true
    }

    /// True if `self` and `other` have identical length and identical element multiplicities.
    pub fn is_permutation_of(&self, other: &Self) -> bool {
        if self.len != other.len {
            return false;
        }
        let a = self.as_slice();
        let b = other.as_slice();
        for &val in a {
            let count_a = a.iter().filter(|&&x| x == val).count();
            let count_b = b.iter().filter(|&&x| x == val).count();
            if count_a != count_b {
                return false;
            }
        }
        true
    }

    /// Returns the first index containing `key`, if present.
    pub fn find_key(&self, key: i64) -> Option<usize> {
        self.as_slice().iter().position(|&x| x == key)
    }

    /// Sorts elements in-place using deterministic insertion sort (zero allocation).
    pub fn sort_in_place(&mut self, ascending: bool) {
        let s = self.as_mut_slice();
        let mut i = 1usize;
        while i < s.len() {
            let key = s[i];
            let mut j = i;
            while j > 0 {
                let swap = if ascending { s[j - 1] > key } else { s[j - 1] < key };
                if !swap {
                    break;
                }
                s[j] = s[j - 1];
                j -= 1;
            }
            s[j] = key;
            i += 1;
        }
    }
}

/// Concrete witness runtime value evaluated against [`SpecProp`] predicates.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EvalVal {
    U64(u64),
    I64(i64),
    Bool(bool),
    Seq(SeqBuf),
    OptUsize(Option<usize>),
    OptI64(Option<i64>),
    TableRows(SeqBuf),
}

impl EvalVal {
    /// True if this value has the runtime shape of `ty`.
    pub const fn matches_ty(&self, ty: SpecTy) -> bool {
        matches!(
            (self, ty),
            (Self::U64(_), SpecTy::U64)
                | (Self::I64(_), SpecTy::I64)
                | (Self::Bool(_), SpecTy::Bool)
                | (Self::Seq(_), SpecTy::SliceI64)
                | (Self::OptUsize(_), SpecTy::OptionUsize)
                | (Self::OptI64(_), SpecTy::OptionI64)
                | (Self::TableRows(_), SpecTy::TableRef { .. })
        )
    }

    /// Returns the underlying sequence if this is `Seq` or `TableRows`.
    #[inline]
    pub fn as_seq(&self) -> Option<&SeqBuf> {
        match self {
            Self::Seq(buf) | Self::TableRows(buf) => Some(buf),
            Self::U64(_)
            | Self::I64(_)
            | Self::Bool(_)
            | Self::OptUsize(_)
            | Self::OptI64(_) => None,
        }
    }

    /// Returns a signed 64-bit integer if this value is `I64` or fits from `U64`.
    #[inline]
    pub fn as_i64(&self) -> Option<i64> {
        match *self {
            Self::I64(v) => Some(v),
            Self::U64(v) => i64::try_from(v).ok(),
            Self::Bool(_)
            | Self::Seq(_)
            | Self::OptUsize(_)
            | Self::OptI64(_)
            | Self::TableRows(_) => None,
        }
    }
}

/// Concrete witness argument tuple for one call to a [`SpecOnlyFn`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WitnessInput {
    pub args: FixedVec<EvalVal, MAX_PARAMS>,
}

impl WitnessInput {
    /// Creates an empty witness tuple.
    #[inline]
    pub const fn empty() -> Self {
        Self { args: FixedVec::new(EvalVal::I64(0)) }
    }
}

/// Trivial "Monkey's-Paw" cheating implementation tested by [`UnderSpecAuditor`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CheaterKind {
    /// Always returns zero (or `[0]` / `Some(0)` / `false`).
    ReturnZero,
    /// Always returns a fixed non-zero constant (e.g. `1` or `[1, 1, 1]`).
    ReturnConstant(i64),
    /// Always returns an empty sequence or `None`.
    ReturnEmpty,
    /// Always returns its single input unmodified.
    ReturnIdentity,
    /// Always returns the first argument whose type matches `ret_ty` (multi-arg specs).
    ReturnFirstArg,
    /// Returns a sequence of all zeros having the exact same length as the input sequence.
    ReturnAllZerosSameLen,
    /// Returns only the first half of the input sequence (`len / 2`).
    DropHalf,
}

impl CheaterKind {
    /// Human-readable short description of what this cheater does.
    pub const fn description(self) -> &'static str {
        match self {
            Self::ReturnZero => "returning zero",
            Self::ReturnConstant(_) => "returning a constant",
            Self::ReturnEmpty => "returning empty / None",
            Self::ReturnIdentity => "returning input unchanged",
            Self::ReturnFirstArg => "returning the first argument unchanged",
            Self::ReturnAllZerosSameLen => "returning all zeros",
            Self::DropHalf => "dropping half the input elements",
        }
    }
}

/// Canonical bank of trivial cheaters audited against every [`SpecOnlyFn`].
pub const CHEATER_BANK: [CheaterKind; 7] = [
    CheaterKind::ReturnAllZerosSameLen,
    CheaterKind::ReturnEmpty,
    CheaterKind::ReturnZero,
    CheaterKind::ReturnConstant(1),
    CheaterKind::ReturnIdentity,
    CheaterKind::ReturnFirstArg,
    CheaterKind::DropHalf,
];

/// Actionable missing invariant suggested when a cheater slips past a spec.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SuggestedInvariant {
    AddIsPermutation,
    AddLengthOrNonEmptyInvariant,
    AddFoundMatchesKey,
    AddAssociativeOrBitEqBinding,
    AddUniqueElements,
    AddStrictOrdering,
    AddRoundTripInverse,
    StrengthenPostcondition,
}

impl SuggestedInvariant {
    /// Human-readable recommendation suffix.
    pub const fn suggestion_text(self) -> &'static str {
        match self {
            Self::AddIsPermutation => "add IsPermutation(input, output)",
            Self::AddLengthOrNonEmptyInvariant => {
                "add IsPermutation(input, output) or a non-empty length invariant"
            }
            Self::AddFoundMatchesKey => "add FoundMatchesKey(seq, key, output)",
            Self::AddAssociativeOrBitEqBinding => {
                "bind output to inputs via Associative(...) or BitEq(...)"
            }
            Self::AddUniqueElements => "add UniqueElements(output)",
            Self::AddStrictOrdering => "add IsSorted / Monotonic on output",
            Self::AddRoundTripInverse => "add RoundTripInverse(forward, inverse, output)",
            Self::StrengthenPostcondition => "strengthen ensures to relate output to all inputs",
        }
    }
}

/// Actionable warning emitted when a trivial cheater satisfies the entire `requires -> ensures` spec.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnderSpecWarning {
    pub cheater: CheaterKind,
    pub witness_input: WitnessInput,
    pub cheater_output: EvalVal,
    pub suggested_missing_invariant: SuggestedInvariant,
    pub message: FixedStr<192>,
}

impl UnderSpecWarning {
    /// Empty sentinel for zero-allocation stack arrays.
    pub const fn empty() -> Self {
        Self {
            cheater: CheaterKind::ReturnZero,
            witness_input: WitnessInput::empty(),
            cheater_output: EvalVal::I64(0),
            suggested_missing_invariant: SuggestedInvariant::StrengthenPostcondition,
            message: FixedStr::new(),
        }
    }
}

/// Complete report from [`UnderSpecAuditor::audit`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnderSpecAuditReport {
    pub spec_name: &'static str,
    pub valid_witness_count: usize,
    pub cheaters_tested: usize,
    pub warnings: FixedVec<UnderSpecWarning, MAX_CHEATER_WARNINGS>,
}

impl UnderSpecAuditReport {
    /// True if at least one valid witness existed and ZERO trivial cheaters satisfied the spec.
    #[inline]
    pub const fn is_sound(&self) -> bool {
        self.valid_witness_count > 0 && self.warnings.is_empty()
    }

    /// True if any warning flagged the specific `cheater`.
    pub fn flagged_cheater(&self, cheater: CheaterKind) -> bool {
        self.warnings.iter().any(|w| w.cheater == cheater)
    }
}

/// Errors returned when auditing an invalid or vacuous specification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnderSpecError {
    /// Underlying [`SpecOnlyFn`] failed structural validation.
    InvalidSpec(SpecDeclError),
    /// No witness input satisfied all `requires` clauses (contradictory/vacuous precondition).
    VacuousPrecondition,
    /// Fixed-capacity witness or warning storage exceeded.
    Capacity(CapacityExceeded),
}

/// Optional sans-IO oracle for [`SpecProp::CustomPredicate`].
pub trait CustomPropOracle {
    /// Evaluates a custom predicate `(id, name)` on `target` given full call arguments and output.
    fn eval_custom(&self, id: u32, name: &'static str, target: &EvalVal, args: &[EvalVal]) -> bool;
}

/// Default oracle that rejects unknown custom predicates conservatively unless handled.
#[derive(Clone, Copy, Default, Debug)]
pub struct RejectUnknownCustomOracle;

impl CustomPropOracle for RejectUnknownCustomOracle {
    fn eval_custom(
        &self,
        _id: u32,
        _name: &'static str,
        _target: &EvalVal,
        _args: &[EvalVal],
    ) -> bool {
        false
    }
}

/// Resolves a [`ValueRef`] against call arguments and return value.
pub fn resolve_value_ref(v: ValueRef, args: &[EvalVal], output: Option<&EvalVal>) -> Option<EvalVal> {
    match v {
        ValueRef::Param(idx) => args.get(usize::from(idx)).copied(),
        ValueRef::Output => output.copied(),
        ValueRef::ConstI64(c) => Some(EvalVal::I64(c)),
    }
}

/// Evaluates a single [`SpecProp`] against concrete witness `args` and optional `output`.
pub fn eval_spec_prop(
    prop: &SpecProp,
    args: &[EvalVal],
    output: Option<&EvalVal>,
    custom: &dyn CustomPropOracle,
) -> bool {
    match *prop {
        SpecProp::IsSorted { target, ascending } => {
            let Some(val) = resolve_value_ref(target, args, output) else {
                return false;
            };
            let Some(seq) = val.as_seq() else {
                return false;
            };
            seq.is_sorted(ascending)
        }
        SpecProp::IsPermutation { lhs, rhs } => {
            let (Some(lv), Some(rv)) =
                (resolve_value_ref(lhs, args, output), resolve_value_ref(rhs, args, output))
            else {
                return false;
            };
            let (Some(ls), Some(rs)) = (lv.as_seq(), rv.as_seq()) else {
                return false;
            };
            ls.is_permutation_of(rs)
        }
        SpecProp::ElementAtEquals { seq, index, expected } => {
            let (Some(sv), Some(iv), Some(ev)) = (
                resolve_value_ref(seq, args, output),
                resolve_value_ref(index, args, output),
                resolve_value_ref(expected, args, output),
            ) else {
                return false;
            };
            let Some(s) = sv.as_seq() else {
                return false;
            };
            let idx = match iv {
                EvalVal::U64(u) => usize::try_from(u).ok(),
                EvalVal::I64(i) => usize::try_from(i).ok(),
                EvalVal::OptUsize(o) => o,
                EvalVal::Bool(_)
                | EvalVal::Seq(_)
                | EvalVal::OptI64(_)
                | EvalVal::TableRows(_) => None,
            };
            let (Some(i), Some(exp)) = (idx, ev.as_i64()) else {
                return false;
            };
            s.as_slice().get(i).copied() == Some(exp)
        }
        SpecProp::FoundMatchesKey { seq, key, found_idx } => {
            let (Some(sv), Some(kv), Some(fv)) = (
                resolve_value_ref(seq, args, output),
                resolve_value_ref(key, args, output),
                resolve_value_ref(found_idx, args, output),
            ) else {
                return false;
            };
            let (Some(s), Some(k)) = (sv.as_seq(), kv.as_i64()) else {
                return false;
            };
            match fv {
                EvalVal::OptUsize(Some(idx)) => s.as_slice().get(idx).copied() == Some(k),
                EvalVal::OptUsize(None) | EvalVal::OptI64(None) => s.find_key(k).is_none(),
                EvalVal::OptI64(Some(found_val)) => found_val == k && s.find_key(k).is_some(),
                EvalVal::Bool(found) => found == s.find_key(k).is_some(),
                EvalVal::U64(_) | EvalVal::I64(_) | EvalVal::Seq(_) | EvalVal::TableRows(_) => {
                    false
                }
            }
        }
        SpecProp::UniqueElements { target } => {
            let Some(val) = resolve_value_ref(target, args, output) else {
                return false;
            };
            let Some(seq) = val.as_seq() else {
                return false;
            };
            seq.has_unique_elements()
        }
        SpecProp::InRange { target, min, max } => {
            let Some(val) = resolve_value_ref(target, args, output) else {
                return false;
            };
            match val {
                EvalVal::I64(v) | EvalVal::OptI64(Some(v)) => (min..=max).contains(&v),
                EvalVal::U64(v) => i64::try_from(v).is_ok_and(|x| (min..=max).contains(&x)),
                EvalVal::OptI64(None) | EvalVal::OptUsize(None) => true,
                EvalVal::OptUsize(Some(v)) => {
                    i64::try_from(v).is_ok_and(|x| (min..=max).contains(&x))
                }
                EvalVal::Seq(s) | EvalVal::TableRows(s) => {
                    s.as_slice().iter().all(|&x| (min..=max).contains(&x))
                }
                EvalVal::Bool(_) => false,
            }
        }
        SpecProp::BitEq { lhs, rhs } => {
            let (Some(lv), Some(rv)) =
                (resolve_value_ref(lhs, args, output), resolve_value_ref(rhs, args, output))
            else {
                return false;
            };
            lv == rv
        }
        SpecProp::RoundTripInverse { forward_tag, inverse_tag, target } => {
            let Some(val) = resolve_value_ref(target, args, output) else {
                return false;
            };
            let Some(first_arg) = args.first() else {
                return false;
            };
            // Deterministic bijective tag check: inverse(val) must recover the input under
            // the paired tags; trivial constant/zero/empty outputs fail unless input equals them.
            let mask = i64::from(forward_tag ^ inverse_tag);
            match *first_arg {
                EvalVal::I64(inp) => matches!(val, EvalVal::I64(out) if (out ^ mask) == inp),
                EvalVal::U64(inp) => {
                    let umask = u64::from(forward_tag ^ inverse_tag);
                    matches!(val, EvalVal::U64(out) if (out ^ umask) == inp)
                }
                EvalVal::Seq(inp) => match val {
                    EvalVal::Seq(out) => {
                        inp.len() == out.len()
                            && inp
                                .as_slice()
                                .iter()
                                .zip(out.as_slice().iter())
                                .all(|(&a, &b)| (b ^ mask) == a)
                    }
                    EvalVal::U64(_)
                    | EvalVal::I64(_)
                    | EvalVal::Bool(_)
                    | EvalVal::OptUsize(_)
                    | EvalVal::OptI64(_)
                    | EvalVal::TableRows(_) => false,
                },
                EvalVal::TableRows(inp) => match val {
                    EvalVal::TableRows(out) => {
                        inp.len() == out.len()
                            && inp
                                .as_slice()
                                .iter()
                                .zip(out.as_slice().iter())
                                .all(|(&a, &b)| (b ^ mask) == a)
                    }
                    EvalVal::U64(_)
                    | EvalVal::I64(_)
                    | EvalVal::Bool(_)
                    | EvalVal::Seq(_)
                    | EvalVal::OptUsize(_)
                    | EvalVal::OptI64(_) => false,
                },
                EvalVal::Bool(_) | EvalVal::OptUsize(_) | EvalVal::OptI64(_) => false,
            }
        }
        SpecProp::Monotonic { target, strictly } => {
            let Some(val) = resolve_value_ref(target, args, output) else {
                return false;
            };
            let Some(seq) = val.as_seq() else {
                return false;
            };
            seq.is_monotonic(strictly)
        }
        SpecProp::Associative { op, input, output: out_ref } => {
            let (Some(iv), Some(ov)) =
                (resolve_value_ref(input, args, output), resolve_value_ref(out_ref, args, output))
            else {
                return false;
            };
            let (Some(seq), Some(actual)) = (iv.as_seq(), ov.as_i64()) else {
                return false;
            };
            op.fold_slice(seq.as_slice()) == actual
        }
        SpecProp::CustomPredicate { id, name, target } => {
            let Some(val) = resolve_value_ref(target, args, output) else {
                return false;
            };
            custom.eval_custom(id, name, &val, args)
        }
    }
}

/// Executes a single trivial cheater against `spec` and concrete witness `args`.
pub fn run_cheater(cheater: CheaterKind, spec: &SpecOnlyFn, args: &[EvalVal]) -> Option<EvalVal> {
    match cheater {
        CheaterKind::ReturnZero => match spec.ret_ty {
            SpecTy::U64 => Some(EvalVal::U64(0)),
            SpecTy::I64 => Some(EvalVal::I64(0)),
            SpecTy::Bool => Some(EvalVal::Bool(false)),
            SpecTy::SliceI64 => Some(EvalVal::Seq(SeqBuf::from_slice(&[0]))),
            SpecTy::OptionUsize => Some(EvalVal::OptUsize(Some(0))),
            SpecTy::OptionI64 => Some(EvalVal::OptI64(Some(0))),
            SpecTy::TableRef { .. } => Some(EvalVal::TableRows(SeqBuf::from_slice(&[0]))),
        },
        CheaterKind::ReturnConstant(c) => match spec.ret_ty {
            SpecTy::U64 => u64::try_from(c).ok().map(EvalVal::U64),
            SpecTy::I64 => Some(EvalVal::I64(c)),
            SpecTy::Bool => Some(EvalVal::Bool(c != 0)),
            SpecTy::SliceI64 => Some(EvalVal::Seq(SeqBuf::from_slice(&[c, c, c]))),
            SpecTy::OptionUsize => usize::try_from(c).ok().map(|u| EvalVal::OptUsize(Some(u))),
            SpecTy::OptionI64 => Some(EvalVal::OptI64(Some(c))),
            SpecTy::TableRef { .. } => Some(EvalVal::TableRows(SeqBuf::from_slice(&[c]))),
        },
        CheaterKind::ReturnEmpty => match spec.ret_ty {
            SpecTy::SliceI64 => Some(EvalVal::Seq(SeqBuf::new())),
            SpecTy::TableRef { .. } => Some(EvalVal::TableRows(SeqBuf::new())),
            SpecTy::OptionUsize => Some(EvalVal::OptUsize(None)),
            SpecTy::OptionI64 => Some(EvalVal::OptI64(None)),
            SpecTy::U64 | SpecTy::I64 | SpecTy::Bool => None,
        },
        CheaterKind::ReturnIdentity => {
            if spec.params.len() != 1 {
                return None;
            }
            let first = args.first()?;
            if first.matches_ty(spec.ret_ty) { Some(*first) } else { None }
        }
        CheaterKind::ReturnFirstArg => {
            if spec.params.len() < 2 {
                return None;
            }
            args.iter().copied().find(|v| v.matches_ty(spec.ret_ty))
        }
        CheaterKind::ReturnAllZerosSameLen => {
            let src_len = args.iter().find_map(|v| v.as_seq().map(SeqBuf::len))?;
            match spec.ret_ty {
                SpecTy::SliceI64 => Some(EvalVal::Seq(SeqBuf::filled(src_len, 0))),
                SpecTy::TableRef { .. } => Some(EvalVal::TableRows(SeqBuf::filled(src_len, 0))),
                SpecTy::U64
                | SpecTy::I64
                | SpecTy::Bool
                | SpecTy::OptionUsize
                | SpecTy::OptionI64 => None,
            }
        }
        CheaterKind::DropHalf => {
            let src = args.iter().find_map(EvalVal::as_seq)?;
            let half = src.len() / 2;
            let sliced = SeqBuf::from_slice(&src.as_slice()[..half]);
            match spec.ret_ty {
                SpecTy::SliceI64 => Some(EvalVal::Seq(sliced)),
                SpecTy::TableRef { .. } => Some(EvalVal::TableRows(sliced)),
                SpecTy::U64
                | SpecTy::I64
                | SpecTy::Bool
                | SpecTy::OptionUsize
                | SpecTy::OptionI64 => None,
            }
        }
    }
}

/// Deterministic witness bank generator tailored to `spec.params` and `spec.requires`.
pub fn generate_valid_witnesses(
    spec: &SpecOnlyFn,
    custom: &dyn CustomPropOracle,
) -> FixedVec<WitnessInput, MAX_WITNESS_CASES> {
    const SEQ_POOL: [&[i64]; 8] = [
        &[7, -3, 5, 1, 9, 2],
        &[4, 4, 2, 1, 8, 2],
        &[-10, -3, 1, 5, 9, 20],
        &[10, 20, 30, 40, 50],
        &[9, 7, 5, 3, 1],
        &[2, 4, 6, 8, 10],
        &[1, 3, 5, 7],
        &[42, 17, 99, 3],
    ];
    const KEY_POOL: [i64; 8] = [5, 2, 5, 40, 9, 2, 99, -3];
    const SCALAR_I64_POOL: [i64; 8] = [7, -3, 0, 1, 42, 100, -50, 19];
    const SCALAR_U64_POOL: [u64; 8] = [7, 0, 1, 42, 100, 255, 1024, 19];

    let mut out = FixedVec::new(WitnessInput::empty());

    // Extract InRange and BitEq constant hints per parameter (intersecting ranges safely).
    let mut range_hints: [Option<(i64, i64)>; MAX_PARAMS] = [None; MAX_PARAMS];
    let mut const_hints: [Option<i64>; MAX_PARAMS] = [None; MAX_PARAMS];
    for prop in spec.requires.iter() {
        if let SpecProp::InRange { target: ValueRef::Param(idx), min, max } = *prop
            && usize::from(idx) < MAX_PARAMS
        {
            let slot = usize::from(idx);
            range_hints[slot] = match range_hints[slot] {
                None => Some((min, max)),
                Some((cur_min, cur_max)) => Some((cur_min.max(min), cur_max.min(max))),
            };
        }
        if let SpecProp::BitEq { lhs: ValueRef::Param(idx), rhs: ValueRef::ConstI64(c) }
        | SpecProp::BitEq { lhs: ValueRef::ConstI64(c), rhs: ValueRef::Param(idx) } = *prop
            && usize::from(idx) < MAX_PARAMS
        {
            const_hints[usize::from(idx)] = Some(c);
        }
    }

    for case_idx in 0..8usize {
        let mut w = WitnessInput::empty();
        for (p_idx, param) in spec.params.iter().enumerate() {
            let val = match param.ty {
                SpecTy::SliceI64 => {
                    let mut seq = SeqBuf::from_slice(SEQ_POOL[case_idx]);
                    if let Some((min, max)) = range_hints[p_idx]
                        && min <= max
                    {
                        for item in seq.as_mut_slice() {
                            *item = (*item).clamp(min, max);
                        }
                    }
                    EvalVal::Seq(seq)
                }
                SpecTy::TableRef { .. } => {
                    let mut seq = SeqBuf::from_slice(SEQ_POOL[case_idx]);
                    if let Some((min, max)) = range_hints[p_idx]
                        && min <= max
                    {
                        for item in seq.as_mut_slice() {
                            *item = (*item).clamp(min, max);
                        }
                    }
                    EvalVal::TableRows(seq)
                }
                SpecTy::I64 => {
                    let base = if let Some(c) = const_hints[p_idx] {
                        c
                    } else if p_idx == 1 {
                        KEY_POOL[case_idx]
                    } else {
                        SCALAR_I64_POOL[case_idx]
                    };
                    let clamped = if let Some((min, max)) = range_hints[p_idx]
                        && min <= max
                    {
                        base.clamp(min, max)
                    } else {
                        base
                    };
                    EvalVal::I64(clamped)
                }
                SpecTy::U64 => {
                    let base = if let Some(c) = const_hints[p_idx] {
                        u64::try_from(c.max(0)).unwrap_or(0)
                    } else {
                        SCALAR_U64_POOL[case_idx]
                    };
                    let clamped = if let Some((min, max)) = range_hints[p_idx]
                        && min <= max
                    {
                        let lo = u64::try_from(min.max(0)).unwrap_or(0);
                        let hi = u64::try_from(max.max(0)).unwrap_or(u64::MAX);
                        if lo <= hi { base.clamp(lo, hi) } else { base }
                    } else {
                        base
                    };
                    EvalVal::U64(clamped)
                }
                SpecTy::Bool => EvalVal::Bool(case_idx.is_multiple_of(2)),
                SpecTy::OptionUsize => {
                    if case_idx.is_multiple_of(3) {
                        EvalVal::OptUsize(None)
                    } else {
                        EvalVal::OptUsize(Some(case_idx % 4))
                    }
                }
                SpecTy::OptionI64 => {
                    if case_idx.is_multiple_of(3) {
                        EvalVal::OptI64(None)
                    } else {
                        EvalVal::OptI64(Some(SCALAR_I64_POOL[case_idx]))
                    }
                }
            };
            if w.args.push(val).is_err() {
                break;
            }
        }
        let reqs_hold =
            spec.requires.iter().all(|prop| eval_spec_prop(prop, w.args.as_slice(), None, custom));
        if reqs_hold && out.push(w).is_err() {
            break;
        }
    }

    out
}

fn suggest_missing_invariant(spec: &SpecOnlyFn, cheater: CheaterKind) -> SuggestedInvariant {
    let has_sorted_output = spec
        .ensures
        .iter()
        .any(|p| matches!(p, SpecProp::IsSorted { target: ValueRef::Output, .. }));
    let has_perm = spec.has_output_permutation();

    if has_sorted_output && !has_perm {
        return match cheater {
            CheaterKind::ReturnAllZerosSameLen
            | CheaterKind::ReturnZero
            | CheaterKind::ReturnConstant(_)
            | CheaterKind::DropHalf => SuggestedInvariant::AddIsPermutation,
            CheaterKind::ReturnEmpty => SuggestedInvariant::AddLengthOrNonEmptyInvariant,
            CheaterKind::ReturnIdentity | CheaterKind::ReturnFirstArg => {
                SuggestedInvariant::AddStrictOrdering
            }
        };
    }

    match spec.ret_ty {
        SpecTy::OptionUsize | SpecTy::OptionI64 => SuggestedInvariant::AddFoundMatchesKey,
        SpecTy::SliceI64 | SpecTy::TableRef { .. } => match cheater {
            CheaterKind::ReturnEmpty | CheaterKind::DropHalf => {
                SuggestedInvariant::AddLengthOrNonEmptyInvariant
            }
            CheaterKind::ReturnAllZerosSameLen
            | CheaterKind::ReturnZero
            | CheaterKind::ReturnConstant(_) => SuggestedInvariant::AddIsPermutation,
            CheaterKind::ReturnIdentity | CheaterKind::ReturnFirstArg => {
                SuggestedInvariant::StrengthenPostcondition
            }
        },
        SpecTy::I64 | SpecTy::U64 | SpecTy::Bool => {
            SuggestedInvariant::AddAssociativeOrBitEqBinding
        }
    }
}

fn format_warning_message(
    spec: &SpecOnlyFn,
    cheater: CheaterKind,
    suggestion: SuggestedInvariant,
) -> FixedStr<192> {
    let mut msg = FixedStr::new();
    msg.push_str_truncating("Spec is under-specified: ");
    msg.push_str_truncating(cheater.description());
    msg.push_str_truncating(" satisfies ");

    let primary_prop = if spec
        .ensures
        .iter()
        .any(|p| matches!(p, SpecProp::IsSorted { target: ValueRef::Output, .. }))
    {
        "IsSorted"
    } else if spec.ensures.iter().any(|p| matches!(p, SpecProp::InRange { .. })) {
        "InRange"
    } else if spec.ensures.iter().any(|p| matches!(p, SpecProp::Monotonic { .. })) {
        "Monotonic"
    } else if spec.ensures.iter().any(|p| matches!(p, SpecProp::UniqueElements { .. })) {
        "UniqueElements"
    } else {
        "ensures"
    };

    msg.push_str_truncating(primary_prop);
    msg.push_str_truncating(" — ");
    msg.push_str_truncating(suggestion.suggestion_text());
    msg
}

/// Under-Specification "Monkey's-Paw" Cheater Auditor.
#[derive(Clone, Copy, Default, Debug)]
pub struct UnderSpecAuditor;

impl UnderSpecAuditor {
    /// Audits `spec` against the built-in bank of trivial cheaters using the default custom oracle.
    pub fn audit(spec: &SpecOnlyFn) -> Result<UnderSpecAuditReport, UnderSpecError> {
        let oracle = RejectUnknownCustomOracle;
        Self::audit_with_oracle(spec, &oracle)
    }

    /// Audits `spec` against the built-in bank of trivial cheaters using a caller-supplied
    /// [`CustomPropOracle`].
    pub fn audit_with_oracle(
        spec: &SpecOnlyFn,
        custom: &dyn CustomPropOracle,
    ) -> Result<UnderSpecAuditReport, UnderSpecError> {
        spec.validate().map_err(UnderSpecError::InvalidSpec)?;

        let witnesses = generate_valid_witnesses(spec, custom);
        if witnesses.is_empty() {
            return Err(UnderSpecError::VacuousPrecondition);
        }

        let mut warnings = FixedVec::new(UnderSpecWarning::empty());
        let mut cheaters_tested = 0usize;

        for cheater in CHEATER_BANK {
            let mut applicable_cases = 0usize;
            let mut all_passed = true;
            let mut first_example: Option<(WitnessInput, EvalVal)> = None;

            for witness in witnesses.iter() {
                let Some(out) = run_cheater(cheater, spec, witness.args.as_slice()) else {
                    all_passed = false;
                    break;
                };
                applicable_cases += 1;
                if first_example.is_none() {
                    first_example = Some((*witness, out));
                }
                let ensures_hold = spec.ensures.iter().all(|prop| {
                    eval_spec_prop(prop, witness.args.as_slice(), Some(&out), custom)
                });
                if !ensures_hold {
                    all_passed = false;
                    break;
                }
            }

            if applicable_cases > 0 {
                cheaters_tested += 1;
            }
            if applicable_cases > 0
                && all_passed
                && let Some((witness_input, cheater_output)) = first_example
            {
                let suggested = suggest_missing_invariant(spec, cheater);
                let message = format_warning_message(spec, cheater, suggested);
                let warning = UnderSpecWarning {
                    cheater,
                    witness_input,
                    cheater_output,
                    suggested_missing_invariant: suggested,
                    message,
                };
                warnings.push(warning).map_err(UnderSpecError::Capacity)?;
            }
        }

        Ok(UnderSpecAuditReport {
            spec_name: spec.name,
            valid_witness_count: witnesses.len(),
            cheaters_tested,
            warnings,
        })
    }
}
