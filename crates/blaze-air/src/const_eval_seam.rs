//! Shared policy and evidence for type checking and constant evaluation.
//! Diagnostics own bounded text. Proof identities always use the full inputs.

use blaze_ids::Hasher;
use blaze_own::TextHead;
use blaze_own::blaze_int::Cast;
use core::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstTryKind {
    ResultErr,
    OptionNone,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstTryPayload {
    None,
    Unit,
    Bool(bool),
    Int(i128),
    Uint(u128),
    Char(char),
    Str { bytes: [u8; 96], len: u8, truncated: bool },
    Variant { name_bytes: [u8; 64], name_len: u8, tag: u32, int_payload: Option<i128> },
    Opaque,
}

fn inline_text<const N: usize>(text: &str) -> ([u8; N], u8) {
    let head = TextHead::<N>::of(text);
    let mut bytes = [0; N];
    let mut len = 0u8;
    // TextHead statically limits the prefix to at most 255 bytes.
    for (dst, byte) in bytes.iter_mut().zip(head.kept().bytes()) {
        *dst = byte;
        len += 1;
    }
    (bytes, len)
}

// Payload fields are public, so validate both length and encoding on read.
fn read_text(bytes: &[u8], len: u8) -> Option<&str> {
    let Ok(text) = core::str::from_utf8(bytes.get(..usize::from(len))?) else { return None };
    Some(text)
}

impl ConstTryPayload {
    pub fn from_str_trunc(text: &str) -> Self {
        let (bytes, len) = inline_text::<96>(text);
        Self::Str { bytes, len, truncated: usize::from(len) < text.len() }
    }

    pub fn from_variant(name: &str, tag: u32, int_payload: Option<i128>) -> Self {
        let (name_bytes, name_len) = inline_text::<64>(name);
        Self::Variant { name_bytes, name_len, tag, int_payload }
    }

    pub fn as_str(&self) -> Option<&str> {
        let Self::Str { bytes, len, .. } = self else { return None };
        read_text(bytes, *len)
    }

    pub fn variant_name(&self) -> Option<&str> {
        let Self::Variant { name_bytes, name_len, .. } = self else { return None };
        read_text(name_bytes, *name_len)
    }
}

impl fmt::Display for ConstTryPayload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::None => f.write_str("None"),
            Self::Unit => f.write_str("()"),
            Self::Bool(v) => write!(f, "{v}"),
            Self::Int(v) => write!(f, "{v}"),
            Self::Uint(v) => write!(f, "{v}"),
            Self::Char(v) => write!(f, "{v:?}"),
            Self::Str { truncated, .. } => {
                let Some(text) = self.as_str() else { return f.write_str("<invalid string>") };
                write!(f, "{text:?}")?;
                if *truncated {
                    f.write_str("...")?;
                }
                Ok(())
            }
            Self::Variant { tag, int_payload, .. } => {
                if let Some(name) = self.variant_name().filter(|name| !name.is_empty()) {
                    f.write_str(name)?;
                } else {
                    write!(f, "variant#{tag}")?;
                }
                if let Some(n) = int_payload {
                    write!(f, "({n})")?;
                }
                Ok(())
            }
            Self::Opaque => f.write_str("<opaque>"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstTryFailure {
    pub kind: ConstTryKind,
    pub payload: ConstTryPayload,
    pub expr_index: u32,
    pub span_start: u32,
    pub span_end: u32,
}

impl ConstTryFailure {
    pub const fn result_err(
        expr_index: u32,
        span_start: u32,
        span_end: u32,
        payload: ConstTryPayload,
    ) -> Self {
        Self { kind: ConstTryKind::ResultErr, payload, expr_index, span_start, span_end }
    }

    pub const fn option_none(expr_index: u32, span_start: u32, span_end: u32) -> Self {
        Self {
            kind: ConstTryKind::OptionNone,
            payload: ConstTryPayload::None,
            expr_index,
            span_start,
            span_end,
        }
    }
}

impl fmt::Display for ConstTryFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "compile-time `?` failed in const context at {}..{}: ", self.span_start, self.span_end)?;
        match self.kind {
            ConstTryKind::ResultErr => write!(f, "Err({})", self.payload),
            ConstTryKind::OptionNone => f.write_str("Option::None"),
        }
    }
}

impl core::error::Error for ConstTryFailure {}

/// A const-context `?` whose failure must be diagnosed during evaluation, never lowered to a panic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstTryDischarge {
    pub expr_index: u32,
    pub is_option: bool,
    pub span_start: u32,
    pub span_end: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RequiresConstVal<'a> {
    Bool(bool),
    Int(i128),
    Uint(u128),
    Char(char),
    Str(&'a str),
    Bytes(&'a [u8]),
    Unit,
}

impl fmt::Display for RequiresConstVal<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool(v) => write!(f, "{v}"),
            Self::Int(v) => write!(f, "{v}"),
            Self::Uint(v) => write!(f, "{v}"),
            Self::Char(v) => write!(f, "{v:?}"),
            Self::Str(v) => write!(f, "{v:?}"),
            Self::Bytes(v) => write!(f, "{v:?}"),
            Self::Unit => f.write_str("()"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RequiresArgBinding<'a> {
    pub param_name: &'a str,
    pub value: RequiresConstVal<'a>,
}

struct ShownBindings<'a>(&'a [RequiresArgBinding<'a>]);

impl fmt::Display for ShownBindings<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, arg) in self.0.iter().enumerate() {
            if i != 0 {
                f.write_str(", ")?;
            }
            write!(f, "{} = {}", arg.param_name, arg.value)?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RequiresFailureWitness {
    predicate: TextHead<128>,
    args_witness: TextHead<192>,
    pub call_expr: u32,
    pub pred_expr: u32,
}

impl RequiresFailureWitness {
    pub fn from_parts(
        call_expr: u32,
        pred_expr: u32,
        pred_name: &str,
        args: &[RequiresArgBinding<'_>],
    ) -> Self {
        Self {
            predicate: TextHead::<128>::of(pred_name),
            args_witness: TextHead::<192>::shown(&ShownBindings(args)),
            call_expr,
            pred_expr,
        }
    }

    pub fn predicate_str(&self) -> &str {
        self.predicate.kept()
    }
    pub fn args_str(&self) -> &str {
        self.args_witness.kept()
    }
}

impl fmt::Display for RequiresFailureWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "compile-time requires(...) violated: predicate `{}` evaluated to false for ({})",
            self.predicate, self.args_witness
        )
    }
}

impl core::error::Error for RequiresFailureWitness {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RequiresEvalOutcome {
    /// The caller can omit the runtime check.
    DischargedTrue {
        proof_digest: [u8; 32],
    },
    FailedFalse(RequiresFailureWitness),
    /// A referenced argument is unknown. Retain the original proof obligation.
    RuntimeFallback,
}

pub trait RequiresConstEvaluator {
    fn eval_requires_predicate(
        &mut self,
        callee_key: u128,
        pred_expr: u32,
        pred_name: &str,
        call_expr: u32,
        args: &[RequiresArgBinding<'_>],
    ) -> RequiresEvalOutcome;
}

/// Identity of an evaluated predicate in parameter order. Computing it alone proves nothing.
pub fn compute_requires_proof_digest(
    callee_key: u128,
    pred_expr: u32,
    args: &[RequiresArgBinding<'_>],
) -> [u8; 32] {
    fn field(h: &mut Hasher, bytes: &[u8]) {
        h.update(&Cast::<usize, u64>::widen(bytes.len()).to_le_bytes()).update(bytes);
    }

    let mut h = Hasher::new("blaze-air requires predicate proof 1");
    h.update(&callee_key.to_le_bytes()).update(&pred_expr.to_le_bytes());
    h.update(&Cast::<usize, u64>::widen(args.len()).to_le_bytes());
    for arg in args {
        field(&mut h, arg.param_name.as_bytes());
        match arg.value {
            RequiresConstVal::Bool(v) => {
                h.update(&[0, u8::from(v)]);
            }
            RequiresConstVal::Int(v) => {
                h.update(&[1]).update(&v.to_le_bytes());
            }
            RequiresConstVal::Uint(v) => {
                h.update(&[2]).update(&v.to_le_bytes());
            }
            RequiresConstVal::Char(v) => {
                h.update(&[3]).update(&u32::from(v).to_le_bytes());
            }
            RequiresConstVal::Str(v) => {
                h.update(&[4]);
                field(&mut h, v.as_bytes());
            }
            RequiresConstVal::Bytes(v) => {
                h.update(&[5]);
                field(&mut h, v);
            }
            RequiresConstVal::Unit => {
                h.update(&[6]);
            }
        }
    }
    h.finish().0
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConstUsingCaps(u16);

impl ConstUsingCaps {
    pub const EMPTY: Self = Self(0);
    pub const ALLOC: Self = Self(1 << 0);
    pub const FS: Self = Self(1 << 1);
    pub const NET: Self = Self(1 << 2);
    pub const CLOCK: Self = Self(1 << 3);
    pub const ENV: Self = Self(1 << 4);
    pub const RAND: Self = Self(1 << 5);
    pub const OUT: Self = Self(1 << 6);
    pub const CX: Self = Self(1 << 7);
    pub const OTHER_HOST: Self = Self(1 << 8);
    /// Unknown bits also require authority until explicitly classified.
    pub const HOST_AUTHORITY_MASK: Self = Self(!Self::ALLOC.0);

    const NAMED: [(Self, &'static str); 8] = [
        (Self::ALLOC, "alloc"),
        (Self::FS, "fs"),
        (Self::NET, "net"),
        (Self::CLOCK, "clock"),
        (Self::ENV, "env"),
        (Self::RAND, "rand"),
        (Self::OUT, "out"),
        (Self::CX, "cx"),
    ];

    pub const fn bits(self) -> u16 {
        self.0
    }
    pub const fn from_bits(bits: u16) -> Self {
        Self(bits)
    }
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
    pub const fn contains(self, flag: Self) -> bool {
        self.0 & flag.0 == flag.0
    }
    pub const fn has_host_authority(self) -> bool {
        self.host_authority_caps().0 != 0
    }
    pub const fn is_consteval_compatible(self) -> bool {
        !self.has_host_authority()
    }
    pub const fn host_authority_caps(self) -> Self {
        Self(self.0 & Self::HOST_AUTHORITY_MASK.0)
    }

    pub fn from_cap_name(name: &str) -> Self {
        for (cap, spelling) in Self::NAMED {
            if spelling == name {
                return cap;
            }
        }
        Self::OTHER_HOST
    }
}

impl fmt::Display for ConstUsingCaps {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if *self == Self::EMPTY {
            return f.write_str("()");
        }
        let mut remaining = self.bits();
        let mut sep = "";
        for (cap, name) in Self::NAMED {
            if self.contains(cap) {
                write!(f, "{sep}{name}")?;
                sep = ", ";
                remaining &= !cap.bits();
            }
        }
        if remaining != 0 {
            write!(f, "{sep}host")?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstPurityVerdict {
    AllowedByConstFn,
    AllowedByPurity,
    RejectedLegacyNotConst,
    RejectedImpure { intrinsic_effect_bits: u16, host_caps: ConstUsingCaps },
}

impl ConstPurityVerdict {
    pub const fn is_allowed(self) -> bool {
        match self {
            Self::AllowedByConstFn | Self::AllowedByPurity => true,
            Self::RejectedLegacyNotConst | Self::RejectedImpure { .. } => false,
        }
    }
}

/// Explicit-effect editions use purity alone, even for a declared const fn.
pub const fn evaluate_const_call_purity(
    forces_explicit_effects: bool,
    is_const_fn: bool,
    intrinsic_effect_bits: u16,
    using_caps: ConstUsingCaps,
) -> ConstPurityVerdict {
    if !forces_explicit_effects {
        if is_const_fn {
            ConstPurityVerdict::AllowedByConstFn
        } else {
            ConstPurityVerdict::RejectedLegacyNotConst
        }
    } else if intrinsic_effect_bits == 0 && using_caps.is_consteval_compatible() {
        ConstPurityVerdict::AllowedByPurity
    } else {
        ConstPurityVerdict::RejectedImpure {
            intrinsic_effect_bits,
            host_caps: using_caps.host_authority_caps(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ConstPurityVerdict, ConstTryDischarge, ConstTryFailure, ConstTryKind, ConstTryPayload,
        ConstUsingCaps, RequiresArgBinding, RequiresConstEvaluator, RequiresConstVal, RequiresEvalOutcome,
        RequiresFailureWitness, compute_requires_proof_digest, evaluate_const_call_purity,
    };
    use blaze_own::{FixedString, TextHead};
    use core::fmt::{Display, Write};

    fn check_display(value: impl Display, expected: &str) {
        let actual = TextHead::<255>::shown(&value);
        assert!(!actual.is_cut());
        assert_eq!(actual.kept(), expected);
    }

    #[test]
    fn try_failures_preserve_site_and_payload() {
        let site = ConstTryDischarge { expr_index: 7, is_option: false, span_start: 10, span_end: 24 };
        let payload = ConstTryPayload::from_variant("InvalidPath", 42, None);
        let err = ConstTryFailure::result_err(site.expr_index, site.span_start, site.span_end, payload);
        assert_eq!(err.kind, ConstTryKind::ResultErr);
        assert_eq!(err.expr_index, 7);
        assert_eq!(err.payload.variant_name(), Some("InvalidPath"));
        assert!(matches!(err.payload, ConstTryPayload::Variant { tag: 42, .. }));
        check_display(err, "compile-time `?` failed in const context at 10..24: Err(InvalidPath)");
        let none = ConstTryFailure::option_none(8, 10, 24);
        assert_eq!(none.kind, ConstTryKind::OptionNone);
        assert_eq!(none.payload, ConstTryPayload::None);
        check_display(none, "compile-time `?` failed in const context at 10..24: Option::None");
        check_display(ConstTryPayload::from_variant("Offset", 1, Some(-2)), "Offset(-2)");
        check_display(ConstTryPayload::from_str_trunc("../bad"), r#""../bad""#);
        check_display(ConstTryPayload::Unit, "()");
        check_display(ConstTryPayload::Bool(false), "false");
        check_display(ConstTryPayload::Int(-1), "-1");
        check_display(ConstTryPayload::Uint(2), "2");
        check_display(ConstTryPayload::Char('x'), "'x'");
        check_display(ConstTryPayload::Opaque, "<opaque>");
    }

    #[test]
    fn payload_bounds_keep_whole_characters_and_validate_public_fields() -> core::fmt::Result {
        let mut text = FixedString::<100>::new();
        write!(text, "{:a<63}é{:b<30}🦀", "", "")?;
        let payload = ConstTryPayload::from_str_trunc(text.as_str());
        assert!(matches!(payload, ConstTryPayload::Str { len: 95, truncated: true, .. }));
        assert_eq!(payload.as_str(), text.as_str().get(..95));
        assert_eq!(payload.variant_name(), None);
        let variant = ConstTryPayload::from_variant(text.as_str(), 1, None);
        assert_eq!(variant.variant_name(), text.as_str().get(..63));
        assert_eq!(variant.as_str(), None);
        let bad = ConstTryPayload::Str { bytes: [255; 96], len: 1, truncated: false };
        assert_eq!(bad.as_str(), None);
        let long = ConstTryPayload::Str { bytes: [0; 96], len: 97, truncated: false };
        assert_eq!(long.as_str(), None);
        check_display(long, "<invalid string>");
        Ok(())
    }

    struct NonEmpty;

    impl RequiresConstEvaluator for NonEmpty {
        fn eval_requires_predicate(
            &mut self,
            callee_key: u128,
            pred_expr: u32,
            pred_name: &str,
            call_expr: u32,
            args: &[RequiresArgBinding<'_>],
        ) -> RequiresEvalOutcome {
            let [RequiresArgBinding { param_name: "path", value: RequiresConstVal::Str(path) }] = args else {
                return RequiresEvalOutcome::RuntimeFallback;
            };
            if path.is_empty() {
                RequiresEvalOutcome::FailedFalse(RequiresFailureWitness::from_parts(
                    call_expr, pred_expr, pred_name, args,
                ))
            } else {
                RequiresEvalOutcome::DischargedTrue {
                    proof_digest: compute_requires_proof_digest(callee_key, pred_expr, args),
                }
            }
        }
    }

    #[test]
    fn evaluator_distinguishes_unknown_false_and_true() {
        let evaluate =
            |args: &[RequiresArgBinding<'_>]| NonEmpty.eval_requires_predicate(1, 2, "nonempty", 3, args);
        assert_eq!(evaluate(&[]), RequiresEvalOutcome::RuntimeFallback);
        let empty = [RequiresArgBinding { param_name: "path", value: RequiresConstVal::Str("") }];
        assert_eq!(
            evaluate(&empty),
            RequiresEvalOutcome::FailedFalse(RequiresFailureWitness::from_parts(3, 2, "nonempty", &empty))
        );
        let known = [RequiresArgBinding { param_name: "path", value: RequiresConstVal::Str("a") }];
        assert_eq!(
            evaluate(&known),
            RequiresEvalOutcome::DischargedTrue { proof_digest: compute_requires_proof_digest(1, 2, &known) }
        );
    }

    #[test]
    fn witness_quotes_bindings_and_bounds_both_fields() -> core::fmt::Result {
        let args = [
            RequiresArgBinding { param_name: "path", value: RequiresConstVal::Str("../bad") },
            RequiresArgBinding { param_name: "n", value: RequiresConstVal::Int(-2) },
        ];
        let witness = RequiresFailureWitness::from_parts(8, 9, "valid(path)", &args);
        assert_eq!((witness.call_expr, witness.pred_expr), (8, 9));
        assert_eq!(witness.predicate_str(), "valid(path)");
        assert_eq!(witness.args_str(), r#"path = "../bad", n = -2"#);
        check_display(
            witness,
            r#"compile-time requires(...) violated: predicate `valid(path)` evaluated to false for (path = "../bad", n = -2)"#,
        );
        check_display(RequiresConstVal::Bytes(&[1, 255]), "[1, 255]");
        check_display(RequiresConstVal::Char('é'), "'é'");
        check_display(RequiresConstVal::Bool(true), "true");
        check_display(RequiresConstVal::Uint(4), "4");
        check_display(RequiresConstVal::Unit, "()");
        let mut long = FixedString::<210>::new();
        write!(long, "{:x<127}é{:x<60}é", "", "")?;
        let args = [RequiresArgBinding { param_name: long.as_str(), value: RequiresConstVal::Unit }];
        let cut = RequiresFailureWitness::from_parts(1, 2, long.as_str(), &args);
        assert_eq!(cut.predicate_str().len(), 127);
        assert_eq!(cut.args_str().len(), 192);
        assert!(cut.predicate.is_cut() && cut.args_witness.is_cut());
        Ok(())
    }

    #[test]
    fn digest_binds_identity_types_order_and_full_values() {
        let a = RequiresArgBinding { param_name: "a", value: RequiresConstVal::Int(1) };
        let b = RequiresArgBinding { param_name: "b", value: RequiresConstVal::Bool(true) };
        let digest = compute_requires_proof_digest(11, 2, &[a, b]);
        assert_eq!(digest, compute_requires_proof_digest(11, 2, &[a, b]));
        assert_ne!(digest, compute_requires_proof_digest(12, 2, &[a, b]));
        assert_ne!(digest, compute_requires_proof_digest(11, 3, &[a, b]));
        assert_ne!(digest, compute_requires_proof_digest(11, 2, &[b, a]));
        assert_ne!(
            digest,
            compute_requires_proof_digest(11, 2, &[RequiresArgBinding { param_name: "c", ..a }, b])
        );
        let one = |value| compute_requires_proof_digest(11, 2, &[RequiresArgBinding { value, ..a }]);
        assert_ne!(one(a.value), one(RequiresConstVal::Uint(1)));
        assert_ne!(one(RequiresConstVal::Str("x")), one(RequiresConstVal::Bytes(b"x")));
        assert_ne!(one(RequiresConstVal::Char('x')), one(RequiresConstVal::Str("x")));
        assert_ne!(one(RequiresConstVal::Unit), one(RequiresConstVal::Bytes(&[])));
        let bytes = [0; 256];
        let mut changed = bytes;
        if let Some(last) = changed.last_mut() {
            *last = 1;
        }
        let original = [RequiresArgBinding { value: RequiresConstVal::Bytes(&bytes), ..a }];
        let other = [RequiresArgBinding { value: RequiresConstVal::Bytes(&changed), ..a }];
        assert_eq!(
            RequiresFailureWitness::from_parts(1, 2, "p", &original),
            RequiresFailureWitness::from_parts(1, 2, "p", &other)
        );
        assert_ne!(
            compute_requires_proof_digest(11, 2, &original),
            compute_requires_proof_digest(11, 2, &other)
        );
    }

    #[test]
    fn capabilities_round_trip_and_unknown_authority_fails_closed() {
        let mut caps = ConstUsingCaps::EMPTY;
        check_display(caps, "()");
        for (bit, name) in
            ["alloc", "fs", "net", "clock", "env", "rand", "out", "cx", "custom"].into_iter().enumerate()
        {
            let cap = ConstUsingCaps::from_cap_name(name);
            assert_eq!(cap.bits(), 1u16 << bit);
            assert_eq!(cap.has_host_authority(), name != "alloc");
            caps = caps.union(cap);
            assert!(caps.contains(cap));
        }
        assert_eq!(caps, ConstUsingCaps::from_bits(511));
        assert!(!caps.host_authority_caps().contains(ConstUsingCaps::ALLOC));
        check_display(caps, "alloc, fs, net, clock, env, rand, out, cx, host");
        let unknown = ConstUsingCaps::from_bits(1 << 15);
        assert!(!unknown.is_consteval_compatible());
        check_display(unknown, "host");
    }

    #[test]
    fn explicit_effects_gate_even_declared_const_functions() {
        const PURE: ConstPurityVerdict = evaluate_const_call_purity(true, false, 0, ConstUsingCaps::ALLOC);
        assert!(PURE.is_allowed());
        for declared in [false, true] {
            for caps in [ConstUsingCaps::EMPTY, ConstUsingCaps::ALLOC] {
                assert_eq!(
                    evaluate_const_call_purity(true, declared, 0, caps),
                    ConstPurityVerdict::AllowedByPurity
                );
            }
            for (bits, host) in
                [(0, ConstUsingCaps::FS), (4, ConstUsingCaps::EMPTY), (7, ConstUsingCaps::NET)]
            {
                let verdict =
                    evaluate_const_call_purity(true, declared, bits, host.union(ConstUsingCaps::ALLOC));
                assert_eq!(
                    verdict,
                    ConstPurityVerdict::RejectedImpure { intrinsic_effect_bits: bits, host_caps: host }
                );
                assert!(!verdict.is_allowed());
            }
        }
    }

    #[test]
    fn legacy_gate_depends_only_on_const_fn() {
        for (bits, caps) in [(0, ConstUsingCaps::EMPTY), (1, ConstUsingCaps::FS)] {
            let allowed = evaluate_const_call_purity(false, true, bits, caps);
            let rejected = evaluate_const_call_purity(false, false, bits, caps);
            assert_eq!(allowed, ConstPurityVerdict::AllowedByConstFn);
            assert_eq!(rejected, ConstPurityVerdict::RejectedLegacyNotConst);
            assert!(allowed.is_allowed());
            assert!(!rejected.is_allowed());
        }
    }
}
