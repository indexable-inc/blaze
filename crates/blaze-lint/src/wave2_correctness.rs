//! Correctness checks whose evidence is available in the shared token walk.

use super::Anchor;
use crate::engine::{K, NO_MATCH_POS};
use crate::wave1::{CheckSpec, Tokens, check_spec};
use blaze_hash::{FixedState, cap::Map};
use blaze_own::{Alloc, cap::Vec};
use crate::{LintError, Span, SyntaxFinding};

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(super) enum Check {
    AsyncYieldsAsync,
    OptionEnvUnwrap,
    UninitAssumedInit,
    MemReplaceWithUninit,
    NonOctalUnixPermissions,
    MistypedLiteralSuffixes,
    ModuloOne,
    UnitCmp,
    SuspiciousSplitn,
    IteratorStepByZero,
    IterSkipZero,
    PossibleMissingComma,
    MinMax,
    PanickingOverflowChecks,
    NonsensicalOpenOptions,
    VecResizeToZero,
    MutFromRef,
    MatchStrCaseMismatch,
    TransmutingNull,
    TransmuteNullToFn,
    WrongTransmute,
    InvisibleCharacters,
    EagerTransmute,
    UnitHash,
    InvalidRegex,
    DeriveOrd,
    DeriveHash,
    UnportableVariant,
    HashBorrow,
    ShadowDisplay,
    RecursiveFormat,
    SerdeVisitor,
    PrintInFormat,
}

const SPECS: [CheckSpec<Check>; 33] = [
    check_spec(Check::AsyncYieldsAsync, "clippy::async_yields_async", Anchor::Word("async")),
    check_spec(Check::OptionEnvUnwrap, "clippy::option_env_unwrap", Anchor::Word("option_env")),
    check_spec(
        Check::UninitAssumedInit,
        "clippy::uninit_assumed_init",
        Anchor::Word("MaybeUninit"),
    ),
    check_spec(
        Check::MemReplaceWithUninit,
        "clippy::mem_replace_with_uninit",
        Anchor::Word("replace"),
    ),
    check_spec(
        Check::NonOctalUnixPermissions,
        "clippy::non_octal_unix_permissions",
        Anchor::Word("from_mode"),
    ),
    check_spec(Check::MistypedLiteralSuffixes, "clippy::mistyped_literal_suffixes", Anchor::Int),
    check_spec(Check::ModuloOne, "clippy::modulo_one", Anchor::Punct(b'%')),
    check_spec(Check::UnitCmp, "clippy::unit_cmp", Anchor::Punct(b'=')),
    check_spec(Check::SuspiciousSplitn, "clippy::suspicious_splitn", Anchor::Word("splitn")),
    check_spec(Check::IteratorStepByZero, "clippy::iterator_step_by_zero", Anchor::Word("step_by")),
    check_spec(Check::IterSkipZero, "clippy::iter_skip_zero", Anchor::Word("skip")),
    check_spec(Check::PossibleMissingComma, "clippy::possible_missing_comma", Anchor::Punct(b'[')),
    check_spec(Check::MinMax, "clippy::min_max", Anchor::Word("min")),
    check_spec(
        Check::PanickingOverflowChecks,
        "clippy::panicking_overflow_checks",
        Anchor::Punct(b'<'),
    ),
    check_spec(
        Check::NonsensicalOpenOptions,
        "clippy::nonsensical_open_options",
        Anchor::Word("OpenOptions"),
    ),
    check_spec(Check::VecResizeToZero, "clippy::vec_resize_to_zero", Anchor::Word("resize")),
    check_spec(Check::MutFromRef, "clippy::mut_from_ref", Anchor::Word("unsafe")),
    check_spec(
        Check::MatchStrCaseMismatch,
        "clippy::match_str_case_mismatch",
        Anchor::Word("match"),
    ),
    check_spec(Check::TransmutingNull, "clippy::transmuting_null", Anchor::Word("transmute")),
    check_spec(Check::TransmuteNullToFn, "clippy::transmute_null_to_fn", Anchor::Word("transmute")),
    check_spec(Check::WrongTransmute, "clippy::wrong_transmute", Anchor::Word("transmute")),
    check_spec(Check::InvisibleCharacters, "clippy::invisible_characters", Anchor::Lit),
    check_spec(Check::EagerTransmute, "clippy::eager_transmute", Anchor::Word("transmute")),
    check_spec(Check::UnitHash, "clippy::unit_hash", Anchor::Word("hash")),
    check_spec(Check::InvalidRegex, "clippy::invalid_regex", Anchor::Word("Regex")),
    check_spec(Check::DeriveOrd, "clippy::derive_ord_xor_partial_ord", Anchor::Word("impl")),
    check_spec(Check::DeriveHash, "clippy::derived_hash_with_manual_eq", Anchor::Word("impl")),
    check_spec(
        Check::UnportableVariant,
        "clippy::enum_clike_unportable_variant",
        Anchor::Punct(b'='),
    ),
    check_spec(
        Check::HashBorrow,
        "clippy::impl_hash_borrow_with_str_and_bytes",
        Anchor::Word("impl"),
    ),
    check_spec(
        Check::ShadowDisplay,
        "clippy::inherent_to_string_shadow_display",
        Anchor::Word("impl"),
    ),
    check_spec(Check::RecursiveFormat, "clippy::recursive_format_impl", Anchor::Punct(b'!')),
    check_spec(Check::SerdeVisitor, "clippy::serde_api_misuse", Anchor::Word("impl")),
    check_spec(Check::PrintInFormat, "clippy::print_in_format_impl", Anchor::Punct(b'!')),
];

const _: () = {
    let mut i = 0;
    while i < SPECS.len() {
        let tag = core::intrinsics::discriminant_value(&SPECS[i].check);
        assert!(crate::sequences::byte_index(tag) == i);
        i += 1;
    }
};

const CHECK_LIST: [Check; SPECS.len()] = crate::wave1::spec_checks(&SPECS);
const ID_LIST: [blaze_lint_defs::LintId; SPECS.len()] = crate::wave1::spec_ids(&SPECS);
pub(super) const CHECKS: &[Check] = &CHECK_LIST;
pub(super) const IDS: &[blaze_lint_defs::LintId] = &ID_LIST;
pub(super) const MASKS: [u128; crate::wave1::OTHER_CLASS + 1] = crate::wave1::spec_masks(&SPECS);

pub(super) fn check(
    check: Check,
    v: Tokens<'_>,
    i: usize,
    in_use: bool,
    _function_end: Option<usize>,
) -> Option<Span> {
    if in_use {
        return None;
    }
    match check {
        Check::AsyncYieldsAsync => async_yields_async(v, i),
        Check::OptionEnvUnwrap => option_env_unwrap(v, i),
        Check::UninitAssumedInit => uninit_assumed_init(v, i),
        Check::MemReplaceWithUninit => mem_replace_with_uninit(v, i),
        Check::NonOctalUnixPermissions => non_octal_unix_permissions(v, i),
        Check::MistypedLiteralSuffixes => mistyped_literal_suffix(v, i),
        Check::ModuloOne => modulo_one(v, i),
        Check::UnitCmp => unit_cmp(v, i),
        Check::SuspiciousSplitn => suspicious_splitn(v, i),
        Check::IteratorStepByZero | Check::IterSkipZero => iterator_zero_argument(v, i),
        Check::PossibleMissingComma => possible_missing_comma(v, i),
        Check::MinMax => min_max(v, i),
        Check::PanickingOverflowChecks => panicking_overflow(v, i),
        Check::NonsensicalOpenOptions => nonsensical_open_options(v, i),
        Check::VecResizeToZero => vec_resize_to_zero(v, i),
        Check::MutFromRef => mut_from_ref(v, i),
        Check::MatchStrCaseMismatch => match_str_case_mismatch(v, i),
        Check::TransmutingNull => transmuting_null(v, i),
        Check::TransmuteNullToFn => transmute_null_to_fn(v, i),
        Check::WrongTransmute => wrong_transmute(v, i),
        Check::InvisibleCharacters => invisible_characters(v, i),
        Check::EagerTransmute => eager_transmute(v, i),
        Check::UnitHash => unit_hash(v, i),
        Check::InvalidRegex => invalid_regex(v, i),
        Check::DeriveOrd | Check::DeriveHash | Check::UnportableVariant
        | Check::HashBorrow | Check::ShadowDisplay | Check::RecursiveFormat
        | Check::SerdeVisitor | Check::PrintInFormat => None,
    }
}

const fn bit(check: Check) -> u128 {
    1 << core::intrinsics::discriminant_value(&check)
}

const TYPE_PAIRS: u128 =
    bit(Check::DeriveOrd) | bit(Check::DeriveHash) | bit(Check::HashBorrow) | bit(Check::ShadowDisplay);
const FORMAT_CHECKS: u128 = bit(Check::RecursiveFormat) | bit(Check::PrintInFormat);
const IMPL_BODIES: u128 = FORMAT_CHECKS | bit(Check::SerdeVisitor) | bit(Check::ShadowDisplay);
pub(super) const STATEFUL: u128 = TYPE_PAIRS | IMPL_BODIES | bit(Check::UnportableVariant);

const ORD: u16 = 1 << 0;
const PARTIAL_ORD: u16 = 1 << 1;
const HASH_DERIVE: u16 = 1 << 2;
const PARTIAL_EQ: u16 = 1 << 3;
const HASH_IMPL: u16 = 1 << 4;
const BORROW_STR: u16 = 1 << 5;
const BORROW_BYTES: u16 = 1 << 6;
const DISPLAY: u16 = 1 << 7;
const TO_STRING: u16 = 1 << 8;

#[derive(Default)]
struct PendingAttrs {
    next: usize,
    derive_end: usize,
    derives: u16,
    repr: Repr,
    conditional: bool,
}

#[derive(Clone, Copy, Default)]
enum Repr {
    #[default]
    Isize,
    Usize,
    Fixed,
}

struct TypeFacts {
    name: Span,
    seen: u16,
}

#[derive(Clone, Copy)]
enum ImplKind {
    Inherent,
    Display,
    Debug,
    Visitor,
}

struct ImplBody {
    open: usize,
    end: usize,
    kind: ImplKind,
    name: usize,
    parent: usize,
    fmt: Option<usize>,
    visit_str: bool,
    visit_string: Option<Span>,
}

/// Facts are built by the shared walk. A unit containing a hole supplies no
/// evidence about the item's hidden tokens or declarations.
pub(crate) struct State<'a> {
    active: u128,
    attrs: PendingAttrs,
    types: crate::LintOutput<'a, Map<(usize, u64), TypeFacts>>,
    enumeration: Option<(usize, usize, Repr)>,
    implementation: Option<ImplBody>,
}

impl<'a> State<'a> {
    pub(crate) fn new(active: u128, alloc: Alloc<'a>) -> Option<Self> {
        let active = active & STATEFUL;
        (active != 0).then(|| Self {
            active,
            attrs: PendingAttrs::default(),
            types: crate::LintOutput::keep(Map::with_hasher(FixedState), alloc),
            enumeration: None,
            implementation: None,
        })
    }

    fn runs(&self, check: Check) -> bool {
        self.active & bit(check) != 0
    }

    pub(crate) fn token(
        &mut self,
        v: Tokens<'_>,
        i: usize,
        parent: usize,
        out: &mut Vec<SyntaxFinding>,
    ) -> Result<(), LintError> using alloc: Alloc<'_> {
        let t = v.toks[i];
        if t.in_attr() {
            if self.active & TYPE_PAIRS != 0 && i < self.attrs.derive_end && t.k == K::Ident
                && matches!(v.prev(i), "(" | ",") && matches!(v.at(i + 1), "," | ")")
            {
                self.attrs.derives |= match v.at(i) {
                    "Ord" => ORD,
                    "Hash" => HASH_DERIVE,
                    _ => 0,
                };
            }
            return Ok(());
        }

        if let Some((open, end, repr)) = self.enumeration {
            if end == i {
                self.enumeration = None;
            } else if parent == open && t.k == K::P(b'=') {
                if let Some(range) = unportable_discriminant(v, i, repr) {
                    emit(out, Check::UnportableVariant, range)?;
                }
            }
        }

        if self.implementation.is_some() {
            self.impl_token(v, i, parent, out)?;
        }

        if i > self.attrs.next {
            self.attrs = PendingAttrs::default();
        }
        if t.k == K::P(b'#') && v.is(i + 1, "[") {
            self.attribute(v, i);
            return Ok(());
        }
        if t.k != K::Ident {
            return Ok(());
        }
        if v.is(i, "pub") {
            self.attrs.next = opens(v, i + 1, "(").map_or(i + 1, |end| end + 1);
        } else if matches!(v.at(i), "struct" | "enum" | "union") && v.word_trigger(i) {
            if self.runs(Check::UnportableVariant) && v.is(i, "enum") && v.ident(i + 1) {
                if let Some(end) = opens(v, i + 2, "{") {
                    self.enumeration = Some((i + 2, end, self.attrs.repr));
                }
            }
            if self.attrs.derives != 0 && !self.attrs.conditional && v.ident(i + 1) {
                self.record(v, parent, i + 1, self.attrs.derives, v.span(i, i + 1), out)?;
            }
        } else if v.is(i, "impl") && v.word_trigger(i) {
            self.impl_header(v, i, parent, out)?;
        }
        Ok(())
    }

    fn attribute(&mut self, v: Tokens<'_>, i: usize) {
        let Some(end) = v.close(i + 1) else { return };
        self.attrs.next = end + 1;
        if opens(v, i + 3, "(") != end.checked_sub(1) {
            return;
        }
        match v.at(i + 2) {
            "derive" => self.attrs.derive_end = end,
            "repr" if self.runs(Check::UnportableVariant) => {
                self.attrs.repr = match (v.at(i + 4), v.at(i + 5)) {
                    ("isize", ")") => Repr::Isize,
                    ("usize", ")") => Repr::Usize,
                    ("C", ")") => self.attrs.repr,
                    _ => Repr::Fixed,
                }
            }
            "cfg" | "cfg_attr" => self.attrs.conditional = true,
            _ => {}
        }
    }

    fn record(
        &mut self,
        v: Tokens<'_>,
        parent: usize,
        name: usize,
        bits: u16,
        range: Span,
        out: &mut Vec<SyntaxFinding>,
    ) -> Result<(), LintError> using alloc: Alloc<'_> {
        let spelling = v.at(name);
        let key = (parent, blaze_hash::fnv1a_64(spelling.as_bytes()));
        let facts = with alloc = self.types.allocator() {
            self.types.columns_mut().try_entry(key)?.or_insert(TypeFacts { name: v.span(name, name), seen: 0 })
        };
        if facts.name.of(v.text) != spelling {
            return Ok(());
        }
        let old = facts.seen;
        facts.seen |= bits;
        for (check, pair) in [
            (Check::DeriveOrd, ORD | PARTIAL_ORD),
            (Check::DeriveHash, HASH_DERIVE | PARTIAL_EQ),
            (Check::HashBorrow, BORROW_STR | BORROW_BYTES),
            (Check::ShadowDisplay, DISPLAY | TO_STRING),
        ] {
            if self.active & bit(check) != 0 && facts.seen & pair == pair && old & pair != pair {
                emit(out, check, range)?;
            }
        }
        Ok(())
    }

    fn impl_header(&mut self, v: Tokens<'_>, i: usize, parent: usize, out: &mut Vec<SyntaxFinding>) -> Result<(), LintError> using alloc: Alloc<'_> {
        if self.attrs.conditional {
            return Ok(());
        }
        let first = i + 1;
        let mut kind = None;
        let mut facts = 0;
        let name = if v.ident(first) && v.is(first + 1, "{") {
            kind = Some(ImplKind::Inherent);
            first
        } else {
            let Some((root, module, trait_at)) = impl_path(v, first) else { return Ok(()) };
            let name = match (root, module, v.at(trait_at)) {
                ("core" | "std", "cmp", "PartialOrd") if self.runs(Check::DeriveOrd) => {
                    facts = PARTIAL_ORD;
                    trait_at + 2
                }
                ("core" | "std", "cmp", "PartialEq") if self.runs(Check::DeriveHash) => {
                    facts = PARTIAL_EQ;
                    trait_at + 2
                }
                ("core" | "std", "borrow", "Borrow") if self.runs(Check::HashBorrow) => {
                    if v.is(trait_at + 1, "<") && v.is(trait_at + 2, "str") && v.is(trait_at + 3, ">") {
                        facts = BORROW_STR;
                        trait_at + 5
                    } else if v.is(trait_at + 1, "<") && v.is(trait_at + 2, "[")
                        && v.is(trait_at + 3, "u8") && v.is(trait_at + 4, "]") && v.is(trait_at + 5, ">")
                    {
                        facts = BORROW_BYTES;
                        trait_at + 7
                    } else {
                        return Ok(());
                    }
                }
                ("core" | "std", "fmt", "Display") => {
                    if self.runs(Check::ShadowDisplay) {
                        facts = DISPLAY;
                    }
                    kind = Some(ImplKind::Display);
                    trait_at + 2
                }
                ("core" | "std", "fmt", "Debug") => {
                    kind = Some(ImplKind::Debug);
                    trait_at + 2
                }
                ("serde", "de", "Visitor") if self.runs(Check::SerdeVisitor)
                    && v.is(trait_at + 1, "<") && v.is_kind(trait_at + 2, K::Life) && v.is(trait_at + 3, ">") =>
                {
                    kind = Some(ImplKind::Visitor);
                    trait_at + 5
                }
                _ => return Ok(()),
            };
            if v.prev(name) != "for" || !v.ident(name) {
                return Ok(());
            }
            name
        };
        let open = name + 1;
        let Some(end) = opens(v, open, "{") else { return Ok(()) };
        if facts != 0 {
            self.record(v, parent, name, facts, v.span(i, name), out)?;
        }
        if self.active & IMPL_BODIES != 0 && self.implementation.is_none() {
            self.implementation = kind.map(|kind| ImplBody {
                open, end, kind, name, parent, fmt: None, visit_str: false, visit_string: None,
            });
        }
        Ok(())
    }

    fn impl_token(&mut self, v: Tokens<'_>, i: usize, scope: usize, out: &mut Vec<SyntaxFinding>) -> Result<(), LintError> using alloc: Alloc<'_> {
        let Some(body) = &mut self.implementation else { return Ok(()) };
        if i == body.end {
            if !body.visit_str {
                if let Some(range) = body.visit_string {
                    emit(out, Check::SerdeVisitor, range)?;
                }
            }
            self.implementation = None;
            return Ok(());
        }
        if scope == body.open && v.is(i, "fn") {
            match body.kind {
                ImplKind::Visitor => match v.at(i + 1) {
                    "visit_str" => body.visit_str = true,
                    "visit_string" => body.visit_string = Some(v.span(i, i + 1)),
                    _ => {}
                }
                ImplKind::Display | ImplKind::Debug if v.is(i + 1, "fmt") => body.fmt = Some(i + 1),
                ImplKind::Inherent if self.active & bit(Check::ShadowDisplay) != 0 => {
                    if let Some(range) = inherent_to_string(v, i) {
                        let (parent, name) = (body.parent, body.name);
                        self.record(v, parent, name, TO_STRING, range, out)?;
                    }
                }
                ImplKind::Display | ImplKind::Debug | ImplKind::Inherent => {}
            }
        }
        if self.active & FORMAT_CHECKS != 0 && v.is(i, "!") {
            let Some(body) = &self.implementation else { return Ok(()) };
            if scope != body.open && body.fmt.is_some_and(|fmt| i > fmt) {
                format_macro(v, i, body.kind, self.active, out)?;
            }
        }
        Ok(())
    }
}

fn emit(out: &mut Vec<SyntaxFinding>, check: Check, range: Span) -> Result<(), LintError> using alloc: Alloc<'_> {
    let id = usize::from(core::intrinsics::discriminant_value(&check));
    out.try_push(SyntaxFinding { lint: IDS[id], range })?;
    Ok(())
}

#[test]
fn type_fact_and_finding_growth_report_refusal() {
    let empty = blaze_own::Inline::<0>::new();
    let storage = blaze_own::Erased::new(&empty);
    let toks = [crate::engine::Tok::new(0, 1, K::Ident, crate::sequences::NO_WORD, 0)];
    let v = Tokens { text: "T", toks: &toks, links: &[NO_MATCH_POS] };
    let range = v.span(0, 0);
    let Some(mut state) = State::new(TYPE_PAIRS, storage.handle()) else { panic!("type checks disabled") };
    with alloc = storage.handle() {
        let mut out = Vec::new();
        let fact = state.record(v, 0, 0, ORD, range, &mut out);
        let finding = emit(&mut out, Check::DeriveOrd, range);
        out.free();
        for result in [fact, finding] {
            assert!(matches!(result, Err(LintError::Refused(blaze_own::AllocFailure::Refused { .. }))));
        }
    }
}

fn impl_path<'t>(v: Tokens<'t>, first: usize) -> Option<(&'t str, &'t str, usize)> {
    let path = if v.is(first, "<") {
        if !v.is_kind(first + 1, K::Life) || !v.is(first + 2, ">") {
            return None;
        }
        first + 3
    } else {
        first
    };
    if !v.pair(path, ":", ":") || !v.pair(path + 3, ":", ":") || !v.pair(path + 6, ":", ":") {
        return None;
    }
    Some((v.at(path + 2), v.at(path + 5), path + 8))
}

fn inherent_to_string(v: Tokens<'_>, i: usize) -> Option<Span> {
    if matches!(v.prev(i), "unsafe" | "extern") || !v.is(i + 1, "to_string") || !v.is(i + 2, "(") {
        return None;
    }
    let receiver = i + 3 + usize::from(v.is(i + 3, "&"));
    let self_name = receiver + usize::from(v.is(receiver, "mut"));
    if !v.is(self_name, "self") || !v.is(self_name + 1, ")") || !v.pair(self_name + 2, "-", ">") {
        return None;
    }
    let ty = self_name + 4;
    let end = if v.pair(ty, ":", ":")
        && matches!(v.at(ty + 2), "std" | "alloc") && v.pair(ty + 3, ":", ":")
        && v.is(ty + 5, "string") && v.pair(ty + 6, ":", ":")
    {
        ty + 8
    } else {
        ty
    };
    (v.is(end, "String") && v.is(end + 1, "{")).then(|| v.span(i, end))
}

fn unportable_discriminant(v: Tokens<'_>, i: usize, repr: Repr) -> Option<Span> {
    let variant = i.checked_sub(1)?;
    if !v.ident(variant) || !matches!(v.prev(variant), "{" | "," | "]") {
        return None;
    }
    let negative = v.is(i + 1, "-");
    let value = i + 1 + usize::from(negative);
    if !matches!(v.at(value + 1), "," | "}") {
        return None;
    }
    let magnitude = small_uint(v, value)?;
    let portable = match repr {
        Repr::Isize if negative => magnitude <= 1u128 << 31,
        Repr::Isize => magnitude < (1u128 << 31),
        Repr::Usize if !negative => magnitude <= u128::from(u32::MAX),
        Repr::Usize | Repr::Fixed => true,
    };
    (!portable).then(|| v.span(variant, value))
}

fn format_macro(v: Tokens<'_>, i: usize, kind: ImplKind, active: u128, out: &mut Vec<SyntaxFinding>) -> Result<(), LintError> using alloc: Alloc<'_> {
    let Some(root) = i.checked_sub(6) else { return Ok(()) };
    if !standard_root(v, root + 2) || !v.pair(root + 3, ":", ":") {
        return Ok(());
    }
    let open = i + 1;
    let Some(end) = v.close(open) else { return Ok(()) };
    let name = v.prev(i);
    let printing = matches!(name, "print" | "println" | "eprint" | "eprintln");
    if printing && v.is(root + 2, "std") && active & bit(Check::PrintInFormat) != 0 {
        emit(out, Check::PrintInFormat, v.span(root, end))?;
    }
    if active & bit(Check::RecursiveFormat) == 0 {
        return Ok(());
    }
    let format = if matches!(name, "write" | "writeln") && v.ident(open + 1) && v.is(open + 2, ",") {
        open + 3
    } else if printing || matches!(name, "format" | "format_args") {
        open + 1
    } else {
        return Ok(());
    };
    let recursive = match kind {
        ImplKind::Display => ("\"{}\"", "\"{self}\""),
        ImplKind::Debug => ("\"{:?}\"", "\"{self:?}\""),
        ImplKind::Inherent | ImplKind::Visitor => return Ok(()),
    };
    if v.is(format, recursive.0) && v.is(format + 1, ",")
        && v.is(format + 2, "self") && end == format + 3
        || v.is(format, recursive.1) && end == format + 1
    {
        emit(out, Check::RecursiveFormat, v.span(root, end))?;
    }
    Ok(())
}

// Check the common grammar shared by the string and bytes constructors.
// Inline flags can change how delimiters and whitespace are interpreted.
fn invalid_regex(v: Tokens<'_>, i: usize) -> Option<Span> {
    let pattern_at = i + 5;
    let (pattern, raw) = regex_literal(v, i)?;
    let mut bytes = pattern.bytes().peekable();
    if matches!(bytes.peek(), Some(b'*' | b'+' | b'?')) {
        return Some(v.span(pattern_at, pattern_at));
    }
    let mut groups = 0usize;
    let mut classes = 0usize;
    let mut unmatched_close = false;
    let mut trailing_escape = false;
    while let Some(byte) = bytes.next() {
        match byte {
            b'\\' if !raw => return None,
            b'\\' => trailing_escape = bytes.next().is_none(),
            b'[' => {
                classes += 1;
                if bytes.peek() == Some(&b'^') {
                    bytes.next();
                }
                if bytes.peek() == Some(&b']') {
                    bytes.next();
                }
            }
            b']' if classes != 0 => classes -= 1,
            b'(' if classes == 0 => {
                if bytes.peek() == Some(&b'?') {
                    return None;
                }
                groups += 1;
            }
            b')' if classes == 0 => {
                unmatched_close |= groups == 0;
                groups = groups.saturating_sub(1);
            }
            _ => {}
        }
    }
    (groups != 0 || classes != 0 || unmatched_close || trailing_escape)
        .then(|| v.span(pattern_at, pattern_at))
}

fn regex_literal(v: Tokens<'_>, i: usize) -> Option<(&str, bool)> {
    let (colon, crate_name) = if i >= 6 && v.is(i - 3, "bytes") && v.pair(i - 5, ":", ":") {
        (i - 2, i - 6)
    } else {
        (i.checked_sub(2)?, i.checked_sub(3)?)
    };
    let start = crate_name.checked_sub(2)?;
    if !expr_boundary(v, start)
        || !v.pair(start, ":", ":")
        || !v.is(crate_name, "regex")
        || !v.pair(colon, ":", ":")
        || !v.pair(i + 1, ":", ":")
        || !v.is(i + 3, "new")
        || !v.is(i + 4, "(")
    {
        return None;
    }
    let end = v.close(i + 4)?;
    if !(end == i + 6 || (end == i + 7 && v.is(i + 6, ","))) {
        return None;
    }
    let literal = v.at(i + 5);
    if let Some(raw) = literal.strip_prefix('r') {
        let quote = raw.find('"')?;
        let hashes = &raw[..quote];
        if !hashes.bytes().all(|byte| byte == b'#') {
            return None;
        }
        let pattern = raw[quote + 1..].strip_suffix(hashes)?.strip_suffix('"')?;
        return Some((pattern, true));
    }
    Some((literal.strip_prefix('"')?.strip_suffix('"')?, false))
}

fn unit_hash(v: Tokens<'_>, i: usize) -> Option<Span> {
    let trait_name = i.checked_sub(3)?;
    let root = std_item(v, trait_name, "hash")?;
    if !v.is(trait_name, "Hash") || !v.pair(i - 2, ":", ":")
        || !v.is(i + 1, "(") || !v.is(i + 2, "&")
        || !v.pair(i + 3, "(", ")") || !v.is(i + 5, ",")
    {
        return None;
    }
    Some(v.span(root - 2, v.close(i + 1)?))
}

fn eager_transmute(v: Tokens<'_>, i: usize) -> Option<Span> {
    let root = std_item(v, i, "mem")?.checked_sub(2)?;
    let receiver = root.checked_sub(4)?;
    if !matches!(v.at(receiver), "false" | "true")
        || !expr_boundary(v, receiver)
        || !v.is(receiver + 1, ".")
        || !v.is(receiver + 2, "then_some")
        || !v.is(receiver + 3, "(")
    {
        return None;
    }
    let end = opens(v, i + 1, "(")?;
    let outer = v.close(receiver + 3)?;
    (outer == end + 1 || (outer == end + 2 && v.is(end + 1, ",")))
        .then(|| v.span(receiver, outer))
}

fn invisible_characters(v: Tokens<'_>, i: usize) -> Option<Span> {
    let text = v.at(i);
    if !(text.starts_with('"') || text.starts_with("r\"") || text.starts_with("r#")) {
        return None;
    }
    let offset = text.find(['\u{00ad}', '\u{200b}', '\u{2060}', '\u{feff}'])?;
    let mut span = v.span(i, i);
    span.start += crate::low_u32(offset);
    span.end = span.start + crate::low_u32(text[offset..].chars().next()?.len_utf8());
    Some(span)
}

fn expr_boundary(v: Tokens<'_>, i: usize) -> bool {
    matches!(v.prev(i), "" | "=" | "(" | "[" | "{" | ";" | "," | "return" | "if")
        || i.checked_sub(2).is_some_and(|arrow| v.pair(arrow, "=", ">"))
}

fn expr_end(v: Tokens<'_>, i: usize) -> bool {
    matches!(v.at(i), "" | ";" | "," | ")" | "]" | "}" | "{" | "&" | "|")
}

fn opens(v: Tokens<'_>, i: usize, delim: &str) -> Option<usize> {
    v.is(i, delim).then(|| v.close(i)).flatten()
}

fn open_of(v: Tokens<'_>, close: usize) -> Option<usize> {
    let open = *v.links.get(close)?;
    (open != NO_MATCH_POS && crate::index(open) < close).then_some(crate::index(open))
}

// An absolute ::core/::std prefix excludes paths through arbitrary local modules.
fn standard_root(v: Tokens<'_>, root: usize) -> bool {
    root >= 2 && matches!(v.at(root), "core" | "std")
        && v.pair(root - 2, ":", ":")
        && (expr_boundary(v, root - 2) || v.prev(root - 2) == "<" || v.prev(root - 2) == "as")
}

fn std_item(v: Tokens<'_>, item: usize, module: &str) -> Option<usize> {
    let root = item.checked_sub(6)?;
    (standard_root(v, root) && v.pair(root + 1, ":", ":")
        && v.is(root + 3, module) && v.pair(root + 4, ":", ":")).then_some(root)
}

fn method_end(v: Tokens<'_>, dot: usize, method: &str) -> Option<usize> {
    if !v.is(dot, ".") || !v.is(dot + 1, method) {
        return None;
    }
    opens(v, dot + 2, "(")
}

fn async_open(v: Tokens<'_>, at: usize) -> Option<usize> {
    if !v.is(at, "async") {
        return None;
    }
    let open = at + 1 + usize::from(v.is(at + 1, "move"));
    v.is(open, "{").then_some(open)
}

fn async_yields_async(v: Tokens<'_>, i: usize) -> Option<Span> {
    let outer = async_open(v, i)?;
    let inner = async_open(v, outer + 1)?;
    let end = v.close(inner)?;
    (v.close(outer)? == end + 1).then(|| v.span(outer + 1, end))
}

fn option_env_unwrap(v: Tokens<'_>, i: usize) -> Option<Span> {
    let root = i.checked_sub(3)?;
    if !standard_root(v, root) || !v.pair(i - 2, ":", ":") || !v.is(i + 1, "!") {
        return None;
    }
    if !matches!(v.at(i + 2), "(" | "[" | "{") {
        return None;
    }
    let end = v.close(i + 2)?;
    let call = method_end(v, end + 1, "unwrap")
        .or_else(|| method_end(v, end + 1, "expect"))?;
    Some(v.span(root - 2, call))
}

fn primitive_integer(name: &str) -> bool {
    matches!(name, "u8" | "u16" | "u32" | "u64" | "u128" | "usize"
        | "i8" | "i16" | "i32" | "i64" | "i128" | "isize")
}

fn uninit_assumed_init(v: Tokens<'_>, i: usize) -> Option<Span> {
    let root = std_item(v, i, "mem")?;
    if !v.pair(i + 1, ":", ":") || !v.is(i + 3, "<") {
        return None;
    }
    // References require initialization regardless of the pointee. For a named
    // primitive require a fully qualified path to exclude shadowing.
    let ty = if v.is(i + 4, "&") {
        let after_lifetime = i + 5 + usize::from(v.is_kind(i + 5, K::Life));
        let pointee = after_lifetime + usize::from(v.is(after_lifetime, "mut"));
        if !v.ident(pointee) {
            return None;
        }
        pointee
    } else {
        let primitive = i + 12;
        if std_item(v, primitive, "primitive")? != i + 6
            || !(primitive_integer(v.at(primitive)) || matches!(v.at(primitive), "bool" | "char" | "f32" | "f64"))
        {
            return None;
        }
        primitive
    };
    let close = ty + 1 + usize::from(v.is(ty + 1, ","));
    if !v.is(close, ">") || !v.pair(close + 1, ":", ":")
        || !v.is(close + 3, "uninit") || !v.is(close + 4, "(") || !v.is(close + 5, ")")
    {
        return None;
    }
    let method = v.at(close + 7);
    if !matches!(method, "assume_init" | "assume_init_read" | "assume_init_ref" | "assume_init_mut") {
        return None;
    }
    let end = method_end(v, close + 6, method)?;
    Some(v.span(root - 2, end))
}

fn mem_replace_with_uninit(v: Tokens<'_>, i: usize) -> Option<Span> {
    let root = std_item(v, i, "mem")?;
    let end = opens(v, i + 1, "(")?;
    // Restrict the destination to a one-token binding or `&mut binding`.
    let dest = if v.is(i + 2, "&") && v.is(i + 3, "mut") { i + 4 } else { i + 2 };
    if !v.ident(dest) || !v.is(dest + 1, ",") {
        return None;
    }
    let uninit = dest + 10;
    if std_item(v, uninit, "mem")? != dest + 4
        || !v.is(uninit, "uninitialized") || !v.is(uninit + 1, "(") || !v.is(uninit + 2, ")")
        || !(end == uninit + 3 || (v.is(uninit + 3, ",") && end == uninit + 4))
    {
        return None;
    }
    Some(v.span(root - 2, end))
}

fn non_octal_unix_permissions(v: Tokens<'_>, i: usize) -> Option<Span> {
    // The trait admits user implementations, so identify the standard Self
    // type as well as the trait before classifying its numeric argument.
    let root = i.checked_sub(16)?;
    let permissions = root.checked_sub(4)?;
    let type_root = std_item(v, permissions, "fs")?;
    if !v.is(type_root.checked_sub(3)?, "<") || !v.is(type_root, "std")
        || !v.is(permissions, "Permissions") || !v.is(permissions + 1, "as")
        || !standard_root(v, root) || !v.is(root, "std")
        || !v.pair(root + 1, ":", ":") || !v.is(root + 3, "os")
        || !v.pair(root + 4, ":", ":") || !v.is(root + 6, "unix")
        || !v.pair(root + 7, ":", ":") || !v.is(root + 9, "fs")
    {
        return None;
    }
    let item = root + 12;
    if !v.pair(root + 10, ":", ":") || !v.is(item, "PermissionsExt") || !v.is(item + 1, ">")
        || !v.pair(item + 2, ":", ":")
    {
        return None;
    }
    let arg = i + 2;
    let text = v.at(arg);
    if !v.is(i + 1, "(") || !v.is_kind(arg, K::Int)
        || text.starts_with("0o") || text.starts_with("0b")
        || !(v.is(arg + 1, ")") || (v.is(arg + 1, ",") && v.is(arg + 2, ")")))
    {
        return None;
    }
    Some(v.span(arg, arg))
}

fn mistyped_literal_suffix(v: Tokens<'_>, i: usize) -> Option<Span> {
    let text = v.at(i);
    // The omitted type letter is ambiguous only when the prefix fits that type.
    // Compare fixed-width decimal prefixes. Longer or non-decimal forms require literal decoding.
    let (prefix, max) = if let Some(prefix) = text.strip_suffix("_8") {
        (prefix, "255")
    } else if let Some(prefix) = text.strip_suffix("_16") {
        (prefix, "65535")
    } else if let Some(prefix) = text.strip_suffix("_32") {
        (prefix, "4294967295")
    } else {
        (text.strip_suffix("_64")?, "18446744073709551615")
    };
    if prefix.len() > max.len() || !prefix.bytes().all(|b| b.is_ascii_digit())
        || (prefix.len() == max.len() && prefix > max)
    {
        return None;
    }
    Some(v.span(i, i))
}

fn modulo_one(v: Tokens<'_>, i: usize) -> Option<Span> {
    let lhs = i.checked_sub(1)?;
    let neg = usize::from(v.is(i + 1, "-"));
    let rhs = i + 1 + neg;
    (v.is_kind(lhs, K::Int) && expr_boundary(v, lhs) && v.is_kind(rhs, K::Int)
        && v.is(rhs, "1") && expr_end(v, rhs + 1)).then(|| v.span(lhs, rhs))
}

fn unit_cmp(v: Tokens<'_>, i: usize) -> Option<Span> {
    let lhs = i.checked_sub(2)?;
    (expr_boundary(v, lhs) && v.is(lhs, "(") && v.is(lhs + 1, ")")
        && v.pair(i, "=", "=") && v.is(i + 2, "(") && v.is(i + 3, ")")
        && expr_end(v, i + 4)).then(|| v.span(lhs, i + 3))
}

fn suspicious_splitn(v: Tokens<'_>, i: usize) -> Option<Span> {
    let recv = i.checked_sub(2)?;
    let first = v.at(recv).as_bytes().get(..2)?;
    // A nonempty cooked string literal fixes the inherent method's receiver type.
    if !v.is_kind(recv, K::Lit) || !matches!(first, [b'"', c] if !matches!(c, b'"' | b'\\')) {
        return None;
    }
    let end = method_end(v, i - 1, "splitn")?;
    (matches!(v.at(i + 2), "0" | "1") && v.is(i + 3, ",") && end > i + 4)
        .then(|| v.span(recv, end))
}

fn iterator_zero_argument(v: Tokens<'_>, i: usize) -> Option<Span> {
    let iter = i.checked_sub(3)?;
    let root = std_item(v, iter, "iter")?;
    if !v.is(iter, "Iterator") || !v.pair(iter + 1, ":", ":") {
        return None;
    }
    let arg = i + 2;
    let end = opens(v, i + 1, "(")?;
    let comma = if v.ident(arg) { arg + 1 } else { v.close(arg)? + 1 };
    if v.is(comma, ",") && v.is(comma + 1, "0")
        && (end == comma + 2 || (v.is(comma + 2, ",") && end == comma + 3))
    {
        return Some(v.span(root - 2, end));
    }
    None
}

fn possible_missing_comma(v: Tokens<'_>, i: usize) -> Option<Span> {
    if !expr_boundary(v, i) || !v.is_kind(i + 1, K::Int)
        || !matches!(v.at(i + 2), "-" | "*" | "&") || !v.is_kind(i + 3, K::Int)
        || !matches!(v.at(i + 4), "]" | ",")
    {
        return None;
    }
    let opening_gap = v.text.get(crate::index(v.toks[i].end)..crate::index(v.toks[i + 1].start))?;
    let binary_gap = v.text.get(crate::index(v.toks[i + 1].end)..crate::index(v.toks[i + 2].start))?;
    // Equal short, newline-prefixed indent gaps prove the operator appears at
    // the same column as the preceding element.
    (opening_gap.len() <= 17 && opening_gap.starts_with('\n')
        && opening_gap == binary_gap).then(|| v.span(i + 2, i + 2))
}

fn min_max(v: Tokens<'_>, i: usize) -> Option<Span> {
    let root = std_item(v, i, "cmp")?;
    let end = opens(v, i + 1, "(")?;
    let inner_root = i + 6;
    let inner_max = inner_root + 6;
    if !v.is_kind(i + 2, K::Int) || !v.is(i + 3, ",")
        || std_item(v, inner_max, "cmp")? != inner_root || !v.is(inner_max, "max")
    {
        return None;
    }
    let inner_end = opens(v, inner_max + 1, "(")?;
    if !v.is_kind(inner_max + 2, K::Int) || !v.is(inner_max + 3, ",")
        || !v.atom(inner_max + 4) || inner_end != inner_max + 5 || end != inner_end + 1
        || small_uint(v, i + 2)? > small_uint(v, inner_max + 2)?
    {
        return None;
    }
    Some(v.span(root - 2, end))
}

fn small_uint(v: Tokens<'_>, at: usize) -> Option<u128> {
    // At most the digits of a u128, including common radix and type suffixes.
    (v.at(at).len() <= 44).then(|| v.uint(at)).flatten()
}

fn unsigned_suffix(text: &str) -> Option<&str> {
    // Longest possible primitive suffix is u128 or usize.
    ["u8", "u16", "u32", "u64", "u128", "usize"].into_iter()
        .find(|&suffix| text.ends_with(suffix))
}

fn panicking_overflow(v: Tokens<'_>, i: usize) -> Option<Span> {
    let lhs = i.checked_sub(3)?;
    let rhs = i + 1;
    if !expr_boundary(v, lhs) || !v.is_kind(lhs, K::Int) || !v.is(lhs + 1, "+")
        || !v.is_kind(lhs + 2, K::Int) || !v.is_kind(rhs, K::Int) || !expr_end(v, rhs + 1)
    {
        return None;
    }
    let lhs_text = v.at(lhs);
    let other = v.at(lhs + 2);
    let rhs_text = v.at(rhs);
    let suffix = unsigned_suffix(rhs_text)?;
    (rhs_text.len() <= 44 && unsigned_suffix(lhs_text) == Some(suffix) && unsigned_suffix(other) == Some(suffix)
        && (lhs_text == rhs_text || other == rhs_text)).then(|| v.span(lhs, rhs))
}

fn nonsensical_open_options(v: Tokens<'_>, i: usize) -> Option<Span> {
    let root = std_item(v, i, "fs")?;
    if !v.is(root, "std") || !v.pair(i + 1, ":", ":") || !v.is(i + 3, "new")
        || !v.is(i + 4, "(") || !v.is(i + 5, ")")
    {
        return None;
    }
    let first = v.at(i + 7);
    let second = v.at(i + 12);
    if !matches!(first, "append" | "create" | "create_new" | "read" | "truncate" | "write")
        || method_end(v, i + 6, first)? != i + 10
        || method_end(v, i + 11, second)? != i + 15
    {
        return None;
    }
    let conflicting = matches!((first, second), ("append", "truncate") | ("truncate", "append"))
        && v.is(i + 9, "true") && v.is(i + 14, "true");
    let end = method_end(v, i + 16, "open")?;
    (first == second || conflicting).then(|| v.span(root - 2, end))
}

fn vec_resize_to_zero(v: Tokens<'_>, i: usize) -> Option<Span> {
    let ctor_close = i.checked_sub(2)?;
    let ctor_open = open_of(v, ctor_close)?;
    let vec = ctor_open.checked_sub(4)?;
    let root = std_item(v, vec, "vec")?;
    if !v.is(ctor_open, "(") || !v.is(ctor_close, ")")
        || !v.is(vec, "Vec") || !v.pair(vec + 1, ":", ":")
        || !matches!(v.at(vec + 3), "new" | "with_capacity")
    {
        return None;
    }
    let end = method_end(v, i - 1, "resize")?;
    (v.is(i + 2, "0") && v.is(i + 3, ",") && v.is_kind(i + 4, K::Int)
        && end == i + 5).then(|| v.span(root - 2, end))
}

fn mut_from_ref(v: Tokens<'_>, i: usize) -> Option<Span> {
    // One elided input lifetime fixes the elided output lifetime. A mutable
    // parameter or an explicit output lifetime needs the type-level check.
    let param = i + 4;
    if !v.is(i + 1, "fn") || !v.ident(i + 2) || !v.is(i + 3, "(") || !v.ident(param)
        || !v.is(param + 1, ":") || !v.is(param + 2, "&") || !v.ident(param + 3)
        || !v.is(param + 4, ")") || !v.pair(param + 5, "-", ">")
        || !v.is(param + 7, "&") || !v.is(param + 8, "mut") || !v.ident(param + 9)
        || !matches!(v.at(param + 10), "{" | ";")
    {
        return None;
    }
    Some(v.span(param + 7, param + 9))
}

fn match_str_case_mismatch(v: Tokens<'_>, i: usize) -> Option<Span> {
    // The literal and the two zero-argument calls occupy exactly nine tokens.
    let operator = v.match_operator(i);
    let recv = match operator {
        Some(op) => op.checked_sub(9)?,
        None => i + 1,
    };
    let first = recv + 1;
    let method = v.at(first + 1);
    if !v.is_kind(recv, K::Lit) || !v.at(recv).starts_with('"')
        || !matches!(method, "to_ascii_lowercase" | "to_lowercase" | "to_ascii_uppercase" | "to_uppercase")
        || method_end(v, first, method)? != first + 3
    {
        return None;
    }
    let end = method_end(v, first + 4, "as_str")?;
    let open = if operator.is_some() { i + 1 } else { end + 1 };
    let pat = open + 1;
    if end != first + 7 || !v.is(open, "{")
        || !v.is_kind(pat, K::Lit) || !v.at(pat).starts_with('"') || !v.pair(pat + 1, "=", ">")
    {
        return None;
    }
    // The leading unescaped ASCII byte is enough to prove a mismatch.
    let c = *v.at(pat).as_bytes().get(1)?;
    let mismatch = match method {
        "to_ascii_lowercase" | "to_lowercase" => c.is_ascii_uppercase(),
        _ => c.is_ascii_lowercase(),
    };
    mismatch.then(|| v.span(pat, pat))
}

fn transmuting_null(v: Tokens<'_>, i: usize) -> Option<Span> {
    let root = std_item(v, i, "mem")?;
    // In this form the source and destination types are both explicit.
    let op = i + 11;
    if !v.pair(i + 1, ":", ":") || !v.is(i + 3, "<") || !v.is(i + 4, "*")
        || !v.is(i + 5, "const") || !v.ident(i + 6) || !v.is(i + 7, ",")
        || !v.is(i + 8, "&") || !v.ident(i + 9) || !v.is(i + 10, ">")
        || !v.is(op, "(")
    {
        return None;
    }
    let null = op + 9;
    let end = op + 12;
    if std_item(v, null, "ptr")? == op + 3 && v.is(null, "null")
        && v.is(null + 1, "(") && v.is(null + 2, ")") && v.is(end, ")")
    {
        return Some(v.span(root - 2, end));
    }
    None
}

fn wrong_transmute(v: Tokens<'_>, i: usize) -> Option<Span> {
    let root = std_item(v, i, "mem")?.checked_sub(2)?;
    let source = i + 12;
    if !v.pair(i + 1, ":", ":") || !v.is(i + 3, "<")
        || std_item(v, source, "primitive")? != i + 6
        || !matches!(v.at(source), "f32" | "f64" | "char")
        || !v.is(source + 1, ",")
    {
        return None;
    }
    let destination = source + 2;
    let pointee = match v.at(destination) {
        "*" if matches!(v.at(destination + 1), "const" | "mut") => destination + 2,
        "&" => destination + 1 + usize::from(v.is(destination + 1, "mut")),
        _ => return None,
    };
    // The token pass can prove the destination's shape for a simple pointee.
    if !v.ident(pointee) || !v.is(pointee + 1, ">") {
        return None;
    }
    Some(v.span(root, opens(v, pointee + 2, "(")?))
}

fn transmute_null_to_fn(v: Tokens<'_>, i: usize) -> Option<Span> {
    let root = std_item(v, i, "mem")?;
    let arg = i + 11;
    if v.pair(i + 1, ":", ":") && v.is(i + 3, "<") && v.is(i + 4, "usize")
        && v.is(i + 5, ",") && v.is(i + 6, "fn") && v.is(i + 7, "(") && v.is(i + 8, ")")
        && v.is(i + 9, ">") && v.is(i + 10, "(") && matches!(v.at(arg), "0" | "0usize" | "0_usize")
        && v.is(arg + 1, ")")
    {
        return Some(v.span(root - 2, arg + 1));
    }
    None
}
