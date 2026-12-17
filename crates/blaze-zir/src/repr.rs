//! One repr token walk feeds both persisted syntax hints and checked layout arguments.
#![blaze::spelling_table = "repr arguments read directly from tokens"]

use crate::{ReprMetadata, repr_flags};
use core::fmt;

pub const MAX_REPR_ALIGN_SHIFT: u8 = 29;
pub const MAX_REPR_ALIGN: u32 = 1 << MAX_REPR_ALIGN_SHIFT;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReprInt {
    I8, I16, I32, I64, I128, Isize,
    U8, U16, U32, U64, U128, Usize,
}

impl ReprInt {
    pub const fn flag(self) -> u32 {
        match self {
            Self::I8 => repr_flags::I8,
            Self::I16 => repr_flags::I16,
            Self::I32 => repr_flags::I32,
            Self::I64 => repr_flags::I64,
            Self::I128 => repr_flags::I128,
            Self::Isize => repr_flags::ISIZE,
            Self::U8 => repr_flags::U8,
            Self::U16 => repr_flags::U16,
            Self::U32 => repr_flags::U32,
            Self::U64 => repr_flags::U64,
            Self::U128 => repr_flags::U128,
            Self::Usize => repr_flags::USIZE,
        }
    }

    pub fn from_ident(name: &str) -> Option<Self> {
        Some(match name {
            "i8" => Self::I8,
            "i16" => Self::I16,
            "i32" => Self::I32,
            "i64" => Self::I64,
            "i128" => Self::I128,
            "isize" => Self::Isize,
            "u8" => Self::U8,
            "u16" => Self::U16,
            "u32" => Self::U32,
            "u64" => Self::U64,
            "u128" => Self::U128,
            "usize" => Self::Usize,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WireRepr {
    Unversioned,
    /// The parser only accepts versions in 1..=65535.
    Versioned(u16),
}

impl WireRepr {
    const fn version(self) -> u16 {
        match self {
            Self::Unversioned => 1,
            Self::Versioned(v) => v,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReprArgError {
    MalformedList,
    EmptyArg,
    UnsupportedRepr,
    InvalidAlignment,
    AlignmentOutOfRange,
    InvalidWireVersion,
    ConflictingWireVersion { prev: u16, next: u16 },
    AlignAndPackedConflict,
    ConflictingInt { prev: ReprInt, next: ReprInt },
}

impl ReprArgError {
    pub const fn summary(self) -> &'static str {
        match self {
            Self::MalformedList => "malformed repr argument list",
            Self::EmptyArg => "empty repr argument",
            Self::UnsupportedRepr => "unsupported representation",
            Self::InvalidAlignment => "repr alignment or packing must be a positive power of two",
            Self::AlignmentOutOfRange => "repr alignment or packing exceeds 2^29",
            Self::InvalidWireVersion => "repr(wire) version must be vN with N in 1..=65535",
            Self::ConflictingWireVersion { .. } => "conflicting repr(wire) versions",
            Self::AlignAndPackedConflict => "repr(align) and repr(packed) cannot be combined",
            Self::ConflictingInt { .. } => "conflicting integer representations",
        }
    }
}

impl fmt::Display for ReprArgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.summary())
    }
}

/// Layout facts merged across an item's attributes. Strict merges commit only
/// on success. Diagnostic parses retain valid hints and report the first error.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CheckedReprArgs {
    flags: u32,
    align: Option<u32>,
    packed: Option<u32>,
    wire: Option<WireRepr>,
    int: Option<ReprInt>,
    first_error: Option<ReprArgError>,
}

impl CheckedReprArgs {
    pub const fn is_c(self) -> bool { self.flags & repr_flags::C != 0 }
    pub const fn is_rust(self) -> bool { self.flags & repr_flags::RUST != 0 }
    pub const fn is_transparent(self) -> bool { self.flags & repr_flags::TRANSPARENT != 0 }
    pub const fn is_simd(self) -> bool { self.flags & repr_flags::SIMD != 0 }
    pub const fn is_soa(self) -> bool { self.flags & repr_flags::SOA != 0 }
    pub const fn is_wire(self) -> bool { self.flags & repr_flags::WIRE != 0 }
    pub const fn has_other(self) -> bool { self.flags & repr_flags::OTHER != 0 }
    pub const fn first_error(self) -> Option<ReprArgError> { self.first_error }
    pub const fn int_repr(self) -> Option<ReprInt> { self.int }
    pub const fn wire(self) -> Option<WireRepr> { self.wire }
    pub const fn wire_version(self) -> Option<u16> {
        match self.wire {
            Some(form) => Some(form.version()),
            None => None,
        }
    }
    pub const fn align(self) -> Option<u32> { self.align }
    pub const fn packed(self) -> Option<u32> { self.packed }
    pub const fn align_shift(self) -> Option<u8> { shift(self.align) }
    pub const fn packed_shift(self) -> Option<u8> { shift(self.packed) }

    /// Project resolved layout facts, losing the wire version. Source lowering
    /// uses the original syntax instead, including unknown versioned forms.
    pub fn to_metadata(self) -> ReprMetadata {
        ReprMetadata {
            flags: self.flags,
            align: self.align.unwrap_or(0),
            packed: self.packed.unwrap_or(0),
        }
    }

    /// Accept either the parenthesized attribute payload or its contents.
    pub fn parse_str(args: &str) -> Result<Self, ReprArgError> {
        let mut out = Self::default();
        out.merge_str(args)?;
        Ok(out)
    }

    pub fn merge_str(&mut self, args: &str) -> Result<(), ReprArgError> {
        if u32::try_from(args.len()).is_err() {
            return Err(ReprArgError::MalformedList);
        }
        self.merge_tokens(words(args))
    }

    /// Validate the entire attribute before changing any previously merged facts.
    pub fn merge_tokens<'a>(&mut self, tokens: impl Iterator<Item = &'a str>) -> Result<(), ReprArgError> {
        let mut next = *self;
        next.collect_hints(tokens);
        if let Some(error) = next.first_error {
            return Err(error);
        }
        *self = next;
        Ok(())
    }

    pub fn parse_str_lossy(args: &str) -> Self {
        let mut out = Self::default();
        if u32::try_from(args.len()).is_err() {
            out.flags |= repr_flags::OTHER;
            out.first_error = Some(ReprArgError::MalformedList);
        } else {
            out.collect_hints(words(args));
        }
        out
    }

    /// Inspect non-trivia token spellings, retaining diagnostics as in `parse_str_lossy`.
    pub fn parse_tokens(tokens: &[&str]) -> Self {
        let mut out = Self::default();
        out.collect_hints(tokens.iter().copied());
        out
    }

    fn collect_hints<'a>(&mut self, tokens: impl Iterator<Item = &'a str>) {
        walk(tokens, |hint| {
            if let Err(error) = hint.and_then(|hint| self.apply(hint)) {
                self.flags |= repr_flags::OTHER;
                if self.first_error.is_none() {
                    self.first_error = Some(error);
                }
            }
        });
    }

    fn apply(&mut self, hint: Hint) -> Result<(), ReprArgError> {
        use ReprArgError::{
            AlignAndPackedConflict, AlignmentOutOfRange, ConflictingInt, ConflictingWireVersion,
        };
        match hint {
            Hint::Flag(flag) => self.flags |= flag,
            Hint::Int(next) => {
                if let Some(prev) = self.int {
                    if prev != next {
                        return Err(ConflictingInt { prev, next });
                    }
                }
                self.flags |= next.flag();
                self.int = Some(next);
            }
            Hint::Wire(form) => {
                let next = form.version();
                if let Some(prev) = self.wire_version() {
                    if prev != next {
                        return Err(ConflictingWireVersion { prev, next });
                    }
                }
                self.flags |= repr_flags::WIRE;
                if self.wire.is_none() || matches!(form, WireRepr::Versioned(_)) {
                    self.wire = Some(form);
                }
            }
            Hint::Align(n) | Hint::Packed(n) if n > MAX_REPR_ALIGN => {
                return Err(AlignmentOutOfRange);
            }
            Hint::Align(n) => {
                if self.packed.is_some() {
                    return Err(AlignAndPackedConflict);
                }
                self.align = Some(self.align.map_or(n, |prev| prev.max(n)));
            }
            Hint::Packed(n) => {
                if self.align.is_some() {
                    return Err(AlignAndPackedConflict);
                }
                self.packed = Some(self.packed.map_or(n, |prev| prev.min(n)));
            }
        }
        Ok(())
    }
}

/// Preserve the syntax record's original encoding. Both numeric slots store
/// the largest value, even beyond the semantic limit. A versioned wire
/// argument needs the original tokens to resolve it.
pub(crate) fn merge_zir_repr_tokens<'a>(repr: &mut ReprMetadata, tokens: impl Iterator<Item = &'a str>) {
    walk(tokens, |hint| match hint {
        Ok(Hint::Flag(flag)) => repr.flags |= flag,
        Ok(Hint::Int(int)) => repr.flags |= int.flag(),
        Ok(Hint::Wire(WireRepr::Unversioned)) => repr.flags |= repr_flags::WIRE,
        Ok(Hint::Wire(WireRepr::Versioned(_))) | Err(_) => repr.flags |= repr_flags::OTHER,
        Ok(Hint::Align(n)) => merge_number(&mut repr.align, &mut repr.flags, n),
        Ok(Hint::Packed(n)) => merge_number(&mut repr.packed, &mut repr.flags, n),
    });
}

fn merge_number(slot: &mut u32, flags: &mut u32, n: u32) {
    if *slot != 0 && *slot != n {
        *flags |= repr_flags::OTHER;
    }
    *slot = (*slot).max(n);
}

enum Hint {
    Flag(u32),
    Int(ReprInt),
    Wire(WireRepr),
    Align(u32),
    Packed(u32),
}

fn walk<'a>(tokens: impl Iterator<Item = &'a str>, mut visit: impl FnMut(Result<Hint, ReprArgError>)) {
    let mut tokens = tokens.peekable();
    let wrapped = tokens.peek().copied() == Some("(");
    if wrapped {
        let _ = tokens.next();
    }
    // A valid hint takes at most four tokens. Saturate at five, still
    // walking nested groups so commas in an unknown hint cannot leak facts.
    let mut arg = [""; 5];
    let parse = |arg: &[&str], len: usize| {
        argument(arg.get(..len).ok_or(ReprArgError::MalformedList)?)
    };
    let mut len = 0;
    // Match group kinds as well as depth. A mismatched close must not
    // expose a nested comma and turn an unknown hint's payload into facts.
    let mut closes = [0u8; 256];
    let mut depth = 0usize;
    let mut trailing_comma = false;
    while let Some(token) = tokens.next() {
        if depth == 0 {
            if token == "," {
                visit(parse(&arg, len));
                len = 0;
                trailing_comma = true;
                continue;
            }
            if token == ")" && wrapped {
                if !trailing_comma {
                    visit(parse(&arg, len));
                }
                if tokens.next().is_some() {
                    visit(Err(ReprArgError::MalformedList));
                }
                return;
            }
        }
        trailing_comma = false;
        let close = match token {
            "(" => Some(b')'),
            "[" => Some(b']'),
            "{" => Some(b'}'),
            _ => None,
        };
        if let Some(close) = close {
            let Some(slot) = closes.get_mut(depth) else {
                visit(Err(ReprArgError::MalformedList));
                return;
            };
            *slot = close;
            depth += 1;
        } else if matches!(token, ")" | "]" | "}") {
            let Some(parent) = depth.checked_sub(1) else {
                visit(Err(ReprArgError::MalformedList));
                return;
            };
            if closes.get(parent) != token.as_bytes().first() {
                visit(Err(ReprArgError::MalformedList));
                return;
            }
            depth = parent;
        }
        if let Some(slot) = arg.get_mut(len) {
            *slot = if len == 0 { strip_raw_ident(token) } else { token };
            len += 1;
        }
    }
    if wrapped || depth != 0 {
        visit(Err(ReprArgError::MalformedList));
    }
    // A missing outer ')' does not invalidate a complete final hint.
    if depth == 0 && !trailing_comma {
        visit(parse(&arg, len));
    }
}

fn argument(arg: &[&str]) -> Result<Hint, ReprArgError> {
    use ReprArgError::{EmptyArg, InvalidAlignment, InvalidWireVersion, UnsupportedRepr};
    match arg {
        [] => Err(EmptyArg),
        ["C"] => Ok(Hint::Flag(repr_flags::C)),
        ["Rust"] => Ok(Hint::Flag(repr_flags::RUST)),
        ["transparent"] => Ok(Hint::Flag(repr_flags::TRANSPARENT)),
        ["simd"] => Ok(Hint::Flag(repr_flags::SIMD)),
        ["soa"] => Ok(Hint::Flag(repr_flags::SOA)),
        ["packed"] => Ok(Hint::Packed(1)),
        [name @ ("align" | "packed"), "(", raw, ")"] => {
            let n = unsigned_digits(raw)?;
            if !n.is_power_of_two() {
                return Err(InvalidAlignment);
            }
            Ok(if *name == "align" { Hint::Align(n) } else { Hint::Packed(n) })
        }
        ["align" | "packed", ..] => Err(InvalidAlignment),
        ["wire"] => Ok(Hint::Wire(WireRepr::Unversioned)),
        ["wire", "(", raw, ")"] => {
            let version = wire_version(strip_raw_ident(raw)).ok_or(InvalidWireVersion)?;
            Ok(Hint::Wire(WireRepr::Versioned(version)))
        }
        ["wire", ..] => Err(InvalidWireVersion),
        [name] => ReprInt::from_ident(name).map(Hint::Int).ok_or(UnsupportedRepr),
        _ => Err(UnsupportedRepr),
    }
}

const fn shift(value: Option<u32>) -> Option<u8> {
    match value {
        Some(n) => {
            // A u32 has at most 32 trailing zeros.
            let [count, ..] = n.trailing_zeros().to_le_bytes();
            Some(count)
        }
        None => None,
    }
}

fn strip_raw_ident(text: &str) -> &str {
    match text.strip_prefix("r#") {
        Some(name) if !name.is_empty() && !name.starts_with('"') && !name.starts_with('#') => name,
        Some(_) | None => text,
    }
}

fn words(args: &str) -> impl Iterator<Item = &str> {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};

    // Token lengths are u32. Reject oversized lists before starting the lexer.
    let mut offset = 0usize;
    tokenize(args, FrontmatterAllowed::No, Cpu::BASELINE).filter_map(move |token| {
        let start = offset;
        let Ok(len) = usize::try_from(token.len) else { return Some("") };
        let Some(end) = offset.checked_add(len) else { return Some("") };
        offset = end;
        if matches!(token.kind, TokenKind::Whitespace | TokenKind::LineComment { doc_style: None }
            | TokenKind::BlockComment { doc_style: None, terminated: true })
        {
            None
        } else {
            Some(args.get(start..offset).unwrap_or(""))
        }
    })
}

fn wire_version(raw: &str) -> Option<u16> {
    let digits = raw.strip_prefix('v')?;
    if !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    match digits.parse::<u16>() {
        Ok(0) | Err(_) => None,
        Ok(version) => Some(version),
    }
}

fn unsigned_digits(raw: &str) -> Result<u32, ReprArgError> {
    use ReprArgError::{AlignmentOutOfRange, InvalidAlignment};

    let (radix, digits) = match raw.get(..2) {
        Some("0x") => (16, raw.get(2..).ok_or(InvalidAlignment)?),
        Some("0b") => (2, raw.get(2..).ok_or(InvalidAlignment)?),
        Some("0o") => (8, raw.get(2..).ok_or(InvalidAlignment)?),
        Some(_) | None => (10, raw),
    };
    if !raw.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        return Err(InvalidAlignment);
    }
    // Keep validating the spelling after overflow so a suffix is always
    // diagnosed as invalid, even when the preceding digits exceed u32.
    let mut value = Some(0u32);
    let mut any = false;
    for c in digits.chars().filter(|&c| c != '_') {
        let digit = c.to_digit(radix).ok_or(InvalidAlignment)?;
        value = value.and_then(|n| n.checked_mul(radix)?.checked_add(digit));
        any = true;
    }
    if !any {
        return Err(InvalidAlignment);
    }
    value.ok_or(AlignmentOutOfRange)
}

#[cfg(test)]
mod tests {
    use super::{
        CheckedReprArgs, MAX_REPR_ALIGN, ReprArgError, ReprInt, ReprMetadata, WireRepr, repr_flags,
        words,
    };
    use ReprArgError::{
        AlignAndPackedConflict, AlignmentOutOfRange, ConflictingInt, ConflictingWireVersion,
        EmptyArg, InvalidAlignment, InvalidWireVersion, MalformedList, UnsupportedRepr,
    };

    #[test]
    fn rendered_and_token_lists_agree_across_attributes() -> Result<(), ReprArgError> {
        let mut args = CheckedReprArgs::parse_str("(C , align ( 16 ))")?;
        args.merge_str("(wire ( v42 ), align ( 4 ), soa,)")?;
        let mut tokens = CheckedReprArgs::parse_tokens(&["(", "C", ",", "align", "(", "16", ")", ")"]);
        tokens.merge_tokens(["wire", "(", "v42", ")", ",", "align", "(", "4", ")", ",", "soa"].into_iter())?;
        assert_eq!(args, tokens);
        assert!(args.is_c() && args.is_soa() && args.is_wire());
        assert_eq!(args.wire_version(), Some(42));
        assert_eq!(args.align_shift(), Some(4));
        assert_eq!(args.packed_shift(), None);
        assert_eq!(args.to_metadata(), ReprMetadata {
            flags: repr_flags::C | repr_flags::SOA | repr_flags::WIRE,
            align: 16, packed: 0,
        });
        let packed = CheckedReprArgs::parse_str("Rust, packed")?;
        assert!(packed.is_rust());
        assert!(CheckedReprArgs::parse_str("(Rust)")?.is_rust());
        assert_eq!(CheckedReprArgs::parse_str("(rust)"), Err(UnsupportedRepr));
        assert_eq!(packed.packed_shift(), Some(0));
        assert_eq!(packed.align_shift(), None);
        Ok(())
    }

    #[test]
    fn raw_identifiers_agree_with_lowered_names() -> Result<(), ReprArgError> {
        let rendered = CheckedReprArgs::parse_str("(r#C, r#align(16), r#wire(r#v1))")?;
        let tokens = CheckedReprArgs::parse_tokens(&[
            "(", "r#C", ",", "r#align", "(", "16", ")", ",", "r#wire", "(", "r#v1", ")", ")",
        ]);
        assert_eq!(rendered, tokens);
        assert!(rendered.is_c());
        assert_eq!(rendered.align_shift(), Some(4));
        assert_eq!(rendered.wire_version(), Some(1));
        assert_eq!(CheckedReprArgs::parse_str("r#\"C\"#"), Err(UnsupportedRepr));
        assert_eq!(CheckedReprArgs::parse_tokens(&["r#\"C\"#"]).first_error(), Some(UnsupportedRepr));
        Ok(())
    }

    #[test]
    fn wire_requires_a_nonzero_decimal_version_or_no_payload() -> Result<(), ReprArgError> {
        let bare = CheckedReprArgs::parse_str("(soa, wire)")?;
        assert_eq!(bare.wire(), Some(WireRepr::Unversioned));
        assert_eq!(bare.wire_version(), Some(1));
        assert_eq!(bare.to_metadata().flags, repr_flags::SOA | repr_flags::WIRE);
        for (text, version) in [("(wire(v1))", 1), ("wire ( v42 )", 42), ("wire(v65535)", 65535)] {
            let args = CheckedReprArgs::parse_str(text)?;
            assert_eq!(args.wire(), Some(WireRepr::Versioned(version)));
            assert_eq!(args.wire_version(), Some(version));
            assert_eq!(args.to_metadata().flags, repr_flags::WIRE);
        }
        for bad in ["wire(v0)", "wire(1)", "wire(v)", "wire(v99999)", "wire(v-1)",
                    "wire(v65536)", "wire(v1_0)", "wire()", "wire(v1 extra)"] {
            assert_eq!(CheckedReprArgs::parse_str(bad), Err(InvalidWireVersion));
            assert_eq!(CheckedReprArgs::parse_str_lossy(bad).to_metadata().flags, repr_flags::OTHER);
        }
        for text in ["(wire)", "(wire(v1))", "(wire, wire(v1))", "(wire(v1), wire)"] {
            let mut args = CheckedReprArgs::parse_str(text)?;
            assert_eq!(args.wire_version(), Some(1));
            let original = args;
            assert_eq!(args.merge_str("(wire(v2))"), Err(ConflictingWireVersion { prev: 1, next: 2 }));
            assert_eq!(args, original);
        }
        for text in ["(wire, wire(v2))", "(wire(v1), wire(v2))"] {
            assert_eq!(CheckedReprArgs::parse_str(text), Err(ConflictingWireVersion { prev: 1, next: 2 }));
        }
        Ok(())
    }

    #[test]
    fn strongest_bound_in_either_order() -> Result<(), ReprArgError> {
        for (text, n) in [
            ("(align(536_870_912),)", MAX_REPR_ALIGN),
            ("(align(8), align(16))", 16),
            ("(align(16), align(8))", 16),
            ("(align(0b1_000), align(0o20))", 16),
            ("(align(0x_10))", 16),
            ("(align(0b_1000))", 8),
            ("(align(0o_20))", 16),
        ] {
            let args = CheckedReprArgs::parse_str(text)?;
            assert_eq!(args.align(), Some(n));
            assert_eq!(args.align_shift().map(u32::from), Some(n.trailing_zeros()));
        }
        for (text, n) in [
            ("(packed ( 4 ))", 4),
            ("(packed(0x2000_0000))", MAX_REPR_ALIGN),
            ("(packed(4), packed(2))", 2),
            ("(packed(2), packed(4))", 2),
            ("(packed(2), packed)", 1),
            ("(packed, packed(2))", 1),
        ] {
            let args = CheckedReprArgs::parse_str(text)?;
            assert_eq!(args.packed(), Some(n));
            assert_eq!(args.packed_shift().map(u32::from), Some(n.trailing_zeros()));
        }
        Ok(())
    }

    #[test]
    fn alignment_spelling_and_range() {
        for bad in ["align(1073741824)", "packed(1073741824)", "align(2147483648)",
                    "align(4294967296)", "packed(4294967296)", "align(99999999999999999)",
                    "(packed, packed(1073741824))"] {
            assert_eq!(CheckedReprArgs::parse_str(bad), Err(AlignmentOutOfRange));
        }
        for bad in ["align(0)", "packed(0)", "align(3)", "packed(3)", "align(-8)", "align(+8)",
                    "align(_8)", "packed(__2)", "align(' ')", "align(8foo)", "(packed(8u32))",
                    "align(16 32)", "packed(1,2)", "align(0b2)", "align()", "align(0x_)",
                    "align(99999999999999999foo)", "align(0xu32)", "align(0x10_usize)",
                    "align(1073741824u32)", "(align(8), align(0))"] {
            assert_eq!(CheckedReprArgs::parse_str(bad), Err(InvalidAlignment), "{bad}");
        }
    }

    #[test]
    fn strict_merges_are_atomic() -> Result<(), ReprArgError> {
        for (first, bad, error) in [
            ("(align(8))", "(C, packed)", AlignAndPackedConflict),
            ("(packed(2))", "(C, align(8))", AlignAndPackedConflict),
            ("(align(8))", "(C, align(3))", InvalidAlignment),
            ("(packed(2))", "(C, packed(1073741824))", AlignmentOutOfRange),
            ("(i32)", "(C, u32)", ConflictingInt { prev: ReprInt::I32, next: ReprInt::U32 }),
        ] {
            let mut args = CheckedReprArgs::parse_str(first)?;
            let original = args;
            assert_eq!(args.merge_str(bad), Err(error));
            assert_eq!(args, original);
            assert_eq!(args.merge_tokens(words(bad)), Err(error));
            assert_eq!(args, original);
        }
        for text in ["(align(8), packed(2))", "(packed, align(8))"] {
            assert_eq!(CheckedReprArgs::parse_str(text), Err(AlignAndPackedConflict));
        }
        Ok(())
    }

    #[test]
    fn retained_conflicts_and_unknown_groups() {
        let ints = CheckedReprArgs::parse_str_lossy("(i8,u16)");
        assert_eq!(ints.first_error(), Some(ConflictingInt { prev: ReprInt::I8, next: ReprInt::U16 }));
        assert_eq!(ints.int_repr(), Some(ReprInt::I8));
        assert_eq!(ints.to_metadata().flags, repr_flags::I8 | repr_flags::OTHER);

        let partial = CheckedReprArgs::parse_str_lossy(
            "(custom(C, align(64)), packed(3), align(4294967296), transparent, simd)");
        assert_eq!(partial.first_error(), Some(UnsupportedRepr));
        assert!(partial.is_transparent() && partial.is_simd());
        assert_eq!(partial.to_metadata(), ReprMetadata {
            flags: repr_flags::OTHER | repr_flags::TRANSPARENT | repr_flags::SIMD, align: 0, packed: 0,
        });
    }

    #[test]
    fn malformed_delimiters_and_empty_arguments_are_refused() {
        for text in ["(align(16)", "(C", "C)", "align(16", "(C) extra", "(C))"] {
            assert_eq!(CheckedReprArgs::parse_str(text), Err(MalformedList));
        }
        for text in ["", "()", "(,C)", "(C,,packed)"] {
            assert_eq!(CheckedReprArgs::parse_str(text), Err(EmptyArg));
        }
        let args = CheckedReprArgs::parse_str_lossy("(C,,wire(v1),packed)");
        assert!(args.is_c() && args.is_wire() && args.has_other());
        assert_eq!(args.packed_shift(), Some(0));
        let open = CheckedReprArgs::parse_str_lossy("(C,align(16)");
        assert_eq!(open.first_error(), Some(MalformedList));
        assert!(open.is_c());
        assert_eq!(open.align_shift(), Some(4));
    }
}
