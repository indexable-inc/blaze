//! The words the seam (crate::seam) and the front end (crate::front2) share: where an item is
//! ([`At`]), what a fn item is ([`FnKind`]), the fn lang items the back half calls
//! ([`FnLang`]), a body's literal texts ([`LitTexts`]), bstd's hosted entry's symbol
//! ([`HOSTED_START`]), and the readers of literal and attribute text both use ([`int_value`],
//! [`string_bytes`], [`repr_parts`], [`unquote`], [`detail_name`]).

extern crate alloc;

use self::alloc::{alloc::Global, string::String, vec::Vec};

use blaze_build::layout::{IntRepr, ReprAttrs};
use blaze_own::Alloc;
use blaze_surface::ItemDetail;
use blaze_typeck as tc;

/// A lang item that is a fn the backend calls, never one the checker asks for: blaze-typeck's
/// [`blaze_typeck::LangItem`] names traits only.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FnLang {
    /// `#[lang = "panic_bounds_check"]`: what an index past an array's end calls.
    PanicBoundsCheck,
    /// `#[lang = "drop_in_place"]`: what a drop calls; its instances are built as drop glue.
    DropInPlace,
    /// `#[lang = "panic_const_*"]`: what a failed arithmetic check calls (blaze-build
    /// walk/arith_checks.rs).
    PanicConst(blaze_build::PanicConst),
    /// `#[lang = "eh_personality"]`: the personality routine every unwind entry's CIE names
    /// (std/src/sys/personality/gcc.rs `rust_eh_personality`); reached by no call, called by
    /// the system's unwinder (crate::personality).
    EhPersonality,
    /// `#[lang = "panic_cannot_unwind"]`: what a nounwind body's terminate block calls when a
    /// panic reaches it (core/src/panicking.rs; blaze-build walk/nounwind.rs).
    PanicCannotUnwind,
}

/// The symbol of bstd's hosted entry, `extern "C" fn(*const HostTable) -> i32`
/// (crates/blaze-std/src/wire.rs): a program exporting it is started by the host.
pub const HOSTED_START: &str = "bstd_hosted_start";

/// Where an item is: its file and its first byte there. A refusal's range is relative to it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct At {
    pub file: u32,
    pub place: u32,
}

/// The value of an integer, byte or char literal's text (`0x2a`, `42u8`, `b'*'`, `'*'`), sign
/// dropped; `None` for what is no such literal.
pub fn int_value(text: &str) -> Option<u128> {
    let text = text.trim().trim_start_matches('-').trim();
    if let Some(quoted) = text.strip_prefix("b'") {
        let inner = quoted.strip_suffix('\'')?;
        return parser::unescape::unescape_byte(inner).ok().map(u128::from);
    }
    if let Some(quoted) = text.strip_prefix('\'') {
        let inner = quoted.strip_suffix('\'')?;
        return parser::unescape::unescape_char(inner).ok().map(|c| u128::from(u32::from(c)));
    }
    unsigned_digits(integer_suffix(text).map_or(text, |(digits, _)| digits))
}

/// Use ZIR's token rules for both the literal magnitude and typed constant evaluation.
pub(crate) fn integer_suffix(text: &str) -> Option<(&str, tc::PNode)> {
    use blaze_zir::body::form::{IntSuffix, Lit};

    // Neither suffix initial is a digit, even in hexadecimal.
    let digits = text.get(..text.find(['i', 'u'])?)?;
    let literal = text.strip_prefix(['-', '!']).unwrap_or(text).trim_start();
    let Lit::Int(Some(suffix)) = blaze_zir::body::lit::lit_of(parser::SyntaxKind::INT_NUMBER, literal)? else {
        return None;
    };
    let ty = match suffix {
        IntSuffix::Int(i) => tc::PNode::Int(i),
        IntSuffix::Uint(u) => tc::PNode::Uint(u),
    };
    Some((digits, ty))
}

/// The radix and digits only. Unlike an expression literal, a repr number
/// cannot have a sign, a type suffix or character literal syntax.
fn unsigned_digits(text: &str) -> Option<u128> {
    let (radix, digits) = match text.get(..2) {
        Some("0x") => (16, text.get(2..)?),
        Some("0o") => (8, text.get(2..)?),
        Some("0b") => (2, text.get(2..)?),
        Some(_) | None => (10, text),
    };
    if radix == 10 && !digits.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        return None;
    }
    let mut value: u128 = 0;
    let mut any = false;
    for c in digits.chars().filter(|&c| c != '_') {
        let d = c.to_digit(radix)?;
        value = value.checked_mul(u128::from(radix))?.checked_add(u128::from(d))?;
        any = true;
    }
    any.then_some(value)
}

/// Strips the `#` delimiters and enclosing quotes from the text after `r` in a raw literal
/// (`"a"`, `#"a"#`, `##"a"##`).
fn strip_raw_quotes(raw: &str) -> Option<&str> {
    let hashes = raw.bytes().take_while(|&b| b == b'#').count();
    let tail = raw.len().checked_sub(hashes)?;
    if !raw.as_bytes().get(tail..)?.iter().all(|&b| b == b'#') {
        return None;
    }
    raw.get(hashes..tail)?.strip_prefix('"')?.strip_suffix('"')
}

/// The bytes of a string, byte string or C string literal's text (`"a\n"`, `b"a"`, `r#"a"#`,
/// `br#"a"#`, `c"a"`, `cr#"a"#`), without a C string's trailing NUL.
///
/// Decodes via `parser::unescape` (rustc's exact rules): `\<LF>` and `\<CR><LF>` line
/// continuations, `<CR><LF>` normalized to `<LF>` in quoted and raw literals, bare `<CR>` and
/// invalid escapes refused; continuation whitespace warnings are not fatal. The bytes are in
/// `alloc`.
pub(crate) fn string_bytes<'a>(text: &str, alloc: Alloc<'a>) -> Option<Vec<u8, Alloc<'a>>> {
    use parser::unescape::{
        MixedUnit, check_raw_byte_str, check_raw_c_str, check_raw_str, unescape_byte_str,
        unescape_c_str, unescape_str,
    };

    fn push_char<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, c: char) {
        let mut buf = [0u8; 4];
        out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
    }

    enum Kind {
        Str,
        Byte,
        C,
    }
    let (kind, rest) = if let Some(r) = text.strip_prefix('b') {
        (Kind::Byte, r)
    } else if let Some(r) = text.strip_prefix('c') {
        (Kind::C, r)
    } else {
        (Kind::Str, text)
    };
    let mut out = Vec::new_in(alloc);
    let mut ok = true;
    if let Some(raw) = rest.strip_prefix('r') {
        let inner = strip_raw_quotes(raw)?;
        match kind {
            Kind::Str => check_raw_str(inner, |_, unit| match unit {
                Ok(c) => push_char(&mut out, c),
                Err(_) => ok = false,
            }),
            Kind::Byte => check_raw_byte_str(inner, |_, unit| match unit {
                Ok(b) => out.push(b),
                Err(_) => ok = false,
            }),
            Kind::C => check_raw_c_str(inner, |_, unit| match unit {
                Ok(c) => push_char(&mut out, c.get()),
                Err(_) => ok = false,
            }),
        }
        return ok.then_some(out);
    }
    let inner = rest.strip_prefix('"')?.strip_suffix('"')?;
    match kind {
        Kind::Str => unescape_str(inner, |_, unit| match unit {
            Ok(c) => push_char(&mut out, c),
            Err(e) if e.is_fatal() => ok = false,
            Err(_) => {}
        }),
        Kind::Byte => unescape_byte_str(inner, |_, unit| match unit {
            Ok(b) => out.push(b),
            Err(e) if e.is_fatal() => ok = false,
            Err(_) => {}
        }),
        Kind::C => unescape_c_str(inner, |_, unit| match unit {
            Ok(MixedUnit::Char(c)) => push_char(&mut out, c.get()),
            Ok(MixedUnit::HighByte(b)) => out.push(b.get()),
            Err(e) if e.is_fatal() => ok = false,
            Err(_) => {}
        }),
    }
    ok.then_some(out)
}

/// Validate each exponent before reducing hints so a smaller packing limit
/// cannot hide an oversized value.
fn check_alignment_log2(n: u8) -> Result<u8, &'static str> {
    if n > 29 {
        return Err("a `repr` alignment exceeding 2^29 bytes");
    }
    Ok(n)
}

/// Both head record encodings store log2 byte counts. Apply the same semantic
/// limits here as on source, even when ZIR can represent a larger u32 hint.
pub(crate) fn check_repr(repr: ReprAttrs) -> Result<ReprAttrs, &'static str> {
    if repr.align.is_some() && repr.packed.is_some() {
        return Err("`repr(packed)` and `repr(align)` cannot be combined");
    }
    if let Some(n) = repr.align.or(repr.packed) {
        check_alignment_log2(n)?;
    }
    if repr.wire_version == Some(0) {
        return Err("a zero `repr(wire)` version");
    }
    Ok(repr)
}

/// Integer representations and wire versions must agree across attributes.
fn repr_hint<T: Eq>(slot: &mut Option<T>, value: T) -> Result<(), &'static str> {
    if let Some(previous) = slot.as_ref() {
        if *previous != value {
            return Err("conflicting `repr` arguments");
        }
    }
    *slot = Some(value);
    Ok(())
}

/// Parse the original tokens before committing any layout facts. Treat
/// `blaze-zir`'s `repr_flags::WIRE` and `blaze-expand`'s `#[repr(wire)]` as
/// `wire(v1)` (`wire_version: Some(1)`). ZIR reports `wire(vN)` as OTHER, so
/// read the version here and reject conflicts such as `wire, wire(v2)`.
pub(crate) fn repr_parts(args: &str, result: &mut ReprAttrs) -> Result<(), &'static str> {
    let mut out = *result;
    let inner = args.trim().strip_prefix('(').and_then(|a| a.strip_suffix(')')).ok_or("this `repr`")?.trim();
    let inner = inner.strip_suffix(',').unwrap_or(inner);
    let pow2 = |n: &str| -> Result<u8, &'static str> {
        let n = unsigned_digits(n.trim()).filter(|n| n.is_power_of_two())
            .ok_or("a `repr` alignment that is no power of two")?;
        let log2 = u8::try_from(n.trailing_zeros()).map_err(|_| "a `repr` alignment exponent overflow")?;
        check_alignment_log2(log2)
    };
    let parse_wire_version = |raw: &str| -> Result<u16, &'static str> {
        let trimmed = raw.trim();
        let digits = trimmed
            .strip_prefix('v')
            .ok_or("a `repr(wire(..))` version that is not `vN` (1..=65535)")?;
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err("a `repr(wire(..))` version that is not `vN` (1..=65535)");
        }
        digits.parse::<u16>().map_err(|_| "a `repr(wire(..))` version exceeding 65535")
    };
    for part in inner.split(',').map(str::trim) {
        match part {
            // The default representation written out (the Reference, "Type layout", "The `Rust`
            // representation"): it sets nothing. core writes it beside a modifier:
            // `#[repr(Rust, packed)] struct Unaligned<T>(T);` (library/core/src/ptr/mod.rs), which
            // `read_unaligned` and `write_unaligned` are made of.
            "Rust" => {}
            "C" => out.c = true,
            "transparent" => out.transparent = true,
            "packed" => out.packed = Some(0),
            "wire" => repr_hint(&mut out.wire_version, 1)?,
            "simd" => out.simd = true,
            "soa" => out.soa = true,
            "i8" => repr_hint(&mut out.int, IntRepr::Signed(tc::IntTy::I8))?,
            "i16" => repr_hint(&mut out.int, IntRepr::Signed(tc::IntTy::I16))?,
            "i32" => repr_hint(&mut out.int, IntRepr::Signed(tc::IntTy::I32))?,
            "i64" => repr_hint(&mut out.int, IntRepr::Signed(tc::IntTy::I64))?,
            "i128" => repr_hint(&mut out.int, IntRepr::Signed(tc::IntTy::I128))?,
            "isize" => repr_hint(&mut out.int, IntRepr::Signed(tc::IntTy::Isize))?,
            "u8" => repr_hint(&mut out.int, IntRepr::Unsigned(tc::UintTy::U8))?,
            "u16" => repr_hint(&mut out.int, IntRepr::Unsigned(tc::UintTy::U16))?,
            "u32" => repr_hint(&mut out.int, IntRepr::Unsigned(tc::UintTy::U32))?,
            "u64" => repr_hint(&mut out.int, IntRepr::Unsigned(tc::UintTy::U64))?,
            "u128" => repr_hint(&mut out.int, IntRepr::Unsigned(tc::UintTy::U128))?,
            "usize" => repr_hint(&mut out.int, IntRepr::Unsigned(tc::UintTy::Usize))?,
            p => match p.split_once('(').map(|(k, v)| (k.trim(), v.trim().strip_suffix(')'))) {
                Some(("packed", Some(n))) => {
                    let log2 = pow2(n)?;
                    out.packed = Some(out.packed.map_or(log2, |prev| prev.min(log2)));
                }
                Some(("align", Some(n))) => {
                    let log2 = pow2(n)?;
                    out.align = Some(out.align.map_or(log2, |prev| prev.max(log2)));
                }
                Some(("wire", Some(v))) => repr_hint(&mut out.wire_version, parse_wire_version(v)?)?,
                Some(_) | None => return Err("this `repr`"),
            },
        }
    }
    *result = check_repr(out)?;
    Ok(())
}

/// An attribute's value with its enclosing quotes dropped (`"C"` is `C`), trimmed.
pub(crate) fn unquote(t: &str) -> &str {
    let t = t.trim();
    t.strip_prefix('"').and_then(|t| t.strip_suffix('"')).unwrap_or(t)
}

/// What a fn item is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnKind {
    Free,
    /// A fn of the trait at this index.
    Trait(u32),
    /// A fn of the impl at this index.
    Impl(u32),
    /// A declaration in an `extern` block: called by its symbol.
    Foreign,
    /// A tuple struct's or variant's ctor.
    Ctor,
    /// A `const` item: no inputs, its type the output, its initializer the body. A use reads
    /// its value (`Def::Const`), never calls it.
    Const,
    /// A `static` item, as a `const` row: its use is a place (`Def::Static`), its initializer's
    /// value the static's first bytes; its kind is the seam's
    /// [`crate::seam::FrontEnd::static_item`].
    Static,
}

/// The written texts of a body's literals, each at a range of `text`, by expression and by
/// pattern, sorted (ids ascend as they are pushed).
#[derive(Default)]
pub struct LitTexts {
    pub text: String,
    pub exprs: Vec<tc::ExprId, Global>,
    pub expr_ranges: Vec<tc::Range, Global>,
    pub pats: Vec<tc::PatId, Global>,
    pub pat_ranges: Vec<tc::Range, Global>,
}

/// The plain name of an item kind the front end refuses.
pub(crate) fn detail_name(d: ItemDetail) -> &'static str {
    match d {
        ItemDetail::Union => "a union",
        ItemDetail::TraitAlias => "a trait alias",
        ItemDetail::Const { .. } => "a `const` item",
        ItemDetail::Static { .. } => "a `static` item",
        ItemDetail::TypeAlias => "a type alias",
        ItemDetail::ExternCrate { .. } => "`extern crate`",
        ItemDetail::MacroRules { .. } => "`macro_rules!`",
        ItemDetail::MacroDef => "a `macro` definition",
        ItemDetail::MacroCall { .. } => "a macro call in item position",
        ItemDetail::Impl => "an impl",
        ItemDetail::Fn { .. } | ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Trait
        | ItemDetail::Mod { .. } | ItemDetail::Use { .. } | ItemDetail::ExternBlock { .. }
        | ItemDetail::Variant { .. } | ItemDetail::Field { .. } | ItemDetail::Error
        | ItemDetail::Unhandled { .. } => "this item",
    }
}

#[cfg(test)]
mod tests {
    use super::{int_value, string_bytes};

    #[test]
    fn literal_values() {
        assert_eq!(int_value("42"), Some(42));
        assert_eq!(int_value("0x2a"), Some(42));
        assert_eq!(int_value("42u8"), Some(42));
        assert_eq!(int_value("1u7"), Some(1));
        assert_eq!(int_value("64i7"), Some(64));
        assert_eq!(int_value("-64i7"), Some(64));
        assert_eq!(int_value("0xfa_u127"), Some(250));
        assert_eq!(int_value("1i1"), Some(1));
        assert_eq!(int_value("1u128"), Some(1));
        assert_eq!(int_value("1u0"), None);
        assert_eq!(int_value("1i07"), None);
        assert_eq!(int_value("1u129"), None);
        assert_eq!(int_value("1_000i64"), Some(1000));
        assert_eq!(int_value("b'*'"), Some(42));
        assert_eq!(int_value("b'\\n'"), Some(10));
        assert_eq!(int_value("b'\\x80'"), Some(0x80));
        assert_eq!(int_value("'\\u{1F600}'"), Some(0x1F600));
        assert_eq!(int_value("- 7"), Some(7));
        assert_eq!(int_value("x"), None);
        assert_eq!(int_value("'\\x80'"), None);
        assert_eq!(int_value("b'\\u{41}'"), None);
        assert_eq!(int_value("'ab'"), None);
        assert_eq!(int_value("''"), None);
    }

    #[test]
    fn string_bytes_continuations_crlf_and_escapes() {
        let sb = |s| string_bytes(s, blaze_own::testing::heap().alloc()).map(|v| v.to_vec());

        // Exact vcpkg-0.2.15 `find_vcpkg_root` pattern (`\<CR><LF>` + indentation).
        let vcpkg = "\"No vcpkg installation found. Set the VCPKG_ROOT environment \\\r\n             variable or run 'vcpkg integrate install'\"";
        assert_eq!(
            sb(vcpkg).as_deref(),
            Some(b"No vcpkg installation found. Set the VCPKG_ROOT environment variable or run 'vcpkg integrate install'".as_slice())
        );

        // LF and CRLF continuations with spaces, tabs, and multiple blank lines (warnings are not fatal).
        assert_eq!(sb("\"a\\\n   \t b\"").as_deref(), Some(b"ab".as_slice()));
        assert_eq!(sb("\"a\\\n\n   b\"").as_deref(), Some(b"ab".as_slice()));
        assert_eq!(sb("\"a\\\r\n\r\n\t b\"").as_deref(), Some(b"ab".as_slice()));
        assert_eq!(sb("b\"a\\\r\n   b\"").as_deref(), Some(b"ab".as_slice()));
        assert_eq!(sb("c\"a\\\r\n   b\"").as_deref(), Some(b"ab".as_slice()));

        // CRLF normalization (`\r\n` -> `\n`) across all 6 string literal kinds.
        assert_eq!(sb("\"a\r\nb\"").as_deref(), Some(b"a\nb".as_slice()));
        assert_eq!(sb("b\"a\r\nb\"").as_deref(), Some(b"a\nb".as_slice()));
        assert_eq!(sb("r\"a\r\nb\"").as_deref(), Some(b"a\nb".as_slice()));
        assert_eq!(sb("r#\"a\r\nb\"#").as_deref(), Some(b"a\nb".as_slice()));
        assert_eq!(sb("br\"a\r\nb\"").as_deref(), Some(b"a\nb".as_slice()));
        assert_eq!(sb("br#\"a\r\nb\"#").as_deref(), Some(b"a\nb".as_slice()));
        assert_eq!(sb("c\"a\r\nb\"").as_deref(), Some(b"a\nb".as_slice()));
        assert_eq!(sb("cr\"a\r\nb\"").as_deref(), Some(b"a\nb".as_slice()));
        assert_eq!(sb("cr#\"a\r\nb\"#").as_deref(), Some(b"a\nb".as_slice()));

        // Escaped `\r` stays `\r`, and `\x` / `\u` follow kind-specific Rust rules.
        assert_eq!(sb("\"a\\rb\\x7f\\u{41}\\u{1_F600}\"").as_deref(), Some("a\rb\x7fA\u{1F600}".as_bytes()));
        assert_eq!(sb("b\"\\x00\\x80\\xff\"").as_deref(), Some(b"\x00\x80\xff".as_slice()));
        assert_eq!(sb("c\"\\x01\\x7f\\x80\\xff\\u{41}\"").as_deref(), Some(b"\x01\x7f\x80\xffA".as_slice()));

        // Negative controls: invalid escapes, bare `\r`, out-of-range hex, bad unicode, NUL in CStr, non-ASCII in ByteStr.
        assert_eq!(sb("\"\\q\""), None);
        assert_eq!(sb("b\"\\q\""), None);
        assert_eq!(sb("c\"\\q\""), None);
        assert_eq!(sb("\"\\\""), None);
        assert_eq!(sb("\"a\rb\""), None);
        assert_eq!(sb("\"a\\\rb\""), None);
        assert_eq!(sb("b\"a\rb\""), None);
        assert_eq!(sb("c\"a\rb\""), None);
        assert_eq!(sb("r\"a\rb\""), None);
        assert_eq!(sb("r#\"a\rb\"#"), None);
        assert_eq!(sb("br#\"a\rb\"#"), None);
        assert_eq!(sb("cr#\"a\rb\"#"), None);
        assert_eq!(sb("\"\\x80\""), None);
        assert_eq!(sb("b\"\\u{41}\""), None);
        assert_eq!(sb("b\"é\""), None);
        assert_eq!(sb("br\"é\""), None);
        assert_eq!(sb("c\"\\0\""), None);
        assert_eq!(sb("c\"\\x00\""), None);
        assert_eq!(sb("c\"\\u{0}\""), None);
        assert_eq!(sb("cr\"a\0b\""), None);
        assert_eq!(sb("\"\\u{}\""), None);
        assert_eq!(sb("\"\\u{_41}\""), None);
        assert_eq!(sb("\"\\u{0000001}\""), None);
        assert_eq!(sb("\"\\u{D800}\""), None);
        assert_eq!(sb("\"\\u{110000}\""), None);
        assert_eq!(sb("r#\"a\"##"), None);
        assert_eq!(sb("r##\"a\"#"), None);
        assert_eq!(sb("rb\"a\""), None);
    }

    /// `repr(Rust)` is the default written out and sets nothing; core's `Unaligned` writes it
    /// beside `packed`. A word that is no representation is still refused.
    #[test]
    fn repr_rust_is_the_default_written_out() {
        use super::{ReprAttrs, repr_parts};
        let mut packed = ReprAttrs::default();
        assert_eq!(repr_parts("(Rust, packed)", &mut packed), Ok(()));
        assert_eq!(packed, ReprAttrs { packed: Some(0), ..ReprAttrs::default() });
        let mut plain = ReprAttrs::default();
        assert_eq!(repr_parts("(Rust)", &mut plain), Ok(()));
        assert_eq!(plain, ReprAttrs::default());
        assert_eq!(repr_parts("(rust)", &mut ReprAttrs::default()), Err("this `repr`"));
        // Macro-expanded `#[repr(C, align(16))]` renders with spaces around `(` and `)`.
        let mut aligned = ReprAttrs::default();
        assert_eq!(repr_parts("(C , align ( 16 ))", &mut aligned), Ok(()));
        assert_eq!(aligned, ReprAttrs { c: true, align: Some(4), ..ReprAttrs::default() });
        let mut packed_spaced = ReprAttrs::default();
        assert_eq!(repr_parts("(packed ( 4 ))", &mut packed_spaced), Ok(()));
        assert_eq!(packed_spaced, ReprAttrs { packed: Some(2), ..ReprAttrs::default() });
        assert_eq!(repr_parts("(align(16)", &mut ReprAttrs::default()), Err("this `repr`"));
    }

    #[test]
    fn repr_alignment_uses_the_strongest_bound_in_either_order() {
        use super::{ReprAttrs, repr_parts};

        for (args, expected) in [
            ("(align(536_870_912),)", 29),
            ("(align(8), align(16))", 4),
            ("(align(16), align(8))", 4),
            ("(align(0b1_000), align(0o20))", 4),
            ("(align(0x_10))", 4),
            ("(align(0b_1000))", 3),
            ("(align(0o_20))", 4),
        ] {
            let mut repr = ReprAttrs::RUST;
            crate::must_ok(repr_parts(args, &mut repr), "valid representation");
            assert_eq!(repr.align, Some(expected));
        }
        for (args, expected) in [
            ("(packed(0x2000_0000))", 29),
            ("(packed(4), packed(2))", 1),
            ("(packed(2), packed(4))", 1),
            ("(packed(2), packed)", 0),
            ("(packed, packed(2))", 0),
        ] {
            let mut repr = ReprAttrs::RUST;
            crate::must_ok(repr_parts(args, &mut repr), "valid representation");
            assert_eq!(repr.packed, Some(expected));
        }
    }

    #[test]
    fn repr_alignment_limits_and_conflicts_are_checked_before_commit() {
        use super::{ReprAttrs, repr_parts};

        for (first, bad) in [
            ("(align(8))", "(C, packed)"),
            ("(packed(2))", "(C, align(8))"),
            ("(align(8))", "(C, align(3))"),
            ("(packed(2))", "(C, packed(1073741824))"),
        ] {
            let mut repr = ReprAttrs::RUST;
            crate::must_ok(repr_parts(first, &mut repr), "valid representation");
            let original = repr;
            assert!(repr_parts(bad, &mut repr).is_err());
            assert_eq!(repr, original);
        }
        for bad in [
            "(align(1073741824))", "(packed(1073741824))", "(align(2147483648))",
            "(packed(4294967296))", "(align(4294967296))", "(align(0))", "(packed(0))",
            "(align(3))", "(packed(3))", "(align(-8))", "(packed(8u32))", "(align(' '))",
            "(align(_8))", "(packed(__2))",
            "(align(8), packed(2))", "(packed, align(8))", "(packed, packed(1073741824))",
            "(align(8), align(0))", "(i32, u32)", "(wire, wire(v2))", "(C,,packed)",
        ] {
            let mut fresh = ReprAttrs::RUST;
            assert!(repr_parts(bad, &mut fresh).is_err(), "accepted {bad}");
            assert_eq!(fresh, ReprAttrs::RUST);
        }
    }

    #[test]
    fn repr_resolves_zir_hints_using_original_tokens() {
        use super::{ReprAttrs, repr_parts};
        use blaze_own::DropWith;
        use blaze_zir::{ZirFile, repr_flags};

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let file = crate::must_ok(ZirFile::parse("
                #[repr(wire)] struct A;
                #[repr(wire(v1))] struct B;
                #[repr(align(1073741824))] struct C;
            "), "parse repr attributes");
            assert_eq!(file.item_metadata(0).repr.flags, repr_flags::WIRE);
            assert_eq!(file.item_metadata(1).repr.flags, repr_flags::OTHER);
            // ZIR records syntax even when the value exceeds the layout limit.
            assert_eq!(file.item_metadata(2).repr.align, 1u32 << 30);
            file.drop_with(alloc);
        }
        for args in ["(wire)", "(wire(v1))", "(wire, wire(v1))"] {
            let mut repr = ReprAttrs::RUST;
            crate::must_ok(repr_parts(args, &mut repr), "valid representation");
            assert_eq!(repr.wire_version, Some(1));
            assert!(repr_parts("(wire(v2))", &mut repr).is_err());
            assert_eq!(repr.wire_version, Some(1));
        }
    }

    #[test]
    fn repr_soa_and_wire_versions_parse_and_reject_bad_versions() {
        use super::{ReprAttrs, repr_parts};

        let mut soa = ReprAttrs::default();
        assert_eq!(repr_parts("(soa)", &mut soa), Ok(()));
        assert_eq!(soa, ReprAttrs { soa: true, ..ReprAttrs::default() });

        let mut wire_max = ReprAttrs::default();
        assert_eq!(repr_parts("(wire(v65535))", &mut wire_max), Ok(()));
        assert_eq!(wire_max, ReprAttrs { wire_version: Some(u16::MAX), ..ReprAttrs::default() });

        let mut wire_spaced = ReprAttrs::default();
        assert_eq!(repr_parts("(wire ( v42 ), align ( 16 ))", &mut wire_spaced), Ok(()));
        assert_eq!(
            wire_spaced,
            ReprAttrs { wire_version: Some(42), align: Some(4), ..ReprAttrs::default() }
        );

        for bad in ["(wire(v0))", "(wire(1))", "(wire(v))", "(wire(v99999))", "(wire(v-1))"] {
            assert!(repr_parts(bad, &mut ReprAttrs::default()).is_err(), "expected error for {bad}");
        }
        let mut conflict = ReprAttrs::default();
        assert!(repr_parts("(wire(v1), wire(v2))", &mut conflict).is_err());
    }
}
