//! The words the seam (crate::seam) and the front end (crate::front2) share: where an item is
//! ([`At`]), what a fn item is ([`FnKind`]), the fn lang items the back half calls
//! ([`FnLang`]), a body's literal texts ([`LitTexts`]), bstd's hosted entry's symbol
//! ([`HOSTED_START`]), and the readers of literal and attribute text both use ([`int_value`],
//! [`string_bytes`], [`repr_parts`], [`unquote`], [`detail_name`]).

use std::alloc::Global;
use std::vec::Vec;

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
    const SUFFIXES: [&str; 12] = ["i128", "isize", "i16", "i32", "i64", "i8", "u128", "usize", "u16", "u32", "u64", "u8"];
    let (radix, digits) = match text.get(..2) {
        Some("0x") => (16, &text[2..]),
        Some("0o") => (8, &text[2..]),
        Some("0b") => (2, &text[2..]),
        _ => (10, text),
    };
    let mut digits = digits;
    for s in SUFFIXES {
        if let Some(d) = digits.strip_suffix(s) {
            if !d.is_empty() {
                digits = d;
                break;
            }
        }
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

/// `#[repr(..)]`'s arguments (`args`, the parenthesized list) into `out`: `Rust`, `C`,
/// `transparent`, `simd`, `soa`, `wire(vN)`, an integer type, `packed`, `packed(n)`, `align(n)`,
/// comma separated. `Err` names the construct refused.
pub(crate) fn repr_parts(args: &str, out: &mut ReprAttrs) -> Result<(), &'static str> {
    let args = args.trim();
    let inner = args.strip_prefix('(').and_then(|a| a.strip_suffix(')')).unwrap_or(args);
    let pow2 = |n: &str| -> Result<u8, &'static str> {
        let n = int_value(n.trim()).filter(|n| n.is_power_of_two() && *n <= 1 << 29);
        n.and_then(|n| u8::try_from(n.trailing_zeros()).ok())
            .ok_or("a `repr` alignment that is no power of two")
    };
    let parse_wire_version = |raw: &str| -> Result<u16, &'static str> {
        let trimmed = raw.trim();
        let digits = trimmed
            .strip_prefix('v')
            .ok_or("a `repr(wire(..))` version that is not `vN` (1..=65535)")?;
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err("a `repr(wire(..))` version that is not `vN` (1..=65535)");
        }
        let v = digits
            .parse::<u16>()
            .ok()
            .filter(|&v| v != 0)
            .ok_or("a `repr(wire(..))` version that is not `vN` (1..=65535)")?;
        Ok(v)
    };
    for part in inner.split(',').map(|part| part.trim()).filter(|p| !p.is_empty()) {
        let int = |i| Some(IntRepr::Signed(i));
        let uint = |u| Some(IntRepr::Unsigned(u));
        match part {
            // The default representation written out (the Reference, "Type layout", "The `Rust`
            // representation"): it sets nothing. core writes it beside a modifier:
            // `#[repr(Rust, packed)] struct Unaligned<T>(T);` (library/core/src/ptr/mod.rs), which
            // `read_unaligned` and `write_unaligned` are made of.
            "Rust" => {}
            "C" => out.c = true,
            "transparent" => out.transparent = true,
            "packed" => out.packed = Some(0),
            "simd" => out.simd = true,
            "soa" => out.soa = true,
            "i8" => out.int = int(tc::IntTy::I8),
            "i16" => out.int = int(tc::IntTy::I16),
            "i32" => out.int = int(tc::IntTy::I32),
            "i64" => out.int = int(tc::IntTy::I64),
            "i128" => out.int = int(tc::IntTy::I128),
            "isize" => out.int = int(tc::IntTy::Isize),
            "u8" => out.int = uint(tc::UintTy::U8),
            "u16" => out.int = uint(tc::UintTy::U16),
            "u32" => out.int = uint(tc::UintTy::U32),
            "u64" => out.int = uint(tc::UintTy::U64),
            "u128" => out.int = uint(tc::UintTy::U128),
            "usize" => out.int = uint(tc::UintTy::Usize),
            p => match p.split_once('(').map(|(k, v)| (k.trim(), v.trim().strip_suffix(')'))) {
                Some(("packed", Some(n))) => out.packed = Some(pow2(n)?),
                Some(("align", Some(n))) => out.align = Some(pow2(n)?),
                Some(("wire", Some(v))) => {
                    let version = parse_wire_version(v)?;
                    if let Some(prev) = out.wire_version
                        && prev != version
                    {
                        return Err("conflicting `repr(wire(..))` versions");
                    }
                    out.wire_version = Some(version);
                }
                _ => return Err("this `repr`"),
            },
        }
    }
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
    pub text: std::string::String,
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
        _ => "this item",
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
    fn repr_soa_and_wire_versions_parse_and_reject_bad_versions() {
        use super::{ReprAttrs, repr_parts};

        let mut soa = ReprAttrs::default();
        assert_eq!(repr_parts("(soa)", &mut soa), Ok(()));
        assert_eq!(soa, ReprAttrs { soa: true, ..ReprAttrs::default() });

        let mut wire_v1 = ReprAttrs::default();
        assert_eq!(repr_parts("(wire(v1))", &mut wire_v1), Ok(()));
        assert_eq!(wire_v1, ReprAttrs { wire_version: Some(1), ..ReprAttrs::default() });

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
