//! `toshow selftest`: the format parser, every row of the writer table, hoisting, one wall per
//! class the planners raise, and three fixture crates run end to end through ast-grep (each
//! mode twice: the second run changes nothing).

use std::collections::BTreeMap;
use std::path::Path;

use blaze_script::{TempDir, fail};

use crate::chain::{ArgIn, BIN, Chain, Ctx, FIXED, Gates, HEX, HEX_UPPER, OCT, Pin, Ty, translate};
use crate::grep::{deindent, dollar_safe};
use crate::scan::{Scan, plain, type_pin};
use crate::spec::{Align, ArgRef, Count, Piece, Trait, parse};
use crate::toks::Src;
use crate::wall::Wall;
use crate::{Args, Mode, Names, SCRIPT, run_mode};

fn expect(holds: bool, what: &str) {
    blaze_script::expect(SCRIPT, holds, what);
}

fn arg(text: &str, ty: Ty, strong: bool, is_plain: bool) -> ArgIn {
    ArgIn { text: text.to_owned(), plain: is_plain, control: text.contains('?'), loose: false, pin: Pin { ty, strong, by_ref: false, lit: None } }
}

fn lit(text: &str, value: &str) -> ArgIn {
    ArgIn { text: text.to_owned(), plain: true, control: false, loose: false, pin: Pin { ty: Ty::Str, strong: true, by_ref: false, lit: Some(value.to_owned()) } }
}

const OPEN: Gates = Gates { manual_debug: 0, std_reach: false };

fn tr(fmt: &str, args: &[ArgIn], newline: bool, ctx: Ctx, gates: Gates) -> Result<Chain, Wall> {
    let pieces = parse(fmt).unwrap_or_else(|e| fail(SCRIPT, &format!("{fmt:?} does not parse: {e:?}")));
    translate(&pieces, args, &[], newline, ctx, gates, &|_| Pin { ty: Ty::Int, strong: false, by_ref: false, lit: None }, "arg")
}

/// The calls of a one-placeholder chain on a sink.
fn c(fmt: &str, args: &[ArgIn]) -> Result<String, Wall> {
    tr(fmt, args, false, Ctx::Sink, OPEN).map(|c| c.calls)
}

fn units() {
    // The parser.
    let p = parse("{0:#010x}").ok();
    let want = Some(vec![Piece::Arg {
        arg: ArgRef::Index(0),
        spec: crate::spec::Spec { alt: true, zero: true, width: Some(Count::N(10)), ty: Trait::LowerHex, ..Default::default() },
        text: "{0:#010x}".to_owned(),
    }]);
    expect(p == want, &format!("`{{0:#010x}}`: {p:?}"));
    let p = parse("{x:*^.*}").ok();
    expect(
        p.as_ref().is_some_and(|p| matches!(p.as_slice(), [Piece::Arg { arg: ArgRef::Name(n), spec, .. }] if n == "x" && spec.fill == '*' && spec.align == Some(Align::Center) && spec.precision == Some(Count::Star))),
        &format!("a named argument with a fill, centre and `.*`: {p:?}"),
    );
    expect(parse("a{{b}}c").ok() == Some(vec![Piece::Lit("a{b}c".to_owned())]), "escaped braces join the text");
    expect(parse("{").is_err() && parse("}").is_err() && parse("{:q}").is_err(), "an unclosed brace, a stray one and an unknown trait are refused");
    expect(parse("{:1$}").ok().is_some_and(|p| matches!(p.as_slice(), [Piece::Arg { spec, .. }] if spec.width == Some(Count::Arg(ArgRef::Index(1))))), "`1$` is a width argument, not a zero flag");

    // The writer table, `{}`.
    expect(c("a{}b", &[lit("\"x\"", "x")]) == Ok(".str(\"axb\")".to_owned()), "a literal joins the text");
    expect(c("{}", &[arg("s", Ty::Str, false, true)]) == Ok(".str(s)".to_owned()), "a `&str`");
    expect(c("{}", &[arg("s", Ty::Owned, false, true)]) == Ok(".str(&s)".to_owned()), "an owned string");
    expect(c("{}", &[arg("c", Ty::Char, false, true)]) == Ok(".char(c)".to_owned()), "a char");
    expect(c("{}", &[arg("b", Ty::Bool, false, true)]) == Ok(".bool(b)".to_owned()), "a bool");
    expect(c("{}", &[arg("n", Ty::Int, false, true)]) == Ok(".int(n)".to_owned()), "an integer");
    expect(c("{}", &[arg("x", Ty::Float, false, true)]) == Ok(".float(x)".to_owned()), "a float");
    expect(c("{}", &[arg("x", Ty::Other, false, true)]) == Ok(".show(&x)".to_owned()), "anything else is a `Show`");
    // `{:?}`.
    expect(c("{:?}", &[arg("n", Ty::Int, false, true)]) == Ok(".int(n)".to_owned()), "an integer's debug form is its decimal");
    expect(c("{:?}", &[arg("x", Ty::Float, false, true)]) == Ok(".float_debug(x)".to_owned()), "a float's debug form");
    expect(c("{:?}", &[arg("s", Ty::Str, false, true)]) == Ok(".debug(&s)".to_owned()), "a string's debug form");
    expect(c("{:?}", &[arg("s", Ty::Owned, false, true)]) == Ok(".debug(s.as_str())".to_owned()), "an owned string's debug form, as its `&str`");
    expect(c("{:?}", &[arg("x", Ty::Other, false, true)]) == Ok(".debug(&x)".to_owned()), "reflection, with nothing hand-written in reach");
    let gated = tr("{:?}", &[arg("x", Ty::Other, false, true)], false, Ctx::Sink, Gates { manual_debug: 3, std_reach: false });
    expect(gated == Err(Wall::DebugGate(3)), &format!("a hand-written `Debug` in the workspace stops reflection: {gated:?}"));
    let gated = tr("{:?}", &[arg("x", Ty::Other, false, true)], false, Ctx::Sink, Gates { manual_debug: 0, std_reach: true });
    expect(gated == Err(Wall::DebugStd), &format!("std's collections in reach stop reflection: {gated:?}"));
    // Hex and binary.
    let n = || [arg("n", Ty::Int, false, true)];
    expect(c("{:x}", &n()) == Ok(".hex(n)".to_owned()), "`{:x}`");
    expect(c("{:#x}", &n()) == Ok(".str(\"0x\").hex(n)".to_owned()), "`{:#x}`");
    expect(c("{:X}", &n()) == Ok(".hex_upper(n)".to_owned()), "`{:X}`");
    expect(c("{:b}", &n()) == Ok(".bin(n)".to_owned()), "`{:b}`");
    expect(c("{:08x}", &n()) == Ok(".hex_fixed(n, 8)".to_owned()), "`{:08x}`");
    expect(c("{:#010x}", &n()) == Ok(".str(\"0x\").hex_fixed(n, 8)".to_owned()), "`{:#010x}`: the width counts the prefix");
    expect(c("{:#06b}", &n()) == Ok(".str(\"0b\").bin_fixed(n, 4)".to_owned()), "`{:#06b}`");
    expect(c("{:8x}", &n()) == Ok(format!(".right(&{HEX}(n), 8)")), "`{:8x}`: a column of hex");
    expect(c("{:<8x}", &n()) == Ok(format!(".left(&{HEX}(n), 8)")), "`{:<8x}`");
    expect(c("{:8X}", &n()) == Ok(format!(".right(&{HEX_UPPER}(n), 8)")), "`{:8X}`: a column of upper hex");
    expect(c("{:<8b}", &n()) == Ok(format!(".left(&{BIN}(n), 8)")), "`{:<8b}`: a column of binary");
    expect(c("{:>8o}", &n()) == Ok(format!(".right(&{OCT}(n), 8)")), "`{:>8o}`: a column of octal");
    expect(matches!(c("{:*>8x}", &n()), Err(Wall::NoEquivalent(_))) && matches!(c("{:#8x}", &n()), Err(Wall::NoEquivalent(_))), "a filled or prefixed hex column has no writer");
    // Precision, zeros, columns.
    let x = || [arg("x", Ty::Float, false, true)];
    expect(c("{:.2}", &x()) == Ok(".float_fixed(x, 2)".to_owned()), "`{:.2}`");
    expect(c("{:>7.1}", &x()) == Ok(format!(".right(&{FIXED}(x, 1), 7)")), "`{:>7.1}`");
    expect(c("{:<7.1}", &x()) == Ok(format!(".left(&{FIXED}(x, 1), 7)")), "`{:<7.1}`");
    expect(matches!(c("{:.2}", &[arg("s", Ty::Str, false, true)]), Err(Wall::NoEquivalent(_))), "a string's precision truncates: no writer");
    expect(c("{:04}", &n()) == Ok(".int_zeros(n, 4)".to_owned()), "`{:04}`");
    expect(c("{:>5}", &[arg("a.len()", Ty::Int, true, true)]) == Ok(".right(&a.len(), 5)".to_owned()), "`{:>5}` of a pinned integer");
    expect(c("{:5}", &[arg("a.len()", Ty::Int, true, true)]) == Ok(".right(&a.len(), 5)".to_owned()), "`{:5}`: a number goes right");
    expect(c("{:5}", &[lit("\"ab\"", "ab")]) == Ok(".left(&\"ab\", 5)".to_owned()), "`{:5}`: a string goes left");
    expect(c("{:*>6}", &[arg("7", Ty::Int, true, true)]) == Ok(".int_padded(7, 6, '*')".to_owned()), "a fill on an integer");
    expect(c("{:5}", &n()) == Ok(".int_padded(n, 5, ' ')".to_owned()), "`{:5}` of a declared integer: only an integer compiles");
    expect(c("{:1$}", &[arg("n", Ty::Int, false, true), arg("w", Ty::Int, false, true)]) == Ok(".int_padded(n, w, ' ')".to_owned()), "a width argument");
    expect(c("{:5}", &[arg("x", Ty::Other, false, true)]) == Err(Wall::TypeDependent), "`{:5}` of an unpinned value");
    expect(c("{:<5}", &[arg("x", Ty::Other, false, true)]) == Err(Wall::WidthOnUnknown), "`{:<5}` of an unpinned value");
    // Octal, signs, exponents, centres, pointers.
    expect(c("{:o}", &n()) == Ok(".oct(n)".to_owned()), "`{:o}`");
    expect(c("{:#o}", &n()) == Ok(".str(\"0o\").oct(n)".to_owned()), "`{:#o}`");
    expect(c("{:#010o}", &n()) == Ok(".str(\"0o\").oct_fixed(n, 8)".to_owned()), "`{:#010o}`: the width counts the prefix");
    expect(c("{:+}", &n()) == Ok(".int_signed(n)".to_owned()), "`{:+}` of an integer");
    expect(c("{:+}", &x()) == Ok(".float_signed(x)".to_owned()), "`{:+}` of a float");
    expect(c("{:e}", &x()) == Ok(".exp(x, false)".to_owned()), "`{:e}` of a float");
    expect(c("{:E}", &x()) == Ok(".exp(x, true)".to_owned()), "`{:E}` of a float");
    expect(c("{:^5}", &[arg("7", Ty::Int, true, true)]) == Ok(".center(&7, 5)".to_owned()), "`{:^5}` of a pinned value");
    expect(c("{:^8x}", &n()) == Ok(format!(".center(&{HEX}(n), 8)")), "`{:^8x}`");
    expect(c("{:^7.1}", &x()) == Ok(format!(".center(&{FIXED}(x, 1), 7)")), "`{:^7.1}`");
    expect(c("{:^5}", &[arg("x", Ty::Other, false, true)]) == Err(Wall::WidthOnUnknown), "`{:^5}` of an unpinned value");
    expect(c("{:p}", &[arg("p", Ty::Other, false, true)]) == Ok(".pointer(p)".to_owned()), "`{:p}`");
    expect(c("{:p}", &[arg("&x", Ty::Other, false, true)]) == Ok(".pointer(&x)".to_owned()), "`{:p}` of a reference");
    // `{:#?}`: `core`'s pretty form; a scalar's and a string's are their plain ones.
    expect(c("{:#?}", &[arg("x", Ty::Other, false, true)]) == Ok(".debug_pretty(&x)".to_owned()), "`{:#?}`: the pretty form");
    expect(c("{:#?}", &[arg("n", Ty::Int, false, true)]) == Ok(".int(n)".to_owned()), "`{:#?}` of an integer");
    expect(c("{:#?}", &[arg("s", Ty::Str, false, true)]) == Ok(".debug(&s)".to_owned()), "`{:#?}` of a string");
    let gated = tr("{:#?}", &[arg("x", Ty::Other, false, true)], false, Ctx::Sink, Gates { manual_debug: 3, std_reach: false });
    expect(matches!(gated, Err(Wall::DebugGate(3))), &format!("`{{:#?}}` keeps `{{:?}}`'s gate: {gated:?}"));
    for spec in ["{:e}", "{:E}", "{:+5}", "{:+e}", "{:#p}", "{:#5?}", "{:5?}", "{:x?}"] {
        let got = c(spec, &[arg("7", Ty::Int, true, true)]);
        expect(got == Err(Wall::NoEquivalent(spec.to_owned())), &format!("`{spec}` has no writer: {got:?}"));
    }
    expect(c("{{}}", &[]) == Ok(".str(\"{}\")".to_owned()), "escaped braces");
    expect(c("{x}", &[]) == Ok(".int(x)".to_owned()), "a captured variable, pinned by its declaration");
    let ln = tr("a{}", &n(), true, Ctx::Sink, OPEN).map(|c| c.calls);
    expect(ln == Ok(".str(\"a\").int(n).str(\"\\n\")".to_owned()), &format!("writeln's line feed joins the text: {ln:?}"));

    // Hoisting.
    let fg = || [arg("f()", Ty::Other, false, false), arg("g()", Ty::Other, false, false)];
    let h = tr("{1} {0}", &fg(), false, Ctx::Sink, OPEN);
    expect(
        h.as_ref().is_ok_and(|h| h.prelude == [("arg0".to_owned(), "f()".to_owned()), ("arg1".to_owned(), "g()".to_owned())] && h.calls == ".show(arg1).str(\" \").show(arg0)"),
        &format!("out of order: each expression bound first, in the written order: {h:?}"),
    );
    let h = tr("{0} {0}", &fg()[..1], false, Ctx::Sink, OPEN);
    expect(h.as_ref().is_ok_and(|h| h.prelude.len() == 1 && h.calls == ".show(arg0).str(\" \").show(arg0)"), &format!("used twice: evaluated once: {h:?}"));
    let h = tr("{} {}", &fg(), false, Ctx::Sink, OPEN);
    expect(h.as_ref().is_ok_and(|h| h.prelude.is_empty() && h.calls == ".show(&f()).str(\" \").show(&g())"), &format!("once each, in order: in place: {h:?}"));
    let q = || [arg("x?", Ty::Other, false, false)];
    let h = tr("{}", &q(), false, Ctx::Fresh, OPEN);
    expect(h.as_ref().is_ok_and(|h| h.prelude.len() == 1 && h.calls == ".show(arg0)"), &format!("a `?` is hoisted out of `text_in`'s closure: {h:?}"));
    let h = tr("{}", &q(), false, Ctx::Sink, OPEN);
    expect(h.as_ref().is_ok_and(|h| h.prelude.is_empty()), &format!("a `?` on a sink stays: {h:?}"));
    let h = tr("{0}{0}", &[arg("a.b()", Ty::Int, false, false)], false, Ctx::Sink, OPEN);
    expect(h.as_ref().is_ok_and(|h| h.calls == ".int(*arg0).int(*arg0)"), &format!("a hoisted integer is read through its reference: {h:?}"));
    expect(tr("{}", &fg()[..1], false, Ctx::Lazy, OPEN) == Err(Wall::SideEffectOrder), "`format_args!` with an expression");
    expect(tr("{}", &[arg("x", Ty::Other, false, true)], false, Ctx::Lazy, OPEN).is_ok(), "`format_args!` of a path");

    // Rendering.
    let empty = Scan::new("x.rs", "");
    let names = Names { scan: &empty };
    let h = tr("{}", &q(), false, Ctx::Fresh, OPEN).unwrap_or_else(|w| fail(SCRIPT, &w.to_string()));
    let r = crate::sites::render(&h, Ctx::Fresh, "alloc", &names);
    expect(r == "{ let arg0 = &x?; text_in(alloc, |out| out.show(arg0)) }", &format!("a hoisted `format!`: {r}"));
    let h = tr("{:8x}", &n(), false, Ctx::Lazy, OPEN).unwrap_or_else(|w| fail(SCRIPT, &w.to_string()));
    let r = crate::sites::render(&h, Ctx::Lazy, "", &names);
    expect(r == "show_with(|out| _ = out.right(&Hex(n), 8))", &format!("a `format_args!`, `Hex` spelled: {r}"));
    let taken = Scan::new("x.rs", "struct Hex;");
    let r = crate::sites::render(&h, Ctx::Lazy, "", &Names { scan: &taken });
    expect(r == "show_with(|out| _ = out.right(&blaze_text::Hex(n), 8))", &format!("a name the file has taken is written in full: {r}"));
    let h = tr("{:8X}{:8o}", &[arg("n", Ty::Int, false, true), arg("m", Ty::Int, false, true)], false, Ctx::Lazy, OPEN).unwrap_or_else(|w| fail(SCRIPT, &w.to_string()));
    let r = crate::sites::render(&h, Ctx::Lazy, "", &names);
    expect(r == "show_with(|out| _ = out.right(&HexUpper(n), 8).right(&Oct(m), 8))", &format!("each column form spelled: {r}"));

    // The edit's text.
    expect(deindent("a\n    b\n    }", 4) == Ok("a\nb\n}".to_owned()), "a fix loses the node's column");
    expect(deindent("a\n\n    b", 4) == Err(Wall::IndentedBlankLine), "a blank line in an indented fix");
    expect(deindent("a\n  b", 4) == Err(Wall::IndentedBlankLine), "a line less indented than the node");
    expect(deindent("a\n\nb", 0) == Ok("a\n\nb".to_owned()), "column 0 is kept as it is");
    expect(!dollar_safe("out.str(\"$HOME\")") && !dollar_safe("$$") && dollar_safe("out.str(\"$1 or $ \")"), "a `$` ast-grep would read");

    // Pins and plainness.
    let pl = |t: &str| {
        let s = Src::new(t);
        plain(&s, 0, s.len())
    };
    expect(pl("a.b.0") && pl("&x") && pl("x as u64") && pl("-1") && pl("v.len()") && pl("crate::K"), "plain arguments");
    expect(!pl("f()") && !pl("a + b") && !pl("x.await") && !pl("a[0]"), "expression arguments");
    expect(type_pin("&'a str").ty == Ty::Str && type_pin("&u32") == Pin { ty: Ty::Int, strong: false, by_ref: true, lit: None }, "declared `&str` and `&u32`");
    expect(type_pin("String").ty == Ty::Owned && type_pin("blaze_own::String<A>").ty == Ty::Owned && type_pin("Vec<u8>").ty == Ty::Other, "owned strings, and not");
}

/// A fixture: files by path from the crate's directory.
struct Fixture {
    files: &'static [(&'static str, &'static str)],
}

const MANIFEST: &str = "[package]\nname = \"fx\"\nversion = \"0.0.0\"\n\n[dependencies]\nblaze-text.workspace = true\n";

const A_LIB: &str = r#"mod dbg;

use core::fmt;

pub struct Point {
    x: u32,
    y: u32,
}

impl fmt::Display for Point {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({}, {})", self.x, self.y)
    }
}

pub enum Shape {
    Dot,
    Line(u32),
}

impl fmt::Display for Shape {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Shape::Dot => f.write_str("dot"),
            Shape::Line(n) => write!(f, "line {n}"),
        }
    }
}

pub struct List(Vec<u32>);

impl fmt::Display for List {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return f.write_str("empty");
        }
        for (i, x) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{x}")?;
        }
        Ok(())
    }
}

pub struct Name(&'static str);

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad(self.0)
    }
}

pub struct Wrap<T>(T);

impl<T: fmt::Display> fmt::Display for Wrap<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}]", self.0)
    }
}

pub struct Bad;

impl fmt::Display for Bad {
    fn fmt(&self, _f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Err(fmt::Error)
    }
}
"#;

const BRIDGE: &str = "/// The bridge for `{}` users: the text is [`Show`]'s.";

fn a_lib_display() -> String {
    let bridge = |ty: &str| format!("{BRIDGE}\nimpl fmt::Display for {ty} {{\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {{\n        fmt::Display::fmt(&Shown(self), f)\n    }}\n}}");
    format!(
        r#"mod dbg;

use blaze_text::{{Put, Show, Shown, Writes as _}};
use core::fmt;

pub struct Point {{
    x: u32,
    y: u32,
}}

impl Show for Point {{
    fn show<P: Put + ?Sized>(&self, out: &mut P) {{
        out.str("(").int(self.x).str(", ").int(self.y).str(")");
    }}
}}

{}

pub enum Shape {{
    Dot,
    Line(u32),
}}

impl Show for Shape {{
    fn show<P: Put + ?Sized>(&self, out: &mut P) {{
        match self {{
            Shape::Dot => {{ out.str("dot"); }},
            Shape::Line(n) => {{ out.str("line ").show(&n); }},
        }}
    }}
}}

{}

pub struct List(Vec<u32>);

impl Show for List {{
    fn show<P: Put + ?Sized>(&self, out: &mut P) {{
        if self.0.is_empty() {{
            out.str("empty"); return;
        }}
        for (i, x) in self.0.iter().enumerate() {{
            if i > 0 {{
                out.str(", ");
            }}
            out.show(&x);
        }}
    }}
}}

{}

pub struct Name(&'static str);

impl Show for Name {{
    fn show<P: Put + ?Sized>(&self, out: &mut P) {{
        out.str(self.0);
    }}
}}

{}
{}"#,
        bridge("Point"),
        bridge("Shape"),
        bridge("List"),
        bridge("Name"),
        &A_LIB[A_LIB.find("\npub struct Wrap").unwrap_or(0)..],
    )
}

const A_DBG: &str = r#"use core::fmt;

#[derive(Clone, Debug)]
struct Inner {
    a: u8,
}

#[derive(Debug)]
struct Solo;

struct Pair {
    a: u8,
    b: u32,
}

impl fmt::Debug for Pair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Pair").field("a", &self.a).field("b", &self.b).finish()
    }
}

struct Many(u8);

impl fmt::Debug for Many {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entry(&self.0).finish_non_exhaustive()
    }
}
"#;

const A_DBG_DEBUG: &str = r#"use blaze_text::{Dbg, DebugForm, Put, Shown, Writes as _};
use core::fmt;

#[derive(Clone)]
struct Inner {
    a: u8,
}

struct Solo;

struct Pair {
    a: u8,
    b: u32,
}

impl DebugForm for Pair {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug_struct("Pair", |d| d.field("a", &self.a).field("b", &self.b));
    }
}

/// The bridge for `{:?}` users: the text is [`DebugForm`]'s.
impl fmt::Debug for Pair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&Shown(Dbg(self)), f)
    }
}

struct Many(u8);

impl DebugForm for Many {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug_list(|d| d.entry(&self.0).non_exhaustive());
    }
}

/// The bridge for `{:?}` users: the text is [`DebugForm`]'s.
impl fmt::Debug for Many {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&Shown(Dbg(self)), f)
    }
}
"#;

const B_LIB: &str = r##"mod text;

use core::fmt;

pub struct Id(u32);

impl fmt::Display for Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.0)
    }
}

pub struct Tag(&'static str);

impl fmt::Display for Tag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad(self.0)
    }
}
"##;

/// C's one file: B's `Id` alone.
const C_LIB: &str = r##"mod text;

use core::fmt;

pub struct Id(u32);

impl fmt::Display for Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.0)
    }
}
"##;

const B_LIB_DISPLAY: &str = r##"mod text;

use blaze_text::{Put, Show, Shown, Writes as _};
use core::fmt;

pub struct Id(u32);

impl Show for Id {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("#").int(self.0);
    }
}

/// The bridge for `{}` users: the text is [`Show`]'s.
impl fmt::Display for Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Shown(self))
    }
}

pub struct Tag(&'static str);

impl Show for Tag {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.0);
    }
}

/// The bridge for `{}` users: the text is [`Show`]'s.
impl fmt::Display for Tag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}
"##;

const B_TEXT: &str = r#"use blaze_own::Alloc;
use blaze_text::Put;

pub fn name(alloc: Alloc<'_>, id: u32, tag: &str) -> blaze_own::String<Alloc<'_>> {
    format!("{tag}-{id:04}")
}

pub fn count(n: usize) -> usize {
    let s = format!("{n}");
    s.len()
}

pub fn twice(alloc: Alloc<'_>, v: &[u32]) -> blaze_own::String<Alloc<'_>> {
    format!("{0}+{0}", v.len())
}

pub fn put_all<P: Put + ?Sized>(out: &mut P, xs: &[u8]) {
    for &x in xs {
        let _ = write!(out, "{:02x}", x);
    }
}

pub fn lazy(n: u32) -> u32 {
    let _ = format_args!("{}", n + 1);
    n
}
"#;

const B_TEXT_FORMAT: &str = r#"use blaze_text::{Writes as _, text_in};
use blaze_own::Alloc;
use blaze_text::Put;

pub fn name(alloc: Alloc<'_>, id: u32, tag: &str) -> blaze_own::String<Alloc<'_>> {
    text_in(alloc, |out| out.str(tag).str("-").int_zeros(id, 4))
}

pub fn count(n: usize) -> usize {
    let s = format!("{n}");
    s.len()
}

pub fn twice(alloc: Alloc<'_>, v: &[u32]) -> blaze_own::String<Alloc<'_>> {
    text_in(alloc, |out| out.int(v.len()).str("+").int(v.len()))
}

pub fn put_all<P: Put + ?Sized>(out: &mut P, xs: &[u8]) {
    for &x in xs {
        out.hex_fixed(x, 2);
    }
}

pub fn lazy(n: u32) -> u32 {
    let _ = format_args!("{}", n + 1);
    n
}
"#;

/// Writes `fx` as `<root>/crates/fx`.
fn lay(root: &Path, fx: &Fixture) {
    let dir = root.join("crates/fx");
    for (path, text) in [("Cargo.toml", MANIFEST)].into_iter().chain(fx.files.iter().copied()) {
        let at = dir.join(path);
        let made = at.parent().map_or(Ok(()), std::fs::create_dir_all).and_then(|()| std::fs::write(&at, text));
        made.unwrap_or_else(|e| fail(SCRIPT, &format!("{path} is not written: {e}")));
    }
}

/// Runs `mode` on the fixture at `root` twice: the first run's counts must be `done` and
/// `walls`, each file then `want`; the second run converts nothing and changes no file.
fn run_twice(root: &Path, mode: Mode, done: usize, walls: &[(&str, usize)], want: &[(&str, &str)]) {
    let a = Args { krate: "crates/fx".to_owned(), mode, alloc: "alloc".to_owned(), root: root.to_string_lossy().into_owned(), tests: false };
    let read = |path: &str| std::fs::read_to_string(root.join("crates/fx").join(path)).unwrap_or_default();
    let walls: BTreeMap<&str, usize> = walls.iter().copied().collect();
    for pass in 0..2 {
        let s = run_mode(&a).unwrap_or_else(|e| fail(SCRIPT, &format!("{}: {e}", mode.name())));
        let (got_done, got_walls) = s.modes.get(mode.name()).cloned().unwrap_or_default();
        let want_done = if pass == 0 { done } else { 0 };
        expect(got_done == want_done, &format!("{} pass {pass}: {got_done} converted, not {want_done}\n{}", mode.name(), s.lines.join("\n")));
        expect(got_walls == walls, &format!("{} pass {pass}: walls {got_walls:?}, not {walls:?}\n{}", mode.name(), s.lines.join("\n")));
        for (path, text) in want {
            let got = read(path);
            expect(got == *text, &format!("{} pass {pass}: {path} differs:\n{got}\n--- want ---\n{text}", mode.name()));
        }
    }
}

pub fn run() {
    units();
    let tmp = TempDir::new("toshow-selftest-").unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    // A: no placeholder anywhere puts a width on an unpinned value, so bridges pad.
    let a = tmp.path().join("a");
    lay(&a, &Fixture { files: &[("src/lib.rs", A_LIB), ("src/dbg.rs", A_DBG)] });
    let a_lib = a_lib_display();
    run_twice(&a, Mode::Display, 4, &[("generic-bound", 1), ("fails", 1)], &[("src/lib.rs", a_lib.as_str()), ("src/dbg.rs", A_DBG)]);
    run_twice(&a, Mode::Debug, 4, &[], &[("src/lib.rs", a_lib.as_str()), ("src/dbg.rs", A_DBG_DEBUG)]);
    // B: two placeholders put a width on unpinned values, so a writing impl's bridge does not
    // pad, while one that `pad`s its whole text does; then `format`.
    let b = tmp.path().join("b");
    lay(&b, &Fixture { files: &[("src/lib.rs", B_LIB), ("src/text.rs", B_TEXT)] });
    run_twice(&b, Mode::Display, 2, &[], &[("src/lib.rs", B_LIB_DISPLAY), ("src/text.rs", B_TEXT)]);
    run_twice(&b, Mode::Format, 3, &[("needs-alloc", 1), ("side-effect-order", 1)], &[("src/lib.rs", B_LIB_DISPLAY), ("src/text.rs", B_TEXT_FORMAT)]);
    // C: no blaze-text in the manifest: every site is a wall and nothing changes.
    let c = tmp.path().join("c");
    lay(&c, &Fixture { files: &[("src/lib.rs", C_LIB)] });
    let manifest = c.join("crates/fx/Cargo.toml");
    std::fs::write(&manifest, "[package]\nname = \"fx\"\nversion = \"0.0.0\"\n").unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    run_twice(&c, Mode::Display, 0, &[("no-dep", 1)], &[("src/lib.rs", C_LIB)]);
    println!("{SCRIPT} selftest: ok");
}
