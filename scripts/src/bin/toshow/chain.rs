//! A format site's pieces and arguments to one chain of blaze-text writers
//! (`.str("x = ").int(x)`): the exact writer per placeholder, or the wall that says why there
//! is none.
//!
//! A writer is chosen from what the text pins of the argument's type ([`Pin`]): a literal, an
//! `as` cast to a number type, `.len()`, `.count()` or `.capacity()` pin it strongly; a
//! parameter or a `let` of the enclosing function with a written type pins it weakly. A weak
//! pin only chooses between writers that cannot both compile (`.str(x)` needs a `&str`,
//! `.int(x)` an integer): a wrong one is a compile error, never other text. Every choice that
//! would print other text on a wrong guess (a column's default side) needs a strong pin; with
//! none it is a wall. A `{}` of anything else is `.show(&x)`, so the compiler, not this tool,
//! proves the type is a `Show`; a type that is only `Display` fails to compile there, which
//! names the next type to convert.
//!
//! Evaluation order. `format_args!` evaluates every argument once, in the order written, before
//! anything is written; a chain evaluates each where it stands. The two differ when an
//! expression argument (anything but a path, a field, a literal, an `as` cast or `.len()` of
//! one) is used twice, is used out of its written order, or holds `?`, `return`, `break`,
//! `continue`, `.await` or `yield` (which mean something else inside `text_in`'s closure).
//! There every expression argument is hoisted, as `format_args!` binds it, into
//! `{ let arg0 = &expr; .. }` around the site: the block ends the temporaries where the
//! macro's own scope did, so no borrow outlives what it did before. An expression used once,
//! in order, stays in place: the only difference left is which text a sink already holds when
//! the expression panics, and a panic fails its job and drops that text with it (rule 20).
//! `format_args!` itself becomes a closure run at each show, so any expression argument there
//! is a wall (`side-effect-order`): hoisting would leave the closure borrowing a local that
//! dies before it is shown.

use std::collections::BTreeSet;

use crate::spec::{Align, ArgRef, Count, Piece, Spec, Trait, escape, escape_char};
use crate::wall::Wall;

/// What the text says of an argument's type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ty {
    /// A `&str` (or a reference to one).
    Str,
    /// An owned string (`String`, blaze-own's `String<A>`), or a reference to one.
    Owned,
    Char,
    Bool,
    Int,
    Float,
    Other,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pin {
    pub ty: Ty,
    /// From the expression's own tokens (a literal, a cast, `.len()`), not from a declaration.
    pub strong: bool,
    /// The value is a reference to the type (`x: &u32`): one `*` gives the scalar.
    pub by_ref: bool,
    /// A literal's value, to join the text around it.
    pub lit: Option<String>,
}

impl Pin {
    pub const fn other() -> Pin {
        Pin { ty: Ty::Other, strong: false, by_ref: false, lit: None }
    }

    pub const fn strong(ty: Ty) -> Pin {
        Pin { ty, strong: true, by_ref: false, lit: None }
    }
}

/// One argument of a site, as written.
#[derive(Debug, Clone)]
pub struct ArgIn {
    pub text: String,
    /// A path, a field, a literal, or an `as` cast or `.len()` of one: evaluated twice it is
    /// the same, and it has no effect.
    pub plain: bool,
    /// Holds `?`, `return`, `break`, `continue`, `.await` or `yield`.
    pub control: bool,
    /// Needs parentheses to stand after a `&` or `*` (it has an operator at its top level).
    pub loose: bool,
    pub pin: Pin,
}

/// Where the chain runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ctx {
    /// `format!`: a fresh string, the chain inside `text_in`'s closure.
    Fresh,
    /// `format_args!`: inside `show_with`'s closure, run at each show.
    Lazy,
    /// `write!` on a sink: the chain runs in place.
    Sink,
}

/// Workspace facts a writer's choice depends on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Gates {
    /// Hand-written `Debug` impls left in the workspace: `{:?}` of an unpinned type waits
    /// while any is.
    pub manual_debug: usize,
    /// std's `String`, `Vec` or collections may be reached from the site (the crate is not
    /// `#![no_std]`, or the file names `std::`/`alloc::`): reflection reads their fields.
    pub std_reach: bool,
}

/// Where a chain names blaze-text's column forms (`Hex`, `Fixed`, ..) and the sink: marks no
/// Rust text holds (a NUL is `\0` in every literal [`escape`] writes), each spelled when the
/// site is rendered, as the file's imports allow.
pub const HEX: &str = "\u{0}Hex\u{0}";
pub const HEX_UPPER: &str = "\u{0}HexUpper\u{0}";
pub const BIN: &str = "\u{0}Bin\u{0}";
pub const OCT: &str = "\u{0}Oct\u{0}";
pub const FIXED: &str = "\u{0}Fixed\u{0}";
pub const OUT: &str = "\u{0}out\u{0}";

/// A name a chain uses from blaze-text, beside the `Writes` trait every chain needs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Need {
    Hex,
    HexUpper,
    Bin,
    Oct,
    Fixed,
}

impl Need {
    pub const ALL: [Need; 5] = [Need::Hex, Need::HexUpper, Need::Bin, Need::Oct, Need::Fixed];

    /// Its name in blaze-text.
    pub const fn name(self) -> &'static str {
        match self {
            Need::Hex => "Hex",
            Need::HexUpper => "HexUpper",
            Need::Bin => "Bin",
            Need::Oct => "Oct",
            Need::Fixed => "Fixed",
        }
    }

    /// Where a chain names it before the site is rendered.
    pub const fn mark(self) -> &'static str {
        match self {
            Need::Hex => HEX,
            Need::HexUpper => HEX_UPPER,
            Need::Bin => BIN,
            Need::Oct => OCT,
            Need::Fixed => FIXED,
        }
    }
}

/// A site's chain: the hoisted bindings (name, expression) in order, and the calls.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Chain {
    pub prelude: Vec<(String, String)>,
    pub calls: String,
    pub needs: BTreeSet<Need>,
}

/// An argument as a placeholder reads it.
#[derive(Debug, Clone)]
enum Val {
    /// The `n`th given argument.
    Given(usize),
    /// A variable captured by name (`{x}` with no `x = ..`).
    Captured(String),
    /// A literal count (`{:8}`).
    Lit(usize),
}

/// What a placeholder resolved to.
struct Hole<'p> {
    value: Val,
    width: Option<Val>,
    precision: Option<Val>,
    spec: &'p Spec,
    text: &'p str,
}

/// How an argument is spelled in the chain: in place, or by its hoisted name.
struct Spell<'a> {
    text: &'a str,
    hoisted: bool,
    loose: bool,
    pin: &'a Pin,
}

impl Spell<'_> {
    /// A reference to the value (`&x`, or the hoisted name, which is one).
    fn r(&self) -> String {
        match (self.hoisted, self.loose) {
            (true, _) => self.text.to_owned(),
            (false, false) => format!("&{}", self.text),
            (false, true) => format!("&({})", self.text),
        }
    }

    /// The value itself, a reference followed when the pin says the value is one.
    fn v(&self) -> String {
        let derefs = usize::from(self.hoisted) + usize::from(self.pin.by_ref);
        match (derefs, self.loose) {
            (0, _) => self.text.to_owned(),
            (n, false) => format!("{}{}", "*".repeat(n), self.text),
            (n, true) => format!("{}({})", "*".repeat(n), self.text),
        }
    }

    /// What `.str` takes: a `&str` as it is, anything else by reference (deref coercion
    /// gives the `&str` of a `String` or a `&&str`).
    fn s(&self) -> String {
        match (self.hoisted, self.pin.ty, self.pin.by_ref) {
            (true, _, _) | (false, Ty::Str, _) | (false, Ty::Owned, true) => self.text.to_owned(),
            _ => self.r(),
        }
    }
}

/// The chain for `pieces` over `args` (every given argument in order, named ones too; `named`
/// maps a name to its index). `captured` pins a variable a placeholder captures by name.
/// `writeln!`'s line feed is `newline`. `base` names hoisted bindings (`arg0`, ..).
pub fn translate(
    pieces: &[Piece],
    args: &[ArgIn],
    named: &[(String, usize)],
    newline: bool,
    ctx: Ctx,
    gates: Gates,
    captured: &dyn Fn(&str) -> Pin,
    base: &str,
) -> Result<Chain, Wall> {
    // Resolve every placeholder, the implicit counter running as `format_args!`'s does: one
    // step for each `{}` and each `.*` (the precision first, then the value).
    let mut next = 0usize;
    let mut holes: Vec<Hole<'_>> = Vec::new();
    let named_index = |name: &str| named.iter().find(|(n, _)| n == name).map(|(_, i)| *i);
    let by_ref = |r: &ArgRef, next: &mut usize| -> Result<Val, Wall> {
        let given = |i: usize| if i < args.len() { Ok(Val::Given(i)) } else { Err(Wall::BadFormat(format!("argument {i} is not given"))) };
        match r {
            ArgRef::Next => {
                *next += 1;
                given(*next - 1)
            }
            ArgRef::Index(i) => given(*i),
            ArgRef::Name(name) => Ok(named_index(name).map_or_else(|| Val::Captured(name.clone()), Val::Given)),
        }
    };
    for piece in pieces {
        let Piece::Arg { arg, spec, text } = piece else { continue };
        let width = match &spec.width {
            None => None,
            Some(Count::N(n)) => Some(Val::Lit(*n)),
            Some(Count::Arg(r)) => Some(by_ref(r, &mut next)?),
            Some(Count::Star) => return Err(Wall::BadFormat("`*` as a width".to_owned())),
        };
        let precision = match &spec.precision {
            None => None,
            Some(Count::N(n)) => Some(Val::Lit(*n)),
            Some(Count::Arg(r)) => Some(by_ref(r, &mut next)?),
            Some(Count::Star) => Some(by_ref(&ArgRef::Next, &mut next)?),
        };
        let value = by_ref(arg, &mut next)?;
        holes.push(Hole { value, width, precision, spec, text });
    }

    // Hoisting: as the module doc says.
    let mut uses = vec![0usize; args.len()];
    let mut order: Vec<usize> = Vec::new();
    let mut count_expr = false;
    for h in &holes {
        if let Val::Given(i) = h.value {
            uses[i] += 1;
            if !args[i].plain {
                order.push(i);
            }
        }
        for c in [&h.width, &h.precision].into_iter().flatten() {
            if let Val::Given(i) = c {
                uses[*i] += 1;
                count_expr |= !args[*i].plain;
            }
        }
    }
    let expr_args: Vec<usize> = (0..args.len()).filter(|i| !args[*i].plain && uses[*i] > 0).collect();
    let twice = expr_args.iter().any(|i| uses[*i] > 1);
    let out_of_order = order.windows(2).any(|w| w[0] >= w[1]);
    let control = ctx == Ctx::Fresh && expr_args.iter().any(|i| args[*i].control);
    if ctx == Ctx::Lazy && !expr_args.is_empty() {
        return Err(Wall::SideEffectOrder);
    }
    let hoist = twice || out_of_order || control || count_expr;
    let mut prelude = Vec::new();
    let mut names: Vec<Option<String>> = vec![None; args.len()];
    if hoist {
        for &i in &expr_args {
            let name = format!("{base}{i}");
            prelude.push((name.clone(), args[i].text.clone()));
            names[i] = Some(name);
        }
    }

    // The calls, literal text joined.
    let mut calls = String::new();
    let mut text = String::new();
    let mut needs = BTreeSet::new();
    let flush = |text: &mut String, calls: &mut String| {
        if !text.is_empty() {
            calls.push_str(&format!(".str({})", escape(text)));
            text.clear();
        }
    };
    let mut hole_at = 0;
    for piece in pieces {
        match piece {
            Piece::Lit(t) => text.push_str(t),
            Piece::Arg { .. } => {
                let h = &holes[hole_at];
                hole_at += 1;
                let captured_pin;
                let spell = match &h.value {
                    Val::Given(i) => Spell {
                        text: names[*i].as_deref().unwrap_or(&args[*i].text),
                        hoisted: names[*i].is_some(),
                        loose: names[*i].is_none() && args[*i].loose,
                        pin: &args[*i].pin,
                    },
                    Val::Captured(name) => {
                        captured_pin = captured(name);
                        Spell { text: name, hoisted: false, loose: false, pin: &captured_pin }
                    }
                    Val::Lit(_) => return Err(Wall::BadFormat("a count as a value".to_owned())),
                };
                let count = |c: &Option<Val>| -> Option<String> {
                    c.as_ref().map(|c| match c {
                        Val::Lit(n) => n.to_string(),
                        Val::Captured(name) => name.clone(),
                        Val::Given(i) => match &names[*i] {
                            Some(name) => format!("*{name}"),
                            None => args[*i].text.clone(),
                        },
                    })
                };
                // A literal shown plainly joins the text around it.
                if h.spec == &Spec::default()
                    && let Some(lit) = &spell.pin.lit
                    && matches!(spell.pin.ty, Ty::Str | Ty::Char)
                {
                    text.push_str(lit);
                    continue;
                }
                let call = writer(&spell, h.spec, count(&h.width), count(&h.precision), gates, &mut needs).map_err(|w| match w {
                    Wall::NoEquivalent(_) => Wall::NoEquivalent(h.text.to_owned()),
                    other => other,
                })?;
                flush(&mut text, &mut calls);
                calls.push_str(&call);
            }
        }
    }
    if newline {
        text.push('\n');
    }
    flush(&mut text, &mut calls);
    Ok(Chain { prelude, calls, needs })
}

/// The writer for one placeholder: `.int(x)`, `.right(&x, 8)`, or the wall.
fn writer(e: &Spell<'_>, s: &Spec, width: Option<String>, prec: Option<String>, gates: Gates, needs: &mut BTreeSet<Need>) -> Result<String, Wall> {
    let none = || Err(Wall::NoEquivalent(String::new()));
    let pin = e.pin;
    let numeric = matches!(pin.ty, Ty::Int | Ty::Float);
    // Only the sign and the type: no column, no alternate form, no zeros, no precision.
    let bare = width.is_none() && prec.is_none() && !s.alt && !s.zero;
    if s.plus {
        // `{:+}` of a pinned number; each writer takes its own kind only, so a wrong pin does
        // not build.
        return match (s.ty, pin.ty) {
            (Trait::Display, Ty::Int) if bare => Ok(format!(".int_signed({})", e.v())),
            (Trait::Display, Ty::Float) if bare => Ok(format!(".float_signed({})", e.v())),
            _ => none(),
        };
    }
    match s.ty {
        Trait::DebugLowerHex | Trait::DebugUpperHex => none(),
        // A float's exponent form; `.exp` takes a float only, so an unpinned integer does not
        // build (an integer's `{:e}` has no writer).
        Trait::LowerExp | Trait::UpperExp => match pin.ty {
            Ty::Float | Ty::Other if bare => Ok(format!(".exp({}, {})", e.v(), s.ty == Trait::UpperExp)),
            _ => none(),
        },
        // The pointer as written (a reference coerces); `.pointer` takes a thin pointer only.
        Trait::Pointer if bare => Ok(match e.hoisted {
            true => format!(".pointer(*{})", e.text),
            false => format!(".pointer({})", e.text),
        }),
        Trait::Pointer => none(),
        Trait::Debug => {
            // The debug form has no columns: derived `Debug` hands a width on to every field.
            if width.is_some() || prec.is_some() {
                return none();
            }
            // A pinned scalar or string has one debug form whatever reaches it, `{:#?}`'s too;
            // an owned string is shown as its `&str` (std's `String` is a `Vec` to reflection).
            // Anything else in `{:#?}` is `debug_pretty`, `core`'s multi-line form.
            match pin.ty {
                Ty::Int => Ok(format!(".int({})", e.v())),
                Ty::Float => Ok(format!(".float_debug({})", e.v())),
                Ty::Str | Ty::Char | Ty::Bool => Ok(format!(".debug({})", e.r())),
                Ty::Owned => Ok(format!(".debug({}.as_str())", if e.loose && !e.hoisted { format!("({})", e.text) } else { e.text.to_owned() })),
                Ty::Other if gates.manual_debug > 0 => Err(Wall::DebugGate(gates.manual_debug)),
                Ty::Other if gates.std_reach => Err(Wall::DebugStd),
                Ty::Other if s.alt => Ok(format!(".debug_pretty({})", e.r())),
                Ty::Other => Ok(format!(".debug({})", e.r())),
            }
        }
        Trait::LowerHex | Trait::UpperHex | Trait::Binary | Trait::Octal => {
            // A precision is ignored for an integer.
            let (prefix, plain, fixed, column) = match s.ty {
                Trait::LowerHex => ("0x", "hex", "hex_fixed", Need::Hex),
                Trait::UpperHex => ("0x", "hex_upper", "hex_upper_fixed", Need::HexUpper),
                Trait::Octal => ("0o", "oct", "oct_fixed", Need::Oct),
                _ => ("0b", "bin", "bin_fixed", Need::Bin),
            };
            let prefix = if s.alt { format!(".str(\"{prefix}\")") } else { String::new() };
            match (width, s.zero) {
                (None, _) => Ok(format!("{prefix}.{plain}({})", e.v())),
                // `0`: zeros after the prefix, which the width counts; alignment and fill are
                // ignored. At least one digit, as `{:x}` of 0 is `0`.
                (Some(w), true) => {
                    let digits = match (w.parse::<usize>(), s.alt) {
                        (Ok(n), false) => n.max(1).to_string(),
                        (Ok(n), true) => n.saturating_sub(2).max(1).to_string(),
                        (Err(_), false) => format!("{w}.max(1)"),
                        (Err(_), true) => format!("{w}.saturating_sub(2).max(1)"),
                    };
                    Ok(format!("{prefix}.{fixed}({}, {digits})", e.v()))
                }
                // A column of the digits, right by default as for every integer; the form's
                // type takes an integer only, so a wrong pin does not build.
                (Some(w), false) if !s.alt && s.fill == ' ' => {
                    needs.insert(column);
                    let side = match s.align {
                        None | Some(Align::Right) => "right",
                        Some(Align::Left) => "left",
                        Some(Align::Center) => "center",
                    };
                    Ok(format!(".{side}(&{}({}), {w})", column.mark(), e.v()))
                }
                _ => none(),
            }
        }
        Trait::Display => {
            if s.alt {
                return none();
            }
            if let Some(p) = prec {
                // `.float_fixed` takes a float only, so the compiler proves the pin; a string's
                // precision truncates, which nothing here does.
                if matches!(pin.ty, Ty::Str | Ty::Owned | Ty::Char | Ty::Bool | Ty::Int) || s.zero {
                    return none();
                }
                let Some(w) = width else { return Ok(format!(".float_fixed({}, {p})", e.v())) };
                if s.fill != ' ' {
                    return none();
                }
                needs.insert(Need::Fixed);
                return match s.align {
                    None | Some(Align::Right) => Ok(format!(".right(&{FIXED}({}, {p}), {w})", e.v())),
                    Some(Align::Left) => Ok(format!(".left(&{FIXED}({}, {p}), {w})", e.v())),
                    Some(Align::Center) => Ok(format!(".center(&{FIXED}({}, {p}), {w})", e.v())),
                };
            }
            let Some(w) = width else {
                return Ok(match pin.ty {
                    Ty::Str | Ty::Owned => format!(".str({})", e.s()),
                    Ty::Char => format!(".char({})", e.v()),
                    Ty::Bool => format!(".bool({})", e.v()),
                    Ty::Int => format!(".int({})", e.v()),
                    Ty::Float => format!(".float({})", e.v()),
                    Ty::Other => format!(".show({})", e.r()),
                });
            };
            if s.zero {
                // `.int_zeros` takes an integer only: the compiler proves it. A float's zeros
                // have no writer.
                return match pin.ty {
                    Ty::Int | Ty::Other => Ok(format!(".int_zeros({}, {w})", e.v())),
                    _ => none(),
                };
            }
            if !pin.strong {
                // An integer's column, right by default: `.int_padded` takes an integer only,
                // so a wrong pin cannot compile.
                if pin.ty == Ty::Int && matches!(s.align, None | Some(Align::Right)) {
                    return Ok(format!(".int_padded({}, {w}, {})", e.v(), escape_char(s.fill)));
                }
                return Err(if s.align.is_none() { Wall::TypeDependent } else { Wall::WidthOnUnknown });
            }
            let side = match s.align {
                Some(a) => a,
                None if numeric => Align::Right,
                None => Align::Left,
            };
            match (side, s.fill, pin.ty) {
                (Align::Right, ' ', _) => Ok(format!(".right({}, {w})", e.r())),
                (Align::Left, ' ', _) => Ok(format!(".left({}, {w})", e.r())),
                (Align::Center, ' ', _) => Ok(format!(".center({}, {w})", e.r())),
                (Align::Right, fill, Ty::Int) => Ok(format!(".int_padded({}, {w}, {})", e.v(), escape_char(fill))),
                _ => none(),
            }
        }
    }
}
