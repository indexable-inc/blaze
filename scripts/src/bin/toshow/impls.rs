//! `impl Display` to `impl Show`, `impl Debug` to `impl DebugForm`, and `#[derive(Debug)]`
//! removed where the text proves nothing needs it.
//!
//! An impl is one edit: the whole `impl_item` node becomes the new impl and, after it, the
//! bridge that keeps `{}` (or `{:?}`) users working, its text from the new one:
//!
//! ```text
//! impl Show for X {
//!     fn show<P: Put + ?Sized>(&self, out: &mut P) { out.str("x = ").int(self.0); }
//! }
//!
//! /// The bridge for `{}` users: the text is [`Show`]'s.
//! impl fmt::Display for X {
//!     fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
//!         fmt::Display::fmt(&Shown(self), f)
//!     }
//! }
//! ```
//!
//! The bridge honours a width as the old impl did, or is a wall: an impl that only writes
//! (`write!`, `write_str`) ignored the width and gets `write!(f, "{}", Shown(self))`, which
//! ignores it too; one that hands the formatter to a field honoured whatever the field does,
//! and gets `Shown`'s padding only when no placeholder in the workspace puts a width or a
//! precision on an unpinned value (else `width-semantics`); one that `f.pad`s its whole text
//! gets `Shown`'s padding, which cuts to a precision and pads as `pad` does, and a `pad`
//! beside other writes, where `pad` reached only its argument, is a wall (`pad-among-writes`).
//!
//! A body is rewritten site by site, each site's `fmt::Result` absorbed where it stands: a
//! statement (`write!(f, ..)?;` to `out.str(..);`), a block's tail (`out.str(..);`), a match
//! arm (`=> { out.str(..); }`), a `return` (`out.str(..); return`). `Ok(())` as a tail goes,
//! with its line when it stands alone; as an arm it is `{}`; `return Ok(())` is `return`.
//! What is left is checked token by token: the formatter's name, a `?`, `Err`, `Ok`,
//! `Formatter`, `fmt::` or a `$` anywhere outside a rewritten site is a wall, so no use of the
//! formatter or of the result survives unconverted.

use std::collections::BTreeSet;

use blaze_lex::TokenKind;

use crate::chain::{Ctx, Need, OUT};
use crate::grep::Edit;
use crate::scan::{Func, Impl, Scan, item_after, strong_pin, type_pin};
use crate::sites::{chain_of, render};
use crate::spec::{cook, escape};
use crate::toks::{NONE, opens};
use crate::wall::Wall;
use crate::{FileCx, Names, Plan, edit_for};

/// Core and std types whose `Debug` is hand-written: reflection would read their fields.
const CORE_MANUAL: &[&str] = &[
    "Duration", "Instant", "SystemTime", "AtomicBool", "AtomicU8", "AtomicU16", "AtomicU32", "AtomicU64", "AtomicUsize", "AtomicI8", "AtomicI16",
    "AtomicI32", "AtomicI64", "AtomicIsize", "AtomicPtr", "Cell", "RefCell", "UnsafeCell", "OnceCell", "Mutex", "RwLock", "Wrapping", "Saturating",
    "Ipv4Addr", "Ipv6Addr", "IpAddr", "SocketAddr", "SocketAddrV4", "SocketAddrV6", "TypeId", "PathBuf", "Path", "OsString", "HashMap", "HashSet",
    "Cow", "Layout", "Location", "Arguments", "NonZero", "NonZeroU8", "NonZeroU16", "NonZeroU32", "NonZeroU64", "NonZeroUsize", "Pin", "Weak",
];

/// Names that are std's collections unless the file imports them from blaze_own or bstd,
/// whose own debug forms reflection finds.
const STD_OR_OWN: &[&str] = &["String", "Vec", "Box", "Arc", "Rc", "BTreeMap", "BTreeSet", "VecDeque"];

/// Which trait an impl is of.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Of {
    Display,
    Debug,
}

/// The last segment of an impl's trait path, if the path is only identifiers and `::`.
pub fn trait_name(scan: &Scan<'_>, imp: &Impl) -> Option<String> {
    let (a, b) = imp.trait_path?;
    let src = &scan.src;
    let mut i = a;
    let mut last = None;
    while i < b {
        if src.kind(i) == Some(TokenKind::Ident) {
            last = Some(src.s(i).to_owned());
            i += 1;
        } else if src.path_sep(i) {
            i += 2;
        } else {
            return None;
        }
    }
    last
}

/// Whether a `use` in the file names `word`.
fn imported(scan: &Scan<'_>, word: &str) -> bool {
    let src = &scan.src;
    (0..src.len()).any(|i| {
        src.word(i, "use") && {
            let mut j = i + 1;
            let mut hit = false;
            while j < src.len() && !src.is(j, TokenKind::Semi) {
                hit |= src.word(j, word);
                j += 1;
            }
            hit
        }
    })
}

/// The trait `x.fmt(f)` resolves to by the file's imports: exactly one of them must be named.
fn method_trait(scan: &Scan<'_>) -> Option<Of> {
    let others = ["LowerHex", "UpperHex", "Binary", "Octal", "LowerExp", "UpperExp", "Pointer"];
    if others.iter().any(|t| imported(scan, t)) || scan.fns.iter().any(|f| f.name == "fmt" && scan.impl_of(f.body.0).is_some_and(|m| m.trait_path.is_none())) {
        return None;
    }
    match (imported(scan, "Display"), imported(scan, "Debug")) {
        (true, false) => Some(Of::Display),
        (false, true) => Some(Of::Debug),
        _ => None,
    }
}

/// Whether `.debug(&value)` of tokens `from..to` prints what `{:?}` did: a pinned scalar or
/// string; a field whose written type names nothing with a hand-written `Debug`; or, with no
/// such type anywhere and no std collection in reach, anything.
pub fn debug_value(fx: &FileCx<'_, '_>, from: usize, to: usize) -> Result<(), Wall> {
    let scan = fx.scan;
    let src = &scan.src;
    let mut a = from;
    while a < to && (src.is(a, TokenKind::And) || src.word(a, "mut")) {
        a += 1;
    }
    if strong_pin(src, a, to).is_some() {
        return Ok(());
    }
    let ty = if to == a + 3 && src.word(a, "self") && src.is(a + 1, TokenKind::Dot) {
        scan.field_type(src.s(a + 2), a)
    } else if to == a + 1 && src.kind(a) == Some(TokenKind::Ident) {
        scan.decl_type(src.s(a), a)
    } else {
        None
    };
    if let Some(ty) = ty {
        if !matches!(type_pin(ty).ty, crate::chain::Ty::Other) {
            return Ok(());
        }
        return type_reaches(fx, ty).map_or(Ok(()), |w| Err(Wall::DebugReaches(w)));
    }
    let gates = fx.gates();
    if gates.manual_debug > 0 {
        return Err(Wall::DebugGate(gates.manual_debug));
    }
    if gates.std_reach {
        return Err(Wall::DebugStd);
    }
    Ok(())
}

/// The first name in a written type whose debug form reflection would get wrong.
fn type_reaches(fx: &FileCx<'_, '_>, ty: &str) -> Option<String> {
    for word in ty.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|w| !w.is_empty()) {
        if CORE_MANUAL.contains(&word) || fx.work.reaching.contains(word) {
            return Some(word.to_owned());
        }
        if STD_OR_OWN.contains(&word) && !fx.scan.own_names.contains(word) {
            return Some(word.to_owned());
        }
    }
    None
}

/// A body rewritten: its new text (braces included) and what its sites were.
#[derive(Debug, Clone, Default)]
pub struct Body {
    pub text: String,
    /// A site hands the formatter on (`x.fmt(f)`), so the width reached the value.
    pub delegates: bool,
    /// The sites rewritten, and how many of them were `f.pad(..)`.
    pub sites: usize,
    pub pads: usize,
    /// A `f.pad(..)?`: more may be written after the padded text.
    pub pad_then_more: bool,
    pub needs: BTreeSet<Need>,
}

/// One replacement in a body: bytes `start..end` become `text`; tokens `from..=to` are
/// covered.
struct Rep {
    from: usize,
    to: usize,
    start: usize,
    end: usize,
    text: String,
}

/// Rewrites the body of `f` (an impl's `fmt` whose formatter is `sink`), the new sink written
/// as [`OUT`] for the caller to name.
pub fn translate_body(fx: &FileCx<'_, '_>, f: &Func, sink: &str, method: Option<Of>) -> Result<Body, Wall> {
    let scan = fx.scan;
    let src = &scan.src;
    let (open, close) = f.body;
    let mut reps: Vec<Rep> = Vec::new();
    let mut body = Body::default();
    let bytes = |from: usize, to: usize| (src.toks[from].start, src.toks[to].end);
    let stmt_start = |t: usize| src.is(t, TokenKind::Semi) || src.is(t, TokenKind::OpenBrace) || src.is(t, TokenKind::CloseBrace);
    let names = fx.names();
    let mut i = open + 1;
    // Bounded: `i` grows each turn, past each site whole.
    while i < close {
        if scan.in_tree(i, None) {
            i += 1;
            continue;
        }
        let site = site_at(fx, i, sink, method, &mut body)?;
        if let Some((a, b, text)) = site {
            body.sites += 1;
            if let Rendered::Chain(c) = &text {
                body.needs.extend(c.needs.iter().copied());
            }
            let rep = place(src, open, a, b, &text, &names)?;
            i = rep.to + 1;
            reps.push(rep);
            continue;
        }
        // `Ok(())`.
        if src.word(i, "Ok") && src.is(i + 1, TokenKind::OpenParen) && src.is(i + 2, TokenKind::OpenParen) && src.is(i + 3, TokenKind::CloseParen) && src.is(i + 4, TokenKind::CloseParen) {
            let prev = i - 1;
            let next = i + 5;
            let rep = if src.word(prev, "return") {
                let (start, end) = bytes(prev, i + 4);
                Some(Rep { from: prev, to: i + 4, start, end, text: "return".to_owned() })
            } else if src.fat_arrow_before(prev) && (src.is(next, TokenKind::Comma) || src.is(next, TokenKind::CloseBrace)) {
                let (start, end) = bytes(i, i + 4);
                Some(Rep { from: i, to: i + 4, start, end, text: "{}".to_owned() })
            } else if src.is(next, TokenKind::CloseBrace) && stmt_start(prev) && block_ok(src, open, src.pair[next]) {
                let (mut start, mut end) = bytes(i, i + 4);
                // The whole line when it holds nothing else.
                let line_start = src.text[..start].rfind('\n').map_or(0, |n| n + 1);
                let line_end = src.text[end..].find('\n').map_or(src.text.len(), |n| end + n);
                if src.text[line_start..start].trim().is_empty() && src.text[end..line_end].trim().is_empty() && line_end < src.text.len() {
                    start = line_start;
                    end = line_end + 1;
                }
                Some(Rep { from: i, to: i + 4, start, end, text: String::new() })
            } else {
                None
            };
            if let Some(rep) = rep {
                i = rep.to + 1;
                reps.push(rep);
                continue;
            }
        }
        i += 1;
    }
    // What is left.
    let covered = |t: usize| reps.iter().any(|r| r.from <= t && t <= r.to);
    for t in open + 1..close {
        if covered(t) {
            continue;
        }
        let w = src.s(t);
        let ident = src.kind(t) == Some(TokenKind::Ident);
        if ident && w == sink {
            let what = if src.is(t + 1, TokenKind::Dot) { src.s(t + 2) } else { sink };
            return Err(Wall::FormatterApi(what.to_owned()));
        }
        if src.is(t, TokenKind::Question) {
            return Err(Wall::TryLeft);
        }
        if ident && w == "Err" {
            return Err(Wall::Fails);
        }
        if ident && w == "Ok" {
            return Err(Wall::ResultUsed);
        }
        if ident && (w == "Formatter" || w == "fmt" && src.path_sep(t + 1)) {
            return Err(Wall::FormatterApi(w.to_owned()));
        }
        if ident && (w == "write" || w == "writeln") && src.is(t + 1, TokenKind::Bang) {
            return Err(Wall::FormatterApi(format!("{w}!")));
        }
        if src.is(t, TokenKind::Dollar) {
            return Err(Wall::InMacro);
        }
    }
    // The new text.
    reps.sort_by_key(|r| r.start);
    let (from, to) = bytes(open, close);
    let mut text = String::new();
    let mut at = from;
    for r in &reps {
        text.push_str(&src.text[at..r.start]);
        text.push_str(&r.text);
        at = r.end;
    }
    text.push_str(&src.text[at..to]);
    body.text = text;
    Ok(body)
}

/// The site at token `i`, if one starts there: its first and last tokens and its new text
/// with the sink as [`OUT`] before the calls.
fn site_at(fx: &FileCx<'_, '_>, i: usize, sink: &str, method: Option<Of>, body: &mut Body) -> Result<Option<(usize, usize, Rendered)>, Wall> {
    let scan = fx.scan;
    let src = &scan.src;
    let gates = fx.gates();
    // `write!(f, ..)`, `writeln!(f, ..)`.
    if (src.word(i, "write") || src.word(i, "writeln")) && src.is(i + 1, TokenKind::Bang) && src.kind(i + 2).is_some_and(opens) && src.pair[i + 2] != NONE {
        let close = src.pair[i + 2];
        let parts = src.split_commas(i + 3, close);
        if parts.first().is_some_and(|(a, b)| *b == a + 1 && src.word(*a, sink)) {
            let chain = chain_of(scan, i, i + 2, 1, src.s(i) == "writeln", Ctx::Sink, gates)?;
            return Ok(Some((i, close, Rendered::Chain(chain))));
        }
        return Ok(None);
    }
    // `f.write_str(e)`, `f.write_char(c)`, `f.pad(s)`, `f.write_fmt(format_args!(..))`.
    if src.word(i, sink) && !(i >= 1 && src.is(i - 1, TokenKind::Dot)) && src.is(i + 1, TokenKind::Dot) && src.is(i + 3, TokenKind::OpenParen) && src.pair[i + 3] != NONE {
        let close = src.pair[i + 3];
        let arg = src.span(i + 4, close).to_owned();
        let calls = match src.s(i + 2) {
            "write_str" => format!(".str({arg})"),
            "write_char" => format!(".char({arg})"),
            // The bridge's `Shown` cuts and pads the whole text as `pad` did its argument
            // (`bridge_for` says when that is the same text).
            "pad" => {
                body.pads += 1;
                body.pad_then_more |= src.is(close + 1, TokenKind::Question);
                format!(".str({arg})")
            }
            "write_fmt" => {
                let m = i + 4;
                let inner = src.word(m, "format_args")
                    && src.is(m + 1, TokenKind::Bang)
                    && src.kind(m + 2).is_some_and(opens)
                    && src.pair[m + 2] != NONE
                    && src.pair[m + 2] + 1 == close;
                if !inner {
                    return Err(Wall::FormatterApi("write_fmt".to_owned()));
                }
                let chain = chain_of(scan, m, m + 2, 0, false, Ctx::Sink, gates)?;
                return Ok(Some((i, close, Rendered::Chain(chain))));
            }
            _ => return Ok(None),
        };
        return Ok(Some((i, close, Rendered::Calls(calls))));
    }
    // `x.fmt(f)`.
    if src.is(i, TokenKind::Dot) && src.word(i + 1, "fmt") && src.is(i + 2, TokenKind::OpenParen) && src.word(i + 3, sink) && src.is(i + 4, TokenKind::CloseParen) {
        let r = receiver_start(src, i);
        if r == i {
            return Ok(None);
        }
        let recv = src.span(r, i);
        let reference = if loose_text(src, r, i) { format!("&({recv})") } else { format!("&{recv}") };
        let calls = match method {
            None => return Err(Wall::FmtMethodUnknown),
            Some(Of::Display) => format!(".show({reference})"),
            Some(Of::Debug) => {
                debug_value(fx, r, i)?;
                format!(".debug({reference})")
            }
        };
        body.delegates = true;
        return Ok(Some((r, i + 4, Rendered::Calls(calls))));
    }
    // `fmt::Display::fmt(e, f)`, `Debug::fmt(e, f)`.
    if src.word(i, "fmt") && i >= 3 && src.path_sep(i - 2) && src.kind(i - 3) == Some(TokenKind::Ident) && src.is(i + 1, TokenKind::OpenParen) && src.pair[i + 1] != NONE {
        let close = src.pair[i + 1];
        let parts = src.split_commas(i + 2, close);
        let [(ea, eb), (sa, sb)] = parts.as_slice() else { return Ok(None) };
        if !(*sb == sa + 1 && src.word(*sa, sink)) {
            return Ok(None);
        }
        let mut p = i - 3;
        while p >= 3 && src.path_sep(p - 2) && src.kind(p - 3) == Some(TokenKind::Ident) {
            p -= 3;
        }
        let e = src.span(*ea, *eb);
        let calls = match src.s(i - 3) {
            "Display" => format!(".show({e})"),
            "Debug" => {
                debug_value(fx, *ea, *eb)?;
                format!(".debug({e})")
            }
            other => return Err(Wall::FormatterApi(format!("{other}::fmt"))),
        };
        body.delegates = true;
        return Ok(Some((p, close, Rendered::Calls(calls))));
    }
    Ok(None)
}

/// A site's new text before the sink is named.
enum Rendered {
    Chain(crate::chain::Chain),
    Calls(String),
}

/// Where a postfix receiver ending before token `dot` starts: identifiers, fields, paths,
/// calls and indexing, a parenthesised expression, `self`.
fn receiver_start(src: &crate::toks::Src<'_>, dot: usize) -> usize {
    let mut r = dot;
    // Bounded: `r` falls each turn.
    loop {
        if r == 0 {
            return r;
        }
        let t = r - 1;
        match src.kind(t) {
            Some(TokenKind::CloseParen | TokenKind::CloseBracket) if src.pair[t] != NONE => r = src.pair[t],
            Some(TokenKind::Ident) if !matches!(src.s(t), "return" | "if" | "else" | "match" | "in" | "let") => r = t,
            Some(TokenKind::Literal { .. }) if t >= 1 && src.is(t - 1, TokenKind::Dot) => r = t,
            Some(TokenKind::Dot) if r != dot => r = t,
            Some(TokenKind::Colon) if t >= 1 && src.path_sep(t - 1) => r = t - 1,
            _ => return r,
        }
    }
}

/// An operator outside brackets in tokens `from..to`.
fn loose_text(src: &crate::toks::Src<'_>, from: usize, to: usize) -> bool {
    let mut i = from;
    while i < to {
        match src.kind(i) {
            Some(k) if opens(k) && src.pair[i] != NONE => {
                i = src.pair[i] + 1;
                continue;
            }
            Some(TokenKind::Ident | TokenKind::Dot | TokenKind::Colon | TokenKind::Literal { .. }) => {}
            _ => return true,
        }
        i += 1;
    }
    false
}

/// Whether the block opening at `open` has a tail whose value is the body's (or nothing's):
/// the body itself, an `else`, an arm, an `if`/`while`/`for`/`loop`/`match`/`unsafe` block, or
/// a statement block. A block bound by `=`, passed to a call or a closure's is not.
fn block_ok(src: &crate::toks::Src<'_>, body_open: usize, open: usize) -> bool {
    if open == body_open {
        return true;
    }
    if open == NONE || open == 0 {
        return false;
    }
    let mut j = open - 1;
    if src.fat_arrow_before(j) || src.word(j, "else") {
        return true;
    }
    // Bounded: `j` falls each turn, to the body's `{`.
    loop {
        if j <= body_open {
            return true;
        }
        match src.kind(j) {
            Some(TokenKind::Semi | TokenKind::OpenBrace) => return true,
            Some(TokenKind::CloseBrace) if j + 1 == open => return true,
            Some(TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) if src.pair[j] != NONE => j = src.pair[j],
            Some(TokenKind::Ident) if matches!(src.s(j), "if" | "while" | "for" | "loop" | "match" | "unsafe") => return true,
            Some(TokenKind::Ident) if matches!(src.s(j), "move" | "return" | "let") => return false,
            Some(TokenKind::Eq) => {
                let comparison = j >= 1 && (src.is(j - 1, TokenKind::Eq) || src.is(j - 1, TokenKind::Bang) || src.is(j - 1, TokenKind::Lt) || src.is(j - 1, TokenKind::Gt))
                    || src.is(j + 1, TokenKind::Eq);
                if !comparison {
                    return false;
                }
            }
            Some(TokenKind::Or | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::Comma) => return false,
            _ => {}
        }
        j -= 1;
    }
}

/// The site `a..=b` placed in its context, its `fmt::Result` absorbed.
fn place(src: &crate::toks::Src<'_>, body_open: usize, a: usize, b: usize, site: &Rendered, names: &Names<'_>) -> Result<Rep, Wall> {
    let text = match site {
        Rendered::Chain(c) => render(c, Ctx::Sink, OUT, names),
        Rendered::Calls(calls) => format!("{OUT}{calls}"),
    };
    let end = if src.is(b + 1, TokenKind::Question) { b + 1 } else { b };
    let next = end + 1;
    let prev = a - 1;
    let stmt_start = |t: usize| src.is(t, TokenKind::Semi) || src.is(t, TokenKind::OpenBrace) || src.is(t, TokenKind::CloseBrace);
    let rep = |from: usize, to: usize, text: String| Rep { from, to, start: src.toks[from].start, end: src.toks[to].end, text };
    if src.word(prev, "return") {
        if prev >= 1 && stmt_start(prev - 1) && (src.is(next, TokenKind::Semi) || src.is(next, TokenKind::CloseBrace)) {
            return Ok(rep(prev, end, format!("{text}; return")));
        }
        return Err(Wall::ResultUsed);
    }
    if src.fat_arrow_before(prev) && (src.is(next, TokenKind::Comma) || src.is(next, TokenKind::CloseBrace)) {
        return Ok(rep(a, end, format!("{{ {text}; }}")));
    }
    if src.is(next, TokenKind::Semi) && stmt_start(prev) {
        return Ok(rep(a, end, text));
    }
    if src.is(next, TokenKind::CloseBrace) && stmt_start(prev) && block_ok(src, body_open, src.pair[next]) {
        return Ok(rep(a, end, format!("{text};")));
    }
    Err(Wall::ResultUsed)
}

/// The tokens of an impl's items other than its one function `f` (attributes on `f` are
/// its): none, or the wall.
fn only_fn(scan: &Scan<'_>, imp: &Impl, f: &Func) -> Result<usize, Wall> {
    let src = &scan.src;
    let fn_tok = f.at;
    let mut start = fn_tok;
    // Attributes on the function.
    while start >= 1 && src.is(start - 1, TokenKind::CloseBracket) && src.pair[start - 1] != NONE && src.pair[start - 1] >= 1 && src.is(src.pair[start - 1] - 1, TokenKind::Pound) {
        start = src.pair[start - 1] - 1;
    }
    if start != imp.body.0 + 1 || f.body.1 + 1 != imp.body.1 {
        return Err(Wall::OtherItem);
    }
    Ok(fn_tok)
}

/// The formatter's name: the function's second parameter, a plain identifier.
fn sink_of(scan: &Scan<'_>, f: &Func) -> Result<String, Wall> {
    let src = &scan.src;
    let parts = src.split_commas(f.params.0, f.params.1);
    let Some((a, _)) = parts.get(1) else { return Err(Wall::FormatterApi("no formatter parameter".to_owned())) };
    let a = if src.word(*a, "mut") { a + 1 } else { *a };
    if src.kind(a) == Some(TokenKind::Ident) && src.is(a + 1, TokenKind::Colon) && src.s(a) != "_" {
        return Ok(src.s(a).to_owned());
    }
    Err(Wall::FormatterApi("a pattern as the formatter".to_owned()))
}

/// The bridge's call: `Shown`'s padding, or no padding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Bridge {
    Pads,
    Plain,
}

fn bridge_for(fx: &FileCx<'_, '_>, body: &Body) -> Result<Bridge, Wall> {
    // `pad` cut and padded its argument; `Shown` does the whole text, the same text when the
    // argument is all there is: one site, or every site a `pad` none of which goes on.
    if body.pads > 0 {
        let whole = body.sites == 1 || (body.pads == body.sites && !body.pad_then_more);
        return if whole { Ok(Bridge::Pads) } else { Err(Wall::PadAmongWrites) };
    }
    if fx.work.width_users == 0 {
        return Ok(Bridge::Pads);
    }
    if !body.delegates {
        return Ok(Bridge::Plain);
    }
    Err(Wall::WidthSemantics(fx.work.width_users))
}

/// The impl `imp` of `Display` or `Debug` as one edit.
pub fn rewrite_impl(fx: &FileCx<'_, '_>, imp: &Impl, of: Of, plan: &mut Plan) -> Result<Edit, Wall> {
    let scan = fx.scan;
    let src = &scan.src;
    if scan.in_tree(imp.start, None) {
        return Err(Wall::InMacro);
    }
    fx.import_reaches(imp.start)?;
    let (ta, tb) = imp.trait_path.ok_or(Wall::OtherItem)?;
    if (imp.start..imp.body.0).any(|t| (t < ta || t >= tb) && (src.word(t, "Display") || src.word(t, "Debug"))) {
        return Err(Wall::GenericBound);
    }
    let f = scan.fns.iter().find(|f| f.name == "fmt" && imp.body.0 < f.body.0 && f.body.1 < imp.body.1).ok_or(Wall::OtherItem)?;
    let fn_tok = only_fn(scan, imp, f)?;
    let sink = sink_of(scan, f)?;
    let out = if sink != "out" && src.has_word(f.body.0, f.body.1, "out") { sink.clone() } else { "out".to_owned() };
    let names = fx.names();
    let mut needs: BTreeSet<&'static str> = BTreeSet::new();
    let fn_col = src.column_of(src.toks[fn_tok].start);
    let fn_indent = " ".repeat(fn_col);
    let (body, bridge) = match of {
        // blaze-text's builders give `core`'s layouts, plain and `{:#?}`'s alike (the bridge
        // passes the alternate flag on), so only a width stays unknown.
        Of::Debug if BUILDERS.iter().any(|w| src.has_word(f.body.0, f.body.1, w)) => {
            if fx.work.width_users > 0 {
                return Err(Wall::WidthSemantics(fx.work.width_users));
            }
            let calls = builder(fx, f, &sink)?;
            let text = format!("{{\n{fn_indent}    {out}{calls};\n{fn_indent}}}");
            (Body { text, delegates: true, ..Body::default() }, Bridge::Pads)
        }
        _ => {
            let body = translate_body(fx, f, &sink, method_trait(scan))?;
            let bridge = bridge_for(fx, &body)?;
            needs.extend(body.needs.iter().map(|n| n.name()));
            (Body { text: body.text.replace(OUT, &out), ..body }, bridge)
        }
    };
    let text = src.text;
    let impl_start = src.toks[imp.start].start;
    let impl_col = src.column_of(impl_start);
    let impl_indent = " ".repeat(impl_col);
    let (path_start, path_end) = src.bytes(ta, tb);
    let open = src.toks[imp.body.0].start;
    let fn_start = src.toks[fn_tok].start;
    let fn_open = src.toks[f.body.0].start;
    let fn_close_end = src.toks[f.body.1].end;
    let impl_end = src.toks[imp.body.1].end;
    let header = &text[impl_start..open];
    let trait_text = &text[path_start..path_end];
    let (new_trait, sig, shown_of, doc) = match of {
        Of::Display => {
            needs.extend(["Show", "Put", "Shown"]);
            (names.get("Show"), format!("fn show<P: {} + ?Sized>(&self, {out}: &mut P) ", names.get("Put")), "self".to_owned(), "{}` users: the text is [`Show`]'s.")
        }
        Of::Debug => {
            needs.extend(["DebugForm", "Put", "Shown", "Dbg"]);
            (names.get("DebugForm"), format!("fn debug_form(&self, {out}: &mut dyn {}) ", names.get("Put")), format!("{}(self)", names.get("Dbg")), "{:?}` users: the text is [`DebugForm`]'s.")
        }
    };
    let call = match (bridge, of) {
        (Bridge::Pads, _) => format!("{trait_text}::fmt(&{}({shown_of}), {sink})", names.get("Shown")),
        (Bridge::Plain, Of::Display) => format!("write!({sink}, \"{{}}\", {}({shown_of}))", names.get("Shown")),
        (Bridge::Plain, Of::Debug) => format!("write!({sink}, \"{{:?}}\", {}({shown_of}))", names.get("Shown")),
    };
    let new = format!(
        "{}{new_trait}{}{}{sig}{}{}\n\n{impl_indent}/// The bridge for `{doc}\n{impl_indent}{header}{{\n{fn_indent}{}{{\n{fn_indent}    {call}\n{fn_indent}}}\n{impl_indent}}}",
        &text[impl_start..path_start],
        &text[path_end..open],
        &text[open..fn_start],
        body.text,
        &text[fn_close_end..impl_end],
        &text[fn_start..fn_open],
    );
    let edit = edit_for(scan, "impl_item", imp.start, imp.body.1, &new)?;
    plan.names.extend(needs.into_iter().filter(|n| names.short(n)));
    plan.names.insert("Writes");
    Ok(edit)
}

/// The `Formatter` builders a `Debug` body may be written with.
const BUILDERS: [&str; 5] = ["debug_struct", "debug_tuple", "debug_list", "debug_set", "debug_map"];

/// A builder body (`f.debug_struct("P").field("a", &self.a).finish()`, a tuple's, a list's, a
/// set's, a map's; `finish` or `finish_non_exhaustive`), the whole body one expression: its
/// blaze-text builder, `.debug_struct("P", |d| d.field("a", &self.a))`, which writes `core`'s
/// layout plain and pretty. `entries` takes references (`.entries(self.iter())`); an iterator
/// of values does not build, and says so at the call.
fn builder(fx: &FileCx<'_, '_>, f: &Func, sink: &str) -> Result<String, Wall> {
    let src = &fx.scan.src;
    let (open, close) = f.body;
    let bad = |what: &str| Wall::DebugBuilder(what.to_owned());
    let mut i = open + 1;
    if !(src.word(i, sink) && src.is(i + 1, TokenKind::Dot)) {
        return Err(bad("a builder not on the formatter"));
    }
    let kind = src.s(i + 2);
    if !BUILDERS.contains(&kind) {
        return Err(bad("a builder not first in the body"));
    }
    i += 3;
    let lit = |t: usize| src.kind(t).and_then(crate::toks::str_kind).and_then(|_| cook(src.s(t)));
    let name = match kind {
        "debug_struct" | "debug_tuple" => {
            if !(src.is(i, TokenKind::OpenParen) && src.is(i + 2, TokenKind::CloseParen)) {
                return Err(bad("a builder's name not a literal"));
            }
            let name = lit(i + 1).ok_or_else(|| bad("a builder's name not a literal"))?;
            i += 3;
            Some(name)
        }
        _ => {
            if !(src.is(i, TokenKind::OpenParen) && src.is(i + 1, TokenKind::CloseParen)) {
                return Err(bad("a builder given arguments"));
            }
            i += 2;
            None
        }
    };
    // The closure's name: one no value in the body names.
    let d = ["d", "dbg", "builder", "toshow_builder"].into_iter().find(|n| !src.has_word(open, close, n)).ok_or_else(|| bad("no free name for the builder"))?;
    let mut calls = String::new();
    // Bounded: each turn takes one call.
    while src.is(i, TokenKind::Dot) && src.is(i + 2, TokenKind::OpenParen) && src.pair[i + 2] != NONE && !matches!(src.s(i + 1), "finish" | "finish_non_exhaustive") {
        let (method, fclose) = (src.s(i + 1), src.pair[i + 2]);
        let parts = src.split_commas(i + 3, fclose);
        let key = |t: (usize, usize)| match t.1 == t.0 + 1 {
            true => lit(t.0).map(|k| escape(&k)).ok_or_else(|| bad("a field's name not a literal")),
            false => Err(bad("a field's name not a literal")),
        };
        let (head, values) = match (kind, method, parts.as_slice()) {
            ("debug_struct", "field", [k, v]) => (Some(key(*k)?), vec![*v]),
            ("debug_tuple", "field", [v]) | ("debug_list" | "debug_set", "entry", [v]) => (None, vec![*v]),
            ("debug_list" | "debug_set" | "debug_map", "entries", [v]) => (None, vec![*v]),
            ("debug_map", "entry", [k, v]) => (None, vec![*k, *v]),
            _ => return Err(bad(&format!("`.{method}(..)` on `{kind}`"))),
        };
        let mut args: Vec<String> = head.into_iter().collect();
        for (va, vb) in values {
            if (va..vb).any(|t| src.is(t, TokenKind::Bang)) {
                return Err(bad("a field made by a macro"));
            }
            // An `entries` iterator is no field: the workspace's gates decide it.
            debug_value(fx, va, vb)?;
            args.push(src.span(va, vb).to_owned());
        }
        calls.push_str(&format!(".{method}({})", args.join(", ")));
        i = fclose + 1;
    }
    let end = src.s(i + 1);
    if !(src.is(i, TokenKind::Dot) && matches!(end, "finish" | "finish_non_exhaustive") && src.is(i + 2, TokenKind::OpenParen) && src.is(i + 3, TokenKind::CloseParen) && i + 4 == close) {
        return Err(bad("a builder not ended by `.finish()` as the body's one expression"));
    }
    if end == "finish_non_exhaustive" {
        calls.push_str(".non_exhaustive()");
    }
    let name = name.map(|n| format!("{}, ", escape(&n))).unwrap_or_default();
    Ok(format!(".{kind}({name}|{d}| {d}{calls})"))
}

/// Each `#[derive(.., Debug, ..)]` of the file: removed, or the reason it stays.
pub fn derives(fx: &FileCx<'_, '_>, plan: &mut Plan) {
    let scan = fx.scan;
    let src = &scan.src;
    for i in 0..src.len() {
        if !(src.is(i, TokenKind::Pound) && src.is(i + 1, TokenKind::OpenBracket) && src.word(i + 2, "derive") && src.is(i + 3, TokenKind::OpenParen)) {
            continue;
        }
        let close = src.pair[i + 1];
        let lclose = src.pair[i + 3];
        if close == NONE || lclose == NONE || lclose + 1 != close {
            continue;
        }
        let items = src.split_commas(i + 4, lclose);
        let Some(at) = items.iter().position(|(a, b)| src.span(*a, *b).rsplit("::").next() == Some("Debug")) else { continue };
        if scan.in_test(i) && !fx.tests {
            continue;
        }
        let line = src.line_of(src.toks[i].start);
        let mut kept = |why: &'static str| plan.walls.push((line, Wall::DeriveKept(why)));
        if scan.in_tree(i, None) {
            kept("inside a macro's tokens");
            continue;
        }
        let Some((item_a, item_b)) = item_after(src, close + 1) else {
            kept("no item after it");
            continue;
        };
        let mut k = item_a;
        while src.is(k, TokenKind::Pound) && src.is(k + 1, TokenKind::OpenBracket) && src.pair[k + 1] != NONE {
            k = src.pair[k + 1] + 1;
        }
        if src.word(k, "pub") {
            kept("the type is `pub`: its users are not in the text");
            continue;
        }
        let Some(name_at) = (k..item_b).find(|t| matches!(src.s(*t), "struct" | "enum" | "union") && src.kind(*t) == Some(TokenKind::Ident)) else {
            kept("not a type");
            continue;
        };
        let name = src.s(name_at + 1);
        if let Some(why) = fx.work.derive_block {
            kept(why);
            continue;
        }
        if fx.work.debug_holders.contains(name) {
            kept("another type deriving `Debug` holds it");
            continue;
        }
        let edit = if items.len() > 1 {
            let rest: Vec<&str> = items.iter().enumerate().filter(|(n, _)| *n != at).map(|(_, (a, b))| src.span(*a, *b)).collect();
            edit_for(scan, "attribute_item", i, close, &format!("#[derive({})]", rest.join(", ")))
        } else {
            // The attribute and the space after it go: the next sibling's text replaces both.
            let next_start = src.toks[close + 1].start;
            let between = &src.text[src.toks[close].end..next_start];
            if !between.trim().is_empty() {
                kept("a comment between it and the item");
                continue;
            }
            let (kind, sib_end) = if src.is(close + 1, TokenKind::Pound) && src.is(close + 2, TokenKind::OpenBracket) && src.pair[close + 2] != NONE {
                ("attribute_item", src.pair[close + 2])
            } else {
                match src.s(name_at) {
                    "struct" => ("struct_item", item_b),
                    "enum" => ("enum_item", item_b),
                    _ => ("union_item", item_b),
                }
            };
            let sibling = &src.text[next_start..src.toks[sib_end].end];
            edit_for(scan, "attribute_item", i, close, sibling).map(|mut e| {
                e.expand = Some((kind, src.toks[sib_end].end));
                e
            })
        };
        match edit {
            Ok(e) => {
                plan.edits.push((line, e));
                plan.done += 1;
            }
            Err(w) => plan.walls.push((line, w)),
        }
    }
}
