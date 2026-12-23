//! Rust's cfg predicates: `name`, `name = "value"`, `all(..)`, `any(..)`, `not(..)`, `true`,
//! `false`, held in postfix ([`Expr`]) and lowered to a [`Cond`] over a [`Space`].
//!
//! An atom the space does not hold is constant false, as Rust treats an unset cfg; [`lower`]
//! hands back each such atom's [`VarKey`], because a record that folded one read it (its
//! absence) and must list it (conditions.md, "Absent atoms").
//!
//! One reader of the grammar ([`read`]) feeds a [`Sink`]: the postfix ops in the task's arena
//! ([`parse`]), or a value with no allocation at all ([`holds`], [`lone_atom`]), so a caller that
//! only asks whether a predicate holds over a list of atoms needs no arena.
//! [`parse_cfg`] borrows unchanged values and stores transformed text in the arena.
//! [`parse`] and [`lone_atom`] require values that can outlive any scratch storage.

#![blaze::sans_io]

use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, Arena, DropWith, FixedVec, LinearGuard, planted::Planted};

use crate::bdd::{Cond, PlantedBdd};
use crate::error::{CondError, ParseError};
use crate::plant::CondPlant;
use crate::space::{Atom, NameParts, Space, VarKey};

/// One step of a predicate in postfix.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op<'s> {
    True,
    False,
    Atom(Atom<'s>),
    /// The negation of the one operand before it.
    Not,
    /// The conjunction of the `n` operands before it (`all()` is true).
    All(u32),
    /// The disjunction of the `n` operands before it (`any()` is false).
    Any(u32),
}

/// A cfg predicate in postfix, borrowing its atoms' text; the ops are finished, in the arena.
#[derive(Clone, Copy, Debug)]
pub struct Expr<'s, 'a> {
    pub ops: &'a [Op<'s>],
}

/// The deepest nesting [`parse`] takes (rule 18).
pub const MOST_DEPTH: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fun {
    All,
    Any,
    Not,
}

/// A token of the predicate grammar.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tok<'s> {
    Ident(&'s str),
    Quote,
    Open,
    Close,
    Comma,
    Eq,
    End,
    Bad,
}

struct Lexer<'s> {
    text: &'s str,
    at: usize,
}

impl<'s> Lexer<'s> {
    fn skip_space(&mut self) {
        let bytes = self.text.as_bytes();
        while bytes.get(self.at).is_some_and(u8::is_ascii_whitespace) {
            self.at += 1;
        }
    }

    /// The next token and where it starts.
    fn next(&mut self) -> (Tok<'s>, usize) {
        self.skip_space();
        let bytes = self.text.as_bytes();
        let start = self.at;
        let Some(&b) = bytes.get(start) else { return (Tok::End, start) };
        let one = |lexer: &mut Lexer<'s>, tok| {
            lexer.at += 1;
            (tok, start)
        };
        match b {
            b'(' => one(self, Tok::Open),
            b')' => one(self, Tok::Close),
            b',' => one(self, Tok::Comma),
            b'=' => one(self, Tok::Eq),
            b'"' | b'r' if b == b'"' || matches!(bytes.get(start + 1), Some(b'#' | b'"')) => (Tok::Quote, start),
            b if b == b'_' || b.is_ascii_alphabetic() || b >= 0x80 => {
                let Some(rest) = self.text.get(start..) else { return (Tok::Bad, start) };
                let mut chars = rest.chars();
                let Some(first) = chars.next() else { return (Tok::Bad, start) };
                if first != '_' && !first.is_alphabetic() {
                    return (Tok::Bad, start);
                }
                let mut end = start + first.len_utf8();
                for c in chars {
                    if c != '_' && !c.is_alphanumeric() {
                        break;
                    }
                    end += c.len_utf8();
                }
                let Some(name) = self.text.get(start..end) else { return (Tok::Bad, start) };
                if name == "_" {
                    return (Tok::Bad, start);
                }
                self.at = end;
                (Tok::Ident(name), start)
            }
            _ => (Tok::Bad, start),
        }
    }

    fn peek(&mut self) -> Tok<'s> {
        let at = self.at;
        let (tok, _) = self.next();
        self.at = at;
        tok
    }
}

/// A literal starts at `at`. Walk from the opening quote to the matching
/// delimiter, so escape validation and token boundaries cannot disagree.
#[derive(Clone, Copy)]
struct Literal<'s> {
    text: &'s str,
    at: usize,
}

impl<'s> Literal<'s> {
    fn walk(self, mut push: impl FnMut(char)) -> Result<(&'s str, usize), ParseError> {
        let Self { text, at } = self;
        let bytes = text.as_bytes();
        let raw = bytes.get(at) == Some(&b'r');
        let start = at + usize::from(raw);
        let mut quote = start;
        while bytes.get(quote) == Some(&b'#') {
            quote += 1;
        }
        if quote - start > 255 || bytes.get(quote) != Some(&b'"') {
            return Err(ParseError::InvalidDelimiter { at });
        }
        let hashes = text.get(start..quote).ok_or(ParseError::InvalidDelimiter { at })?;
        let mut chars = text.get(quote + 1..).ok_or(ParseError::InvalidDelimiter { at })?.chars();
        while let Some(c) = chars.next() {
            let pos = text.len() - chars.as_str().len() - c.len_utf8();
            match c {
                '"' if chars.as_str().starts_with(hashes) => {
                    let body = text.get(quote + 1..pos).ok_or(ParseError::InvalidDelimiter { at })?;
                    return Ok((body, pos + 1 + hashes.len()));
                }
                '\r' => {
                    if chars.next() != Some('\n') {
                        return Err(ParseError::BareCarriageReturn { at: pos });
                    }
                    push('\n');
                }
                '\\' if !raw => {
                    let rest = chars.as_str();
                    if rest.starts_with('\n') || rest.starts_with("\r\n") {
                        // Skip only paired CRLFs. A bare CR still needs the
                        // same diagnostic as elsewhere in the literal.
                        let mut tail = rest.trim_start_matches([' ', '\t', '\n']);
                        while let Some(after) = tail.strip_prefix("\r\n") {
                            tail = after.trim_start_matches([' ', '\t', '\n']);
                        }
                        chars = tail.chars();
                    } else {
                        push(escape(&mut chars).ok_or(ParseError::InvalidEscape { at: pos })?);
                    }
                }
                other => push(other),
            }
        }
        Err(ParseError::UnterminatedString { at })
    }

    /// Replay a validated literal into the exact byte count from the first walk.
    fn write<'b>(self, out: &'b mut [u8]) -> Result<&'b str, ParseError> {
        let mut remaining = Some(&mut *out);
        let _literal = self.walk(|c| {
            remaining = remaining.take().and_then(|tail| {
                let len = c.len_utf8();
                let _encoded = c.encode_utf8(tail.get_mut(..len)?);
                tail.get_mut(len..)
            });
        })?;
        if !matches!(remaining, Some(rest) if rest.is_empty()) {
            return Err(ParseError::NeedsArena { at: self.at });
        }
        // Decoded byte offsets need not match the escaped source. Name the literal itself.
        let Ok(value) = core::str::from_utf8(out) else { return Err(ParseError::InvalidEscape { at: self.at }) };
        Ok(value)
    }
}

/// Same escape alphabet as parser::unescape, below the parser dependency layer.
fn escape(chars: &mut core::str::Chars<'_>) -> Option<char> {
    match chars.next()? {
        c @ ('"' | '\'' | '\\') => Some(c),
        'n' => Some('\n'),
        'r' => Some('\r'),
        't' => Some('\t'),
        '0' => Some('\0'),
        'x' => {
            let high = chars.next()?.to_digit(16)?;
            let low = chars.next()?.to_digit(16)?;
            char::from_u32(high * 16 + low).filter(char::is_ascii)
        }
        'u' if chars.next()? == '{' => {
            let mut value = chars.next()?.to_digit(16)?;
            let mut digits = 1;
            loop {
                match chars.next()? {
                    '}' => return char::from_u32(value),
                    '_' => {}
                    c if digits < 6 => {
                        value = value * 16 + c.to_digit(16)?;
                        digits += 1;
                    }
                    _ => return None,
                }
            }
        }
        _ => None,
    }
}

/// What [`read`] makes of a predicate as it reads it. Each completed predicate is a `Value`;
/// an `all`/`any`/`not` folds its operands' values into one, in order, and is closed over them.
trait Sink<'s> {
    type Value: Copy;
    /// What `fun` holds before its first operand.
    fn start(&self, fun: Fun) -> Self::Value;
    /// `true` or `false`.
    fn constant(&mut self, value: bool) -> Self::Value;
    /// `name` or `name = "value"`.
    fn atom(&mut self, atom: Atom<'s>) -> Self::Value;
    /// A transformed value when this pass has no arena for its text.
    fn without_storage(&mut self, name: &'s str, literal: Literal<'s>, len: usize) -> Result<Self::Value, ParseError>;
    /// `acc` with one more operand of `fun`.
    fn fold(&self, fun: Fun, acc: Self::Value, operand: Self::Value) -> Self::Value;
    /// `fun` closed over its `count` operands, folded into `acc`.
    fn close(&mut self, fun: Fun, acc: Self::Value, count: u32) -> Self::Value;
}

/// An `all`/`any`/`not` still open: where it starts, its operands so far and their fold.
#[derive(Clone, Copy)]
struct Opened<V> {
    fun: Fun,
    count: u32,
    at: usize,
    acc: V,
}

/// Reads one predicate at the start of `text` into `sink`: its value and the byte offset after
/// it. The one reader of the grammar; its open functions are a fixed stack of [`MOST_DEPTH`].
fn read<'s, S: Sink<'s>>(text: &'s str, sink: &mut S, strings: Option<Arena<'s>>) -> Result<(S::Value, usize), ParseError> {
    let mut open: FixedVec<Opened<S::Value>, MOST_DEPTH> = FixedVec::new();
    let mut lexer = Lexer { text, at: 0 };
    loop {
        // A predicate.
        let (tok, at) = lexer.next();
        let mut value = match tok {
            Tok::Ident(name) => match lexer.peek() {
                Tok::Open => {
                    let _token = lexer.next();
                    let fun = match name {
                        "all" => Fun::All,
                        "any" => Fun::Any,
                        "not" => Fun::Not,
                        _ => return Err(ParseError::UnknownFunction { at }),
                    };
                    if open.len() >= MOST_DEPTH {
                        return Err(ParseError::TooDeep { at });
                    }
                    // `all()` and `any()`: closed at once.
                    if lexer.peek() == Tok::Close {
                        if fun == Fun::Not {
                            return Err(ParseError::NotArity { at });
                        }
                        let _token = lexer.next();
                        let empty = sink.start(fun);
                        sink.close(fun, empty, 0)
                    } else {
                        let opened = Opened { fun, count: 0, at, acc: sink.start(fun) };
                        open.push(opened).map_err(|full| ParseError::TooDeep { at: full.value.at })?;
                        continue;
                    }
                }
                Tok::Eq => {
                    let _token = lexer.next();
                    let (value, vat) = lexer.next();
                    if value != Tok::Quote {
                        return Err(if value == Tok::End { ParseError::End { at: vat } } else { ParseError::Unexpected { at: vat } });
                    }
                    let literal = Literal { text, at: vat };
                    let mut len = 0;
                    let (body, end) = literal.walk(|c| len += c.len_utf8())?;
                    lexer.at = end;
                    // Every escape and CRLF strictly shortens the UTF-8 encoding.
                    if len == body.len() {
                        sink.atom(Atom::pair(name, body))
                    } else if let Some(arena) = strings {
                        let out = arena.try_put_iter(core::iter::repeat_n(0u8, len))?;
                        sink.atom(Atom::pair(name, literal.write(out)?))
                    } else {
                        sink.without_storage(name, literal, len)?
                    }
                }
                Tok::Ident(_) | Tok::Quote | Tok::Close | Tok::Comma | Tok::End | Tok::Bad => match name {
                    "true" => sink.constant(true),
                    "false" => sink.constant(false),
                    _ => sink.atom(Atom::flag(name)),
                },
            },
            Tok::End => return Err(ParseError::End { at }),
            Tok::Quote | Tok::Open | Tok::Close | Tok::Comma | Tok::Eq | Tok::Bad => {
                return Err(ParseError::Unexpected { at });
            }
        };
        // After a complete predicate: fold it into the function it is an operand of, and close
        // what it completes.
        loop {
            let Some(top) = open.last_mut() else { return Ok((value, lexer.at)) };
            top.count = top.count.checked_add(1).ok_or(ParseError::Unexpected { at: lexer.at })?;
            top.acc = sink.fold(top.fun, top.acc, value);
            let Opened { fun, count, at: fat, acc } = *top;
            let (tok, at) = lexer.next();
            let close = match tok {
                Tok::Comma => {
                    if lexer.peek() == Tok::Close {
                        let _token = lexer.next();
                        true
                    } else {
                        false
                    }
                }
                Tok::Close => true,
                Tok::End => return Err(ParseError::End { at }),
                Tok::Ident(_) | Tok::Quote | Tok::Open | Tok::Eq | Tok::Bad => {
                    return Err(ParseError::Unexpected { at });
                }
            };
            if !close {
                if fun == Fun::Not {
                    return Err(ParseError::NotArity { at: fat });
                }
                break;
            }
            let _closed = open.pop().ok_or(ParseError::Unexpected { at })?;
            if fun == Fun::Not && count != 1 {
                return Err(ParseError::NotArity { at: fat });
            }
            value = sink.close(fun, acc, count);
        }
    }
}

/// [`read`] of a whole predicate: nothing but space may follow it.
fn read_whole<'s, S: Sink<'s>>(text: &'s str, sink: &mut S) -> Result<S::Value, ParseError> {
    let (value, end) = read(text, sink, None)?;
    check_end(text, end)?;
    Ok(value)
}

fn check_end(text: &str, end: usize) -> Result<(), ParseError> {
    let mut lexer = Lexer { text, at: end };
    match lexer.next() {
        (Tok::End, _) => Ok(()),
        (Tok::Ident(_) | Tok::Quote | Tok::Open | Tok::Close | Tok::Comma | Tok::Eq | Tok::Bad, at) => {
            Err(ParseError::Unexpected { at })
        }
    }
}

/// Emit one op per completed predicate, in postfix order.
enum Postfix<'s, 'out> {
    Count(&'out mut usize),
    Fill { ops: &'out mut [Op<'s>], at: usize },
}

impl<'s> Postfix<'s, '_> {
    fn emit(&mut self, op: Op<'s>) {
        match self {
            Self::Count(len) => **len += 1,
            Self::Fill { ops, at } => {
                if let Some(slot) = ops.get_mut(*at) {
                    *slot = op;
                }
                *at += 1;
            }
        }
    }
}

impl<'s> Sink<'s> for Postfix<'s, '_> {
    type Value = ();

    fn start(&self, _: Fun) {}

    fn constant(&mut self, value: bool) {
        self.emit(if value { Op::True } else { Op::False });
    }

    fn atom(&mut self, atom: Atom<'s>) {
        self.emit(Op::Atom(atom));
    }

    fn without_storage(&mut self, _: &'s str, literal: Literal<'s>, _: usize) -> Result<(), ParseError> {
        match self {
            Self::Count(count) => **count += 1,
            Self::Fill { .. } => return Err(ParseError::NeedsArena { at: literal.at }),
        }
        Ok(())
    }

    fn fold(&self, _: Fun, _: (), _: ()) {}

    fn close(&mut self, fun: Fun, _: (), count: u32) {
        self.emit(match fun {
            Fun::All => Op::All(count),
            Fun::Any => Op::Any(count),
            Fun::Not => Op::Not,
        });
    }
}

/// The predicate's value where `has` says which atoms are set.
struct Holds<F>(F);

impl<'s, F: for<'v> Fn(Atom<'v>) -> bool> Sink<'s> for Holds<F> {
    type Value = bool;

    /// `all()` is true and `any()` false; `not`'s one operand replaces what it starts with.
    fn start(&self, fun: Fun) -> bool {
        fun == Fun::All
    }

    fn constant(&mut self, value: bool) -> bool {
        value
    }

    fn atom(&mut self, atom: Atom<'s>) -> bool {
        (self.0)(atom)
    }

    fn without_storage(&mut self, name: &'s str, literal: Literal<'s>, len: usize) -> Result<bool, ParseError> {
        let mut scratch = [0u8; 16384];
        let out = scratch.get_mut(..len).ok_or(ParseError::NeedsArena { at: literal.at })?;
        Ok((self.0)(Atom::pair(name, literal.write(out)?)))
    }

    fn fold(&self, fun: Fun, acc: bool, operand: bool) -> bool {
        match fun {
            Fun::All => acc && operand,
            Fun::Any => acc || operand,
            Fun::Not => operand,
        }
    }

    fn close(&mut self, fun: Fun, acc: bool, _: u32) -> bool {
        match fun {
            Fun::Not => !acc,
            Fun::All | Fun::Any => acc,
        }
    }
}

/// Only the outermost atom needs to borrow its value.
struct Lone;

#[derive(Clone, Copy)]
enum LoneVal<'s> {
    Atom(Atom<'s>),
    NeedsArena(usize),
    Compound,
}

impl<'s> Sink<'s> for Lone {
    type Value = LoneVal<'s>;

    fn start(&self, _: Fun) -> Self::Value {
        LoneVal::Compound
    }

    fn constant(&mut self, _: bool) -> Self::Value {
        LoneVal::Compound
    }

    fn atom(&mut self, atom: Atom<'s>) -> Self::Value {
        LoneVal::Atom(atom)
    }

    fn without_storage(&mut self, _: &'s str, literal: Literal<'s>, _: usize) -> Result<Self::Value, ParseError> {
        Ok(LoneVal::NeedsArena(literal.at))
    }

    fn fold(&self, _: Fun, _: Self::Value, _: Self::Value) -> Self::Value {
        LoneVal::Compound
    }

    fn close(&mut self, _: Fun, _: Self::Value, _: u32) -> Self::Value {
        LoneVal::Compound
    }
}

fn postfix<'s, 'a>(
    arena: Arena<'a>,
    text: &'s str,
    strings: Option<Arena<'s>>,
) -> Result<(Expr<'s, 'a>, usize), ParseError> {
    // A caller may have only a fixed stack arena. Count with the same grammar, then
    // fill the final slice directly so no growth buffers compete with it for space.
    let mut len = 0;
    let ((), end) = read(text, &mut Postfix::Count(&mut len), None)?;
    let ops = arena.try_put_iter(core::iter::repeat_n(Op::False, len))?;
    let mut fill = Postfix::Fill { ops: &mut *ops, at: 0 };
    let ((), filled_end) = read(text, &mut fill, strings)?;
    if filled_end != end || !matches!(fill, Postfix::Fill { at, .. } if at == len) {
        return Err(ParseError::Unexpected { at: end });
    }
    Ok((Expr { ops }, end))
}

/// Parse the first predicate of a cfg_attr, returning its end byte offset.
pub fn parse_prefix<'s, 'a: 's>(arena: Arena<'a>, text: &'s str) -> Result<(Expr<'s, 's>, usize), ParseError> {
    let short: Arena<'s> = Arena::of(arena.bump());
    postfix(short, text, Some(short))
}

/// Parse a whole predicate. Decoded values live as long as both the arena and source.
pub fn parse_cfg<'s, 'a: 's>(arena: Arena<'a>, text: &'s str) -> Result<Expr<'s, 's>, ParseError> {
    let (expr, end) = parse_prefix(arena, text)?;
    check_end(text, end)?;
    Ok(expr)
}

/// Source-only atoms for callers retaining values after the op arena is gone.
/// Use [`parse_cfg`] for strings requiring escape or newline decoding.
pub fn parse<'s, 'a>(arena: Arena<'a>, text: &'s str) -> Result<Expr<'s, 'a>, ParseError> {
    let (expr, end) = postfix(arena, text, None)?;
    check_end(text, end)?;
    Ok(expr)
}

/// Whether the whole predicate `text` holds where `has` says which atoms are set, read in one
/// pass with no allocation: the one evaluation of a predicate over a plain list of atoms (a
/// target's `--print cfg`, a config's `target.'cfg(..)'` table matched against it), where
/// [`lower`] is the one over a space. A predicate that does not parse is the error naming where.
/// Transformed values use up to 16 KiB of stack scratch per atom.
pub fn holds(text: &str, has: impl for<'s> Fn(Atom<'s>) -> bool) -> Result<bool, ParseError> {
    read_whole(text, &mut Holds(has))
}

/// The one atom the whole predicate `text` is, when it is a lone `name` or `name = "value"` (a
/// rustc `--cfg` spec); `None` for `true`, `false` or any `all`/`any`/`not`. No allocation.
pub fn lone_atom(text: &str) -> Result<Option<Atom<'_>>, ParseError> {
    match read_whole(text, &mut Lone)? {
        LoneVal::Atom(atom) => Ok(Some(atom)),
        LoneVal::NeedsArena(at) => Err(ParseError::NeedsArena { at }),
        LoneVal::Compound => Ok(None),
    }
}

/// `expr`'s condition over `space`, in `bdd`, for a crate of `package` (whose `feature = "x"`
/// atoms are its features). Each atom the space does not hold is false, and its key is pushed
/// to `absent`.
pub fn lower<'a>(
    arena: Arena<'a>,
    expr: &Expr<'_, '_>,
    space: &Space<'_>,
    package: &str,
    bdd: &mut PlantedBdd<'a, impl Planted<CondPlant>>,
    absent: &mut CompactVec<VarKey>,
) -> Result<Cond, CondError> using alloc: Alloc<'_> {
    // Long postfix expressions can have a small stack. Grow only as operands accumulate.
    let mut stack = LinearGuard::new(
        CompactVec::<Cond>::try_with_capacity(expr.ops.len().min(256))?,
        move |v: CompactVec<Cond>| v.drop_with(alloc),
    );
    for (at, op) in expr.ops.iter().enumerate() {
        let value = match *op {
            Op::True => Cond::TRUE,
            Op::False => Cond::FALSE,
            Op::Atom(atom) => match space.atom(package, atom) {
                Some(var) => bdd.var(arena, var)?,
                None => {
                    let key = absent_key(package, atom);
                    absent.try_push(key).map_err(|r| CondError::Alloc(r.why))?;
                    Cond::FALSE
                }
            },
            Op::Not => {
                let Some(c) = stack.pop() else { return Err(CondError::MalformedExpr { at }) };
                c.not()
            }
            Op::All(n) | Op::Any(n) => {
                let all = matches!(op, Op::All(_));
                let n = blaze_int::idx(n);
                // Pop the deepest variables first. Folding a flat list in
                // ascending variable order rebuilds every prefix, costing
                // quadratic nodes even though the final diagram is linear.
                let base = stack.len().checked_sub(n).ok_or(CondError::MalformedExpr { at })?;
                stack.as_mut_slice().get_mut(base..).ok_or(CondError::MalformedExpr { at })?
                    .sort_unstable_by_key(|&c| (bdd.level_of(c), c));
                let mut acc = if all { Cond::TRUE } else { Cond::FALSE };
                for _ in 0..n {
                    let Some(c) = stack.pop() else { return Err(CondError::MalformedExpr { at }) };
                    acc = if all { bdd.and(arena, acc, c)? } else { bdd.or(arena, acc, c)? };
                }
                acc
            }
        };
        stack.try_push(value).map_err(|r| CondError::Alloc(r.why))?;
    }
    match (stack.pop(), stack.is_empty()) {
        (Some(c), true) => Ok(c),
        (None, _) | (Some(_), false) => Err(CondError::MalformedExpr { at: expr.ops.len() }),
    }
}

/// The key an absent atom would have.
fn absent_key(package: &str, atom: Atom<'_>) -> VarKey {
    if let ("feature", Some(feature)) = (atom.name, atom.value) {
        NameParts::feature(package, feature).key()
    } else {
        NameParts::atom(atom).key()
    }
}
