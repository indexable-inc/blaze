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
//! Values borrow their decoded text. Use raw strings for quotes and backslashes.
//! Cooked escapes and CR normalization would require new storage and are refused.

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
    Str(&'s str),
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
        while self.at < bytes.len() && bytes[self.at].is_ascii_whitespace() {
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
            b'"' | b'r' if b == b'"' || matches!(bytes.get(start + 1), Some(b'#' | b'"')) => {
                let raw = b == b'r';
                let mut quote = start + usize::from(raw);
                while bytes.get(quote) == Some(&b'#') {
                    quote += 1;
                }
                let hashes = quote - start - usize::from(raw);
                if hashes > 255 || bytes.get(quote) != Some(&b'"') {
                    return (Tok::Bad, start);
                }
                let mut i = quote + 1;
                while i < bytes.len() {
                    if bytes[i] == b'\r' || (!raw && bytes[i] == b'\\') {
                        return (Tok::Bad, i);
                    }
                    if bytes[i] == b'"' && bytes[i + 1..].starts_with(&bytes[quote - hashes..quote]) {
                        self.at = i + 1 + hashes;
                        return (Tok::Str(&self.text[quote + 1..i]), start);
                    }
                    i += 1;
                }
                (Tok::Bad, start)
            }
            b if b == b'_' || b.is_ascii_alphabetic() || b >= 0x80 => {
                let mut i = start;
                while i < bytes.len() && (bytes[i] == b'_' || bytes[i].is_ascii_alphanumeric() || bytes[i] >= 0x80) {
                    i += 1;
                }
                self.at = i;
                (Tok::Ident(&self.text[start..i]), start)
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
fn read<'s, S: Sink<'s>>(text: &'s str, sink: &mut S) -> Result<(S::Value, usize), ParseError> {
    let mut open: FixedVec<Opened<S::Value>, MOST_DEPTH> = FixedVec::new();
    let mut lexer = Lexer { text, at: 0 };
    loop {
        // A predicate.
        let (tok, at) = lexer.next();
        let mut value = match tok {
            Tok::Ident(name) => match lexer.peek() {
                Tok::Open => {
                    lexer.next();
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
                        lexer.next();
                        let empty = sink.start(fun);
                        sink.close(fun, empty, 0)
                    } else {
                        let opened = Opened { fun, count: 0, at, acc: sink.start(fun) };
                        open.push(opened).map_err(|_| ParseError::TooDeep { at })?;
                        continue;
                    }
                }
                Tok::Eq => {
                    lexer.next();
                    let (value, vat) = lexer.next();
                    let Tok::Str(value) = value else {
                        return Err(if value == Tok::End { ParseError::End { at: vat } } else { ParseError::Unexpected { at: vat } });
                    };
                    sink.atom(Atom::pair(name, value))
                }
                Tok::Ident(_) | Tok::Str(_) | Tok::Close | Tok::Comma | Tok::End | Tok::Bad => match name {
                    "true" => sink.constant(true),
                    "false" => sink.constant(false),
                    _ => sink.atom(Atom::flag(name)),
                },
            },
            Tok::End => return Err(ParseError::End { at }),
            Tok::Str(_) | Tok::Open | Tok::Close | Tok::Comma | Tok::Eq | Tok::Bad => {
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
                        lexer.next();
                        true
                    } else {
                        false
                    }
                }
                Tok::Close => true,
                Tok::End => return Err(ParseError::End { at }),
                Tok::Ident(_) | Tok::Str(_) | Tok::Open | Tok::Eq | Tok::Bad => {
                    return Err(ParseError::Unexpected { at });
                }
            };
            if !close {
                if fun == Fun::Not {
                    return Err(ParseError::NotArity { at: fat });
                }
                break;
            }
            open.pop();
            if fun == Fun::Not && count != 1 {
                return Err(ParseError::NotArity { at: fat });
            }
            value = sink.close(fun, acc, count);
        }
    }
}

/// [`read`] of a whole predicate: nothing but space may follow it.
fn read_whole<'s, S: Sink<'s>>(text: &'s str, sink: &mut S) -> Result<S::Value, ParseError> {
    let (value, end) = read(text, sink)?;
    check_end(text, end)?;
    Ok(value)
}

fn check_end(text: &str, end: usize) -> Result<(), ParseError> {
    let mut lexer = Lexer { text, at: end };
    match lexer.next() {
        (Tok::End, _) => Ok(()),
        (Tok::Ident(_) | Tok::Str(_) | Tok::Open | Tok::Close | Tok::Comma | Tok::Eq | Tok::Bad, at) => {
            Err(ParseError::Unexpected { at })
        }
    }
}

/// Emit one op per completed predicate, in postfix order.
struct Postfix<F>(F);

impl<'s, F: FnMut(Op<'s>)> Sink<'s> for Postfix<F> {
    type Value = ();

    fn start(&self, _: Fun) {}

    fn constant(&mut self, value: bool) {
        (self.0)(if value { Op::True } else { Op::False });
    }

    fn atom(&mut self, atom: Atom<'s>) {
        (self.0)(Op::Atom(atom));
    }

    fn fold(&self, _: Fun, _: (), _: ()) {}

    fn close(&mut self, fun: Fun, _: (), count: u32) {
        (self.0)(match fun {
            Fun::All => Op::All(count),
            Fun::Any => Op::Any(count),
            Fun::Not => Op::Not,
        });
    }
}

/// The predicate's value where `has` says which atoms are set.
struct Holds<F>(F);

impl<'s, F: Fn(Atom<'s>) -> bool> Sink<'s> for Holds<F> {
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

/// The one atom a predicate is, if it is one: every function and constant is `None`.
struct Lone;

impl<'s> Sink<'s> for Lone {
    type Value = Option<Atom<'s>>;

    fn start(&self, _: Fun) -> Option<Atom<'s>> {
        None
    }

    fn constant(&mut self, _: bool) -> Option<Atom<'s>> {
        None
    }

    fn atom(&mut self, atom: Atom<'s>) -> Option<Atom<'s>> {
        Some(atom)
    }

    fn fold(&self, _: Fun, _: Option<Atom<'s>>, _: Option<Atom<'s>>) -> Option<Atom<'s>> {
        None
    }

    fn close(&mut self, _: Fun, _: Option<Atom<'s>>, _: u32) -> Option<Atom<'s>> {
        None
    }
}

/// Parses one predicate at the start of `text` into `arena` and returns it with the byte offset
/// after it, so `cfg_attr(pred, attrs)` can take its first argument.
pub fn parse_prefix<'s, 'a>(arena: Arena<'a>, text: &'s str) -> Result<(Expr<'s, 'a>, usize), ParseError> {
    // A caller may have only a fixed stack arena. Count with the same grammar, then
    // fill the final slice directly so no growth buffers compete with it for space.
    let mut len = 0usize;
    let ((), end) = read(text, &mut Postfix(|_: Op<'s>| len += 1))?;
    let ops = arena.try_put_iter((0..len).map(|_| Op::False))?;
    let mut at = 0usize;
    read(text, &mut Postfix(|op: Op<'s>| {
        ops[at] = op;
        at += 1;
    }))?;
    Ok((Expr { ops }, end))
}

/// Parses a whole predicate into `arena`: nothing but space may follow it.
pub fn parse<'s, 'a>(arena: Arena<'a>, text: &'s str) -> Result<Expr<'s, 'a>, ParseError> {
    let (expr, end) = parse_prefix(arena, text)?;
    check_end(text, end)?;
    Ok(expr)
}

/// Whether the whole predicate `text` holds where `has` says which atoms are set, read in one
/// pass with no allocation: the one evaluation of a predicate over a plain list of atoms (a
/// target's `--print cfg`, a config's `target.'cfg(..)'` table matched against it), where
/// [`lower`] is the one over a space. A predicate that does not parse is the error naming where.
pub fn holds<'s>(text: &'s str, has: impl Fn(Atom<'s>) -> bool) -> Result<bool, ParseError> {
    read_whole(text, &mut Holds(has))
}

/// The one atom the whole predicate `text` is, when it is a lone `name` or `name = "value"` (a
/// rustc `--cfg` spec); `None` for `true`, `false` or any `all`/`any`/`not`. No allocation.
pub fn lone_atom(text: &str) -> Result<Option<Atom<'_>>, ParseError> {
    read_whole(text, &mut Lone)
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
    // The stack never holds more than the ops: sized once, it never grows.
    let mut stack = LinearGuard::new(
        CompactVec::<Cond>::try_with_capacity(expr.ops.len())?,
        move |v: CompactVec<Cond>| v.drop_with(alloc),
    );
    for (at, op) in expr.ops.iter().enumerate() {
        match *op {
            Op::True => stack.push(Cond::TRUE),
            Op::False => stack.push(Cond::FALSE),
            Op::Atom(atom) => match space.atom(package, atom) {
                Some(var) => {
                    let c = bdd.var(arena, var)?;
                    stack.push(c);
                }
                None => {
                    let key = absent_key(package, atom);
                    absent.try_push(key).map_err(|r| CondError::Alloc(r.why))?;
                    stack.push(Cond::FALSE);
                }
            },
            Op::Not => {
                let Some(c) = stack.pop() else { return Err(CondError::MalformedExpr { at }) };
                stack.push(c.not());
            }
            Op::All(n) | Op::Any(n) => {
                let all = matches!(op, Op::All(_));
                let n = usize::try_from(n).map_err(|_| CondError::MalformedExpr { at })?;
                if stack.len() < n {
                    return Err(CondError::MalformedExpr { at });
                }
                // Pop the deepest variables first. Folding a flat list in
                // ascending variable order rebuilds every prefix, costing
                // quadratic nodes even though the final diagram is linear.
                let base = stack.len() - n;
                stack.as_mut_slice()[base..].sort_unstable_by_key(|&c| (bdd.level_of(c), c));
                let mut acc = if all { Cond::TRUE } else { Cond::FALSE };
                for _ in 0..n {
                    let Some(c) = stack.pop() else { return Err(CondError::MalformedExpr { at }) };
                    acc = if all { bdd.and(arena, acc, c)? } else { bdd.or(arena, acc, c)? };
                }
                stack.push(acc);
            }
        }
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
