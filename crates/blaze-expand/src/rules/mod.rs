//! `macro_rules!` and `macro`: blaze's own matcher and transcriber over the portable
//! [`TokenStream`].
//!
//! Rust's rules for declarative macros are the specification (the Reference's "Macros By
//! Example", rustc's `mbe`); the design is this crate's. A definition is compiled once
//! ([`compile`]) into a [`Program`]: per arm, a flat array of matcher locations (the fixed
//! tokens to compare, the fragments to parse, repetitions with their separators, each with its
//! jump targets) and a flat array of template operations, every token named by its index in the
//! definition. A call is then one run of the program over the call's tokens ([`expand`]):
//!
//! - the arms whose first fixed token cannot start the input are not tried
//!   ([`First`]), so most calls try one arm;
//! - matching (`matcher`) is rustc's position-set matcher run on explicit lists, and
//!   transcription (`transcribe`) runs on an explicit stack straight into the expansion, so
//!   neither recurses on the input or the template;
//! - every step is counted and every nesting is bounded: past a bound the call is refused with
//!   [`ExpandError::RulesBound`], naming the macro and the call (rules 18, 19);
//! - the matcher's lists live in the call's task frame, and the output is written once, in the
//!   expansion's allocator.
//!
//! When no arm matches, every arm of the call's style is matched again with the error
//! bookkeeping rustc's `failed_to_match_macro` does, so a call that expands pays nothing for it.

mod copy;
mod dispatch;
mod failure;
mod input;
mod linear;
mod matcher;
#[cfg(test)]
mod oracle_tests;

pub(crate) use input::{LOOKAHEAD, consumed, words_of};
mod transcribe;

use crate::atoms::wide;
use crate::frame::{Frame, Tag, task};
use blaze_own::{Alloc, DropWith};
use blaze_own::cap::Vec as CapVec;
use crate::guarded::{Guarded, guard};
use core::cmp::Reverse;
use core::fmt::{self, Write as _};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::{
    call::CallKind,
    def::{MacroDefinition, MacroKind},
    error::{ExpandError, RulesLimit, Stream, StreamError, Table},
    expand::Out,
    expansion::{Diagnostic, TokenOrigin},
    key::call_key,
    tokens::{Ctx, Delim, Edition, Ident, LitKind, Raw, Spacing, Token, TokenKind, TokenStream, Transparency, WholeText},
};

// Both matchers own nested columns. The vector's drain guards the remaining
// elements and the backing buffer separately if an element unwinds.
struct Elements<'a, T: DropWith<Alloc<'a>>>(CapVec<T>, Alloc<'a>);

impl<'a, T: DropWith<Alloc<'a>>> Drop for Elements<'a, T> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.0, CapVec::new()).drop_with_alloc_elems(self.1);
    }
}

/// No index: the end of a list, an unbound binder, no separator.
pub(crate) const NONE: u32 = u32::MAX;

/// How many positions the matcher may process, and template operations the transcriber may run,
/// in one call, every arm and the error pass together: rule 18's bound. rustc has none; a call
/// that passes it is refused, never cut short.
pub(crate) const STEP_BOUND: u64 = 1 << 26;

/// How deep the input's groups may nest under the matcher, and the template's groups and
/// repetitions under the transcriber.
const DEPTH_BOUND: usize = 1024;
/// A repetition of this length or longer is refused before it is written.
const REP_LIMIT: u32 = 65536;

/// The bit of a [`DefTok`] that says it is of the parameters of `macro m(params)`.
const PARAMS: u32 = 1 << 31;

/// A token of the definition: its index in the body, or with [`PARAMS`] in the parameters.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct DefTok(u32);

impl DefTok {
    fn at(self) -> usize {
        wide(self.0 & !PARAMS)
    }

    /// The origin of a token copied from the definition.
    pub(crate) fn origin(self) -> TokenOrigin {
        match self.0 & PARAMS {
            0 => TokenOrigin::Def(self.0),
            _ => TokenOrigin::Params(self.0 & !PARAMS),
        }
    }
}

/// The definition's token streams, read by [`DefTok`].
#[derive(Clone, Copy)]
pub(crate) struct Def<'d> {
    pub(crate) body: &'d TokenStream<'d>,
    pub(crate) params: Option<&'d TokenStream<'d>>,
}

impl<'d> Def<'d> {
    pub(crate) fn of(def: &'d MacroDefinition<'d>) -> Def<'d> {
        Def { body: def.body(), params: def.params() }
    }

    fn source(self, tok: DefTok) -> Option<(&'d TokenStream<'d>, &'d Token)> {
        let stream = if tok.0 & PARAMS == 0 { self.body } else { self.params? };
        Some((stream, stream.tokens().get(tok.at())?))
    }

    pub(crate) fn kind(self, tok: DefTok) -> TokenKind {
        // A missing token is outside the level, just like the input view's end.
        self.source(tok).map_or(TokenKind::Close(Delim::Invisible), |(_, token)| token.kind)
    }

    pub(crate) fn text(self, tok: DefTok) -> &'d str {
        self.source(tok).map_or("", |(stream, token)| stream.text_of(token))
    }

    pub(crate) fn whole(self, tok: DefTok) -> WholeText<'d> {
        WholeText::of(self.text(tok))
    }

    pub(crate) fn edition(self, tok: DefTok) -> Edition {
        self.source(tok).map_or(Edition::E2021, |(stream, token)| stream.edition_of(token.ctx))
    }

    /// The character of a punctuation token; `'\0'` for any other.
    pub(crate) fn char(self, tok: DefTok) -> char {
        match self.kind(tok) {
            TokenKind::Punct { char, .. } => char,
            TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Open(_)
            | TokenKind::Close(_) => '\0',
        }
    }

    /// Hash exactly the text and nontransparent marks that `same_name` compares. A context
    /// index is local to one stream, and roots of different editions still compare equal.
    fn name_hash(self, name: DefTok) -> u64 {
        let mut hash = Ident(self.text(name)).hash(0xcbf2_9ce4_8422_2325);
        let Some((stream, token)) = self.source(name) else { return hash };
        let mut ctx = token.ctx;
        while let Some(mark) = opaque_node(stream, &mut ctx) {
            hash = crate::tokens::hash_bytes(hash, &crate::tokens::hash_mark(mark).to_le_bytes());
        }
        hash
    }

    /// Whether two metavariable names are one name: the same text, and the same context once
    /// transparent marks are skipped (rustc's `MacroRulesNormalizedIdent`).
    fn same_name(self, a: DefTok, b: DefTok) -> bool {
        if Ident(self.text(a)) != Ident(self.text(b)) {
            return false;
        }
        let (Some((sa, a)), Some((sb, b))) = (self.source(a), self.source(b)) else { return false };
        let (mut ca, mut cb) = (a.ctx, b.ctx);
        loop {
            let na = opaque_node(sa, &mut ca);
            let nb = opaque_node(sb, &mut cb);
            match (na, nb) {
                (None, None) => return true,
                (Some(x), Some(y)) if x == y => {}
                (Some(_), Some(_) | None) | (None, Some(_)) => return false,
            }
        }
    }
}

/// The next mark of `ctx`'s chain that is not transparent, `ctx` moved to its parent; `None` at
/// the root.
fn opaque_node(stream: &TokenStream<'_>, ctx: &mut Ctx) -> Option<crate::tokens::Mark> {
    while let Some(node) = stream.node(*ctx) {
        *ctx = node.parent;
        if node.mark.transparency != Transparency::Transparent {
            return Some(node.mark);
        }
    }
    None
}

/// A metavariable's fragment specifier, as the edition of its `$name:spec` reads it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Frag {
    Path,
    Ty,
    /// `pat` from edition 2021: top-level or-patterns.
    Pat,
    /// `pat_param`, and `pat` before 2021.
    PatParam,
    Stmt,
    Block,
    Meta,
    Item,
    Vis,
    /// `expr` from edition 2024: `_`, `const { .. }` and `let` too.
    Expr,
    /// `expr_2021`, and `expr` before 2024.
    Expr2021,
    Ident,
    Tt,
    Lifetime,
    Literal,
}

impl Frag {
    fn of(spec: &str, edition: Edition) -> Option<Frag> {
        Some(match spec {
            "path" => Frag::Path,
            "ty" => Frag::Ty,
            "pat" if edition >= Edition::E2021 => Frag::Pat,
            "pat" | "pat_param" => Frag::PatParam,
            "stmt" => Frag::Stmt,
            "block" => Frag::Block,
            "meta" => Frag::Meta,
            "item" => Frag::Item,
            "vis" => Frag::Vis,
            "expr" if edition >= Edition::E2024 => Frag::Expr,
            "expr" | "expr_2021" => Frag::Expr2021,
            "ident" => Frag::Ident,
            "tt" => Frag::Tt,
            "lifetime" => Frag::Lifetime,
            "literal" => Frag::Literal,
            _ => return None,
        })
    }
}

/// How many times a repetition may match.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum RepKind {
    /// `*`
    ZeroOrMore,
    /// `+`
    OneOrMore,
    /// `?`
    ZeroOrOne,
}

/// What a rule is called as: `attr(..)` and `derive(..)` rules, or the others.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Style {
    FnLike,
    Attr,
    Derive,
}

/// A repetition's separator.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Sep {
    Ident(DefTok),
    Literal(DefTok),
    /// Punctuation glued into one token: `len` tokens from `at`.
    Puncts { at: DefTok, len: u8 },
    /// `'name`: the quote and the name.
    Lifetime { quote: DefTok, name: DefTok },
}

/// A place in an arm's matcher: rustc's `MatcherLoc`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Loc {
    Literal(DefTok),
    Ident(DefTok),
    /// `$crate`, written at the `crate` token.
    Crate(DefTok),
    Punct { at: DefTok, len: u8 },
    /// `$name:spec`: `kind` `None` for a specifier no edition has, which no input matches.
    Var { binder: u32, kind: Option<Frag>, name: DefTok, spec: DefTok },
    /// A group of the pattern, which needs a group of the input with this delimiter. A visible
    /// group's `Open`, contents and `Close` follow; an invisible group's contents alone.
    Subtree(Delim),
    Open(Delim),
    Close(Delim),
    /// A repetition, `Program::reps[_]`; its body follows.
    RepStart(u32),
    /// The end of the body of `Program::reps[_]`.
    RepEnd(u32),
    Eof,
}

/// A repetition of a matcher.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Rep {
    /// The location of the body's first place.
    pub(crate) body: u32,
    /// The location after the repetition's `RepEnd`.
    pub(crate) after: u32,
    /// The binders of the body, nested ones too, in pattern order: `Program::rep_vars[_]`.
    pub(crate) vars: u32,
    pub(crate) vars_len: u32,
    /// `Program::seps[_]`, or [`NONE`].
    pub(crate) sep: u32,
    pub(crate) kind: RepKind,
}

/// A template operation. A group's or a repetition's body is the operations after it up to
/// its `end`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Op {
    /// An identifier or literal of the definition, copied.
    Tok(DefTok),
    Crate(DefTok),
    Puncts { at: DefTok, len: u8 },
    /// `$name`; in a pattern also its fragment specifier (`spec` [`NONE`] in a template).
    Var { binder: u32, kind: Option<Frag>, name: DefTok, spec: DefTok },
    Group { delim: Delim, open: DefTok, close: DefTok, end: u32 },
    Repeat { end: u32, sep: u32, kind: RepKind },
    /// `${ignore($name)}`
    Ignore { binder: u32, name: DefTok },
    /// `${index(depth)}`
    Index { depth: u32 },
    /// `${len(depth)}`
    Len { depth: u32 },
    /// `${count($name, depth)}`
    Count { binder: u32, name: DefTok, depth: u32 },
    /// `${concat(..)}`: `Program::concat[start..start + len]`, made at `func`.
    Concat { start: u32, len: u32, func: DefTok },
}

/// An element of `${concat(..)}`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ConcatElem {
    Literal(DefTok),
    Ident(DefTok),
    Var { binder: u32, name: DefTok },
}

/// What the first input token must be for an arm to match, read from its first location.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum First {
    /// Anything: a metavariable, a repetition.
    Any,
    /// No token.
    Empty,
    /// This identifier (raw or not), literal, or the first character of this punctuation.
    Token(DefTok),
    Crate,
    Group(Delim),
}

/// One arm (rule) of a definition.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Arm {
    pub(crate) style: Style,
    /// The matcher: `Program::locs[locs..]`, up to its `Eof`.
    pub(crate) locs: u32,
    /// The template: `Program::ops[ops..ops_end]`.
    pub(crate) ops: u32,
    pub(crate) ops_end: u32,
    /// Number of distinct names this matcher binds.
    pub(crate) binders: u32,
    /// Offset of this arm's binders in the linear matcher's tables.
    pub(crate) names: u32,
    pub(crate) first: First,
}

/// Why a definition's rules do not parse: rustc's and mbe's words.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum DefError {
    Message(&'static str),
    InvalidRepeat,
    EmptyRepetition,
}

impl fmt::Display for DefError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DefError::Message(text) => f.write_str(text),
            DefError::InvalidRepeat => f.write_str("invalid repeat"),
            DefError::EmptyRepetition => f.write_str("empty token tree in repetition"),
        }
    }
}

/// A definition compiled for its calls: every array flat and `Copy`, every token an index into
/// the definition, so it holds nothing of the machine and could be written as a record keyed by
/// the definition's content.
pub(crate) struct Program<'a> {
    dispatch: dispatch::Index<'a>,
    columns: Guarded<'a, ProgramColumns>,
    /// Number of binder slots across all arms.
    pub(crate) binder_count: u32,
    /// The first parse error; the arms before it are kept, as rustc keeps them.
    pub(crate) error: Option<DefError>,
    /// The matchers' nesting, for the linear matcher ([`linear::nest`]).
    pub(crate) nests: linear::Nests<'a>,
}

#[blaze::linear]
pub(crate) struct ProgramColumns {
    pub(crate) arms: CapVec<Arm>,
    pub(crate) locs: CapVec<Loc>,
    pub(crate) reps: CapVec<Rep>,
    pub(crate) rep_vars: CapVec<u32>,
    pub(crate) seps: CapVec<Sep>,
    pub(crate) ops: CapVec<Op>,
    pub(crate) concat: CapVec<ConcatElem>,
}

impl<'a> DropWith<Alloc<'a>> for ProgramColumns {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let _concat = guard(self.concat, alloc);
        let _ops = guard(self.ops, alloc);
        let _seps = guard(self.seps, alloc);
        let _rep_vars = guard(self.rep_vars, alloc);
        let _reps = guard(self.reps, alloc);
        let _locs = guard(self.locs, alloc);
        let _arms = guard(self.arms, alloc);
    }
}

impl core::ops::Deref for Program<'_> {
    type Target = ProgramColumns;

    fn deref(&self) -> &ProgramColumns {
        &self.columns.0
    }
}

pub use copy::{CopyPlant, rules_copy_plant};

/// Whether every call runs both matchers and compares them ([`rules_oracle`]).
static ORACLE: AtomicBool = AtomicBool::new(false);
static ORACLE_COUNTS: [AtomicU64; 5] = [const { AtomicU64::new(0) }; 5];

/// Turns the matchers' oracle on or off for the process: with it on, every arm a call tries
/// is matched by the linear matcher and by the position-set matcher, and the two are compared
/// (matched or not, every binding, the tokens written and the transcription's error).
pub fn rules_oracle(on: bool) {
    ORACLE.store(on, Ordering::Relaxed);
}

/// The oracle's counts since the process began: arms equal, arms different, arms left to the
/// exact mode, calls no arm matched (the exact mode makes their diagnostic), calls.
pub fn rules_oracle_counts() -> [u64; 5] {
    let [equal, different, exact, missed, calls] = &ORACLE_COUNTS;
    [equal, different, exact, missed, calls].map(|count| count.load(Ordering::Relaxed))
}

/// Compiles `def`, a `macro_rules!` or `macro`, in the definition's allocator.
pub(crate) fn compile<'d>(def: &'d MacroDefinition<'d>) -> Result<Program<'d>, ExpandError> {
    let body = def.body();
    let alloc = body.allocator();
    let mut program = Program {
        dispatch: dispatch::Index::new_in(alloc),
        columns: guard(ProgramColumns {
            arms: CapVec::new(),
            locs: CapVec::new(),
            reps: CapVec::new(),
            rep_vars: CapVec::new(),
            seps: CapVec::new(),
            ops: CapVec::new(),
            concat: CapVec::new(),
        }, alloc),
        binder_count: 0,
        error: None,
        nests: linear::Nests::new_in(alloc),
    };
    let refused = |bound| ExpandError::RulesBound {
        bound,
        def: def.content(),
        call: None,
    };
    // Bound the close tables and the derived program columns before either is allocated.
    crate::limit::check_table::<Op>(
        body.len(), def.params().map_or(0, |params| params.len()), Table::Tokens,
    )?;
    task(Tag::Expand, |frame| {
        let body_close = closes(body, Stream::Def, frame)?;
        let params_close = match def.params() {
            Some(params) => Some(closes(params, Stream::Params, frame)?),
            None => None,
        };
        let defs = Def::of(def);
        let mut c = Compiler {
            def: defs,
            program: &mut program,
            scratch: guard(CapVec::new(), Alloc::of(frame)),
            open: guard(CapVec::new(), Alloc::of(frame)),
            flat: guard(CapVec::new(), Alloc::of(frame)),
            declarations: guard(CapVec::new(), Alloc::of(frame)),
            binder_slots: guard(CapVec::new(), Alloc::of(frame)),
            body: Src { close: &body_close.0, base: 0 },
            params: params_close.as_ref().map(|close| Src { close: &close.0, base: PARAMS }),
            frame,
        };
        let result = match (def.kind(), c.params) {
            (MacroKind::Macro2, Some(params)) => c.macro2_simple(params),
            // astlog-ignore: expand-hand-extent (the macro language: a `macro` item's rule separators)
            (MacroKind::Macro2, None) => c.rules(&[';', ',']),
            (MacroKind::Rules | MacroKind::BuiltinFn(_) | MacroKind::BuiltinAttr(_)
            | MacroKind::BuiltinDerive(_) | MacroKind::ProcMacro { .. }, _) => c.rules(&[';']),
        };
        match result {
            Ok(()) => Ok(()),
            Err(Stop::Def(error)) => {
                c.program.error = Some(error);
                Ok(())
            }
            Err(Stop::Deep) => Err(refused(RulesLimit::Depth)),
            Err(Stop::BinderCapacity) => Err(StreamError::TooLarge { table: Table::Tokens }.into()),
        }
    })?;
    if program.error.is_none() && !program.dispatch.build(Def::of(def), &program.columns.0.arms) {
        return Err(StreamError::TooLarge { table: Table::Tokens }.into());
    }
    linear::nest(&mut program);
    Ok(program)
}

/// The high bit selects the stream and the all-ones value denotes a missing specifier.
fn check_def_len(source: Stream, len: usize) -> Result<(), ExpandError> {
    let limit = if source == Stream::Params { PARAMS - 1 } else { PARAMS };
    if len > wide(limit) {
        return Err(ExpandError::Stream {
            stream: Some(source),
            error: StreamError::TooLarge { table: Table::Tokens },
        });
    }
    Ok(())
}

/// For each token of `stream`, the index of its group's `Close` if it opens one, else [`NONE`].
fn closes<'f>(
    stream: &TokenStream<'_>,
    source: Stream,
    frame: &'f Frame,
) -> Result<Guarded<'f, CapVec<u32>>, ExpandError> {
    with alloc = Alloc::of(frame) {
        closes_in(stream, source)
    }
}

fn closes_in<'f>(
    stream: &TokenStream<'_>,
    source: Stream,
) -> Result<Guarded<'f, CapVec<u32>>, ExpandError> using alloc: Alloc<'f> {
    check_def_len(source, stream.len())?;
    let mut close = guard(CapVec::from_elem(NONE, stream.len()), alloc);
    let mut invalid = None;
    let unbalanced = stream.check_groups(|start, end| match close.0.get_mut(wide(start)) {
        Some(slot) => *slot = end,
        None => invalid = Some(start),
    });
    if let Some(token) = unbalanced.or(invalid) {
        return Err(ExpandError::Unbalanced { stream: source, token });
    }
    Ok(close)
}

/// What [`Compiler::next_op`] read: an operation to push, or a group or repetition already
/// pushed (at `at`) whose body `inner` is read next.
enum Next<'c> {
    Op(Op),
    Open { at: usize, inner: Cur<'c> },
}

/// Why compiling stopped: the definition's own error, a value of the program; or a nesting
/// past [`DEPTH_BOUND`], or a binder table that could not grow.
enum Stop {
    Def(DefError),
    Deep,
    BinderCapacity,
}

const INVALID_RULE: DefError = DefError::Message("invalid macro rule table");

impl From<DefError> for Stop {
    fn from(error: DefError) -> Stop {
        Stop::Def(error)
    }
}

/// One of the definition's streams: its close table and its [`DefTok`] bit.
#[derive(Clone, Copy)]
struct Src<'c> {
    close: &'c [u32],
    base: u32,
}

/// A cursor over one level of a definition stream: `at` up to `end`.
#[derive(Clone, Copy)]
struct Cur<'c> {
    src: Src<'c>,
    at: u32,
    end: u32,
}

impl Cur<'_> {
    fn tok(self) -> DefTok {
        DefTok(self.at | self.src.base)
    }

    fn is_empty(self) -> bool {
        self.at >= self.end
    }
}

enum Close {
    Group(Delim),
    Repeat { rep: u32, body: u32 },
}

struct FlatFrame {
    at: usize,
    to: usize,
    close: Option<Close>,
}

struct Compiler<'p, 'd, 'f> {
    def: Def<'d>,
    program: &'p mut Program<'d>,
    /// A pattern's operations while it is read, before they become matcher locations.
    scratch: Guarded<'f, CapVec<Op>>,
    /// Both walks drain their stacks on success. Reuse the frame storage across arms.
    open: Guarded<'f, CapVec<(Cur<'f>, usize)>>,
    flat: Guarded<'f, CapVec<FlatFrame>>,
    /// The current arm's names in declaration order. Cache hashes for table growth.
    declarations: Guarded<'f, CapVec<(DefTok, u64)>>,
    binder_slots: Guarded<'f, CapVec<u32>>,
    body: Src<'f>,
    params: Option<Src<'f>>,
    frame: &'f Frame,
}

/// Whether operations are read as a pattern or as a template.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Pattern,
    Template,
}

impl<'d, 'f> Compiler<'_, 'd, 'f> {
    fn kind(&self, c: Cur<'_>) -> Option<TokenKind> {
        (!c.is_empty()).then(|| self.def.kind(c.tok()))
    }

    fn text(&self, c: Cur<'_>) -> &'d str {
        self.def.text(c.tok())
    }

    /// Takes the next token tree; a group is skipped whole.
    fn next(&self, c: &mut Cur<'_>) -> Option<DefTok> {
        let kind = self.kind(*c)?;
        let tok = c.tok();
        c.at = match kind {
            TokenKind::Open(_) => c.src.close.get(wide(c.at))?.checked_add(1)?,
            TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. }
            | TokenKind::Close(_) => c.at + 1,
        };
        Some(tok)
    }

    /// Takes the next token tree if it is a group: its open token and a cursor over its inside.
    fn expect_group<'c>(&self, c: &mut Cur<'c>) -> Option<(DefTok, Cur<'c>)> {
        let open = c.at;
        let tok = self.next(c)?;
        match self.def.kind(tok) {
            TokenKind::Open(_) => {
                let close = *c.src.close.get(wide(open))?;
                Some((tok, Cur { src: c.src, at: open + 1, end: close }))
            }
            TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. }
            | TokenKind::Close(_) => None,
        }
    }

    /// Takes the next token tree, and says whether it was the punctuation `char`.
    fn expect_char(&self, c: &mut Cur<'_>, chars: &[char]) -> bool {
        match self.next(c) {
            Some(tok) => matches!(self.def.kind(tok), TokenKind::Punct { char, .. } if chars.contains(&char)),
            None => false,
        }
    }

    fn peek_ident(&self, c: Cur<'_>) -> Option<&'d str> {
        match self.kind(c)? {
            TokenKind::Ident { .. } => Some(self.text(c)),
            TokenKind::Open(_) | TokenKind::Literal { .. } | TokenKind::Punct { .. }
            | TokenKind::Close(_) => None,
        }
    }

    /// An identifier that is not `_` (`underscore` true: any identifier).
    fn expect_ident(&self, c: &mut Cur<'_>, underscore: bool) -> Option<DefTok> {
        let tok = self.next(c)?;
        match self.def.kind(tok) {
            TokenKind::Ident { .. } if underscore || self.def.text(tok) != "_" => Some(tok),
            TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. }
            | TokenKind::Open(_) | TokenKind::Close(_) => None,
        }
    }

    /// Glued punctuation at `c`: how many tokens, if the first is punctuation.
    fn glued(&self, c: Cur<'_>) -> Option<u8> {
        let len = glued_len(|at| self.kind(Cur { at, ..c }), c.at);
        (len > 0).then_some(len)
    }

    /// `macro_rules! { rules }` and `macro m { rules }`: rules, each followed by one of `seps`.
    fn rules(&mut self, seps: &[char]) -> Result<(), Stop> {
        let mut c = Cur { src: self.body, at: 0, end: crate::tokens::index(self.def.body.len()) };
        let mut error = None;
        while !c.is_empty() {
            if let Err(stop) = self.rule(&mut c) {
                match stop {
                    Stop::Def(e) => error = Some(e),
                    Stop::Deep | Stop::BinderCapacity => return Err(stop),
                }
                break;
            }
            if !self.expect_char(&mut c, seps) {
                if !c.is_empty() {
                    error = Some(DefError::Message(match seps.len() {
                        1 => "expected `;`",
                        _ => "expected `;` or `,` to delimit rules",
                    }));
                }
                break;
            }
        }
        // rustc checks each rule's pattern once all are read; the first refused replaces a
        // parse error.
        for arm in 0..self.program.arms.len() {
            if let Err(e) = self.validate(arm) {
                error = Some(e);
                break;
            }
        }
        match error {
            Some(e) => Err(Stop::Def(e)),
            None => Ok(()),
        }
    }

    /// `macro m(params) { body }`: one function-like rule.
    fn macro2_simple(&mut self, params: Src<'f>) -> Result<(), Stop> {
        let pattern = Cur { src: params, at: 0, end: crate::tokens::index(params.close.len()) };
        let template = Cur { src: self.body, at: 0, end: crate::tokens::index(self.def.body.len()) };
        self.scratch.0.clear();
        self.pattern(pattern, 0)?;
        self.finish_rule(Style::FnLike, template)?;
        self.validate(0).map_err(Stop::Def)
    }

    /// One rule: `[unsafe] [attr(args) | derive()] (pattern) => {template}`.
    fn rule(&mut self, c: &mut Cur<'f>) -> Result<(), Stop> {
        if self.peek_ident(*c) == Some("unsafe") {
            self.next(c);
        }
        let (style, args) = match self.peek_ident(*c) {
            Some("attr") => {
                self.next(c);
                let args = self.expect_group(c).ok_or(DefError::Message("expected `()`"))?;
                (Style::Attr, Some(args))
            }
            Some("derive") => {
                self.next(c);
                self.expect_group(c).ok_or(DefError::Message("expected `()`"))?;
                (Style::Derive, None)
            }
            Some(_) | None => (Style::FnLike, None),
        };
        let subtree = DefError::Message("expected subtree");
        let (item_open, lhs) = self.expect_group(c).ok_or(subtree)?;
        if !self.expect_char(c, &['=']) {
            return Err(DefError::Message("expected `=`").into());
        }
        // astlog-ignore: expand-hand-extent (the macro language: a rule's `=>`)
        if !self.expect_char(c, &['>']) {
            return Err(DefError::Message("expected `>`").into());
        }
        let (_, rhs) = self.expect_group(c).ok_or(subtree)?;
        self.scratch.0.clear();
        match args {
            None => self.pattern(lhs, 0)?,
            // An `attr(..)` rule matches one input of two parenthesized groups, the attribute's
            // arguments and the item, so its bindings from both are one match's: the item's
            // pattern is read first, as rustc reads it, and placed second.
            Some((args_open, args)) => {
                let item = self.group_op(item_open, lhs, 0)?;
                let item_ops = self.scratch.0.len() - item;
                let at = self.scratch.0.len();
                self.group_op(args_open, args, 0)?;
                // Move the args group before the item group, fixing the groups' ends.
                let moved = self.scratch.0.len() - at;
                let groups = self.scratch.0.get_mut(item..).ok_or(INVALID_RULE)?;
                groups.rotate_left(item_ops);
                let item_ops = crate::tokens::index(item_ops);
                let moved = crate::tokens::index(moved);
                let start = crate::tokens::index(item);
                for op in groups {
                    shift_end(op, item_ops, moved, start);
                }
            }
        }
        self.finish_rule(style, rhs)
    }

    /// Reads the group `open` with inside `inner` as a pattern group of `(..)`, appended to the
    /// scratch; gives where it starts.
    fn group_op(&mut self, open: DefTok, inner: Cur<'f>, depth: usize) -> Result<usize, Stop> {
        let at = self.scratch.0.len();
        let close = DefTok(inner.end | inner.src.base);
        with alloc = self.scratch.1 {
            self.scratch.0.push(Op::Group { delim: Delim::Paren, open, close, end: 0 });
        }
        self.pattern(inner, depth + 1)?;
        let end = crate::tokens::index(self.scratch.0.len());
        self.set_end(Mode::Pattern, at, end)?;
        Ok(at)
    }

    /// The pattern in the scratch and the template `rhs` as an arm.
    fn finish_rule(&mut self, style: Style, rhs: Cur<'f>) -> Result<(), Stop> {
        let names = self.program.binder_count;
        let locs = crate::tokens::index(self.program.locs.len());
        self.declarations.0.clear();
        self.binder_slots.0.clear();
        with alloc = self.program.columns.1 {
            self.flatten()?;
        }
        let binders = crate::tokens::index(self.declarations.0.len());
        self.program.binder_count += binders;
        with alloc = self.program.columns.1 {
            self.program.columns.0.locs.push(Loc::Eof);
        }
        let first = self.first(locs)?;
        let ops = crate::tokens::index(self.program.ops.len());
        self.template(rhs, 0)?;
        let ops_end = crate::tokens::index(self.program.ops.len());
        with alloc = self.program.columns.1 {
            self.program.columns.0.arms.push(Arm { style, locs, ops, ops_end, binders, names, first });
        }
        Ok(())
    }

    /// Number binders in flattened pattern order (including reordered attribute groups).
    fn declare(&mut self, name: DefTok) -> Result<u32, Stop> using alloc: Alloc<'_> {
        let def = self.def;
        let hash = def.name_hash(name);
        let rows = &mut self.declarations.0;
        let slots = &mut self.binder_slots.0;
        let at = crate::tokens::probe_row(
            slots,
            rows.len(),
            hash,
            |i| rows.get(i).map_or(0, |row| row.1),
            |i| matches!(rows.get(i), Some(&(decl, stored)) if stored == hash && def.same_name(decl, name)),
            alloc,
        );
        let slot = slots.get_mut(at).ok_or(Stop::BinderCapacity)?;
        if *slot != 0 {
            return Err(Stop::Def(DefError::Message("duplicate matcher binding")));
        }
        rows.push((name, hash));
        *slot = crate::tokens::index(rows.len());
        slot.checked_sub(1).ok_or(Stop::Def(INVALID_RULE))
    }

    /// Resolve each template reference as it is read, including inside `${concat(..)}`.
    fn binder(&self, name: DefTok) -> u32 {
        let slots = &self.binder_slots.0;
        if slots.is_empty() {
            return NONE;
        }
        let hash = self.def.name_hash(name);
        let at = crate::tokens::row_slot(slots, hash, |i| {
            matches!(self.declarations.0.get(i), Some(&(decl, stored)) if stored == hash && self.def.same_name(decl, name))
        });
        slots.get(at).map_or(NONE, |slot| slot.wrapping_sub(1))
    }

    /// The scratch's pattern operations as matcher locations.
    fn flatten(&mut self) -> Result<(), Stop> using alloc: Alloc<'_> {
        let mut storage = blaze_own::replace_linear(&mut self.flat, guard(CapVec::new(), Alloc::of(self.frame)));
        let stack = &mut storage.0;
        let mut repetitions = 0usize;
        with alloc = Alloc::of(self.frame) {
            stack.push(FlatFrame { at: 0, to: self.scratch.0.len(), close: None });
        }
        while let Some(top) = stack.last_mut() {
            if top.at >= top.to {
                let Some(done) = stack.pop() else { break };
                match done.close {
                    Some(Close::Group(delim)) => {
                        if delim != Delim::Invisible {
                            self.program.columns.0.locs.push(Loc::Close(delim));
                        }
                    }
                    Some(Close::Repeat { rep, body }) => {
                        repetitions -= 1;
                        self.program.columns.0.locs.push(Loc::RepEnd(rep));
                        let after = crate::tokens::index(self.program.locs.len());
                        let vars_end = crate::tokens::index(self.program.rep_vars.len());
                        let rep = self.program.columns.0.reps.get_mut(wide(rep)).ok_or(INVALID_RULE)?;
                        rep.body = body;
                        rep.after = after;
                        rep.vars_len = vars_end - rep.vars;
                    }
                    None => {}
                }
                continue;
            }
            let at = top.at;
            match *self.scratch.0.get(at).ok_or(INVALID_RULE)? {
                Op::Tok(tok) => {
                    self.program.columns.0.locs.push(match self.def.kind(tok) {
                        TokenKind::Literal { .. } => Loc::Literal(tok),
                        TokenKind::Ident { .. } | TokenKind::Open(_) | TokenKind::Close(_)
                        | TokenKind::Punct { .. } => Loc::Ident(tok),
                    });
                    top.at = at + 1;
                }
                Op::Crate(tok) => {
                    self.program.columns.0.locs.push(Loc::Crate(tok));
                    top.at = at + 1;
                }
                Op::Puncts { at: tok, len } => {
                    self.program.columns.0.locs.push(Loc::Punct { at: tok, len });
                    top.at = at + 1;
                }
                Op::Var { kind, name, spec, .. } => {
                    let binder = with alloc = Alloc::of(self.frame) {
                        self.declare(name)?
                    };
                    // Nested repetitions share slices of one declaration-order list.
                    if repetitions != 0 {
                        self.program.columns.0.rep_vars.push(binder);
                    }
                    self.program.columns.0.locs.push(Loc::Var { binder, kind, name, spec });
                    top.at = at + 1;
                }
                Op::Group { delim, end, .. } => {
                    self.program.columns.0.locs.push(Loc::Subtree(delim));
                    let visible = delim != Delim::Invisible;
                    if visible {
                        self.program.columns.0.locs.push(Loc::Open(delim));
                    }
                    top.at = wide(end);
                    with alloc = Alloc::of(self.frame) {
                        stack.push(FlatFrame { at: at + 1, to: wide(end), close: Some(Close::Group(delim)) });
                    }
                }
                Op::Repeat { end, sep, kind } => {
                    let rep = crate::tokens::index(self.program.reps.len());
                    let vars = crate::tokens::index(self.program.rep_vars.len());
                    repetitions += 1;
                    self.program.columns.0.reps.push(Rep { body: 0, after: 0, vars, vars_len: 0, sep, kind });
                    self.program.columns.0.locs.push(Loc::RepStart(rep));
                    let body = crate::tokens::index(self.program.locs.len());
                    top.at = wide(end);
                    with alloc = Alloc::of(self.frame) {
                        stack.push(FlatFrame { at: at + 1, to: wide(end), close: Some(Close::Repeat { rep, body }) });
                    }
                }
                Op::Ignore { .. }
                | Op::Index { .. }
                | Op::Len { .. }
                | Op::Count { .. }
                | Op::Concat { .. } => return Err(INVALID_RULE.into()),
            }
        }
        self.flat = storage;
        Ok(())
    }

    /// What the first input token must be for the matcher at `locs` to match.
    fn first(&self, locs: u32) -> Result<First, DefError> {
        Ok(match *self.program.locs.get(wide(locs)).ok_or(INVALID_RULE)? {
            Loc::Literal(tok) | Loc::Ident(tok) | Loc::Punct { at: tok, .. } => First::Token(tok),
            Loc::Crate(_) => First::Crate,
            Loc::Subtree(delim) if delim != Delim::Invisible => First::Group(delim),
            Loc::Eof => First::Empty,
            Loc::Var { .. } | Loc::Subtree(_) | Loc::Open(_) | Loc::Close(_)
            | Loc::RepStart(_) | Loc::RepEnd(_) => First::Any,
        })
    }

    /// rustc's check that no repetition of the arm's pattern can match no tokens.
    fn validate(&self, arm: usize) -> Result<(), DefError> {
        let start = wide(self.program.arms.get(arm).ok_or(INVALID_RULE)?.locs);
        let mut at = start;
        loop {
            match *self.program.locs.get(at).ok_or(INVALID_RULE)? {
                Loc::Eof => return Ok(()),
                Loc::RepStart(rep) => {
                    let rep = *self.program.reps.get(wide(rep)).ok_or(INVALID_RULE)?;
                    if rep.sep == NONE && self.empty_body(rep)? {
                        return Err(DefError::EmptyRepetition);
                    }
                }
                Loc::Literal(_) | Loc::Ident(_) | Loc::Crate(_) | Loc::Punct { .. }
                | Loc::Var { .. } | Loc::Subtree(_) | Loc::Open(_) | Loc::Close(_) | Loc::RepEnd(_) => {}
            }
            at += 1;
        }
    }

    /// Whether every top-level place of `rep`'s body is a `vis` or a repetition that may match
    /// nothing (an empty body too).
    fn empty_body(&self, rep: Rep) -> Result<bool, DefError> {
        let mut at = wide(rep.body);
        let end = wide(rep.after).checked_sub(1).ok_or(INVALID_RULE)?;
        while at < end {
            match *self.program.locs.get(at).ok_or(INVALID_RULE)? {
                Loc::Var { kind: Some(Frag::Vis), .. } => at += 1,
                Loc::RepStart(inner) => {
                    let inner = *self.program.reps.get(wide(inner)).ok_or(INVALID_RULE)?;
                    if inner.kind == RepKind::OneOrMore {
                        return Ok(false);
                    }
                    at = wide(inner.after);
                }
                Loc::Literal(_) | Loc::Ident(_) | Loc::Crate(_) | Loc::Punct { .. }
                | Loc::Var { .. } | Loc::Subtree(_) | Loc::Open(_) | Loc::Close(_)
                | Loc::RepEnd(_) | Loc::Eof => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Reads a pattern into the scratch.
    fn pattern(&mut self, c: Cur<'f>, depth: usize) -> Result<(), Stop> {
        self.read(c, Mode::Pattern, depth)
    }

    /// Reads a template into the program's operations.
    fn template(&mut self, c: Cur<'f>, depth: usize) -> Result<(), Stop> {
        self.read(c, Mode::Template, depth)
    }

    /// Reads the level `c`, `depth` deep, and every group and repetition in it, on an explicit
    /// stack of the levels open (so a definition's nesting costs the frame, not the thread's
    /// stack); past [`DEPTH_BOUND`] it stops.
    fn read(&mut self, c: Cur<'f>, mode: Mode, depth: usize) -> Result<(), Stop> {
        with alloc = Alloc::of(self.frame) {
            self.read_in(c, mode, depth)
        }
    }

    fn read_in(&mut self, mut c: Cur<'f>, mode: Mode, depth: usize) -> Result<(), Stop> using alloc: Alloc<'_> {
        if depth > DEPTH_BOUND {
            return Err(Stop::Deep);
        }
        // Each open level: the enclosing level's cursor after it, and its operation's index.
        loop {
            if c.is_empty() {
                let Some((outer, at)) = self.open.0.pop() else { return Ok(()) };
                let end = self.ops_len(mode);
                self.set_end(mode, at, end)?;
                c = outer;
                continue;
            }
            if mode == Mode::Pattern {
                if let Some(after) = self.doc_attr_end(c) {
                    c = after;
                    continue;
                }
            }
            match self.next_op(&mut c, mode)? {
                Next::Op(op) => {
                    self.push_op(mode, op);
                }
                Next::Open { at, inner } => {
                    if depth + self.open.0.len() + 1 > DEPTH_BOUND {
                        return Err(Stop::Deep);
                    }
                    self.open.0.push((c, at));
                    c = inner;
                }
            }
        }
    }

    /// A doc comment (`///`, `//!`, `/** */`, `/*! */`) written directly in a matcher matches
    /// nothing (konst 0.2.20's `__declare_string_cmp_fns!`), whereas an explicit
    /// `#[doc = r" attr"]` or `#[doc = "..."]` attribute — regardless of whitespace such as
    /// `# [ doc = r" attr" ]` — is real matcher tokens (ctor 1.0.13's `__parse_feature_input!`).
    ///
    /// `tokens::doc_comment` marks desugared doc comments with `LitKind::DocStrRaw(_)`; explicit
    /// attributes always lex to `LitKind::StrRaw(_)` / `LitKind::Str`. Gives the cursor after a
    /// desugared doc comment, `None` for an explicit attribute or anything else. A `$` fragment
    /// inside the brackets is not one: it binds.
    fn doc_attr_end(&self, c: Cur<'f>) -> Option<Cur<'f>> {
        let mut at = c;
        if !self.expect_char(&mut at, &['#']) {
            return None;
        }
        if matches!(self.kind(at), Some(TokenKind::Punct { char: '!', .. })) {
            self.next(&mut at);
        }
        if !matches!(self.kind(at), Some(TokenKind::Open(Delim::Bracket))) {
            return None;
        }
        let (_, mut inside) = self.expect_group(&mut at)?;
        let doc = self.expect_ident(&mut inside, false).map_or(false, |tok| self.def.text(tok) == "doc");
        let eq = doc && self.expect_char(&mut inside, &['=']);
        let lit = eq
            && matches!(
                self.next(&mut inside).map(|tok| self.def.kind(tok)),
                Some(TokenKind::Literal { kind: LitKind::DocStrRaw(_), .. })
            );
        (lit && inside.is_empty()).then_some(at)
    }

    fn push_op(&mut self, mode: Mode, op: Op) -> usize {
        match mode {
            Mode::Pattern => {
                with alloc = self.scratch.1 {
                    self.scratch.0.push(op);
                }
                self.scratch.0.len() - 1
            }
            Mode::Template => {
                with alloc = self.program.columns.1 {
                    self.program.columns.0.ops.push(op);
                }
                self.program.ops.len() - 1
            }
        }
    }

    fn ops_len(&self, mode: Mode) -> u32 {
        crate::tokens::index(match mode {
            Mode::Pattern => self.scratch.0.len(),
            Mode::Template => self.program.ops.len(),
        })
    }

    fn set_end(&mut self, mode: Mode, at: usize, end: u32) -> Result<(), DefError> {
        let op = match mode {
            Mode::Pattern => self.scratch.0.get_mut(at),
            Mode::Template => self.program.columns.0.ops.get_mut(at),
        }.ok_or(INVALID_RULE)?;
        match op {
            Op::Group { end: slot, .. } | Op::Repeat { end: slot, .. } => *slot = end,
            Op::Tok(_) | Op::Crate(_) | Op::Puncts { .. } | Op::Var { .. }
            | Op::Ignore { .. } | Op::Index { .. } | Op::Len { .. }
            | Op::Count { .. } | Op::Concat { .. } => return Err(INVALID_RULE),
        }
        Ok(())
    }

    /// Reads one operation at `c`; a group or a repetition is pushed itself and its body given
    /// back to read, any other operation is given back to push.
    fn next_op(&mut self, c: &mut Cur<'f>, mode: Mode) -> Result<Next<'f>, Stop> {
        let kind = self.kind(*c).ok_or(INVALID_RULE)?;
        let tok = c.tok();
        match kind {
            TokenKind::Punct { char: '$', .. } => {
                self.next(c);
                let Some(second) = self.kind(*c) else {
                    return Ok(Next::Op(Op::Puncts { at: tok, len: 1 }));
                };
                let second_tok = c.tok();
                match second {
                    TokenKind::Open(delim) => {
                        let (_, inner) = self.expect_group(c).ok_or(INVALID_RULE)?;
                        match delim {
                            Delim::Paren => {
                                let (sep, kind) = self.repeat_kind(c)?;
                                let at = self.push_op(mode, Op::Repeat { end: 0, sep, kind });
                                Ok(Next::Open { at, inner })
                            }
                            Delim::Brace => match mode {
                                Mode::Template => match self.metavar_expr(inner) {
                                    Some(op) => Ok(Next::Op(op)),
                                    None => {
                                        Err(DefError::Message("invalid metavariable expression").into())
                                    }
                                },
                                Mode::Pattern => Err(DefError::Message(
                                    "`${}` metavariable expressions are not allowed in matchers",
                                )
                                .into()),
                            },
                            Delim::Bracket | Delim::Invisible => Err(DefError::Message("expected `$()` repetition or `${}` expression")
                                .into()),
                        }
                    }
                    TokenKind::Ident { .. } => {
                        self.next(c);
                        if self.def.text(second_tok) == "crate" {
                            return Ok(Next::Op(Op::Crate(second_tok)));
                        }
                        let (binder, kind, spec) = match mode {
                            Mode::Pattern => {
                                let (kind, spec) = self.fragment_spec(c)?;
                                (NONE, Some(kind), spec)
                            }
                            Mode::Template => (self.binder(second_tok), None, DefTok(NONE)),
                        };
                        Ok(Next::Op(Op::Var { binder, kind, name: second_tok, spec }))
                    }
                    TokenKind::Punct { char: '$', .. } => {
                        self.next(c);
                        match mode {
                            Mode::Pattern => Err(DefError::Message(
                                "`$$` is not allowed on the pattern side",
                            )
                            .into()),
                            Mode::Template => Ok(Next::Op(Op::Puncts { at: second_tok, len: 1 })),
                        }
                    }
                    TokenKind::Literal { .. } | TokenKind::Punct { .. } | TokenKind::Close(_) => {
                        self.next(c);
                        Err(DefError::Message("expected ident").into())
                    }
                }
            }
            TokenKind::Literal { .. } | TokenKind::Ident { .. } => {
                self.next(c);
                Ok(Next::Op(Op::Tok(tok)))
            }
            TokenKind::Punct { .. } => {
                let len = self.glued(*c).ok_or(INVALID_RULE)?;
                c.at += u32::from(len);
                Ok(Next::Op(Op::Puncts { at: tok, len }))
            }
            TokenKind::Open(delim) => {
                let (open, inner) = self.expect_group(c).ok_or(INVALID_RULE)?;
                let close = DefTok(inner.end | inner.src.base);
                let at = self.push_op(mode, Op::Group { delim, open, close, end: 0 });
                Ok(Next::Open { at, inner })
            }
            TokenKind::Close(_) => Err(INVALID_RULE.into()),
        }
    }

    /// `:spec` after a pattern's `$name`.
    fn fragment_spec(&self, c: &mut Cur<'_>) -> Result<(Frag, DefTok), Stop> {
        let missing = DefError::Message("missing fragment specifier");
        if !self.expect_char(c, &[':']) {
            return Err(missing.into());
        }
        let spec = self.expect_ident(c, false).ok_or(missing)?;
        let kind = Frag::of(self.def.text(spec), self.def.edition(spec))
            .ok_or(DefError::Message("invalid fragment specifier"))?;
        Ok((kind, spec))
    }

    /// rustc's `parse_sep_and_kleene_op`: after `$(..)`, a separator if any and the operator.
    fn repeat_kind(&mut self, c: &mut Cur<'_>) -> Result<(u32, RepKind), Stop> {
        let sep = match self.kleene_or_sep(c)? {
            Ok(kind) => return Ok((NONE, kind)),
            Err(sep) => sep,
        };
        match self.kleene_or_sep(c)? {
            Ok(RepKind::ZeroOrOne) | Err(_) => Err(DefError::InvalidRepeat.into()),
            Ok(kind) => {
                with alloc = self.program.columns.1 {
                    self.program.columns.0.seps.push(sep);
                }
                Ok((crate::tokens::index(self.program.seps.len() - 1), kind))
            }
        }
    }

    /// The next token as an operator (`Ok`) or a separator (`Err`).
    fn kleene_or_sep(&self, c: &mut Cur<'_>) -> Result<Result<RepKind, Sep>, Stop> {
        let tok = c.tok();
        let sep = match self.kind(*c) {
            Some(TokenKind::Ident { .. }) => Sep::Ident(tok),
            Some(TokenKind::Literal { .. }) => Sep::Literal(tok),
            Some(TokenKind::Punct { char, spacing }) => {
                let len = self.glued(*c).ok_or(INVALID_RULE)?;
                c.at += u32::from(len);
                return Ok(match (len, char) {
                    (1, '*') => Ok(RepKind::ZeroOrMore),
                    (1, '+') => Ok(RepKind::OneOrMore),
                    (1, '?') => Ok(RepKind::ZeroOrOne),
                    (1, '\'') if spacing == Spacing::Joint => {
                        let name = self.expect_ident(c, true).ok_or(DefError::InvalidRepeat)?;
                        Err(Sep::Lifetime { quote: tok, name })
                    }
                    _ => Err(Sep::Puncts { at: tok, len }),
                });
            }
            Some(TokenKind::Open(_) | TokenKind::Close(_)) | None => {
                return Err(DefError::InvalidRepeat.into());
            }
        };
        self.next(c);
        Ok(Err(sep))
    }

    /// The inside of `${..}`: one metavariable expression, `None` if it is none.
    fn metavar_expr(&mut self, mut c: Cur<'f>) -> Option<Op> {
        let func = self.expect_ident(&mut c, false)?;
        let (open, mut args) = self.expect_group(&mut c)?;
        if !c.is_empty() || !matches!(self.def.kind(open), TokenKind::Open(Delim::Paren)) {
            return None;
        }
        let op = match self.def.text(func) {
            "ignore" => {
                self.expect_dollar(&mut args)?;
                let name = self.expect_ident(&mut args, false)?;
                Op::Ignore { binder: self.binder(name), name }
            }
            "index" => Op::Index { depth: self.depth(&mut args)? },
            "len" => Op::Len { depth: self.depth(&mut args)? },
            "count" => {
                self.expect_dollar(&mut args)?;
                let name = self.expect_ident(&mut args, false)?;
                // astlog-ignore: expand-hand-extent (the macro language: `${count($x, depth)}`)
                let comma = matches!(self.kind(args), Some(TokenKind::Punct { char: ',', .. }));
                let depth = match comma {
                    true => {
                        self.next(&mut args);
                        self.depth(&mut args)?
                    }
                    false => 0,
                };
                Op::Count { binder: self.binder(name), name, depth }
            }
            "concat" => {
                let start = crate::tokens::index(self.program.concat.len());
                while !args.is_empty() {
                    let elem = match self.kind(args) {
                        Some(TokenKind::Literal { .. }) => {
                            ConcatElem::Literal(self.next(&mut args)?)
                        }
                        Some(TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Open(_)
                        | TokenKind::Close(_)) | None => {
                            let var =
                                matches!(self.kind(args), Some(TokenKind::Punct { char: '$', .. }));
                            if var {
                                self.next(&mut args);
                            }
                            let name = self.expect_ident(&mut args, true)?;
                            match var {
                                true => ConcatElem::Var { binder: self.binder(name), name },
                                false => ConcatElem::Ident(name),
                            }
                        }
                    };
                    with alloc = self.program.columns.1 {
                        self.program.columns.0.concat.push(elem);
                    }
                    // astlog-ignore: expand-hand-extent (the macro language: `${concat(a, $b)}`)
                    if !args.is_empty() && !self.expect_char(&mut args, &[',']) {
                        self.program.columns.0.concat.truncate(wide(start));
                        return None;
                    }
                }
                let len = crate::tokens::index(self.program.concat.len()) - start;
                if len < 2 {
                    self.program.columns.0.concat.truncate(wide(start));
                    return None;
                }
                Op::Concat { start, len, func }
            }
            _ => return None,
        };
        args.is_empty().then_some(op)
    }

    fn expect_dollar(&self, c: &mut Cur<'_>) -> Option<()> {
        self.expect_char(c, &['$']).then_some(())
    }

    /// A metavariable expression's depth: none is 0, else an unsuffixed integer literal.
    fn depth(&self, c: &mut Cur<'_>) -> Option<u32> {
        if c.is_empty() {
            return Some(0);
        }
        let tok = self.next(c)?;
        match self.def.kind(tok) {
            TokenKind::Literal { kind: LitKind::Integer, suffix_len: 0, .. } => {
                let digits = self.def.text(tok);
                if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                    return None;
                }
                // A depth past `u32::MAX` is one no repetition has, as one past `usize` would be.
                Some(digits.parse::<u32>().unwrap_or(u32::MAX))
            }
            TokenKind::Literal { .. } | TokenKind::Ident { .. } | TokenKind::Punct { .. }
            | TokenKind::Open(_) | TokenKind::Close(_) => None,
        }
    }
}

/// After moving `moved` operations before the `item_ops` at `item`, a group's or repetition's
/// end shifted by where its operations went.
fn shift_end(op: &mut Op, item_ops: u32, moved: u32, item: u32) {
    if let Op::Group { end, .. } | Op::Repeat { end, .. } = op {
        // An end inside the item's operations (after `item + item_ops`) moves by `moved`, one
        // inside the args' by `-item_ops`.
        *end = match *end > item + item_ops {
            true => *end - item_ops,
            false => *end + moved,
        };
    }
}

/// How many tokens of punctuation glue into one from `at` (0 if the token is no punctuation):
/// rustc's lexer glues a joint token to the next where they make an operator.
pub(crate) fn glued_len(kind_at: impl Fn(u32) -> Option<TokenKind>, at: u32) -> u8 {
    let Some(TokenKind::Punct { char, spacing }) = kind_at(at) else { return 0 };
    let mut buf = [0u8; 4];
    let mut glued: &str = char.encode_utf8(&mut buf);
    let mut last = spacing;
    let mut len = 1u8;
    while last == Spacing::Joint {
        let Some(TokenKind::Punct { char: next, spacing }) = kind_at(at + u32::from(len)) else {
            break;
        };
        let Some(joined) = glue(glued, next) else { break };
        glued = joined;
        last = spacing;
        len += 1;
    }
    len
}

/// The operator `left` and `right` make, if they make one: rustc's `Token::glue`.
pub(crate) fn glue(left: &str, right: char) -> Option<&'static str> {
    Some(match (left, right) {
        ("=", '=') => "==",
        // astlog-ignore: expand-hand-extent (rustc's operator glue table)
        ("=", '>') => "=>",
        ("<", '=') => "<=",
        // astlog-ignore: expand-hand-extent (the glue table)
        ("<", '<') => "<<",
        ("<", '-') => "<-",
        ("<<", '=') => "<<=",
        (">", '=') => ">=",
        // astlog-ignore: expand-hand-extent (the glue table)
        (">", '>') => ">>",
        (">>", '=') => ">>=",
        ("!", '=') => "!=",
        ("+", '=') => "+=",
        ("-", '=') => "-=",
        // astlog-ignore: expand-hand-extent (the glue table)
        ("-", '>') => "->",
        ("*", '=') => "*=",
        ("/", '=') => "/=",
        ("%", '=') => "%=",
        ("^", '=') => "^=",
        ("&", '=') => "&=",
        ("&", '&') => "&&",
        ("|", '=') => "|=",
        ("|", '|') => "||",
        (".", '.') => "..",
        ("..", '.') => "...",
        ("..", '=') => "..=",
        (":", ':') => "::",
        _ => return None,
    })
}

/// A literal as its source writes it: rustc's `Display` of a literal token.
pub(crate) fn write_literal(
    f: &mut impl fmt::Write,
    kind: LitKind,
    text: &str,
    suffix_len: u32,
) -> fmt::Result {
    let (prefix, hashes, quote) = match kind {
        LitKind::Byte => ("b", 0, "'"),
        LitKind::Char => ("", 0, "'"),
        LitKind::Integer | LitKind::Float | LitKind::Err => ("", 0, ""),
        LitKind::Str => ("", 0, "\""),
        LitKind::ByteStr => ("b", 0, "\""),
        LitKind::CStr => ("c", 0, "\""),
        LitKind::StrRaw(hashes) | LitKind::DocStrRaw(hashes) => ("r", hashes, "\""),
        LitKind::ByteStrRaw(hashes) => ("br", hashes, "\""),
        LitKind::CStrRaw(hashes) => ("cr", hashes, "\""),
    };
    let boundary = text.len().checked_sub(wide(suffix_len)).ok_or(fmt::Error)?;
    let inside = text.get(..boundary).ok_or(fmt::Error)?;
    let suffix = text.get(boundary..).ok_or(fmt::Error)?;
    f.write_str(prefix)?;
    for _ in 0..hashes {
        f.write_char('#')?;
    }
    f.write_str(quote)?;
    f.write_str(inside)?;
    f.write_str(quote)?;
    for _ in 0..hashes {
        f.write_char('#')?;
    }
    f.write_str(suffix)
}

/// Where a diagnostic of a call points: a token of the call or the definition, or the call
/// site.
pub(crate) type At = TokenOrigin;

/// The call site: a token the engine makes.
pub(crate) const SITE: At = TokenOrigin::Made(Transparency::Transparent);

/// The words of a binding error, written only for the error reported.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Msg {
    Static(&'static str),
    /// The fragment parser's message: `Engine::parser_texts[start..start + len]`.
    Parser { start: u32, len: u32 },
    ExpectedLiteral(DefTok),
    ExpectedIdent(DefTok),
    ExpectedCrate,
    ExpectedPunct { at: DefTok, len: u8 },
    RepetitionMismatch { first: DefTok, n: u32, name: DefTok, len: u32 },
    NestedNotFound(DefTok),
    EmptyNotFound(DefTok),
    FoundNested(DefTok),
    FoundEmpty(DefTok),
    /// A name no binder declares, in `${count(..)}`.
    Unresolved(DefTok),
}

/// An error of a call's match or transcription: rustc's error kinds, where.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum CallError {
    NoMatchingRule(At),
    Binding(At, Msg),
    LeftoverTokens(At),
    LimitExceeded,
    UnexpectedToken(At),
}

/// The engine refused a call at a limit or found an invalid matcher state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Bound {
    Limit(RulesLimit),
    Stream(StreamError),
    Invalid,
}

/// One step can fork positions and retain several multiword records. Bound
/// each matcher column in bytes independently of the operation budget.
#[inline]
fn push_match<T: Copy>(rows: &mut CapVec<T>, row: T) -> Result<(), Bound> using alloc: Alloc<'_> {
    crate::limit::check_table::<T>(rows.len(), 1, Table::Tokens).map_err(Bound::Stream)?;
    rows.try_push(row).map_err(|_| Bound::Stream(StreamError::TooLarge { table: Table::Tokens }))
}

/// Counts the steps of one call.
pub(crate) struct Budget {
    steps: u64,
}

impl Budget {
    #[inline]
    pub(crate) fn step(&mut self) -> Result<(), Bound> {
        self.charge(1)
    }

    /// Charge a batch as if stepping until the first refusal.
    #[inline]
    pub(crate) fn charge(&mut self, steps: u64) -> Result<(), Bound> {
        if steps > STEP_BOUND || self.steps > STEP_BOUND - steps {
            self.steps = STEP_BOUND + 1;
            return Err(Bound::Limit(RulesLimit::Steps));
        }
        self.steps += steps;
        Ok(())
    }
}

/// Expands the call in `out` by the compiled `program`.
pub(crate) fn expand(
    program: &Program<'_>,
    out: &mut Out<'_, '_>,
) -> Result<(), ExpandError> {
    if let Some(error) = program.error {
        out.call.check()?;
        let message = out.note_display(&error)?;
        out.diagnose(Diagnostic::BadDefinition { message });
        return Ok(());
    }
    let call = out.call;
    let style = match call.kind {
        CallKind::FnLike { .. } => Style::FnLike,
        CallKind::Attr { .. } => Style::Attr,
        CallKind::Derive { .. } => Style::Derive,
    };
    let (def, content) = (Def::of(out.def), out.def.content());
    let refused = |bound: RulesLimit, out: &Out<'_, '_>| ExpandError::RulesBound {
        bound,
        def: content,
        call: Some(call_key(out.def, out.call)),
    };
    let start = out.exp.tokens.mark();
    let result = task(Tag::Expand, |frame| {
        let mut engine = Engine::new_in(program, def, frame);
        let view = match input::View::new_in(call, frame) {
            Ok(view) => view,
            Err(error) => return Ok(Err(error)),
        };
        engine.run(style, out, view)
    });
    match result {
        Ok(Ok(())) => Ok(()),
        Ok(Err(error)) => Err(error),
        Err(Bound::Limit(bound)) => Err(refused(bound, out)),
        Err(Bound::Stream(error)) => Err(error.into()),
        Err(Bound::Invalid) => {
            out.exp.tokens.truncate(start);
            out.exp.origins.truncate(start.tokens);
            let message = out.note("invalid macro matcher state")?;
            out.diagnose(Diagnostic::BadDefinition { message });
            Ok(())
        }
    }
}

/// A call being expanded: the program, the definition, and the call's scratch in its frame.
pub(crate) struct Engine<'p, 'd, 'f> {
    pub(crate) program: &'p Program<'p>,
    pub(crate) def: Def<'d>,
    pub(crate) frame: &'f Frame,
    pub(crate) budget: Budget,
    /// The fragment parser's messages of errors kept, by [`Msg::Parser`].
    pub(crate) parser_texts: Guarded<'f, CapVec<u8>>,
}

impl<'p, 'd, 'f> Engine<'p, 'd, 'f> {
    fn new_in(program: &'p Program<'p>, def: Def<'d>, frame: &'f Frame) -> Self {
        Engine { program, def, frame, budget: Budget { steps: 0 }, parser_texts: guard(CapVec::new(), Alloc::of(frame)) }
    }

    /// The first matching arm commits the call, even if its template is invalid.
    fn run(
        &mut self,
        style: Style,
        out: &mut Out<'_, '_>,
        mut view: input::View<'_, 'f>,
    ) -> Result<Result<(), ExpandError>, Bound> {
        if view.depth > DEPTH_BOUND {
            return Err(Bound::Limit(RulesLimit::Depth));
        }
        if !self.program.dispatch.has(style) {
            let rules = crate::tokens::index(self.program.arms.len());
            return Ok(diagnose(out, CallError::NoMatchingRule(SITE), rules, self));
        }
        let mut buffers = matcher::Buffers::new_in(self.frame);
        let mut scratch = matcher::Match::new_in(self.frame);
        let mut tx = transcribe::Scratch::new_in(self.frame);
        let start = out.exp.tokens.mark();
        let mut lin = linear::Linear::new_in(self.program, self.frame);
        let oracle = ORACLE.load(Ordering::Relaxed);
        let [_, _, exact_count, missed_count, calls] = &ORACLE_COUNTS;
        if oracle {
            calls.fetch_add(1, Ordering::Relaxed);
        }
        let mut candidates = self.program.dispatch.candidates(self.def, &self.program.arms, style, &view);
        while let Some(idx) = candidates.next() {
            let arm = *self.program.arms.get(idx).ok_or(Bound::Invalid)?;
            if arm.style != style || !view.admits(self.def, arm.first) {
                continue;
            }
            let outcome = linear::match_(self, idx, &mut view, &mut lin)?;
            if oracle {
                match outcome {
                    linear::Outcome::Exact => {
                        exact_count.fetch_add(1, Ordering::Relaxed);
                    }
                    linear::Outcome::Matched | linear::Outcome::Failed | linear::Outcome::Ambiguous(_) => {
                        let checked = self.oracle_arm(
                            &arm, outcome, &mut view, &mut buffers.0, &mut scratch, &lin.0, &mut tx, out,
                        )?;
                        if let Err(error) = checked {
                            return Ok(Err(error));
                        }
                    }
                }
            }
            let exact = outcome == linear::Outcome::Exact;
            let resolved = if exact {
                matcher::match_(self, &arm, &mut view, &mut buffers.0, &mut scratch, None)?
            } else {
                outcome
            };
            let written = match resolved {
                linear::Outcome::Failed => continue,
                linear::Outcome::Ambiguous(at) => return Ok(Self::ambiguity(out, at)),
                linear::Outcome::Exact => return Err(Bound::Invalid),
                linear::Outcome::Matched if exact => {
                    transcribe::transcribe(self, &arm, &view, &scratch.bindings.0, out, &mut tx)?
                }
                linear::Outcome::Matched => {
                    transcribe::transcribe(self, &arm, &view, &lin.0.flat, out, &mut tx)?
                }
            };
            match written {
                Ok(None) => {
                    out.exp.arm = Some(crate::tokens::index(idx));
                    return Ok(Ok(()));
                }
                Ok(Some(error)) => {
                    tx.truncate(out, start);
                    let rules = crate::tokens::index(self.program.arms.len());
                    return Ok(diagnose(out, error, rules, self));
                }
                Err(error) => return Ok(Err(error)),
            }
        }
        // No arm matched. Try every arm of this style in exact mode to diagnose the
        // closest failure. Only its rank and first error survive the next match.
        if oracle {
            missed_count.fetch_add(1, Ordering::Relaxed);
        }
        let mut track = failure::Tracker::new(self.budget.steps);
        let mut best: Option<((usize, Reverse<usize>), matcher::MatchError)> = None;
        for idx in 0..self.program.arms.len() {
            let arm = *self.program.arms.get(idx).ok_or(Bound::Invalid)?;
            if arm.style != style {
                continue;
            }
            track.arm = crate::tokens::index(idx);
            let outcome =
                matcher::match_(self, &arm, &mut view, &mut buffers.0, &mut scratch, Some(&mut track))?;
            if let linear::Outcome::Ambiguous(at) = outcome {
                return Ok(Self::ambiguity(out, at));
            }
            let error = scratch.err.ok_or(Bound::Invalid)?;
            let rank = (scratch.unmatched, Reverse(scratch.bound));
            if best.map_or(true, |(prev, _)| rank < prev) {
                best = Some((rank, error));
            }
        }
        let rules = crate::tokens::index(self.program.arms.len());
        let (_, best) = best.ok_or(Bound::Invalid)?;
        let error = match best {
            matcher::MatchError::Fragment(error) => error,
            matcher::MatchError::Built(_) | matcher::MatchError::Expected { .. } => {
                match failure::match_failure(self, &track, &view, out)? {
                    Ok(Some(found)) => {
                        out.diagnose(found);
                        return Ok(Ok(()));
                    }
                    Ok(None) => best.build(),
                    Err(error) => return Ok(Err(error)),
                }
            }
        };
        Ok(diagnose(out, error, rules, self))
    }

    fn ambiguity(out: &mut Out<'_, '_>, at: At) -> Result<(), ExpandError> {
        let message = out.note("local ambiguity when calling macro: multiple matching options")?;
        out.diagnose(Diagnostic::Binding { message, at: Some(at) });
        Ok(())
    }

    /// The oracle's check of one arm: the position-set matcher on it too, then whether both
    /// matched, the bindings node by node, and (transcribed from each) the tokens written,
    /// their origins and the transcription's error. Leaves the expansion as it found it.
    #[expect(clippy::too_many_arguments, reason = "the engine's state, passed as its parts")]
    fn oracle_arm(
        &mut self,
        arm: &Arm,
        outcome: linear::Outcome,
        view: &mut input::View<'_, 'f>,
        buffers: &mut matcher::Buffers,
        scratch: &mut matcher::Match<'f>,
        lin: &linear::Linear<'_>,
        tx: &mut transcribe::Scratch<'f>,
        out: &mut Out<'_, '_>,
    ) -> Result<Result<(), ExpandError>, Bound> {
        let reference = matcher::match_(self, arm, view, buffers, scratch, None)?;
        let mut equal = reference == outcome;
        if equal && reference == linear::Outcome::Matched {
            equal = linear::same(&scratch.bindings.0, &lin.flat, arm.binders, self.frame, view);
            let start = out.exp.tokens.mark();
            let a = match transcribe::transcribe(self, arm, view, &scratch.bindings.0, out, tx)? {
                Ok(error) => error,
                Err(error) => return Ok(Err(error)),
            };
            // Compare complete tables, including any spacing changed at the join.
            // TokenStream equality checks token rows, text bytes and context nodes.
            let wrote = out.exp.tokens.clone_in(Alloc::of(self.frame));
            let alloc = Alloc::of(self.frame);
            let origins = with alloc = alloc {
                guard(CapVec::from_slice(&out.exp.origins), alloc)
            };
            let origins = &origins.0;
            tx.truncate(out, start);
            let b = match transcribe::transcribe(self, arm, view, &lin.flat, out, tx)? {
                Ok(error) => error,
                Err(error) => return Ok(Err(error)),
            };
            equal &= a == b
                && wrote == out.exp.tokens
                && origins.len() == wrote.len()
                && origins.as_slice() == out.exp.origins.as_slice();
            tx.truncate(out, start);
        }
        let [same, different, ..] = &ORACLE_COUNTS;
        let counter = if equal { same } else { different };
        counter.fetch_add(1, Ordering::Relaxed);
        Ok(Ok(()))
    }

    /// The text of a kept parser message.
    pub(crate) fn parser_text(&self, start: u32, len: u32) -> &str {
        let invalid = "invalid macro parser message";
        let Some(end) = start.checked_add(len) else { return invalid };
        let Some(bytes) = self.parser_texts.0.get(wide(start)..wide(end)) else { return invalid };
        core::str::from_utf8(bytes).unwrap_or(invalid)
    }

    /// Keeps a parser message for the error that names it.
    pub(crate) fn keep_text(&mut self, text: &str) -> Result<Msg, Bound> {
        // Every retained byte consumes fuel, so both offsets fit the u32 table.
        self.budget.charge(u64::try_from(text.len()).unwrap_or(u64::MAX))?;
        let start = crate::tokens::index(self.parser_texts.0.len());
        with alloc = self.parser_texts.1 {
            self.parser_texts.0.try_extend_from_slice(text.as_bytes())
                .map_err(|_| Bound::Stream(StreamError::TooLarge { table: Table::Text }))?;
        }
        Ok(Msg::Parser { start, len: crate::tokens::index(text.len()) })
    }
}

/// The call's error as the expansion's diagnostic.
fn diagnose(
    out: &mut Out<'_, '_>,
    error: CallError,
    rules: u32,
    engine: &Engine<'_, '_, '_>,
) -> Result<(), ExpandError> {
    let diagnostic = match error {
        CallError::NoMatchingRule(at) => {
            let expected = out.note("")?;
            Diagnostic::NoRuleMatched { rules, closest: None, token: None, expected, at: Some(at) }
        }
        CallError::Binding(at, msg) => {
            let message = out.note_display(&MsgText { msg, engine })?;
            Diagnostic::Binding { message, at: Some(at) }
        }
        CallError::LeftoverTokens(at) => Diagnostic::LeftoverTokens { at: Some(at) },
        CallError::LimitExceeded => Diagnostic::LimitExceeded,
        CallError::UnexpectedToken(at) => Diagnostic::UnexpectedToken { at: Some(at) },
    };
    out.diagnose(diagnostic);
    Ok(())
}

/// A [`Msg`] as its words.
struct MsgText<'e, 'p, 'd, 'f> {
    msg: Msg,
    engine: &'e Engine<'p, 'd, 'f>,
}

impl fmt::Display for MsgText<'_, '_, '_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let def = self.engine.def;
        match self.msg {
            Msg::Static(text) => f.write_str(text),
            Msg::Parser { start, len } => f.write_str(self.engine.parser_text(start, len)),
            Msg::ExpectedLiteral(tok) => {
                f.write_str("expected literal: `")?;
                let TokenKind::Literal { kind, suffix_len, .. } = def.kind(tok) else {
                    return Err(fmt::Error);
                };
                write_literal(f, kind, def.text(tok), suffix_len)?;
                f.write_str("`")
            }
            Msg::ExpectedIdent(tok) => {
                let raw = matches!(def.kind(tok), TokenKind::Ident { raw: Raw::Yes, .. });
                write!(f, "expected ident: `{}{}`", if raw { "r#" } else { "" }, def.text(tok))
            }
            Msg::ExpectedCrate => f.write_str("expected ident: `$crate`"),
            Msg::ExpectedPunct { at, len } => {
                f.write_str("expected punct: `")?;
                for i in 0..u32::from(len) {
                    f.write_char(def.char(DefTok(at.0 + i)))?;
                }
                f.write_str("`")
            }
            Msg::RepetitionMismatch { first, n, name, len } => write!(
                f, "metavariable `{}` repeats {n} times, but `{}` repeats {len} times",
                def.text(first), def.text(name),
            ),
            Msg::NestedNotFound(name) => {
                write!(f, "could not find nested binding `{}`", def.text(name))
            }
            Msg::EmptyNotFound(name) => write!(f, "could not find empty binding `{}`", def.text(name)),
            Msg::FoundNested(name) => {
                write!(f, "expected simple binding, found nested binding `{}`", def.text(name))
            }
            Msg::FoundEmpty(name) => {
                write!(f, "expected simple binding, found empty binding `{}`", def.text(name))
            }
            Msg::Unresolved(name) => f.write_str(def.text(name)),
        }
    }
}
