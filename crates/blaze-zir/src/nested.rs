//! The items declared in the blocks of ONE body-like text (a `fn`, `const` or `static` item's
//! whole text), found by tokens: no tree, no lowering.
//!
//! The Reference, "Statements", "Item declarations": "An item declaration statement has a
//! syntactic form identical to an item declaration within a module. Declaring an item within a
//! statement block restricts its scope to the block containing the statement." An `impl` among
//! them is not a name, so it holds for its type in the whole program: the names library asks
//! this scan which bodies write one (blaze-scope resolve.rs `make_blocks`).
//!
//! # What counts
//!
//! A statement starts after a block's `{`, after a `;` and after a `}` directly in a brace
//! group. An item is a statement that starts (after outer attributes and a visibility) with an
//! item's keywords; it ends at its first `;` outside brackets or, for the forms with a body,
//! at the `}` closing its body, skipping signature groups. Nothing inside an item is listed: its own
//! bodies are other texts, scanned when they are lowered. One bit is read from a local `fn`'s,
//! `const`'s or `static`'s own text, scanned the same way: whether it writes a block
//! ([`NestedItem::body_writes`]), since then the names library must make the item a module's
//! item to give its body's blocks modules. A word inside a string or a comment
//! is one token, and the tokens of a macro call's arguments are skipped whole, so `impl`
//! there is never an item; a call in statement position is listed ([`Nested::calls`]): it may
//! write items, and only its expansion can say.
//!
//! A brace group in the body that is not a block (a struct literal, a `match`'s arms) starts
//! no statement with an item keyword (a field or a pattern is never one; `const { .. }` is told
//! apart by its `{`), so every brace group is scanned alike.

#![blaze::spelling_table = "syntax and builtin spellings needed to summarize nested items before name resolution"]

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_own::{Alloc, cap::Vec};
use blaze_surface::Range;

use crate::scratch::{Guarded, vector};

// Scanners can treat all leaves or all delimiters alike. Keep tokens used by
// guarded arms (including Eq, Gt and Literal) distinct from passive leaves.
enum TokenClass {
    Leaf(LeafKind),
    Group(Delimiter),
}

enum LeafKind {
    Passive, Eq, Gt, Literal, Ident, RawIdent, Unknown, InvalidIdent, Semi, Comma,
    Pound, Bang, Dollar, Colon, Or, Lt, Plus, Star, Question,
}

enum Delimiter {
    OpenParen, OpenBracket, OpenBrace, CloseParen, CloseBracket, CloseBrace,
}

use self::{Delimiter as D, LeafKind as L, TokenClass::{Group, Leaf}};

#[inline]
const fn classify_token(kind: TokenKind) -> TokenClass {
    match kind {
        TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        | TokenKind::Frontmatter { .. } | TokenKind::ForcedKeywordIdent | TokenKind::UnknownPrefix
        | TokenKind::UnknownPrefixLifetime | TokenKind::RawLifetime | TokenKind::GuardedStrPrefix
        | TokenKind::Lifetime { .. } | TokenKind::Dot | TokenKind::At | TokenKind::Tilde
        | TokenKind::Minus | TokenKind::And | TokenKind::Slash | TokenKind::Caret
        | TokenKind::Percent | TokenKind::Eof => Leaf(L::Passive),
        TokenKind::Eq => Leaf(L::Eq),
        TokenKind::Gt => Leaf(L::Gt),
        TokenKind::Literal { .. } => Leaf(L::Literal),
        TokenKind::Ident => Leaf(L::Ident),
        TokenKind::RawIdent => Leaf(L::RawIdent),
        TokenKind::Unknown => Leaf(L::Unknown),
        TokenKind::InvalidIdent => Leaf(L::InvalidIdent),
        TokenKind::Semi => Leaf(L::Semi),
        TokenKind::Comma => Leaf(L::Comma),
        TokenKind::Pound => Leaf(L::Pound),
        TokenKind::Bang => Leaf(L::Bang),
        TokenKind::Dollar => Leaf(L::Dollar),
        TokenKind::Colon => Leaf(L::Colon),
        TokenKind::Or => Leaf(L::Or),
        TokenKind::Lt => Leaf(L::Lt),
        TokenKind::Plus => Leaf(L::Plus),
        TokenKind::Star => Leaf(L::Star),
        TokenKind::Question => Leaf(L::Question),
        TokenKind::OpenParen => Group(D::OpenParen),
        TokenKind::OpenBracket => Group(D::OpenBracket),
        TokenKind::OpenBrace => Group(D::OpenBrace),
        TokenKind::CloseParen => Group(D::CloseParen),
        TokenKind::CloseBracket => Group(D::CloseBracket),
        TokenKind::CloseBrace => Group(D::CloseBrace),
    }
}

fn opening_delimiter(kind: TokenKind) -> Option<(u8, TokenKind)> {
    match classify_token(kind) {
        Group(D::OpenParen) => Some((b'(', TokenKind::CloseParen)),
        Group(D::OpenBracket) => Some((b'[', TokenKind::CloseBracket)),
        Group(D::OpenBrace) => Some((b'{', TokenKind::CloseBrace)),
        Leaf(_) | Group(D::CloseParen | D::CloseBracket | D::CloseBrace) => None,
    }
}

/// One brace group of the body: the group around it, and where its braces are in the text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub parent: Option<u32>,
    /// The outer attributes of the statement of its parent block it is written in: before it
    /// (`#[cfg(feature = "tracing")] { .. }`) or before the statement holding it
    /// (`#[cfg(x)] let s = { .. };`, `#[cfg(x)] f(|| { .. });`); empty at [`Block::open`] when
    /// none are. The Reference, "Statements" and "Expression attributes": a statement's outer
    /// attributes, `cfg` among them, apply to the whole statement, so a false `cfg` removes
    /// every block in it.
    pub attrs: Range,
    /// Additional outer attributes from an enclosing paren/bracket/generic head element (e.g.
    /// `enum E { #[cfg(a)] V(#[cfg(b)] [u8; { ... }]) }` where `attrs` holds `#[cfg(a)]` and
    /// `elem_attrs` holds `#[cfg(b)]`); empty when none.
    pub elem_attrs: Range,
    /// The offset of its `{`.
    pub open: u32,
    /// The offset after its `}`.
    pub close: u32,
}

/// What an item statement is, by its keywords.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NestedKind {
    Impl,
    Use,
    ExternCrate,
    Fn,
    Const,
    Static,
    Struct,
    Enum,
    Union,
    Trait,
    TypeAlias,
    Mod,
    MacroRules,
    /// `macro name(..) { .. }` or `macro name { .. }` (`decl_macro`; std's `macro spec_str`
    /// in `OsString::push`'s body, called right after it).
    Macro,
    ExternBlock,
}

/// An item statement: its block and its text's range (outer attributes included).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NestedItem {
    pub block: u32,
    pub kind: NestedKind,
    pub range: Range,
    /// For a `fn`, `const` or `static`: whether its own text, scanned the same way, writes a
    /// block ([`Nested::writes`]): an item that makes a module, a statement call, or such an
    /// item in turn, at any depth. std's `sys::pal::unix::init` declares `unsafe fn
    /// reset_sigpipe(..)`, whose `#[cfg(..)]` block declares `mod sigpipe { pub const DEFAULT:
    /// u8 = 0; .. }` and matches on `sigpipe::DEFAULT`. The Reference, "Statements", "Item
    /// declarations": the `mod`'s scope is that block, whatever item's body holds it; so the
    /// fn's block is written too ([`NestedItem::writes`]), the fn is an item of that block's
    /// module with the library's key, and its own body's blocks are modules under it.
    /// `false` for every other kind.
    pub body_writes: bool,
    /// Whether this item is seen outside its body (D189, point 1: [`Nested::surface_by_text`]):
    /// an `impl` (it holds for its type in the whole program: the Reference, "Implementations"),
    /// an extern block (its items link by name), an outer attribute outside
    /// [`INERT_ATTRS`] (a derive or an attribute macro writes items the body does not hold in
    /// its text; `macro_export` puts a macro at the crate's root; `no_mangle`, `export_name`,
    /// `used`, `lang`, `panic_handler`, `global_allocator` name the item to the link or to the
    /// language), or an item whose own text (a local `fn`'s body, a block `mod`'s or a
    /// trait's items), scanned the same way, holds one. A `macro_rules!` or `macro` is not read
    /// inside: what it writes is its calls' business (the surface pass, D189 point 4).
    pub surface: bool,
}

impl NestedItem {
    /// Whether this item makes the block it is in written as a module of the names library:
    /// it makes one itself ([`NestedKind::makes_module`]), or it is a `fn`, `const` or
    /// `static` whose own body writes a block ([`NestedItem::body_writes`]).
    pub fn writes(&self) -> bool {
        self.kind.makes_module() || self.body_writes
    }
}

/// How many item bodies deep [`scan`] reads a `fn`'s, `const`'s or `static`'s own text for
/// [`NestedItem::body_writes`]. An item deeper than this is taken to write its block: the
/// names library then writes the blocks down to its own depth limit and files a note there
/// (blaze-scope resolve.rs `MAX_BLOCK_DEPTH`, `MadeNote::TooMany`), never drops a module.
const MAX_BODY_DEPTH: u16 = 64;

// Bound scanner scratch even for a run of unclosed delimiters. Leave room for
// several groups per parser recursion level, including opaque macro arguments.
const MAX_SCAN_GROUPS: usize = 1024;

/// A macro call in a block: its innermost block, the range of its path (`a::b` of
/// `a::b!(..)`, after any outer attributes written before it) and the range of the whole call
/// (from its outer attributes at a statement's start, or its path, through the bracket closing
/// its arguments; a `;` after it is not in it). Not expanded here: the items it may write are
/// not in [`Nested::items`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NestedCall {
    pub block: u32,
    pub path: Range,
    pub range: Range,
    /// The call stands in an expression (`let x = m!()`, `f(m!())`), not at a statement's
    /// start. The Reference, "Macro invocation": an expression call's expansion is an
    /// expression, so it declares no item of `block` itself: an item it writes is in a block
    /// expression of its own (tokio's `select!`), never beside the block's other items.
    pub expr: bool,
    /// The outer attributes of the statement an expression call stands in (`#[cfg(x)]` of
    /// `#[cfg(x)] let d = m!(..);`); empty at [`NestedCall::path`]'s start when it has none,
    /// and always for a statement call, whose [`NestedCall::range`] holds its own. The
    /// Reference, "Statements": a statement's outer attributes apply to the whole statement,
    /// and "Conditional compilation": a false `cfg` removes it, every call in it with it,
    /// before expansion.
    pub attrs: Range,
    /// Additional outer attributes from an enclosing paren/bracket element inside a block (e.g.
    /// `enum E { #[cfg(a)] V(#[cfg(b)] [u8; m!()]) }`); empty when none.
    pub elem_attrs: Range,
}

/// How the scan ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NestedEnd {
    /// Every bracket closed.
    Whole,
    /// A bracket was unmatched, a function header was left open, or the delimiter
    /// stack exceeded its budget.
    /// Nothing of this scan is to be used.
    Unbalanced,
}

/// A body's blocks in the order their `{` is written, and the items and statement calls in
/// them in text order.
#[derive(Debug)]
pub struct Nested<'a> {
    pub blocks: crate::Guarded<'a, Vec<Block>>,
    pub items: crate::Guarded<'a, Vec<NestedItem>>,
    pub calls: crate::Guarded<'a, Vec<NestedCall>>,
    /// Direct macro calls outside every `{ ... }` block (e.g., `type A = [u8; make_len!()];`,
    /// `struct T([u8; make_len!()]);`, `const C: usize = make_len!();`, or signature/header
    /// calls). Not inside attributes (`#[...]` / `#![...]`).
    pub head_calls: crate::Guarded<'a, Vec<NestedCall>>,
    pub end: NestedEnd,
    /// D189, point 1: whether the body's TEXT alone shows something seen outside it (an item
    /// with [`NestedItem::surface`]); a body with it is a surface body whatever its calls are.
    /// Its calls are not read here: the surface pass asks each call's definition
    /// (`MacroEffect`) and its input. True for an [`NestedEnd::Unbalanced`] scan (its parse
    /// error is reported; nothing is taken to be inside only).
    pub surface_by_text: bool,
}

impl Nested<'_> {
    /// Whether any block holds an `impl`.
    pub fn has_impl(&self) -> bool {
        self.items.iter().any(|i| i.kind == NestedKind::Impl)
    }

    /// Whether any block holds an item that makes it a scope record
    /// ([`NestedKind::makes_module`]).
    pub fn makes_module(&self) -> bool {
        self.items.iter().any(|i| i.kind.makes_module())
    }

    /// Whether any block of the body is written as a module of the names library: one holds
    /// an item that writes it ([`NestedItem::writes`]: an item that makes a module, or a
    /// local `fn`, `const` or `static` whose own body writes one) or a statement call.
    pub fn writes(&self) -> bool {
        !self.calls.is_empty()
            || !self.head_calls.is_empty()
            || self.items.iter().any(NestedItem::writes)
    }
}

impl NestedKind {
    // Preserve the digest's original discriminants without narrowing an enum.
    fn digest_tag(self) -> u8 {
        match self {
            Self::Impl => 0,
            Self::Use => 1,
            Self::ExternCrate => 2,
            Self::Fn => 3,
            Self::Const => 4,
            Self::Static => 5,
            Self::Struct => 6,
            Self::Enum => 7,
            Self::Union => 8,
            Self::Trait => 9,
            Self::TypeAlias => 10,
            Self::Mod => 11,
            Self::MacroRules => 12,
            Self::Macro => 13,
            Self::ExternBlock => 14,
        }
    }

    /// Whether an item of this kind makes its block a scope record of the names library (an
    /// unnamed module of the item's module): an `impl` (it holds for its type in the whole
    /// program, and its header is read in the block), and a struct, enum, union or type alias
    /// (the Reference, "Statements", "Item declarations": "Declaring an item within a
    /// statement block restricts its scope to the block containing the statement": a type
    /// with a head of its own, named by the bodies and impls of that block), and a trait (the
    /// same: a trait of the block's module, with its head, its impls in the block filed under
    /// its one key, and its methods candidates at method calls in the block, where it is in
    /// scope: core's `Write::write_fmt` declares `trait SpecWriteFmt` and its impls in its
    /// body). A block's `fn`, `const`, `static` and `use` alone make none: the body's own
    /// lowering resolves them. A `mod` and an `extern crate` make one too (the same quote: a
    /// module declared in a block, `mod __tokio_select_util { .. }`, and a crate bound in a
    /// block, `extern crate alloc as __alloc;`, are names of that block, and a path through
    /// them continues into what they hold: only the name solver at a module reads that).
    pub fn makes_module(self) -> bool {
        matches!(
            self,
            NestedKind::Impl
                | NestedKind::Struct
                | NestedKind::Enum
                | NestedKind::Union
                | NestedKind::TypeAlias
                | NestedKind::Trait
                | NestedKind::Mod
                | NestedKind::ExternCrate
        )
    }
}

/// An open bracket of the body.
#[derive(Clone, Copy)]
enum Open {
    /// A brace group: its entry in [`Nested::blocks`].
    Brace(u32),
    /// A paren or square group. Attributes, visibility and hazard lists keep
    /// the statement at its start (`stmt`).
    Other { stmt: bool },
    /// A macro call's arguments.
    Call,
}

/// Both scanners skip delimited groups, but feed generic arguments token by token.
#[derive(Clone, Copy)]
pub(crate) struct HeaderTail {
    suffix: HeaderSuffix,
    angles: usize,
}

impl HeaderTail {
    pub(crate) const START: Self = Self { suffix: HeaderSuffix::Other, angles: 0 };

    pub(crate) fn is_contract(name: &str) -> bool {
        matches!(name, "requires" | "recommends" | "ensures" | "decreases")
    }

    pub(crate) fn macro_bang(self) -> Self {
        Self { suffix: self.suffix.macro_bang(), ..self }
    }

    pub(crate) fn advance(mut self, kind: TokenKind, spelling: &str) -> Self {
        if kind == TokenKind::Lt {
            self.angles = self.angles.saturating_add(1);
        } else if kind == TokenKind::Gt && self.suffix != HeaderSuffix::Minus {
            // A function type inside a generic list can contain `->`.
            self.angles = self.angles.saturating_sub(1);
        }
        self.suffix = self.suffix.advance(kind, spelling, self.angles);
        self
    }

    pub(crate) fn header_brace(self, function: bool, text: &str, start: usize) -> bool {
        self.suffix.header_brace(function, text, start)
    }
}

/// Significant suffix at header depth zero. A bang can introduce a macro group,
/// an effect row after a complete signature, or the never type after an arrow.
#[derive(Clone, Copy, PartialEq, Eq)]
enum HeaderSuffix {
    Other,
    Name,
    MacroBang,
    Minus,
    For,
    ForAngle,
    LifetimeBinder,
    Reference,
    Dot,
    Range,
    RangeUsing,
    ClauseBoundary,
    Comma,
    PredicateKeyword,
    PredicateBang,
    PredicateGroup,
    EffectPrefix,
    Using,
    Contract,
    ContractName,
    ContractMacroBang,
}

impl HeaderSuffix {
    fn in_contract(self) -> bool {
        matches!(self, Self::Contract | Self::ContractName | Self::ContractMacroBang)
    }

    fn macro_bang(self) -> Self {
        if self == Self::PredicateKeyword {
            Self::PredicateBang
        } else if self.in_contract() {
            Self::ContractMacroBang
        } else {
            Self::MacroBang
        }
    }

    fn advance(self, kind: TokenKind, spelling: &str, angles: usize) -> Self {
        // Match verify::follows_clause_keyword without rescanning a token tree.
        // After a comma, only the colon after `requires!(...)` distinguishes a
        // type macro from a negated contract. Both scanners feed the closer.
        if self == Self::PredicateKeyword && kind == TokenKind::Bang {
            return self.macro_bang();
        }
        if self == Self::PredicateBang
            && matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace)
        {
            return Self::PredicateGroup;
        }
        // Contracts follow all signature clauses. Even after a call or a macro
        // group in a predicate, `using` can only name an expression here.
        let name = kind == TokenKind::RawIdent
            || (kind == TokenKind::Ident && !not_struct_head(spelling));
        if self.in_contract()
            || (self == Self::PredicateKeyword && !matches!(kind, TokenKind::Colon | TokenKind::Lt))
            || self == Self::PredicateBang
            || (self == Self::PredicateGroup && kind != TokenKind::Colon)
        {
            return if name {
                Self::ContractName
            } else if self == Self::ContractName && kind == TokenKind::Bang {
                Self::ContractMacroBang
            } else {
                Self::Contract
            };
        }
        // A clause can follow parameters, a type, a where predicate or another
        // clause. Keep `-> using`, `-> m::using` and `-> &'a using` ordinary types.
        // A contract word after `..` names the upper bound. After `..=` the
        // `=` already leaves us in Other. Only `..` can end an open range.
        let contract_boundary = matches!(self, Self::Name | Self::ClauseBoundary | Self::Comma);
        let boundary = contract_boundary || self == Self::Range;
        let lifetime = matches!(kind, TokenKind::Lifetime { .. } | TokenKind::RawLifetime);
        if self == Self::For && kind == TokenKind::Lt {
            Self::ForAngle
        } else if self == Self::LifetimeBinder || (self == Self::ForAngle && lifetime) {
            // The `>` in `impl for<'a> using` starts a bound, unlike `Vec<T>`.
            if kind == TokenKind::Gt { Self::Other } else { Self::LifetimeBinder }
        } else if kind == TokenKind::Ident && spelling == "for" {
            Self::For
        } else if kind == TokenKind::And {
            Self::Reference
        } else if kind == TokenKind::Dot {
            if self == Self::Dot { Self::Range } else { Self::Dot }
        } else if kind == TokenKind::Comma {
            // Only a comma outside generics can end a where predicate.
            if angles == 0 { Self::Comma } else { Self::Other }
        } else if contract_boundary && kind == TokenKind::Ident && HeaderTail::is_contract(spelling) {
            if self == Self::Comma { Self::PredicateKeyword } else { Self::Contract }
        } else if matches!(self, Self::Name | Self::ClauseBoundary)
            && kind == TokenKind::Ident && spelling == "is"
        {
            // The first name in a refinement is a pattern, even `is using`.
            Self::Other
        } else if boundary && kind == TokenKind::Ident && spelling == "using" {
            if self == Self::Range { Self::RangeUsing } else { Self::Using }
        } else if name {
            Self::Name
        } else if kind == TokenKind::Bang && matches!(self, Self::Name | Self::Using | Self::RangeUsing) {
            Self::MacroBang
        } else if kind == TokenKind::Slash || (kind == TokenKind::Bang && boundary) {
            Self::EffectPrefix
        } else if kind == TokenKind::Minus {
            Self::Minus
        } else if (kind == TokenKind::Gt && self != Self::Minus)
            || (lifetime && self != Self::Reference)
            || (kind == TokenKind::Ident && matches!(spelling, "true" | "false" | "type"))
            || matches!(kind, TokenKind::Bang | TokenKind::Literal { .. }
                | TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace)
        {
            Self::ClauseBoundary
        } else {
            Self::Other
        }
    }

    fn header_brace(self, function: bool, text: &str, start: usize) -> bool {
        match self {
            Self::MacroBang | Self::ContractMacroBang | Self::PredicateBang => true,
            Self::EffectPrefix | Self::Using => function,
            Self::RangeUsing => function && range_using_brace(text, start),
            Self::Other | Self::Name | Self::Minus | Self::For | Self::ForAngle | Self::LifetimeBinder
            | Self::Reference | Self::Dot | Self::Range | Self::ClauseBoundary
            | Self::Comma | Self::PredicateKeyword | Self::PredicateGroup
            | Self::Contract | Self::ContractName => false,
        }
    }
}

/// Match the parser's `verify::at_using_clause_at`. In `..using {}`, the name
/// can finish the range and the empty group can be the entire function body.
fn range_using_brace(text: &str, start: usize) -> bool {
    let mut at = start.saturating_add(1);
    let Some((first, lo, hi)) = next_non_trivia(text, &mut at) else { return false };
    if first == TokenKind::CloseBrace {
        let Some((after, lo, hi)) = next_non_trivia(text, &mut at) else { return false };
        return matches!(after, TokenKind::OpenBrace | TokenKind::Semi)
            || (after == TokenKind::Ident && text.get(lo..hi).is_some_and(|word| {
                word == "where" || HeaderTail::is_contract(word)
            }))
            || (matches!(after, TokenKind::Slash | TokenKind::Bang)
                && matches!(next_non_trivia(text, &mut at), Some((TokenKind::OpenBrace
                    | TokenKind::Ident | TokenKind::RawIdent, _, _))));
    }
    // A nonempty capability group begins with `mut` or `name:`, never `path::`.
    if !matches!(first, TokenKind::Ident | TokenKind::RawIdent) {
        return false;
    }
    if text.get(lo..hi) == Some("mut") {
        return true;
    }
    matches!(next_non_trivia(text, &mut at), Some((TokenKind::Colon, _, end))
        if text.as_bytes().get(end) != Some(&b':'))
}

/// The item being skipped: nothing inside it is read.
#[derive(Clone, Copy)]
struct Skip {
    kind: NestedKind,
    start: u32,
    block: u32,
    /// Ends at the `}` of its first top-level body brace (else only at a `;`).
    body: bool,
    tail: HeaderTail,
    depth: u32,
    in_body: bool,
    /// The offset after the `}` that closed a candidate body: the item ends there
    /// unless the next token says the group was a const argument (`Tr<{ N }>`).
    closed: Option<u32>,
}

/// The keywords read so far of a statement that may be an item.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Lead {
    None,
    /// A modifier such as `unsafe` or `comptime`: an item only if an item keyword follows.
    Qualifier,
    /// `extern`, then perhaps an ABI string: `crate`, `fn`, or a block.
    Extern,
    /// `const`: a name (an item), `fn`/`trait`/`impl` and their qualifiers, or `{` (an inline const).
    Const,
    /// `static`: an item unless a closure follows.
    Static,
    /// `union`: an item when a name follows.
    Union,
    /// `macro_rules`: an item when `!` follows.
    MacroRules,
}

fn has_body(kind: NestedKind) -> bool {
    !matches!(
        kind,
        NestedKind::Use
            | NestedKind::ExternCrate
            | NestedKind::Const
            | NestedKind::Static
            | NestedKind::TypeAlias
    )
}

/// The item a keyword starts on its own.
fn item_word(word: &str) -> Option<NestedKind> {
    Some(match word {
        "impl" => NestedKind::Impl,
        "use" => NestedKind::Use,
        "fn" => NestedKind::Fn,
        "struct" => NestedKind::Struct,
        "enum" => NestedKind::Enum,
        "trait" => NestedKind::Trait,
        "type" => NestedKind::TypeAlias,
        "mod" => NestedKind::Mod,
        // A keyword in every edition (the Reference, "Keywords", reserved): never a plain name.
        "macro" => NestedKind::Macro,
        _ => return None,
    })
}

fn lead_word(word: &str) -> Lead {
    use parser::FnQualifier;
    // This scan covers all editions, including async and generator items.
    if let Some(qualifier) = FnQualifier::from_word(word, parser::Edition::CURRENT) {
        return match qualifier {
            FnQualifier::Extern => Lead::Extern,
            FnQualifier::Const => Lead::Const,
            FnQualifier::Ghost | FnQualifier::Proof | FnQualifier::Spec | FnQualifier::Pure
            | FnQualifier::Comptime | FnQualifier::Default | FnQualifier::Final | FnQualifier::Async
            | FnQualifier::Gen | FnQualifier::Unsafe | FnQualifier::Safe => Lead::Qualifier,
        };
    }
    match word {
        "auto" => Lead::Qualifier,
        "static" => Lead::Static,
        "union" => Lead::Union,
        "macro_rules" => Lead::MacroRules,
        _ => Lead::None,
    }
}

/// A keyword an expression's `!` may follow (`if !(a)`): never a macro's name.
pub(crate) fn not_a_macro(word: &str) -> bool {
    matches!(
        word,
        "if" | "while"
            | "match"
            | "return"
            | "in"
            | "break"
            | "yield"
            | "else"
            | "move"
            | "mut"
            | "ref"
    )
}

/// Whether `rest`, the text right after a `$`, is the word `crate` (a `$crate` path's first
/// segment: [`scan`] lists a statement call whose path starts with it).
fn dollar_crate(rest: &str) -> bool {
    rest.strip_prefix("crate")
        .is_some_and(|after| !after.starts_with(|c: char| c.is_alphanumeric() || c == '_'))
}

fn offset(at: usize) -> u32 {
    // Scan input and cfg ranges are bounded to u32 before tokenization.
    u32::try_from(at).unwrap_or(u32::MAX)
}

/// Whether the text can write a block module or contain a statement macro call.
pub fn may_write_block(text: &str) -> bool {
    const WORDS: [&str; 8] = ["impl", "struct", "enum", "union", "type", "trait", "mod", "extern"];
    text.contains('!') || WORDS.into_iter().any(|word| text.contains(word))
}

/// One piece of a filtered `#[cfg(...)]` or gating `#[cfg_attr(...)]` attribute emitted by
/// [`for_each_cfg_attr`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CfgEmit<'a> {
    /// Synthetic wrapper text (`"#[cfg_attr("`, `", "`, `")]\n"`, `"\n"`).
    Lit(&'a str),
    /// A verbatim slice of the source `text` (so callers can remap token marks via `Copied`).
    Src(Range),
}

/// Calls `f` with the [`CfgEmit`] pieces of every gating outer `#[cfg(...)]` attribute (and
/// every gating `cfg(...)` payload inside `#[cfg_attr(pred, ...)]`, to arbitrary nesting depth)
/// found in `range`, skipping `#![...]` inner attributes and non-gating attributes or `cfg_attr`
/// payloads such as `non_exhaustive`, `derive(...)`, `allow(...)`, `doc = ...`, or `serde(...)`.
pub fn for_each_cfg_attr(
    text: &str,
    range: Range,
    alloc: Alloc<'_>,
    mut f: impl FnMut(CfgEmit<'_>),
) {
    visit_cfg_gates(text, range, alloc, |preds, _, leaf| {
        if preds.is_empty() {
            f(CfgEmit::Lit("#[cfg("));
            f(CfgEmit::Src(leaf));
            f(CfgEmit::Lit(")]\n"));
            return;
        }
        f(CfgEmit::Lit("#["));
        for &p in preds {
            f(CfgEmit::Lit("cfg_attr("));
            f(CfgEmit::Src(p));
            f(CfgEmit::Lit(", "));
        }
        f(CfgEmit::Lit("cfg("));
        f(CfgEmit::Src(leaf));
        f(CfgEmit::Lit(")"));
        for _ in preds {
            f(CfgEmit::Lit(")"));
        }
        f(CfgEmit::Lit("]\n"));
    });
}

/// Visit each cfg leaf with its predicate stack and the length of the prefix still
/// open from the previous leaf. Rendering needs the whole path, hashing only the suffix.
fn visit_cfg_gates(
    text: &str,
    range: Range,
    alloc: Alloc<'_>,
    mut visit: impl FnMut(&[Range], usize, Range),
) {
    // Scan a balanced attribute body once. Only descend into unqualified cfg_attr
    // payloads. Groups in predicates, cfg leaves and inert arguments are opaque.
    fn walk(
        body: &str,
        base: usize,
        preds: &mut Vec<Range>,
        visit: &mut impl FnMut(&[Range], usize, Range),
    ) using alloc: Alloc<'_> {
        #[derive(Clone, Copy)]
        enum Part {
            Name,
            Cfg,
            CfgAttr,
            Predicate(usize),
            Leaf(usize),
            Ignore,
        }
        preds.clear();
        let mut shared = 0;
        let mut part = Part::Name;
        let mut depth = 0usize;
        let mut at = 0usize;
        for tok in tokenize(body, FrontmatterAllowed::No, Cpu::BASELINE) {
            let start = at;
            let Ok(len) = usize::try_from(tok.len) else { return };
            at += len;
            let kind = tok.kind;
            if is_trivia(kind) {
                continue;
            }
            let open =
                matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace);
            let close =
                matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace);
            if depth != 0 {
                if open {
                    depth += 1;
                } else if close {
                    depth -= 1;
                }
                continue;
            }
            if close {
                if kind != TokenKind::CloseParen {
                    return;
                }
                if let Part::Leaf(inner) = part {
                    visit(preds, shared, Range { start: offset(base + inner), end: offset(base + start) });
                    shared = preds.len();
                } else if !matches!(part, Part::Predicate(_)) {
                    preds.pop();
                    shared = shared.min(preds.len());
                }
                if preds.is_empty() {
                    return;
                }
                part = Part::Ignore;
            } else if kind == TokenKind::Comma && !matches!(part, Part::Leaf(_)) {
                if let Part::Predicate(inner) = part {
                    // Keep the newline terminating a trailing line comment before the comma.
                    let Some(predicate) = body.get(inner..start) else { return };
                    if predicate.trim().is_empty() {
                        part = Part::Predicate(at);
                        continue;
                    }
                    preds.push(Range { start: offset(base + inner), end: offset(base + start) });
                } else if preds.is_empty() {
                    return;
                }
                part = Part::Name;
            } else if open {
                part = match part {
                    Part::Cfg if kind == TokenKind::OpenParen => Part::Leaf(at),
                    Part::CfgAttr if kind == TokenKind::OpenParen => Part::Predicate(at),
                    Part::Predicate(_) | Part::Leaf(_) => {
                        depth = 1;
                        part
                    }
                    Part::Name | Part::Cfg | Part::CfgAttr | Part::Ignore => {
                        depth = 1;
                        Part::Ignore
                    }
                };
            } else if matches!(part, Part::Name | Part::Cfg | Part::CfgAttr) {
                part = if matches!(part, Part::Name)
                    && matches!(kind, TokenKind::Ident | TokenKind::RawIdent)
                {
                    let Some(name) = body.get(start..at) else { return };
                    match unraw_ident(name) {
                        "cfg" => Part::Cfg,
                        "cfg_attr" => Part::CfgAttr,
                        _ => Part::Ignore,
                    }
                } else {
                    Part::Ignore
                };
            }
        }
    }

    if range.end <= range.start {
        return;
    }
    let (Ok(r_start), Ok(r_end)) = (usize::try_from(range.start), usize::try_from(range.end))
    else {
        return;
    };
    let Some(slice) = text.get(r_start..r_end) else {
        return;
    };
    if !slice.contains("cfg") {
        return;
    }
    #[derive(Clone, Copy)]
    enum State {
        Idle,
        Pound { start: usize },
        SkipInner { depth: u32 },
        Attr { start: usize, body_start: usize, depth: u32 },
    }
    let mut state = State::Idle;
    let mut at = 0usize;
    let mut preds = vector::<Range>(alloc);
    for tok in tokenize(slice, FrontmatterAllowed::No, Cpu::BASELINE) {
        let t_start = at;
        let Ok(len) = usize::try_from(tok.len) else {
            return;
        };
        at += len;
        let kind = tok.kind;
        if matches!(
            kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        let open =
            matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace);
        let close =
            matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace);
        state = match state {
            State::Idle => {
                if kind == TokenKind::Pound {
                    State::Pound { start: t_start }
                } else {
                    State::Idle
                }
            }
            State::Pound { start } => {
                if kind == TokenKind::OpenBracket {
                    State::Attr { start, body_start: at, depth: 1 }
                } else if kind == TokenKind::Bang {
                    State::SkipInner { depth: 0 }
                } else if kind == TokenKind::Pound {
                    State::Pound { start: t_start }
                } else {
                    State::Idle
                }
            }
            State::SkipInner { depth } => {
                if depth == 0 {
                    if kind == TokenKind::OpenBracket {
                        State::SkipInner { depth: 1 }
                    } else {
                        State::Idle
                    }
                } else if open {
                    State::SkipInner { depth: depth.saturating_add(1) }
                } else if close {
                    let next = depth - 1;
                    if next == 0 { State::Idle } else { State::SkipInner { depth: next } }
                } else {
                    State::SkipInner { depth }
                }
            }
            State::Attr { start, body_start, depth } => {
                if open {
                    State::Attr { start, body_start, depth: depth.saturating_add(1) }
                } else if close {
                    let next = depth - 1;
                    if next == 0 {
                        if let (TokenKind::CloseBracket, Some(body)) =
                            (kind, slice.get(body_start..t_start))
                        {
                            with alloc = alloc {
                                walk(body, r_start + body_start, &mut preds, &mut visit);
                            }
                        }
                        State::Idle
                    } else {
                        State::Attr { start, body_start, depth: next }
                    }
                } else {
                    State::Attr { start, body_start, depth }
                }
            }
        };
    }
}

/// Whether `text` contains a direct macro invocation `ident!(...)`, `ident![...]`, or
/// `ident!{...}` outside strings, comments, and `#[...]` / `#![...]` attributes. Does not
/// match unary `!expr`, `!=`, `-> !`, or `if !(x)`.
pub fn has_macro_call(text: &str) -> bool {
    if u32::try_from(text.len()).is_err() {
        return true;
    }
    if !text.contains('!') {
        return false;
    }
    let mut at = 0usize;
    let mut after_pound = false;
    let mut attr_depth = 0u32;
    let mut after_ident = false;
    let mut after_bang = false;
    for tok in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = at;
        let Ok(len) = usize::try_from(tok.len) else {
            return false;
        };
        at += len;
        let kind = tok.kind;
        if matches!(
            kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        if attr_depth > 0 {
            match classify_token(kind) {
                Group(D::OpenParen | D::OpenBracket | D::OpenBrace) => {
                    let Some(next) = attr_depth.checked_add(1) else {
                        return true;
                    };
                    attr_depth = next;
                }
                Group(D::CloseParen | D::CloseBracket | D::CloseBrace) => {
                    attr_depth -= 1;
                }
                Leaf(_) => {}
            }
            continue;
        }
        let was_pound = core::mem::take(&mut after_pound);
        let was_ident = core::mem::take(&mut after_ident);
        let was_bang = core::mem::take(&mut after_bang);
        match classify_token(kind) {
            Leaf(L::Pound) => {
                after_pound = true;
            }
            Leaf(L::Bang) if was_pound => {
                after_pound = true;
            }
            Group(D::OpenBracket) if was_pound => {
                attr_depth = 1;
            }
            Group(D::OpenParen | D::OpenBracket | D::OpenBrace) if was_bang => {
                return true;
            }
            Leaf(L::Bang) if was_ident => {
                after_bang = true;
            }
            Leaf(L::Ident) => {
                after_ident = text.get(start..at).is_some_and(|w| !not_a_macro(w));
            }
            Leaf(L::RawIdent) => {
                after_ident = true;
            }
            Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Unknown | L::InvalidIdent)
                | Leaf(L::Semi | L::Comma | L::Bang | L::Dollar)
                | Leaf(L::Colon | L::Or | L::Lt | L::Plus)
                | Leaf(L::Star | L::Question) | Group(_) => {}
        }
    }
    false
}

/// Whether `text` contains any brace block `{ ... }` whose interior passes [`may_write_block`],
/// OR a direct macro invocation outside attributes ([`has_macro_call`], e.g. `type A = [u8;
/// make_len!()];` where `make_len!()` expands to an item-declaring block).
/// Unlike calling [`may_write_block`] on an entire item (which always matches the item's own
/// leading `struct`/`enum`/`union`/`type`/`trait`/`impl` keyword), this inspects only brace
/// interiors and direct macro invocations so ordinary headers return `false`.
pub fn has_writing_block(text: &str) -> bool {
    if u32::try_from(text.len()).is_err() {
        return true;
    }
    if has_macro_call(text) {
        return true;
    }
    if !text.contains('{') {
        return false;
    }
    let mut at = 0usize;
    let mut depth = 0u32;
    let mut start = 0usize;
    for tok in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let Ok(len) = usize::try_from(tok.len) else {
            return false;
        };
        match classify_token(tok.kind) {
            Group(D::OpenBrace) => {
                if depth == 0 {
                    start = at + len;
                }
                depth = depth.saturating_add(1);
            }
            Group(D::CloseBrace) if depth > 0 => {
                depth -= 1;
                if depth == 0 && text.get(start..at).is_some_and(may_write_block) {
                    return true;
                }
            }
            Leaf(_) | Group(D::OpenParen | D::OpenBracket)
            | Group(D::CloseParen | D::CloseBracket | D::CloseBrace) => {}
        }
        at += len;
    }
    depth > 0 && text.get(start..).is_some_and(may_write_block)
}

/// Byte offsets `(open, close)` of the first non-macro `{ ... }` group at depth 0 outside `(...)`,
/// `[...]`, and `<...>` (ignoring `->` and `=>`), i.e. the container body of a `trait`,
/// `struct`, `enum`, or `union`. `None` for tuple/unit structs, trait aliases, and bodyless items.
fn outer_brace_span(text: &str) -> Option<(usize, usize)> {
    if u32::try_from(text.len()).is_err() {
        return None;
    }
    if !text.contains('{') {
        return None;
    }
    let mut at = 0usize;
    let mut brace = 0u32;
    let mut group = 0u32;
    let mut angle = 0u32;
    let mut prev_arrow = false;
    let mut prev_const = false;
    let mut tail = HeaderTail::START;
    let mut open: Option<usize> = None;
    for tok in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let Ok(len) = usize::try_from(tok.len) else {
            return None;
        };
        let kind = tok.kind;
        if let Some(open_pos) = open {
            match classify_token(kind) {
                Group(D::OpenBrace) => brace = brace.saturating_add(1),
                Group(D::CloseBrace) => {
                    brace = brace.saturating_sub(1);
                    if brace == 0 {
                        return Some((open_pos, at));
                    }
                }
                Leaf(_) | Group(D::OpenParen | D::OpenBracket)
                | Group(D::CloseParen | D::CloseBracket) => {}
            }
            at += len;
            continue;
        }
        match classify_token(kind) {
            Group(D::OpenParen | D::OpenBracket) => group = group.saturating_add(1),
            Group(D::CloseParen | D::CloseBracket) => group = group.saturating_sub(1),
            Group(D::OpenBrace) => {
                if brace == 0 && group == 0 && angle == 0 && !prev_const
                    && !tail.header_brace(false, text, at)
                {
                    open = Some(at);
                    brace = 1;
                } else {
                    brace = brace.saturating_add(1);
                }
            }
            Group(D::CloseBrace) => brace = brace.saturating_sub(1),
            Leaf(L::Lt) if brace == 0 && group == 0 => angle = angle.saturating_add(1),
            Leaf(L::Gt) if brace == 0 && group == 0 && !prev_arrow => {
                angle = angle.saturating_sub(1)
            }
            Leaf(_) => {}
        }
        if !matches!(
            kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            prev_arrow = matches!(kind, TokenKind::Minus | TokenKind::Eq);
            let spelling = text.get(at..at.checked_add(len)?)?;
            prev_const = kind == TokenKind::Ident && spelling == "const";
            tail = tail.advance(kind, spelling);
        }
        at += len;
    }
    None
}

/// The header of a `trait` item before its `{ ... }` associated-item body (generics, supertraits,
/// and `where` clause), shared by `names_digest`, `blaze-scope`, and `front2` so const blocks in
/// the trait header are scanned without treating the associated-item list as a code block.
pub fn trait_head(text: &str) -> &str {
    match outer_brace_span(text) {
        Some((open, _)) => text.get(..open).unwrap_or(text).trim_end(),
        None => text,
    }
}

/// Whether a `struct`, `enum`, or `union` item contains a head-level const block whose interior
/// passes [`may_write_block`] (in its generics/`where` clause, tuple fields, record field types
/// or defaults, or enum discriminants), without counting the item's own `{ fields/variants }`
/// braces or plain struct-variant braces.
pub fn adt_has_writing_block(text: &str) -> bool {
    match outer_brace_span(text) {
        Some((open, close)) => {
            text.get(..open).is_some_and(has_writing_block)
                || text.get(open + 1..close).is_some_and(has_writing_block)
        }
        None => has_writing_block(text),
    }
}

/// Bare, unqualified standard-library expression macros that never expand to module-level
/// items (only expressions/statements), sorted lexicographically for binary search.
///
/// Used by [`digest_body_blocks`] (called from `names_digest.rs`) to hash only the body's
/// written-block and std-macro call shape instead of the whole body text when no other item
/// or macro call appears, keeping real-world `#[test]` and library body edits on the `Ready`
/// path.
///
/// Soundness companion (Rule 21): `blaze-cli/src/engine_names.rs` (`has_shadowed_expr_macro`)
/// checks whether a non-stdlib crate defines, imports, or `#[macro_use]`s any of these names
/// (or sets `#[no_implicit_prelude]` / emits a failed macro call) and records `definition_cell`
/// reads when shadowed so `CrateScope` still invalidates on body edits.
pub const STD_EXPR_MACROS: [&str; 30] = [
    "assert",
    "assert_eq",
    "assert_ne",
    "cfg",
    "column",
    "concat",
    "dbg",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "env",
    "eprint",
    "eprintln",
    "file",
    "format",
    "format_args",
    "line",
    "matches",
    "module_path",
    "option_env",
    "panic",
    "print",
    "println",
    "stringify",
    "todo",
    "unimplemented",
    "unreachable",
    "vec",
    "write",
    "writeln",
];

/// Whether `name` is one of [`STD_EXPR_MACROS`].
pub fn is_std_expr_macro(name: &str) -> bool {
    STD_EXPR_MACROS.binary_search(&name).is_ok()
}

/// Maps a [`STD_EXPR_MACROS`] call's top-level argument count and `;` presence to the
/// equivalence class of macro arms whose expansion block structure can differ (so editing
/// arguments within the same arm leaves the surface digest unchanged while switching arms
/// that add/remove expansion blocks moves it).
fn std_expr_arg_bucket(name: &str, arg_count: u16, has_semi: bool) -> u16 {
    match name {
        // Literal builtins (`resolve.rs` `LITERAL_BUILTINS`) and `format_args!` / `matches!`
        // expand to 0 written blocks regardless of argument count.
        "cfg" | "column" | "concat" | "env" | "file" | "format_args" | "line" | "matches"
        | "module_path" | "option_env" | "stringify" => 0,
        // `dbg!(a, b, c)` expands recursively to one `$crate::dbg!` call per argument.
        "dbg" => arg_count,
        // `assert!` / `debug_assert!`: 1 arg (no fmt) vs 2+ args (expands to `$crate::panic!`).
        "assert" | "debug_assert" => arg_count.min(2),
        // `assert_eq!` / `assert_ne!` / `debug_assert_eq!` / `debug_assert_ne!`:
        // 2 args (`Option::None`) vs 3+ args (`Some(format_args!(...))`).
        "assert_eq" | "assert_ne" | "debug_assert_eq" | "debug_assert_ne" => arg_count.min(3),
        // `panic!` / `todo!` / `unimplemented!` / `unreachable!`: 0 vs 1 vs 2+ args.
        "panic" | "todo" | "unimplemented" | "unreachable" => arg_count.min(2),
        // `print!` / `println!` / `eprint!` / `eprintln!` / `format!`: 0 vs 1+ args.
        "print" | "println" | "eprint" | "eprintln" | "format" => arg_count.min(1),
        // `write!` / `writeln!`: 0 vs 1 (`writeln!(dst)`) vs 2+ (`writeln!(dst, fmt, ...)`).
        "write" | "writeln" => arg_count.min(2),
        // `vec!`: empty vs `[x; n]` vs `[a, b, ...]`.
        "vec" => {
            if has_semi {
                2
            } else {
                arg_count.min(1)
            }
        }
        _ => arg_count,
    }
}

/// One bare [`STD_EXPR_MACROS`] call recorded while checking whether a [`NestedCall`]'s arguments
/// contain only ordinary expression tokens and nested bare [`STD_EXPR_MACROS`] calls.
#[derive(Clone, Copy)]
struct StdCallRec {
    macro_idx: u8,
    delim: u8,
    arg_count: u16,
    in_arg: bool,
    has_semi: bool,
    arg_brace_depth: u16,
}

const MAX_STD_ARG_BRACKETS: usize = 64;
const MAX_STD_ARG_CALLS: usize = 64;

/// Classifies a [`NestedCall`] as a pure bare [`STD_EXPR_MACROS`] call whose prefix attributes
/// (if any) are inert (`!attrs_emit`) and whose argument tree contains no item keywords
/// (`ITEM_WORDS`), no `#` attributes, and no non-std / path-qualified / raw / `$` macro calls.
///
/// Returns `Some((calls, count))` with the outer call at index `0` followed by any nested bare
/// [`STD_EXPR_MACROS`] calls in text order, or `None` when the caller must hash the call's exact
/// source slice verbatim.
fn std_expr_call_shape(
    text: &str,
    call: NestedCall,
) -> Option<([StdCallRec; MAX_STD_ARG_CALLS], usize)> {
    let path_start = usize::try_from(call.path.start).ok()?;
    let path_end = usize::try_from(call.path.end).ok()?;
    let range_start = usize::try_from(call.range.start).ok()?;
    let range_end = usize::try_from(call.range.end).ok()?;
    if range_start > path_start || path_end > range_end {
        return None;
    }
    let path = text.get(path_start..path_end)?;
    let macro_idx =
        STD_EXPR_MACROS.binary_search(&path).ok().and_then(|idx| u8::try_from(idx).ok())?;
    let prefix = text.get(range_start..path_start)?;
    if !prefix.is_empty() && attrs_emit(prefix) {
        return None;
    }
    let tail = text.get(path_end..range_end)?;

    #[derive(Clone, Copy)]
    enum ArgFrame {
        Call { call_idx: u16, close: TokenKind },
        Other { close: TokenKind, is_brace: bool },
    }

    #[derive(Clone, Copy)]
    enum ArgPrev {
        Other,
        Colon,
        DoubleColon,
        Dollar,
        Ident { std_idx: Option<u8>, not_macro: bool },
        RawOrGroup,
        Bang { std_idx: Option<u8> },
    }

    let mut stack =
        [ArgFrame::Other { close: TokenKind::CloseParen, is_brace: false }; MAX_STD_ARG_BRACKETS];
    let mut sp = 0usize;
    let mut calls = [StdCallRec {
        macro_idx: 0,
        delim: 0,
        arg_count: 0,
        in_arg: false,
        has_semi: false,
        arg_brace_depth: 0,
    }; MAX_STD_ARG_CALLS];
    let mut call_count = 0usize;
    let mut arg_brace_depth = 0u16;
    let mut prev = ArgPrev::Other;
    // 0: expecting `!`; 1: expecting opening delimiter; 2: inside arguments; 3: outer call closed.
    let mut stage = 0u8;
    let mut at = 0usize;

    for token in tokenize(tail, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = at;
        let len = usize::try_from(token.len).ok()?;
        let end = at.checked_add(len)?;
        at = end;
        let kind = token.kind;
        if matches!(
            kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        if stage == 0 {
            if kind != TokenKind::Bang {
                return None;
            }
            stage = 1;
            continue;
        }
        if stage == 1 {
            let (delim, close) = opening_delimiter(kind)?;
            *calls.get_mut(0)? = StdCallRec {
                macro_idx,
                delim,
                arg_count: 0,
                in_arg: false,
                has_semi: false,
                arg_brace_depth: 0,
            };
            call_count = 1;
            *stack.get_mut(0)? = ArgFrame::Call { call_idx: 0, close };
            sp = 1;
            stage = 2;
            continue;
        }
        if stage == 3 {
            return None;
        }

        let active = match sp.checked_sub(1).and_then(|top| stack.get(top)).copied() {
            Some(ArgFrame::Call { call_idx, close }) if kind != close => calls.get_mut(usize::from(call_idx)),
            Some(ArgFrame::Call { .. }) | Some(ArgFrame::Other { .. }) | None => None,
        };
        if let Some(rec) = active {
            match classify_token(kind) {
                Leaf(L::Comma) => rec.in_arg = false,
                Leaf(L::Semi) => {
                    rec.has_semi = true;
                    rec.in_arg = false;
                }
                Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Ident | L::RawIdent)
                    | Leaf(L::Unknown | L::InvalidIdent | L::Pound)
                    | Leaf(L::Bang | L::Dollar | L::Colon | L::Or)
                    | Leaf(L::Lt | L::Plus | L::Star | L::Question)
                    | Group(_) => {
                    if !rec.in_arg {
                        rec.arg_count = rec.arg_count.checked_add(1)?;
                        rec.in_arg = true;
                    }
                }
            }
        }

        if let Some((delim, close)) = opening_delimiter(kind) {
            if let ArgPrev::Bang { std_idx } = prev {
                let nested_idx = std_idx?;
                if call_count >= MAX_STD_ARG_CALLS || sp >= MAX_STD_ARG_BRACKETS {
                    return None;
                }
                let call_idx = u16::try_from(call_count).ok()?;
                *calls.get_mut(call_count)? = StdCallRec {
                    macro_idx: nested_idx,
                    delim,
                    arg_count: 0,
                    in_arg: false,
                    has_semi: false,
                    arg_brace_depth,
                };
                call_count += 1;
                *stack.get_mut(sp)? = ArgFrame::Call { call_idx, close };
                sp += 1;
                prev = ArgPrev::Other;
                continue;
            }
            if sp >= MAX_STD_ARG_BRACKETS {
                return None;
            }
            let is_brace = kind == TokenKind::OpenBrace;
            if is_brace {
                arg_brace_depth = arg_brace_depth.checked_add(1)?;
            }
            *stack.get_mut(sp)? = ArgFrame::Other { close, is_brace };
            sp += 1;
            prev = ArgPrev::Other;
            continue;
        }

        if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
            let new_sp = sp.checked_sub(1)?;
            let top = *stack.get(new_sp)?;
            sp = new_sp;
            match top {
                ArgFrame::Call { close, .. } => {
                    if kind != close {
                        return None;
                    }
                }
                ArgFrame::Other { close, is_brace } => {
                    if kind != close {
                        return None;
                    }
                    if is_brace {
                        arg_brace_depth = arg_brace_depth.saturating_sub(1);
                    }
                }
            }
            prev = if kind == TokenKind::CloseParen { ArgPrev::RawOrGroup } else { ArgPrev::Other };
            if sp == 0 {
                stage = 3;
            }
            continue;
        }

        if kind == TokenKind::Pound {
            return None;
        }

        if kind == TokenKind::Ident {
            let word = tail.get(start..at)?;
            if ITEM_WORDS.contains(&word) {
                return None;
            }
            let qualified = matches!(prev, ArgPrev::DoubleColon | ArgPrev::Dollar);
            let std_idx = if qualified {
                None
            } else {
                STD_EXPR_MACROS.binary_search(&word).ok().and_then(|idx| u8::try_from(idx).ok())
            };
            prev = ArgPrev::Ident { std_idx, not_macro: not_a_macro(word) };
            continue;
        }

        prev = match classify_token(kind) {
            Leaf(L::Colon) => match prev {
                ArgPrev::Colon => ArgPrev::DoubleColon,
                ArgPrev::Other | ArgPrev::DoubleColon | ArgPrev::Dollar | ArgPrev::Ident { .. }
                | ArgPrev::RawOrGroup | ArgPrev::Bang { .. } => ArgPrev::Colon,
            },
            Leaf(L::Bang) => match prev {
                ArgPrev::Ident { std_idx, not_macro: false } => ArgPrev::Bang { std_idx },
                ArgPrev::RawOrGroup | ArgPrev::Dollar => ArgPrev::Bang { std_idx: None },
                ArgPrev::Other | ArgPrev::Colon | ArgPrev::DoubleColon | ArgPrev::Bang { .. }
                | ArgPrev::Ident { not_macro: true, .. } => ArgPrev::Other,
            },
            Leaf(L::Dollar) => ArgPrev::Dollar,
            Leaf(L::RawIdent) => ArgPrev::RawOrGroup,
            Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Ident | L::Unknown)
                | Leaf(L::InvalidIdent | L::Semi | L::Comma)
                | Leaf(L::Pound | L::Or | L::Lt | L::Plus)
                | Leaf(L::Star | L::Question) | Group(_) => ArgPrev::Other,
        };
    }

    if stage != 3 || sp != 0 {
        return None;
    }
    Some((calls, call_count))
}

/// A leaf reuses the first `shared` predicates of the previous path. Counts and
/// byte lengths frame the remaining predicates and leaf even for arbitrary source
/// bytes. Each predicate is fed only once, regardless of the number of descendants.
fn feed_cfg_attrs(
    text: &str,
    range: Range,
    feed: &mut impl FnMut(&[u8]),
) -> bool using alloc: Alloc<'_> {
    let mut emitted = false;
    visit_cfg_gates(text, range, alloc, |preds, shared, leaf| {
        let Some(suffix) = preds.get(shared..) else { return };
        emitted = true;
        feed(&[1]);
        feed(&offset(shared).to_le_bytes());
        feed(&offset(suffix.len()).to_le_bytes());
        for &r in suffix.iter().chain(core::iter::once(&leaf)) {
            let Some(predicate) = r.get(text) else { return };
            feed(&offset(predicate.len()).to_le_bytes());
            feed(predicate.as_bytes());
        }
    });
    emitted
}

/// Feeds a terminated `#[cfg]` / `#[cfg_attr]` slot into `feed`.
fn feed_cfg_slot(text: &str, range: Range, feed: &mut impl FnMut(&[u8])) using alloc: Alloc<'_> {
    feed_cfg_attrs(text, range, feed);
    feed(&[0]);
}

/// Digests the body-elided surface of a `Fn`/`Const`/`Static` item's whole text into `feed` for
/// `names_digest.rs` (Rule 21, Rule 30).
///
/// Driven directly from [`scan`] so the surface digest matches what `blaze-scope::blocks` /
/// `expanded_blocks::render` observes by construction:
/// - Returns `true` (`whole = true`, feeding no partial bytes) only when [`scan`] reports
///   [`NestedEnd::Unbalanced`] so syntax errors always invalidate `CrateScope`.
/// - Otherwise feeds no raw file/item byte offsets (Rule 71) and elides all ordinary
///   expression/statement tokens, non-written blocks, and inert attributes in the body, while
///   hashing:
///   1. The written-block open/close tree and each written block's gating `#[cfg]` / `#[cfg_attr]`
///      attributes (`Block::attrs`, `Block::elem_attrs`),
///   2. Every `NestedItem` in text order (both written-block items and unwritten-block local
///      `fn`/`const`/`static`/`use`/`macro_rules!`/`macro`/`extern` items with any enclosing
///      ancestor `#[cfg]` gates),
///   3. Every `NestedCall` in text order with its gating `#[cfg]` attributes: pure bare
///      [`STD_EXPR_MACROS`] calls hash their arm-bucket shape ([`std_expr_call_shape`]), while
///      every other macro call (non-std, path-qualified, raw, attributed, `include*!`, or calls
///      containing item keywords / `#` / nested non-std macros) hashes its exact source slice,
///   4. Every unbraced [`Nested::head_calls`] invocation with its gating `#[cfg]` attributes and
///      exact source slice.
pub fn digest_body_blocks(text: &str, feed: &mut impl FnMut(&[u8])) -> bool using alloc: Alloc<'_> {
    let nested = scan(text);
    if nested.end != NestedEnd::Whole {
        return true;
    }
    if nested.items.is_empty() && nested.calls.is_empty() && nested.head_calls.is_empty() {
        feed(&[0]);
        return false;
    }

    let blocks_len = nested.blocks.len();
    let mut written = vector::<bool>(alloc);
    written.resize(blocks_len, false);
    let mut mark_block = |start: u32| {
        let mut at = Some(start);
        for _ in 0..blocks_len {
            let Some(b) = at else { break };
            let Ok(index) = usize::try_from(b) else { break };
            let Some(slot) = written.get_mut(index) else { break };
            if core::mem::replace(slot, true) {
                break;
            }
            at = nested.blocks.get(index).and_then(|blk| blk.parent);
        }
    };
    for item in nested.items.iter() {
        if item.writes() {
            mark_block(item.block);
        }
    }
    for call in nested.calls.iter() {
        mark_block(call.block);
    }

    let is_written = |b: u32| {
        let Ok(index) = usize::try_from(b) else { return false };
        written.get(index).copied().unwrap_or(false)
    };

    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    enum DigestEvent {
        Close,
        Open(u32),
        Item(u32),
        Call(u32),
    }

    let mut events = vector::<(u32, DigestEvent)>(alloc);
    for (b, block) in nested.blocks.iter().enumerate() {
        let Ok(b_u32) = u32::try_from(b) else { return true };
        if is_written(b_u32) {
            events.push((block.open, DigestEvent::Open(b_u32)));
            events.push((block.close, DigestEvent::Close));
        }
    }
    let mut unwritten_count = 0usize;
    for (i, item) in nested.items.iter().enumerate() {
        let Ok(i_u32) = u32::try_from(i) else { return true };
        if is_written(item.block) {
            events.push((item.range.start, DigestEvent::Item(i_u32)));
        } else {
            unwritten_count += 1;
        }
    }
    for (i, call) in nested.calls.iter().enumerate() {
        let Ok(i_u32) = u32::try_from(i) else { return true };
        if is_written(call.block) {
            events.push((call.range.start, DigestEvent::Call(i_u32)));
        }
    }
    events.sort_unstable();

    let Ok(event_count) = u32::try_from(events.len()) else { return true };

    // Tag `2`: body-elided structural surface digest (written blocks, items, calls, head calls,
    // and unwritten-block items, without raw byte offsets).
    feed(&[2]);
    feed(&event_count.to_le_bytes());
    for &(_, event) in events.iter() {
        match event {
            DigestEvent::Open(b) => {
                feed(&[1]);
                let Ok(index) = usize::try_from(b) else { return true };
                if let Some(block) = nested.blocks.get(index) {
                    feed_cfg_slot(text, block.attrs, feed);
                    feed_cfg_slot(text, block.elem_attrs, feed);
                }
            }
            DigestEvent::Close => {
                feed(&[2]);
            }
            DigestEvent::Item(i) => {
                let Ok(index) = usize::try_from(i) else { return true };
                if let Some(item) = nested.items.get(index) {
                    feed(&[3, item.kind.digest_tag(), u8::from(item.body_writes), u8::from(item.surface)]);
                    let Some(own) = item.range.get(text) else { return true };
                    feed(own.as_bytes());
                }
            }
            DigestEvent::Call(i) => {
                let Ok(index) = usize::try_from(i) else { return true };
                if let Some(&call) = nested.calls.get(index) {
                    // Only a statement call may declare an item in this block.
                    if let Some((recs, count)) = std_expr_call_shape(text, call) {
                        feed(&[4, u8::from(call.expr)]);
                        feed_cfg_slot(text, call.attrs, feed);
                        feed_cfg_slot(text, call.elem_attrs, feed);
                        feed_cfg_slot(
                            text,
                            Range { start: call.range.start, end: call.path.start },
                            feed,
                        );
                        feed(&[u8::try_from(count).unwrap_or(u8::MAX)]);
                        for rec in recs.get(..count).unwrap_or(&[]).iter() {
                            let name = STD_EXPR_MACROS
                                .get(usize::from(rec.macro_idx))
                                .copied()
                                .unwrap_or("");
                            let bucket = std_expr_arg_bucket(name, rec.arg_count, rec.has_semi);
                            feed(&[rec.macro_idx, rec.delim]);
                            feed(&bucket.to_le_bytes());
                            feed(&rec.arg_brace_depth.to_le_bytes());
                        }
                    } else {
                        feed(&[5, u8::from(call.expr)]);
                        feed_cfg_slot(text, call.attrs, feed);
                        feed_cfg_slot(text, call.elem_attrs, feed);
                        let Some(own) = call.range.get(text) else { return true };
                        feed(own.as_bytes());
                    }
                }
            }
        }
    }

    // Tag `6`: direct unbraced macro calls in heads / const / static expressions (always verbatim).
    feed(&[6]);
    feed(&u32::try_from(nested.head_calls.len()).unwrap_or(u32::MAX).to_le_bytes());
    for &call in nested.head_calls.iter() {
        feed_cfg_slot(text, call.attrs, feed);
        feed_cfg_slot(text, call.elem_attrs, feed);
        let Some(own) = call.range.get(text) else { return true };
        feed(own.as_bytes());
    }

    // Tag `7`: local items in unwritten blocks (`fn`, `const`, `static`, `use`, `macro_rules!`,
    // `macro`, `extern`) plus any enclosing ancestor `#[cfg]` gates.
    feed(&[7]);
    feed(&u32::try_from(unwritten_count).unwrap_or(u32::MAX).to_le_bytes());
    if unwritten_count == 0 {
        return false;
    }

    // The scanner appends parents before their children. An ungated block passes
    // through its parent's key so inserting an inert scope cannot move the digest.
    let mut inherited = vector::<[u8; 32]>(alloc);
    inherited.reserve_exact(blocks_len);
    for block in nested.blocks.iter() {
        let parent = match block.parent {
            Some(p) => {
                let Ok(index) = usize::try_from(p) else { return true };
                let Some(&hash) = inherited.get(index) else { return true };
                hash
            }
            None => [0; 32],
        };
        if block.attrs.start == block.attrs.end && block.elem_attrs.start == block.elem_attrs.end {
            inherited.push(parent);
            continue;
        }
        let mut hash = blaze_blake3::Hasher::new();
        hash.update(b"blaze-zir/nested/cfg/v1");
        hash.update(&parent);
        let mut append = |bytes: &[u8]| {
            hash.update(bytes);
        };
        let stmt = feed_cfg_attrs(text, block.attrs, &mut append);
        append(&[0]);
        let elem = feed_cfg_attrs(text, block.elem_attrs, &mut append);
        append(&[0]);
        inherited.push(if stmt || elem { hash.finalize() } else { parent });
    }
    for item in nested.items.iter().filter(|i| !is_written(i.block)) {
        feed(&[item.kind.digest_tag(), u8::from(item.body_writes), u8::from(item.surface)]);
        let Ok(index) = usize::try_from(item.block) else { return true };
        let Some(hash) = inherited.get(index) else { return true };
        let Some(own) = item.range.get(text) else { return true };
        feed(hash);
        feed(&offset(own.len()).to_le_bytes());
        feed(own.as_bytes());
    }
    false
}

/// The words that begin an item (the Reference, "Items"), as a token of a text: an item a
/// macro writes into a block, or that its caller hands in, begins with one of them.
pub(crate) const ITEM_WORDS: [&str; 14] = [
    "mod",
    "type",
    "fn",
    "struct",
    "enum",
    "union",
    "impl",
    "use",
    "const",
    "static",
    "trait",
    "macro_rules",
    "macro",
    "extern",
];

/// Whether a macro's text may write an item: a `macro_rules!`'s rules or a `macro`'s
/// parameters and body (its definition), or a call's input (what the caller hands in, which a
/// transcriber may place). True when a token of it is an item's first word ([`ITEM_WORDS`]) or
/// a word, `!` and a bracket: a macro call, whose expansion may write anything (tokio's
/// `select!` writes `$crate::select!(@{ .. })`, and only that call's expansion the `mod`). A
/// superset: a matcher's literal `fn`, a `const { .. }` block, a `!` of a call that writes no
/// item each make it true; never false for a text that writes one. So a call in a block whose
/// definition and input are both false declares nothing there (`vec![1]`: alloc's `vec!`
/// writes paths and calls of functions only), and the names library need not expand it
/// (blaze-scope resolve.rs `expand_call`). One read of the text's tokens; the names library
/// keeps a definition's answer by its key (blaze-scope prepares.rs `Prepares::may_declare`).
/// It is [`may_declare_through`] with every `$crate` call's callee taken to write an item.
pub fn may_declare(text: &str) -> bool {
    may_declare_through(text, &mut |_| true)
}

/// The slice of `text` strictly after the first top-level `,` (outside balanced `(...)`,
/// `[...]`, `{...}` groups; string, raw-string, byte-string, char literals and comments are
/// single lexer tokens), or `None` when there is no top-level `,` and all delimiters balance.
/// When delimiters remain open at EOF, returns `Some(text)` conservatively so callers never
/// skip a malformed call that might declare an item.
pub fn after_first_top_level_comma(text: &str) -> Option<&str> {
    if u32::try_from(text.len()).is_err() {
        return Some(text);
    }
    let mut depth: u32 = 0;
    let mut at = 0usize;
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = usize::try_from(token.len).unwrap_or(0);
        at = at.saturating_add(len);
        match classify_token(token.kind) {
            Group(D::OpenParen | D::OpenBracket | D::OpenBrace) => {
                depth = depth.saturating_add(1);
            }
            Group(D::CloseParen | D::CloseBracket | D::CloseBrace) => {
                depth = depth.saturating_sub(1);
            }
            Leaf(L::Comma) if depth == 0 => {
                return text.get(at..);
            }
            Leaf(_) => {}
        }
    }
    if depth != 0 { Some(text) } else { None }
}

/// Whether the value arguments of a `format_args!` / `format_args_nl!` / `const_format_args!`
/// call may declare a block-local item or invoke a macro: only tokens after the first top-level
/// `,` are checked, because the first argument is the format template (which expands to a string
/// literal and can never declare items or blocks).
pub fn may_declare_format_args(text: &str) -> bool {
    after_first_top_level_comma(text).is_some_and(may_declare)
}

/// The most segments of a `$crate` path [`may_declare_through`] reads after `$crate`; a call
/// through a longer one is taken to write an item (rule 18: a bound, never a guess of "no").
const MAX_PATH_SEGMENTS: usize = 16;

/// Where [`may_declare_through`] is in a text's tokens.
#[derive(Clone, Copy)]
enum Through {
    Idle,
    /// After a word that may name a macro (`m`, `a::m`'s `m`, a metavariable's `m`).
    Word,
    /// After that word's `!`.
    Bang,
    /// After a `$`.
    Dollar,
    /// After `$crate` and this many segments of its path: a `::` or the call's `!` may follow.
    Path(usize),
    /// After the first `:` of a `::` in a `$crate` path.
    Colon(usize),
    /// After a `::` of a `$crate` path: a segment follows.
    Sep(usize),
    /// After a `$crate` path's `!`.
    PathBang(usize),
    /// After a `#` ([`effect_through`] alone).
    Pound,
    /// After a `)`: it may close a repetition (`$($m)+`) whose operator ends a macro's path.
    Close,
    /// After a `)` and the first `:` of a `::` separator (`$($seg)::+`).
    CloseColon,
    /// After a `)` and a `::` separator.
    CloseSep,
    /// After `#[`.
    AttrOpen,
    /// Reading an attribute's path: its first segment's range and how many segments so far.
    AttrPath {
        first: (usize, usize),
        segments: u32,
    },
}

impl Through {
    fn word<'t>(self, w: &'t str, segments: &mut [&'t str; MAX_PATH_SEGMENTS]) -> Option<Self> {
        match self {
            Self::Dollar if w == "crate" => Some(Self::Path(0)),
            Self::Sep(n) => {
                *segments.get_mut(n)? = w;
                Some(Self::Path(n + 1))
            }
            Self::Idle | Self::Word | Self::Bang | Self::Dollar | Self::Path(_) | Self::Colon(_)
            | Self::PathBang(_) | Self::Pound | Self::Close | Self::CloseColon | Self::CloseSep
            | Self::AttrOpen | Self::AttrPath { .. } => {
                Some(if not_a_macro(w) { Self::Idle } else { Self::Word })
            }
        }
    }

    // A repetition's `)`, optional `::` and operator can end a macro path like a word:
    // `$($m)+! { .. }`. This deliberately also accepts `(a) * !(b)`.
    fn punctuation(self, kind: TokenKind) -> Self {
        match self {
            Self::Path(n) if kind == TokenKind::Colon => Self::Colon(n),
            Self::Colon(n) if kind == TokenKind::Colon => Self::Sep(n),
            Self::Word | Self::Path(0) if kind == TokenKind::Bang => Self::Bang,
            Self::Path(n) if kind == TokenKind::Bang => Self::PathBang(n),
            Self::Close if kind == TokenKind::Colon => Self::CloseColon,
            Self::CloseColon if kind == TokenKind::Colon => Self::CloseSep,
            Self::Close | Self::CloseSep
                if matches!(kind, TokenKind::Star | TokenKind::Plus | TokenKind::Question) =>
            {
                Self::Word
            }
            Self::Idle | Self::Word | Self::Bang | Self::Dollar | Self::Path(_) | Self::Colon(_)
            | Self::Sep(_) | Self::PathBang(_) | Self::Pound | Self::Close | Self::CloseColon
            | Self::CloseSep | Self::AttrOpen | Self::AttrPath { .. } => {
                if kind == TokenKind::CloseParen {
                    Self::Close
                } else if kind == TokenKind::Dollar {
                    Self::Dollar
                } else {
                    Self::Idle
                }
            }
        }
    }
}

/// What a macro's expansion may do beyond the body it is called in (D189, point 3): one
/// record per macro DEFINITION, keyed by the definition (blaze-scope `macro_effect`).
/// `emits_surface`: it may write something seen outside the body ([`NestedItem::surface`]: an
/// `impl`, an extern block, an item under an attribute that is not inert). `binds_at_top`: it
/// may bind, at the top of the block it is called in, a name a later call's path starts with
/// (a `use`, a `macro_rules!` or `macro`, a `mod`, an `extern crate`), so the calls after it
/// resolve only once it is expanded. Both are supersets: never false for an expansion that
/// does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacroEffect {
    pub emits_surface: bool,
    pub binds_at_top: bool,
}

impl MacroEffect {
    /// Writes nothing seen outside, binds nothing.
    pub const NONE: MacroEffect = MacroEffect { emits_surface: false, binds_at_top: false };
    /// Not known to do less: a proc macro, a call resolved where the macro is called.
    pub const ANY: MacroEffect = MacroEffect { emits_surface: true, binds_at_top: true };

    /// Either's effect.
    #[must_use]
    pub fn or(self, other: MacroEffect) -> MacroEffect {
        MacroEffect {
            emits_surface: self.emits_surface || other.emits_surface,
            binds_at_top: self.binds_at_top || other.binds_at_top,
        }
    }
}

/// The words whose item [`MacroEffect::emits_surface`] (an `impl`; `extern`: an extern block,
/// or `extern "C" fn`, read as one: a superset).
const SURFACE_WORDS: [&str; 2] = ["impl", "extern"];

/// The words whose item may bind a name a later call's path starts with
/// ([`MacroEffect::binds_at_top`]): the Reference, "Macros By Example", "Scoping, exporting,
/// and importing" (`macro_rules!` textual scope), "Use declarations", "Modules", "Extern
/// crate declarations".
const BINDING_WORDS: [&str; 5] = ["use", "macro_rules", "macro", "mod", "extern"];

/// [`MacroEffect`] of a macro definition's text (a `macro_rules!`'s rules, a `macro`'s
/// parameters or body): its own words ([`SURFACE_WORDS`], [`BINDING_WORDS`], an attribute
/// outside [`INERT_ATTRS`], or one whose path is a metavariable: `#[$m]`), joined with each
/// call it makes. A call through a `$crate` path asks `callee` with the path's segments after
/// `$crate`: `$crate` "refers to the crate defining the macro" (the Reference, "Macros by
/// example", "Hygiene"), so the caller resolves it there and answers that definition's effect.
/// A call by any other path (`m!`, `a::m!`) or through a metavariable (`$m!`) resolves where
/// the macro is called: [`MacroEffect::ANY`]. One read of the tokens; it stops once the effect
/// is [`MacroEffect::ANY`].
pub fn effect_through<'t>(
    text: &'t str,
    callee: &mut dyn FnMut(&[&'t str]) -> MacroEffect,
) -> MacroEffect {
    if u32::try_from(text.len()).is_err() {
        return MacroEffect::ANY;
    }
    let mut effect = MacroEffect::NONE;
    let mut segments: [&'t str; MAX_PATH_SEGMENTS] = [""; MAX_PATH_SEGMENTS];
    let mut state = Through::Idle;
    let mut at = 0usize;
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        if effect == MacroEffect::ANY {
            return effect;
        }
        let start = at;
        let Ok(len) = usize::try_from(token.len) else { return MacroEffect::ANY };
        at += len;
        let kind = token.kind;
        if matches!(
            kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        let open =
            matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace);
        let word = matches!(kind, TokenKind::Ident | TokenKind::RawIdent);
        state = match state {
            Through::Pound if kind == TokenKind::OpenBracket => Through::AttrOpen,
            // `#!` (an inner attribute) or a `#` not starting an attribute: not read, so taken
            // to emit (rule 3).
            Through::Pound => {
                effect.emits_surface = true;
                Through::Idle
            }
            Through::AttrOpen if word => Through::AttrPath { first: (start, at), segments: 1 },
            // `#[$m]`: the caller's attribute.
            Through::AttrOpen => {
                effect.emits_surface = true;
                Through::Idle
            }
            Through::AttrPath { first, segments } if kind == TokenKind::Colon => {
                Through::AttrPath { first, segments }
            }
            Through::AttrPath { first, segments } if word => {
                Through::AttrPath { first, segments: segments.saturating_add(1) }
            }
            Through::AttrPath { first, segments } => {
                if !text.get(first.0..first.1).is_some_and(|name| inert_attr(name, segments)) {
                    effect.emits_surface = true;
                }
                Through::Idle
            }
            Through::Idle | Through::Word | Through::Bang | Through::Dollar | Through::Path(_)
            | Through::Colon(_) | Through::Sep(_) | Through::PathBang(_) | Through::Close
            | Through::CloseColon | Through::CloseSep if word => {
                let Some(w) = text.get(start..at) else { return MacroEffect::ANY };
                effect.emits_surface |= SURFACE_WORDS.contains(&w);
                effect.binds_at_top |= BINDING_WORDS.contains(&w);
                let Some(next) = state.word(w, &mut segments) else {
                    return MacroEffect::ANY;
                };
                next
            }
            Through::Bang if open || kind == TokenKind::Dollar => return MacroEffect::ANY,
            Through::PathBang(n) if open || kind == TokenKind::Dollar => {
                let Some(path) = segments.get(..n) else { return MacroEffect::ANY };
                effect = effect.or(callee(path));
                if kind == TokenKind::Dollar { Through::Dollar } else { Through::Idle }
            }
            Through::Idle | Through::Word | Through::Bang | Through::Dollar | Through::Path(_)
            | Through::Colon(_) | Through::Sep(_) | Through::PathBang(_) | Through::Close
            | Through::CloseColon | Through::CloseSep => {
                if kind == TokenKind::Pound { Through::Pound } else { state.punctuation(kind) }
            }
        };
    }
    effect
}

/// [`may_declare`] of a macro definition's text (a `macro_rules!`'s rules, a `macro`'s
/// parameters or body), with each call the text makes through a `$crate` path asked of
/// `callee`, given the path's segments after `$crate` (the last is the called macro's name).
/// The Reference, "Macros by example", "Hygiene": `$crate` "refers to the crate defining the
/// macro", so such a call names one definition wherever the macro is called, and it writes an
/// item exactly when that definition may: `callee` resolves the path in the defining crate and
/// answers for what it finds. Every other call (`m!`, `a::m!`, a metavariable's `$m!`) is
/// resolved where the macro is CALLED, so it may name anything: true, as [`may_declare`] says.
///
/// alloc's `format!` transcribes `$crate::__export::must_use({ let res =
/// $crate::fmt::format($crate::__export::format_args!($($arg)*)); res })`: no item word and one
/// call, through `$crate`, of a builtin that writes no item; so a `format!` writes none, where
/// [`may_declare`] alone answers true for the call. True at the first item word, call by
/// another path, or call `callee` answers true for; one read of the tokens, no recursion here
/// (a callee that reads another definition is the caller's step, bounded there).
pub fn may_declare_through<'t>(text: &'t str, callee: &mut dyn FnMut(&[&'t str]) -> bool) -> bool {
    if u32::try_from(text.len()).is_err() {
        return true;
    }
    let mut segments: [&'t str; MAX_PATH_SEGMENTS] = [""; MAX_PATH_SEGMENTS];
    let mut state = Through::Idle;
    let mut at = 0usize;
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = at;
        let Ok(len) = usize::try_from(token.len) else { return true };
        at += len;
        let kind = token.kind;
        if matches!(
            kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        let open =
            matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace);
        state = match state {
            Through::Idle | Through::Word | Through::Bang | Through::Dollar | Through::Path(_)
            | Through::Colon(_) | Through::Sep(_) | Through::PathBang(_) | Through::Close
            | Through::CloseColon | Through::CloseSep | Through::Pound | Through::AttrOpen
            | Through::AttrPath { .. } if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) => {
                let Some(w) = text.get(start..at) else { return true };
                if ITEM_WORDS.contains(&w) {
                    return true;
                }
                let Some(next) = state.word(w, &mut segments) else {
                    return true;
                };
                next
            }
            // A call by a word, or `$m ! $args` (a transcriber calls a macro on a fragment that
            // holds its brackets): resolved at the call site, so it may write anything.
            Through::Bang if open || kind == TokenKind::Dollar => return true,
            Through::PathBang(n) if open || kind == TokenKind::Dollar => {
                if segments.get(..n).map_or(true, |path| callee(path)) {
                    return true;
                }
                // `$crate::m! $args`: the `$` starts the fragment.
                if kind == TokenKind::Dollar { Through::Dollar } else { Through::Idle }
            }
            Through::Idle | Through::Word | Through::Bang | Through::Dollar | Through::Path(_)
            | Through::Colon(_) | Through::Sep(_) | Through::PathBang(_) | Through::Close
            | Through::CloseColon | Through::CloseSep | Through::Pound | Through::AttrOpen
            | Through::AttrPath { .. } => state.punctuation(kind),
        };
    }
    false
}

/// The blocks of `text` (one item's whole text) and the item statements in them.
pub fn scan<'a>(text: &str) -> Nested<'a> using alloc: Alloc<'a> {
    scan_at(text, 0)
}

/// [`scan`] of a text `depth` item bodies deep: then each `fn`, `const` and `static` found is
/// scanned in turn for [`NestedItem::body_writes`] (its own text is a body-like text too).
fn scan_at<'a>(text: &str, depth: u16) -> Nested<'a> using alloc: Alloc<'a> {
    struct Frame<'t, 'a> {
        text: &'t str,
        out: Nested<'a>,
        next: usize,
        depth: u16,
        writes_kind: bool,
        surface_kind: bool,
        own_surface: bool,
    }
    let mut scratch = ScanScratch {
        stack: vector::<Open>(alloc),
        heads: vector::<GroupHead>(alloc),
        blocks_state: vector::<BlockState>(alloc),
    };
    let mut root = scan_one(text, &mut scratch);
    if root.end == NestedEnd::Unbalanced {
        root.surface_by_text = true;
        return root;
    }
    if root.items.is_empty() {
        return root;
    }
    // Keep only suspended parents on the stack. The root has no parent to pop.
    let mut stack = vector::<Frame<'_, 'a>>(alloc);
    let mut current = Frame {
        text,
        out: root,
        next: 0,
        depth,
        writes_kind: false,
        surface_kind: false,
        own_surface: false,
    };
    loop {
        let mut descend: Option<(&str, Nested<'a>, u16)> = None;
        {
            let top = &mut current;
            while let Some(item) = top.out.items.value_mut().get_mut(top.next) {
                let Some(own) = item.range.get(top.text) else {
                    // Never: the scan's ranges are of `text`. Taken to be seen outside, never inside.
                    item.surface = true;
                    top.next += 1;
                    continue;
                };
                let writes_kind =
                    matches!(item.kind, NestedKind::Fn | NestedKind::Const | NestedKind::Static);
                // The kinds whose own text may hold an item seen outside (a block `mod`'s, a trait's
                // default bodies, an array length's block); an `impl` and an extern block already are.
                let surface_kind = !matches!(
                    item.kind,
                    NestedKind::Impl
                        | NestedKind::ExternBlock
                        | NestedKind::MacroRules
                        | NestedKind::Macro
                        | NestedKind::Use
                        | NestedKind::ExternCrate
                );
                let own_surface = matches!(item.kind, NestedKind::Impl | NestedKind::ExternBlock)
                    || attrs_emit(own);
                if !writes_kind && (!surface_kind || own_surface) {
                    item.surface = own_surface;
                    top.next += 1;
                    continue;
                }
                // A body with no brace group and no direct macro call has no block (`const K: u8 = 1;`).
                let braced = own.contains('{') || has_macro_call(own);
                let deep = top.depth >= MAX_BODY_DEPTH;
                if braced && !deep {
                    let inner = scan_one(own, &mut scratch);
                    if inner.end == NestedEnd::Unbalanced || inner.items.is_empty() {
                        if writes_kind {
                            item.body_writes = inner.end == NestedEnd::Unbalanced || inner.writes();
                        }
                        item.surface = own_surface
                            || (surface_kind && inner.end == NestedEnd::Unbalanced);
                        top.next += 1;
                        continue;
                    }
                    top.writes_kind = writes_kind;
                    top.surface_kind = surface_kind;
                    top.own_surface = own_surface;
                    descend = Some((own, inner, top.depth + 1));
                    break;
                }
                if writes_kind && braced {
                    item.body_writes = deep;
                }
                item.surface = own_surface || (surface_kind && braced && deep);
                top.next += 1;
            }
        }
        if let Some((own, inner, next_depth)) = descend {
            stack.reserve(1);
            stack.push(current);
            current = Frame {
                text: own,
                out: inner,
                next: 0,
                depth: next_depth,
                writes_kind: false,
                surface_kind: false,
                own_surface: false,
            };
            continue;
        }
        let mut done = current;
        done.out.surface_by_text = done.out.items.iter().any(|i| i.surface);
        if let Some(mut parent) = stack.pop() {
            if let Some(item) = parent.out.items.value_mut().get_mut(parent.next) {
                if parent.writes_kind {
                    item.body_writes = done.out.writes();
                }
                item.surface = parent.own_surface
                    || (parent.surface_kind && done.out.surface_by_text);
            }
            parent.next += 1;
            current = parent;
        } else {
            return done.out;
        }
    }
}

/// The outer attributes that leave an item in a block seen only by that block (D189, point
/// 1): they check, document, lay out or tune the item, and write nothing (the Reference,
/// "Attributes", "Built-in attributes index": conditional compilation, diagnostics,
/// documentation, code generation, type system). Every other attribute makes the item a
/// surface item: `derive` and an attribute macro write items, `cfg_attr` may expand to one,
/// `macro_export`, `no_mangle`, `export_name`, `used`, `link_section`, `lang`,
/// `panic_handler` and `global_allocator` name the item outside the body, `unsafe(..)` wraps
/// one of those, and an unknown one is not known to do nothing.
const INERT_ATTRS: [&str; 18] = [
    "cfg",
    "doc",
    "allow",
    "warn",
    "deny",
    "forbid",
    "expect",
    "inline",
    "cold",
    "must_use",
    "deprecated",
    "track_caller",
    "repr",
    "non_exhaustive",
    "automatically_derived",
    "target_feature",
    "optimize",
    "coverage",
];

/// The tools whose attributes ([`INERT_ATTRS`]' rule, a path of two or more segments) only
/// tune a tool's reading: the Reference, "Attributes", "Tool attributes" (`blaze::..`,
/// `rustfmt::skip`, `clippy::..`), and "Diagnostic attributes" (`diagnostic::on_unimplemented`).
const INERT_TOOLS: [&str; 4] = ["blaze", "rustfmt", "clippy", "diagnostic"];

/// Whether an attribute whose path's first segment is `first`, of `segments` segments, is
/// inert ([`INERT_ATTRS`] for one segment, [`INERT_TOOLS`] for a tool's path).
pub(crate) fn inert_attr(first: &str, segments: u32) -> bool {
    if segments == 1 { INERT_ATTRS.contains(&first) } else { INERT_TOOLS.contains(&first) }
}

/// Where [`attrs_emit`] is in an item's leading outer attributes.
#[derive(Clone, Copy)]
enum AttrAt {
    /// Before an attribute, or after one's `]`.
    Between,
    /// After `#`.
    Pound,
    /// After `#[`.
    Open,
    /// Reading the attribute's path: its first segment's range and how many segments so far.
    Path { first: (usize, usize), segments: u32 },
    /// In the attribute's input, this many brackets deep.
    Input(u32),
}

/// Whether one of the outer attributes `item` (an item statement's text, attributes first)
/// starts with is outside [`INERT_ATTRS`] and [`INERT_TOOLS`]. Reads the attributes only: it
/// stops at the first token after them. A `#` not followed by `[` is taken to emit (rule 3: a
/// form not read is never taken to be inert).
fn attrs_emit(item: &str) -> bool {
    if u32::try_from(item.len()).is_err() {
        return true;
    }
    let mut state = AttrAt::Between;
    let mut at = 0usize;
    for token in tokenize(item, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = at;
        let Ok(len) = usize::try_from(token.len) else { return true };
        at += len;
        let kind = token.kind;
        if matches!(
            kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        let open =
            matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace);
        let close =
            matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace);
        let word = matches!(kind, TokenKind::Ident | TokenKind::RawIdent);
        state = match state {
            AttrAt::Between if kind == TokenKind::Pound => AttrAt::Pound,
            AttrAt::Between => return false,
            AttrAt::Pound if kind == TokenKind::OpenBracket => AttrAt::Open,
            AttrAt::Pound => return true,
            AttrAt::Open if word => AttrAt::Path { first: (start, at), segments: 1 },
            AttrAt::Open => return true,
            AttrAt::Path { first, segments } if kind == TokenKind::Colon => {
                AttrAt::Path { first, segments }
            }
            AttrAt::Path { first, segments } if word => {
                AttrAt::Path { first, segments: segments.saturating_add(1) }
            }
            AttrAt::Path { first, segments } => {
                if !item.get(first.0..first.1).is_some_and(|name| inert_attr(name, segments)) {
                    return true;
                }
                if kind == TokenKind::CloseBracket {
                    AttrAt::Between
                } else if open {
                    AttrAt::Input(1)
                } else {
                    // `#[doc = ".."]`: the input runs to the `]`.
                    AttrAt::Input(0)
                }
            }
            AttrAt::Input(0) if kind == TokenKind::CloseBracket => AttrAt::Between,
            AttrAt::Input(d) if open => AttrAt::Input(d.saturating_add(1)),
            AttrAt::Input(d) if close => AttrAt::Input(d.saturating_sub(1)),
            AttrAt::Input(d) => AttrAt::Input(d),
        };
    }
    false
}

/// The outer attributes of the statement under way in a block: from its start `stmt_start`
/// through the `]` of its last outer attribute, `attrs_end`. `None` when it starts with none
/// (a visibility or a qualifier alone: `pub`, `unsafe`), or `attrs_end` is an earlier
/// statement's.
fn outer_attrs(text: &str, stmt_start: Option<u32>, attrs_end: u32) -> Option<Range> {
    stmt_start
        .filter(|&s| attrs_end > s && (Range { start: s, end: attrs_end })
            .get(text).is_some_and(|attrs| attrs.starts_with('#')))
        .map(|start| Range { start, end: attrs_end })
}

/// The call start (first outer attribute at a statement's start, or the path's start) and
/// path range (without outer attributes) of the macro call whose `!` was just read.
#[derive(Clone, Copy)]
struct CallHead {
    start: u32,
    path: Range,
}

/// Resolve `|> match {` in the existing scan. A nonempty group without a
/// top-level arrow is a prefix match's block scrutinee, not its arms.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum PipeGroup {
    #[default]
    Ordinary,
    Empty,
    PossibleScrutinee,
    /// After `|> match {}`, the next brace may hold a condition body or
    /// the arms of a prefix match whose scrutinee is an empty block.
    PossibleArms,
    /// A third brace group would own the enclosing prefix match's arms.
    PossibleOuterArms,
    /// An empty second group can also precede a third, the condition body.
    EmptyBody,
    /// Only consume the enclosing condition if this group closes without an arrow.
    PossibleBody,
}

/// Per-block scanner state indexed by [`Block`] id.
#[derive(Clone, Copy, Default)]
struct BlockState {
    pipe_group: PipeGroup,
    /// Outer attributes of the statement/arm/field currently under way in this block.
    attrs: Option<Range>,
    /// A standalone block or control statement can end without a semicolon.
    /// A brace inside a `let` or ordinary expression cannot end that statement.
    brace_ends_stmt: bool,
    /// True for a `match` body, struct literal, or `struct`/`enum`/`union` body whose top-level
    /// entries are comma-separated arms/fields/variants that may each carry their own outer
    /// attributes (`#[cfg(..)]`).
    comma_entries: bool,
    /// True for a `struct`/`enum`/`union` body `{ fields/variants }`, where generic `<...>`
    /// arguments appear in field types without `::` and field names cannot start item declarations.
    is_adt_body: bool,
    /// True after `:` and before `=` in an ADT field declaration (`a: Foo<u8, [u8; m!()]>`).
    in_field_type: bool,
    /// True while inside a top-level closure parameter list (`|a, b|`) in a `comma_entries`
    /// block, so commas between parameters do not terminate the enclosing arm/field.
    in_closure_params: bool,
    /// Depth inside turbofish or field-type generic arguments (`::<A, B>`, `Foo<A, B>`) in a
    /// `comma_entries` block.
    angle_depth: u32,
    /// True after a top-level `=>` in a `match` body (`comma_entries && !is_adt_body`), so brace
    /// groups in the pattern or guard (`#[cfg(..)] Kind::Chan { a, b } => { ... }`) keep the
    /// arm's outer `#[cfg(..)]` attributes intact until the arm body itself finishes.
    seen_fat_arrow: bool,
}

fn block_state(states: &[BlockState], id: u32) -> Option<&BlockState> {
    let Ok(idx) = usize::try_from(id) else { return None };
    states.get(idx)
}

fn block_state_mut(states: &mut [BlockState], id: u32) -> Option<&mut BlockState> {
    let Ok(idx) = usize::try_from(id) else { return None };
    states.get_mut(idx)
}

/// Per-open-group expression header state, parallel to `stack`, used to distinguish `match`
/// bodies and struct literals from statement blocks when an `{` opens, and to track outer
/// attributes (`#[cfg(..)]`) on comma-separated elements inside paren/bracket groups
/// (`fn f(#[cfg(..)] _: [u8; m!()])`, `struct T(#[cfg(..)] [u8; m!()])`).
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum WithHead {
    #[default]
    None,
    /// Saw contextual `with` (or `with mut`): awaiting binding name.
    Kw,
    /// Saw `with [mut] <name>`: `=` promotes to `ctrl_head = true` for the `with` block.
    Name,
}

#[derive(Clone, Copy, Default)]
struct GroupHead {
    /// Nearest block outside a non-brace group. Braces carry their id on `Open`
    /// because each statement or arm resets the brace's expression head.
    inherited_block: Option<u32>,
    /// Ancestors cannot change while this group is open. A brace cuts off inheritance.
    inherited_attrs: Option<Range>,
    /// Prefix matches may nest without delimiters, e.g. `match x |> match y { ... } { ... }`.
    match_heads: u32,
    /// A prefix match inside a condition consumes its arms before the condition body.
    matches_before_ctrl: u32,
    ctrl_head: bool,
    in_if_let_pat: bool,
    with_head: WithHead,
    arrow_head: bool,
    /// Outer attributes of the current comma-separated element in this paren/bracket group.
    elem_attrs: Option<Range>,
    /// Start of the leading attribute chain for the current element.
    attr_start: Option<u32>,
    /// End of the last outer attribute in the leading attribute chain.
    attr_end: u32,
    /// True at the start of an element (before non-attribute tokens).
    elem_fresh: bool,
    /// Depth inside `<...>` generic argument lists inside this group.
    angle_depth: u32,
}

/// Keywords that cannot end a struct literal or type macro path.
fn not_struct_head(word: &str) -> bool {
    matches!(
        word,
        "as" | "async"
            | "await"
            | "break"
            | "const"
            | "continue"
            | "dyn"
            | "else"
            | "enum"
            | "extern"
            | "false"
            | "fn"
            | "for"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mod"
            | "move"
            | "mut"
            | "pub"
            | "ref"
            | "return"
            | "static"
            | "struct"
            | "trait"
            | "true"
            | "try"
            | "type"
            | "unsafe"
            | "use"
            | "where"
            | "while"
            | "yield"
    )
}

struct ScanScratch<'a> {
    stack: Guarded<'a, Vec<Open>>,
    heads: Guarded<'a, Vec<GroupHead>>,
    blocks_state: Guarded<'a, Vec<BlockState>>,
}

/// One text's scan, its items' own bodies not read ([`NestedItem::body_writes`] all `false`).
fn scan_one<'a>(text: &str, scratch: &mut ScanScratch<'a>) -> Nested<'a> using alloc: Alloc<'a> {
    let mut out = Nested {
        blocks: vector::<Block>(alloc).freeze(),
        items: vector::<NestedItem>(alloc).freeze(),
        calls: vector::<NestedCall>(alloc).freeze(),
        head_calls: vector::<NestedCall>(alloc).freeze(),
        end: NestedEnd::Whole,
        surface_by_text: false,
    };
    if u32::try_from(text.len()).is_err() {
        out.end = NestedEnd::Unbalanced;
        return out;
    }
    let ScanScratch { stack, heads, blocks_state } = scratch;
    stack.clear();
    heads.clear();
    blocks_state.clear();
    // How many of the open brackets are a macro call's arguments.
    let mut in_call = 0u32;
    let mut skip: Option<Skip> = None;
    // At a statement's start (only ever directly in a brace group).
    let mut fresh = false;
    // Where the statement started, when attributes or a visibility came first.
    let mut stmt_start: Option<u32> = None;
    // The offset after the `]` of the last outer attribute read at a statement's start
    // ([`outer_attrs`]), and whether the attribute under way is an inner one (`#![..]`, the
    // block's own: the statement starts after it).
    let mut attrs_end = 0u32;
    let mut inner_attr = false;
    let mut lead = Lead::None;
    // The start of the path under way in a block: a call's path itself (`a::b`, `::a`,
    // `$crate::a`), never including outer attributes written before it.
    let mut path_start: Option<u32> = None;
    // Where the whole call starts: the statement's first outer attribute when `path_start`
    // began at a statement's start with outer attributes (`#[cfg(..)] a::m!(..)`), else
    // `path_start`.
    let mut call_start: Option<u32> = None;
    // Whether `path_start` began at a statement's start ([`NestedCall::expr`] is its negation),
    // and, for the `name!` read last, whether its path did.
    let mut path_stmt = false;
    let mut bang_stmt = false;
    // What the last tokens were, for `#[`, `#![`, `pub(`, `unsafe(`, `name!(`, `=>`, `->`, `.`, `match`,
    // struct literal heads and closure starts.
    let mut after_pound = false;
    let mut after_prefix = false;
    let mut after_ident = false;
    let mut after_bang_of: Option<Option<CallHead>> = None;
    // After the first `:` of a `::` (1) or its second (2): a word after the second goes on
    // the path, a single `:` (`let x: T`) ends it.
    let mut sep = 0u8;
    // After a `$`: the word after it is no path's first (`$crate`'s `crate`, `$crater`'s).
    let mut after_dollar = false;
    let mut after_dot = false;
    let mut after_pipe = false;
    let mut after_dot_match = false;
    let mut after_pipe_match = false;
    let mut after_empty_pipe_group = false;
    let mut pending_group = PipeGroup::Ordinary;
    let mut after_eq = false;
    let mut after_minus = false;
    let mut after_match_kw = false;
    let mut after_struct_head = false;
    let mut can_start_closure = false;
    // Top-level item header tracking (at `stack.is_empty()`): whether this item is a `struct`,
    // `enum`, or `union` (so its outer `{ ... }` body uses `comma_entries`), whether the previous
    // top-level token was `const` (so `where const { ... }` is not mistaken for the ADT body),
    // and outer attributes on top-level generic parameters `<#[cfg(..)] const N: usize = m!()>`.
    let mut top_item_is_adt = false;
    let mut top_seen_adt_body = false;
    let mut top_prev_const = false;
    let mut top_angle_depth = 0u32;
    let mut top_elem_attrs: Option<Range> = None;
    let mut top_attr_start: Option<u32> = None;
    let mut top_elem_fresh = false;
    // The listed call whose arguments are open: `(is_head_call, index)`.
    let mut open_call: Option<(bool, usize)> = None;
    let mut delimiters = [0u8; MAX_SCAN_GROUPS];
    let mut groups = 0usize;
    let mut at = 0usize;
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = at;
        let Ok(len) = usize::try_from(token.len) else {
            out.end = NestedEnd::Unbalanced;
            return out;
        };
        at += len;
        let Some(spelling) = text.get(start..at) else {
            out.end = NestedEnd::Unbalanced;
            return out;
        };
        let kind = token.kind;
        if matches!(
            kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        let opener = opening_delimiter(kind);
        let is_open = opener.is_some();
        let is_close =
            matches!(kind, TokenKind::CloseBrace | TokenKind::CloseParen | TokenKind::CloseBracket);
        // Check all groups, even inside skipped items and macro arguments.
        // Counting alone would accept e.g. `m!([)]` as a complete surface.
        if let Some((byte, _)) = opener {
            let Some(slot) = delimiters.get_mut(groups) else {
                out.end = NestedEnd::Unbalanced;
                return out;
            };
            *slot = byte;
            groups += 1;
        } else if is_close {
            let Some(top) = groups.checked_sub(1) else {
                out.end = NestedEnd::Unbalanced;
                return out;
            };
            if !matches!(
                (delimiters.get(top).copied(), kind),
                (Some(b'('), TokenKind::CloseParen)
                    | (Some(b'['), TokenKind::CloseBracket)
                    | (Some(b'{'), TokenKind::CloseBrace)
            ) {
                out.end = NestedEnd::Unbalanced;
                return out;
            }
            groups = top;
        }
        // Inside an item: only its end is looked for.
        if let Some(s) = skip.as_mut() {
            if let Some(end) = s.closed {
                // The Reference, "Generic parameters", "Const generics": a const argument may
                // be "a block expression" (`Tr<{ N }>`, `A<{ N }, T>`). No statement starts
                // with `>` or `,`, so a brace group followed by one was such an argument and
                // the item goes on to its real body (or its `;`).
                if matches!(kind, TokenKind::Gt | TokenKind::Comma) {
                    s.closed = None;
                    s.in_body = false;
                    s.tail = s.tail.advance(kind, spelling);
                    continue;
                }
                let done = *s;
                skip = None;
                out.items.value_mut().push(NestedItem {
                    block: done.block,
                    kind: done.kind,
                    range: Range { start: done.start, end },
                    body_writes: false,
                    surface: false,
                });
                fresh = true;
                // This token starts the next statement (or closes the block): read below.
            } else if is_open {
                if s.depth == 0 {
                    s.in_body = s.body
                        && kind == TokenKind::OpenBrace
                        && !s.tail.header_brace(s.kind == NestedKind::Fn, text, start);
                }
                s.depth += 1;
                continue;
            } else if is_close && s.depth > 0 {
                s.depth -= 1;
                if s.depth == 0 {
                    s.tail = s.tail.advance(kind, spelling);
                    if s.in_body && kind == TokenKind::CloseBrace {
                        s.closed = Some(offset(at));
                    }
                }
                continue;
            } else if is_close {
                // A function without a body or terminating semicolon is incomplete
                // even when its parameter list is balanced. Don't certify a scan
                // that discarded its header (including any signature macros).
                if s.kind == NestedKind::Fn {
                    out.end = NestedEnd::Unbalanced;
                    return out;
                }
                // Its block closes before it ends: not an item the parser accepts; dropped,
                // and the closer is read as the block's.
                skip = None;
            } else {
                if s.depth == 0 && s.body {
                    s.tail = s.tail.advance(kind, spelling);
                }
                if kind == TokenKind::Semi && s.depth == 0 {
                    let done = *s;
                    skip = None;
                    out.items.value_mut().push(NestedItem {
                        block: done.block,
                        kind: done.kind,
                        range: Range { start: done.start, end: offset(at) },
                        body_writes: false,
                        surface: false,
                    });
                    fresh = true;
                }
                continue;
            }
        }
        // Inside a macro call's arguments: only brackets are counted.
        if in_call > 0 {
            if is_open {
                stack.push(Open::Call);
                heads.push(GroupHead::default());
                in_call += 1;
            } else if is_close {
                if stack.pop().is_none() {
                    out.end = NestedEnd::Unbalanced;
                    return out;
                }
                heads.pop();
                in_call -= 1;
                if in_call == 0 {
                    if let Some((is_head, call)) = open_call.take() {
                        if is_head {
                            if let Some(c) = out.head_calls.value_mut().get_mut(call) {
                                c.range.end = offset(at);
                            }
                        } else if let Some(c) = out.calls.value_mut().get_mut(call) {
                            c.range.end = offset(at);
                        }
                    }
                    fresh = bang_stmt && kind == TokenKind::CloseBrace
                        && matches!(stack.last(), Some(Open::Brace(_)));
                }
            }
            continue;
        }
        let was_pound = core::mem::take(&mut after_pound);
        let was_prefix = core::mem::take(&mut after_prefix);
        let was_ident = core::mem::take(&mut after_ident);
        let bang_of = after_bang_of.take();
        let was_sep = core::mem::take(&mut sep);
        let was_dollar = core::mem::take(&mut after_dollar);
        // Trivia may separate a postfix dot from `match`, but the second dot
        // of a joint range operator never introduces a suffix.
        let was_dot = core::mem::replace(
            &mut after_dot,
            kind == TokenKind::Dot && !text.get(..at).is_some_and(|prefix| prefix.ends_with("..")),
        );
        let was_pipe = core::mem::replace(
            &mut after_pipe,
            kind == TokenKind::Gt && text.get(..at).is_some_and(|prefix| prefix.ends_with("|>")),
        );
        let is_match = kind == TokenKind::Ident && spelling == "match";
        let was_dot_match = core::mem::replace(&mut after_dot_match, was_dot && is_match);
        let was_pipe_match = core::mem::replace(&mut after_pipe_match, was_pipe && is_match);
        let was_empty_pipe_group = core::mem::take(&mut after_empty_pipe_group);
        // As in the parser, a third brace after `if x |> match {} {}`
        // or `match x |> match {} { ... }` belongs to the enclosing head.
        if kind == TokenKind::OpenBrace && pending_group != PipeGroup::Ordinary {
            fresh = false;
            if let Some(top) = heads.last_mut() {
                if pending_group == PipeGroup::PossibleOuterArms {
                    top.match_heads += 1;
                } else {
                    top.matches_before_ctrl = top.match_heads;
                    top.ctrl_head = true;
                }
            }
        }
        pending_group = PipeGroup::Ordinary;
        let pipe_group = was_pipe_match && kind == TokenKind::OpenBrace;
        if was_pipe_match && !pipe_group {
            if let Some(top) = heads.last_mut() {
                top.match_heads += 1;
            }
        }
        let was_eq = core::mem::take(&mut after_eq);
        let was_minus = core::mem::take(&mut after_minus);
        let was_match_kw = core::mem::take(&mut after_match_kw);
        let was_struct_head = core::mem::take(&mut after_struct_head);
        let was_can_start_closure = core::mem::take(&mut can_start_closure);
        let block = match stack.last() {
            Some(Open::Brace(b)) => Some(*b),
            Some(Open::Other { .. } | Open::Call) | None => None,
        };
        if let Some(st) = block.and_then(|b| block_state_mut(blocks_state, b)) {
            if !matches!(st.pipe_group, PipeGroup::Ordinary | PipeGroup::PossibleOuterArms) {
                if was_eq && kind == TokenKind::Gt {
                    st.pipe_group = PipeGroup::Ordinary;
                    st.comma_entries = true;
                } else if matches!(st.pipe_group, PipeGroup::Empty | PipeGroup::EmptyBody)
                    && !is_close && kind != TokenKind::Pound && !was_pound && !inner_attr
                {
                    st.pipe_group = if st.pipe_group == PipeGroup::Empty {
                        PipeGroup::PossibleScrutinee
                    } else {
                        PipeGroup::PossibleBody
                    };
                }
            }
        }
        if is_open {
            let enclosing = block.or_else(|| heads.last().and_then(|h| h.inherited_block));
            let head_attrs = match heads.last() {
                Some(h) => h.elem_attrs.or(h.inherited_attrs),
                None => top_elem_attrs,
            };
            // The Reference, "Attributes": an attribute's input is any "delimited token
            // tree" (`#[doc(hidden)]`, `#[cfg_attr(x, derive(Y))]`,
            // `#[doc = concat!("a", "b")]`). Every group inside an attribute's brackets is
            // the attribute's: it opens no block, is no call, and leaves the statement at its
            // start, so the item written after the attribute is still found.
            let in_attr = matches!(stack.last(), Some(Open::Other { stmt: true }));
            let open = match (bang_of, in_attr) {
                (Some(_) | None, true) => Open::Other { stmt: true },
                // `name!(..)`, `name![..]`, `name!{..}`: the arguments are not read. A call in
                // a block is listed under the innermost one, at a statement's start or in an
                // expression (the Reference, "Statements", "Item declarations": an item a
                // block expression declares is scoped to that block, wherever the block stands:
                // `let read = tokio::select! { .. }` writes `{ mod __tokio_select_util { .. }
                // .. }`, reth's `with_adapter!` writes `{ type $A = ..; $body }`).
                (Some(head), false) => {
                    if let Some(head) = head {
                        if let Some(block) = enclosing {
                            open_call = Some((false, out.calls.len()));
                            let none = Range { start: head.path.start, end: head.path.start };
                            let attrs = if bang_stmt {
                                none
                            } else {
                                block_state(blocks_state, block)
                                    .and_then(|s| s.attrs)
                                    .unwrap_or(none)
                            };
                            out.calls.value_mut().push(NestedCall {
                                block,
                                path: head.path,
                                range: Range { start: head.start, end: head.path.end },
                                expr: !bang_stmt,
                                attrs,
                                elem_attrs: head_attrs.unwrap_or(none),
                            });
                        } else {
                            open_call = Some((true, out.head_calls.len()));
                            let none = Range { start: head.path.start, end: head.path.start };
                            out.head_calls.value_mut().push(NestedCall {
                                block: 0,
                                path: head.path,
                                range: Range { start: head.start, end: head.path.end },
                                expr: true,
                                attrs: head_attrs.unwrap_or(none),
                                elem_attrs: none,
                            });
                        }
                    }
                    in_call += 1;
                    Open::Call
                }
                // `extern "C" { .. }` at a statement's start: an item whose body this is.
                (None, false)
                    if kind == TokenKind::OpenBrace && fresh && lead == Lead::Extern && block.is_some() =>
                {
                    skip = Some(Skip {
                        kind: NestedKind::ExternBlock,
                        start: stmt_start.unwrap_or(offset(start)),
                        block: block.unwrap_or(0),
                        body: true,
                        tail: HeaderTail::START,
                        depth: 1,
                        in_body: true,
                        closed: None,
                    });
                    lead = Lead::None;
                    stmt_start = None;
                    path_start = None;
                    call_start = None;
                    continue;
                }
                (None, false) if kind == TokenKind::OpenBrace => {
                    let id = offset(out.blocks.len());
                    let parent = enclosing;
                    let none = Range { start: offset(start), end: offset(start) };
                    let (attrs, elem_attrs) = match (block, parent) {
                        // A block statement: its own attributes; a new statement of the parent.
                        (Some(b), Some(_) | None) if fresh => {
                            let Some(state) = block_state_mut(blocks_state, b) else {
                                out.end = NestedEnd::Unbalanced;
                                return out;
                            };
                            state.attrs = None;
                            state.brace_ends_stmt = true;
                            (outer_attrs(text, stmt_start, attrs_end).unwrap_or(none), none)
                        }
                        // Inside a statement/variant of the parent, maybe within its parens.
                        (Some(_) | None, Some(p)) => (
                            block_state(blocks_state, p).and_then(|s| s.attrs).unwrap_or(none),
                            head_attrs.unwrap_or(none),
                        ),
                        // Outside every block: may be inside a cfg-gated fn param, tuple field,
                        // or generic param (`fn f(#[cfg(..)] _: [u8; { .. }])`).
                        (Some(_) | None, None) => (head_attrs.unwrap_or(none), none),
                    };
                    let is_adt_body = parent.is_none()
                        && top_item_is_adt
                        && !top_seen_adt_body
                        && stack.is_empty()
                        && top_angle_depth == 0
                        && !top_prev_const;
                    if is_adt_body {
                        top_seen_adt_body = true;
                    }
                    let is_struct_variant_body = !is_adt_body
                        && parent
                            .and_then(|p| usize::try_from(p).ok())
                            .and_then(|i| blocks_state.get(i))
                            .is_some_and(|s| s.is_adt_body)
                        && block.is_some()
                        && !fresh
                        && was_struct_head;
                    // None of these immediate match braces consumes an enclosing
                    // condition or prefix match head. Pipe arms resolve at `=>`.
                    let possible_body = was_empty_pipe_group && heads.last().is_some_and(|h| {
                        h.ctrl_head && h.match_heads == h.matches_before_ctrl
                    });
                    let comma_entries = if was_dot_match || is_adt_body || is_struct_variant_body {
                        true
                    } else if pipe_group || possible_body || was_match_kw
                        || parent.is_none() || (block.is_some() && fresh)
                    {
                        false
                    } else if let Some(top) = heads.last_mut() {
                        if top.in_if_let_pat {
                            // Struct pattern inside `if let S { .. } = e { .. }`: does not
                            // consume `ctrl_head` (the `if` body still comes after `= e`).
                            false
                        } else if top.ctrl_head && top.match_heads == top.matches_before_ctrl {
                            top.ctrl_head = false;
                            top.with_head = WithHead::None;
                            false
                        } else if top.arrow_head {
                            top.arrow_head = false;
                            top.with_head = WithHead::None;
                            false
                        } else if top.match_heads > 0 {
                            top.match_heads -= 1;
                            top.with_head = WithHead::None;
                            true
                        } else {
                            top.with_head = WithHead::None;
                            was_struct_head
                        }
                    } else {
                        false
                    };
                    blocks_state.push(BlockState {
                        pipe_group: if pipe_group {
                            PipeGroup::Empty
                        } else if possible_body {
                            PipeGroup::EmptyBody
                        } else if was_empty_pipe_group && comma_entries {
                            PipeGroup::PossibleOuterArms
                        } else if was_empty_pipe_group {
                            PipeGroup::PossibleArms
                        } else {
                            PipeGroup::Ordinary
                        },
                        attrs: None,
                        brace_ends_stmt: false,
                        comma_entries,
                        is_adt_body: is_adt_body || is_struct_variant_body,
                        in_field_type: false,
                        in_closure_params: false,
                        angle_depth: 0,
                        seen_fat_arrow: false,
                    });
                    out.blocks.value_mut().push(Block {
                        parent,
                        attrs,
                        elem_attrs,
                        open: offset(start),
                        close: 0,
                    });
                    Open::Brace(id)
                }
                // `#[..]`, `#![..]` (inside a block at statement start, or outside blocks in a
                // head/signature/group), `pub(..)` and `unsafe(..)` preserve the prefix.
                (None, false) if kind == TokenKind::OpenBracket => {
                    Open::Other { stmt: (fresh || block.is_none()) && was_pound }
                }
                (None, false) => Open::Other { stmt: fresh && was_prefix },
            };
            let keeps = matches!(open, Open::Other { stmt: true });
            // A statement starting with a group (`#[cfg(x)] (a, m!());`): under way, under the
            // outer attributes before it.
            if let (true, false, Some(b), Open::Other { .. }) = (fresh, keeps, block, open) {
                if let Some(st) = block_state_mut(blocks_state, b) {
                    st.attrs = outer_attrs(text, stmt_start, attrs_end);
                    st.brace_ends_stmt = false;
                    st.seen_fat_arrow = false;
                }
            }
            if !keeps && block.is_none() {
                if let Some(top) = heads.last_mut() {
                    top.elem_fresh = false;
                } else if top_angle_depth == 1 {
                    top_elem_fresh = false;
                }
            }
            stack.push(open);
            let mut next_head = GroupHead::default();
            if !matches!(open, Open::Brace(_)) {
                next_head.inherited_block = enclosing;
                next_head.inherited_attrs = head_attrs;
                next_head.elem_fresh = matches!(open, Open::Other { stmt: false });
            }
            heads.push(next_head);
            if !keeps {
                lead = Lead::None;
                fresh = matches!(open, Open::Brace(_));
                stmt_start = None;
                if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket) {
                    can_start_closure = true;
                }
            }
            if stack.len() == 1 {
                top_prev_const = false;
            }
            path_start = None;
            call_start = None;
            continue;
        }
        if is_close {
            let closed = stack.pop();
            heads.pop();
            match closed {
                None => {
                    out.end = NestedEnd::Unbalanced;
                    return out;
                }
                Some(Open::Brace(b)) => {
                    let Ok(index) = usize::try_from(b) else {
                        out.end = NestedEnd::Unbalanced;
                        return out;
                    };
                    let Some(closed_block) = out.blocks.value_mut().get_mut(index) else {
                        out.end = NestedEnd::Unbalanced;
                        return out;
                    };
                    closed_block.close = offset(at);
                    let Some(closed_state) = block_state(blocks_state, b) else {
                        out.end = NestedEnd::Unbalanced;
                        return out;
                    };
                    match closed_state.pipe_group {
                        PipeGroup::Empty => after_empty_pipe_group = true,
                        PipeGroup::PossibleScrutinee => {
                            if let Some(top) = heads.last_mut() {
                                top.match_heads += 1;
                            }
                        }
                        PipeGroup::PossibleOuterArms => pending_group = closed_state.pipe_group,
                        PipeGroup::PossibleBody | PipeGroup::EmptyBody => {
                            if closed_state.pipe_group == PipeGroup::EmptyBody {
                                pending_group = PipeGroup::EmptyBody;
                            }
                            if let Some(top) = heads.last_mut() {
                                top.ctrl_head = false;
                                top.with_head = WithHead::None;
                            }
                        }
                        PipeGroup::Ordinary | PipeGroup::PossibleArms => {}
                    }
                    fresh = match stack.last() {
                        Some(Open::Brace(parent)) => {
                            let Some(st) = block_state(blocks_state, *parent) else {
                                out.end = NestedEnd::Unbalanced;
                                return out;
                            };
                            let ends = if st.comma_entries {
                                !st.is_adt_body && st.seen_fat_arrow
                            } else {
                                st.brace_ends_stmt
                            };
                            ends && !heads.last().is_some_and(|h| {
                                h.in_if_let_pat || h.match_heads > 0 || h.ctrl_head
                            })
                        }
                        Some(Open::Other { .. } | Open::Call) | None => false,
                    };
                    stmt_start = None;
                }
                Some(Open::Other { stmt: true }) => {
                    // An attribute closed: update the enclosing block, paren/bracket group, or
                    // top-level generic-param list unless it was an inner `#![..]`.
                    if kind == TokenKind::CloseBracket {
                        let was_inner = core::mem::take(&mut inner_attr);
                        match stack.last() {
                            Some(Open::Brace(_)) => {
                                if was_inner {
                                    stmt_start = None;
                                } else {
                                    attrs_end = offset(at);
                                }
                            }
                            Some(Open::Other { stmt: false }) => {
                                if let Some(top) = heads.last_mut().filter(|top| top.elem_fresh) {
                                    if was_inner {
                                        top.attr_start = None;
                                    } else {
                                        top.attr_end = offset(at);
                                        top.elem_attrs =
                                            outer_attrs(text, top.attr_start, top.attr_end);
                                    }
                                }
                            }
                            None if top_angle_depth == 1 && top_elem_fresh => {
                                if was_inner {
                                    top_attr_start = None;
                                } else {
                                    top_elem_attrs = outer_attrs(text, top_attr_start, offset(at));
                                }
                            }
                            Some(Open::Other { stmt: true } | Open::Call) | None => {}
                        }
                    }
                }
                Some(Open::Other { stmt: false } | Open::Call) => {
                    fresh = false;
                    stmt_start = None;
                }
            }
            if !matches!(closed, Some(Open::Other { stmt: true })) {
                lead = Lead::None;
            }
            path_start = None;
            call_start = None;
            continue;
        }
        let Some(block) = block else {
            // Outside every block (the item's own header), or directly in a paren or square
            // group: track element attributes (`#[cfg(..)]`) and direct macro calls.
            let word = matches!(kind, TokenKind::Ident).then_some(spelling);
            if matches!(stack.last(), Some(Open::Other { stmt: true })) {
                continue;
            }
            if let Some(top) = heads.last_mut() {
                match (classify_token(kind), word) {
                    (Leaf(L::Ident), Some("mut")) if top.with_head == WithHead::Kw => {}
                    (Leaf(L::Ident | L::RawIdent), Some(_) | None)
                        if top.with_head == WithHead::Kw =>
                    {
                        top.with_head = WithHead::Name;
                    }
                    (Leaf(L::Eq), Some(_) | None) if top.with_head == WithHead::Name => {
                        top.with_head = WithHead::None;
                        top.matches_before_ctrl = top.match_heads;
                        top.ctrl_head = true;
                    }
                    (Leaf(_) | Group(_), Some(_) | None) => {
                        top.with_head = WithHead::None;
                    }
                }
                match (classify_token(kind), word) {
                    (Leaf(L::Ident), Some("match")) if !was_dot && !was_pipe && was_sep != 2 => {
                        top.match_heads += 1;
                        after_match_kw = true;
                    }
                    (Leaf(L::Ident), Some("if" | "while" | "for" | "else"))
                        if !was_dot && was_sep != 2 =>
                    {
                        top.matches_before_ctrl = top.match_heads;
                        top.ctrl_head = true;
                    }
                    (Leaf(L::Ident), Some("with")) if !was_dot && was_sep != 2 => {
                        top.with_head = WithHead::Kw;
                    }
                    (Leaf(L::Ident), Some("let")) if top.ctrl_head => {
                        top.in_if_let_pat = true;
                    }
                    (Leaf(L::Eq), Some(_) | None) if top.in_if_let_pat => {
                        top.in_if_let_pat = false;
                    }
                    (Leaf(L::Lt), Some(_) | None) => {
                        top.angle_depth = top.angle_depth.saturating_add(1);
                    }
                    (Leaf(L::Gt), Some(_) | None) if was_minus => {
                        top.arrow_head = true;
                    }
                    (Leaf(L::Gt), Some(_) | None) if was_eq => {
                        top.ctrl_head = false;
                        top.in_if_let_pat = false;
                    }
                    (Leaf(L::Gt), Some(_) | None) if top.angle_depth > 0 => {
                        top.angle_depth -= 1;
                    }
                    (Leaf(L::Comma), Some(_) | None) => {
                        top.match_heads = 0;
                        top.ctrl_head = false;
                        top.in_if_let_pat = false;
                        top.arrow_head = false;
                        if top.angle_depth == 0 {
                            top.elem_attrs = None;
                            top.attr_start = None;
                            top.attr_end = 0;
                            top.elem_fresh = true;
                        }
                    }
                    (Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Ident | L::RawIdent)
                        | Leaf(L::Unknown | L::InvalidIdent | L::Semi)
                        | Leaf(L::Pound | L::Bang | L::Dollar)
                        | Leaf(L::Colon | L::Or | L::Plus)
                        | Leaf(L::Star | L::Question) | Group(_), Some(_) | None) => {}
                }
                if !matches!(kind, TokenKind::Pound | TokenKind::Comma)
                    && !(kind == TokenKind::Bang && was_pound)
                {
                    top.elem_fresh = false;
                }
                after_struct_head = word.is_some_and(|w| !not_struct_head(w))
                    || kind == TokenKind::RawIdent
                    || (kind == TokenKind::Gt && !was_eq && !was_minus);
                after_eq = kind == TokenKind::Eq;
                after_minus = kind == TokenKind::Minus;
            } else {
                // Directly at top level (`stack.is_empty()`): track ADT keyword, `const` before
                // `{`, and generic parameter `<#[cfg(..)] const N: usize = ...>` attributes.
                match (classify_token(kind), word) {
                    (Leaf(L::Ident), Some("struct" | "enum" | "union"))
                        if top_angle_depth == 0 && !top_seen_adt_body =>
                    {
                        top_item_is_adt = true;
                    }
                    (Leaf(L::Lt), Some(_) | None) => {
                        top_angle_depth = top_angle_depth.saturating_add(1);
                        if top_angle_depth == 1 {
                            top_elem_attrs = None;
                            top_attr_start = None;
                            top_elem_fresh = true;
                        }
                    }
                    (Leaf(L::Gt), Some(_) | None) if !was_minus && !was_eq && top_angle_depth > 0 => {
                        top_angle_depth -= 1;
                        if top_angle_depth == 0 {
                            top_elem_attrs = None;
                            top_attr_start = None;
                            top_elem_fresh = false;
                        }
                    }
                    (Leaf(L::Comma), Some(_) | None) if top_angle_depth == 1 => {
                        top_elem_attrs = None;
                        top_attr_start = None;
                        top_elem_fresh = true;
                    }
                    (Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Ident | L::RawIdent)
                        | Leaf(L::Unknown | L::InvalidIdent | L::Semi)
                        | Leaf(L::Comma | L::Pound | L::Bang)
                        | Leaf(L::Dollar | L::Colon | L::Or)
                        | Leaf(L::Plus | L::Star | L::Question)
                        | Group(_), Some(_) | None) => {}
                }
                if top_angle_depth == 1
                    && !matches!(kind, TokenKind::Pound | TokenKind::Comma | TokenKind::Lt)
                    && !(kind == TokenKind::Bang && was_pound)
                {
                    top_elem_fresh = false;
                }
                top_prev_const = matches!((kind, word), (TokenKind::Ident, Some("const")));
                after_eq = kind == TokenKind::Eq;
                after_minus = kind == TokenKind::Minus;
            }
            after_ident = matches!(kind, TokenKind::Ident | TokenKind::RawIdent)
                && !not_a_macro(spelling);
            match classify_token(kind) {
                Leaf(L::Pound) => {
                    after_pound = true;
                    inner_attr = false;
                    if let Some(top) = heads.last_mut() {
                        if top.elem_fresh {
                            top.attr_start.get_or_insert(offset(start));
                        }
                    } else if top_angle_depth == 1 && top_elem_fresh {
                        top_attr_start.get_or_insert(offset(start));
                    }
                    path_start = None;
                    call_start = None;
                }
                Leaf(L::Bang) if was_pound => {
                    after_pound = true;
                    inner_attr = true;
                    path_start = None;
                    call_start = None;
                }
                Leaf(L::Bang) if was_ident => {
                    call_start = None;
                    after_bang_of = Some(path_start.take().map(|p| CallHead {
                        start: p,
                        path: Range { start: p, end: offset(start) },
                    }));
                    bang_stmt = false;
                }
                Leaf(L::Ident | L::RawIdent) if was_sep == 2 || was_dollar => {}
                Leaf(L::Ident | L::RawIdent) => {
                    path_start = after_ident.then_some(offset(start));
                    call_start = path_start;
                }
                Leaf(L::Colon) if was_sep == 1 => sep = 2,
                Leaf(L::Colon)
                    if text.get(start..).is_some_and(|rest| rest.starts_with("::"))
                        && (path_start.is_some() || !was_ident) =>
                {
                    sep = 1;
                    path_start.get_or_insert(offset(start));
                    call_start = path_start;
                }
                Leaf(L::Dollar) if text.get(at..).is_some_and(dollar_crate) => {
                    after_dollar = true;
                    path_start = Some(offset(start));
                    call_start = path_start;
                }
                Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Unknown | L::InvalidIdent)
                    | Leaf(L::Semi | L::Comma | L::Bang)
                    | Leaf(L::Dollar | L::Colon | L::Or | L::Lt)
                    | Leaf(L::Plus | L::Star | L::Question)
                    | Group(_) => {
                    after_dollar = kind == TokenKind::Dollar;
                    path_start = None;
                    call_start = None;
                }
            }
            continue;
        };
        let word = matches!(kind, TokenKind::Ident).then_some(spelling);
        after_eq = kind == TokenKind::Eq;
        after_minus = kind == TokenKind::Minus;
        after_struct_head = word.is_some_and(|w| !not_struct_head(w))
            || kind == TokenKind::RawIdent
            || (kind == TokenKind::Gt && !was_eq && !was_minus);
        can_start_closure = matches!(kind, TokenKind::Eq | TokenKind::Colon | TokenKind::Comma)
            || (kind == TokenKind::Gt && was_eq)
            || matches!(word, Some("move" | "async" | "return" | "yield" | "break"));
        if let Some(top) = heads.last_mut() {
            match (classify_token(kind), word) {
                (Leaf(L::Ident), Some("mut")) if top.with_head == WithHead::Kw => {}
                (Leaf(L::Ident | L::RawIdent), Some(_) | None) if top.with_head == WithHead::Kw => {
                    top.with_head = WithHead::Name;
                }
                (Leaf(L::Eq), Some(_) | None) if top.with_head == WithHead::Name => {
                    top.with_head = WithHead::None;
                    top.matches_before_ctrl = top.match_heads;
                    top.ctrl_head = true;
                }
                (Leaf(_) | Group(_), Some(_) | None) => {
                    top.with_head = WithHead::None;
                }
            }
            match (classify_token(kind), word) {
                (Leaf(L::Ident), Some("match")) if !was_dot && !was_pipe && was_sep != 2 => {
                    top.match_heads += 1;
                    after_match_kw = true;
                }
                (Leaf(L::Ident), Some("if" | "while" | "for" | "else"))
                    if !was_dot && was_sep != 2 =>
                {
                    top.matches_before_ctrl = top.match_heads;
                    top.ctrl_head = true;
                }
                (Leaf(L::Ident), Some("with")) if !was_dot && was_sep != 2 => {
                    top.with_head = WithHead::Kw;
                }
                (Leaf(L::Ident), Some("let")) if top.ctrl_head => {
                    top.in_if_let_pat = true;
                }
                (Leaf(L::Eq), Some(_) | None) if top.in_if_let_pat => {
                    top.in_if_let_pat = false;
                }
                (Leaf(L::Gt), Some(_) | None) if was_minus => {
                    top.arrow_head = true;
                }
                (Leaf(L::Gt), Some(_) | None) if was_eq => {
                    top.ctrl_head = false;
                    top.in_if_let_pat = false;
                }
                (Leaf(_) | Group(_), Some(_) | None) => {}
            }
        }
        // `async` and `gen` keep the statement fresh for a possible `fn`. A following
        // `move` belongs to the block prefix and must preserve its boundary.
        let Some(st) = block_state_mut(blocks_state, block) else {
            out.end = NestedEnd::Unbalanced;
            return out;
        };
        if fresh && !(lead == Lead::Qualifier && word == Some("move")) {
            st.brace_ends_stmt = matches!(
                word,
                Some("if" | "else" | "match" | "loop" | "while" | "for" | "try" | "async" | "gen" | "with")
            ) || matches!(kind, TokenKind::Lifetime { .. } | TokenKind::RawLifetime);
        }
        if st.comma_entries {
            match classify_token(kind) {
                Leaf(L::Or) => {
                    if st.in_closure_params {
                        st.in_closure_params = false;
                    } else if was_can_start_closure {
                        st.in_closure_params = true;
                    }
                }
                Leaf(L::Colon) if st.is_adt_body && st.angle_depth == 0 && !was_sep.eq(&1) => {
                    st.in_field_type = true;
                }
                Leaf(L::Eq) if st.is_adt_body && st.angle_depth == 0 => {
                    st.in_field_type = false;
                }
                Leaf(L::Lt)
                    if was_sep == 2
                        || st.angle_depth > 0
                        || (st.is_adt_body && st.in_field_type) =>
                {
                    st.angle_depth += 1;
                }
                Leaf(L::Gt) if was_eq && !st.is_adt_body => {
                    st.seen_fat_arrow = true;
                }
                Leaf(L::Gt) if !was_eq && !was_minus && st.angle_depth > 0 => {
                    st.angle_depth -= 1;
                }
                Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Ident | L::RawIdent)
                    | Leaf(L::Unknown | L::InvalidIdent | L::Semi)
                    | Leaf(L::Comma | L::Pound | L::Bang)
                    | Leaf(L::Dollar | L::Colon | L::Lt | L::Plus)
                    | Leaf(L::Star | L::Question) | Group(_) => {}
            }
        }
        match classify_token(kind) {
            Leaf(L::Semi) => {
                st.attrs = None;
                st.in_closure_params = false;
                st.angle_depth = 0;
                st.seen_fat_arrow = false;
                if let Some(top) = heads.last_mut() {
                    *top = GroupHead::default();
                }
                fresh = true;
                stmt_start = None;
                lead = Lead::None;
                path_start = None;
                call_start = None;
            }
            // In a `match` body or struct literal, a top-level `,` outside closure params and
            // turbofish ends the current arm/field so its outer attributes (`#[cfg(..)]`) do not
            // leak onto the next arm/field and the next arm/field's own `#[cfg(..)]` is read.
            Leaf(L::Comma)
                if st.comma_entries && !st.in_closure_params && st.angle_depth == 0 =>
            {
                st.attrs = None;
                st.in_field_type = false;
                st.seen_fat_arrow = false;
                if let Some(top) = heads.last_mut() {
                    *top = GroupHead::default();
                }
                fresh = true;
                stmt_start = None;
                lead = Lead::None;
                path_start = None;
                call_start = None;
            }
            Leaf(L::Pound) if fresh && lead == Lead::None => {
                st.seen_fat_arrow = false;
                stmt_start.get_or_insert(offset(start));
                after_pound = true;
                inner_attr = false;
            }
            // `#!` of an inner attribute.
            Leaf(L::Bang) if fresh && was_pound => {
                after_pound = true;
                inner_attr = true;
            }
            Leaf(L::Bang) if fresh && lead == Lead::MacroRules => {
                skip = Some(Skip {
                    kind: NestedKind::MacroRules,
                    start: stmt_start.unwrap_or(offset(start)),
                    block,
                    body: true,
                    tail: HeaderTail::START,
                    depth: 0,
                    in_body: false,
                    closed: None,
                });
                lead = Lead::None;
                stmt_start = None;
                path_start = None;
                call_start = None;
            }
            Leaf(L::Bang) if was_ident => {
                let start_at = call_start.take();
                after_bang_of = Some(path_start.take().map(|p| CallHead {
                    start: start_at.unwrap_or(p),
                    path: Range { start: p, end: offset(start) },
                }));
                bang_stmt = path_stmt;
                fresh = false;
                lead = Lead::None;
                stmt_start = None;
            }
            // An ABI string after `extern`.
            Leaf(L::Literal) if fresh && lead == Lead::Extern => {}
            Leaf(L::Ident | L::RawIdent) if fresh => {
                // Both kinds are names. Only a plain identifier has a keyword spelling.
                let begin = stmt_start.unwrap_or(offset(start));
                // Inside a `struct`/`enum`/`union` body `{ fields/variants }`, entries are fields
                // or variants (not item declarations), so only `pub` stays a visibility lead.
                if st.is_adt_body {
                    if word == Some("pub") {
                        after_prefix = true;
                        stmt_start = Some(begin);
                        continue;
                    }
                    st.attrs = outer_attrs(text, stmt_start, attrs_end);
                    fresh = false;
                    stmt_start = None;
                    let is_path = !not_a_macro(spelling);
                    path_start = is_path.then_some(offset(start));
                    call_start = is_path.then_some(begin);
                    after_ident = is_path;
                    path_stmt = false;
                    lead = Lead::None;
                    continue;
                }
                // A contextual modifier after `const` may also be the constant's name.
                // A word or the hazard list after `unsafe` continues the sequence.
                if lead == Lead::Const && word.is_some_and(|w| lead_word(w) == Lead::Qualifier) {
                    let mut peek = at;
                    let following = next_non_trivia(text, &mut peek);
                    if matches!(following, Some((TokenKind::Ident, ..)))
                        || (word == Some("unsafe")
                            && matches!(following, Some((TokenKind::OpenParen, ..))))
                    {
                        lead = Lead::Qualifier;
                    }
                }
                // What `word` makes of the statement: an item, more keywords, or neither.
                let item = match (lead, word) {
                    (Lead::Union, Some(_) | None) => Some(NestedKind::Union),
                    (Lead::MacroRules, Some(_) | None) => None,
                    (Lead::Static, Some("move")) => None,
                    (Lead::Static, Some(_) | None) => Some(NestedKind::Static),
                    (Lead::Const, Some("fn")) => Some(NestedKind::Fn),
                    (Lead::Const, Some("trait")) => Some(NestedKind::Trait),
                    (Lead::Const, Some("impl")) => Some(NestedKind::Impl),
                    (Lead::Const, Some("extern")) => None,
                    (Lead::Const, Some(_) | None) => Some(NestedKind::Const),
                    (Lead::Extern, Some("crate")) => Some(NestedKind::ExternCrate),
                    (Lead::None, Some("pub")) => None,
                    (Lead::None, Some("type")) => {
                        // A local alias requires a name. A metatype expression such
                        // as `type::struct_from(...)` must not consume the next item.
                        let mut peek = at;
                        matches!(next_non_trivia(text, &mut peek),
                            Some((TokenKind::Ident | TokenKind::RawIdent, ..)))
                            .then_some(NestedKind::TypeAlias)
                    }
                    (Lead::None | Lead::Qualifier | Lead::Extern, name) => name.and_then(item_word),
                };
                if let Some(kind) = item {
                    skip = Some(Skip {
                        kind,
                        start: begin,
                        block,
                        body: has_body(kind),
                        tail: HeaderTail::START,
                        depth: 0,
                        in_body: false,
                        closed: None,
                    });
                    lead = Lead::None;
                    stmt_start = None;
                    path_start = None;
                    call_start = None;
                    continue;
                }
                let next = match (lead, word) {
                    (Lead::None, Some("pub")) => {
                        after_prefix = true;
                        stmt_start = Some(begin);
                        continue;
                    }
                    (Lead::Const, Some("extern")) => Lead::Extern,
                    (Lead::Extern, Some(name)) if lead_word(name) == Lead::Qualifier => Lead::Qualifier,
                    (Lead::None | Lead::Qualifier, name) => name.map_or(Lead::None, lead_word),
                    (
                        Lead::Const | Lead::Static | Lead::Union | Lead::MacroRules | Lead::Extern,
                        Some(_) | None,
                    ) => Lead::None,
                };
                if next == Lead::None {
                    // An expression or a `let`: the statement is under way, under the outer
                    // attributes written before it. `else` continues the preceding `if`
                    // statement/arm so it preserves the existing outer `#[cfg(..)]` and
                    // `seen_fat_arrow` state when it has no new attributes of its own.
                    if word != Some("else") || stmt_start.is_some() {
                        st.attrs = outer_attrs(text, stmt_start, attrs_end);
                        st.seen_fat_arrow = false;
                    }
                    fresh = false;
                    stmt_start = None;
                    let is_path = lead == Lead::None && !not_a_macro(spelling);
                    path_start = is_path.then_some(offset(start));
                    call_start = is_path.then_some(begin);
                    after_ident = !not_a_macro(spelling);
                } else {
                    stmt_start = Some(begin);
                    after_prefix = word == Some("unsafe");
                    // `union` and `default` may be plain names: `union!(..)`, `default.x`.
                    after_ident = true;
                    path_start = Some(offset(start));
                    call_start = Some(begin);
                }
                path_stmt = true;
                lead = next;
            }
            Leaf(L::Ident | L::RawIdent) => {
                after_ident = !not_a_macro(spelling);
                // A word after `::` or `$` goes on the path; any other starts one: a call in an
                // expression (`let read = tokio::select! { .. }`) is listed too.
                if was_sep != 2 && !was_dollar {
                    path_start = after_ident.then_some(offset(start));
                    call_start = path_start;
                    path_stmt = false;
                }
                fresh = false;
                lead = Lead::None;
                stmt_start = None;
            }
            // The second `:` of a `::`: the path goes on.
            Leaf(L::Colon) if was_sep == 1 => {
                sep = 2;
                fresh = false;
                lead = Lead::None;
            }
            // `::a::b!(..)`: a call's path may START with `::` (lane TG2: a derive's
            // `::dep::declare!(COUNT)` lost its declaration, and its methods the name), and a
            // `::` after a word goes on its path. A single `:` (`let x: T`) ends a path.
            Leaf(L::Colon)
                if text.get(start..).is_some_and(|rest| rest.starts_with("::"))
                    && (path_start.is_some()
                        || (fresh && lead == Lead::None)
                        || (!fresh && !was_ident)) =>
            {
                sep = 1;
                if fresh {
                    st.attrs = outer_attrs(text, stmt_start, attrs_end);
                    st.seen_fat_arrow = false;
                }
                if path_start.is_none() {
                    call_start = Some(stmt_start.take().unwrap_or(offset(start)));
                    path_start = Some(offset(start));
                    path_stmt = fresh;
                }
                fresh = false;
                lead = Lead::None;
            }
            // `$crate::a!(..)`: a statement call's path may START with `$crate` in a text a
            // macro wrote (the Reference, "Macros By Example", "Hygiene": `$crate` "refers to
            // the crate defining the macro"). The body lowering keeps it as written in an
            // expansion's text (blaze-expand body.rs `body_words`), where the names library
            // writes `crate` with a mark (blaze-scope resolve.rs `render_with`): both texts
            // must list the same calls, or the two layers number an expansion's blocks and
            // calls apart (front2 scope_table.rs). tokio's `select!` recurses this way,
            // `$crate::select!(@{ .. })` at its expansion's top level, before the expansion
            // that writes `{ mod __tokio_select_util { .. } .. }`. A `$` before any other
            // word starts no path: only `$crate` survives into an expansion's text. In an
            // expression too (`let x = $crate::m!()`), as the library's `crate::m!()` is.
            Leaf(L::Dollar)
                if (!fresh || lead == Lead::None) && text.get(at..).is_some_and(dollar_crate) =>
            {
                if fresh {
                    st.attrs = outer_attrs(text, stmt_start, attrs_end);
                    st.seen_fat_arrow = false;
                }
                call_start = Some(stmt_start.take().unwrap_or(offset(start)));
                path_start = Some(offset(start));
                path_stmt = fresh;
                after_dollar = true;
                fresh = false;
                lead = Lead::None;
            }
            Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Unknown | L::InvalidIdent)
                | Leaf(L::Comma | L::Pound | L::Bang | L::Dollar)
                | Leaf(L::Colon | L::Or | L::Lt | L::Plus)
                | Leaf(L::Star | L::Question) | Group(_) => {
                // A statement starting with an operator or a literal (`#[cfg(x)] *p = m!();`):
                // under way, under the outer attributes before it.
                if fresh {
                    st.attrs = outer_attrs(text, stmt_start, attrs_end);
                    st.seen_fat_arrow = false;
                }
                after_dollar = kind == TokenKind::Dollar;
                fresh = false;
                lead = Lead::None;
                stmt_start = None;
                path_start = None;
                call_start = None;
            }
        }
    }
    if groups != 0 || !stack.is_empty() || skip.is_some() {
        out.end = NestedEnd::Unbalanced;
    }
    out
}

/// Whether expanding a macro definition can emit a textual-scope entry
/// (`macro_rules!` / `#[macro_export] macro_rules!`, `#[macro_use] mod`, or an unknown
/// item-position macro call) into the calling fragment.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TextualEffect {
    /// Provably cannot emit `macro_rules!`, `#[macro_use] mod`, or any unknown item-level
    /// macro call into the calling fragment regardless of call arguments.
    Never,
    /// Definition template itself emits nothing textual, but transcribes `:item`, `:stmt`,
    /// `:tt`, or matched `#[$attr:meta]` metavariables at item position (e.g. `cfg_if!`,
    /// `libc`'s `s_no_extra_traits!` / `f!`). Safe to skip in `Cells::textual` iff
    /// `!call_input_may_emit_textual(call_input)`.
    IfInputMay,
    /// May emit `macro_rules!`, `#[macro_use] mod`, or invoke an unknown macro at item position.
    Always,
}

impl TextualEffect {
    #[inline]
    pub const fn join(self, other: TextualEffect) -> TextualEffect {
        match (self, other) {
            (TextualEffect::Always, TextualEffect::Never | TextualEffect::IfInputMay | TextualEffect::Always)
            | (TextualEffect::Never | TextualEffect::IfInputMay, TextualEffect::Always) => TextualEffect::Always,
            (TextualEffect::IfInputMay, TextualEffect::Never | TextualEffect::IfInputMay)
            | (TextualEffect::Never, TextualEffect::IfInputMay) => {
                TextualEffect::IfInputMay
            }
            (TextualEffect::Never, TextualEffect::Never) => TextualEffect::Never,
        }
    }
}

/// Known leaf built-in function-like macros (sorted for binary search): each expands solely
/// to a literal, `bool`, `Option<&'static str>`, or empty diagnostic and can NEVER emit a
/// `macro_rules!`, `#[macro_use] mod`, or nested macro call (`Slot::Call`).
///
/// Explicitly excludes `assert`, `panic`, `unreachable` (which expand to `$crate::panic::*!`)
/// and `assert_eq`, `debug_assert`, `todo`, `unimplemented`, `format_args` (which are
/// `macro_rules!` or take arbitrary expressions).
const NON_TEXTUAL_BUILTINS: [&str; 13] = [
    "cfg",
    "column",
    "compile_error",
    "concat",
    "concat_bytes",
    "env",
    "file",
    "include_bytes",
    "include_str",
    "line",
    "module_path",
    "option_env",
    "stringify",
];

/// Whether `name` is a known built-in function-like macro that can never emit textual-scope
/// entries (`macro_rules!`, `#[macro_use] mod`, or item-level macro calls).
pub fn is_non_textual_builtin(name: &str) -> bool {
    NON_TEXTUAL_BUILTINS.binary_search(&name).is_ok()
}

/// One-segment attributes that are inert/non-textual at item position (sorted for binary
/// search): excludes `macro_use`, `macro_export`, `macro_escape`, `cfg_attr`, `unsafe`,
/// `global_allocator`, `derive`, `derive_const`, `cfg_eval`, and `define_opaque`.
const TEXTUAL_INERT_ATTRS: [&str; 77] = [
    "align",
    "allow",
    "allow_internal_unsafe",
    "allow_internal_unstable",
    "automatically_derived",
    "bench",
    "cfg",
    "cold",
    "collapse_debuginfo",
    "const_continue",
    "const_trait",
    "coroutine",
    "coverage",
    "crate_name",
    "crate_type",
    "custom_mir",
    "debugger_visualizer",
    "deny",
    "deprecated",
    "do_not_recommend",
    "doc",
    "expect",
    "export_name",
    "feature",
    "ffi_const",
    "ffi_pure",
    "forbid",
    "fundamental",
    "ignore",
    "inline",
    "instruction_set",
    "lang",
    "link",
    "link_name",
    "link_ordinal",
    "link_section",
    "linkage",
    "loop_match",
    "marker",
    "may_dangle",
    "must_not_suspend",
    "must_use",
    "naked",
    "no_builtins",
    "no_core",
    "no_implicit_prelude",
    "no_link",
    "no_main",
    "no_mangle",
    "no_std",
    "non_exhaustive",
    "omit_gdb_pretty_printer_section",
    "optimize",
    "panic_handler",
    "patchable_function_entry",
    "path",
    "prelude_import",
    "proc_macro",
    "proc_macro_attribute",
    "proc_macro_derive",
    "recursion_limit",
    "register_tool",
    "repr",
    "sanitize",
    "should_panic",
    "stable",
    "target_feature",
    "test",
    "thread_local",
    "track_caller",
    "type_const",
    "type_length_limit",
    "unstable",
    "unstable_feature_bound",
    "used",
    "warn",
    "windows_subsystem",
];

/// Built-in derive macros whose fully-qualified `::core::...` / `::std::...` paths only emit
/// `impl` blocks and never `macro_rules!` or `#[macro_use] mod` (sorted for binary search).
const BUILTIN_DERIVES: [&str; 9] =
    ["Clone", "Copy", "Debug", "Default", "Eq", "Hash", "Ord", "PartialEq", "PartialOrd"];

const MAX_TEXTUAL_METAS: usize = 64;
const MAX_TEXTUAL_DEPTH: usize = 64;
const MAX_ATTR_DEPTH: usize = 16;

#[inline]
fn unraw_ident(w: &str) -> &str {
    w.strip_prefix("r#").unwrap_or(w)
}

#[inline]
fn is_trivia(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
    )
}

#[inline]
fn is_textual_forbidden_ident(w: &str) -> bool {
    matches!(unraw_ident(w), "macro_rules" | "macro_use" | "macro_escape")
}

/// Returns the next non-trivia token `(kind, start, end)` starting at byte `*cursor` in `text`,
/// advancing `*cursor` past it. Returns `None` on EOF or overflow.
fn next_non_trivia(text: &str, cursor: &mut usize) -> Option<(TokenKind, usize, usize)> {
    let rest = text.get(*cursor..)?;
    let mut end = *cursor;
    for tok in tokenize(rest, FrontmatterAllowed::No, Cpu::BASELINE) {
        let Ok(len) = usize::try_from(tok.len) else { return None };
        let start = end;
        end = start.checked_add(len)?;
        if end == start || !text.is_char_boundary(end) {
            return None;
        }
        if !is_trivia(tok.kind) {
            *cursor = end;
            return Some((tok.kind, start, end));
        }
    }
    *cursor = text.len();
    None
}

/// Given `*cursor` positioned immediately after an opening delimiter whose matching close token
/// is `close`, advances `*cursor` past the matching close delimiter and returns `(inner_start,
/// inner_end)` on success, or `None` if unbalanced or exceeding `MAX_TEXTUAL_DEPTH`.
fn skip_balanced_delim(
    text: &str,
    cursor: &mut usize,
    open_close: TokenKind,
) -> Option<(usize, usize)> {
    let inner_start = *cursor;
    let mut stack = [TokenKind::CloseParen; MAX_TEXTUAL_DEPTH];
    let mut sp = 1usize;
    *stack.get_mut(0)? = open_close;
    let rest = text.get(*cursor..)?;
    let mut tok_end = *cursor;
    for tok in tokenize(rest, FrontmatterAllowed::No, Cpu::BASELINE) {
        let Ok(len) = usize::try_from(tok.len) else { return None };
        let tok_start = tok_end;
        tok_end = tok_start.checked_add(len)?;
        if tok_end == tok_start || !text.is_char_boundary(tok_end) {
            return None;
        }
        match classify_token(tok.kind) {
            Group(D::OpenParen) => {
                *stack.get_mut(sp)? = TokenKind::CloseParen;
                sp += 1;
            }
            Group(D::OpenBracket) => {
                *stack.get_mut(sp)? = TokenKind::CloseBracket;
                sp += 1;
            }
            Group(D::OpenBrace) => {
                *stack.get_mut(sp)? = TokenKind::CloseBrace;
                sp += 1;
            }
            Group(D::CloseParen | D::CloseBracket | D::CloseBrace) => {
                let top = sp.checked_sub(1)?;
                if stack.get(top).copied()? != tok.kind {
                    return None;
                }
                sp = top;
                if sp == 0 {
                    *cursor = tok_end;
                    return Some((inner_start, tok_start));
                }
            }
            Leaf(_) => {}
        }
    }
    None
}

/// Checks whether a comma-separated list of derive paths inside `::core::prelude::v1::derive(...)`
/// consists solely of `::core::...` / `::std::...` paths naming built-in derives.
fn is_global_builtin_derive_list(args: &str) -> bool {
    let mut cursor = 0usize;
    let mut any = false;
    while let Some((first_kind, _, first_e)) = next_non_trivia(args, &mut cursor) {
        if first_kind == TokenKind::Comma {
            continue;
        }
        any = true;
        // Must start with `::` (two adjacent Colons).
        if first_kind != TokenKind::Colon {
            return false;
        }
        let Some((c2_kind, c2_s, _)) = next_non_trivia(args, &mut cursor) else {
            return false;
        };
        if c2_kind != TokenKind::Colon || c2_s != first_e {
            return false;
        }
        let Some((root_kind, root_s, root_e)) = next_non_trivia(args, &mut cursor) else {
            return false;
        };
        if !matches!(root_kind, TokenKind::Ident | TokenKind::RawIdent) {
            return false;
        }
        let root_w = unraw_ident(args.get(root_s..root_e).unwrap_or(""));
        if !matches!(root_w, "core" | "std") {
            return false;
        }
        let mut last_seg = root_w;
        let mut segs = 1u32;
        loop {
            let Some((k, _, e)) = next_non_trivia(args, &mut cursor) else {
                break;
            };
            match classify_token(k) {
                Leaf(L::Comma) => break,
                Leaf(L::Colon) => {
                    let Some((k2, s2, _)) = next_non_trivia(args, &mut cursor) else {
                        return false;
                    };
                    if k2 != TokenKind::Colon || s2 != e {
                        return false;
                    }
                    let Some((nk, ns, ne)) = next_non_trivia(args, &mut cursor) else {
                        return false;
                    };
                    if !matches!(nk, TokenKind::Ident | TokenKind::RawIdent) {
                        return false;
                    }
                    last_seg = unraw_ident(args.get(ns..ne).unwrap_or(""));
                    segs = segs.saturating_add(1);
                }
                Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Ident | L::RawIdent)
                    | Leaf(L::Unknown | L::InvalidIdent | L::Semi)
                    | Leaf(L::Pound | L::Bang | L::Dollar | L::Or)
                    | Leaf(L::Lt | L::Plus | L::Star | L::Question)
                    | Group(_) => return false,
            }
        }
        if segs < 2 || BUILTIN_DERIVES.binary_search(&last_seg).is_err() {
            return false;
        }
    }
    any
}

/// Checks whether the interior `body` of an attribute `#[<body>]` / `#![<body>]` is provably
/// inert/non-textual (cannot invoke an attribute macro, proc-macro derive, `macro_use`, or
/// `macro_export`). Iteratively handles nested `cfg_attr(...)` and `unsafe(...)` up to
/// `MAX_ATTR_DEPTH`.
fn is_textual_inert_attr_body(body: &str) -> bool {
    let mut work = [""; MAX_ATTR_DEPTH];
    let mut wp = 1usize;
    let Some(first_slot) = work.get_mut(0) else {
        return false;
    };
    *first_slot = body;
    while let Some(next_wp) = wp.checked_sub(1) {
        wp = next_wp;
        let Some(&cur) = work.get(wp) else {
            return false;
        };
        let mut cursor = 0usize;
        let Some((k0, s0, e0)) = next_non_trivia(cur, &mut cursor) else {
            return false;
        };
        let mut leading_sep = false;
        let (first_s, first_e) = if k0 == TokenKind::Colon {
            let Some((k1, s1, _)) = next_non_trivia(cur, &mut cursor) else {
                return false;
            };
            if k1 != TokenKind::Colon || s1 != e0 {
                return false;
            }
            leading_sep = true;
            let Some((ki, si, ei)) = next_non_trivia(cur, &mut cursor) else {
                return false;
            };
            if !matches!(ki, TokenKind::Ident | TokenKind::RawIdent) {
                return false;
            }
            (si, ei)
        } else if matches!(k0, TokenKind::Ident | TokenKind::RawIdent) {
            (s0, e0)
        } else {
            return false;
        };
        let first_w = unraw_ident(cur.get(first_s..first_e).unwrap_or(""));
        let mut second_w = "";
        let mut last_w = first_w;
        let mut segs = 1u32;
        let mut after_path: Option<(TokenKind, usize, usize)> = None;
        while let Some((k, s, e)) = next_non_trivia(cur, &mut cursor) {
            if k == TokenKind::Colon {
                let Some((k2, s2, _)) = next_non_trivia(cur, &mut cursor) else {
                    return false;
                };
                if k2 != TokenKind::Colon || s2 != e {
                    return false;
                }
                let Some((nk, ns, ne)) = next_non_trivia(cur, &mut cursor) else {
                    return false;
                };
                if !matches!(nk, TokenKind::Ident | TokenKind::RawIdent) {
                    return false;
                }
                let seg = unraw_ident(cur.get(ns..ne).unwrap_or(""));
                if segs == 1 {
                    second_w = seg;
                }
                last_w = seg;
                segs = segs.saturating_add(1);
            } else {
                after_path = Some((k, s, e));
                break;
            }
        }
        let is_prelude_path =
            leading_sep && segs == 4 && matches!(first_w, "core" | "std") && second_w == "prelude";
        if !leading_sep && segs == 1 {
            if first_w == "cfg_attr" {
                let Some((TokenKind::OpenParen, _, _)) = after_path else {
                    return false;
                };
                let Some((inner_s, inner_e)) =
                    skip_balanced_delim(cur, &mut cursor, TokenKind::CloseParen)
                else {
                    return false;
                };
                // Trailing tokens after `cfg_attr(...)` are malformed.
                if next_non_trivia(cur, &mut cursor).is_some() {
                    return false;
                }
                let Some(inner) = cur.get(inner_s..inner_e) else {
                    return false;
                };
                // Split top-level comma-separated arguments: arg 0 is predicate, args 1.. are attributes.
                let mut saw_predicate = false;
                let mut arg_start = 0usize;
                let mut depth = 0u32;
                let mut off = 0usize;
                for tok in tokenize(inner, FrontmatterAllowed::No, Cpu::BASELINE) {
                    let Ok(len) = usize::try_from(tok.len) else {
                        return false;
                    };
                    let t_start = off;
                    let Some(end) = off.checked_add(len) else { return false };
                    if end == off || !inner.is_char_boundary(end) {
                        return false;
                    }
                    off = end;
                    match classify_token(tok.kind) {
                        Group(D::OpenParen | D::OpenBracket | D::OpenBrace) => {
                            depth = depth.saturating_add(1);
                        }
                        Group(D::CloseParen | D::CloseBracket | D::CloseBrace) => {
                            if depth == 0 {
                                return false;
                            }
                            depth -= 1;
                        }
                        Leaf(L::Comma) if depth == 0 => {
                            let part = inner.get(arg_start..t_start).unwrap_or("").trim();
                            if saw_predicate && !part.is_empty() {
                                let Some(slot) = work.get_mut(wp) else {
                                    return false;
                                };
                                *slot = part;
                                wp += 1;
                            }
                            saw_predicate = true;
                            arg_start = off;
                        }
                        Leaf(_) => {}
                    }
                }
                if depth != 0 {
                    return false;
                }
                let tail = inner.get(arg_start..).unwrap_or("").trim();
                if saw_predicate && !tail.is_empty() {
                    let Some(slot) = work.get_mut(wp) else {
                        return false;
                    };
                    *slot = tail;
                    wp += 1;
                }
                if !saw_predicate {
                    return false;
                }
            } else if first_w == "unsafe" {
                let Some((TokenKind::OpenParen, _, _)) = after_path else {
                    return false;
                };
                let Some((inner_s, inner_e)) =
                    skip_balanced_delim(cur, &mut cursor, TokenKind::CloseParen)
                else {
                    return false;
                };
                if next_non_trivia(cur, &mut cursor).is_some() {
                    return false;
                }
                let Some(inner) = cur.get(inner_s..inner_e) else {
                    return false;
                };
                let Some(slot) = work.get_mut(wp) else {
                    return false;
                };
                *slot = inner;
                wp += 1;
            } else if first_w.starts_with("rustc_")
                || TEXTUAL_INERT_ATTRS.binary_search(&first_w).is_ok()
            {
                continue;
            } else {
                return false;
            }
        } else if !leading_sep && INERT_TOOLS.contains(&first_w) {
            continue;
        } else if is_prelude_path && last_w == "derive" {
            let Some((TokenKind::OpenParen, _, _)) = after_path else {
                return false;
            };
            let Some((inner_s, inner_e)) =
                skip_balanced_delim(cur, &mut cursor, TokenKind::CloseParen)
            else {
                return false;
            };
            if next_non_trivia(cur, &mut cursor).is_some() {
                return false;
            }
            let Some(inner) = cur.get(inner_s..inner_e) else {
                return false;
            };
            if !is_global_builtin_derive_list(inner) {
                return false;
            }
        } else if is_prelude_path && matches!(last_w, "test" | "bench") {
            continue;
        } else {
            return false;
        }
    }
    true
}

/// If `body` consists solely of a single metavariable `$name` (ignoring trivia), returns `Some(name)`.
fn single_metavar(body: &str) -> Option<&str> {
    let mut cursor = 0usize;
    let (k0, _, _) = next_non_trivia(body, &mut cursor)?;
    if k0 != TokenKind::Dollar {
        return None;
    }
    let (k1, s1, e1) = next_non_trivia(body, &mut cursor)?;
    if !matches!(k1, TokenKind::Ident | TokenKind::RawIdent) {
        return None;
    }
    if next_non_trivia(body, &mut cursor).is_some() {
        return None;
    }
    body.get(s1..e1)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MetaKind {
    /// `:ident | :literal | :lit | :path | :lifetime | :vis` — can never form a macro call `!`
    /// or `macro_rules!` at item position.
    AlwaysSafe,
    /// `:expr | :expr_2021 | :ty | :pat | :pat_param` — safe inside an item header/signature
    /// (`pending_kw != PendingKw::None`), but could start a macro-call item (`foo!();`) if
    /// transcribed at bare item start (`pending_kw == PendingKw::None`), so `IfInputMay` there.
    NonHeadExpr,
    /// `:meta` matched immediately inside `#[ $var:meta ]` in the LHS.
    MatchedAttrMeta,
    /// `:meta` matched without an immediately enclosing `#[ ... ]` in the LHS.
    BareMeta,
    /// `:item | :stmt | :block` — a complete fragment, never a lone `!`.
    MayEmit,
    /// `:tt` or an unknown fragment can supply punctuation between other tokens.
    MaySplice { contiguous: bool },
}

impl MetaKind {
    #[inline]
    const fn merge(self, other: MetaKind) -> MetaKind {
        match (self, other) {
            (MetaKind::MaySplice { contiguous: a }, MetaKind::MaySplice { contiguous: b }) => {
                MetaKind::MaySplice { contiguous: a && b }
            }
            (splice @ MetaKind::MaySplice { .. }, MetaKind::MayEmit | MetaKind::BareMeta
                | MetaKind::MatchedAttrMeta | MetaKind::NonHeadExpr | MetaKind::AlwaysSafe)
            | (MetaKind::MayEmit | MetaKind::BareMeta | MetaKind::MatchedAttrMeta
                | MetaKind::NonHeadExpr | MetaKind::AlwaysSafe, splice @ MetaKind::MaySplice { .. }) => splice,
            (MetaKind::MayEmit, MetaKind::MayEmit | MetaKind::BareMeta | MetaKind::MatchedAttrMeta
                | MetaKind::NonHeadExpr | MetaKind::AlwaysSafe)
            | (MetaKind::BareMeta | MetaKind::MatchedAttrMeta | MetaKind::NonHeadExpr
                | MetaKind::AlwaysSafe, MetaKind::MayEmit) => MetaKind::MayEmit,
            (MetaKind::BareMeta, MetaKind::BareMeta | MetaKind::MatchedAttrMeta
                | MetaKind::NonHeadExpr | MetaKind::AlwaysSafe)
            | (MetaKind::MatchedAttrMeta | MetaKind::NonHeadExpr | MetaKind::AlwaysSafe,
                MetaKind::BareMeta) => MetaKind::BareMeta,
            (MetaKind::MatchedAttrMeta, MetaKind::MatchedAttrMeta | MetaKind::NonHeadExpr | MetaKind::AlwaysSafe)
            | (MetaKind::NonHeadExpr | MetaKind::AlwaysSafe, MetaKind::MatchedAttrMeta) => {
                MetaKind::MatchedAttrMeta
            }
            (MetaKind::NonHeadExpr, MetaKind::NonHeadExpr | MetaKind::AlwaysSafe)
            | (MetaKind::AlwaysSafe, MetaKind::NonHeadExpr) => MetaKind::NonHeadExpr,
            (MetaKind::AlwaysSafe, MetaKind::AlwaysSafe) => MetaKind::AlwaysSafe,
        }
    }
}

struct MetaTable<'a> {
    entries: [(&'a str, MetaKind); MAX_TEXTUAL_METAS],
    len: usize,
}

impl<'a> MetaTable<'a> {
    fn new() -> Self {
        Self { entries: [("", MetaKind::AlwaysSafe); MAX_TEXTUAL_METAS], len: 0 }
    }

    fn insert(&mut self, name: &'a str, kind: MetaKind) -> bool {
        for slot in self.entries.get_mut(..self.len).unwrap_or(&mut []) {
            if slot.0 == name {
                slot.1 = slot.1.merge(kind);
                return true;
            }
        }
        if let Some(slot) = self.entries.get_mut(self.len) {
            *slot = (name, kind);
            self.len += 1;
            true
        } else {
            false
        }
    }

    fn get(&self, name: &str) -> Option<MetaKind> {
        self.entries.get(..self.len)?.iter().find(|e| e.0 == name).map(|e| e.1)
    }
}

/// Parses every `$name:frag` metavariable from one rule's LHS `lhs`, checking balanced delimiters.
fn parse_lhs_metas<'a>(lhs: &'a str) -> Option<MetaTable<'a>> {
    let mut table = MetaTable::new();
    let mut stack = [TokenKind::CloseParen; MAX_TEXTUAL_DEPTH];
    let mut sp = 0usize;
    let mut cursor = 0usize;
    // Recognize `#[` (outer attribute) and `$(` (repetition) before a capture.
    let mut prev2 = TokenKind::Whitespace;
    let mut prev1 = TokenKind::Whitespace;
    while let Some((kind, s, e)) = next_non_trivia(lhs, &mut cursor) {
        match classify_token(kind) {
            Group(D::OpenParen) => {
                *stack.get_mut(sp)? = TokenKind::CloseParen;
                sp += 1;
            }
            Group(D::OpenBracket) => {
                *stack.get_mut(sp)? = TokenKind::CloseBracket;
                sp += 1;
            }
            Group(D::OpenBrace) => {
                *stack.get_mut(sp)? = TokenKind::CloseBrace;
                sp += 1;
            }
            Group(D::CloseParen | D::CloseBracket | D::CloseBrace) => {
                let top = sp.checked_sub(1)?;
                if stack.get(top).copied()? != kind {
                    return None;
                }
                sp = top;
            }
            Leaf(L::Dollar) => {
                let matched_attr_prefix =
                    prev2 == TokenKind::Pound && prev1 == TokenKind::OpenBracket;
                let peek_cur = cursor;
                if let Some((nk, ns, ne)) = next_non_trivia(lhs, &mut cursor) {
                    if matches!(nk, TokenKind::Ident | TokenKind::RawIdent) {
                        let name = lhs.get(ns..ne)?;
                        let after_name = cursor;
                        if let Some((TokenKind::Colon, _, _)) = next_non_trivia(lhs, &mut cursor) {
                            let (fk, fs, fe) = next_non_trivia(lhs, &mut cursor)?;
                            if fk != TokenKind::Ident {
                                return None;
                            }
                            let frag = lhs.get(fs..fe)?;
                            let after_frag = cursor;
                            let next_is_close_bracket = next_non_trivia(lhs, &mut cursor)
                                .is_some_and(|(ck, _, _)| ck == TokenKind::CloseBracket);
                            cursor = after_frag;
                            let mk = match frag {
                                "ident" | "literal" | "lit" | "path" | "lifetime" | "vis" => {
                                    MetaKind::AlwaysSafe
                                }
                                "expr" | "expr_2021" | "ty" | "pat" | "pat_param" => {
                                    MetaKind::NonHeadExpr
                                }
                                "meta" => {
                                    if matched_attr_prefix && next_is_close_bracket {
                                        MetaKind::MatchedAttrMeta
                                    } else {
                                        MetaKind::BareMeta
                                    }
                                }
                                "item" | "stmt" | "block" => MetaKind::MayEmit,
                                _ => {
                                    // Only a bare `$( $t:tt )*` (or `+`) guarantees that
                                    // consecutive captures were adjacent in the input.
                                    let mut peek = cursor;
                                    let contiguous = prev2 == TokenKind::Dollar
                                        && prev1 == TokenKind::OpenParen
                                        && matches!(
                                            next_non_trivia(lhs, &mut peek),
                                            Some((TokenKind::CloseParen, _, _))
                                        )
                                        && matches!(
                                            next_non_trivia(lhs, &mut peek),
                                            Some((TokenKind::Star | TokenKind::Plus, _, _))
                                        );
                                    MetaKind::MaySplice { contiguous }
                                }
                            };
                            if !table.insert(name, mk) {
                                return None;
                            }
                            prev2 = TokenKind::Colon;
                            prev1 = fk;
                            continue;
                        }
                        cursor = after_name;
                    } else {
                        cursor = peek_cur;
                    }
                } else {
                    cursor = peek_cur;
                }
            }
            Leaf(L::Unknown | L::InvalidIdent) => return None,
            Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Ident | L::RawIdent | L::Semi)
                | Leaf(L::Comma | L::Pound | L::Bang | L::Colon)
                | Leaf(L::Or | L::Lt | L::Plus | L::Star)
                | Leaf(L::Question) => {}
        }
        prev2 = prev1;
        prev1 = kind;
    }
    (sp == 0).then_some(table)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RhsDelim {
    /// `(` or `[`; `is_rep`: `$( ... )` macro repetition group (stays in item position).
    Group { close: TokenKind, is_rep: bool },
    /// `{` opening an item container (`impl`, `trait`, `extern`, `mod`): interior is item position.
    ItemBrace,
    /// `{` opening a non-item body (`fn`, `struct`, `enum`, `union`, `const`, `static`, block).
    BodyBrace,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PendingKw {
    None,
    Const,
    Extern,
    Item,
    Body,
}

/// Path state right before `!` at item position inside an RHS.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RhsPath<'a> {
    None,
    Dollar,
    DollarCrate,
    DollarCrateColon1(usize),
    DollarCrateSep,
    DollarCrateSeg(&'a str),
    LeadColon1(usize),
    LeadSep,
    GlobalCoreStd { last: &'a str, segs: u32 },
    GlobalCoreStdColon1 { last: &'a str, segs: u32, end: usize },
    GlobalCoreStdSep { last: &'a str, segs: u32 },
    Bare(&'a str),
    Other,
}

/// Checks a slice (e.g. an attribute body or macro call arguments) for forbidden tokens
/// (`macro_rules`, `macro_use`, `${`, bang separators, unbalanced delimiters).
fn slice_has_forbidden_rhs_tokens(slice: &str) -> bool {
    let mut stack = [(TokenKind::CloseParen, false); MAX_TEXTUAL_DEPTH];
    let mut sp = 0usize;
    let mut prev_dollar = false;
    let mut cursor = 0usize;
    while let Some((kind, s, e)) = next_non_trivia(slice, &mut cursor) {
        match classify_token(kind) {
            Leaf(L::Ident | L::RawIdent) => {
                if is_textual_forbidden_ident(slice.get(s..e).unwrap_or("")) {
                    return true;
                }
                prev_dollar = false;
            }
            Group(D::OpenBrace) if prev_dollar => return true,
            Group(D::OpenParen) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = (TokenKind::CloseParen, prev_dollar);
                sp += 1;
                prev_dollar = false;
            }
            Group(D::OpenBracket) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = (TokenKind::CloseBracket, false);
                sp += 1;
                prev_dollar = false;
            }
            Group(D::OpenBrace) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = (TokenKind::CloseBrace, false);
                sp += 1;
                prev_dollar = false;
            }
            Group(D::CloseParen | D::CloseBracket | D::CloseBrace) => {
                let Some(top) = sp.checked_sub(1) else {
                    return true;
                };
                let Some(&(close, is_rep)) = stack.get(top) else {
                    return true;
                };
                if close != kind || (is_rep && has_bang_separator(slice, cursor)) {
                    return true;
                }
                sp = top;
                prev_dollar = false;
            }
            Leaf(L::Dollar) => prev_dollar = true,
            Leaf(L::Unknown | L::InvalidIdent) => return true,
            Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Semi | L::Comma | L::Pound)
                | Leaf(L::Bang | L::Colon | L::Or | L::Lt)
                | Leaf(L::Plus | L::Star | L::Question) => prev_dollar = false,
        }
    }
    sp != 0
}

/// The input scan sees only complete calls. A token tree at a template boundary
/// may instead supply the bang in `emit $bang ()` or `$name $bang $args`.
/// Look ahead from just after `$` without consuming the main scanner's cursor.
fn substitution_may_join_call(
    text: &str,
    mut cursor: usize,
    metas: &MetaTable<'_>,
    after_path: bool,
) -> bool {
    let Some((TokenKind::Ident | TokenKind::RawIdent, s, e)) = next_non_trivia(text, &mut cursor) else {
        return false;
    };
    let name = text.get(s..e).unwrap_or("");
    if name == "crate" {
        return false;
    }
    let contiguous = match metas.get(name) {
        Some(MetaKind::MaySplice { contiguous }) => contiguous,
        None => false,
        Some(
            MetaKind::AlwaysSafe
            | MetaKind::MayEmit
            | MetaKind::NonHeadExpr
            | MetaKind::MatchedAttrMeta
            | MetaKind::BareMeta,
        ) => return false,
    };
    let next = next_non_trivia(text, &mut cursor);
    after_path
        || matches!(
            next,
            Some((TokenKind::OpenParen | TokenKind::OpenBrace | TokenKind::OpenBracket | TokenKind::Dollar, _, _))
        )
        // Removing separators can turn `emit, !, ()` into a call.
        || (!contiguous
            && matches!(next, Some((TokenKind::CloseParen, _, _)))
            && matches!(next_non_trivia(text, &mut cursor), Some((TokenKind::Star | TokenKind::Plus, _, _))))
}

/// A separator can insert the bang between two otherwise inert captures:
/// `$($t)!*` transcribes `emit, ()` as `emit!()`.
fn has_bang_separator(text: &str, mut cursor: usize) -> bool {
    matches!(next_non_trivia(text, &mut cursor), Some((TokenKind::Bang, _, _)))
        && matches!(
            next_non_trivia(text, &mut cursor),
            Some((TokenKind::Star | TokenKind::Plus, _, _))
        )
}

/// Checks the argument slice of a recursive self-call (`$crate::<self>!(<args>)` or
/// `<self>!(<args>)`): to preserve the inductive invariant that `!call_input_may_emit_textual`
/// on the outer call implies `!call_input_may_emit_textual` on the recursive self-call, `<args>`
/// must introduce no `macro_rules`, `macro_use`, `${`, macro-call `!`, or non-inert `#[...]`.
fn check_self_call_args(args: &str, metas: &MetaTable<'_>) -> TextualEffect {
    let mut effect = TextualEffect::Never;
    let mut stack = [(TokenKind::CloseParen, false); MAX_TEXTUAL_DEPTH];
    let mut sp = 0usize;
    let mut cursor = 0usize;
    let mut prev_dollar = false;
    let mut prev_ident_or_group = false;
    while let Some((kind, s, e)) = next_non_trivia(args, &mut cursor) {
        match classify_token(kind) {
            Leaf(L::Ident | L::RawIdent) => {
                let w = args.get(s..e).unwrap_or("");
                if is_textual_forbidden_ident(w) {
                    return TextualEffect::Always;
                }
                if prev_dollar && w != "crate" {
                    match metas.get(w) {
                        Some(MetaKind::AlwaysSafe) => {}
                        Some(
                            MetaKind::NonHeadExpr
                            | MetaKind::MatchedAttrMeta
                            | MetaKind::BareMeta
                            | MetaKind::MaySplice { .. }
                            | MetaKind::MayEmit,
                        )
                        | None => {
                            effect = effect.join(TextualEffect::IfInputMay);
                        }
                    }
                    prev_ident_or_group = true;
                } else {
                    prev_ident_or_group = !not_a_macro(unraw_ident(w));
                }
                prev_dollar = false;
            }
            Leaf(L::Dollar) => {
                if substitution_may_join_call(args, cursor, metas, prev_ident_or_group) {
                    return TextualEffect::Always;
                }
                prev_dollar = true;
                prev_ident_or_group = false;
            }
            Group(D::OpenBrace) if prev_dollar => return TextualEffect::Always,
            Leaf(L::Pound) => {
                prev_dollar = false;
                prev_ident_or_group = false;
                let Some((nk, _, _)) = next_non_trivia(args, &mut cursor) else {
                    return TextualEffect::Always;
                };
                let (is_inner, open_ok) = if nk == TokenKind::Bang {
                    let Some((nk2, _, _)) = next_non_trivia(args, &mut cursor) else {
                        return TextualEffect::Always;
                    };
                    (true, nk2 == TokenKind::OpenBracket)
                } else {
                    (false, nk == TokenKind::OpenBracket)
                };
                if !open_ok {
                    // `#anon` style marker token inside self-call args (not an attribute).
                    continue;
                }
                let Some((as_, ae)) =
                    skip_balanced_delim(args, &mut cursor, TokenKind::CloseBracket)
                else {
                    return TextualEffect::Always;
                };
                let Some(attr_body) = args.get(as_..ae) else {
                    return TextualEffect::Always;
                };
                if slice_has_forbidden_rhs_tokens(attr_body) {
                    return TextualEffect::Always;
                }
                if let Some(var) = single_metavar(attr_body) {
                    if !is_inner && metas.get(var) == Some(MetaKind::MatchedAttrMeta) {
                        effect = effect.join(TextualEffect::IfInputMay);
                    } else {
                        return TextualEffect::Always;
                    }
                } else if !is_textual_inert_attr_body(attr_body) {
                    return TextualEffect::Always;
                }
            }
            Leaf(L::Bang) if prev_ident_or_group => {
                // Any macro-call `!` inside self-call args breaks the inductive input invariant.
                let peek = cursor;
                if matches!(
                    next_non_trivia(args, &mut cursor),
                    Some((TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace | TokenKind::Dollar, _, _))
                ) {
                    return TextualEffect::Always;
                }
                cursor = peek;
                prev_dollar = false;
                prev_ident_or_group = false;
            }
            Group(D::OpenParen) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return TextualEffect::Always;
                };
                *slot = (TokenKind::CloseParen, prev_dollar);
                sp += 1;
                prev_dollar = false;
                prev_ident_or_group = false;
            }
            Group(D::OpenBracket) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return TextualEffect::Always;
                };
                *slot = (TokenKind::CloseBracket, false);
                sp += 1;
                prev_dollar = false;
                prev_ident_or_group = false;
            }
            Group(D::OpenBrace) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return TextualEffect::Always;
                };
                *slot = (TokenKind::CloseBrace, false);
                sp += 1;
                prev_dollar = false;
                prev_ident_or_group = false;
            }
            Group(D::CloseParen | D::CloseBracket | D::CloseBrace) => {
                let Some(top) = sp.checked_sub(1) else {
                    return TextualEffect::Always;
                };
                let Some(&(close, is_rep)) = stack.get(top) else {
                    return TextualEffect::Always;
                };
                if close != kind || (is_rep && has_bang_separator(args, cursor)) {
                    return TextualEffect::Always;
                }
                sp = top;
                prev_dollar = false;
                prev_ident_or_group = kind == TokenKind::CloseParen;
            }
            Leaf(L::Star | L::Plus | L::Question) => {
                prev_dollar = false;
                // Keep `prev_ident_or_group` for `$($m)+!`.
            }
            Leaf(L::Unknown | L::InvalidIdent) => return TextualEffect::Always,
            Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Semi | L::Comma | L::Bang)
                | Leaf(L::Colon | L::Or | L::Lt) => {
                prev_dollar = false;
                prev_ident_or_group = false;
            }
        }
    }
    if sp != 0 {
        return TextualEffect::Always;
    }
    effect
}

/// Classifies one rule's RHS `rhs` given its LHS metavariables `metas`, returning
/// `(TextualEffect, bare_self_call)`.
fn analyze_rhs(self_name: &str, metas: &MetaTable<'_>, rhs: &str) -> (TextualEffect, bool) {
    let mut effect = TextualEffect::Never;
    let mut bare_self_call = false;
    let mut stack = [RhsDelim::BodyBrace; MAX_TEXTUAL_DEPTH];
    let mut sp = 0usize;
    let mut non_item_depth = 0usize;
    let mut pending_kw = PendingKw::None;
    let mut angle_depth = 0u32;
    let mut prev_arrow = false;
    let mut path = RhsPath::None;
    let mut cursor = 0usize;

    while let Some((kind, s, e)) = next_non_trivia(rhs, &mut cursor) {
        let in_item_pos = non_item_depth == 0;
        let was_dollar = matches!(path, RhsPath::Dollar);
        let was_arrow = prev_arrow;
        prev_arrow = matches!(kind, TokenKind::Minus | TokenKind::Eq);

        // Global checks at EVERY depth: `macro_rules`, `macro_use`, `${...}`, unknown tokens.
        match classify_token(kind) {
            Leaf(L::Unknown | L::InvalidIdent) => return (TextualEffect::Always, false),
            Group(D::OpenBrace) if was_dollar => return (TextualEffect::Always, false),
            Leaf(L::Ident | L::RawIdent) => {
                let w = rhs.get(s..e).unwrap_or("");
                if is_textual_forbidden_ident(w) {
                    return (TextualEffect::Always, false);
                }
            }
            Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Semi | L::Comma | L::Pound)
                | Leaf(L::Bang | L::Dollar | L::Colon | L::Or)
                | Leaf(L::Lt | L::Plus | L::Star | L::Question)
                | Group(_) => {}
        }

        // Delimiter tracking (at all depths).
        match classify_token(kind) {
            Group(D::OpenParen) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return (TextualEffect::Always, false);
                };
                let is_rep = was_dollar;
                *slot = RhsDelim::Group { close: TokenKind::CloseParen, is_rep };
                sp += 1;
                if !is_rep {
                    non_item_depth += 1;
                }
                path = RhsPath::None;
                continue;
            }
            Group(D::OpenBracket) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return (TextualEffect::Always, false);
                };
                *slot = RhsDelim::Group { close: TokenKind::CloseBracket, is_rep: false };
                sp += 1;
                non_item_depth += 1;
                path = RhsPath::None;
                continue;
            }
            Group(D::OpenBrace) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return (TextualEffect::Always, false);
                };
                let frame = if in_item_pos
                    && angle_depth == 0
                    && matches!(pending_kw, PendingKw::Item | PendingKw::Extern)
                {
                    pending_kw = PendingKw::None;
                    RhsDelim::ItemBrace
                } else {
                    if in_item_pos && angle_depth == 0 {
                        pending_kw = PendingKw::None;
                    }
                    non_item_depth += 1;
                    RhsDelim::BodyBrace
                };
                *slot = frame;
                sp += 1;
                path = RhsPath::None;
                continue;
            }
            Group(D::CloseParen | D::CloseBracket | D::CloseBrace) => {
                let Some(top) = sp.checked_sub(1) else {
                    return (TextualEffect::Always, false);
                };
                let Some(frame) = stack.get(top).copied() else {
                    return (TextualEffect::Always, false);
                };
                let expected = match frame {
                    RhsDelim::Group { close, .. } => close,
                    RhsDelim::ItemBrace | RhsDelim::BodyBrace => TokenKind::CloseBrace,
                };
                if expected != kind {
                    return (TextualEffect::Always, false);
                }
                sp = top;
                match frame {
                    RhsDelim::Group { is_rep: false, .. } | RhsDelim::BodyBrace => {
                        non_item_depth = non_item_depth.saturating_sub(1);
                    }
                    RhsDelim::Group { is_rep: true, .. } => {
                        if has_bang_separator(rhs, cursor) {
                            return (TextualEffect::Always, false);
                        }
                    }
                    RhsDelim::ItemBrace => {}
                }
                if non_item_depth == 0 {
                    if matches!(frame, RhsDelim::ItemBrace | RhsDelim::BodyBrace)
                        && angle_depth == 0
                    {
                        pending_kw = PendingKw::None;
                    }
                    path = if matches!(frame, RhsDelim::Group { is_rep: true, .. }) {
                        RhsPath::Other
                    } else {
                        RhsPath::None
                    };
                } else {
                    path = RhsPath::None;
                }
                continue;
            }
            Leaf(_) => {}
        }

        if !in_item_pos {
            path = if kind == TokenKind::Dollar { RhsPath::Dollar } else { RhsPath::None };
            continue;
        }

        // Item-position checks (`non_item_depth == 0`).
        match classify_token(kind) {
            Leaf(L::Semi) => {
                pending_kw = PendingKw::None;
                angle_depth = 0;
                path = RhsPath::None;
            }
            Leaf(L::Lt) => {
                angle_depth = angle_depth.saturating_add(1);
                path = RhsPath::None;
            }
            Leaf(L::Gt) if !was_arrow && angle_depth > 0 => {
                angle_depth -= 1;
                path = RhsPath::None;
            }
            Leaf(L::Pound) => {
                path = RhsPath::None;
                let peek = cursor;
                let Some((nk, _, _)) = next_non_trivia(rhs, &mut cursor) else {
                    return (TextualEffect::Always, false);
                };
                let (is_inner, open_ok) = if nk == TokenKind::Bang {
                    let Some((nk2, _, _)) = next_non_trivia(rhs, &mut cursor) else {
                        return (TextualEffect::Always, false);
                    };
                    (true, nk2 == TokenKind::OpenBracket)
                } else {
                    (false, nk == TokenKind::OpenBracket)
                };
                if !open_ok {
                    cursor = peek;
                    return (TextualEffect::Always, false);
                }
                let Some((as_, ae)) =
                    skip_balanced_delim(rhs, &mut cursor, TokenKind::CloseBracket)
                else {
                    return (TextualEffect::Always, false);
                };
                let Some(attr_body) = rhs.get(as_..ae) else {
                    return (TextualEffect::Always, false);
                };
                if slice_has_forbidden_rhs_tokens(attr_body) {
                    return (TextualEffect::Always, false);
                }
                if let Some(var) = single_metavar(attr_body) {
                    if !is_inner && metas.get(var) == Some(MetaKind::MatchedAttrMeta) {
                        effect = effect.join(TextualEffect::IfInputMay);
                    } else {
                        return (TextualEffect::Always, false);
                    }
                } else if !is_textual_inert_attr_body(attr_body) {
                    return (TextualEffect::Always, false);
                }
            }
            Leaf(L::Dollar) => {
                let after_path = !matches!(path, RhsPath::None);
                // A repetition disappears during transcription. Its first token
                // can supply the bang just as a direct substitution can.
                let mut peek = cursor;
                if substitution_may_join_call(rhs, cursor, metas, after_path)
                    || (after_path && matches!(next_non_trivia(rhs, &mut peek), Some((TokenKind::OpenParen, _, _))))
                {
                    return (TextualEffect::Always, false);
                }
                path = RhsPath::Dollar;
            }
            Leaf(L::Colon) => {
                path = match path {
                    RhsPath::DollarCrate => RhsPath::DollarCrateColon1(e),
                    RhsPath::DollarCrateColon1(prev_e) if s == prev_e => RhsPath::DollarCrateSep,
                    RhsPath::GlobalCoreStd { last, segs } => {
                        RhsPath::GlobalCoreStdColon1 { last, segs, end: e }
                    }
                    RhsPath::GlobalCoreStdColon1 { last, segs, end: prev_e } if s == prev_e => {
                        RhsPath::GlobalCoreStdSep { last, segs }
                    }
                    RhsPath::None => RhsPath::LeadColon1(e),
                    RhsPath::LeadColon1(prev_e) if s == prev_e => RhsPath::LeadSep,
                    RhsPath::Dollar | RhsPath::DollarCrateColon1(_) | RhsPath::DollarCrateSep
                    | RhsPath::DollarCrateSeg(_) | RhsPath::LeadColon1(_) | RhsPath::LeadSep
                    | RhsPath::GlobalCoreStdColon1 { .. } | RhsPath::GlobalCoreStdSep { .. }
                    | RhsPath::Bare(_) | RhsPath::Other => RhsPath::Other,
                };
            }
            Leaf(L::Ident | L::RawIdent) => {
                let raw_word = rhs.get(s..e).unwrap_or("");
                let w = unraw_ident(raw_word);
                if was_dollar {
                    if w == "crate" && kind == TokenKind::Ident {
                        path = RhsPath::DollarCrate;
                    } else {
                        match metas.get(raw_word) {
                            Some(MetaKind::AlwaysSafe) => {}
                            Some(MetaKind::NonHeadExpr) if pending_kw != PendingKw::None => {}
                            Some(
                                MetaKind::NonHeadExpr
                                | MetaKind::MatchedAttrMeta
                                | MetaKind::BareMeta
                                | MetaKind::MaySplice { .. }
                                | MetaKind::MayEmit,
                            )
                            | None => {
                                effect = effect.join(TextualEffect::IfInputMay);
                            }
                        }
                        path = RhsPath::Other;
                    }
                } else {
                    if kind == TokenKind::Ident && angle_depth == 0 {
                        pending_kw = match (pending_kw, w) {
                            (PendingKw::None, "const") => PendingKw::Const,
                            (PendingKw::None | PendingKw::Const, "extern") => PendingKw::Extern,
                            (PendingKw::None | PendingKw::Const, "impl" | "trait" | "mod") => {
                                PendingKw::Item
                            }
                            (PendingKw::None | PendingKw::Const | PendingKw::Extern, "fn") => {
                                PendingKw::Body
                            }
                            (
                                PendingKw::None,
                                "struct" | "enum" | "union" | "static" | "type" | "use",
                            ) => PendingKw::Body,
                            (PendingKw::None | PendingKw::Const | PendingKw::Extern
                                | PendingKw::Item | PendingKw::Body, _) => pending_kw,
                        };
                    }
                    path = match path {
                        RhsPath::DollarCrateSep if kind == TokenKind::Ident => {
                            RhsPath::DollarCrateSeg(w)
                        }
                        RhsPath::LeadSep
                            if kind == TokenKind::Ident && matches!(w, "core" | "std") =>
                        {
                            RhsPath::GlobalCoreStd { last: w, segs: 1 }
                        }
                        RhsPath::GlobalCoreStdSep { segs, .. } if kind == TokenKind::Ident => {
                            RhsPath::GlobalCoreStd { last: w, segs: segs.saturating_add(1) }
                        }
                        RhsPath::None if kind == TokenKind::Ident => {
                            if not_a_macro(w) {
                                RhsPath::None
                            } else {
                                RhsPath::Bare(w)
                            }
                        }
                        RhsPath::None | RhsPath::Dollar | RhsPath::DollarCrate
                        | RhsPath::DollarCrateColon1(_) | RhsPath::DollarCrateSep
                        | RhsPath::DollarCrateSeg(_) | RhsPath::LeadColon1(_) | RhsPath::LeadSep
                        | RhsPath::GlobalCoreStd { .. } | RhsPath::GlobalCoreStdColon1 { .. }
                        | RhsPath::GlobalCoreStdSep { .. } | RhsPath::Bare(_) | RhsPath::Other => RhsPath::Other,
                    };
                }
            }
            Leaf(L::Bang) => {
                let peek = cursor;
                let next_tok = next_non_trivia(rhs, &mut cursor);
                let is_call_open = next_tok.and_then(|(nk, _, _)| opening_delimiter(nk));
                let is_dollar_args = next_tok.is_some_and(|(nk, _, _)| nk == TokenKind::Dollar);
                if is_dollar_args {
                    return (TextualEffect::Always, false);
                }
                let Some((_, close_tok)) = is_call_open else {
                    // Not a macro invocation (`!=`, unary `!expr`, `-> !`).
                    cursor = peek;
                    path = RhsPath::None;
                    continue;
                };
                let Some((arg_s, arg_e)) = skip_balanced_delim(rhs, &mut cursor, close_tok) else {
                    return (TextualEffect::Always, false);
                };
                let Some(args_slice) = rhs.get(arg_s..arg_e) else {
                    return (TextualEffect::Always, false);
                };
                match path {
                    RhsPath::DollarCrateSeg(seg) if !self_name.is_empty() && seg == self_name => {
                        let sub = check_self_call_args(args_slice, metas);
                        if sub == TextualEffect::Always {
                            return (TextualEffect::Always, false);
                        }
                        effect = effect.join(sub);
                    }
                    RhsPath::Bare(seg) if !self_name.is_empty() && seg == self_name => {
                        let sub = check_self_call_args(args_slice, metas);
                        if sub == TextualEffect::Always {
                            return (TextualEffect::Always, false);
                        }
                        bare_self_call = true;
                        effect = effect.join(sub);
                    }
                    RhsPath::GlobalCoreStd { last, segs }
                        if segs >= 2 && is_non_textual_builtin(last) =>
                    {
                        if slice_has_forbidden_rhs_tokens(args_slice) {
                            return (TextualEffect::Always, false);
                        }
                    }
                    RhsPath::None | RhsPath::Dollar | RhsPath::DollarCrate
                    | RhsPath::DollarCrateColon1(_) | RhsPath::DollarCrateSep
                    | RhsPath::DollarCrateSeg(_) | RhsPath::LeadColon1(_) | RhsPath::LeadSep
                    | RhsPath::GlobalCoreStd { .. } | RhsPath::GlobalCoreStdColon1 { .. }
                    | RhsPath::GlobalCoreStdSep { .. } | RhsPath::Bare(_) | RhsPath::Other => return (TextualEffect::Always, false),
                }
                path = RhsPath::None;
            }
            Leaf(L::Star | L::Plus | L::Question)
                if matches!(path, RhsPath::Other) =>
            {
                // Keep `RhsPath::Other` across repetition operators so `$($m)+!()` is caught.
                // A repeated sequence ending in `!` can also acquire its group here.
                let mut peek = cursor;
                if matches!(
                    next_non_trivia(rhs, &mut peek),
                    Some((TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace, _, _))
                ) {
                    return (TextualEffect::Always, false);
                }
            }
            Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Unknown | L::InvalidIdent)
                | Leaf(L::Comma | L::Or | L::Plus | L::Star)
                | Leaf(L::Question) | Group(_) => {
                path = RhsPath::None;
            }
        }
    }

    if sp != 0 {
        return (TextualEffect::Always, false);
    }
    (effect, bare_self_call)
}

/// Classifies a `macro_rules!` body (the text inside `macro_rules! name { <rules> }`) with its
/// defining name `self_name` (empty if unnamed) and `local_inner` (`#[macro_export(local_inner_macros)]`),
/// returning `(TextualEffect, bare_self_call)`.
pub fn textual_effect_rules_for(
    self_name: &str,
    rules: &str,
    _local_inner: bool,
) -> (TextualEffect, bool) {
    if u32::try_from(rules.len()).is_err() {
        return (TextualEffect::Always, false);
    }
    let mut combined = TextualEffect::Never;
    let mut bare_self = false;
    let mut cursor = 0usize;
    while let Some((open_kind, _, _)) = next_non_trivia(rules, &mut cursor) {
        let Some((_, lhs_close)) = opening_delimiter(open_kind) else {
            return (TextualEffect::Always, false);
        };
        let Some((lhs_s, lhs_e)) = skip_balanced_delim(rules, &mut cursor, lhs_close) else {
            return (TextualEffect::Always, false);
        };
        let Some(lhs) = rules.get(lhs_s..lhs_e) else {
            return (TextualEffect::Always, false);
        };
        let Some((TokenKind::Eq, _, eq_e)) = next_non_trivia(rules, &mut cursor) else {
            return (TextualEffect::Always, false);
        };
        let Some((TokenKind::Gt, gt_s, _)) = next_non_trivia(rules, &mut cursor) else {
            return (TextualEffect::Always, false);
        };
        if gt_s != eq_e {
            return (TextualEffect::Always, false);
        }
        let Some((rhs_open, _, _)) = next_non_trivia(rules, &mut cursor) else {
            return (TextualEffect::Always, false);
        };
        let Some((_, rhs_close)) = opening_delimiter(rhs_open) else {
            return (TextualEffect::Always, false);
        };
        let Some((rhs_s, rhs_e)) = skip_balanced_delim(rules, &mut cursor, rhs_close) else {
            return (TextualEffect::Always, false);
        };
        let Some(rhs) = rules.get(rhs_s..rhs_e) else {
            return (TextualEffect::Always, false);
        };
        let Some(metas) = parse_lhs_metas(lhs) else {
            return (TextualEffect::Always, false);
        };
        let (arm_effect, arm_bare_self) = analyze_rhs(self_name, &metas, rhs);
        combined = combined.join(arm_effect);
        bare_self |= arm_bare_self;
        if combined == TextualEffect::Always {
            return (TextualEffect::Always, false);
        }
        // Consume optional `;` or `,` arm separator.
        let save = cursor;
        if let Some((sep, _, _)) = next_non_trivia(rules, &mut cursor) {
            if !matches!(sep, TokenKind::Semi | TokenKind::Comma) {
                cursor = save;
            }
        }
    }
    (combined, bare_self)
}

/// Conservative static classification of a `macro_rules!` definition's rules (the interior of
/// `macro_rules! m { <rules> }`).
pub fn textual_effect_rules(rules: &str) -> TextualEffect {
    textual_effect_rules_for("", rules, false).0
}

/// Classifies a `macro` 2.0 definition with its name `self_name`, optional parameter list
/// (`macro m(<params>) { <body> }`) and body (`macro m { <arms> }`).
pub fn textual_effect_macro2_for(
    self_name: &str,
    params: Option<&str>,
    body: &str,
) -> (TextualEffect, bool) {
    match params {
        Some(lhs) => {
            if u32::try_from(lhs.len()).is_err() || u32::try_from(body.len()).is_err() {
                return (TextualEffect::Always, false);
            }
            let Some(metas) = parse_lhs_metas(lhs) else {
                return (TextualEffect::Always, false);
            };
            analyze_rhs(self_name, &metas, body)
        }
        None => textual_effect_rules_for(self_name, body, false),
    }
}

/// Conservative static classification of a `macro` 2.0 definition.
pub fn textual_effect_macro2(params: Option<&str>, body: &str) -> TextualEffect {
    textual_effect_macro2_for("", params, body).0
}

/// Fast single-pass token scan of a function-like macro call's input arguments: returns `true`
/// if `input` could emit a textual-scope entry (`macro_rules!`, `#[macro_use] mod`, any macro
/// call `!`, or any non-inert `#[...]` attribute) when transcribed into item position (even if
/// nested inside `{ ... }` that a macro like `cfg_if!` strips).
pub fn call_input_may_emit_textual(input: &str) -> bool {
    if u32::try_from(input.len()).is_err() {
        return true;
    }
    let mut stack = [TokenKind::CloseParen; MAX_TEXTUAL_DEPTH];
    let mut sp = 0usize;
    let mut cursor = 0usize;
    let mut prev_ident_or_group = false;
    while let Some((kind, s, e)) = next_non_trivia(input, &mut cursor) {
        match classify_token(kind) {
            Leaf(L::Ident | L::RawIdent) => {
                let w = input.get(s..e).unwrap_or("");
                if is_textual_forbidden_ident(w) {
                    return true;
                }
                prev_ident_or_group = !not_a_macro(unraw_ident(w));
            }
            Leaf(L::Pound) => {
                prev_ident_or_group = false;
                let peek = cursor;
                let Some((nk, _, _)) = next_non_trivia(input, &mut cursor) else {
                    return true;
                };
                let open_ok = if nk == TokenKind::Bang {
                    next_non_trivia(input, &mut cursor)
                        .is_some_and(|(nk2, _, _)| nk2 == TokenKind::OpenBracket)
                } else {
                    nk == TokenKind::OpenBracket
                };
                if !open_ok {
                    cursor = peek;
                    continue;
                }
                let Some((as_, ae)) =
                    skip_balanced_delim(input, &mut cursor, TokenKind::CloseBracket)
                else {
                    return true;
                };
                let Some(attr_body) = input.get(as_..ae) else {
                    return true;
                };
                if slice_has_forbidden_rhs_tokens(attr_body)
                    || !is_textual_inert_attr_body(attr_body)
                {
                    return true;
                }
            }
            Leaf(L::Bang) if prev_ident_or_group => {
                let peek = cursor;
                if matches!(
                    next_non_trivia(input, &mut cursor),
                    Some((TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace, _, _))
                ) {
                    return true;
                }
                cursor = peek;
                prev_ident_or_group = false;
            }
            Group(D::OpenParen) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = TokenKind::CloseParen;
                sp += 1;
                prev_ident_or_group = false;
            }
            Group(D::OpenBracket) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = TokenKind::CloseBracket;
                sp += 1;
                prev_ident_or_group = false;
            }
            Group(D::OpenBrace) => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = TokenKind::CloseBrace;
                sp += 1;
                prev_ident_or_group = false;
            }
            Group(D::CloseParen | D::CloseBracket | D::CloseBrace) => {
                let Some(top) = sp.checked_sub(1) else {
                    return true;
                };
                if stack.get(top).copied() != Some(kind) {
                    return true;
                }
                sp = top;
                prev_ident_or_group = kind == TokenKind::CloseParen;
            }
            Leaf(L::Unknown | L::InvalidIdent) => return true,
            Leaf(L::Passive | L::Eq | L::Gt | L::Literal | L::Semi | L::Comma | L::Bang)
                | Leaf(L::Dollar | L::Colon | L::Or | L::Lt)
                | Leaf(L::Plus | L::Star | L::Question) => prev_ident_or_group = false,
        }
    }
    sp != 0
}

#[cfg(test)]
mod tests {
    #[test]
    fn nested_functions_keep_unsafe_hazard_lists() -> Result<(), &'static str> {
        let heap = blaze_own::testing::heap();
        for text in [
            "fn outer() { unsafe(ffi) fn inner() {} inner(); }",
            "fn outer() { const unsafe(bounds | ptr) fn inner() {} inner(); }",
            "fn outer() { pub unsafe(ffi) fn inner() {} inner(); }",
            "fn outer() { async unsafe(ffi) fn inner() {} inner(); }",
        ] {
            let out = with alloc = heap.alloc() { super::scan(text) };
            assert_eq!(out.end, super::NestedEnd::Whole);
            assert_eq!(out.items.len(), 1);
            let item = out.items.get(0).ok_or("missing inner function")?;
            assert_eq!(item.kind, super::NestedKind::Fn);
            let expected = text.strip_prefix("fn outer() { ")
                .and_then(|body| body.strip_suffix(" inner(); }"))
                .ok_or("invalid outer function fixture")?;
            assert_eq!(item.range.of(text), expected);
        }
        Ok(())
    }

    #[test]
    fn subexpression_braces_keep_statement_gates_until_the_semicolon() -> Result<(), &'static str> {
        let heap = blaze_own::testing::heap();
        let text = "fn f() {
            #[cfg(any())] let _ = { 0 } + { impl S { fn leaked() {} } 0 };
            #[cfg(b)] n + { 0 } + m!{} + { struct B; 0 };
            #[cfg(c)] { struct C; } #[cfg(d)] { struct D; }
            #[cfg(e)] if c { struct E; } struct S;
            { struct Ungated; }
        }";
        let out = with alloc = heap.alloc() { super::scan(text) };
        assert_eq!(out.end, super::NestedEnd::Whole);
        assert_eq!(out.items.len(), 7);
        let gate = |i: usize| -> Result<&str, &'static str> {
            let item = out.items.get(i).ok_or("missing item")?;
            let index = usize::try_from(item.block).map_err(|_| "block index overflow")?;
            Ok(out.blocks.get(index).ok_or("missing block")?.attrs.of(text))
        };
        assert_eq!(out.items[0].kind, super::NestedKind::Impl);
        assert_eq!(gate(0)?, "#[cfg(any())]");
        assert_eq!(gate(1)?, "#[cfg(b)]");
        assert_eq!(gate(2)?, "#[cfg(c)]");
        assert_eq!(gate(3)?, "#[cfg(d)]");
        assert_eq!(gate(4)?, "#[cfg(e)]");
        assert_eq!(out.items[5].range.of(text), "struct S;");
        assert_eq!(gate(6)?, "");
        Ok(())
    }

    #[test]
    fn raw_declaration_names_do_not_act_as_keywords() {
        let heap = blaze_own::testing::heap();
        let text = "fn f() { union r#type { x: u32 } const r#fn: u32 = 1;
            static r#move: u32 = 1; r#union!{} r#const!{} r#static!{} }";
        let out = with alloc = heap.alloc() { super::scan(text) };
        assert_eq!(out.end, super::NestedEnd::Whole);
        assert_eq!(out.items.len(), 3);
        assert_eq!(out.items[0].kind, super::NestedKind::Union);
        assert_eq!(out.items[1].kind, super::NestedKind::Const);
        assert_eq!(out.items[2].kind, super::NestedKind::Static);
        assert_eq!(out.calls.len(), 3);
    }

    #[test]
    fn keyword_before_never_type_does_not_start_a_type_macro() {
        let heap = blaze_own::testing::heap();
        let text = "fn outer() {
            fn f() -> &mut ! { loop {} } struct S;
            fn g() -> *const ! { loop {} } struct G;
            fn h() -> r#mut!{} { loop {} } struct H;
        }";
        let out = with alloc = heap.alloc() { super::scan(text) };
        assert_eq!(out.end, super::NestedEnd::Whole);
        assert_eq!(out.items.len(), 6);
        assert_eq!(out.items[0].range.of(text), "fn f() -> &mut ! { loop {} }");
        assert_eq!(out.items[1].range.of(text), "struct S;");
        assert_eq!(out.items[2].range.of(text), "fn g() -> *const ! { loop {} }");
        assert_eq!(out.items[3].range.of(text), "struct G;");
        assert_eq!(out.items[4].range.of(text), "fn h() -> r#mut!{} { loop {} }");
        assert_eq!(out.items[5].range.of(text), "struct H;");
    }

    #[test]
    fn move_blocks_leave_a_fresh_statement() {
        let heap = blaze_own::testing::heap();
        let text = "fn outer() {
            async move {} struct A;
            gen move {} struct B;
            async gen move {} struct C;
            gen fn numbers() -> u8 { yield 1; }
            async gen fn events() -> u8 { yield 2; }
        }";
        let out = with alloc = heap.alloc() { super::scan(text) };
        assert_eq!(out.end, super::NestedEnd::Whole);
        assert_eq!(out.items.len(), 5);
        assert_eq!(out.items[0].range.of(text), "struct A;");
        assert_eq!(out.items[1].range.of(text), "struct B;");
        assert_eq!(out.items[2].range.of(text), "struct C;");
        assert_eq!(out.items[3].range.of(text), "gen fn numbers() -> u8 { yield 1; }");
        assert_eq!(out.items[4].range.of(text), "async gen fn events() -> u8 { yield 2; }");
    }

    #[test]
    fn nested_comptime_functions_keep_their_modifiers() {
        let heap = blaze_own::testing::heap();
        let text = "fn outer() {
            #[inline] pub comptime fn Id(T: type) -> type { T }
            const comptime /* gap */ fn Other(U: type) -> type { U }
            #[cfg_attr(any(), marker(fn))] ghost fn hidden() {}
            extern \"C\" proof fn lemma() {}
            type::struct_from(.{ value: T });
            const comptime: usize = 0;
            const safe: usize = 1;
            const auto: usize = 2;
            type Alias = usize;
        }";
        let out = with alloc = heap.alloc() { super::scan(text) };
        assert_eq!(out.end, super::NestedEnd::Whole);
        let mut items = out.items.iter().map(|item| (item.kind, item.range.of(text)));
        assert_eq!(
            items.next(),
            Some((super::NestedKind::Fn, "#[inline] pub comptime fn Id(T: type) -> type { T }"))
        );
        assert_eq!(
            items.next(),
            Some((super::NestedKind::Fn, "const comptime /* gap */ fn Other(U: type) -> type { U }"))
        );
        assert_eq!(
            items.next(),
            Some((super::NestedKind::Fn, "#[cfg_attr(any(), marker(fn))] ghost fn hidden() {}"))
        );
        assert_eq!(items.next(), Some((super::NestedKind::Fn, "extern \"C\" proof fn lemma() {}")));
        assert_eq!(items.next(), Some((super::NestedKind::Const, "const comptime: usize = 0;")));
        assert_eq!(items.next(), Some((super::NestedKind::Const, "const safe: usize = 1;")));
        assert_eq!(items.next(), Some((super::NestedKind::Const, "const auto: usize = 2;")));
        assert_eq!(items.next(), Some((super::NestedKind::TypeAlias, "type Alias = usize;")));
        assert_eq!(items.next(), None);
    }

    #[test]
    fn nested_comptime_headers_preserve_generics_and_reject_missing_bodies() {
        let heap = blaze_own::testing::heap();
        let text = "fn outer() {
            comptime fn Id<T, const N: usize = { 1 }>(U: type) -> type where T: Copy { U }
            struct After;
        }";
        let out = with alloc = heap.alloc() { super::scan(text) };
        assert_eq!(out.end, super::NestedEnd::Whole);
        let mut items = out.items.iter().map(|item| item.range.of(text));
        assert_eq!(items.next(), Some(
            "comptime fn Id<T, const N: usize = { 1 }>(U: type) -> type where T: Copy { U }"
        ));
        assert_eq!(items.next(), Some("struct After;"));
        assert_eq!(items.next(), None);

        let broken = "fn outer() { comptime fn Missing(T: type) -> type }";
        let out = with alloc = heap.alloc() { super::scan(broken) };
        assert_eq!(out.end, super::NestedEnd::Unbalanced);
        assert!(out.surface_by_text);
    }

    #[test]
    fn balanced_groups_beyond_scan_budget_cannot_prove_an_empty_surface() {
        let heap = blaze_own::testing::heap();
        for depth in [super::MAX_SCAN_GROUPS, super::MAX_SCAN_GROUPS + 1] {
            let mut text = "(".repeat(depth);
            text.push_str(&")".repeat(depth));
            let out = with alloc = heap.alloc() { super::scan(&text) };
            if depth == super::MAX_SCAN_GROUPS {
                assert_eq!(out.end, super::NestedEnd::Whole);
                assert!(!out.surface_by_text);
            } else {
                assert_eq!(out.end, super::NestedEnd::Unbalanced);
                assert!(out.surface_by_text);
            }
        }
    }

    #[test]
    fn nested_functions_keep_braced_clauses_and_contextual_names() {
        let heap = blaze_own::testing::heap();
        let text = "fn outer() {
            fn inner() / {panic} {}
            fn inner() using {} {}
            fn inner() / {panic} using (a: A) {}
            fn inner() / {panic} requires(true) {}
            fn inner() -> Vec<T> using /* gap */ {} / {panic} { make() }
            fn inner() / {panic} using {} { struct Local; }
            fn using() -> using { value }
            fn f() -> m::using { value }
            fn f() -> &'a using { value }
            fn f() -> impl using { value }
            fn f() -> impl for<'a> using { value }
            struct using {}
            struct After;
        }";
        let out = with alloc = heap.alloc() { super::scan(text) };
        assert_eq!(out.end, super::NestedEnd::Whole);
        let items = out.items.iter().map(|item| item.range.of(text));
        let expected = text.lines().map(str::trim).skip(1).take_while(|line| *line != "}");
        assert!(items.eq(expected));
    }

    #[test]
    fn nested_function_clauses_end_at_the_body() {
        let heap = blaze_own::testing::heap();
        for function in [
            "fn f(using: bool) requires using {}",
            "fn f<T, requires>(flag: bool) using {} requires !flag {}",
            "fn f(flag: bool) -> Pair<{ 1 }, requires> using {} requires !flag { value }",
            "comptime fn f(flag: bool) -> type using {} requires !flag { u32 }",
            "fn f() -> impl Copy + 'static using {} { 0u8 }",
            "fn f<T>() where T: Copy, requires!{}: Clone {}",
            "fn f<T>() where T: Copy, recommends!{}: Clone using {} requires !flag {}",
            "fn f<T>() where T: Copy, ensures /* gap */ !(T): Clone using {} {}",
            "fn f<T>() where T: Copy, decreases![T]: Clone using {} {}",
            "fn f<T>(using: bool) where T: Copy, requires !(true) && using {}",
            "fn f() -> u32 is using { 1 }",
            "fn f() -> bool is true using {} { true }",
            "fn f() -> bool is false using {} requires !flag { false }",
            "fn f() -> u32 is 1.. using {} { 1 }",
            "fn f() -> u32 is 1..requires using {} { 1 }",
            "fn f() -> u32 is 1..=ensures using {} { 1 }",
            "fn f() ! {panic} {}",
            "fn f(using: bool) recommends using {}",
            "fn f(using: bool) ensures using {}",
            "fn f(using: u32) decreases using {}",
            "fn f(using: bool) requires check!{} ensures using {}",
            "fn f() -> u32 is 1..using {}",
            "fn f() -> u32 is 1..using { module::value() }",
            "fn f() -> u32 is 1.. using { cap: Cap } { 1 }",
        ] {
            let text = std::format!("fn outer() {{ {function} struct Next; }}");
            let out = with alloc = heap.alloc() { super::scan(&text) };
            assert_eq!(out.end, super::NestedEnd::Whole, "{function}");
            let mut items = out.items.iter().map(|item| (item.kind, item.range.of(&text)));
            assert_eq!(items.next(), Some((super::NestedKind::Fn, function)), "{function}");
            assert_eq!(items.next(), Some((super::NestedKind::Struct, "struct Next;")), "{function}");
            assert_eq!(items.next(), None, "{function}");
        }
    }

    #[test]
    fn braced_type_macros_belong_to_the_item_header() {
        let heap = blaze_own::testing::heap();
        let text = "fn f() {
            impl ty!{} { fn x() {} }
            fn g() -> m::ty! /* gap */ {} { S }
            trait T: ty!{} { fn y(); }
            fn diverge() -> ! { loop {} }
            struct S;
        }";
        let out = with alloc = heap.alloc() { super::scan(text) };
        assert_eq!(out.end, super::NestedEnd::Whole);
        assert_eq!(out.items.len(), 5);
        assert_eq!(out.items[0].range.of(text), "impl ty!{} { fn x() {} }");
        assert_eq!(out.items[1].range.of(text), "fn g() -> m::ty! /* gap */ {} { S }");
        assert_eq!(out.items[2].range.of(text), "trait T: ty!{} { fn y(); }");
        assert_eq!(super::trait_head(out.items[2].range.of(text)), "trait T: ty!{}");
        assert_eq!(out.items[3].range.of(text), "fn diverge() -> ! { loop {} }");
        assert_eq!(out.items[4].range.of(text), "struct S;");
    }

    #[test]
    fn statement_and_arm_resets_preserve_enclosing_block() {
        let heap = blaze_own::testing::heap();
        let text = "fn f() { a(); g([first!()]); match x { A => 0, B => g(second!()), } }";
        let out = with alloc = heap.alloc() { super::scan(text) };
        assert_eq!(out.end, super::NestedEnd::Whole);
        assert!(out.head_calls.is_empty());
        assert_eq!(out.calls.len(), 2);
        assert_eq!(out.calls[0].block, 0);
        assert_eq!(out.blocks[1].parent, Some(0));
        assert_eq!(out.calls[1].block, 1);
    }

    #[test]
    fn cfg_attr_keeps_the_newline_ending_a_predicate_comment() -> Result<(), &'static str> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let text = "#[cfg_attr(all() // explanation\n    , cfg(any()))]";
        let end = u32::try_from(text.len()).map_err(|_| "attribute length overflow")?;
        let range = super::Range { start: 0, end };
        let mut emitted = crate::scratch::string(alloc);
        super::for_each_cfg_attr(text, range, alloc, |piece| with alloc = alloc {
            match piece {
                super::CfgEmit::Lit(s) => emitted.push_str(s),
                super::CfgEmit::Src(r) => emitted.push_str(r.of(text)),
            }
        });
        assert_eq!(emitted.as_str(), "#[cfg_attr(all() // explanation\n    , cfg(any()))]\n");
        Ok(())
    }

    #[test]
    fn nested_gate_hash_feeds_shared_predicates_once() {
        let heap = blaze_own::testing::heap();
        let text = "#[cfg_attr(outer, cfg_attr(inner, cfg(a), cfg(b)), cfg(c))]";
        let range = super::Range { start: 0, end: super::offset(text.len()) };
        let mut outer = 0;
        let mut inner = 0;
        let mut leaves = 0;
        let gated = with alloc = heap.alloc() {
            super::feed_cfg_attrs(text, range, &mut |part| {
                if part == b"outer" {
                    outer += 1;
                } else if part == b"inner" {
                    inner += 1;
                } else if part == b"a" || part == b"b" || part == b"c" {
                    leaves += 1;
                }
            })
        };
        assert!(gated);
        assert_eq!((outer, inner, leaves), (1, 1, 3));
    }

    #[test]
    fn unwritten_locals_feed_fixed_size_inherited_gates() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shape = |text: &str| {
            let mut bytes = crate::scratch::vector::<u8>(alloc);
            let whole = with alloc = alloc {
                super::digest_body_blocks(text, &mut |part| {
                    with alloc = alloc { bytes.extend_from_slice(part) }
                })
            };
            assert!(!whole);
            bytes
        };
        let short = shape("fn f() { #[cfg(a)] { fn x() {} fn y() {} } }");
        let deep = shape(
            "fn f() { #[cfg(a)] { #[cfg_attr(b, cfg_attr(c, cfg(long_name)))] { fn x() {} fn y() {} } } }",
        );
        let changed = shape(
            "fn f() { #[cfg(d)] { #[cfg_attr(b, cfg_attr(c, cfg(long_name)))] { fn x() {} fn y() {} } } }",
        );
        let inner_changed = shape(
            "fn f() { #[cfg(a)] { #[cfg_attr(b, cfg_attr(d, cfg(long_name)))] { fn x() {} fn y() {} } } }",
        );
        let inert = shape("fn f() { #[cfg(a)] { { fn x() {} fn y() {} } } }");
        assert_eq!(short.len(), deep.len());
        assert_ne!(&short[..], &deep[..]);
        assert_ne!(&deep[..], &changed[..]);
        assert_ne!(&deep[..], &inner_changed[..]);
        assert_eq!(&short[..], &inert[..]);
    }

    #[test]
    fn empty_items_keep_calls_and_unbalanced_surface() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let text = "fn f() { g(#[cfg(a)] ([emit!(), { inside!(); }]), next!()); }";
        let out = with alloc = alloc { super::scan(text) };
        assert_eq!(out.end, super::NestedEnd::Whole);
        assert!(out.items.is_empty());
        assert!(!out.surface_by_text);
        assert!(out.writes());
        assert_eq!(out.calls.len(), 3);
        let attrs = out.calls[0].elem_attrs;
        assert_eq!(attrs.get(text), Some("#[cfg(a)]"));
        assert_eq!(out.blocks[1].parent, Some(0));
        assert_eq!(out.blocks[1].elem_attrs, attrs);
        assert_eq!(out.calls[1].block, 1);
        assert_eq!(out.calls[2].block, 0);
        for call in &out.calls[1..] {
            assert_eq!(call.elem_attrs.start, call.elem_attrs.end);
        }

        let broken = with alloc = alloc { super::scan("fn f() { g(emit!()") };
        assert_eq!(broken.end, super::NestedEnd::Unbalanced);
        assert!(broken.items.is_empty());
        assert!(broken.surface_by_text);
        assert_eq!(broken.calls.len(), 1);
    }

    #[test]
    fn child_scans_isolate_siblings_and_stop_at_depth_limit() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let text = "fn f() { fn a() { fn inner() { impl X {} } } fn b() {} fn c() { emit!(); } }";
        let out = with alloc = alloc { super::scan(text) };
        assert_eq!(out.items.len(), 3);
        assert!(out.surface_by_text);
        assert!(out.items[0].body_writes && out.items[0].surface);
        assert!(!out.items[1].body_writes && !out.items[1].surface);
        assert!(out.items[2].body_writes && !out.items[2].surface);

        let leaf = "fn f() { fn b() {} }";
        let before = with alloc = alloc { super::scan_at(leaf, 63) };
        assert!(!before.items[0].body_writes && !before.surface_by_text);
        let capped = with alloc = alloc { super::scan_at(leaf, 64) };
        assert!(capped.items[0].body_writes && capped.surface_by_text);
    }

    #[test]
    fn textual_effect_tables_are_sorted() {
        assert!(super::NON_TEXTUAL_BUILTINS.windows(2).all(|w| w[0] < w[1]));
        assert!(super::TEXTUAL_INERT_ATTRS.windows(2).all(|w| w[0] < w[1]));
        assert!(super::BUILTIN_DERIVES.windows(2).all(|w| w[0] < w[1]));
    }

    #[test]
    fn match_forms_keep_arm_attributes_local_in_the_nested_scan() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        for text in [
            "fn f() { match { x } { A => a!(), #[cfg(b)] B => b!(), C => c!() } }",
            "fn f() { x..match { y } { A => a!(), #[cfg(b)] B => b!(), C => c!() }; }",
            "fn f() { x . /* gap */ match { A => a!(), #[cfg(b)] B => b!(), C => c!() }; }",
            "const C: u8 = x.match { A => a!(), #[cfg(b)] B => b!(), C => c!() };",
            "fn f() { if x |> match y { A => a!(), #[cfg(b)] B => b!(), C => c!() } {} }",
            "fn f() { match x |> match y { _ => f } { A => a!(), #[cfg(b)] B => b!(), C => c!() } }",
            "fn f() { match x |> match {} { _ => f } { A => a!(), #[cfg(b)] B => b!(), C => c!() } }",
            "fn f() { if x.match { A => a!(), #[cfg(b)] B => b!(), C => c!() } {} }",
            "fn f() { if x |> match { A => a!(), #[cfg(b)] B => b!(), C => c!() } {} }",
            "fn f() { x |> match y { A => a!(), #[cfg(b)] B => b!(), C => c!() }; }",
            "fn f() { x |> match { y } { A => a!(), #[cfg(b)] B => b!(), C => c!() }; }",
            "fn f() { x |> match {} { A => a!(), #[cfg(b)] B => b!(), C => c!() }; }",
            "fn f() { if x |> match {} { a!(); #[cfg(b)] let _ = b!(); c!(); } }",
        ] {
            let nested = with alloc = alloc { super::scan(text) };
            assert_eq!(nested.end, super::NestedEnd::Whole, "{text}");
            let mut calls = nested.calls.iter().map(|call| (call.path.get(text), call.attrs.get(text)));
            assert_eq!(calls.next(), Some((Some("a"), Some(""))), "{text}");
            assert_eq!(calls.next(), Some((Some("b"), Some("#[cfg(b)]"))), "{text}");
            assert_eq!(calls.next(), Some((Some("c"), Some(""))), "{text}");
            assert!(calls.next().is_none(), "{text}");
        }
    }

    #[test]
    fn pipe_match_does_not_end_a_gated_condition_before_its_body() {
        let heap = blaze_own::testing::heap();
        for text in [
            "fn f() { #[cfg(no)] if x |> match {} {} { work!(); } }",
            "fn f() { #[cfg(no)] if x |> match {} { _ => f } { work!(); } }",
            "fn f() { #[cfg(no)] if x |> match { _ => true } { work!(); } }",
            "fn f() { #[cfg(no)] if x.match { _ => true } { work!(); } }",
        ] {
            let nested = with alloc = heap.alloc() { super::scan(text) };
            assert_eq!(nested.end, super::NestedEnd::Whole, "{text}");
            assert_eq!(nested.blocks.last().map(|b| b.attrs.of(text)), Some("#[cfg(no)]"), "{text}");
        }
    }

    /// hyper@1.13.1 `src/body/incoming.rs:167-190`: `#[cfg(..)] Kind::Chan { len, rx } => { ready!(...) }`
    /// followed by `#[cfg(..)] Kind::H2 { data_done, .. } => { ready!(...) }` without a comma.
    /// Closing the struct-pattern `{ ... }` BEFORE `=>` must NOT clear the arm's `#[cfg(..)]`
    /// attributes before the arm body `{ ... }` opens; closing the arm body AFTER `=>` MUST
    /// end the arm so the next arm's `#[cfg(..)]` is read cleanly.
    #[test]
    fn match_arm_struct_pattern_preserves_cfg_attrs_on_arm_body_and_call() -> Result<(), &'static str> {
        let text = r#"fn poll_frame(&mut self) {
            match &mut self.kind {
                Kind::Empty => (),
                #[cfg(feature = "http1")]
                Kind::Chan { content_length: len, rx } => {
                    if let Some(chunk) = ready!(rx.poll_next()) {
                        drop((len, chunk));
                    }
                }
                #[cfg(feature = "http2")]
                Kind::H2 { data_done } => {
                    match ready!(data_done) {
                        _ => (),
                    }
                }
                #[cfg(feature = "inline_expr")]
                Kind::Inline { a } => inline_ready!(a),
                Kind::Live => live_call!(),
            }
        }"#;
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let nested = with alloc = alloc { super::scan(text) };
        assert_eq!(nested.end, super::NestedEnd::Whole);

        let slice_of = |r: super::Range| {
            let s = usize::try_from(r.start).unwrap_or(usize::MAX);
            let e = usize::try_from(r.end).unwrap_or(usize::MAX);
            text.get(s..e).unwrap_or("")
        };
        let call_by_name = |name: &str| {
            nested
                .calls
                .iter()
                .copied()
                .find(|c| slice_of(c.path) == name)
        };

        // Both `ready!` calls live inside arm-body blocks carrying their arm's `#[cfg(..)]`.
        let mut ready_calls = nested
            .calls
            .iter()
            .copied()
            .filter(|c| slice_of(c.path) == "ready");
        let c0 = ready_calls.next().ok_or("first ready call")?;
        let c1 = ready_calls.next().ok_or("second ready call")?;
        assert!(ready_calls.next().is_none(), "expected exactly 2 `ready!` calls");
        let i0 = usize::try_from(c0.block).map_err(|_| "http1 block index overflow")?;
        let i1 = usize::try_from(c1.block).map_err(|_| "http2 block index overflow")?;
        let blk0 = nested.blocks.get(i0).ok_or("http1 block")?;
        let blk1 = nested.blocks.get(i1).ok_or("http2 block")?;
        assert_eq!(slice_of(blk0.attrs), "#[cfg(feature = \"http1\")]");
        assert_eq!(slice_of(blk1.attrs), "#[cfg(feature = \"http2\")]");

        // Expression-bodied arm after a struct pattern keeps `#[cfg(..)]` on the call itself.
        let inline_call = call_by_name("inline_ready").ok_or("inline_ready call")?;
        assert_eq!(slice_of(inline_call.attrs), "#[cfg(feature = \"inline_expr\")]");

        // Following un-gated arm must NOT inherit the previous arm's `#[cfg(..)]`.
        let live_call = call_by_name("live_call").ok_or("live_call call")?;
        assert_eq!(slice_of(live_call.attrs), "");
        Ok(())
    }

    #[test]
    fn with_block_scans_nested_items_and_preserves_struct_literal_with() -> Result<(), &'static str> {
        let text = r#"fn demo(alloc: Alloc) {
            let a = with alloc = alloc {
                const INNER_A: usize = 1;
                struct LocalS;
                INNER_A
            };
            let b = guard(with mut alloc = alloc {
                use core::mem::size_of;
                size_of::<usize>()
            }, alloc);
            let with = S {
                #[cfg(feature = "field_a")]
                a: field_call!(),
                b: plain_call!(),
            };
            let c = with {
                #[cfg(feature = "field_c")]
                a: with_lit_call!(),
                b: after_with_lit!(),
            };
        }"#;
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let nested = with alloc = alloc { super::scan(text) };
        assert_eq!(nested.end, super::NestedEnd::Whole);

        let slice_of = |r: super::Range| {
            let s = usize::try_from(r.start).unwrap_or(usize::MAX);
            let e = usize::try_from(r.end).unwrap_or(usize::MAX);
            text.get(s..e).unwrap_or("")
        };
        let items = &nested.items;
        let contains = |kind: super::NestedKind, name: &str| {
            items.iter().any(|it| it.kind == kind && slice_of(it.range).contains(name))
        };
        assert!(
            contains(super::NestedKind::Const, "INNER_A"),
            "const inside `with alloc = alloc {{ .. }}` must be scanned, got: {items:?}"
        );
        assert!(
            contains(super::NestedKind::Struct, "LocalS"),
            "struct inside `with alloc = alloc {{ .. }}` must be scanned, got: {items:?}"
        );
        assert!(
            contains(super::NestedKind::Use, "size_of"),
            "use inside `guard(with mut alloc = alloc {{ .. }}, alloc)` must be scanned, got: {items:?}"
        );

        let call_by_name = |name: &str| {
            nested.calls.iter().copied().find(|c| slice_of(c.path) == name)
        };
        // Both `let with = S { .. }` and `with { .. }` must remain comma-entry struct literals so
        // field `#[cfg(..)]` applies to its own field and does NOT bleed into the next field.
        let field_call = call_by_name("field_call").ok_or("field_call")?;
        assert_eq!(slice_of(field_call.attrs), "#[cfg(feature = \"field_a\")]");
        let plain_call = call_by_name("plain_call").ok_or("plain_call")?;
        assert_eq!(slice_of(plain_call.attrs), "");
        let with_lit_call = call_by_name("with_lit_call").ok_or("with_lit_call")?;
        assert_eq!(slice_of(with_lit_call.attrs), "#[cfg(feature = \"field_c\")]");
        let after_with_lit = call_by_name("after_with_lit").ok_or("after_with_lit")?;
        assert_eq!(slice_of(after_with_lit.attrs), "");
        Ok(())
    }

    #[test]
    fn bang_separators_can_assemble_calls_from_inert_input() {
        use super::{TextualEffect, call_input_may_emit_textual, textual_effect_rules_for};

        assert!(!call_input_may_emit_textual("emit, ()"));
        for rules in [
            "($($t:tt),*) => { $($t)!*; }",
            "($($t:tt),+) => { wrap!($($t) ! /* gap */ +); }",
            "($($t:tt),*) => { $crate::wrap!($($t)!*); }",
            "($($t:tt),*) => { fn f() { $($t)!*; } }",
        ] {
            assert_eq!(textual_effect_rules_for("wrap", rules, false).0, TextualEffect::Always);
        }
        assert!(super::slice_has_forbidden_rhs_tokens("($($t)!*)"));
        assert_eq!(
            textual_effect_rules_for("wrap", "() => { wrap!(!*ptr); }", false).0,
            TextualEffect::Never
        );
    }

    #[test]
    fn textual_calls_can_cross_substitution_boundaries() {
        use super::{
            TextualEffect, call_input_may_emit_textual, textual_effect_macro2, textual_effect_rules_for,
        };

        assert!(!call_input_may_emit_textual("!"));
        for rules in [
            "($bang:tt) => { emit $bang (); }",
            "($bang:tt) => { crate::emit /* gap */ $bang []; }",
            "($name:ident, $bang:tt, $args:tt) => { $name $bang $args; }",
            "($($bang:tt)?) => { emit $($bang)? {} }",
            "($($t:tt),*) => { $($t)* }",
            "($bang:tt) => { wrap!(emit $bang ()); }",
        ] {
            assert_eq!(textual_effect_rules_for("wrap", rules, false).0, TextualEffect::Always);
        }
        assert_eq!(textual_effect_macro2(Some("$bang:tt"), "$bang ()"), TextualEffect::Always);
        assert_eq!(textual_effect_macro2(Some("$($t:tt)*"), "$($t)*"), TextualEffect::IfInputMay);
        assert_eq!(textual_effect_macro2(Some("$n:ident"), "fn $n() {}"), TextualEffect::Never);
    }
}
