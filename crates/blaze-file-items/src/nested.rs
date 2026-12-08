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
//! at the `}` closing its first `{` outside brackets. Nothing inside an item is listed: its own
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

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_own::{AVec, Alloc};
use blaze_surface::Range;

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
    /// The text ended inside a bracket, or closed one it did not open: the parser's error to
    /// report; nothing of this scan is to be used.
    Unbalanced,
}

/// A body's blocks in the order their `{` is written, and the items and statement calls in
/// them in text order.
#[derive(Debug)]
pub struct Nested<'a> {
    pub blocks: AVec<'a, Block>,
    pub items: AVec<'a, NestedItem>,
    pub calls: AVec<'a, NestedCall>,
    /// Direct macro calls outside every `{ ... }` block (e.g., `type A = [u8; make_len!()];`,
    /// `struct T([u8; make_len!()]);`, `const C: usize = make_len!();`, or signature/header
    /// calls). Not inside attributes (`#[...]` / `#![...]`).
    pub head_calls: AVec<'a, NestedCall>,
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
        !self.calls.is_empty() || !self.head_calls.is_empty() || self.items.iter().any(NestedItem::writes)
    }
}

impl NestedKind {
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
            NestedKind::Impl | NestedKind::Struct | NestedKind::Enum | NestedKind::Union | NestedKind::TypeAlias | NestedKind::Trait | NestedKind::Mod | NestedKind::ExternCrate
        )
    }
}

/// An open bracket of the body.
#[derive(Clone, Copy)]
enum Open {
    /// A brace group: its entry in [`Nested::blocks`].
    Brace(u32),
    /// A paren or square group; `stmt`: an attribute's or a visibility's, after which the
    /// statement is still at its start.
    Other { stmt: bool },
    /// A macro call's arguments.
    Call,
}

/// The item being skipped: nothing inside it is read.
#[derive(Clone, Copy)]
struct Skip {
    kind: NestedKind,
    start: u32,
    block: u32,
    /// Ends at the `}` of its first top-level `{` (else only at a `;`).
    body: bool,
    depth: u32,
    in_body: bool,
    /// The offset after the `}` that closed its first top-level `{`: the item ends there
    /// unless the next token says the group was a const argument (`Tr<{ N }>`).
    closed: Option<u32>,
}

/// The keywords read so far of a statement that may be an item.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Lead {
    None,
    /// `unsafe`, `default`, `async`, `auto`, `safe`: an item only if an item keyword follows.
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
    !matches!(kind, NestedKind::Use | NestedKind::ExternCrate | NestedKind::Const | NestedKind::Static | NestedKind::TypeAlias)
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
    match word {
        "unsafe" | "default" | "async" | "auto" | "safe" => Lead::Qualifier,
        "extern" => Lead::Extern,
        "const" => Lead::Const,
        "static" => Lead::Static,
        "union" => Lead::Union,
        "macro_rules" => Lead::MacroRules,
        _ => Lead::None,
    }
}

/// A keyword an expression's `!` may follow (`if !(a)`): never a macro's name.
pub(crate) fn not_a_macro(word: &str) -> bool {
    matches!(word, "if" | "while" | "match" | "return" | "in" | "break" | "yield" | "else" | "move" | "mut" | "ref")
}

/// Whether `rest`, the text right after a `$`, is the word `crate` (a `$crate` path's first
/// segment: [`scan`] lists a statement call whose path starts with it).
fn dollar_crate(rest: &str) -> bool {
    rest.strip_prefix("crate").is_some_and(|after| !after.starts_with(|c: char| c.is_alphanumeric() || c == '_'))
}

fn offset(at: usize) -> u32 {
    u32::try_from(at).expect("an item's text is counted in u32")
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
pub fn for_each_cfg_attr(text: &str, range: Range, alloc: Alloc<'_>, mut f: impl FnMut(CfgEmit<'_>)) {
    /// Classifies an attribute body (`cfg(...)` or `cfg_attr(...)`), requiring the builtin
    /// attribute name to be strictly unqualified (no `::` path prefix — tool-qualified paths like
    /// `#[xtool::cfg(any())]` or `#[xtool::cfg_attr(all(), cfg(any()))]` are inert tool
    /// attributes, not builtin cfg gates), returning `(is_cfg, is_cfg_attr, parens_inner_range)`
    /// when the attribute has a balanced `(...)` argument list.
    fn classify_attr_body(slice: &str) -> (bool, bool, Option<(usize, usize)>) {
        let mut at = 0usize;
        let mut is_cfg = false;
        let mut is_cfg_attr = false;
        let mut in_path = true;
        let mut open_inner: Option<usize> = None;
        let mut depth = 0u32;
        for tok in tokenize(slice, FrontmatterAllowed::No, Cpu::BASELINE) {
            let t_start = at;
            let Ok(len) = usize::try_from(tok.len) else {
                return (false, false, None);
            };
            at += len;
            let kind = tok.kind;
            if matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
                continue;
            }
            if in_path {
                match kind {
                    TokenKind::Ident | TokenKind::RawIdent if !is_cfg && !is_cfg_attr => {
                        let w = slice.get(t_start..at).map(|s| s.strip_prefix("r#").unwrap_or(s));
                        is_cfg = w == Some("cfg");
                        is_cfg_attr = w == Some("cfg_attr");
                        if !is_cfg && !is_cfg_attr {
                            return (false, false, None);
                        }
                    }
                    TokenKind::OpenParen if is_cfg || is_cfg_attr => {
                        in_path = false;
                        open_inner = Some(at);
                        depth = 1;
                    }
                    _ => return (false, false, None),
                }
            } else {
                match kind {
                    TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                        depth = depth.saturating_add(1);
                    }
                    TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                        depth -= 1;
                        if depth == 0 {
                            return if kind == TokenKind::CloseParen {
                                (is_cfg, is_cfg_attr, open_inner.map(|s| (s, t_start)))
                            } else {
                                (false, false, None)
                            };
                        }
                    }
                    _ => {}
                }
            }
        }
        (false, false, None)
    }

    /// Returns the trimmed byte range (relative to `slice`) of the next non-empty top-level
    /// comma-separated argument starting at `*cursor`, advancing `*cursor` past its comma.
    fn next_top_arg(slice: &str, cursor: &mut usize) -> Option<(usize, usize)> {
        while *cursor < slice.len() {
            let rest = slice.get(*cursor..)?;
            let mut depth = 0u32;
            let mut at = 0usize;
            let mut arg_end = rest.len();
            let mut next_cur = slice.len();
            let mut balanced = true;
            for tok in tokenize(rest, FrontmatterAllowed::No, Cpu::BASELINE) {
                let t_start = at;
                let Ok(len) = usize::try_from(tok.len) else {
                    *cursor = slice.len();
                    return None;
                };
                at += len;
                match tok.kind {
                    TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                        depth = depth.saturating_add(1);
                    }
                    TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                        if depth == 0 {
                            balanced = false;
                            break;
                        }
                        depth -= 1;
                    }
                    TokenKind::Comma if depth == 0 => {
                        arg_end = t_start;
                        next_cur = *cursor + at;
                        break;
                    }
                    _ => {}
                }
            }
            let start_base = *cursor;
            *cursor = next_cur;
            if !balanced || depth != 0 {
                *cursor = slice.len();
                return None;
            }
            let part = rest.get(..arg_end)?;
            let lead = part.len() - part.trim_start().len();
            let trimmed = part.trim();
            if !trimmed.is_empty() {
                return Some((start_base + lead, start_base + lead + trimmed.len()));
            }
        }
        None
    }

    /// Iteratively walks nested `cfg_attr(pred, payload...)` arguments to arbitrary depth
    /// (bounded naturally by shrinking slice length), emitting `#[cfg_attr(p0, ..., cfg(...))]`
    /// for each gating `cfg` leaf.
    fn walk_cfg_attr<'t>(
        base: usize,
        inner: &'t str,
        preds: &mut AVec<'_, Range>,
        frames: &mut AVec<'_, (usize, &'t str, usize, bool)>,
        f: &mut impl FnMut(CfgEmit<'_>),
    ) {
        preds.clear();
        frames.clear();
        frames.push((base, inner, 0, false));
        while let Some(frame) = frames.last_mut() {
            let Some((s, e)) = next_top_arg(frame.1, &mut frame.2) else {
                let had_pred = frame.3;
                frames.pop();
                if had_pred {
                    preds.pop();
                }
                continue;
            };
            let abs_start = frame.0 + s;
            let abs_end = frame.0 + e;
            let (Ok(abs_s), Ok(abs_e)) = (u32::try_from(abs_start), u32::try_from(abs_end)) else {
                continue;
            };
            if !frame.3 {
                frame.3 = true;
                preds.push(Range { start: abs_s, end: abs_e });
                continue;
            }
            let Some(item) = frame.1.get(s..e) else { continue };
            let (is_cfg, is_cfg_attr, parens) = classify_attr_body(item);
            if is_cfg
                && let Some((ps, pe)) = parens
                && let (Ok(ps_u32), Ok(pe_u32)) = (u32::try_from(abs_start + ps), u32::try_from(abs_start + pe))
            {
                f(CfgEmit::Lit("#["));
                for &p in preds.iter() {
                    f(CfgEmit::Lit("cfg_attr("));
                    f(CfgEmit::Src(p));
                    f(CfgEmit::Lit(", "));
                }
                f(CfgEmit::Lit("cfg("));
                f(CfgEmit::Src(Range { start: ps_u32, end: pe_u32 }));
                f(CfgEmit::Lit(")"));
                for _ in preds.iter() {
                    f(CfgEmit::Lit(")"));
                }
                f(CfgEmit::Lit("]\n"));
            } else if is_cfg_attr
                && let Some((ps, pe)) = parens
                && let Some(nested_inner) = item.get(ps..pe)
            {
                frames.push((abs_start + ps, nested_inner, 0, false));
            }
        }
    }

    if range.end <= range.start {
        return;
    }
    let (Ok(r_start), Ok(r_end)) = (usize::try_from(range.start), usize::try_from(range.end)) else {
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
    let mut preds: AVec<'_, Range> = AVec::new_in(alloc);
    let mut frames: AVec<'_, (usize, &str, usize, bool)> = AVec::new_in(alloc);
    for tok in tokenize(slice, FrontmatterAllowed::No, Cpu::BASELINE) {
        let t_start = at;
        let Ok(len) = usize::try_from(tok.len) else {
            return;
        };
        at += len;
        let kind = tok.kind;
        if matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        let open = matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace);
        let close = matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace);
        state = match state {
            State::Idle => {
                if kind == TokenKind::Pound {
                    State::Pound { start: t_start }
                } else {
                    State::Idle
                }
            }
            State::Pound { start } => match kind {
                TokenKind::OpenBracket => State::Attr { start, body_start: at, depth: 1 },
                TokenKind::Bang => State::SkipInner { depth: 0 },
                TokenKind::Pound => State::Pound { start: t_start },
                _ => State::Idle,
            },
            State::SkipInner { depth } => {
                if depth == 0 {
                    if kind == TokenKind::OpenBracket { State::SkipInner { depth: 1 } } else { State::Idle }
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
                        if kind == TokenKind::CloseBracket
                            && let Some(body) = slice.get(body_start..t_start)
                        {
                            let (is_cfg, is_cfg_attr, parens) = classify_attr_body(body);
                            if is_cfg
                                && let Some((ps, pe)) = parens
                                && let (Ok(s), Ok(e)) = (u32::try_from(r_start + body_start + ps), u32::try_from(r_start + body_start + pe))
                            {
                                f(CfgEmit::Lit("#[cfg("));
                                f(CfgEmit::Src(Range { start: s, end: e }));
                                f(CfgEmit::Lit(")]\n"));
                            } else if is_cfg_attr
                                && let Some((ps, pe)) = parens
                                && let Some(inner) = body.get(ps..pe)
                            {
                                walk_cfg_attr(r_start + body_start + ps, inner, &mut preds, &mut frames, &mut f);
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
        if matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        if attr_depth > 0 {
            match kind {
                TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                    let Some(next) = attr_depth.checked_add(1) else {
                        return true;
                    };
                    attr_depth = next;
                }
                TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                    attr_depth -= 1;
                }
                _ => {}
            }
            continue;
        }
        let was_pound = core::mem::take(&mut after_pound);
        let was_ident = core::mem::take(&mut after_ident);
        let was_bang = core::mem::take(&mut after_bang);
        match kind {
            TokenKind::Pound => {
                after_pound = true;
            }
            TokenKind::Bang if was_pound => {
                after_pound = true;
            }
            TokenKind::OpenBracket if was_pound => {
                attr_depth = 1;
            }
            TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace if was_bang => {
                return true;
            }
            TokenKind::Bang if was_ident => {
                after_bang = true;
            }
            TokenKind::Ident => {
                after_ident = text.get(start..at).is_some_and(|w| !not_a_macro(w));
            }
            TokenKind::RawIdent => {
                after_ident = true;
            }
            _ => {}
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
        match tok.kind {
            TokenKind::OpenBrace => {
                if depth == 0 {
                    start = at + len;
                }
                depth = depth.saturating_add(1);
            }
            TokenKind::CloseBrace if depth > 0 => {
                depth -= 1;
                if depth == 0 && text.get(start..at).is_some_and(may_write_block) {
                    return true;
                }
            }
            _ => {}
        }
        at += len;
    }
    depth > 0 && text.get(start..).is_some_and(may_write_block)
}

/// Byte offsets `(open, close)` of the first `{ ... }` group at depth 0 outside `(...)`,
/// `[...]`, and `<...>` (ignoring `->` and `=>`), i.e. the container body of a `trait`,
/// `struct`, `enum`, or `union`. `None` for tuple/unit structs, trait aliases, and bodyless items.
fn outer_brace_span(text: &str) -> Option<(usize, usize)> {
    if !text.contains('{') {
        return None;
    }
    let mut at = 0usize;
    let mut brace = 0u32;
    let mut group = 0u32;
    let mut angle = 0u32;
    let mut prev_arrow = false;
    let mut prev_const = false;
    let mut open: Option<usize> = None;
    for tok in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let Ok(len) = usize::try_from(tok.len) else {
            return None;
        };
        let kind = tok.kind;
        if let Some(open_pos) = open {
            match kind {
                TokenKind::OpenBrace => brace = brace.saturating_add(1),
                TokenKind::CloseBrace => {
                    brace = brace.saturating_sub(1);
                    if brace == 0 {
                        return Some((open_pos, at));
                    }
                }
                _ => {}
            }
            at += len;
            continue;
        }
        match kind {
            TokenKind::OpenParen | TokenKind::OpenBracket => group = group.saturating_add(1),
            TokenKind::CloseParen | TokenKind::CloseBracket => group = group.saturating_sub(1),
            TokenKind::OpenBrace => {
                if brace == 0 && group == 0 && angle == 0 && !prev_const {
                    open = Some(at);
                    brace = 1;
                } else {
                    brace = brace.saturating_add(1);
                }
            }
            TokenKind::CloseBrace => brace = brace.saturating_sub(1),
            TokenKind::Lt if brace == 0 && group == 0 => angle = angle.saturating_add(1),
            TokenKind::Gt if brace == 0 && group == 0 && !prev_arrow => angle = angle.saturating_sub(1),
            _ => {}
        }
        if !matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            prev_arrow = matches!(kind, TokenKind::Minus | TokenKind::Eq);
            prev_const = kind == TokenKind::Ident && text.get(at..at + len) == Some("const");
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
        "cfg" | "column" | "concat" | "env" | "file" | "format_args" | "line" | "matches" | "module_path" | "option_env" | "stringify" => 0,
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
fn std_expr_call_shape(text: &str, call: NestedCall) -> Option<([StdCallRec; MAX_STD_ARG_CALLS], usize)> {
    let path_start = usize::try_from(call.path.start).ok()?;
    let path_end = usize::try_from(call.path.end).ok()?;
    let range_start = usize::try_from(call.range.start).ok()?;
    let range_end = usize::try_from(call.range.end).ok()?;
    if range_start > path_start || path_end > range_end {
        return None;
    }
    let path = text.get(path_start..path_end)?;
    let macro_idx = STD_EXPR_MACROS.binary_search(&path).ok().and_then(|idx| u8::try_from(idx).ok())?;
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

    let mut stack = [ArgFrame::Other { close: TokenKind::CloseParen, is_brace: false }; MAX_STD_ARG_BRACKETS];
    let mut sp = 0usize;
    let mut calls = [StdCallRec { macro_idx: 0, delim: 0, arg_count: 0, in_arg: false, has_semi: false, arg_brace_depth: 0 }; MAX_STD_ARG_CALLS];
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
        if matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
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
            let (delim, close) = match kind {
                TokenKind::OpenParen => (b'(', TokenKind::CloseParen),
                TokenKind::OpenBracket => (b'[', TokenKind::CloseBracket),
                TokenKind::OpenBrace => (b'{', TokenKind::CloseBrace),
                _ => return None,
            };
            calls[0] = StdCallRec { macro_idx, delim, arg_count: 0, in_arg: false, has_semi: false, arg_brace_depth: 0 };
            call_count = 1;
            stack[0] = ArgFrame::Call { call_idx: 0, close };
            sp = 1;
            stage = 2;
            continue;
        }
        if stage == 3 {
            return None;
        }

        if let Some(ArgFrame::Call { call_idx, close }) = sp.checked_sub(1).and_then(|top| stack.get(top)).copied()
            && kind != close
            && let Some(rec) = calls.get_mut(usize::from(call_idx))
        {
            match kind {
                TokenKind::Comma => rec.in_arg = false,
                TokenKind::Semi => {
                    rec.has_semi = true;
                    rec.in_arg = false;
                }
                _ => {
                    if !rec.in_arg {
                        rec.arg_count = rec.arg_count.checked_add(1)?;
                        rec.in_arg = true;
                    }
                }
            }
        }

        let open_delim = match kind {
            TokenKind::OpenParen => Some((b'(', TokenKind::CloseParen)),
            TokenKind::OpenBracket => Some((b'[', TokenKind::CloseBracket)),
            TokenKind::OpenBrace => Some((b'{', TokenKind::CloseBrace)),
            _ => None,
        };
        if let Some((delim, close)) = open_delim {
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

        prev = match kind {
            TokenKind::Colon => match prev {
                ArgPrev::Colon => ArgPrev::DoubleColon,
                _ => ArgPrev::Colon,
            },
            TokenKind::Bang => match prev {
                ArgPrev::Ident { std_idx, not_macro: false } => ArgPrev::Bang { std_idx },
                ArgPrev::RawOrGroup | ArgPrev::Dollar => ArgPrev::Bang { std_idx: None },
                _ => ArgPrev::Other,
            },
            TokenKind::Dollar => ArgPrev::Dollar,
            TokenKind::RawIdent => ArgPrev::RawOrGroup,
            _ => ArgPrev::Other,
        };
    }

    if stage != 3 || sp != 0 {
        return None;
    }
    Some((calls, call_count))
}

/// Feeds every gating `#[cfg]` / `#[cfg_attr]` piece emitted by [`for_each_cfg_attr`] for `range`
/// into `feed`, returning whether anything was emitted.
fn feed_cfg_attrs(text: &str, range: Range, alloc: Alloc<'_>, feed: &mut impl FnMut(&[u8])) -> bool {
    let mut emitted = false;
    for_each_cfg_attr(text, range, alloc, |piece| {
        emitted = true;
        match piece {
            CfgEmit::Lit(s) => {
                feed(&[1]);
                feed(s.as_bytes());
            }
            CfgEmit::Src(r) => {
                if let (Ok(s), Ok(e)) = (usize::try_from(r.start), usize::try_from(r.end))
                    && let Some(part) = text.get(s..e)
                {
                    feed(&[2]);
                    feed(part.as_bytes());
                }
            }
        }
    });
    emitted
}

/// Feeds a terminated `#[cfg]` / `#[cfg_attr]` slot into `feed`.
fn feed_cfg_slot(text: &str, range: Range, alloc: Alloc<'_>, feed: &mut impl FnMut(&[u8])) {
    let _ = feed_cfg_attrs(text, range, alloc, feed);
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
pub(crate) fn digest_body_blocks(text: &str, alloc: Alloc<'_>, feed: &mut impl FnMut(&[u8])) -> bool {
    let nested = scan(text, alloc);
    if nested.end != NestedEnd::Whole {
        return true;
    }

    let blocks_len = nested.blocks.len();
    let mut written: AVec<'_, bool> = AVec::new_in(alloc);
    written.resize(blocks_len, false);
    let mut mark_block = |start: u32| {
        let mut at = Some(start);
        for _ in 0..blocks_len {
            let Some(b) = at else { break };
            let Some(slot) = written.get_mut(b as usize) else { break };
            if core::mem::replace(slot, true) {
                break;
            }
            at = nested.blocks.get(b as usize).and_then(|blk| blk.parent);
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

    let is_written = |b: u32| written.get(b as usize).copied().unwrap_or(false);
    let any_written = written.iter().any(|&w| w);
    if !any_written && nested.items.is_empty() && nested.calls.is_empty() && nested.head_calls.is_empty() {
        feed(&[0]);
        return false;
    }

    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    enum DigestEvent {
        Close,
        Open(u32),
        Item(u32),
        Call(u32),
    }

    let mut events: AVec<'_, (u32, DigestEvent)> = AVec::new_in(alloc);
    for (b, block) in nested.blocks.iter().enumerate() {
        if let Ok(b_u32) = u32::try_from(b)
            && is_written(b_u32)
        {
            events.push((block.open, DigestEvent::Open(b_u32)));
            events.push((block.close, DigestEvent::Close));
        }
    }
    for (i, item) in nested.items.iter().enumerate() {
        if let Ok(i_u32) = u32::try_from(i)
            && is_written(item.block)
        {
            events.push((item.range.start, DigestEvent::Item(i_u32)));
        }
    }
    for (i, call) in nested.calls.iter().enumerate() {
        if let Ok(i_u32) = u32::try_from(i)
            && is_written(call.block)
        {
            events.push((call.range.start, DigestEvent::Call(i_u32)));
        }
    }
    events.sort_unstable();

    let slice_of = |r: Range| -> &str {
        usize::try_from(r.start)
            .ok()
            .zip(usize::try_from(r.end).ok())
            .and_then(|(s, e)| text.get(s..e))
            .unwrap_or("")
    };

    // Tag `2`: body-elided structural surface digest (written blocks, items, calls, head calls,
    // and unwritten-block items, without raw byte offsets).
    feed(&[2]);
    feed(&u32::try_from(events.len()).unwrap_or(u32::MAX).to_le_bytes());
    for &(_, event) in events.iter() {
        match event {
            DigestEvent::Open(b) => {
                feed(&[1]);
                if let Some(block) = nested.blocks.get(b as usize) {
                    feed_cfg_slot(text, block.attrs, alloc, feed);
                    feed_cfg_slot(text, block.elem_attrs, alloc, feed);
                }
            }
            DigestEvent::Close => {
                feed(&[2]);
            }
            DigestEvent::Item(i) => {
                if let Some(item) = nested.items.get(i as usize) {
                    feed(&[3, item.kind as u8, u8::from(item.body_writes), u8::from(item.surface)]);
                    feed(slice_of(item.range).as_bytes());
                }
            }
            DigestEvent::Call(i) => {
                if let Some(&call) = nested.calls.get(i as usize) {
                    if let Some((recs, count)) = std_expr_call_shape(text, call) {
                        feed(&[4]);
                        feed_cfg_slot(text, call.attrs, alloc, feed);
                        feed_cfg_slot(text, call.elem_attrs, alloc, feed);
                        feed_cfg_slot(text, Range { start: call.range.start, end: call.path.start }, alloc, feed);
                        feed(&[u8::try_from(count).unwrap_or(u8::MAX)]);
                        for rec in recs.get(..count).unwrap_or(&[]).iter() {
                            let name = STD_EXPR_MACROS.get(usize::from(rec.macro_idx)).copied().unwrap_or("");
                            let bucket = std_expr_arg_bucket(name, rec.arg_count, rec.has_semi);
                            feed(&[rec.macro_idx, rec.delim]);
                            feed(&bucket.to_le_bytes());
                            feed(&rec.arg_brace_depth.to_le_bytes());
                        }
                    } else {
                        feed(&[5]);
                        feed_cfg_slot(text, call.attrs, alloc, feed);
                        feed_cfg_slot(text, call.elem_attrs, alloc, feed);
                        feed(slice_of(call.range).as_bytes());
                    }
                }
            }
        }
    }

    // Tag `6`: direct unbraced macro calls in heads / const / static expressions (always verbatim).
    feed(&[6]);
    feed(&u32::try_from(nested.head_calls.len()).unwrap_or(u32::MAX).to_le_bytes());
    for &call in nested.head_calls.iter() {
        feed_cfg_slot(text, call.attrs, alloc, feed);
        feed_cfg_slot(text, call.elem_attrs, alloc, feed);
        feed(slice_of(call.range).as_bytes());
    }

    // Tag `7`: local items in unwritten blocks (`fn`, `const`, `static`, `use`, `macro_rules!`,
    // `macro`, `extern`) plus any enclosing ancestor `#[cfg]` gates.
    let unwritten_count = nested.items.iter().filter(|i| !is_written(i.block)).count();
    feed(&[7]);
    feed(&u32::try_from(unwritten_count).unwrap_or(u32::MAX).to_le_bytes());
    for item in nested.items.iter().filter(|i| !is_written(i.block)) {
        feed(&[item.kind as u8, u8::from(item.body_writes), u8::from(item.surface)]);
        let mut cur = Some(item.block);
        for _ in 0..blocks_len {
            let Some(b) = cur else { break };
            let Some(blk) = nested.blocks.get(b as usize) else { break };
            if feed_cfg_attrs(text, blk.attrs, alloc, feed) {
                feed(&[3]);
            }
            if feed_cfg_attrs(text, blk.elem_attrs, alloc, feed) {
                feed(&[4]);
            }
            cur = blk.parent;
        }
        feed(&[0]);
        feed(slice_of(item.range).as_bytes());
    }
    false
}

/// The words that begin an item (the Reference, "Items"), as a token of a text: an item a
/// macro writes into a block, or that its caller hands in, begins with one of them.
pub(crate) const ITEM_WORDS: [&str; 14] =
    ["mod", "type", "fn", "struct", "enum", "union", "impl", "use", "const", "static", "trait", "macro_rules", "macro", "extern"];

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
    let mut depth: u32 = 0;
    let mut at = 0usize;
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = usize::try_from(token.len).unwrap_or(0);
        at = at.saturating_add(len);
        match token.kind {
            TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                depth = depth.saturating_add(1);
            }
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                depth = depth.saturating_sub(1);
            }
            TokenKind::Comma if depth == 0 => {
                return text.get(at..);
            }
            _ => {}
        }
    }
    if depth != 0 {
        Some(text)
    } else {
        None
    }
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
    AttrPath { first: (usize, usize), segments: u32 },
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
        MacroEffect { emits_surface: self.emits_surface || other.emits_surface, binds_at_top: self.binds_at_top || other.binds_at_top }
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
pub fn effect_through<'t>(text: &'t str, callee: &mut dyn FnMut(&[&'t str]) -> MacroEffect) -> MacroEffect {
    let mut effect = MacroEffect::NONE;
    let mut segments: [&'t str; MAX_PATH_SEGMENTS] = [""; MAX_PATH_SEGMENTS];
    let mut state = Through::Idle;
    let mut at = 0usize;
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        if effect == MacroEffect::ANY {
            return effect;
        }
        let start = at;
        at += token.len as usize;
        let kind = token.kind;
        if matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        let open = matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace);
        let word = matches!(kind, TokenKind::Ident | TokenKind::RawIdent);
        state = match (state, kind) {
            (Through::Pound, TokenKind::OpenBracket) => Through::AttrOpen,
            // `#!` (an inner attribute) or a `#` not starting an attribute: not read, so taken
            // to emit (rule 3).
            (Through::Pound, _) => {
                effect.emits_surface = true;
                Through::Idle
            }
            (Through::AttrOpen, _) if word => Through::AttrPath { first: (start, at), segments: 1 },
            // `#[$m]`: the caller's attribute.
            (Through::AttrOpen, _) => {
                effect.emits_surface = true;
                Through::Idle
            }
            (Through::AttrPath { first, segments }, TokenKind::Colon) => Through::AttrPath { first, segments },
            (Through::AttrPath { first, segments }, _) if word => Through::AttrPath { first, segments: segments + 1 },
            (Through::AttrPath { first, segments }, _) => {
                if !inert_attr(&text[first.0..first.1], segments) {
                    effect.emits_surface = true;
                }
                Through::Idle
            }
            (now, _) if word => {
                let w = &text[start..at];
                effect.emits_surface |= SURFACE_WORDS.contains(&w);
                effect.binds_at_top |= BINDING_WORDS.contains(&w);
                match now {
                    Through::Dollar if w == "crate" => Through::Path(0),
                    Through::Sep(n) if n < MAX_PATH_SEGMENTS => {
                        segments[n] = w;
                        Through::Path(n + 1)
                    }
                    Through::Sep(_) => return MacroEffect::ANY,
                    _ if not_a_macro(w) => Through::Idle,
                    _ => Through::Word,
                }
            }
            (Through::Path(n), TokenKind::Colon) => Through::Colon(n),
            (Through::Colon(n), TokenKind::Colon) => Through::Sep(n),
            (Through::Word | Through::Path(0), TokenKind::Bang) => Through::Bang,
            (Through::Path(n), TokenKind::Bang) => Through::PathBang(n),
            (Through::Bang, _) if open || kind == TokenKind::Dollar => return MacroEffect::ANY,
            (Through::PathBang(n), _) if open || kind == TokenKind::Dollar => {
                effect = effect.or(callee(&segments[..n]));
                if kind == TokenKind::Dollar { Through::Dollar } else { Through::Idle }
            }
            // `$($m)+! { .. }` (evm2's `for_each_spec!`): a repetition's `)`, an optional `::`
            // separator and its operator end a macro's path as a word does (a superset: `(a) *
            // !(b)` reads as a call too).
            (_, TokenKind::CloseParen) => Through::Close,
            (Through::Close, TokenKind::Colon) => Through::CloseColon,
            (Through::CloseColon, TokenKind::Colon) => Through::CloseSep,
            (Through::Close | Through::CloseSep, TokenKind::Star | TokenKind::Plus | TokenKind::Question) => Through::Word,
            (_, TokenKind::Dollar) => Through::Dollar,
            (_, TokenKind::Pound) => Through::Pound,
            _ => Through::Idle,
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
    let mut segments: [&'t str; MAX_PATH_SEGMENTS] = [""; MAX_PATH_SEGMENTS];
    let mut state = Through::Idle;
    let mut at = 0usize;
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = at;
        at += token.len as usize;
        let kind = token.kind;
        if matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        let open = matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace);
        state = match (state, kind) {
            (now, TokenKind::Ident | TokenKind::RawIdent) => {
                let w = &text[start..at];
                if ITEM_WORDS.contains(&w) {
                    return true;
                }
                match now {
                    Through::Dollar if w == "crate" => Through::Path(0),
                    Through::Sep(n) if n < MAX_PATH_SEGMENTS => {
                        segments[n] = w;
                        Through::Path(n + 1)
                    }
                    Through::Sep(_) => return true,
                    _ if not_a_macro(w) => Through::Idle,
                    _ => Through::Word,
                }
            }
            (Through::Path(n), TokenKind::Colon) => Through::Colon(n),
            (Through::Colon(n), TokenKind::Colon) => Through::Sep(n),
            (Through::Word | Through::Path(0), TokenKind::Bang) => Through::Bang,
            (Through::Path(n), TokenKind::Bang) => Through::PathBang(n),
            // A call by a word, or `$m ! $args` (a transcriber calls a macro on a fragment that
            // holds its brackets): resolved at the call site, so it may write anything.
            (Through::Bang, _) if open || kind == TokenKind::Dollar => return true,
            (Through::PathBang(n), _) if open || kind == TokenKind::Dollar => {
                if callee(&segments[..n]) {
                    return true;
                }
                // `$crate::m! $args`: the `$` starts the fragment.
                if kind == TokenKind::Dollar { Through::Dollar } else { Through::Idle }
            }
            // `$($m)+! { .. }` (evm2's `for_each_spec!`, which calls the macro its caller names
            // by a repeated path): a repetition's `)`, an optional `::` separator and its
            // operator end a macro's path as a word does. A superset: `(a) * !(b)` reads as a
            // call too.
            (_, TokenKind::CloseParen) => Through::Close,
            (Through::Close, TokenKind::Colon) => Through::CloseColon,
            (Through::CloseColon, TokenKind::Colon) => Through::CloseSep,
            (Through::Close | Through::CloseSep, TokenKind::Star | TokenKind::Plus | TokenKind::Question) => Through::Word,
            (_, TokenKind::Dollar) => Through::Dollar,
            _ => Through::Idle,
        };
    }
    false
}

/// The blocks of `text` (one item's whole text) and the item statements in them.
pub fn scan<'a>(text: &str, alloc: Alloc<'a>) -> Nested<'a> {
    scan_at(text, 0, alloc)
}

/// [`scan`] of a text `depth` item bodies deep: then each `fn`, `const` and `static` found is
/// scanned in turn for [`NestedItem::body_writes`] (its own text is a body-like text too).
fn scan_at<'a>(text: &str, depth: u16, alloc: Alloc<'a>) -> Nested<'a> {
    struct Frame<'t, 'a> {
        text: &'t str,
        out: Nested<'a>,
        next: usize,
        depth: u16,
        writes_kind: bool,
        surface_kind: bool,
        own_surface: bool,
        braced: bool,
    }
    let mut root = scan_one(text, alloc);
    if root.end == NestedEnd::Unbalanced {
        root.surface_by_text = true;
        return root;
    }
    let mut stack: AVec<'a, Frame<'_, 'a>> = AVec::new_in(alloc);
    stack.push(Frame {
        text,
        out: root,
        next: 0,
        depth,
        writes_kind: false,
        surface_kind: false,
        own_surface: false,
        braced: false,
    });
    loop {
        let mut descend: Option<(&str, Nested<'a>, u16)> = None;
        if let Some(top) = stack.last_mut() {
            while let Some(item) = top.out.items.get_mut(top.next) {
                let Some(own) = top.text.get(item.range.start as usize..item.range.end as usize) else {
                    // Never: the scan's ranges are of `text`. Taken to be seen outside, never inside.
                    item.surface = true;
                    top.next += 1;
                    continue;
                };
                let writes_kind = matches!(item.kind, NestedKind::Fn | NestedKind::Const | NestedKind::Static);
                // The kinds whose own text may hold an item seen outside (a block `mod`'s, a trait's
                // default bodies, an array length's block); an `impl` and an extern block already are.
                let surface_kind = !matches!(
                    item.kind,
                    NestedKind::Impl | NestedKind::ExternBlock | NestedKind::MacroRules | NestedKind::Macro | NestedKind::Use | NestedKind::ExternCrate
                );
                let own_surface = matches!(item.kind, NestedKind::Impl | NestedKind::ExternBlock) || attrs_emit(own);
                // A body with no brace group and no direct macro call has no block (`const K: u8 = 1;`).
                let braced = own.contains('{') || has_macro_call(own);
                let deep = top.depth >= MAX_BODY_DEPTH;
                if braced && !deep && (writes_kind || (surface_kind && !own_surface)) {
                    let mut inner = scan_one(own, alloc);
                    if inner.end == NestedEnd::Unbalanced {
                        inner.surface_by_text = true;
                        if writes_kind {
                            item.body_writes = inner.writes();
                        }
                        item.surface = own_surface || (surface_kind && inner.surface_by_text);
                        top.next += 1;
                        continue;
                    }
                    top.writes_kind = writes_kind;
                    top.surface_kind = surface_kind;
                    top.own_surface = own_surface;
                    top.braced = braced;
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
            stack.push(Frame {
                text: own,
                out: inner,
                next: 0,
                depth: next_depth,
                writes_kind: false,
                surface_kind: false,
                own_surface: false,
                braced: false,
            });
            continue;
        }
        let Some(mut done) = stack.pop() else {
            return scan_one(text, alloc);
        };
        done.out.surface_by_text = done.out.items.iter().any(|i| i.surface);
        if let Some(parent) = stack.last_mut() {
            if let Some(item) = parent.out.items.get_mut(parent.next) {
                if parent.writes_kind && parent.braced {
                    item.body_writes = done.out.writes();
                }
                item.surface = parent.own_surface || (parent.surface_kind && parent.braced && done.out.surface_by_text);
            }
            parent.next += 1;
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
    let mut state = AttrAt::Between;
    let mut at = 0usize;
    for token in tokenize(item, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = at;
        at += token.len as usize;
        let kind = token.kind;
        if matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        let open = matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace);
        let close = matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace);
        let word = matches!(kind, TokenKind::Ident | TokenKind::RawIdent);
        state = match state {
            AttrAt::Between if kind == TokenKind::Pound => AttrAt::Pound,
            AttrAt::Between => return false,
            AttrAt::Pound if kind == TokenKind::OpenBracket => AttrAt::Open,
            AttrAt::Pound => return true,
            AttrAt::Open if word => AttrAt::Path { first: (start, at), segments: 1 },
            AttrAt::Open => return true,
            AttrAt::Path { first, segments } if kind == TokenKind::Colon => AttrAt::Path { first, segments },
            AttrAt::Path { first, segments } if word => AttrAt::Path { first, segments: segments + 1 },
            AttrAt::Path { first, segments } => {
                if !inert_attr(&item[first.0..first.1], segments) {
                    return true;
                }
                match kind {
                    TokenKind::CloseBracket => AttrAt::Between,
                    _ if open => AttrAt::Input(1),
                    // `#[doc = ".."]`: the input runs to the `]`.
                    _ => AttrAt::Input(0),
                }
            }
            AttrAt::Input(0) if kind == TokenKind::CloseBracket => AttrAt::Between,
            AttrAt::Input(d) if open => AttrAt::Input(d + 1),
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
    stmt_start.filter(|&s| attrs_end > s && text[s as usize..].starts_with('#')).map(|start| Range { start, end: attrs_end })
}

/// The call start (first outer attribute at a statement's start, or the path's start) and
/// path range (without outer attributes) of the macro call whose `!` was just read.
#[derive(Clone, Copy)]
struct CallHead {
    start: u32,
    path: Range,
}

/// Per-block scanner state indexed by [`Block`] id.
#[derive(Clone, Copy, Default)]
struct BlockState {
    /// Outer attributes of the statement/arm/field currently under way in this block.
    attrs: Option<Range>,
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
#[derive(Clone, Copy, Default)]
struct GroupHead {
    match_head: bool,
    ctrl_head: bool,
    in_if_let_pat: bool,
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

/// Keywords that cannot end a struct literal path (`Path { .. }`).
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

/// One text's scan, its items' own bodies not read ([`NestedItem::body_writes`] all `false`).
fn scan_one<'a>(text: &str, alloc: Alloc<'a>) -> Nested<'a> {
    let mut out = Nested {
        blocks: AVec::new_in(alloc),
        items: AVec::new_in(alloc),
        calls: AVec::new_in(alloc),
        head_calls: AVec::new_in(alloc),
        end: NestedEnd::Whole,
        surface_by_text: false,
    };
    let mut stack: AVec<'a, Open> = AVec::new_in(alloc);
    let mut heads: AVec<'a, GroupHead> = AVec::new_in(alloc);
    // How many of the open brackets are a macro call's arguments.
    let mut in_call = 0u32;
    let mut skip: Option<Skip> = None;
    // At a statement's start (only ever directly in a brace group).
    let mut fresh = false;
    // Where the statement started, when attributes or a visibility came first.
    let mut stmt_start: Option<u32> = None;
    // Per block, by id: outer attributes and comma-entry state.
    let mut blocks_state: AVec<'a, BlockState> = AVec::new_in(alloc);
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
    // What the last tokens were, for `#[`, `#![`, `pub(`, `name!(`, `=>`, `->`, `.`, `match`,
    // struct literal heads and closure starts.
    let mut after_pound = false;
    let mut after_pub = false;
    let mut after_ident = false;
    let mut after_bang_of: Option<Option<CallHead>> = None;
    // After the first `:` of a `::` (1) or its second (2): a word after the second goes on
    // the path, a single `:` (`let x: T`) ends it.
    let mut sep = 0u8;
    // After a `$`: the word after it is no path's first (`$crate`'s `crate`, `$crater`'s).
    let mut after_dollar = false;
    let mut after_dot = false;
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
    let mut at = 0usize;
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = at;
        at += token.len as usize;
        let kind = token.kind;
        if matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        let is_open = matches!(kind, TokenKind::OpenBrace | TokenKind::OpenParen | TokenKind::OpenBracket);
        let is_close = matches!(kind, TokenKind::CloseBrace | TokenKind::CloseParen | TokenKind::CloseBracket);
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
                    continue;
                }
                let done = *s;
                skip = None;
                out.items.push(NestedItem { block: done.block, kind: done.kind, range: Range { start: done.start, end }, body_writes: false, surface: false });
                fresh = true;
                // This token starts the next statement (or closes the block): read below.
            } else if is_open {
                s.in_body |= s.body && s.depth == 0 && kind == TokenKind::OpenBrace;
                s.depth += 1;
                continue;
            } else if is_close && s.depth > 0 {
                s.depth -= 1;
                if s.depth == 0 && s.in_body && kind == TokenKind::CloseBrace {
                    s.closed = Some(offset(at));
                }
                continue;
            } else if is_close {
                // Its block closes before it ends: not an item the parser accepts; dropped,
                // and the closer is read as the block's.
                skip = None;
            } else {
                if kind == TokenKind::Semi && s.depth == 0 {
                    let done = *s;
                    skip = None;
                    out.items.push(NestedItem { block: done.block, kind: done.kind, range: Range { start: done.start, end: offset(at) }, body_writes: false, surface: false });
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
                            if let Some(c) = out.head_calls.get_mut(call) {
                                c.range.end = offset(at);
                            }
                        } else if let Some(c) = out.calls.get_mut(call) {
                            c.range.end = offset(at);
                        }
                    }
                    fresh = kind == TokenKind::CloseBrace && matches!(stack.last(), Some(Open::Brace(_)));
                }
            }
            continue;
        }
        let was_pound = core::mem::take(&mut after_pound);
        let was_pub = core::mem::take(&mut after_pub);
        let was_ident = core::mem::take(&mut after_ident);
        let bang_of = after_bang_of.take();
        let was_sep = core::mem::take(&mut sep);
        let was_dollar = core::mem::take(&mut after_dollar);
        let was_dot = core::mem::take(&mut after_dot);
        let was_eq = core::mem::take(&mut after_eq);
        let was_minus = core::mem::take(&mut after_minus);
        let was_match_kw = core::mem::take(&mut after_match_kw);
        let was_struct_head = core::mem::take(&mut after_struct_head);
        let was_can_start_closure = core::mem::take(&mut can_start_closure);
        let block = match stack.last() {
            Some(Open::Brace(b)) => Some(*b),
            _ => None,
        };
        // The innermost block around, through paren and square groups (`f(m!())`).
        let enclosing = block.or_else(|| stack.iter().rev().find_map(|o| if let Open::Brace(b) = o { Some(*b) } else { None }));
        // The innermost outer attribute range from a paren/bracket group above `enclosing` (or
        // from top-level generic parameters `<#[cfg(..)] ...>` when `enclosing.is_none()`).
        let active_head_attrs = || -> Option<Range> {
            for (o, h) in stack.iter().zip(heads.iter()).rev() {
                if matches!(o, Open::Brace(_)) {
                    break;
                }
                if h.elem_attrs.is_some() {
                    return h.elem_attrs;
                }
            }
            if enclosing.is_none() { top_elem_attrs } else { None }
        };
        if is_open {
            // The Reference, "Attributes": an attribute's input is any "delimited token
            // tree" (`#[allow(a, b)]`, `#[doc(hidden)]`, `#[cfg_attr(x, derive(Y))]`,
            // `#[doc = concat!("a", "b")]`). Every group inside an attribute's brackets is
            // the attribute's: it opens no block, is no call, and leaves the statement at its
            // start, so the item written after the attribute is still found.
            let in_attr = matches!(stack.last(), Some(Open::Other { stmt: true }));
            let open = match (kind, bang_of) {
                _ if in_attr => Open::Other { stmt: true },
                // `name!(..)`, `name![..]`, `name!{..}`: the arguments are not read. A call in
                // a block is listed under the innermost one, at a statement's start or in an
                // expression (the Reference, "Statements", "Item declarations": an item a
                // block expression declares is scoped to that block, wherever the block stands:
                // `let read = tokio::select! { .. }` writes `{ mod __tokio_select_util { .. }
                // .. }`, reth's `with_adapter!` writes `{ type $A = ..; $body }`).
                (_, Some(head)) => {
                    if let Some(head) = head {
                        let head_attrs = active_head_attrs();
                        if let Some(block) = enclosing {
                            open_call = Some((false, out.calls.len()));
                            let none = Range { start: head.path.start, end: head.path.start };
                            let attrs = if bang_stmt { none } else { blocks_state.get(block as usize).and_then(|s| s.attrs).unwrap_or(none) };
                            out.calls.push(NestedCall {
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
                            out.head_calls.push(NestedCall {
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
                (TokenKind::OpenBrace, None) if fresh && lead == Lead::Extern && block.is_some() => {
                    skip = Some(Skip { kind: NestedKind::ExternBlock, start: stmt_start.unwrap_or(offset(start)), block: block.unwrap_or(0), body: true, depth: 1, in_body: true, closed: None });
                    lead = Lead::None;
                    stmt_start = None;
                    path_start = None;
                    call_start = None;
                    continue;
                }
                (TokenKind::OpenBrace, None) => {
                    let id = offset(out.blocks.len());
                    let parent = stack.iter().rev().find_map(|o| if let Open::Brace(b) = o { Some(*b) } else { None });
                    let none = Range { start: offset(start), end: offset(start) };
                    let head_attrs = active_head_attrs();
                    let (attrs, elem_attrs) = match (block, parent) {
                        // A block statement: its own attributes; a new statement of the parent.
                        (Some(b), _) if fresh => {
                            blocks_state[b as usize].attrs = None;
                            (outer_attrs(text, stmt_start, attrs_end).unwrap_or(none), none)
                        }
                        // Inside a statement/variant of the parent, maybe within its parens.
                        (_, Some(p)) => (blocks_state[p as usize].attrs.unwrap_or(none), head_attrs.unwrap_or(none)),
                        // Outside every block: may be inside a cfg-gated fn param, tuple field,
                        // or generic param (`fn f(#[cfg(..)] _: [u8; { .. }])`).
                        (_, None) => (head_attrs.unwrap_or(none), none),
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
                        && parent.and_then(|p| usize::try_from(p).ok()).and_then(|i| blocks_state.get(i)).is_some_and(|s| s.is_adt_body)
                        && block.is_some()
                        && !fresh
                        && was_struct_head;
                    let comma_entries = if is_adt_body || is_struct_variant_body {
                        true
                    } else if parent.is_none() || (block.is_some() && fresh) {
                        false
                    } else if let Some(top) = heads.last_mut() {
                        if top.in_if_let_pat {
                            // Struct pattern inside `if let S { .. } = e { .. }`: does not
                            // consume `ctrl_head` (the `if` body still comes after `= e`).
                            false
                        } else if top.ctrl_head {
                            top.ctrl_head = false;
                            false
                        } else if top.arrow_head {
                            top.arrow_head = false;
                            false
                        } else if top.match_head && !was_match_kw {
                            top.match_head = false;
                            true
                        } else {
                            was_struct_head
                        }
                    } else {
                        false
                    };
                    blocks_state.push(BlockState {
                        attrs: None,
                        comma_entries,
                        is_adt_body: is_adt_body || is_struct_variant_body,
                        in_field_type: false,
                        in_closure_params: false,
                        angle_depth: 0,
                        seen_fat_arrow: false,
                    });
                    out.blocks.push(Block { parent, attrs, elem_attrs, open: offset(start), close: 0 });
                    Open::Brace(id)
                }
                // `#[..]`, `#![..]` (inside a block at statement start, or outside blocks in a
                // head/signature/group) and `pub(..)` leave the statement at its start.
                (TokenKind::OpenBracket, None) => Open::Other { stmt: (fresh || block.is_none()) && was_pound },
                _ => Open::Other { stmt: fresh && was_pub },
            };
            let keeps = matches!(open, Open::Other { stmt: true });
            // A statement starting with a group (`#[cfg(x)] (a, m!());`): under way, under the
            // outer attributes before it.
            if let (true, false, Some(b), Open::Other { .. }) = (fresh, keeps, block, open)
                && let Some(st) = block_state_mut(&mut blocks_state, b)
            {
                st.attrs = outer_attrs(text, stmt_start, attrs_end);
                st.seen_fat_arrow = false;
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
            if matches!(open, Open::Other { stmt: false }) {
                next_head.elem_fresh = true;
            }
            heads.push(next_head);
            if !keeps {
                fresh = matches!(open, Open::Brace(_));
                stmt_start = None;
                if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket) {
                    can_start_closure = true;
                }
            }
            if stack.len() == 1 {
                top_prev_const = false;
            }
            lead = Lead::None;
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
                    out.blocks[b as usize].close = offset(at);
                    fresh = match stack.last() {
                        Some(Open::Brace(parent)) => {
                            if let Some(st) = block_state(&blocks_state, *parent)
                                && st.comma_entries
                            {
                                !st.is_adt_body && st.seen_fat_arrow
                            } else {
                                true
                            }
                        }
                        _ => false,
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
                                if let Some(top) = heads.last_mut()
                                    && top.elem_fresh
                                {
                                    if was_inner {
                                        top.attr_start = None;
                                    } else {
                                        top.attr_end = offset(at);
                                        top.elem_attrs = outer_attrs(text, top.attr_start, top.attr_end);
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
                            _ => {}
                        }
                    }
                }
                Some(_) => {
                    fresh = false;
                    stmt_start = None;
                }
            }
            lead = Lead::None;
            path_start = None;
            call_start = None;
            continue;
        }
        let Some(block) = block else {
            // Outside every block (the item's own header), or directly in a paren or square
            // group: track element attributes (`#[cfg(..)]`) and direct macro calls.
            let word = matches!(kind, TokenKind::Ident).then_some(&text[start..at]);
            if matches!(stack.last(), Some(Open::Other { stmt: true })) {
                continue;
            }
            if let Some(top) = heads.last_mut() {
                match (kind, word) {
                    (TokenKind::Ident, Some("match")) if !was_dot && was_sep != 2 => {
                        top.match_head = true;
                        after_match_kw = true;
                    }
                    (TokenKind::Ident, Some("if" | "while" | "for" | "else")) if !was_dot && was_sep != 2 => {
                        top.ctrl_head = true;
                    }
                    (TokenKind::Ident, Some("let")) if top.ctrl_head => {
                        top.in_if_let_pat = true;
                    }
                    (TokenKind::Eq, _) if top.in_if_let_pat => {
                        top.in_if_let_pat = false;
                    }
                    (TokenKind::Lt, _) => {
                        top.angle_depth = top.angle_depth.saturating_add(1);
                    }
                    (TokenKind::Gt, _) if was_minus => {
                        top.arrow_head = true;
                    }
                    (TokenKind::Gt, _) if was_eq => {
                        top.ctrl_head = false;
                        top.in_if_let_pat = false;
                    }
                    (TokenKind::Gt, _) if top.angle_depth > 0 => {
                        top.angle_depth -= 1;
                    }
                    (TokenKind::Comma, _) => {
                        top.match_head = false;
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
                    _ => {}
                }
                if !matches!(kind, TokenKind::Pound | TokenKind::Comma) && !(kind == TokenKind::Bang && was_pound) {
                    top.elem_fresh = false;
                }
                after_struct_head = match (kind, word) {
                    (TokenKind::Ident, Some(w)) => !not_struct_head(w),
                    (TokenKind::RawIdent, _) => true,
                    (TokenKind::Gt, _) => !was_eq && !was_minus,
                    _ => false,
                };
                after_dot = kind == TokenKind::Dot;
                after_eq = kind == TokenKind::Eq;
                after_minus = kind == TokenKind::Minus;
            } else {
                // Directly at top level (`stack.is_empty()`): track ADT keyword, `const` before
                // `{`, and generic parameter `<#[cfg(..)] const N: usize = ...>` attributes.
                match (kind, word) {
                    (TokenKind::Ident, Some("struct" | "enum" | "union")) if top_angle_depth == 0 && !top_seen_adt_body => {
                        top_item_is_adt = true;
                    }
                    (TokenKind::Lt, _) => {
                        top_angle_depth = top_angle_depth.saturating_add(1);
                        if top_angle_depth == 1 {
                            top_elem_attrs = None;
                            top_attr_start = None;
                            top_elem_fresh = true;
                        }
                    }
                    (TokenKind::Gt, _) if !was_minus && !was_eq && top_angle_depth > 0 => {
                        top_angle_depth -= 1;
                        if top_angle_depth == 0 {
                            top_elem_attrs = None;
                            top_attr_start = None;
                            top_elem_fresh = false;
                        }
                    }
                    (TokenKind::Comma, _) if top_angle_depth == 1 => {
                        top_elem_attrs = None;
                        top_attr_start = None;
                        top_elem_fresh = true;
                    }
                    _ => {}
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
            after_ident = matches!(kind, TokenKind::Ident | TokenKind::RawIdent) && !not_a_macro(&text[start..at]);
            match kind {
                TokenKind::Pound => {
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
                TokenKind::Bang if was_pound => {
                    after_pound = true;
                    inner_attr = true;
                    path_start = None;
                    call_start = None;
                }
                TokenKind::Bang if was_ident => {
                    call_start = None;
                    after_bang_of = Some(path_start.take().map(|p| CallHead { start: p, path: Range { start: p, end: offset(start) } }));
                    bang_stmt = false;
                }
                TokenKind::Ident | TokenKind::RawIdent if was_sep == 2 || was_dollar => {}
                TokenKind::Ident | TokenKind::RawIdent => {
                    path_start = after_ident.then_some(offset(start));
                    call_start = path_start;
                }
                TokenKind::Colon if was_sep == 1 => sep = 2,
                TokenKind::Colon if text[start..].starts_with("::") && (path_start.is_some() || !was_ident) => {
                    sep = 1;
                    path_start.get_or_insert(offset(start));
                    call_start = path_start;
                }
                TokenKind::Dollar if dollar_crate(&text[at..]) => {
                    after_dollar = true;
                    path_start = Some(offset(start));
                    call_start = path_start;
                }
                _ => {
                    after_dollar = kind == TokenKind::Dollar;
                    path_start = None;
                    call_start = None;
                }
            }
            continue;
        };
        let word = matches!(kind, TokenKind::Ident).then_some(&text[start..at]);
        after_dot = kind == TokenKind::Dot;
        after_eq = kind == TokenKind::Eq;
        after_minus = kind == TokenKind::Minus;
        after_struct_head = match (kind, word) {
            (TokenKind::Ident, Some(w)) => !not_struct_head(w),
            (TokenKind::RawIdent, _) => true,
            (TokenKind::Gt, _) => !was_eq && !was_minus,
            _ => false,
        };
        can_start_closure = matches!(kind, TokenKind::Eq | TokenKind::Colon | TokenKind::Comma)
            || (kind == TokenKind::Gt && was_eq)
            || matches!(word, Some("move" | "async" | "return" | "yield" | "break"));
        if let Some(top) = heads.last_mut() {
            match (kind, word) {
                (TokenKind::Ident, Some("match")) if !was_dot && was_sep != 2 => {
                    top.match_head = true;
                    after_match_kw = true;
                }
                (TokenKind::Ident, Some("if" | "while" | "for" | "else")) if !was_dot && was_sep != 2 => {
                    top.ctrl_head = true;
                }
                (TokenKind::Ident, Some("let")) if top.ctrl_head => {
                    top.in_if_let_pat = true;
                }
                (TokenKind::Eq, _) if top.in_if_let_pat => {
                    top.in_if_let_pat = false;
                }
                (TokenKind::Gt, _) if was_minus => {
                    top.arrow_head = true;
                }
                (TokenKind::Gt, _) if was_eq => {
                    top.ctrl_head = false;
                    top.in_if_let_pat = false;
                }
                _ => {}
            }
        }
        if blocks_state[block as usize].comma_entries {
            let st = &mut blocks_state[block as usize];
            match kind {
                TokenKind::Or => {
                    if st.in_closure_params {
                        st.in_closure_params = false;
                    } else if was_can_start_closure {
                        st.in_closure_params = true;
                    }
                }
                TokenKind::Colon if st.is_adt_body && st.angle_depth == 0 && !was_sep.eq(&1) => {
                    st.in_field_type = true;
                }
                TokenKind::Eq if st.is_adt_body && st.angle_depth == 0 => {
                    st.in_field_type = false;
                }
                TokenKind::Lt if was_sep == 2 || st.angle_depth > 0 || (st.is_adt_body && st.in_field_type) => {
                    st.angle_depth += 1;
                }
                TokenKind::Gt if was_eq && !st.is_adt_body => {
                    st.seen_fat_arrow = true;
                }
                TokenKind::Gt if !was_eq && !was_minus && st.angle_depth > 0 => {
                    st.angle_depth -= 1;
                }
                _ => {}
            }
        }
        match kind {
            TokenKind::Semi => {
                let st = &mut blocks_state[block as usize];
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
            TokenKind::Comma
                if block_state(&blocks_state, block).is_some_and(|st| {
                    st.comma_entries && !st.in_closure_params && st.angle_depth == 0
                }) =>
            {
                if let Some(st) = block_state_mut(&mut blocks_state, block) {
                    st.attrs = None;
                    st.in_field_type = false;
                    st.seen_fat_arrow = false;
                }
                if let Some(top) = heads.last_mut() {
                    *top = GroupHead::default();
                }
                fresh = true;
                stmt_start = None;
                lead = Lead::None;
                path_start = None;
                call_start = None;
            }
            TokenKind::Pound if fresh && lead == Lead::None => {
                if let Some(st) = block_state_mut(&mut blocks_state, block) {
                    st.seen_fat_arrow = false;
                }
                stmt_start.get_or_insert(offset(start));
                after_pound = true;
                inner_attr = false;
            }
            // `#!` of an inner attribute.
            TokenKind::Bang if fresh && was_pound => {
                after_pound = true;
                inner_attr = true;
            }
            TokenKind::Bang if fresh && lead == Lead::MacroRules => {
                skip = Some(Skip { kind: NestedKind::MacroRules, start: stmt_start.unwrap_or(offset(start)), block, body: true, depth: 0, in_body: false, closed: None });
                lead = Lead::None;
                stmt_start = None;
                path_start = None;
                call_start = None;
            }
            TokenKind::Bang if was_ident => {
                let start_at = call_start.take();
                after_bang_of = Some(path_start.take().map(|p| CallHead { start: start_at.unwrap_or(p), path: Range { start: p, end: offset(start) } }));
                bang_stmt = path_stmt;
                fresh = false;
                lead = Lead::None;
                stmt_start = None;
            }
            // An ABI string after `extern`.
            TokenKind::Literal { .. } if fresh && lead == Lead::Extern => {}
            TokenKind::Ident if fresh => {
                let word = &text[start..at];
                let begin = stmt_start.unwrap_or(offset(start));
                // Inside a `struct`/`enum`/`union` body `{ fields/variants }`, entries are fields
                // or variants (not item declarations), so only `pub` stays a visibility lead.
                if blocks_state[block as usize].is_adt_body {
                    if word == "pub" {
                        after_pub = true;
                        stmt_start = Some(begin);
                        continue;
                    }
                    blocks_state[block as usize].attrs = outer_attrs(text, stmt_start, attrs_end);
                    fresh = false;
                    stmt_start = None;
                    let is_path = !not_a_macro(word);
                    path_start = is_path.then_some(offset(start));
                    call_start = is_path.then_some(begin);
                    after_ident = is_path;
                    path_stmt = false;
                    lead = Lead::None;
                    continue;
                }
                // What `word` makes of the statement: an item, more keywords, or neither.
                let item = match (lead, word) {
                    (Lead::Union, _) => Some(NestedKind::Union),
                    (Lead::MacroRules, _) => None,
                    (Lead::Static, "move") => None,
                    (Lead::Static, _) => Some(NestedKind::Static),
                    (Lead::Const, "fn") => Some(NestedKind::Fn),
                    (Lead::Const, "trait") => Some(NestedKind::Trait),
                    (Lead::Const, "impl") => Some(NestedKind::Impl),
                    (Lead::Const, "unsafe" | "async" | "extern" | "safe" | "auto") => None,
                    (Lead::Const, _) => Some(NestedKind::Const),
                    (Lead::Extern, "crate") => Some(NestedKind::ExternCrate),
                    (Lead::None, "pub") => None,
                    (_, w) => item_word(w),
                };
                if let Some(kind) = item {
                    skip = Some(Skip { kind, start: begin, block, body: has_body(kind), depth: 0, in_body: false, closed: None });
                    lead = Lead::None;
                    stmt_start = None;
                    path_start = None;
                    call_start = None;
                    continue;
                }
                let next = match (lead, word) {
                    (Lead::None, "pub") => {
                        after_pub = true;
                        stmt_start = Some(begin);
                        continue;
                    }
                    (Lead::Const, "unsafe" | "async" | "safe" | "auto") => Lead::Const,
                    (Lead::Const, "extern") => Lead::Extern,
                    (Lead::None | Lead::Qualifier, w) => lead_word(w),
                    _ => Lead::None,
                };
                if next == Lead::None {
                    // An expression or a `let`: the statement is under way, under the outer
                    // attributes written before it. `else` continues the preceding `if`
                    // statement/arm so it preserves the existing outer `#[cfg(..)]` and
                    // `seen_fat_arrow` state when it has no new attributes of its own.
                    if (word != "else" || stmt_start.is_some())
                        && let Some(st) = block_state_mut(&mut blocks_state, block)
                    {
                        st.attrs = outer_attrs(text, stmt_start, attrs_end);
                        st.seen_fat_arrow = false;
                    }
                    fresh = false;
                    stmt_start = None;
                    let is_path = lead == Lead::None && !not_a_macro(word);
                    path_start = is_path.then_some(offset(start));
                    call_start = is_path.then_some(begin);
                    after_ident = !not_a_macro(word);
                } else {
                    stmt_start = Some(begin);
                    // `union` and `default` may be plain names: `union!(..)`, `default.x`.
                    after_ident = true;
                    path_start = Some(offset(start));
                    call_start = Some(begin);
                }
                path_stmt = true;
                lead = next;
            }
            TokenKind::Ident | TokenKind::RawIdent => {
                if fresh
                    && let Some(st) = block_state_mut(&mut blocks_state, block)
                {
                    st.attrs = outer_attrs(text, stmt_start, attrs_end);
                    st.seen_fat_arrow = false;
                }
                after_ident = !not_a_macro(&text[start..at]);
                // A word after `::` or `$` goes on the path; any other starts one: a call in an
                // expression (`let read = tokio::select! { .. }`) is listed too.
                if was_sep != 2 && !was_dollar {
                    let stmt = fresh && lead == Lead::None && after_ident;
                    path_start = after_ident.then_some(offset(start));
                    call_start = if stmt { Some(stmt_start.unwrap_or(offset(start))) } else { path_start };
                    path_stmt = stmt;
                }
                fresh = false;
                lead = Lead::None;
                stmt_start = None;
            }
            // The second `:` of a `::`: the path goes on.
            TokenKind::Colon if was_sep == 1 => {
                sep = 2;
                fresh = false;
                lead = Lead::None;
            }
            // `::a::b!(..)`: a call's path may START with `::` (lane TG2: a derive's
            // `::dep::declare!(COUNT)` lost its declaration, and its methods the name), and a
            // `::` after a word goes on its path. A single `:` (`let x: T`) ends a path.
            TokenKind::Colon
                if text[start..].starts_with("::") && (path_start.is_some() || (fresh && lead == Lead::None) || (!fresh && !was_ident)) =>
            {
                sep = 1;
                if fresh
                    && let Some(st) = block_state_mut(&mut blocks_state, block)
                {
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
            TokenKind::Dollar if (!fresh || lead == Lead::None) && dollar_crate(&text[at..]) => {
                if fresh
                    && let Some(st) = block_state_mut(&mut blocks_state, block)
                {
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
            _ => {
                // A statement starting with an operator or a literal (`#[cfg(x)] *p = m!();`):
                // under way, under the outer attributes before it.
                if fresh
                    && let Some(st) = block_state_mut(&mut blocks_state, block)
                {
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
    if !stack.is_empty() || skip.is_some() {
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
            (TextualEffect::Always, _) | (_, TextualEffect::Always) => TextualEffect::Always,
            (TextualEffect::IfInputMay, _) | (_, TextualEffect::IfInputMay) => TextualEffect::IfInputMay,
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
const BUILTIN_DERIVES: [&str; 9] = ["Clone", "Copy", "Debug", "Default", "Eq", "Hash", "Ord", "PartialEq", "PartialOrd"];

const MAX_TEXTUAL_METAS: usize = 64;
const MAX_TEXTUAL_DEPTH: usize = 64;
const MAX_ATTR_DEPTH: usize = 16;

#[inline]
fn unraw_ident(w: &str) -> &str {
    w.strip_prefix("r#").unwrap_or(w)
}

#[inline]
fn is_trivia(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. })
}

#[inline]
fn is_textual_forbidden_ident(w: &str) -> bool {
    matches!(unraw_ident(w), "macro_rules" | "macro_use" | "macro_escape")
}

/// Returns the next non-trivia token `(kind, start, end)` starting at byte `*cursor` in `text`,
/// advancing `*cursor` past it. Returns `None` on EOF or overflow.
fn next_non_trivia(text: &str, cursor: &mut usize) -> Option<(TokenKind, usize, usize)> {
    let rest = text.get(*cursor..)?;
    let mut off = 0usize;
    for tok in tokenize(rest, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = usize::try_from(tok.len).ok()?;
        let start = *cursor + off;
        let end = start.checked_add(len)?;
        off += len;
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
fn skip_balanced_delim(text: &str, cursor: &mut usize, open_close: TokenKind) -> Option<(usize, usize)> {
    let inner_start = *cursor;
    let mut stack = [TokenKind::CloseParen; MAX_TEXTUAL_DEPTH];
    let mut sp = 1usize;
    *stack.get_mut(0)? = open_close;
    let rest = text.get(*cursor..)?;
    let mut off = 0usize;
    for tok in tokenize(rest, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = usize::try_from(tok.len).ok()?;
        let tok_start = *cursor + off;
        let tok_end = tok_start.checked_add(len)?;
        off += len;
        match tok.kind {
            TokenKind::OpenParen => {
                *stack.get_mut(sp)? = TokenKind::CloseParen;
                sp += 1;
            }
            TokenKind::OpenBracket => {
                *stack.get_mut(sp)? = TokenKind::CloseBracket;
                sp += 1;
            }
            TokenKind::OpenBrace => {
                *stack.get_mut(sp)? = TokenKind::CloseBrace;
                sp += 1;
            }
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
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
            _ => {}
        }
    }
    None
}

/// Checks whether a comma-separated list of derive paths inside `::core::prelude::v1::derive(...)`
/// consists solely of `::core::...` / `::std::...` paths naming built-in derives.
fn is_global_builtin_derive_list(args: &str) -> bool {
    let mut cursor = 0usize;
    let mut any = false;
    while let Some((first_kind, first_s, first_e)) = next_non_trivia(args, &mut cursor) {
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
            let Some((k, s, e)) = next_non_trivia(args, &mut cursor) else {
                break;
            };
            match k {
                TokenKind::Comma => break,
                TokenKind::Colon => {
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
                _ => {
                    let _ = s;
                    return false;
                }
            }
        }
        if segs < 2 || BUILTIN_DERIVES.binary_search(&last_seg).is_err() {
            return false;
        }
        let _ = first_s;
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
        let is_prelude_path = leading_sep && segs == 4 && matches!(first_w, "core" | "std") && second_w == "prelude";
        if !leading_sep && segs == 1 {
            if first_w == "cfg_attr" {
                let Some((TokenKind::OpenParen, _, _)) = after_path else {
                    return false;
                };
                let Some((inner_s, inner_e)) = skip_balanced_delim(cur, &mut cursor, TokenKind::CloseParen) else {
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
                let mut arg_idx = 0usize;
                let mut arg_start = 0usize;
                let mut depth = 0u32;
                let mut off = 0usize;
                for tok in tokenize(inner, FrontmatterAllowed::No, Cpu::BASELINE) {
                    let Ok(len) = usize::try_from(tok.len) else {
                        return false;
                    };
                    let t_start = off;
                    off += len;
                    match tok.kind {
                        TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                            depth = depth.saturating_add(1);
                        }
                        TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                            if depth == 0 {
                                return false;
                            }
                            depth -= 1;
                        }
                        TokenKind::Comma if depth == 0 => {
                            let part = inner.get(arg_start..t_start).unwrap_or("").trim();
                            if arg_idx >= 1 && !part.is_empty() {
                                let Some(slot) = work.get_mut(wp) else {
                                    return false;
                                };
                                *slot = part;
                                wp += 1;
                            }
                            arg_idx += 1;
                            arg_start = off;
                        }
                        _ => {}
                    }
                }
                if depth != 0 {
                    return false;
                }
                let tail = inner.get(arg_start..).unwrap_or("").trim();
                if arg_idx >= 1 && !tail.is_empty() {
                    let Some(slot) = work.get_mut(wp) else {
                        return false;
                    };
                    *slot = tail;
                    wp += 1;
                }
                if arg_idx == 0 {
                    return false;
                }
            } else if first_w == "unsafe" {
                let Some((TokenKind::OpenParen, _, _)) = after_path else {
                    return false;
                };
                let Some((inner_s, inner_e)) = skip_balanced_delim(cur, &mut cursor, TokenKind::CloseParen) else {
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
            } else if first_w.starts_with("rustc_") || TEXTUAL_INERT_ATTRS.binary_search(&first_w).is_ok() {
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
            let Some((inner_s, inner_e)) = skip_balanced_delim(cur, &mut cursor, TokenKind::CloseParen) else {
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
    /// `:item | :stmt | :tt | :block` or any unknown fragment specifier.
    MayEmit,
}

impl MetaKind {
    #[inline]
    const fn merge(self, other: MetaKind) -> MetaKind {
        match (self, other) {
            (MetaKind::MayEmit, _) | (_, MetaKind::MayEmit) => MetaKind::MayEmit,
            (MetaKind::BareMeta, _) | (_, MetaKind::BareMeta) => MetaKind::BareMeta,
            (MetaKind::MatchedAttrMeta, _) | (_, MetaKind::MatchedAttrMeta) => MetaKind::MatchedAttrMeta,
            (MetaKind::NonHeadExpr, _) | (_, MetaKind::NonHeadExpr) => MetaKind::NonHeadExpr,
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
    // Track whether the two preceding non-trivia tokens were `#` then `[` (outer attr start).
    let mut prev2 = TokenKind::Whitespace;
    let mut prev1 = TokenKind::Whitespace;
    while let Some((kind, s, e)) = next_non_trivia(lhs, &mut cursor) {
        match kind {
            TokenKind::OpenParen => {
                *stack.get_mut(sp)? = TokenKind::CloseParen;
                sp += 1;
            }
            TokenKind::OpenBracket => {
                *stack.get_mut(sp)? = TokenKind::CloseBracket;
                sp += 1;
            }
            TokenKind::OpenBrace => {
                *stack.get_mut(sp)? = TokenKind::CloseBrace;
                sp += 1;
            }
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                let top = sp.checked_sub(1)?;
                if stack.get(top).copied()? != kind {
                    return None;
                }
                sp = top;
            }
            TokenKind::Dollar => {
                let matched_attr_prefix = prev2 == TokenKind::Pound && prev1 == TokenKind::OpenBracket;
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
                                "ident" | "literal" | "lit" | "path" | "lifetime" | "vis" => MetaKind::AlwaysSafe,
                                "expr" | "expr_2021" | "ty" | "pat" | "pat_param" => MetaKind::NonHeadExpr,
                                "meta" => {
                                    if matched_attr_prefix && next_is_close_bracket {
                                        MetaKind::MatchedAttrMeta
                                    } else {
                                        MetaKind::BareMeta
                                    }
                                }
                                _ => MetaKind::MayEmit,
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
            TokenKind::Unknown | TokenKind::InvalidIdent => return None,
            _ => {}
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
/// (`macro_rules`, `macro_use`, `${`, unbalanced delimiters).
fn slice_has_forbidden_rhs_tokens(slice: &str) -> bool {
    let mut stack = [TokenKind::CloseParen; MAX_TEXTUAL_DEPTH];
    let mut sp = 0usize;
    let mut prev_dollar = false;
    let mut cursor = 0usize;
    while let Some((kind, s, e)) = next_non_trivia(slice, &mut cursor) {
        match kind {
            TokenKind::Ident | TokenKind::RawIdent => {
                if is_textual_forbidden_ident(slice.get(s..e).unwrap_or("")) {
                    return true;
                }
                prev_dollar = false;
            }
            TokenKind::OpenBrace if prev_dollar => return true,
            TokenKind::OpenParen => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = TokenKind::CloseParen;
                sp += 1;
                prev_dollar = false;
            }
            TokenKind::OpenBracket => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = TokenKind::CloseBracket;
                sp += 1;
                prev_dollar = false;
            }
            TokenKind::OpenBrace => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = TokenKind::CloseBrace;
                sp += 1;
                prev_dollar = false;
            }
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                let Some(top) = sp.checked_sub(1) else {
                    return true;
                };
                if stack.get(top).copied() != Some(kind) {
                    return true;
                }
                sp = top;
                prev_dollar = false;
            }
            TokenKind::Dollar => prev_dollar = true,
            TokenKind::Unknown | TokenKind::InvalidIdent => return true,
            _ => prev_dollar = false,
        }
    }
    sp != 0
}

/// Checks the argument slice of a recursive self-call (`$crate::<self>!(<args>)` or
/// `<self>!(<args>)`): to preserve the inductive invariant that `!call_input_may_emit_textual`
/// on the outer call implies `!call_input_may_emit_textual` on the recursive self-call, `<args>`
/// must introduce no `macro_rules`, `macro_use`, `${`, macro-call `!`, or non-inert `#[...]`.
fn check_self_call_args(args: &str, metas: &MetaTable<'_>) -> TextualEffect {
    let mut effect = TextualEffect::Never;
    let mut stack = [TokenKind::CloseParen; MAX_TEXTUAL_DEPTH];
    let mut sp = 0usize;
    let mut cursor = 0usize;
    let mut prev_dollar = false;
    let mut prev_ident_or_group = false;
    while let Some((kind, s, e)) = next_non_trivia(args, &mut cursor) {
        match kind {
            TokenKind::Ident | TokenKind::RawIdent => {
                let w = args.get(s..e).unwrap_or("");
                if is_textual_forbidden_ident(w) {
                    return TextualEffect::Always;
                }
                if prev_dollar && w != "crate" {
                    match metas.get(w) {
                        Some(MetaKind::AlwaysSafe) => {}
                        Some(MetaKind::NonHeadExpr | MetaKind::MatchedAttrMeta | MetaKind::BareMeta | MetaKind::MayEmit) | None => {
                            effect = effect.join(TextualEffect::IfInputMay);
                        }
                    }
                    prev_ident_or_group = true;
                } else {
                    prev_ident_or_group = !not_a_macro(unraw_ident(w));
                }
                prev_dollar = false;
            }
            TokenKind::Dollar => {
                prev_dollar = true;
                prev_ident_or_group = false;
            }
            TokenKind::OpenBrace if prev_dollar => return TextualEffect::Always,
            TokenKind::Pound => {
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
                let Some((as_, ae)) = skip_balanced_delim(args, &mut cursor, TokenKind::CloseBracket) else {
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
            TokenKind::Bang if prev_ident_or_group => {
                // Any macro-call `!` inside self-call args breaks the inductive input invariant.
                let peek = cursor;
                if let Some((nk, _, _)) = next_non_trivia(args, &mut cursor)
                    && matches!(nk, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace | TokenKind::Dollar)
                {
                    return TextualEffect::Always;
                }
                cursor = peek;
                prev_dollar = false;
                prev_ident_or_group = false;
            }
            TokenKind::OpenParen => {
                let Some(slot) = stack.get_mut(sp) else {
                    return TextualEffect::Always;
                };
                *slot = TokenKind::CloseParen;
                sp += 1;
                prev_dollar = false;
                prev_ident_or_group = false;
            }
            TokenKind::OpenBracket => {
                let Some(slot) = stack.get_mut(sp) else {
                    return TextualEffect::Always;
                };
                *slot = TokenKind::CloseBracket;
                sp += 1;
                prev_dollar = false;
                prev_ident_or_group = false;
            }
            TokenKind::OpenBrace => {
                let Some(slot) = stack.get_mut(sp) else {
                    return TextualEffect::Always;
                };
                *slot = TokenKind::CloseBrace;
                sp += 1;
                prev_dollar = false;
                prev_ident_or_group = false;
            }
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                let Some(top) = sp.checked_sub(1) else {
                    return TextualEffect::Always;
                };
                if stack.get(top).copied() != Some(kind) {
                    return TextualEffect::Always;
                }
                sp = top;
                prev_dollar = false;
                prev_ident_or_group = kind == TokenKind::CloseParen;
            }
            TokenKind::Star | TokenKind::Plus | TokenKind::Question => {
                prev_dollar = false;
                // Keep `prev_ident_or_group` for `$($m)+!`.
            }
            TokenKind::Unknown | TokenKind::InvalidIdent => return TextualEffect::Always,
            _ => {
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
fn analyze_rhs(
    self_name: &str,
    metas: &MetaTable<'_>,
    rhs: &str,
) -> (TextualEffect, bool) {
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
        match kind {
            TokenKind::Unknown | TokenKind::InvalidIdent => return (TextualEffect::Always, false),
            TokenKind::OpenBrace if was_dollar => return (TextualEffect::Always, false),
            TokenKind::Ident | TokenKind::RawIdent => {
                let w = rhs.get(s..e).unwrap_or("");
                if is_textual_forbidden_ident(w) {
                    return (TextualEffect::Always, false);
                }
            }
            _ => {}
        }

        // Delimiter tracking (at all depths).
        match kind {
            TokenKind::OpenParen => {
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
            TokenKind::OpenBracket => {
                let Some(slot) = stack.get_mut(sp) else {
                    return (TextualEffect::Always, false);
                };
                *slot = RhsDelim::Group { close: TokenKind::CloseBracket, is_rep: false };
                sp += 1;
                non_item_depth += 1;
                path = RhsPath::None;
                continue;
            }
            TokenKind::OpenBrace => {
                let Some(slot) = stack.get_mut(sp) else {
                    return (TextualEffect::Always, false);
                };
                let frame = if in_item_pos && angle_depth == 0 && matches!(pending_kw, PendingKw::Item | PendingKw::Extern) {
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
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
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
                    RhsDelim::Group { is_rep: true, .. } | RhsDelim::ItemBrace => {}
                }
                if non_item_depth == 0 {
                    if matches!(frame, RhsDelim::ItemBrace | RhsDelim::BodyBrace) && angle_depth == 0 {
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
            _ => {}
        }

        if !in_item_pos {
            path = if kind == TokenKind::Dollar { RhsPath::Dollar } else { RhsPath::None };
            continue;
        }

        // Item-position checks (`non_item_depth == 0`).
        match kind {
            TokenKind::Semi => {
                pending_kw = PendingKw::None;
                angle_depth = 0;
                path = RhsPath::None;
            }
            TokenKind::Lt => {
                angle_depth = angle_depth.saturating_add(1);
                path = RhsPath::None;
            }
            TokenKind::Gt if !was_arrow && angle_depth > 0 => {
                angle_depth -= 1;
                path = RhsPath::None;
            }
            TokenKind::Pound => {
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
                let Some((as_, ae)) = skip_balanced_delim(rhs, &mut cursor, TokenKind::CloseBracket) else {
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
            TokenKind::Dollar => {
                path = RhsPath::Dollar;
            }
            TokenKind::Colon => {
                path = match path {
                    RhsPath::DollarCrate => RhsPath::DollarCrateColon1(e),
                    RhsPath::DollarCrateColon1(prev_e) if s == prev_e => RhsPath::DollarCrateSep,
                    RhsPath::GlobalCoreStd { last, segs } => RhsPath::GlobalCoreStdColon1 { last, segs, end: e },
                    RhsPath::GlobalCoreStdColon1 { last, segs, end: prev_e } if s == prev_e => RhsPath::GlobalCoreStdSep { last, segs },
                    RhsPath::None => RhsPath::LeadColon1(e),
                    RhsPath::LeadColon1(prev_e) if s == prev_e => RhsPath::LeadSep,
                    _ => RhsPath::Other,
                };
            }
            TokenKind::Ident | TokenKind::RawIdent => {
                let raw_word = rhs.get(s..e).unwrap_or("");
                let w = unraw_ident(raw_word);
                if was_dollar {
                    if w == "crate" && kind == TokenKind::Ident {
                        path = RhsPath::DollarCrate;
                    } else {
                        match metas.get(raw_word) {
                            Some(MetaKind::AlwaysSafe) => {}
                            Some(MetaKind::NonHeadExpr) if pending_kw != PendingKw::None => {}
                            Some(MetaKind::NonHeadExpr | MetaKind::MatchedAttrMeta | MetaKind::BareMeta | MetaKind::MayEmit) | None => {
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
                            (PendingKw::None | PendingKw::Const, "impl" | "trait" | "mod") => PendingKw::Item,
                            (PendingKw::None | PendingKw::Const | PendingKw::Extern, "fn") => PendingKw::Body,
                            (PendingKw::None, "struct" | "enum" | "union" | "static" | "type" | "use") => PendingKw::Body,
                            (cur, _) => cur,
                        };
                    }
                    path = match path {
                        RhsPath::DollarCrateSep if kind == TokenKind::Ident => RhsPath::DollarCrateSeg(w),
                        RhsPath::LeadSep if kind == TokenKind::Ident && matches!(w, "core" | "std") => {
                            RhsPath::GlobalCoreStd { last: w, segs: 1 }
                        }
                        RhsPath::GlobalCoreStdSep { segs, .. } if kind == TokenKind::Ident => {
                            RhsPath::GlobalCoreStd { last: w, segs: segs.saturating_add(1) }
                        }
                        RhsPath::None if kind == TokenKind::Ident => {
                            if not_a_macro(w) { RhsPath::None } else { RhsPath::Bare(w) }
                        }
                        _ => RhsPath::Other,
                    };
                }
            }
            TokenKind::Bang => {
                let peek = cursor;
                let next_tok = next_non_trivia(rhs, &mut cursor);
                let is_call_open = next_tok.and_then(|(nk, _, _)| match nk {
                    TokenKind::OpenParen => Some(TokenKind::CloseParen),
                    TokenKind::OpenBracket => Some(TokenKind::CloseBracket),
                    TokenKind::OpenBrace => Some(TokenKind::CloseBrace),
                    _ => None,
                });
                let is_dollar_args = next_tok.is_some_and(|(nk, _, _)| nk == TokenKind::Dollar);
                if is_dollar_args {
                    return (TextualEffect::Always, false);
                }
                let Some(close_tok) = is_call_open else {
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
                    RhsPath::GlobalCoreStd { last, segs } if segs >= 2 && is_non_textual_builtin(last) => {
                        if slice_has_forbidden_rhs_tokens(args_slice) {
                            return (TextualEffect::Always, false);
                        }
                    }
                    _ => return (TextualEffect::Always, false),
                }
                path = RhsPath::None;
            }
            TokenKind::Star | TokenKind::Plus | TokenKind::Question if matches!(path, RhsPath::Other) => {
                // Keep `RhsPath::Other` across repetition operators so `$($m)+!()` is caught.
            }
            _ => {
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
pub fn textual_effect_rules_for(self_name: &str, rules: &str, _local_inner: bool) -> (TextualEffect, bool) {
    let mut combined = TextualEffect::Never;
    let mut bare_self = false;
    let mut cursor = 0usize;
    while let Some((open_kind, _, _)) = next_non_trivia(rules, &mut cursor) {
        let lhs_close = match open_kind {
            TokenKind::OpenParen => TokenKind::CloseParen,
            TokenKind::OpenBracket => TokenKind::CloseBracket,
            TokenKind::OpenBrace => TokenKind::CloseBrace,
            _ => return (TextualEffect::Always, false),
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
        let rhs_close = match rhs_open {
            TokenKind::OpenParen => TokenKind::CloseParen,
            TokenKind::OpenBracket => TokenKind::CloseBracket,
            TokenKind::OpenBrace => TokenKind::CloseBrace,
            _ => return (TextualEffect::Always, false),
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
pub fn textual_effect_macro2_for(self_name: &str, params: Option<&str>, body: &str) -> (TextualEffect, bool) {
    match params {
        Some(lhs) => {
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
    let mut stack = [TokenKind::CloseParen; MAX_TEXTUAL_DEPTH];
    let mut sp = 0usize;
    let mut cursor = 0usize;
    let mut prev_ident_or_group = false;
    while let Some((kind, s, e)) = next_non_trivia(input, &mut cursor) {
        match kind {
            TokenKind::Ident | TokenKind::RawIdent => {
                let w = input.get(s..e).unwrap_or("");
                if is_textual_forbidden_ident(w) {
                    return true;
                }
                prev_ident_or_group = !not_a_macro(unraw_ident(w));
            }
            TokenKind::Pound => {
                prev_ident_or_group = false;
                let peek = cursor;
                let Some((nk, _, _)) = next_non_trivia(input, &mut cursor) else {
                    return true;
                };
                let open_ok = if nk == TokenKind::Bang {
                    next_non_trivia(input, &mut cursor).is_some_and(|(nk2, _, _)| nk2 == TokenKind::OpenBracket)
                } else {
                    nk == TokenKind::OpenBracket
                };
                if !open_ok {
                    cursor = peek;
                    continue;
                }
                let Some((as_, ae)) = skip_balanced_delim(input, &mut cursor, TokenKind::CloseBracket) else {
                    return true;
                };
                let Some(attr_body) = input.get(as_..ae) else {
                    return true;
                };
                if slice_has_forbidden_rhs_tokens(attr_body) || !is_textual_inert_attr_body(attr_body) {
                    return true;
                }
            }
            TokenKind::Bang if prev_ident_or_group => {
                let peek = cursor;
                if let Some((nk, _, _)) = next_non_trivia(input, &mut cursor)
                    && matches!(nk, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace)
                {
                    return true;
                }
                cursor = peek;
                prev_ident_or_group = false;
            }
            TokenKind::OpenParen => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = TokenKind::CloseParen;
                sp += 1;
                prev_ident_or_group = false;
            }
            TokenKind::OpenBracket => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = TokenKind::CloseBracket;
                sp += 1;
                prev_ident_or_group = false;
            }
            TokenKind::OpenBrace => {
                let Some(slot) = stack.get_mut(sp) else {
                    return true;
                };
                *slot = TokenKind::CloseBrace;
                sp += 1;
                prev_ident_or_group = false;
            }
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                let Some(top) = sp.checked_sub(1) else {
                    return true;
                };
                if stack.get(top).copied() != Some(kind) {
                    return true;
                }
                sp = top;
                prev_ident_or_group = kind == TokenKind::CloseParen;
            }
            TokenKind::Unknown | TokenKind::InvalidIdent => return true,
            _ => prev_ident_or_group = false,
        }
    }
    sp != 0
}

#[cfg(test)]
mod tests {
    use super::{NestedEnd, NestedKind, after_first_top_level_comma, may_declare_format_args, scan};

    /// (kind, block, text) of each item found.
    fn items(text: &str) -> std::vec::Vec<(NestedKind, u32, &str)> {
        let n = scan(text, blaze_own::testing::heap().alloc());
        assert_eq!(n.end, NestedEnd::Whole, "{text}");
        n.items.iter().map(|i| (i.kind, i.block, &text[i.range.start as usize..i.range.end as usize])).collect()
    }

    #[test]
    fn the_sol_shape() {
        let text = "const _: () = {\n    use ::alloy_sol_types as alloy_sol_types;\n    { fn conv() {} }\n    #[automatically_derived]\n    impl alloy_sol_types::SolCall for aCall { type Token<'a> = u8; fn f() { impl Hidden for X {} } }\n};";
        let got = items(text);
        assert_eq!(got.len(), 3, "{got:?}");
        assert_eq!(got[0], (NestedKind::Use, 0, "use ::alloy_sol_types as alloy_sol_types;"));
        assert_eq!(got[1], (NestedKind::Fn, 1, "fn conv() {}"));
        assert_eq!(got[2].0, NestedKind::Impl);
        assert!(got[2].2.starts_with("#[automatically_derived]\n    impl alloy_sol_types::SolCall") && got[2].2.ends_with("} }"), "{}", got[2].2);
        let n = scan(text, blaze_own::testing::heap().alloc());
        assert_eq!(n.blocks.len(), 2);
        assert_eq!((n.blocks[0].parent, n.blocks[1].parent), (None, Some(0)));
        assert_eq!(&text[n.blocks[1].open as usize..n.blocks[1].close as usize], "{ fn conv() {} }");
        assert!(n.has_impl());
    }

    #[test]
    fn serde_and_a_fn_body() {
        let got = items("fn f<T>(x: T) -> u8 where T: Copy { let a = 1; extern crate serde as _serde; unsafe impl<T> Tr for S<T> where T: X {} if a > 0 { pub(crate) struct P(u8); } a }");
        let kinds: std::vec::Vec<_> = got.iter().map(|g| (g.0, g.1)).collect();
        assert_eq!(kinds, [(NestedKind::ExternCrate, 0), (NestedKind::Impl, 0), (NestedKind::Struct, 1)], "{got:?}");
        assert_eq!(got[1].2, "unsafe impl<T> Tr for S<T> where T: X {}");
        assert_eq!(got[2].2, "pub(crate) struct P(u8);");
    }

    #[test]
    fn a_word_is_not_an_item() {
        // A string, a comment, a macro call's arguments, a type position, a closure's block
        // in call arguments (which IS a block), an inline const, an unsafe block.
        let got = items("fn f() { let s = \"impl A for B {}\"; // impl C for D {}\n /* impl E for F {} */ m!{ impl G for H {} } v![impl I for J {}]; let x: &dyn Fn() -> Box<dyn K> = &|| todo!(); g(|| { impl L for M {} }); const { 1 }; unsafe { h() }; let y = S { a: 1 }; }");
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].2, "impl L for M {}");
        let n = scan("fn f() { a::b!{ impl G for H {} } c!(); let x = d!(); if !(x) { e! { } } }", blaze_own::testing::heap().alloc());
        assert!(n.items.is_empty());
        let text = "fn f() { a::b!{ impl G for H {} } c!(); let x = d!(); if !(x) { e! { } } }";
        let calls: std::vec::Vec<&str> = n.calls.iter().map(|c| &text[c.path.start as usize..c.path.end as usize]).collect();
        assert_eq!(calls, ["a::b", "c", "d", "e"], "statement and expression calls; `if !(x)` is none");
    }

    #[test]
    fn every_keyword_form() {
        let got = items("const X: u8 = { const K: u8 = { 1 }; static S: u8 = 2; const fn c() {} async fn a() {} extern \"C\" fn e() {} extern \"C\" { fn x(); } union U { a: u8 } type T = u8; enum E { A } trait R {} mod m {} macro_rules! mr { () => {} } unsafe extern \"C\" fn u() {} let union = 1; let default = union; default };");
        let kinds: std::vec::Vec<_> = got.iter().map(|g| g.0).collect();
        use NestedKind::*;
        assert_eq!(kinds, [Const, Static, Fn, Fn, Fn, ExternBlock, Union, TypeAlias, Enum, Trait, Mod, MacroRules, Fn], "{got:?}");
        assert_eq!(got[0].2, "const K: u8 = { 1 };");
        assert_eq!(got[5].2, "extern \"C\" { fn x(); }");
    }

    /// serde_derive 1.0.229 src/dummy.rs `wrap_in_const` writes, around every derived impl:
    /// `const _: () = { #[allow(unused_extern_crates, clippy::useless_attribute)] extern crate
    /// serde as _serde; _serde::__require_serde_not_serde_core!(); #code };`. The Reference,
    /// "Attributes": an attribute's input is a delimited token tree, so the `(..)` inside
    /// `#[allow(..)]` belongs to the attribute and the `extern crate` after it is the item.
    /// (The tempo census of 2026-11-16, tempo-front-6b.txt: "9781 NEW container head: Resolve
    /// Path" and "7443 NEW gap UnreadImpl", every one `_serde` not found at segment 0.)
    #[test]
    fn an_attribute_with_arguments_keeps_its_item() {
        let text = "const _: () = {\n    #[allow(unused_extern_crates, clippy::useless_attribute)]\n    extern crate serde as _serde;\n    _serde::__require_serde_not_serde_core!();\n    #[automatically_derived]\n    impl _serde::Serialize for Burn {\n        fn serialize<__S>(&self, __serializer: __S) -> _serde::__private228::Result<__S::Ok, __S::Error> where __S: _serde::Serializer { loop {} }\n    }\n};";
        let got = items(text);
        let kinds: std::vec::Vec<_> = got.iter().map(|g| (g.0, g.1)).collect();
        assert_eq!(kinds, [(NestedKind::ExternCrate, 0), (NestedKind::Impl, 0)], "{got:?}");
        assert_eq!(got[0].2, "#[allow(unused_extern_crates, clippy::useless_attribute)]\n    extern crate serde as _serde;");
        let n = scan(text, blaze_own::testing::heap().alloc());
        assert_eq!(n.blocks.len(), 1, "the attribute's group and the impl's body are no blocks: {:?}", n.blocks);
        let calls: std::vec::Vec<&str> = n.calls.iter().map(|c| &text[c.range.start as usize..c.range.end as usize]).collect();
        assert_eq!(calls, ["_serde::__require_serde_not_serde_core!()"]);
    }

    /// The other attribute shapes real expansions write before a block's item: alloy's `sol!`
    /// (alloy-sol-macro-expander 1.7.3 src/expand/mod.rs:931) writes `#[doc(hidden)]
    /// #[allow(dead_code)] type UnderlyingSolTuple<'a> = ..;` and `#[automatically_derived]
    /// #[doc(hidden)] impl ..`; serde's Deserialize writes `#[allow(non_camel_case_types)]
    /// #[doc(hidden)] enum __Field { .. }` and `#[doc(hidden)] struct __FieldVisitor;` in the
    /// body of `fn deserialize`. Nested groups, a call and a brace group inside an attribute
    /// are the attribute's too. An inner attribute (`#![inner(z)]`) is the block's: the
    /// Reference, "Attributes", "Inner attributes" are written only at the start of a block
    /// (rustc: "an inner attribute is not permitted following an outer attribute"), so it
    /// stands first and the first item's text starts after it.
    #[test]
    fn every_attribute_shape_keeps_its_item() {
        let got = items("fn deserialize() { #![inner(z)] #[allow(non_camel_case_types)] #[doc(hidden)] enum __Field { __field0, __ignore } #[doc(hidden)] struct __FieldVisitor; #[automatically_derived] #[doc(hidden)] impl A for __Field {} #[doc(hidden)] #[allow(dead_code)] type UnderlyingSolTuple<'a> = (u8,); #[cfg_attr(feature = \"x\", derive(Clone, PartialEq), repr(C))] pub(crate) struct P(u8); #[doc = concat!(\"a\", \"b\")] #[x(y = { impl Not for Counted {} })] fn after() {} let v = 1; #[cfg(test)] { v } }");
        let kinds: std::vec::Vec<_> = got.iter().map(|g| g.0).collect();
        use NestedKind::*;
        assert_eq!(kinds, [Enum, Struct, Impl, TypeAlias, Struct, Fn], "{got:?}");
        assert!(got[0].2.starts_with("#[allow(non_camel_case_types)] #[doc(hidden)] enum __Field") && got[0].2.ends_with("__ignore }"), "{}", got[0].2);
        assert_eq!(got[1].2, "#[doc(hidden)] struct __FieldVisitor;");
        assert_eq!(got[2].2, "#[automatically_derived] #[doc(hidden)] impl A for __Field {}");
        assert_eq!(got[4].2, "#[cfg_attr(feature = \"x\", derive(Clone, PartialEq), repr(C))] pub(crate) struct P(u8);");
        assert!(got[5].2.starts_with("#[doc = concat!(") && got[5].2.ends_with("fn after() {}"), "{}", got[5].2);
        assert!(got.iter().all(|g| g.1 == 0), "every item is the body's own block's: {got:?}");
    }

    /// The Reference, "Generic parameters", "Const generics": a const argument may be "a block
    /// expression". Such a brace group before the item's body does not end the item.
    #[test]
    fn a_braced_const_argument_does_not_end_an_item() {
        let got = items("fn f() { impl Tr<{ N }> for X { fn m() {} } impl<const M: usize> Two<{ M }, u8> for A<{ M + 1 }> where B<{ M }>: Sized {} struct S<const K: usize = { 3 }>; fn g() -> A<{ 2 }> { loop {} } struct Last {} }");
        let texts: std::vec::Vec<&str> = got.iter().map(|g| g.2).collect();
        assert_eq!(
            texts,
            [
                "impl Tr<{ N }> for X { fn m() {} }",
                "impl<const M: usize> Two<{ M }, u8> for A<{ M + 1 }> where B<{ M }>: Sized {}",
                "struct S<const K: usize = { 3 }>;",
                "fn g() -> A<{ 2 }> { loop {} }",
                "struct Last {}",
            ]
        );
    }

    /// A call's whole range: through the bracket closing its arguments, never the `;` after it;
    /// a call in an expression is listed as one at a statement's start is.
    #[test]
    fn a_statement_call_has_its_whole_range() {
        let text = "fn f() { a::b!{ impl G for H {} } c!(1, (2)); let x = d!(); e![x]; }";
        let n = scan(text, blaze_own::testing::heap().alloc());
        let calls: std::vec::Vec<&str> = n.calls.iter().map(|c| &text[c.range.start as usize..c.range.end as usize]).collect();
        assert_eq!(calls, ["a::b!{ impl G for H {} }", "c!(1, (2))", "d!()", "e![x]"]);
        let expr: std::vec::Vec<bool> = n.calls.iter().map(|c| c.expr).collect();
        assert_eq!(expr, [false, false, true, false], "only `d!()` stands in an expression");
    }

    /// tempo's `let read = tokio::select! { .. };` (crates/zones/node/tests/it/utils/network.rs
    /// :516; the expansion writes `{ mod __tokio_select_util { .. } .. }`) and reth's
    /// `let n = with_adapter!(f, |A| { .. })` (crates/trie/db/src/lib.rs:44 writes `{ type $A =
    /// ..; $body }`): a call in an expression, in parens, after `::` or `$crate` is listed under
    /// the innermost block, with its path from its first word. The Reference, "Statements",
    /// "Item declarations": "Declaring an item within a statement block restricts its scope to
    /// the block containing the statement", wherever the block expression stands. The negative
    /// twin: a `!` after a keyword, `x != y`, a type's single `:`, a `$` before another word, a
    /// call inside another call's arguments, and a call in the item's header are not listed.
    /// Expected: the two vectors below; without the expression arms the first is `[]`.
    #[test]
    fn a_call_in_an_expression_is_listed_under_its_block() {
        let heap = blaze_own::testing::heap();
        let paths = |text: &str| -> std::vec::Vec<(u32, std::string::String)> {
            let n = scan(text, heap.alloc());
            assert_eq!(n.end, NestedEnd::Whole, "{text}");
            n.calls.iter().map(|c| (c.block, std::string::String::from(&text[c.path.start as usize..c.path.end as usize]))).collect()
        };
        let s = std::string::String::from;
        assert_eq!(
            paths("fn f() { let read = tokio::select! { _ = a => 1 }; let n = with_adapter!(f, |A| { 1 }); g(::dep::m!(), [$crate::k!()]); { let y: u8 = h!(); } }"),
            [(0, s("tokio::select")), (0, s("with_adapter")), (0, s("::dep::m")), (0, s("$crate::k")), (1, s("h"))]
        );
        assert_eq!(paths("fn f() -> [u8; n!()] { if !(x) { return !y; } let b = x != y; let t: T = $crater!(); a!(b!(c)); }"), [(0, s("a"))]);
    }

    /// tempo crates/consensus/src/follow/executor/actor.rs:325: `#[cfg(feature = "fuzz")] let
    /// details = serde_json::json!({ .. });`. The Reference, "Statements": a statement's outer
    /// attributes apply to the whole statement, so an expression call carries them
    /// ([`super::NestedCall::attrs`]), in a `let`, an expression statement and one starting
    /// with a group or an operator. The twin: a call in a statement with no attribute, a
    /// statement call (its path holds its own), and a call after an inner attribute of the
    /// block (`#![..]` is the block's, no statement's) carry none. Without the field's arms
    /// every call below has `""`. Prints nothing.
    #[test]
    fn an_expression_call_carries_its_statements_outer_attributes() {
        let heap = blaze_own::testing::heap();
        let attrs = |text: &str| -> std::vec::Vec<(std::string::String, std::string::String)> {
            let n = scan(text, heap.alloc());
            assert_eq!(n.end, NestedEnd::Whole, "{text}");
            n.calls
                .iter()
                .map(|c| (std::string::String::from(&text[c.path.start as usize..c.path.end as usize]), std::string::String::from(&text[c.attrs.start as usize..c.attrs.end as usize])))
                .collect()
        };
        let s = |a: &str, b: &str| (std::string::String::from(a), std::string::String::from(b));
        let cfg = "#[cfg(feature = \"fuzz\")]";
        assert_eq!(
            attrs("fn f() { #[cfg(feature = \"fuzz\")] let d = serde_json::json!({ \"h\": 1 }); #[cfg(feature = \"fuzz\")] #[allow(x)] g(a::m!()); #[cfg(feature = \"fuzz\")] (b!(), 1); #[cfg(feature = \"fuzz\")] *p = c!(); }"),
            [s("serde_json::json", cfg), s("a::m", "#[cfg(feature = \"fuzz\")] #[allow(x)]"), s("b", cfg), s("c", cfg)]
        );
        assert_eq!(
            attrs("fn f() { let d = serde_json::json!({}); #[cfg(x)] s!(); { #![allow(x)] let e = t!(); } }"),
            [s("serde_json::json", ""), s("s", ""), s("t", "")]
        );
        // A statement call's own outer attributes stay in `range` while `path` starts at the path.
        let stmt_attr = "fn f() { #[cfg(x)] s!(); }";
        let n = scan(stmt_attr, heap.alloc());
        assert_eq!(&stmt_attr[n.calls[0].path.start as usize..n.calls[0].path.end as usize], "s");
        assert_eq!(&stmt_attr[n.calls[0].range.start as usize..n.calls[0].range.end as usize], "#[cfg(x)] s!()");
    }

    /// tokio 1.53.3 macros/select.rs: the entry arm expands to `$crate::select!(@{ .. })`, and
    /// the body lowering keeps `$crate` as written in an expansion's text, where the names
    /// library writes `crate`. Both must list the call at the same place, with its path from
    /// the `$` (or from its outer attributes); a `$` before another word starts no listed call,
    /// and a `$crate` call in expression position is listed as an expression call (`expr`).
    /// Prints nothing; without the `$crate` arm
    /// the first assertion fails with `[]` for the lowered text.
    #[test]
    fn a_dollar_crate_statement_call_is_listed_as_its_crate_spelling_is() {
        let heap = blaze_own::testing::heap();
        let lowered = "{ $crate :: select ! (@ { start = 0 ; () } _ = f => {}) \n}";
        let rendered = "{ crate :: select ! (@ { start = 0 ; () } _ = f => {}) \n}";
        let paths = |text: &str| -> std::vec::Vec<(u32, u32, u32)> {
            let n = scan(text, heap.alloc());
            assert_eq!(n.end, NestedEnd::Whole, "{text}");
            n.calls.iter().map(|c| (c.block, c.range.start, c.range.end - c.range.start)).collect()
        };
        let got = paths(lowered);
        let start = lowered.find('$').expect("a `$`") as u32;
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!((got[0].0, got[0].1), (0, start));
        assert_eq!(&lowered[got[0].1 as usize..(got[0].1 + got[0].2) as usize], "$crate :: select ! (@ { start = 0 ; () } _ = f => {})");
        // The same call at the same block and ordinal in the library's spelling.
        assert_eq!(paths(rendered).len(), 1);
        let attr = "{ #[allow(unreachable_code)] $crate::count!(_ _) ; let x = $crate::m!(); $crater!(); }";
        let n = scan(attr, heap.alloc());
        let paths: std::vec::Vec<&str> = n.calls.iter().map(|c| &attr[c.path.start as usize..c.path.end as usize]).collect();
        assert_eq!(paths, ["$crate::count", "$crate::m"], "`$crater` is not listed; an attributed statement call's `path` starts after its attributes");
        assert!(
            n.calls.iter().map(|c| &attr[c.range.start as usize..c.range.end as usize]).eq(["#[allow(unreachable_code)] $crate::count!(_ _)", "$crate::m!()"]),
            "the statement call's `range` keeps its attributes"
        );
    }

    /// `may_declare` is a superset of "writes an item": true for an item word or any macro call
    /// a text makes (written `m!(..)`, a passed-in `$m!(..)`, `$m!$args`), false for a text of
    /// expressions alone (alloc's `vec!` rules; `!x`, `a != b`). Prints nothing.
    #[test]
    fn a_text_may_declare_only_by_an_item_word_or_a_call() {
        for yes in ["mod m {}", "($e:expr) => { impl A for B {} }", "() => { $crate::m!() }", "($m:path) => { $m!(1) }", "($m:path, $a:tt) => { $m ! $a }"] {
            assert!(super::may_declare(yes), "{yes}");
        }
        // A call through a repeated path: evm2's `for_each_spec!` (no item word; the `!` follows
        // the repetition), and a path repeated with a `::` separator. Both were false.
        for yes in ["([$($x:tt)*] $($m:tt)+) => { $($m)+! { [$($x)*] A a, B b, } }", "($($s:ident)::+) => { $($s)::+!() }"] {
            assert!(super::may_declare(yes), "a call through a repeated path: {yes}");
        }
        // Controls: a repetition that no `!` follows, and one with a `,` separator.
        for no in ["($($e:expr),*) => { 0 $(+ $e)* }", "($($e:expr),*) => { [$($e),*] }"] {
            assert!(!super::may_declare(no), "{no}");
        }
        for no in ["() => { $crate::vec::Vec::new() }", "($e:expr) => { if !$e { return x != y; } }", "1", "// mod m {}\n\"impl\""] {
            assert!(!super::may_declare(no), "{no}");
        }
    }

    /// The Reference, "Macros by example", "Hygiene": `$crate` names the defining crate, so a
    /// `$crate::a::m!` call names one definition, and the text declares what that one does.
    /// alloc's `format!` rules (as pinned): the one call asked, by its segments after `$crate`;
    /// answered "declares nothing", the text declares nothing. The twin: the same callee
    /// answered "may declare" makes the text declare, and so does `may_declare`, which asks no
    /// callee. A call by a plain name (resolved where the macro is called), through a
    /// metavariable, or beside an item word declares whatever the callee says. Prints nothing.
    #[test]
    fn a_crate_path_call_declares_what_its_callee_declares() {
        let format = "($($arg:tt)*) => { $crate::__export::must_use({ let res = $crate::fmt::format($crate::__export::format_args!($($arg)*)); res }) }";
        let mut asked: std::vec::Vec<std::vec::Vec<&str>> = std::vec::Vec::new();
        let declares = super::may_declare_through(format, &mut |path| {
            asked.push(path.to_vec());
            false
        });
        assert!(!declares, "a `format!` whose callee writes nothing writes nothing");
        assert_eq!(asked, [std::vec!["__export", "format_args"]], "only the call is asked, by its path after `$crate`");
        assert!(super::may_declare_through(format, &mut |_| true), "the twin: a callee that may write an item");
        assert!(super::may_declare(format), "unresolved, the call may write anything");
        let fragment = "($a:tt) => { $crate::m! $a }";
        assert!(!super::may_declare_through(fragment, &mut |path| path != ["m"]), "`$crate::m! $a` asks `m`");
        for anyway in ["() => { inner!() }", "($m:ident) => { $m!() }", "() => { $crate::a::b!(); struct S; }"] {
            assert!(super::may_declare_through(anyway, &mut |_| false), "{anyway}");
        }
    }

    #[test]
    fn an_unclosed_body_is_not_used() {
        assert_eq!(scan("fn f() { impl A for B {", blaze_own::testing::heap().alloc()).end, NestedEnd::Unbalanced);
        assert_eq!(scan("fn f() { } }", blaze_own::testing::heap().alloc()).end, NestedEnd::Unbalanced);
    }

    /// A trait declared in a block makes its block a module of the names library, alone (no
    /// impl beside it) as with its impl (core's `Write::write_fmt` shape): the Reference,
    /// "Statements", "Item declarations": "Declaring an item within a statement block
    /// restricts its scope to the block containing the statement." A `fn` alone makes none.
    /// Prints nothing; fails with "a block's trait makes no module" without `Trait` in
    /// `NestedKind::makes_module`.
    #[test]
    fn a_trait_in_a_block_makes_a_module() {
        let alone = "fn f() { trait T { fn m(&self) -> u8 { 1 } } 0u8.m(); }";
        let got = items(alone);
        assert_eq!(got, [(NestedKind::Trait, 0, "trait T { fn m(&self) -> u8 { 1 } }")]);
        assert!(scan(alone, blaze_own::testing::heap().alloc()).makes_module(), "a block's trait makes no module");
        let write_fmt = "fn write_fmt(&mut self, args: Arguments<'_>) -> Result { trait SpecWriteFmt { fn spec_write_fmt(self, args: Arguments<'_>) -> Result; } impl<W: Write + ?Sized> SpecWriteFmt for &mut W { fn spec_write_fmt(self, args: Arguments<'_>) -> Result { write(self, args) } } self.spec_write_fmt(args) }";
        let kinds: std::vec::Vec<NestedKind> = items(write_fmt).iter().map(|i| i.0).collect();
        assert_eq!(kinds, [NestedKind::Trait, NestedKind::Impl]);
        // Nightly core `Iterator::advance_by` shape: `const trait` + `const impl` inside a body.
        let advance_by = "fn advance_by(&mut self, n: usize) { const trait SpecAdvanceBy { fn spec_advance_by(&mut self, n: usize); } const impl<I> SpecAdvanceBy for I { default fn spec_advance_by(&mut self, n: usize) {} } const unsafe trait UnsafeConst {} unsafe const trait ConstUnsafe {} self.spec_advance_by(n); }";
        assert!(items(advance_by).iter().map(|i| i.0).eq([NestedKind::Trait, NestedKind::Impl, NestedKind::Trait, NestedKind::Trait]));
        assert!(scan(advance_by, blaze_own::testing::heap().alloc()).makes_module(), "a block's const trait makes no module");
        assert!(!scan("fn f() { fn g() {} g() }", blaze_own::testing::heap().alloc()).makes_module());
    }

    /// A local fn whose own body declares a `mod` (std's `init` > `reset_sigpipe` >
    /// `#[cfg(..)] { mod sigpipe { .. } }`) writes its block: the fn is then an item of that
    /// block's module. Two deep too; a local fn whose body writes nothing, and a `const`
    /// without a brace group, do not.
    #[test]
    fn a_local_fn_whose_body_writes_writes_its_block() {
        let heap = blaze_own::testing::heap();
        let init = "unsafe fn init(s: u8) { reset(s); unsafe fn reset(s: u8) { #[cfg(all())] { mod sigpipe { pub const DEFAULT: u8 = 0; } match s { sigpipe::DEFAULT => {} _ => {} } } } }";
        let n = scan(init, heap.alloc());
        assert_eq!(n.end, NestedEnd::Whole);
        assert!(!n.makes_module(), "the mod is the local fn's, not init's");
        assert_eq!(n.items.len(), 1);
        assert!(n.items[0].body_writes && n.items[0].writes(), "a local fn's block mod does not write its block");
        assert!(n.writes());
        let deep = "fn a() { fn b() { fn c() { m!(); } } }";
        assert!(scan(deep, heap.alloc()).writes(), "a statement call two bodies deep writes nothing");
        let plain = "fn a() { fn b() -> u8 { 1 } const K: u8 = 1; b() + K }";
        let n = scan(plain, heap.alloc());
        assert!(!n.writes() && n.items.iter().all(|i| !i.body_writes));
    }

    /// D189, point 3, the text's part of `MacroEffect`: alloc's `format!` (as pinned) asks its
    /// one `$crate` call and, answered NONE, is NONE; answered "emits", it emits. Its own words:
    /// `impl` emits (twin: `-> u8`), a `derive` attribute emits (twin: `#[allow(..)]`), a
    /// `#[$m]` emits; `use` and `macro_rules!` bind at top (twin: `let`); a plain-name call and
    /// a metavariable's call are ANY whatever the callee says. Prints nothing.
    #[test]
    fn a_definition_s_effect_is_its_words_and_its_crate_calls() {
        use super::{MacroEffect, effect_through};
        let format = "($($arg:tt)*) => { $crate::__export::must_use({ $crate::fmt::format($crate::__export::format_args!($($arg)*)) }) }";
        let mut asked: std::vec::Vec<std::vec::Vec<&str>> = std::vec::Vec::new();
        let none = effect_through(format, &mut |path| {
            asked.push(path.to_vec());
            MacroEffect::NONE
        });
        assert_eq!(none, MacroEffect::NONE);
        assert_eq!(asked, [std::vec!["__export", "format_args"]]);
        let emits = MacroEffect { emits_surface: true, binds_at_top: false };
        assert_eq!(effect_through(format, &mut |_| emits), emits, "the twin: a callee that emits");
        let words: [(&str, MacroEffect); 8] = [
            ("() => { impl Tr for X {} }", emits),
            ("() => { fn f() -> u8 { 0 } }", MacroEffect::NONE),
            ("() => { #[derive(Clone)] struct S; }", emits),
            ("() => { #[allow(dead_code)] struct S; }", MacroEffect::NONE),
            ("($(#[$m:meta])*) => { $(#[$m])* struct S; }", emits),
            ("($p:path) => { use $p as format; }", MacroEffect { emits_surface: false, binds_at_top: true }),
            ("() => { macro_rules! inner { () => {} } }", MacroEffect { emits_surface: false, binds_at_top: true }),
            ("() => { let x = 1; x }", MacroEffect::NONE),
        ];
        for (text, want) in words {
            assert_eq!(effect_through(text, &mut |_| MacroEffect::NONE), want, "{text}");
        }
        for any in ["() => { inner!() }", "($m:ident) => { $m!() }", "([$($x:tt)*] $($m:tt)+) => { $($m)+! { [$($x)*] } }"] {
            assert_eq!(effect_through(any, &mut |_| MacroEffect::NONE), MacroEffect::ANY, "{any}");
        }
    }

    /// D189, point 1: each trigger of `surface_by_text`, each beside its twin that differs by
    /// the trigger alone. An `impl` in item position (twin: the same words in a call's input,
    /// a string and a comment, which are the surface pass's to read through the call); an
    /// extern block (twin: an `extern "C" fn` and an `extern crate`, names of the block
    /// alone); every attribute named as emitting (twin: the inert ones, tool attributes
    /// included); a `cfg_attr`, which may expand to a derive; a local fn's, a block `mod`'s and
    /// a trait's own text holding one (twin: the same items holding a plain struct); a body
    /// that does not parse. A `macro_rules!` is not read inside. Prints nothing.
    #[test]
    fn a_body_is_surface_by_its_text_only_for_what_leaves_it() {
        let heap = blaze_own::testing::heap();
        let surface = |text: &str| {
            let n = scan(text, heap.alloc());
            n.surface_by_text
        };
        assert!(surface("fn f() { impl Tr for X {} }"), "an impl in item position");
        assert!(surface("fn f() { #[cfg(x)] unsafe impl<T> Tr for X<T> {} }"), "an attributed, qualified impl");
        for twin in ["fn f() { m!(impl Tr for X {}); }", "fn f() { let s = \"impl Tr for X {}\"; }", "fn f() { // impl Tr for X {}\n }"] {
            assert!(!surface(twin), "no impl in item position: {twin}");
        }
        assert!(surface("fn f() { extern \"C\" { fn g(); } }"), "an extern block");
        for twin in ["fn f() { extern \"C\" fn g() {} }", "fn f() { extern crate alloc; }"] {
            assert!(!surface(twin), "a name of the block alone: {twin}");
        }
        for attr in [
            "#[derive(Clone)] struct S;",
            "#[my_attr] fn g() {}",
            "#[tokio::main] async fn g() {}",
            "#[macro_export] macro_rules! m { () => {} }",
            "#[no_mangle] extern \"C\" fn g() {}",
            "#[unsafe(no_mangle)] extern \"C\" fn g() {}",
            "#[export_name = \"g\"] fn g() {}",
            "#[used] static S: u8 = 0;",
            "#[lang = \"sized\"] trait Sized {}",
            "#[panic_handler] fn p(_: &PanicInfo) -> ! { loop {} }",
            "#[global_allocator] static A: Alloc = Alloc;",
            "#[cfg_attr(feature = \"serde\", derive(Serialize))] struct S;",
            "#[allow(dead_code)] #[derive(Debug)] struct S;",
        ] {
            let text = std::format!("fn f() {{ {attr} }}");
            assert!(surface(&text), "an emitting attribute: {attr}");
        }
        for inert in [
            "#[allow(dead_code)] struct S;",
            "#[inline] fn g() {}",
            "#[doc = concat!(\"a\", \"b\")] #[must_use] fn g() -> u8 { 0 }",
            "#[rustfmt::skip] #[cfg(test)] fn g() {}",
            "#[repr(C)] #[derive_not_here] struct S;",
            "macro_rules! m { () => { impl Tr for X {} } }",
            "struct S; enum E { A } trait T { fn f(&self); }",
        ] {
            let text = std::format!("fn f() {{ {inert} }}");
            let emits = inert.contains("derive_not_here");
            assert_eq!(surface(&text), emits, "inert unless an attribute is not: {inert}");
        }
        assert!(surface("fn f() { fn g() { impl Tr for X {} } }"), "a local fn's body");
        assert!(surface("fn f() { mod m { #[derive(Clone)] struct S; } }"), "a block mod's items");
        assert!(surface("fn f() { trait T { fn d(&self) { impl Tr for X {} } } }"), "a trait's default body");
        assert!(surface("const _: () = { use serde as _serde; impl _serde::Serialize for S { } };"), "serde's derive block");
        for twin in ["fn f() { fn g() { struct S; } }", "fn f() { mod m { struct S; } }", "fn f() { trait T { fn d(&self) { struct S; } } }"] {
            assert!(!surface(twin), "a plain item inside: {twin}");
        }
        let n = scan("fn f() { impl Tr for X {} struct S; }", heap.alloc());
        assert_eq!(n.items.iter().map(|i| i.surface).collect::<std::vec::Vec<_>>(), [true, false], "the bit is the item's own");
        let open = scan("fn f() { struct S; ", heap.alloc());
        assert!(open.end == NestedEnd::Unbalanced && open.surface_by_text, "a body that does not parse");
    }

    #[test]
    fn std_expr_macros_table_is_sorted_and_digest_body_blocks_classifies_soundly() {
        assert!(super::STD_EXPR_MACROS.windows(2).all(|w| w[0] < w[1]), "STD_EXPR_MACROS must be strictly sorted");
        for &m in super::STD_EXPR_MACROS.iter() {
            assert!(super::is_std_expr_macro(m), "{m}");
        }
        assert!(!super::is_std_expr_macro("include"));
        assert!(!super::is_std_expr_macro("include_str"));
        assert!(!super::is_std_expr_macro("my_macro"));

        let shape = |text: &str| -> (bool, std::vec::Vec<u8>) {
            let mut buf = std::vec::Vec::new();
            let whole = super::digest_body_blocks(text, blaze_own::testing::heap().alloc(), &mut |bytes| buf.extend_from_slice(bytes));
            (whole, buf)
        };

        // Bare std expr macro body edits produce identical shape with whole=false.
        let (w1, s1) = shape("#[test]\nfn t() { let x = 1; assert_eq!(x, 1); println!(\"hi {}\", x); }");
        let (w2, s2) = shape("#[test]\nfn t() { let x = 99; assert_eq!(x, 99); println!(\"bye {} {}\", x, x + 1); }");
        assert!(!w1 && !w2, "bare std expr macros must not force whole=true");
        assert_eq!(s1, s2, "editing expressions inside assert_eq!/println! must keep shape equal");

        // Adding a non-block-writing `if` does not move the written-block shape.
        let (w3, s3) = shape("#[test]\nfn t() { if true { let y = 2; } assert_eq!(y, 2); println!(\"ok\"); }");
        assert!(!w3);
        assert_eq!(s1, s3, "non-written sub-block must not change written-block shape");

        // Switching assert_eq! arm from 2 args to 3 args (adds format_args! expansion block) MUST move shape.
        let (w4, s4) = shape("#[test]\nfn t() { let x = 1; assert_eq!(x, 1, \"msg\"); println!(\"hi {}\", x); }");
        assert!(!w4);
        assert_ne!(s1, s4, "changing assert_eq! from 2 to 3 args must move shape");

        // Moving assert_eq! into a nested block MUST move shape.
        let (w5, s5) = shape("#[test]\nfn t() { if true { assert_eq!(1, 1); } println!(\"hi\"); }");
        assert!(!w5);
        assert_ne!(s1, s5, "moving a call into a nested block must move shape");

        // Every non-std / qualified / raw / item-bearing macro call and inner item MUST move the
        // body-elided surface digest when edited, while editing ordinary statements outside them
        // keeps the digest equal (and unbalanced delimiters still force `whole = true`).
        for (same_a, same_b, moved) in [
            (
                "fn f() { let k = 1; std::assert_eq!(1, 1); }",
                "fn f() { let k = 2; std::assert_eq!(1, 1); }",
                "fn f() { let k = 1; std::assert_eq!(1, 2); }",
            ),
            (
                "fn f() { let k = 1; ::assert_eq!(1, 1); }",
                "fn f() { let k = 2; ::assert_eq!(1, 1); }",
                "fn f() { let k = 1; ::assert_eq!(1, 2); }",
            ),
            (
                "fn f() { let k = 1; r#assert_eq!(1, 1); }",
                "fn f() { let k = 2; r#assert_eq!(1, 1); }",
                "fn f() { let k = 1; r#assert_eq!(1, 2); }",
            ),
            (
                "fn f() { let k = 1; my_macro!(1); }",
                "fn f() { let k = 2; my_macro!(1); }",
                "fn f() { let k = 1; my_macro!(2); }",
            ),
            (
                "fn f() { let k = 1; assert_eq!(my_macro!(1), 1); }",
                "fn f() { let k = 2; assert_eq!(my_macro!(1), 1); }",
                "fn f() { let k = 1; assert_eq!(my_macro!(2), 1); }",
            ),
            (
                "fn f() { let k = 1; assert_eq!({ struct S; 1 }, 1); }",
                "fn f() { let k = 2; assert_eq!({ struct S; 1 }, 1); }",
                "fn f() { let k = 1; assert_eq!({ struct S; 2 }, 1); }",
            ),
            (
                "fn f() { let k = 1; fn helper() {} assert_eq!(1, 1); }",
                "fn f() { let k = 2; fn helper() {} assert_eq!(9, 9); }",
                "fn f() { let k = 1; fn helper2() {} assert_eq!(1, 1); }",
            ),
            (
                "fn f() { let k = 1; use foo::Bar; assert_eq!(1, 1); }",
                "fn f() { let k = 2; use foo::Bar; assert_eq!(9, 9); }",
                "fn f() { let k = 1; use foo::Baz; assert_eq!(1, 1); }",
            ),
            (
                "fn f() { let k = 1; #[cfg(test)] assert_eq!(1, 1); }",
                "fn f() { let k = 2; #[cfg(test)] assert_eq!(9, 9); }",
                "fn f() { let k = 1; #[cfg(unix)] assert_eq!(1, 1); }",
            ),
            (
                "fn f() { let k = 1; impl Tr for X {} }",
                "fn f() { let k = 2; impl Tr for X {} }",
                "fn f() { let k = 1; impl Tr for Y {} }",
            ),
        ] {
            let (wa, da) = shape(same_a);
            let (wb, db) = shape(same_b);
            let (wm, dm) = shape(moved);
            assert!(!wa && !wb && !wm, "balanced body must elide ordinary statements: {same_a}");
            assert_eq!(da, db, "ordinary statement edit outside item/macro must keep digest equal: {same_a}");
            assert_ne!(da, dm, "editing name-affecting construct must move digest: {moved}");
        }

        // Unbalanced delimiters MUST still force `whole = true` without emitting partial bytes.
        let (unbal_whole, unbal_buf) = shape("fn f() { assert_eq!(1, 1 ");
        assert!(unbal_whole, "unbalanced delimiters must force whole=true");
        assert!(unbal_buf.is_empty(), "returning true must not emit partial digest bytes");
    }

    /// `reqwest`'s `ClientBuilder::build` shape: `#[cfg(feature = "__native-tls")]` on a
    /// comma-terminated `match` arm (`TlsBackend::BuiltNativeTls(conn) => f(...),`) must not leak
    /// onto the following `#[cfg(feature = "__rustls")] TlsBackend::BuiltRustls(conn) => { .. }`
    /// arm, and `#[cfg(..)]` on a struct literal field must not leak across `,`. Conversely, a
    /// comma inside closure parameters (`#[cfg(x)] let f = |a, b| { .. };`) or inside a `match`
    /// arm's closure parameters (`#[cfg(x)] A => |a, b| { .. },`) must preserve `#[cfg(x)]`.
    #[test]
    fn match_arm_and_struct_field_commas_reset_outer_attributes() {
        let heap = blaze_own::testing::heap();
        let block_attrs = |text: &str| -> std::vec::Vec<std::string::String> {
            let n = scan(text, heap.alloc());
            assert_eq!(n.end, NestedEnd::Whole, "{text}");
            n.blocks.iter().map(|b| std::string::String::from(&text[b.attrs.start as usize..b.attrs.end as usize])).collect()
        };
        let s = std::string::String::from;

        let reqwest_shape = "\
fn build() {
    #[cfg(feature = \"http3\")]
    let h3 = |a, b| { vec![a, b] };
    #[cfg(feature = \"__tls\")]
    match tls {
        #[cfg(feature = \"__native-tls\")]
        A => { m1!(); }
        #[cfg(feature = \"__native-tls\")]
        B(c) => f(c),
        #[cfg(feature = \"__rustls\")]
        C(c) => {
            #[cfg(feature = \"http3\")]
            { vec![c] }
        }
        D => { m2!(); }
    }
    let out = Ok(ClientRef {
        #[cfg(feature = \"cookies\")]
        a: g(),
        #[cfg(feature = \"http3\")]
        b: { m3!() },
        c: { m4!() },
    });
}";
        assert_eq!(
            block_attrs(reqwest_shape),
            [
                s(""),                               // fn build
                s("#[cfg(feature = \"http3\")]"),    // closure body after `|a, b|`
                s("#[cfg(feature = \"__tls\")]"),    // match body
                s("#[cfg(feature = \"__native-tls\")]"), // arm A
                s("#[cfg(feature = \"__rustls\")]"), // arm C (NOT leaked `__native-tls`!)
                s("#[cfg(feature = \"http3\")]"),    // inner http3 block in arm C
                s(""),                               // arm D (unattributed)
                s(""),                               // ClientRef struct literal
                s("#[cfg(feature = \"http3\")]"),    // field b
                s(""),                               // field c (unattributed)
            ]
        );

        let closure_in_arm = "\
fn g() {
    match x {
        #[cfg(feature = \"off\")]
        A => |a, b| { m1!(a, b) },
        B => { m2!() },
    }
}";
        assert_eq!(
            block_attrs(closure_in_arm),
            [s(""), s(""), s("#[cfg(feature = \"off\")]"), s("")]
        );

        // Comma-terminated match arm before a `#[cfg(..)]` expression macro call (`unreachable!`).
        let match_call = "\
fn h() {
    match flag {
        false => a(),
        #[cfg(feature = \"x\")]
        true => b(),
        #[cfg(not(feature = \"x\"))]
        true => unreachable!(),
    };
}";
        let n = scan(match_call, heap.alloc());
        assert_eq!(n.calls.len(), 1);
        assert_eq!(&match_call[n.calls[0].attrs.start as usize..n.calls[0].attrs.end as usize], "#[cfg(not(feature = \"x\"))]");
    }

    #[test]
    fn format_args_comma_split_skips_literals_comments_and_delimiters() {
        // No top-level comma -> None / false even though the template contains `!`.
        assert_eq!(after_first_top_level_comma("csi!(\"{};{}H\")"), None);
        assert!(!may_declare_format_args("csi!(\"{};{}H\")"));

        // Nested commas inside parens/brackets/braces are skipped; trailing plain args do not declare.
        assert_eq!(after_first_top_level_comma("csi!(\"{};{}H\", 1), a, b"), Some(" a, b"));
        assert!(!may_declare_format_args("csi!(\"{};{}H\", 1), a, b"));
        assert_eq!(
            after_first_top_level_comma("concat!(row_select!(), \" tail\"), X = 1"),
            Some(" X = 1")
        );
        assert!(!may_declare_format_args("concat!(row_select!(), \" tail\"), X = 1"));

        // Commas and delimiters inside string, raw-string, char, byte-string literals and comments
        // must NOT split the template prematurely.
        assert_eq!(
            after_first_top_level_comma(r#"concat!("a, b", "{}"), { struct Local; 1 }"#),
            Some(" { struct Local; 1 }")
        );
        assert!(may_declare_format_args(r#"concat!("a, b", "{}"), { struct Local; 1 }"#));
        assert_eq!(
            after_first_top_level_comma("r#\"a, (\"#, { struct Local; 1 }"),
            Some(" { struct Local; 1 }")
        );
        assert!(may_declare_format_args("r#\"a, (\"#, { struct Local; 1 }"));
        assert_eq!(
            after_first_top_level_comma("/* , ( */ csi!(\"{}\"), { struct Local; 1 }"),
            Some(" { struct Local; 1 }")
        );
        assert!(may_declare_format_args("/* , ( */ csi!(\"{}\"), { struct Local; 1 }"));
        assert_eq!(
            after_first_top_level_comma("// , (\ncsi!(\"{}\"), foo!()"),
            Some(" foo!()")
        );
        assert!(may_declare_format_args("// , (\ncsi!(\"{}\"), foo!()"));
        assert_eq!(after_first_top_level_comma("',', a"), Some(" a"));
        assert!(!may_declare_format_args("',', a"));

        // Unbalanced delimiter conservatively checks the whole input.
        assert!(may_declare_format_args("foo(, { struct Local; 1 }"));
    }

    #[test]
    fn direct_macro_calls_in_heads_are_detected_and_scanned_without_false_positives() {
        let heap = blaze_own::testing::heap();
        assert!(super::has_writing_block("type A = [u8; make_len!()];"));
        assert!(super::has_writing_block("pub fn f(_: [u8; make_len!()]) {}"));
        assert!(super::adt_has_writing_block("pub struct T([u8; make_len!()]);"));
        assert!(super::adt_has_writing_block("pub struct R { pub n: usize = make_len!() }"));

        // Non-macro `!` forms and attribute macros must NOT trigger head scanning.
        assert!(!super::has_writing_block("pub fn f() -> !"));
        assert!(!super::has_writing_block("pub const X: bool = !true;"));
        assert!(!super::has_writing_block("pub const Y: bool = a != b;"));
        assert!(!super::has_writing_block("#[doc = concat!(\"a\", \"b\")] pub type Plain = [u8; 4];"));
        assert!(!super::adt_has_writing_block("#![allow(dead_code)] pub struct Plain { #[doc = concat!(\"x\", \"y\")] pub x: u8 }"));

        // `scan` records unbraced head calls in `head_calls` and marks `writes() == true`, while
        // ignoring attributes.
        let text = "#[doc = concat!(\"a\", \"b\")] type A = [u8; make_len!()];";
        let n = scan(text, heap.alloc());
        assert_eq!(n.end, NestedEnd::Whole);
        assert!(n.blocks.is_empty());
        assert!(n.calls.is_empty());
        assert_eq!(n.head_calls.len(), 1);
        assert_eq!(&text[n.head_calls[0].range.start as usize..n.head_calls[0].range.end as usize], "make_len!()");
        assert!(n.writes());

        // `digest_body_blocks` hashes direct head macro calls verbatim so editing them moves the digest.
        let mut buf_a = blaze_own::AVec::new_in(heap.alloc());
        let mut buf_b = blaze_own::AVec::new_in(heap.alloc());
        assert!(!super::digest_body_blocks(text, heap.alloc(), &mut |b| buf_a.extend_from_slice(b)));
        assert!(!super::digest_body_blocks(
            "#[doc = concat!(\"a\", \"b\")] type A = [u8; make_len!(1)];",
            heap.alloc(),
            &mut |b| buf_b.extend_from_slice(b),
        ));
        assert_ne!(buf_a.as_slice(), buf_b.as_slice(), "editing direct head macro call must move digest");
    }

    #[test]
    fn cfg_attrs_are_preserved_on_head_calls_and_adt_fields_and_filtered_to_cfg() {
        let heap = blaze_own::testing::heap();

        // Fn params: cfg(any()) stays on param 0 and clears before param 1.
        let fn_src = "fn f(#[allow(unused)] #[cfg(any())] _: [u8; missing!()], #[cfg(all())] _ok: [u8; make_len!()]) {}";
        let n = scan(fn_src, heap.alloc());
        assert_eq!(n.head_calls.len(), 2);
        assert_eq!(&fn_src[n.head_calls[0].attrs.start as usize..n.head_calls[0].attrs.end as usize], "#[allow(unused)] #[cfg(any())]");
        assert_eq!(&fn_src[n.head_calls[1].attrs.start as usize..n.head_calls[1].attrs.end as usize], "#[cfg(all())]");
        let mut cfgs = blaze_own::AString::new_in(heap.alloc());
        super::for_each_cfg_attr(fn_src, n.head_calls[0].attrs, heap.alloc(), |piece| match piece {
            super::CfgEmit::Lit(s) => cfgs.push_str(s),
            super::CfgEmit::Src(r) => cfgs.push_str(&fn_src[r.start as usize..r.end as usize]),
        });
        assert_eq!(cfgs.as_str(), "#[cfg(any())]\n");

        // `cfg_attr` with only non-gating payloads emits nothing; mixed/nested `cfg_attr` emits
        // ONLY the gating `cfg(...)` payload wrapped in its predicate(s), even past 16 levels.
        let render_cfg = |src: &str| {
            let mut out = blaze_own::AString::new_in(heap.alloc());
            super::for_each_cfg_attr(src, blaze_surface::Range { start: 0, end: src.len() as u32 }, heap.alloc(), |piece| match piece {
                super::CfgEmit::Lit(s) => out.push_str(s),
                super::CfgEmit::Src(r) => out.push_str(&src[r.start as usize..r.end as usize]),
            });
            out
        };
        assert_eq!(render_cfg("#[cfg_attr(all(), non_exhaustive)]").as_str(), "");
        assert_eq!(render_cfg("#[cfg_attr(all(), non_exhaustive, derive(Debug))]").as_str(), "");
        // Tool-qualified paths ending in `cfg` or `cfg_attr` are inert tool attributes, NOT builtin gates.
        assert_eq!(render_cfg("#[xtool::cfg(any())]").as_str(), "");
        assert_eq!(render_cfg("#[xtool::cfg_attr(all(), cfg(any()))]").as_str(), "");
        assert_eq!(render_cfg("#[cfg_attr(all(), xtool::cfg(any()))]").as_str(), "");
        assert_eq!(render_cfg("#[cfg_attr(all(), xtool::cfg_attr(all(), cfg(any())))]").as_str(), "");
        assert_eq!(render_cfg("#[::cfg(any())]").as_str(), "");
        assert_eq!(render_cfg("#[core::cfg(any())]").as_str(), "");
        assert_eq!(render_cfg("#[xtool::r#cfg(any())]").as_str(), "");
        assert_eq!(render_cfg("#[xtool::r#cfg_attr(all(), r#cfg(any()))]").as_str(), "");
        // Raw identifiers `r#cfg` and `r#cfg_attr` ARE valid builtin cfg gates.
        assert_eq!(render_cfg("#[r#cfg(any())]").as_str(), "#[cfg(any())]\n");
        assert_eq!(render_cfg("#[r#cfg_attr(all(), r#cfg(any()))]").as_str(), "#[cfg_attr(all(), cfg(any()))]\n");
        assert_eq!(render_cfg("#[cfg_attr(all(), r#cfg(any()))]").as_str(), "#[cfg_attr(all(), cfg(any()))]\n");
        assert_eq!(render_cfg("#[cfg_attr(all(), cfg(any()))]").as_str(), "#[cfg_attr(all(), cfg(any()))]\n");
        assert_eq!(
            render_cfg("#[cfg_attr(all(), non_exhaustive, cfg(any()), allow(dead_code))]").as_str(),
            "#[cfg_attr(all(), cfg(any()))]\n"
        );
        assert_eq!(
            render_cfg("#[cfg_attr(all(), non_exhaustive, cfg_attr(any(), derive(Clone), cfg(any())))]").as_str(),
            "#[cfg_attr(all(), cfg_attr(any(), cfg(any())))]\n"
        );
        // 20 nested `cfg_attr(all(), ...)` levels ending in `cfg(any())` must not be truncated.
        let mut deep = blaze_own::AString::new_in(heap.alloc());
        deep.push_str("#[");
        for _ in 0..20 {
            deep.push_str("cfg_attr(all(), ");
        }
        deep.push_str("cfg(any())");
        for _ in 0..20 {
            deep.push_str(")");
        }
        deep.push_str("]");
        let mut expected = blaze_own::AString::new_in(heap.alloc());
        expected.push_str(deep.as_str());
        expected.push_str("\n");
        assert_eq!(render_cfg(deep.as_str()).as_str(), expected.as_str());

        // Tuple struct fields: cfg(any()) stays on field 0 and clears on `,`.
        let tup_src = "struct T(#[cfg(any())] pub [u8; missing!()], [u8; make_len!()]);";
        let n = scan(tup_src, heap.alloc());
        assert_eq!(n.head_calls.len(), 2);
        assert_eq!(&tup_src[n.head_calls[0].attrs.start as usize..n.head_calls[0].attrs.end as usize], "#[cfg(any())]");
        assert_eq!(n.head_calls[1].attrs.start, n.head_calls[1].attrs.end);

        // Record struct fields: cfg(any()) on field 0 clears on `,`, and cfg(any()) on field 1 after a plain field is captured.
        let rec_src = "pub struct S { #[cfg(any())] pub a: Foo<u8, [u8; missing!()]>, b: [u8; make_len!()], #[cfg(any())] pub c: [u8; gone!()] }";
        let n = scan(rec_src, heap.alloc());
        assert_eq!(n.calls.len(), 3);
        assert_eq!(&rec_src[n.calls[0].attrs.start as usize..n.calls[0].attrs.end as usize], "#[cfg(any())]");
        assert_eq!(n.calls[1].attrs.start, n.calls[1].attrs.end);
        assert_eq!(&rec_src[n.calls[2].attrs.start as usize..n.calls[2].attrs.end as usize], "#[cfg(any())]");

        // Enum tuple variant with nested cfg on both variant and field.
        let enum_src = "pub enum E { #[cfg(any())] V(#[cfg(all())] [u8; missing!()]), B([u8; make_len!()]) }";
        let n = scan(enum_src, heap.alloc());
        assert_eq!(n.calls.len(), 2);
        assert_eq!(&enum_src[n.calls[0].attrs.start as usize..n.calls[0].attrs.end as usize], "#[cfg(any())]");
        assert_eq!(&enum_src[n.calls[0].elem_attrs.start as usize..n.calls[0].elem_attrs.end as usize], "#[cfg(all())]");
        assert_eq!(n.calls[1].attrs.start, n.calls[1].attrs.end);
        assert_eq!(n.calls[1].elem_attrs.start, n.calls[1].elem_attrs.end);

        // Generic param with cfg(any()).
        let gen_src = "struct G<#[cfg(any())] const N: usize = missing!(), const M: usize = make_len!()>;";
        let n = scan(gen_src, heap.alloc());
        assert_eq!(n.head_calls.len(), 2);
        assert_eq!(&gen_src[n.head_calls[0].attrs.start as usize..n.head_calls[0].attrs.end as usize], "#[cfg(any())]");
        assert_eq!(n.head_calls[1].attrs.start, n.head_calls[1].attrs.end);
    }

    #[test]
    fn digest_body_blocks_handles_past_u16_max_params_without_overflow() {
        let heap = blaze_own::testing::heap();
        let make = |cfg: &str| {
            let mut text = blaze_own::AString::new_in(heap.alloc());
            text.push_str("fn many(");
            for _ in 0..=usize::from(u16::MAX) {
                text.push_str("_: u8,");
            }
            text.push_str("#[cfg(");
            text.push_str(cfg);
            text.push_str(")] _: [u8; { matches!(0, 0) as usize }], _: [u8; 1]) { println!(); }");
            let mut buf = blaze_own::AVec::new_in(heap.alloc());
            let whole = super::digest_body_blocks(text.as_str(), heap.alloc(), &mut |bytes| {
                buf.extend_from_slice(bytes);
            });
            (whole, buf)
        };
        let (w_any, d_any) = make("any()");
        let (w_all, d_all) = make("all()");
        assert!(!w_any && !w_all, "scan-backed digest handles > u16::MAX params without bailing");
        assert_ne!(d_any.as_slice(), d_all.as_slice(), "changing #[cfg] past u16::MAX params must move digest");
    }

    #[test]
    fn textual_effect_tables_are_sorted() {
        assert!(super::NON_TEXTUAL_BUILTINS.windows(2).all(|w| w[0] < w[1]));
        assert!(super::TEXTUAL_INERT_ATTRS.windows(2).all(|w| w[0] < w[1]));
        assert!(super::BUILTIN_DERIVES.windows(2).all(|w| w[0] < w[1]));
    }

    #[test]
    fn textual_effect_classifies_real_world_and_adversarial_macros() {
        use super::{
            TextualEffect, call_input_may_emit_textual, is_non_textual_builtin, textual_effect_macro2,
            textual_effect_rules, textual_effect_rules_for,
        };

        // 1. ripgrep's `rgtest!`: only `#[test]`, `stringify!` inside fn body, `:ident` & `:expr`.
        let rgtest = r#"
            ($name:ident, $fun:expr) => {
                #[test]
                fn $name() {
                    let (dir, cmd) = crate::util::setup(stringify!($name));
                    $fun(dir, cmd);
                }
            };
        "#;
        assert_eq!(textual_effect_rules(rgtest), TextualEffect::Never);

        // 2. ripgrep's `eqnice!`: statement-position macro with `:expr` args at `PendingKw::None`
        // (`let` is not an item header, so `:expr` classifies conservatively as `IfInputMay`, and
        // `panic!` is inside the `if` body).
        let eqnice = r#"
            ($expected:expr, $got:expr) => {
                let expected = &*$expected;
                let got = &*$got;
                if expected != got {
                    panic!("mismatch: {:?} != {:?}", expected, got);
                }
            }
        "#;
        assert_eq!(textual_effect_rules(eqnice), TextualEffect::IfInputMay);

        // 3. libc's `s_no_extra_traits!`-style struct/union macro with `::core::prelude::v1::derive`,
        // `#[repr(C)]`, matched `$(#[$attr:meta])*`, and bare self-call.
        let libc_s = r#"
            ($(
                $(#[$attr:meta])*
                $pub:vis $t:ident $i:ident { $($field:tt)* }
            )*) => ($(
                s_no_extra_traits!(it: $(#[$attr])* $pub $t $i { $($field)* });
            )*);
            (it: $(#[$attr:meta])* $pub:vis struct $i:ident { $($field:tt)* }) => (
                #[repr(C)]
                #[::core::prelude::v1::derive(
                    ::core::clone::Clone,
                    ::core::marker::Copy,
                    ::core::fmt::Debug,
                )]
                $(#[$attr])*
                $pub struct $i { $($field)* }
            );
            (it: $(#[$attr:meta])* $pub:vis union $i:ident { $($field:tt)* }) => (
                #[repr(C)]
                #[::core::prelude::v1::derive(
                    ::core::clone::Clone,
                    ::core::marker::Copy,
                )]
                $(#[$attr])*
                $pub union $i { $($field)* }
                impl ::core::fmt::Debug for $i {
                    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                        f.debug_struct(::core::stringify!($i)).finish_non_exhaustive()
                    }
                }
            );
        "#;
        assert_eq!(
            textual_effect_rules_for("s_no_extra_traits", libc_s, false),
            (TextualEffect::IfInputMay, true),
        );
        assert!(!call_input_may_emit_textual("pub struct Foo { pub a: i32, pub b: [u8; 4] }"));
        assert!(!call_input_may_emit_textual("#[cfg(unix)] #[allow(dead_code)] pub struct Foo { pub a: i32 }"));
        assert!(call_input_may_emit_textual("#[my_attr_macro] pub struct Foo { pub a: i32 }"));
        assert!(call_input_may_emit_textual("#[derive(MyDerive)] pub struct Foo { pub a: i32 }"));
        assert!(call_input_may_emit_textual("pub struct Foo { pub a: [u8; make_len!()] }"));
        assert!(call_input_may_emit_textual("macro_rules! sneaky { () => {} }"));
        assert!(call_input_may_emit_textual("#[macro_use] mod inner;"));

        // 4. `cfg_if!` with `$crate::cfg_if!` self-calls and `$($tokens:tt)*` at brace depth 0.
        let cfg_if = r#"
            (
                if #[cfg( $($i_meta:tt)+ )] { $( $i_tokens:tt )* }
                $( else if #[cfg( $($ei_meta:tt)+ )] { $( $ei_tokens:tt )* } )*
                $( else { $( $e_tokens:tt )* } )?
            ) => {
                $crate::cfg_if! {
                    @__items () ;
                    (( $($i_meta)+ ) ( $( $i_tokens )* )),
                    $( (( $($ei_meta)+ ) ( $( $ei_tokens )* )), )*
                    $( (() ( $( $e_tokens )* )), )?
                }
            };
            (@__items ( $( ($($_:tt)*) , )* ) ; ) => {};
            (
                @__items ( $( ($($no:tt)+) , )* ) ;
                (( $( $($yes:tt)+ )? ) ( $( $tokens:tt )* )),
                $( $rest:tt , )*
            ) => {
                #[cfg(all( $( $($yes)+ , )? not(any( $( $($no)+ ),* )) ))]
                $crate::cfg_if! { @__temp_group $( $tokens )* }
                $crate::cfg_if! {
                    @__items ( $( ($($no)+) , )* $( ($($yes)+) , )? ) ;
                    $( $rest , )*
                }
            };
            (@__temp_group $( $tokens:tt )* ) => {
                $( $tokens )*
            };
        "#;
        assert_eq!(
            textual_effect_rules_for("cfg_if", cfg_if, false),
            (TextualEffect::IfInputMay, false),
        );
        // Without knowing `self_name`, `$crate::cfg_if!` is an unknown macro call → Always.
        assert_eq!(textual_effect_rules(cfg_if), TextualEffect::Always);
        // `cfg_if!` input with plain items is safe; with nested macro call inside `{ ... }` is NOT!
        assert!(!call_input_may_emit_textual("if #[cfg(unix)] { pub const A: i32 = 1; pub fn f() {} }"));
        assert!(call_input_may_emit_textual("if #[cfg(unix)] { emit_rules!(); }"));
        assert!(call_input_may_emit_textual("if #[cfg(unix)] { macro_rules! foo { () => {} } }"));

        // 5. Nested `macro_rules!` → Always.
        assert_eq!(
            textual_effect_rules("($name:ident) => { macro_rules! $name { () => {} } };"),
            TextualEffect::Always,
        );

        // 6. `#[macro_export] macro_rules!` inside a `fn` body → Always.
        assert_eq!(
            textual_effect_rules(
                "() => { fn f() { #[macro_export] macro_rules! sneaky { () => {} } } };"
            ),
            TextualEffect::Always,
        );

        // 7. `#[macro_use] mod` → Always (both direct and via `cfg_attr`).
        assert_eq!(
            textual_effect_rules("() => { #[macro_use] mod inner; };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("() => { #[cfg_attr(unix, macro_use)] mod inner; };"),
            TextualEffect::Always,
        );

        // 8. Attribute macro / proc-macro derive / unqualified derive at item position → Always.
        assert_eq!(
            textual_effect_rules("($name:ident) => { #[my_attr] fn $name() {} };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("($name:ident) => { #[derive(MyProcDerive)] struct $name; };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("($name:ident) => { #[derive(Clone)] struct $name; };"),
            TextualEffect::Always,
        );

        // 9. Macro call directly inside `impl { ... }` or `trait { ... }` → Always.
        assert_eq!(
            textual_effect_rules("($t:ident) => { impl $t { unknown_assoc!(); } };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("($t:ident) => { impl Tr for fn() { unknown_assoc!(); } };"),
            TextualEffect::Always,
        );

        // 10. Bare `$m:meta` transcribed as `#[$m]` (without `#[` in LHS) → Always.
        assert_eq!(
            textual_effect_rules("($m:meta, $name:ident) => { #[$m] fn $name() {} };"),
            TextualEffect::Always,
        );

        // 11. Self-call with nested `!` inside its own args (like `c_enum!`) → Always.
        let c_enum_like = r#"
            (@single $t:ident) => {
                c_enum! { @variant ty: c_enum!(@ty); }
            };
            (@ty) => { i32 };
        "#;
        assert_eq!(textual_effect_rules_for("c_enum", c_enum_like, false).0, TextualEffect::Always);

        // 12. `macro` 2.0 single-arm and multi-arm.
        assert_eq!(
            textual_effect_macro2(Some("$name:ident, $e:expr"), "#[inline] pub fn $name() -> i32 { $e }"),
            TextualEffect::Never,
        );
        assert_eq!(
            textual_effect_macro2(Some("$($it:item)*"), "$($it)*"),
            TextualEffect::IfInputMay,
        );
        assert_eq!(
            textual_effect_macro2(None, "($name:ident) => { pub fn $name() {} },"),
            TextualEffect::Never,
        );
        assert_eq!(
            textual_effect_macro2(Some("$name:ident"), "macro_rules! $name { () => {} }"),
            TextualEffect::Always,
        );

        // 13. Unbalanced / malformed rules or inputs → Always / true.
        assert_eq!(textual_effect_rules("($x:ident => { fn $x() {} }"), TextualEffect::Always);
        assert!(call_input_may_emit_textual("pub struct Foo { pub a: i32"));

        // 14. Non-leaf builtins (`assert!`, `panic!`, `unreachable!`, `debug_assert!`,
        // `assert_eq!`) expand to nested macro calls (`$crate::panic::*!`) and are NOT in
        // `NON_TEXTUAL_BUILTINS`; item-position calls to them → Always, while calls inside a
        // `fn` body (`rgtest!`) remain Never.
        for non_leaf in ["assert", "assert_eq", "debug_assert", "panic", "unreachable", "todo", "unimplemented", "format_args"] {
            assert!(!is_non_textual_builtin(non_leaf), "{non_leaf} must not be a leaf builtin");
        }
        for leaf in ["cfg", "column", "compile_error", "concat", "concat_bytes", "env", "file", "include_bytes", "include_str", "line", "module_path", "option_env", "stringify"] {
            assert!(is_non_textual_builtin(leaf), "{leaf} must be a leaf builtin");
        }
        assert_eq!(
            textual_effect_rules("($e:expr) => { ::core::assert!($e); };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("() => { ::core::panic!(\"boom\"); };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("() => { ::core::unreachable!(); };"),
            TextualEffect::Always,
        );
        // Bare `compile_error!` at item position could be locally shadowed → Always;
        // global `::core::compile_error!` → Never.
        assert_eq!(
            textual_effect_rules("() => { compile_error!(\"err\"); };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("() => { ::core::compile_error!(\"err\"); };"),
            TextualEffect::Never,
        );

        // 15. `:literal` (Rust 2018+) is AlwaysSafe (`core`'s `impl_atomic_primitive!`),
        // `:block` at item position is `IfInputMay` (`impl Foo $b`), and bare `$t:ty`/`$e:expr`
        // at item start (`$t;`) is `IfInputMay` while inside an `impl`/`const` header it is safe.
        assert_eq!(
            textual_effect_rules("($size:literal, $t:ty) => { #[cfg(target_pointer_width = $size)] impl Tr for $t {} };"),
            TextualEffect::Never,
        );
        assert_eq!(
            textual_effect_rules("($b:block) => { impl Foo $b };"),
            TextualEffect::IfInputMay,
        );
        assert_eq!(
            textual_effect_rules("($t:ty) => { $t; };"),
            TextualEffect::IfInputMay,
        );
        assert_eq!(
            textual_effect_rules("($e:expr) => { $e; };"),
            TextualEffect::IfInputMay,
        );
        assert_eq!(
            textual_effect_rules("($t:ty, $e:expr) => { const C: $t = $e; };"),
            TextualEffect::Never,
        );

        // 16. `#[macro_escape]` → Always; non-prelude 4-segment `::core::macros::builtin::test`
        // → Always, while 4-segment `::core::prelude::v1::test` → Never.
        assert_eq!(
            textual_effect_rules("() => { #[macro_escape] mod m {} };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("($name:ident) => { #[::core::macros::builtin::test] fn $name() {} };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("($name:ident) => { #[::core::prelude::v1::test] fn $name() {} };"),
            TextualEffect::Never,
        );
    }

    /// hyper@1.13.1 `src/body/incoming.rs:167-190`: `#[cfg(..)] Kind::Chan { len, rx } => { ready!(...) }`
    /// followed by `#[cfg(..)] Kind::H2 { data_done, .. } => { ready!(...) }` without a comma.
    /// Closing the struct-pattern `{ ... }` BEFORE `=>` must NOT clear the arm's `#[cfg(..)]`
    /// attributes before the arm body `{ ... }` opens; closing the arm body AFTER `=>` MUST
    /// end the arm so the next arm's `#[cfg(..)]` is read cleanly.
    #[test]
    fn match_arm_struct_pattern_preserves_cfg_attrs_on_arm_body_and_call() {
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
        let nested = scan(text, alloc);
        assert_eq!(nested.end, NestedEnd::Whole);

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
        let c0 = ready_calls.next().expect("first ready call");
        let c1 = ready_calls.next().expect("second ready call");
        assert!(ready_calls.next().is_none(), "expected exactly 2 `ready!` calls");
        let blk0 = nested.blocks.get(usize::try_from(c0.block).unwrap_or(usize::MAX)).expect("http1 block");
        let blk1 = nested.blocks.get(usize::try_from(c1.block).unwrap_or(usize::MAX)).expect("http2 block");
        assert_eq!(slice_of(blk0.attrs), "#[cfg(feature = \"http1\")]");
        assert_eq!(slice_of(blk1.attrs), "#[cfg(feature = \"http2\")]");

        // Expression-bodied arm after a struct pattern keeps `#[cfg(..)]` on the call itself.
        let inline_call = call_by_name("inline_ready").expect("inline_ready call");
        assert_eq!(slice_of(inline_call.attrs), "#[cfg(feature = \"inline_expr\")]");

        // Following un-gated arm must NOT inherit the previous arm's `#[cfg(..)]`.
        let live_call = call_by_name("live_call").expect("live_call call");
        assert_eq!(slice_of(live_call.attrs), "");
    }
}
