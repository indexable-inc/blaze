//! In-memory item signatures and bodies built from parser events.
//! Text ranges remain item-relative, including appended macro expansions.

pub mod asm;
pub mod block_uses;
pub mod by_name;
pub mod call_reads;
pub mod desugar;
pub mod expand;
mod feed;
pub mod fmt;
pub mod form;
pub mod lit;
pub mod machine;
pub mod mark_site;
mod resolve_local;
pub mod scope_origin;
pub mod super_let;
mod type_text;
pub mod view;

use blaze_own::{Alloc, cap::Vec};
use crate::scratch::{Guarded, guard};
pub use blaze_surface::{Edition, Range};
pub(crate) use crate::parser_edition;
pub use self::view::{
    BodyRange, Columns, FnResultError, Head, IsPatternExpr, TextAt, ZirBody, ZirBodyView, head,
};
pub use parser::{UnsafeHazard, UnsafeHazardSet};
pub use self::form::{
    CallableCapture, RowIdx as GenericParamIdx, RowIdx as ParamIdx, TypeParamVariance, UnsafeHazards,
};
pub use self::expand::{BodyCall, BodyOut, CallInput, CfgNotKnown, EXPANSION_BUDGET, EXPANSION_DEPTH, Expand, Expansion, Expansions, InputMarks, LocalForm, LocalMacro};
pub use self::form::{
    Arm, Attr, AttrMeta, BadRow, BinOp, BindAnn, BlockKind, Bound, BoundMods, CallArgLabel, CfgRead,
    Closure, ConstIdx, CoroutineKind, CoroutineSource, Diag, DiagKind, EffectEntry, EffectEntryKind,
    EffectRowRef, Expr, ExprId, Field, FieldInit, FieldPat, FloatTy, FmtArg, FmtPiece, FnMode,
    FormatArgs, GenericArg, GenericParam, InferredVariantPat, IntSuffix, IntTy, LangItem, List, Lit,
    LocalItem, LoopCost, LoopSource, MachineItem, MachineState, MachineTransition, MacroCall,
    MacroPlace, MatchSource, MethodCall, Mutbl, NONE, Name, NameIdx, Node, Param, ParamFlags, Pat,
    PatId, PathIdx, PathRef, RefinementPred, RowIdx, Scope, ScopeId, SegKind, Segment, SelfKind,
    Shape, Stmt, StmtId, StructBase, TyPat, TypeId, TypeRef, UintTy, UnOp, Unhandled, UnionLiteral, Variant,
    ViewClause, ViewField, ViewFieldKind, Vis, WherePred, Why,
};
pub use self::machine::Mode;
pub use self::type_text::{
    TypeTextRefused, lower_type_text, lower_type_text_expanding, lower_type_text_expanding_marked,
    lower_type_text_expanding_marked_with_extensions, lower_type_text_expanding_with_extensions,
    lower_type_text_with_extensions,
};

/// Syntactic context in which a single item's text is parsed.
///
/// Outside a trait, `fn` parameters always require a pattern before `:`
/// ([`parser::Reparser::top_level_item`]). Inside a `trait` block in Rust 2015, method
/// declarations may omit parameter names and write only types ([`parser::Reparser::trait_item`],
/// RFC 1685).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ItemContext {
    /// A top-level, module, `extern`, `impl`, or block-local item.
    #[default]
    TopLevel = 0,
    /// An associated item written inside a `trait { ... }` block.
    Trait = 1,
}

impl ItemContext {
    pub(crate) fn reparser(self) -> parser::Reparser {
        match self {
            ItemContext::TopLevel => parser::Reparser::top_level_item(),
            ItemContext::Trait => parser::Reparser::trait_item(),
        }
    }
}

/// What one name is in the value namespace at a body's module, as an identifier pattern sees
/// it (the Reference, "Identifier patterns": "Path patterns take precedence over identifier
/// patterns"; a binding may not shadow a static, a tuple struct or a tuple variant).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ValueName {
    /// Nothing a pattern cares about (no item, a fn, a local): the name binds.
    Nothing = 0,
    Const = 1,
    UnitStruct = 2,
    UnitVariant = 3,
    Static = 4,
    /// A tuple struct's or a tuple variant's constructor.
    TupleCtor = 5,
    /// Not known yet: the lowering finishes its pass and returns [`Need`] with the name's range.
    Need = 6,
}

impl ValueName {
    const fn code(self) -> u16 {
        match self {
            Self::Nothing => 0,
            Self::Const => 1,
            Self::UnitStruct => 2,
            Self::UnitVariant => 3,
            Self::Static => 4,
            Self::TupleCtor => 5,
            Self::Need => 6,
        }
    }

    /// A path pattern: the name is matched against, never bound.
    pub fn is_path(self) -> bool {
        matches!(self, ValueName::Const | ValueName::UnitStruct | ValueName::UnitVariant)
    }

    pub(crate) fn of_code(code: u16) -> Option<ValueName> {
        [
            ValueName::Nothing,
            ValueName::Const,
            ValueName::UnitStruct,
            ValueName::UnitVariant,
            ValueName::Static,
            ValueName::TupleCtor,
            ValueName::Need,
        ]
        .get(usize::from(code))
        .copied()
    }
}

/// The one question a body's lowering asks of the world: what `name`, one identifier, names in
/// the value namespace at the body's module, resolved exactly as a one-segment value path
/// written there (its `use`s, globs and the prelude included). Items declared in the body's own
/// blocks are the lowering's, asked before this. Every answer is in the body's read list
/// ([`ZirBodyView::value_reads`]).
pub trait ValueNames {
    fn value_name(&mut self, name: &str) -> ValueName;

    /// What `name`, an identifier pattern, is through the `use` declarations of the blocks
    /// around it (`uses`: innermost block first; `locals`: the names of those blocks' own
    /// items, which a `use` path may start with): `Some` when one of them binds the name in the
    /// value namespace (a named import, or a glob import whose module or enum holds it:
    /// `use E::*;` makes a pattern `A` the variant), `None` when none does, and
    /// `Some(ValueName::Need)` when the world cannot say yet. Asked before the block's item
    /// and the module ([`block_uses`], where the order's rule is quoted). The default is a
    /// world with no modules to import from (a fixture's): no `use` binds anything.
    fn value_name_by_uses(&mut self, view: &ZirBodyView<'_>, name: &str, uses: &[block_uses::BlockUse<'_>], locals: &[&str]) -> Option<ValueName> {
        let _ = (view, name, uses, locals);
        None
    }
}

/// A test fixture's world, with no module around the body: every name is [`ValueName::Nothing`].
/// A real caller answers from its module.
pub struct NoModule;

impl ValueNames for NoModule {
    fn value_name(&mut self, _: &str) -> ValueName {
        ValueName::Nothing
    }
}

/// Whether every answer `view`'s lowering read of `names` still holds: when one does not (a
/// name it bound is now a constant), the body is lowered again.
pub fn value_reads_hold(view: &ZirBodyView<'_>, names: &mut dyn ValueNames) -> Result<bool, TextAt> {
    // A read through a block's `use` is asked again with the block's `use`s, which takes an
    // allocator: [`block_uses::reads_hold`] asks both kinds.
    if view.value_reads.iter().any(|n| n.flags & block_uses::BY_USES != 0) {
        return Ok(false);
    }
    for read in view.value_reads() {
        let (name, answer) = read.map_err(TextAt::Row)?;
        if names.value_name(view.name_text(name)?) != answer {
            return Ok(false);
        }
    }
    Ok(true)
}

/// What a `cfg` atom is in the build: blaze-surface's cfg set, asked one atom at a time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CfgAnswer {
    Yes,
    No,
    /// Not known yet: the lowering finishes its pass and returns [`Need`].
    Need,
}

/// The build's cfg set. `name` is the atom's name, `value` its decoded string value
/// (unescaped via `parser::unescape`, with `\r\n` normalized to `\n`).
pub trait Cfg {
    fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer;

    /// The calling crate's `#![recursion_limit]` for nested macro calls.
    fn recursion_limit(&self) -> u32 {
        EXPANSION_DEPTH
    }

    /// Inherited from the enclosing crate when lowering an item slice.
    fn verification_enabled(&self) -> parser::VerificationEnabled {
        parser::VerificationEnabled::Disabled
    }

    /// Whether `#![feature(cfg_version)]` is enabled at the crate root (RFC 2523).
    /// Defaults to `false`, enforcing the unstable feature gate unless the crate opts in.
    fn cfg_version_enabled(&self) -> bool {
        false
    }
}

fn verification(text: &str, cfg: &dyn Cfg) -> parser::VerificationEnabled {
    if cfg.verification_enabled().is_enabled() {
        parser::VerificationEnabled::Enabled
    } else {
        crate::detect_verification_enabled(text)
    }
}

/// The outcome of a `cfg!` predicate (an expander host's `ExpandCx::cfg`) under `cfg`, the
/// cfg set the body is lowered under: the one home of that answer for every host. An atom
/// not known yet, or tokens that are no predicate, are refused by name, never guessed.
pub fn cfg_outcome(predicate: &blaze_expand::TokenStream<'_>, cfg: &mut dyn Cfg, alloc: Alloc<'_>) -> Result<bool, blaze_expand::HostError> {
    let refused = blaze_expand::HostError { ask: blaze_expand::HostAsk::Cfg, why: blaze_expand::HostWhy::Refused };
    let cfg_version = cfg.cfg_version_enabled();
    let mut atom = |name: &str, value: Option<&str>| match cfg.atom(name, value) {
        CfgAnswer::Yes => Ok(true),
        CfgAnswer::No => Ok(false),
        CfgAnswer::Need => Err(refused),
    };
    use blaze_expand::CfgPredicateError;
    blaze_expand::cfg_predicate_with_version(predicate, cfg_version, alloc, &mut atom).map_err(|error| match error {
        CfgPredicateError::Atom(cause) => cause,
        CfgPredicateError::Malformed { .. } | CfgPredicateError::NotTakesOne { .. }
        | CfgPredicateError::UnstableCfgVersion { .. } => refused,
    })
}

/// A lowering that met `cfg` atoms, or identifier patterns' names ([`ValueName::Need`]), not
/// known yet: their ranges, item-relative. Nothing else of the pass is kept.
#[derive(Debug)]
pub struct Need<'a> {
    pub atoms: crate::Guarded<'a, Vec<Range>>,
}

// Malformed input has no cfg or name whose answer could complete the pass.
fn refused_input<'a>(alloc: Alloc<'a>) -> Need<'a> {
    Need { atoms: crate::scratch::vector::<Range>(alloc).freeze() }
}

fn item_end<'a>(text: &str, alloc: Alloc<'a>) -> Result<u32, Need<'a>> {
    // NONE marks an absent offset in the head and an unopened machine frame.
    match u32::try_from(text.len()) {
        Ok(end) if end != NONE => Ok(end),
        Ok(_) | Err(_) => Err(refused_input(alloc)),
    }
}

/// Lowers one item's signature from its text (from its first attribute to its last token).
/// The text is parsed as an outline: a fn's body is never parsed, and the body of the item's
/// `fn`, or of an `impl`'s or a `trait`'s, is never lexed either ([`parser::LexedStr::new_outline`]:
/// one token for the whole body). The parser's words and each word's range are made in one
/// pass over the tokens, so the feed takes each step's range from that column
/// ([`feed::feed_input`]).
///
/// Returns an empty `Need` if the input cannot be represented by the parser.
pub fn lower_signature<'a, 't>(
    text: &'t str,
    edition: Edition,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_signature_in_context_with_scratch(text, edition, ItemContext::TopLevel, cfg, alloc, alloc)
}

/// [`lower_signature`] in an explicit [`ItemContext`] (e.g. [`ItemContext::Trait`] for
/// associated items of a trait, where Rust 2015 allows anonymous method parameters).
pub fn lower_signature_in_context<'a, 't>(
    text: &'t str,
    edition: Edition,
    context: ItemContext,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_signature_in_context_with_scratch(text, edition, context, cfg, alloc, alloc)
}

/// [`lower_signature`] separating the output allocator `alloc` (kept in [`ZirBody`]) from
/// `scratch` (used for temporary token/range columns and machine stacks, dropped before return).
pub fn lower_signature_with_scratch<'a, 's, 't>(
    text: &'t str,
    edition: Edition,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_signature_in_context_with_scratch(text, edition, ItemContext::TopLevel, cfg, alloc, scratch)
}

/// [`lower_signature_with_scratch`] in an explicit [`ItemContext`].
pub fn lower_signature_in_context_with_scratch<'a, 's, 't>(
    text: &'t str,
    edition: Edition,
    context: ItemContext,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_signature_in_context_with_extensions_and_scratch(
        text, edition, context, parser::Extensions::NONE, cfg, alloc, scratch,
    )
}

/// The parser's words of `lexed` (its tokens that are not trivia, then [`parser::Tokens::PAD`]
/// `EOF` words: [`parser::LexedStr::to_input`]'s) and each word's range in its text, in one
/// pass ([`parser::LexedStr::each_input_token`]).
pub(super) fn input_columns<'a>(
    lexed: &parser::LexedStr<'_>, pe: parser::Edition,
) -> (Guarded<'a, Vec<u32>>, Guarded<'a, Vec<Range>>) using alloc: Alloc<'a> {
    // Trivia has no input row. Grow beyond the initial reservation only for
    // tokens the lexer actually sends to the parser.
    let initial = lexed.len().min(1024);
    let mut words = guard(Vec::<u32>::with_capacity(initial + parser::Tokens::PAD), alloc);
    let mut ranges = guard(Vec::<Range>::with_capacity(initial), alloc);
    lexed.each_input_token(pe, &mut parser::Joiner::new(), |word, bytes, joins| {
        if joins {
            if let Some(last) = words.last_mut() {
                *last |= parser::JOINT;
            }
        }
        with alloc = alloc {
            words.push(word);
            // The text is under 4 GiB ([`lower_signature`]).
            ranges.push(Range::new(
                u32::try_from(bytes.start).unwrap_or(u32::MAX),
                u32::try_from(bytes.end).unwrap_or(u32::MAX),
            ));
        }
    });
    words.extend_from_slice(&[parser::Tokens::EOF_WORD; parser::Tokens::PAD]);
    (words, ranges)
}

/// Lowers one item's signature with the given Blaze syntax [`parser::Extensions`] enabled
/// (e.g. `Extensions::UNIQ.with(Extensions::RECORDS)` for `#![blaze::uniq]` and `#![blaze::records]`).
pub fn lower_signature_with_extensions<'a, 't>(
    text: &'t str,
    edition: Edition,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_signature_with_extensions_and_scratch(text, edition, extensions, cfg, alloc, alloc)
}

/// [`lower_signature_with_extensions`] separating output allocator `alloc` from temporary `scratch`.
pub fn lower_signature_with_extensions_and_scratch<'a, 's, 't>(
    text: &'t str,
    edition: Edition,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_signature_in_context_with_extensions_and_scratch(text, edition, ItemContext::TopLevel, extensions, cfg, alloc, scratch)
}

/// [`lower_signature_with_extensions_and_scratch`] in an explicit [`ItemContext`].
pub fn lower_signature_in_context_with_extensions_and_scratch<'a, 's, 't>(
    text: &'t str,
    edition: Edition,
    context: ItemContext,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    let end = item_end(text, alloc)?;
    // A copied macro item spells `$crate` as one word regardless of its syntax gates.
    let spelled = with alloc = scratch { spelled_words(text, edition) };
    if let Some(w) = spelled {
        return lower_signature_from_words(text, w.item_words(), edition, context, extensions, cfg, alloc, scratch);
    }
    let pe = parser_edition(edition);
    let lexed = parser::LexedStr::new_outline(pe, text);
    let (words, ranges) = with alloc = scratch { input_columns(&lexed, pe) };
    let mut m = machine::Machine::new_with_scratch(
        text, Mode::Signature, edition, extensions, verification(text, cfg), cfg, None, alloc, scratch,
    );
    let mut adapted = crate::scratch::vector::<u32>(scratch);
    let tokens = crate::syntax::item_tokens(&words, true, extensions, &mut adapted);
    let output = context.reparser().parse_outline(tokens.with_verification(m.verification()));
    feed::feed_input(&mut m, &output, ranges, end);
    m.finish()
}

/// Lowers one item's body with the given Blaze syntax [`parser::Extensions`] enabled
/// (e.g. `Extensions::UNIQ.with(Extensions::RECORDS)`).
pub fn lower_body_with_extensions<'a, 't>(
    text: &'t str,
    edition: Edition,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_text(text, None, edition, ItemContext::TopLevel, extensions, cfg, values, None, alloc)
}

/// Owns the parser words and ranges borrowed by the feed for a folded `$crate` item.
struct SpelledWords<'a> {
    words: blaze_expand::GuardedVec<'a, u32>,
    ranges: Guarded<'a, Vec<Range>>,
}

impl SpelledWords<'_> {
    fn item_words(&self) -> ItemWords<'_> {
        ItemWords { words: &self.words, ranges: &self.ranges }
    }
}

/// The parser's words of `text` when it spells `$crate`, `$crate` ONE word (a path root, as the
/// expander writes it: [`ItemWords`]), each word's range in `text`; `None` when `text` spells no
/// `$crate` (the parser's lexer reads it as written, the common case).
///
/// Who writes such a text: a body's lowering copies an item a macro call in the body wrote out
/// of the expansion's words (blaze-ladder front2 locals.rs `keep`, `frame.alloc_str(view.text_at
/// (..))`), and those words spell `$crate` (blaze-expand `body_words`; a module-level rendering
/// writes `crate` with a root mark instead). Lexed again by the parser's lexer, `$crate` is `$`
/// and `crate`, and a path `$crate::x` is no path: std's `thread_local_inner!` writes, inside a
/// closure of a const block of `OUTPUT_CAPTURE`'s initializer, `#[thread_local] static
/// __RUST_STD_INTERNAL_VAL: $crate::thread::local_impl::EagerStorage<..> = $crate::..::new(..);`,
/// whose `$` stopped the type, so the `=` was in an error node, not the static's own: the static
/// had "no initializer" (`sig::HAS_BODY` unset) and std's hello world stopped at "a fn or static
/// declared in a body with no body" (g204119; the copy is 219 bytes, the stop's range).
///
/// A `$` right before `crate` (no byte between) is folded into one `$crate` identifier token,
/// then the tokens are made words as an expansion's are (blaze-expand `parser_words`). A text
/// blaze-expand's lexer refuses (an unterminated literal) is `None` too: the parser's lexer then
/// reads it, and its error tokens are the parse's, exactly as for any text that does not lex.
fn spelled_words<'a>(text: &str, edition: Edition) -> Option<SpelledWords<'a>> using alloc: Alloc<'a> {
    if !text.contains("$crate") {
        return None;
    }
    let lexed = blaze_expand::lex(text, edition, alloc).ok()?;
    let mut places = blaze_expand::origin_column::input_places(
        text, blaze_expand::origin_column::InputShape::Whole, edition, alloc,
    ).ok()?;
    let tokens = lexed.tokens();
    if places.len() != tokens.len() {
        return None;
    }
    let mut folded = blaze_expand::TokenStream::new_in(alloc);
    let mut folded_any = false;
    // Compact places in the same order. Folding only consumes tokens, so
    // the next output slot never overtakes the unread input.
    let mut i = 0usize;
    while let Some(&t) = tokens.get(i) {
        let place = *places.get(i)?;
        let following = i.checked_add(1)?;
        if let (blaze_expand::TokenKind::Punct { char: '$', .. }, Some(next)) = (t.kind, tokens.get(following)) {
            if let blaze_expand::TokenKind::Ident { raw: blaze_expand::Raw::No, .. } = next.kind {
                let after = *places.get(following)?;
                if lexed.text_of(next) == "crate" && place.1 == after.0 {
                    *places.get_mut(folded.len())? = (place.0, after.1);
                    folded.push(next.kind, "$crate", t.ctx).ok()?;
                    folded_any = true;
                    i = following.checked_add(1)?;
                    continue;
                }
            }
        }
        if folded.len() != i {
            *places.get_mut(folded.len())? = place;
        }
        folded.push(t.kind, lexed.text_of(&t), t.ctx).ok()?;
        i = following;
    }
    if !folded_any {
        return None;
    }
    let pw = blaze_expand::parser_words(&folded, alloc);
    let n = pw.words.len().checked_sub(parser::Tokens::PAD)?;
    let mut ranges = guard(Vec::<Range>::with_capacity(n), alloc);
    for source in pw.source_tokens(&folded) {
        let span = places.get(..folded.len())?.get(source.start..source.end)?;
        ranges.push(Range::new(span.first()?.0, span.last()?.1));
    }
    if ranges.len() != n {
        return None;
    }
    Some(SpelledWords { words: pw.words, ranges })
}

/// Lowers one item's body: a fn's block, or a const's or static's value. An item with none
/// (a trait method without a default) is represented by the item's head.
///
/// Returns an empty `Need` if the input cannot be represented by the parser.
pub fn lower_body<'a, 't>(
    text: &'t str,
    edition: Edition,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_with_extensions(text, edition, parser::Extensions::NONE, cfg, values, alloc)
}

/// As [`lower_body`], with each macro call in the body expanded through `expand` and its
/// expansion lowered in place: ranges past the item's text are of
/// [`ZirBodyView::expanded`], and its read list holds each call's range and expansion key
/// ([`ZirBodyView::expansion_calls`], [`ZirBodyView::expansion_keys`]).
pub fn lower_body_expanding<'a, 't>(
    text: &'t str,
    edition: Edition,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_expanding_in_context(text, edition, ItemContext::TopLevel, cfg, values, expand, alloc)
}

/// [`lower_body_expanding`] in an explicit [`ItemContext`].
pub fn lower_body_expanding_in_context<'a, 't>(
    text: &'t str,
    edition: Edition,
    context: ItemContext,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_expanding_in_context_with_extensions(text, edition, context, parser::Extensions::NONE, cfg, values, expand, alloc)
}

/// [`lower_body_expanding`] of an item a macro wrote, its text `marks.text()`: each of its own
/// words keeps its mark beside the text ([`ZirBodyView::mark_of_path`]), so a path of it, and a macro
/// call's name ([`BodyCall::path_mark`]), resolves where its mark says (`$crate`, written
/// `crate` in an item text, as the crate its mark names; drive.md, "A token keeps its mark").
pub fn lower_body_expanding_marked<'a, 't>(
    marks: mark_site::ItemMarks<'t>,
    edition: Edition,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_expanding_marked_in_context(marks, edition, ItemContext::TopLevel, cfg, values, expand, alloc)
}

/// [`lower_body_expanding_marked`] in an explicit [`ItemContext`].
pub fn lower_body_expanding_marked_in_context<'a, 't>(
    marks: mark_site::ItemMarks<'t>,
    edition: Edition,
    context: ItemContext,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_expanding_marked_in_context_with_extensions(marks, edition, context, parser::Extensions::NONE, cfg, values, expand, alloc)
}

/// As [`lower_body_expanding`], with explicit Blaze syntax [`parser::Extensions`] enabled.
pub fn lower_body_expanding_with_extensions<'a, 't>(
    text: &'t str,
    edition: Edition,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_expanding_in_context_with_extensions(text, edition, ItemContext::TopLevel, extensions, cfg, values, expand, alloc)
}

/// [`lower_body_expanding_with_extensions`] in an explicit [`ItemContext`].
pub fn lower_body_expanding_in_context_with_extensions<'a, 't>(
    text: &'t str,
    edition: Edition,
    context: ItemContext,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_text(text, None, edition, context, extensions, cfg, values, Some(expand), alloc)
}

/// As [`lower_body_expanding_marked`], with explicit Blaze syntax [`parser::Extensions`] enabled.
pub fn lower_body_expanding_marked_with_extensions<'a, 't>(
    marks: mark_site::ItemMarks<'t>,
    edition: Edition,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_expanding_marked_in_context_with_extensions(marks, edition, ItemContext::TopLevel, extensions, cfg, values, expand, alloc)
}

/// [`lower_body_expanding_marked_with_extensions`] in an explicit [`ItemContext`].
pub fn lower_body_expanding_marked_in_context_with_extensions<'a, 't>(
    marks: mark_site::ItemMarks<'t>,
    edition: Edition,
    context: ItemContext,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_text(marks.text(), Some(marks), edition, context, extensions, cfg, values, Some(expand), alloc)
}

fn lower_body_text<'a, 't>(
    text: &'t str,
    marks: Option<mark_site::ItemMarks<'t>>,
    edition: Edition,
    context: ItemContext,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: Option<&mut dyn Expand>,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    item_end(text, alloc)?;
    let spelled = with alloc = alloc { spelled_words(text, edition) };
    if let Some(w) = spelled {
        return lower_body_from_words(
            text, w.item_words(), marks, edition, context, extensions, cfg, values, expand, alloc,
        );
    }
    let pe = parser_edition(edition);
    let lexed = parser::LexedStr::new(pe, text);
    if text.contains("type") {
        let (words, ranges) = with alloc = alloc { input_columns(&lexed, pe) };
        return lower_body_from_words(
            text, ItemWords { words: &words, ranges: &ranges }, marks, edition, context,
            extensions, cfg, values, expand, alloc,
        );
    }
    let input = lexed.to_input(pe);
    let mut m = machine::Machine::new(text, Mode::Body, edition, extensions, cfg, Some(values), alloc);
    let tokens = input.tokens().with_extensions(extensions).with_verification(m.verification());
    let output = context.reparser().parse(tokens);
    if let Some(marks) = marks {
        m.mark_item(marks);
    }
    if let Some(expand) = expand {
        expand.begin_body();
        feed::feed_expanding(&mut m, &lexed, &output, 0, expand);
    } else {
        feed::feed(&mut m, &lexed, &output, 0);
    }
    m.finish()
}

/// An item written by an item macro (a `macro_rules!` call at item position, a derive), as
/// the expander wrote it: the parser's `words` (ending in [`parser::Tokens::PAD`] `EOF`
/// words) and each word's range in `text`, the item's text. `$crate` is one word here, a path
/// root; lexed again from text it would be `$` and `crate`.
#[derive(Clone, Copy)]
pub struct ItemWords<'w> {
    pub words: &'w [u32],
    pub ranges: &'w [Range],
}

pub(crate) fn word_extensions(word: u32) -> Option<parser::Extensions> {
    let shift = parser::FRAGMENT.trailing_zeros() + 1;
    let Ok(bits) = u8::try_from(word >> shift) else { return None };
    parser::Extensions::from_bits(bits)
}

// Tokens::new asserts the field encodings. token_word checks both kinds and the
// edition before reporting extension marks, which have their own validity rule.
pub(crate) fn valid_word(word: u32) -> bool {
    match parser::token_word(word) {
        Ok(_) => {}
        Err(parser::WordRefused::Kind | parser::WordRefused::Edition) => return false,
        Err(parser::WordRefused::Extensions) => {
            if word_extensions(word).is_none() {
                return false;
            }
        }
    }
    // The grammar assembles composite punctuation from joint raw tokens.
    // Passing a composite directly can make bump(kind) fail its eat(kind)
    // assertion even when current() returned that kind.
    let kind = parser::word_kind(word);
    kind > parser::SyntaxKind::EOF && kind <= parser::SyntaxKind::WHITESPACE
        && !kind.is_trivia()
        && (!kind.is_punct() || kind.fixed_text().is_some_and(|s| s.len() == 1))
}

impl ItemWords<'_> {
    fn valid_for(self, text: &str) -> bool {
        let Some(words) = self.words.strip_suffix(&[parser::Tokens::EOF_WORD; parser::Tokens::PAD]) else {
            return false;
        };
        if words.len() != self.ranges.len() {
            return false;
        }
        // A composite token joins the first start to the last end. Generated
        // words can share a span, but neither endpoint may move backwards.
        let mut previous = Range::new(0, 0);
        for (&word, &range) in words.iter().zip(self.ranges) {
            if range.start < previous.start || range.end < previous.end
                || range.get(text).is_none() || !valid_word(word)
            {
                return false;
            }
            previous = range;
        }
        true
    }
}

/// [`lower_signature`] of an item written by a macro, read from its words.
pub fn lower_signature_words<'a, 't>(
    text: &'t str,
    words: ItemWords<'_>,
    edition: Edition,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_signature_words_in_context_with_scratch(text, words, edition, ItemContext::TopLevel, cfg, alloc, alloc)
}

/// [`lower_signature_words`] in an explicit [`ItemContext`].
pub fn lower_signature_words_in_context<'a, 't>(
    text: &'t str,
    words: ItemWords<'_>,
    edition: Edition,
    context: ItemContext,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_signature_words_in_context_with_scratch(text, words, edition, context, cfg, alloc, alloc)
}

/// [`lower_signature_words`] separating output allocator `alloc` from temporary `scratch`.
pub fn lower_signature_words_with_scratch<'a, 's, 't>(
    text: &'t str,
    words: ItemWords<'_>,
    edition: Edition,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_signature_words_in_context_with_scratch(text, words, edition, ItemContext::TopLevel, cfg, alloc, scratch)
}

/// [`lower_signature_words_with_scratch`] in an explicit [`ItemContext`].
pub fn lower_signature_words_in_context_with_scratch<'a, 's, 't>(
    text: &'t str,
    words: ItemWords<'_>,
    edition: Edition,
    context: ItemContext,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_signature_from_words(text, words, edition, context, parser::Extensions::NONE, cfg, alloc, scratch)
}

fn lower_signature_from_words<'a, 's, 't>(
    text: &'t str,
    words: ItemWords<'_>,
    edition: Edition,
    context: ItemContext,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    item_end(text, alloc)?;
    if !words.valid_for(text) {
        return Err(refused_input(alloc));
    }
    let mut m = machine::Machine::new_with_scratch(
        text, Mode::Signature, edition, extensions, verification(text, cfg), cfg, None, alloc, scratch,
    );
    let mut adapted = crate::scratch::vector::<u32>(scratch);
    let tokens = crate::syntax::item_tokens(words.words, false, extensions, &mut adapted);
    let output = context.reparser().parse_outline(tokens.with_verification(m.verification()));
    feed::feed_words(&mut m, &output, words, None);
    m.finish()
}

/// [`lower_body_expanding`] of an item written by a macro, read from its words.
pub fn lower_body_words_expanding<'a, 't>(
    text: &'t str,
    words: ItemWords<'_>,
    edition: Edition,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_words_expanding_in_context(text, words, edition, ItemContext::TopLevel, cfg, values, expand, alloc)
}

/// [`lower_body_words_expanding`] in an explicit [`ItemContext`].
pub fn lower_body_words_expanding_in_context<'a, 't>(
    text: &'t str,
    words: ItemWords<'_>,
    edition: Edition,
    context: ItemContext,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_body_from_words(
        text, words, None, edition, context, parser::Extensions::NONE, cfg, values, Some(expand), alloc,
    )
}

fn lower_body_from_words<'a, 't>(
    text: &'t str,
    words: ItemWords<'_>,
    marks: Option<mark_site::ItemMarks<'t>>,
    edition: Edition,
    context: ItemContext,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    mut expand: Option<&mut dyn Expand>,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    item_end(text, alloc)?;
    if !words.valid_for(text) {
        return Err(refused_input(alloc));
    }
    let mut m = machine::Machine::new(text, Mode::Body, edition, extensions, cfg, Some(values), alloc);
    let mut adapted = crate::scratch::vector::<u32>(alloc);
    let tokens = crate::syntax::item_tokens(words.words, false, extensions, &mut adapted);
    let output = context.reparser().parse(tokens.with_verification(m.verification()));
    if let Some(marks) = marks {
        m.mark_item(marks);
    }
    if let Some(expand) = expand.as_deref_mut() {
        expand.begin_body();
    }
    feed::feed_words(&mut m, &output, words, expand);
    m.finish()
}

/// Lowers the anonymous constant at `range` of the item `text` (a [`ConstIdx`]'s range) as a
/// body of its own, its ranges still the item's.
pub fn lower_anon_const<'a, 't>(
    text: &'t str,
    range: Range,
    edition: Edition,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_anon_const_with_extensions(text, range, edition, parser::Extensions::NONE, cfg, values, alloc)
}

/// [`lower_anon_const`] with the enclosing item's syntax extensions.
pub fn lower_anon_const_with_extensions<'a, 't>(
    text: &'t str,
    range: Range,
    edition: Edition,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_const_text(text, range, None, edition, extensions, cfg, values, None, alloc)
}

/// [`lower_anon_const`] with its macro calls expanded through `expand`, as
/// [`lower_body_expanding`] expands a body's (`[u8; size_of!(T)]`, a discriminant `concat!`).
pub fn lower_anon_const_expanding<'a, 't>(
    text: &'t str,
    range: Range,
    edition: Edition,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_anon_const_expanding_with_extensions(text, range, edition, parser::Extensions::NONE, cfg, values, expand, alloc)
}

/// [`lower_anon_const_expanding`] with the enclosing item's syntax extensions.
pub fn lower_anon_const_expanding_with_extensions<'a, 't>(
    text: &'t str,
    range: Range,
    edition: Edition,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_const_text(text, range, None, edition, extensions, cfg, values, Some(expand), alloc)
}

/// As [`lower_anon_const_expanding`], preserving the text's token origins
/// when the anonymous constant was written by a macro.
pub fn lower_anon_const_expanding_with_marks<'a, 't>(
    text: &'t str,
    range: Range,
    marks: Option<mark_site::ItemMarks<'t>>,
    edition: Edition,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_anon_const_expanding_with_marks_and_extensions(
        text, range, marks, edition, parser::Extensions::NONE, cfg, values, expand, alloc,
    )
}

/// [`lower_anon_const_expanding_with_marks`] with the enclosing item's syntax extensions.
pub fn lower_anon_const_expanding_with_marks_and_extensions<'a, 't>(
    text: &'t str,
    range: Range,
    marks: Option<mark_site::ItemMarks<'t>>,
    edition: Edition,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    lower_const_text(text, range, marks, edition, extensions, cfg, values, Some(expand), alloc)
}

fn lower_const_text<'a, 't>(
    text: &'t str,
    range: Range,
    marks: Option<mark_site::ItemMarks<'t>>,
    edition: Edition,
    extensions: parser::Extensions,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    expand: Option<&mut dyn Expand>,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    let pe = parser_edition(edition);
    item_end(text, alloc)?;
    let sub = range.get(text).ok_or_else(|| refused_input(alloc))?;
    let lexed = parser::LexedStr::new(pe, sub);
    let input = lexed.to_input(pe);
    let mut m = machine::Machine::new(text, Mode::AnonConst, edition, extensions, cfg, Some(values), alloc);
    // A syntax error before the first token still belongs to the constant.
    m.last_end = range.start;
    let tokens = input.tokens().with_extensions(extensions).with_verification(m.verification());
    let output = parser::TopEntryPoint::Expr.parse(tokens);
    if let Some(marks) = marks {
        m.mark_item(marks);
    }
    match expand {
        Some(expand) => {
            expand.begin_body();
            feed::feed_expanding(&mut m, &lexed, &output, range.start, expand);
        }
        None => feed::feed(&mut m, &lexed, &output, range.start),
    }
    m.finish()
}

#[cfg(test)]
pub(crate) struct TestCfg;

#[cfg(test)]
impl Cfg for TestCfg {
    fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer {
        CfgAnswer::Yes
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, BodyCall, BodyOut, Cfg, CfgAnswer, Edition, Expand, Expansion, Expr, ExprId, Mutbl,
        NoModule, TestCfg, TypeId, TypeRef, lower_body_expanding_with_extensions,
        lower_body_with_extensions, lower_signature_with_extensions, spelled_words,
    };

    #[test]
    fn copied_signature_folds_crate_before_enabling_extensions() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for (text, expected) in [
            ("fn inner(_: &$crate::T) {}", Mutbl::Not),
            ("fn inner(_: &uniq $crate::T) {}", Mutbl::Mut),
        ] {
            let lowered = lower_signature_with_extensions(
                text, Edition::E2024, parser::Extensions::UNIQ, &mut TestCfg, alloc,
            ).map_err(|_| "could not lower copied signature")?;
            let view = lowered.view();
            assert!(view.diags.is_empty(), "{text}: {:?}", view.diags);
            let count = u32::try_from(view.types.len()).map_err(|_| "too many types")?;
            let mut found = false;
            for id in (0..count).map(TypeId) {
                if let TypeRef::Ref { mutbl, inner, .. } = view.ty(id).map_err(|_| "invalid type")? {
                    let range = view.type_range(inner).map_err(|_| "missing inner type range")?;
                    found |= mutbl == expected
                        && matches!(view.ty(inner).map_err(|_| "invalid inner type")?, TypeRef::Path(_))
                        && view.text_at(range).map_err(|_| "invalid inner type range")? == "$crate::T";
                }
            }
            assert!(found, "{text}");
        }
        Ok(())
    }

    #[test]
    fn spelled_words_requires_a_folded_path_root() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for text in [
                r#"fn f() { let s = "$crate"; }"#,
                r##"fn f() { let s = r#"$crate"#; }"##,
                r#"fn f() { let s = b"$crate"; }"#,
                "fn f() { // $crate\n }",
                "fn f() { /* $crate */ }",
                "fn f() { $crate_name(); }",
            ] {
                assert!(spelled_words(text, Edition::E2024).is_none(), "{text}");
            }
            assert!(spelled_words("fn f() { $crate::foo(); }", Edition::E2024).is_some());
        }
    }

    #[test]
    fn record_syntax_survives_literal_and_folded_crate_spellings() -> Result<(), &'static str> {
        struct NoCfg;
        impl Cfg for NoCfg {
            fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer {
                panic!("unexpected cfg")
            }
        }
        struct NoCalls;
        impl Expand for NoCalls {
            fn expand_body<'out>(
                &mut self, _: BodyCall<'_>, _: &mut dyn Cfg, _: &mut BodyOut<'out>,
            ) -> Expansion using alloc: Alloc<'out> {
                panic!("unexpected macro call")
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let extensions = parser::Extensions::RECORDS;
        for text in [
            r#"fn f() { let s = "$crate"; .{ a: 1 } }"#,
            r##"fn f() { let s = r#"$crate"#; .{ a: 1 } }"##,
            r#"fn f() { let s = b"$crate"; .{ a: 1 } }"#,
            "fn f() { // $crate\n .{ a: 1 } }",
            "fn f() { /* $crate */ .{ a: 1 } }",
            "fn f() { $crate::foo(); .{ a: 1 } }",
        ] {
            let plain = lower_body_with_extensions(
                text, Edition::E2024, extensions, &mut NoCfg, &mut NoModule, alloc,
            ).map_err(|_| "could not lower body")?;
            let expanded = lower_body_expanding_with_extensions(
                text, Edition::E2024, extensions, &mut NoCfg, &mut NoModule, &mut NoCalls, alloc,
            ).map_err(|_| "could not lower expanding body")?;
            for view in [plain.view(), expanded.view()] {
                assert!(view.diags.is_empty(), "{text}: {:?}", view.diags);
                let count = u32::try_from(view.exprs.len()).map_err(|_| "too many expressions")?;
                let mut found = false;
                for id in (0..count).map(ExprId) {
                    found |= matches!(view.expr(id).map_err(|_| "invalid expression")?, Expr::Record { .. });
                }
                assert!(found, "{text}");
            }
        }
        Ok(())
    }
}
