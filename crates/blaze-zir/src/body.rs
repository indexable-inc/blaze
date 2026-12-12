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

use blaze_own::{AVec, Alloc};
pub use blaze_surface::{Edition, Range};
pub(crate) use crate::parser_edition;
pub use self::view::{BodyRange, Columns, Head, TextAt, ZirBody, ZirBodyView, head};
pub use self::expand::{BodyCall, BodyOut, CallInput, CfgNotKnown, EXPANSION_BUDGET, EXPANSION_DEPTH, Expand, Expansion, Expansions, InputMarks, LocalForm, LocalMacro};
pub use self::form::*;
pub use self::machine::Mode;
pub use self::type_text::{TypeTextRefused, lower_type_text, lower_type_text_expanding, lower_type_text_expanding_marked};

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
        .get(code as usize)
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

/// The build's cfg set. `name` is the atom's name, `value` its string's contents (quotes
/// off, as written: an escape stays an escape).
pub trait Cfg {
    fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer;

    /// Whether `#![feature(cfg_version)]` is enabled at the crate root (RFC 2523).
    /// Defaults to `false`, enforcing the unstable feature gate unless the crate opts in.
    fn cfg_version_enabled(&self) -> bool {
        false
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
        CfgAnswer::Need => Err(()),
    };
    blaze_expand::cfg_predicate_with_version(predicate, cfg_version, alloc, &mut atom).map_err(|_| refused)
}

/// A lowering that met `cfg` atoms, or identifier patterns' names ([`ValueName::Need`]), not
/// known yet: their ranges, item-relative. Nothing else of the pass is kept.
#[derive(Debug)]
pub struct Need<'a> {
    pub atoms: AVec<'a, Range>,
}

/// Lowers one item's signature from its text (from its first attribute to its last token).
/// The text is parsed as an outline: a fn's body is never parsed, and the body of the item's
/// `fn`, or of an `impl`'s or a `trait`'s, is never lexed either ([`parser::LexedStr::new_outline`]:
/// one token for the whole body). The parser's words and each word's range are made in one
/// pass over the tokens, so the feed takes each step's range from that column
/// ([`feed::feed_input`]).
///
/// # Panics
///
/// When `text` is longer than `u32::MAX` bytes.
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
    // A text that spells `$crate` is read from its words, `$crate` one of them ([`spelled_words`]).
    if let Some(w) = spelled_words(text, edition, scratch) {
        return lower_signature_words_in_context_with_scratch(text, w.item_words(), edition, context, cfg, alloc, scratch);
    }
    let end = u32::try_from(text.len()).expect("an item of over 4 GiB: ranges are u32 pairs");
    let pe = parser_edition(edition);
    let lexed = parser::LexedStr::new_outline(pe, text);
    let (words, ranges) = input_columns(&lexed, pe, scratch);
    let output = context.reparser().parse_outline(parser::Tokens::new(&words, true));
    let mut m = machine::Machine::new_with_scratch(text, Mode::Signature, edition, cfg, None, alloc, scratch);
    feed::feed_input(&mut m, &output, ranges, end);
    m.finish()
}

/// The parser's words of `lexed` (its tokens that are not trivia, then [`parser::Tokens::PAD`]
/// `EOF` words: [`parser::LexedStr::to_input`]'s) and each word's range in its text, in one
/// pass ([`parser::LexedStr::each_input_token`]).
fn input_columns<'a>(lexed: &parser::LexedStr<'_>, pe: parser::Edition, alloc: Alloc<'a>) -> (AVec<'a, u32>, AVec<'a, Range>) {
    let mut words: AVec<'a, u32> = AVec::with_capacity_in(lexed.len() + parser::Tokens::PAD, alloc);
    let mut ranges: AVec<'a, Range> = AVec::with_capacity_in(lexed.len(), alloc);
    lexed.each_input_token(pe, &mut parser::Joiner::new(), |word, bytes, joins| {
        if joins && let Some(last) = words.last_mut() {
            *last |= parser::JOINT;
        }
        words.push(word);
        // The text is under 4 GiB ([`lower_signature`]).
        ranges.push(Range::new(bytes.start as u32, bytes.end as u32));
    });
    words.extend((0..parser::Tokens::PAD).map(|_| parser::Tokens::EOF_WORD));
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
    if extensions.is_none() {
        return lower_signature_in_context_with_scratch(text, edition, context, cfg, alloc, scratch);
    }
    let pe = parser_edition(edition);
    let lexed = parser::LexedStr::new(pe, text);
    let mut input = lexed.to_input(pe);
    input.mark_extensions(0, extensions);
    let output = context.reparser().parse_outline(input.tokens());
    let mut m = machine::Machine::new_with_scratch(text, Mode::Signature, edition, cfg, None, alloc, scratch);
    feed::feed(&mut m, &lexed, &output, 0);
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
    if extensions.is_none() {
        return lower_body(text, edition, cfg, values, alloc);
    }
    let pe = parser_edition(edition);
    let lexed = parser::LexedStr::new(pe, text);
    let mut input = lexed.to_input(pe);
    input.mark_extensions(0, extensions);
    let output = parser::Reparser::top_level_item().parse(input.tokens());
    let mut m = machine::Machine::new(text, Mode::Body, edition, cfg, Some(values), alloc);
    feed::feed(&mut m, &lexed, &output, 0);
    m.finish()
}

/// [`lower_signature`] as it was: the whole text lexed ([`parser::LexedStr::new`]), every body
/// token in the input, and the feed walking the lexer's tokens. The reference the outline
/// lexer's lowering is compared with, byte for byte.
struct SpelledWords<'a> {
    words: AVec<'a, u32>,
    ranges: AVec<'a, Range>,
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
fn spelled_words<'a>(text: &str, edition: Edition, alloc: Alloc<'a>) -> Option<SpelledWords<'a>> {
    if !text.contains("$crate") {
        return None;
    }
    let lexed = blaze_expand::lex(text, edition, alloc).ok()?;
    let places = blaze_expand::origin_column::input_places(text, blaze_expand::origin_column::InputShape::Whole, edition, alloc).ok()?;
    let tokens = lexed.tokens();
    if places.len() != tokens.len() {
        return None;
    }
    let mut folded = blaze_expand::TokenStream::new_in(alloc);
    // Each folded token's bytes in `text`.
    let mut spans = blaze_own::LinearGuard::new(
        with alloc = alloc { blaze_own::cap::Vec::with_capacity(tokens.len()) },
        move |v: blaze_own::cap::Vec<(u32, u32)>| with alloc = alloc { v.free() },
    );
    let mut i = 0;
    while i < tokens.len() {
        let t = tokens[i];
        if let blaze_expand::TokenKind::Punct { char: '$', .. } = t.kind
            && let Some(next) = tokens.get(i + 1)
            && let blaze_expand::TokenKind::Ident { raw: blaze_expand::Raw::No, spacing } = next.kind
            && lexed.text_of(next) == "crate"
            && places[i].1 == places[i + 1].0
        {
            folded.push(blaze_expand::TokenKind::Ident { raw: blaze_expand::Raw::No, spacing }, "$crate", t.ctx).ok()?;
            with alloc = alloc { spans.push((places[i].0, places[i + 1].1)) };
            i += 2;
            continue;
        }
        folded.push(t.kind, lexed.text_of(&t), t.ctx).ok()?;
        with alloc = alloc { spans.push(places[i]) };
        i += 1;
    }
    let pw = blaze_expand::parser_words(&folded, alloc);
    let n = pw.words.len().saturating_sub(parser::Tokens::PAD);
    // Word `w`'s range: from the first token that leads to it (a lifetime's `'` makes no word of
    // its own: its name's word starts at the `'`) to the end of the token that made it.
    let mut ranges: AVec<'a, Range> = AVec::with_capacity_in(n, alloc);
    let mut pending: Option<u32> = None;
    for (t, &(start, end)) in spans.iter().enumerate() {
        let (at, next) = (pw.word_at[t], pw.word_at[t + 1]);
        if next == at + 1 {
            ranges.push(Range::new(pending.take().unwrap_or(start), end));
        } else if next == at {
            pending = pending.or(Some(start));
        } else {
            // A token of more than one word: none of a lexed text's tokens is (an invisible
            // group's, a fragment's are an expansion's only).
            return None;
        }
    }
    if ranges.len() != n {
        return None;
    }
    Some(SpelledWords { words: pw.words, ranges })
}

/// Lowers one item's body: a fn's block, or a const's or static's value. An item with none
/// (a trait method without a default) is represented by the item's head.
///
/// # Panics
///
/// When `text` is longer than `u32::MAX` bytes.
pub fn lower_body<'a, 't>(
    text: &'t str,
    edition: Edition,
    cfg: &mut dyn Cfg,
    values: &mut dyn ValueNames,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, Need<'a>> {
    // A text that spells `$crate`: from its words ([`spelled_words`]).
    if let Some(w) = spelled_words(text, edition, alloc) {
        let output = parser::Reparser::top_level_item().parse(parser::Tokens::new(&w.words, false));
        let mut m = machine::Machine::new(text, Mode::Body, edition, cfg, Some(values), alloc);
        feed::feed_words(&mut m, &output, &w.ranges, None);
        return m.finish();
    }
    let pe = parser_edition(edition);
    let lexed = parser::LexedStr::new(pe, text);
    let input = lexed.to_input(pe);
    let output = parser::Reparser::top_level_item().parse(input.tokens());
    let mut m = machine::Machine::new(text, Mode::Body, edition, cfg, Some(values), alloc);
    feed::feed(&mut m, &lexed, &output, 0);
    m.finish()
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
    // A text that spells `$crate`: from its words ([`spelled_words`]).
    if let Some(w) = spelled_words(text, edition, alloc) {
        return lower_body_words_expanding_in_context(text, w.item_words(), edition, context, cfg, values, expand, alloc);
    }
    let pe = parser_edition(edition);
    let lexed = parser::LexedStr::new(pe, text);
    let input = lexed.to_input(pe);
    let output = context.reparser().parse(input.tokens());
    let mut m = machine::Machine::new(text, Mode::Body, edition, cfg, Some(values), alloc);
    expand.begin_body();
    feed::feed_expanding(&mut m, &lexed, &output, 0, expand);
    m.finish()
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
    let text = marks.text();
    // A copy of a body expansion's item spells `$crate` (blaze-ladder front2 locals.rs): read
    // from its words, `$crate` one of them, its mark at the `$` ([`spelled_words`];
    // `mark_site::column_of_copy` starts the `$crate` row there).
    if let Some(w) = spelled_words(text, edition, alloc) {
        let output = context.reparser().parse(parser::Tokens::new(&w.words, false));
        let mut m = machine::Machine::new(text, Mode::Body, edition, cfg, Some(values), alloc);
        m.mark_item(marks);
        expand.begin_body();
        feed::feed_words(&mut m, &output, &w.ranges, Some(expand));
        return m.finish();
    }
    let pe = parser_edition(edition);
    let lexed = parser::LexedStr::new(pe, text);
    let input = lexed.to_input(pe);
    let output = context.reparser().parse(input.tokens());
    let mut m = machine::Machine::new(text, Mode::Body, edition, cfg, Some(values), alloc);
    m.mark_item(marks);
    expand.begin_body();
    feed::feed_expanding(&mut m, &lexed, &output, 0, expand);
    m.finish()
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
    if extensions.is_none() {
        return lower_body_expanding_in_context(text, edition, context, cfg, values, expand, alloc);
    }
    if let Some(w) = spelled_words(text, edition, alloc) {
        return lower_body_words_expanding_in_context(text, w.item_words(), edition, context, cfg, values, expand, alloc);
    }
    let pe = parser_edition(edition);
    let lexed = parser::LexedStr::new(pe, text);
    let mut input = lexed.to_input(pe);
    input.mark_extensions(0, extensions);
    let output = context.reparser().parse(input.tokens());
    let mut m = machine::Machine::new(text, Mode::Body, edition, cfg, Some(values), alloc);
    expand.begin_body();
    feed::feed_expanding(&mut m, &lexed, &output, 0, expand);
    m.finish()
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
    if extensions.is_none() {
        return lower_body_expanding_marked_in_context(marks, edition, context, cfg, values, expand, alloc);
    }
    let text = marks.text();
    if let Some(w) = spelled_words(text, edition, alloc) {
        let output = context.reparser().parse(parser::Tokens::new(&w.words, false));
        let mut m = machine::Machine::new(text, Mode::Body, edition, cfg, Some(values), alloc);
        m.mark_item(marks);
        expand.begin_body();
        feed::feed_words(&mut m, &output, &w.ranges, Some(expand));
        return m.finish();
    }
    let pe = parser_edition(edition);
    let lexed = parser::LexedStr::new(pe, text);
    let mut input = lexed.to_input(pe);
    input.mark_extensions(0, extensions);
    let output = context.reparser().parse(input.tokens());
    let mut m = machine::Machine::new(text, Mode::Body, edition, cfg, Some(values), alloc);
    m.mark_item(marks);
    expand.begin_body();
    feed::feed_expanding(&mut m, &lexed, &output, 0, expand);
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
    let output = context.reparser().parse_outline(parser::Tokens::new(words.words, false));
    let mut m = machine::Machine::new_with_scratch(text, Mode::Signature, edition, cfg, None, alloc, scratch);
    feed::feed_words(&mut m, &output, words.ranges, None);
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
    let output = context.reparser().parse(parser::Tokens::new(words.words, false));
    let mut m = machine::Machine::new(text, Mode::Body, edition, cfg, Some(values), alloc);
    expand.begin_body();
    feed::feed_words(&mut m, &output, words.ranges, Some(expand));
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
    let pe = parser_edition(edition);
    let sub = range.of(text);
    let lexed = parser::LexedStr::new(pe, sub);
    let input = lexed.to_input(pe);
    let output = parser::TopEntryPoint::Expr.parse(input.tokens());
    let mut m = machine::Machine::new(text, Mode::AnonConst, edition, cfg, Some(values), alloc);
    feed::feed(&mut m, &lexed, &output, range.start);
    m.finish()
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
    lower_anon_const_expanding_with_marks(text, range, None, edition, cfg, values, expand, alloc)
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
    let pe = parser_edition(edition);
    let lexed = parser::LexedStr::new(pe, range.of(text));
    let input = lexed.to_input(pe);
    let output = parser::TopEntryPoint::Expr.parse(input.tokens());
    let mut m = machine::Machine::new(text, Mode::AnonConst, edition, cfg, Some(values), alloc);
    if let Some(marks) = marks {
        m.mark_item(marks);
    }
    expand.begin_body();
    feed::feed_expanding(&mut m, &lexed, &output, range.start, expand);
    m.finish()
}
