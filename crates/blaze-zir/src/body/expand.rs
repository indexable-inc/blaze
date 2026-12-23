//! Caller-supplied expansion of body macro calls.

use blaze_ids::ContentId;
use blaze_own::Alloc;
use blaze_surface::{Edition, Range};

/// Default nested body expansion depth.
pub const EXPANSION_DEPTH: u32 = blaze_expand::RecursionLimit::DEFAULT.most;
/// Maximum number of body expansions.
pub const EXPANSION_BUDGET: u32 = 1 << 16;

/// A cfg predicate whose answer is needed to continue.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CfgNotKnown;

/// A caller's path-resolution refusal, independent of the names library.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathError {
    pub module: blaze_surface::ItemKey,
    pub at: usize,
    pub why: &'static str,
}

impl core::fmt::Display for PathError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "a path in module where it is written: segment {}: {}", self.at, self.why)
    }
}

/// The resolver projects its answer before handing it to the body producer.
#[derive(Clone, Copy, Debug)]
pub enum MacroLookupError<'a> {
    NotFound(PathError),
    Need(PathError),
    Path(PathError),
    RefusedPath(PathError),
    NoSource { krate: usize },
    Refused { category: &'static str, cause: &'a str },
}

/// What a macro call became.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expansion {
    /// The expansion's words are in its [`BodyOut`].
    Expanded,
    /// The expander has no definition for this call. The resolver keeps the lookup result.
    Unsupported,
    /// It expanded to an error, which the expander reports.
    Failed,
}

/// Where a body macro call's input is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallInput<'s> {
    /// In the item's own text: the token tree's text, delimiters included.
    Text(&'s str),
    /// In an expansion this body's lowering asked for earlier: its tokens `start..end`
    /// (delimiters included), `expansion` counting the [`Expand::expand_body`] calls that
    /// expanded, from 0. The expander keeps those expansions while the body is lowered.
    Expanded { expansion: u32, start: u32, end: u32 },
}

/// A macro call in a body.
#[derive(Clone, Copy, Debug)]
pub struct BodyCall<'s> {
    /// The path as written (in an expansion, its words with a space between each two).
    pub path: &'s str,
    /// The mark of the path's first word: of an expansion lowered here, or of the item's own
    /// text when a macro wrote the item ([`crate::body::lower_body_expanding_marked`]); `None` for a
    /// word as written in a file. Where the name is looked up is `mark_site::site_of` of it.
    pub path_mark: Option<crate::body::mark_site::TextMark>,
    pub input: CallInput<'s>,
    /// The marks of the input's words when the input is text ([`CallInput::Text`]): the words
    /// of an item a macro wrote keep theirs ([`crate::body::lower_body_expanding_marked`]), and the
    /// call's input is lexed with them (blaze-expand `lex_marked`), so a `$crate` the expansion
    /// wrote is one identifier of the defining crate (tracing's `event!` writes `static
    /// __CALLSITE: .. = $crate::callsite2! { .., level: $crate::Level::DEBUG, .. }` in a body).
    /// Empty for a text as written in a file. Not read for [`CallInput::Expanded`], whose
    /// tokens carry their contexts.
    pub input_marks: InputMarks<'s>,
    /// The whole call's range in the body's text (past the item's length: in an expansion
    /// appended to it), for a finding about it.
    pub range: Range,
    /// The call written in the item's own text that this call is in (item-relative, rule 71):
    /// `range` for a call written there; for a call an expansion wrote, the written call it
    /// came from, followed out through every expansion. A path read at the call site is read
    /// in the innermost block of the text around it (tempo's `use serde_json::json;` in a test
    /// fn, then `assert_eq!(.., json!(..))`: `json!` is a call in `assert_eq!`'s expansion,
    /// and `json` is bound in the fn's block, not its module).
    pub written: Range,
    /// What its position takes; the expansion is parsed as this.
    pub fragment: blaze_expand::Fragment,
    pub edition: Edition,
    /// The `macro_rules!` and `macro` the body defines that are in scope at the call, in the
    /// order written (the last of a name wins): tried before any path-based resolution.
    pub locals: &'s [LocalMacro<'s>],
    /// The expansions appended to the body's text before this call, which hold the call when
    /// an expansion wrote it. A path read at the call site is read in the innermost block
    /// around it, and that block may be one an expansion wrote (the Reference, "Statements":
    /// "Declaring an item within a statement block restricts its scope to the block containing
    /// the statement"; proptest 1.11.0's `prop_assert!` writes `if !$cond { extern crate alloc;
    /// let message = alloc::format!(..); .. }`).
    pub expansions: Expansions<'s>,
}

/// The marks of a call's input text ([`BodyCall::input_marks`]): the body's mark rows (each
/// marked word's start in the body's text, ascending, and its [`crate::body::mark_site::TextMark`]
/// bytes, one [`blaze_expand::origin_column::MARK`] row per start) that fall in the input, and
/// where the input starts, so a mark is asked by its byte offset in the input's text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InputMarks<'s> {
    at: u32,
    starts: &'s [u32],
    bytes: &'s [u8],
}

impl<'s> InputMarks<'s> {
    /// No marks: an input as written in a file.
    pub const NONE: InputMarks<'static> = InputMarks { at: 0, starts: &[], bytes: &[] };

    /// The rows `starts` (with their `bytes`) of an input starting at byte `at` of the text
    /// the rows are in (a body's grown text, or an item's).
    pub(crate) fn new(at: u32, starts: &'s [u32], bytes: &'s [u8]) -> InputMarks<'s> {
        InputMarks { at, starts, bytes }
    }

    /// Whether no word of the input has a mark.
    pub fn is_empty(&self) -> bool {
        self.starts.is_empty()
    }

    /// The mark of the word starting at byte `offset` of the input's text.
    pub fn mark_at(&self, offset: u32) -> Option<crate::body::mark_site::TextMark> {
        use blaze_expand::origin_column::MARK;
        let i = self.starts.binary_search(&self.at.checked_add(offset)?).ok()?;
        // Written with `TextMark::to_bytes`, by the machine (machine.rs `mark_item`,
        // `append_expansion`) or by `ExpansionWords::mark_rows`, and by nothing else.
        let start = i.checked_mul(MARK)?;
        let row = self.bytes.get(start..start.checked_add(MARK)?)?;
        crate::body::mark_site::TextMark::from_bytes(row)
    }
}

/// The expansions a body's lowering has appended to the item's text so far, as a reader of
/// their blocks needs them: each one's text and where its call stands. These are the same
/// columns, read the same way as [`crate::body::ZirBodyView::expansion_text`] and
/// [`ZirBodyView::expansion_call_at`]. An expansion is appended whole, after every earlier one, so
/// the text holding an offset past the item is the last expansion starting at or before it.
#[derive(Clone, Copy, Debug)]
pub struct Expansions<'s> {
    /// The body's text: the item's own, then each expansion's words with the spaces between
    /// them.
    pub text: &'s str,
    /// The item's own text's length: offsets from here on are in the expansions.
    pub item_len: u32,
    /// Where each expansion's text starts, counted from `item_len`.
    pub starts: &'s [u32],
    /// Each expansion's call, as a range of `text`.
    pub calls: &'s [Range],
}

impl<'s> Expansions<'s> {
    /// How many expansions there are.
    pub fn len(&self) -> u32 {
        u32::try_from(self.starts.len()).unwrap_or(u32::MAX)
    }

    /// Whether there are none.
    pub fn is_empty(&self) -> bool {
        self.starts.is_empty()
    }

    /// The text of expansion `j` alone. `None` when there is no expansion `j`, or its range is
    /// not on a character boundary of the body's text.
    pub fn text(&self, j: u32) -> Option<&'s str> {
        let index = usize::try_from(j).ok()?;
        let start = usize::try_from(self.item_len.checked_add(*self.starts.get(index)?)?).ok()?;
        let end = match self.starts.get(index.checked_add(1)?) {
            Some(next) => usize::try_from(self.item_len.checked_add(*next)?).ok()?,
            None => self.text.len(),
        };
        self.text.get(start..end)
    }

    /// The expansion holding the body offset `at`, and `at`'s offset in that expansion's
    /// text. `None` for an offset in the item's own text.
    pub fn holding(&self, at: u32) -> Option<(u32, u32)> {
        self.text.as_bytes().get(usize::try_from(at).ok()?)?;
        let offset = at.checked_sub(self.item_len)?;
        let j = self.starts.partition_point(|s| *s <= offset).checked_sub(1)?;
        Some((u32::try_from(j).ok()?, offset.checked_sub(*self.starts.get(j)?)?))
    }

    /// Where the call that made expansion `j` stands: in the item's own text, or in the text of
    /// an earlier expansion. `None` when there is no expansion `j`, or its call's writer is not
    /// an earlier one (a call is read before the expansion it makes).
    pub fn call_at(&self, j: u32) -> Option<crate::body::scope_origin::CallAt> {
        call_origin(self.item_len, self.starts, self.calls, j)
    }
}

/// Live and persisted calls must lie wholly in one earlier text. Equal starts
/// are possible when earlier expansions emitted no words.
pub(super) fn call_origin(
    item_len: u32, starts: &[u32], calls: &[Range], j: u32,
) -> Option<crate::body::scope_origin::CallAt> {
    use crate::body::scope_origin::CallAt;
    let index = usize::try_from(j).ok()?;
    let call = *calls.get(index)?;
    if call.start >= call.end || call.end > item_len.checked_add(*starts.get(index)?)? {
        return None;
    }
    if call.end <= item_len {
        return Some(CallAt::Item { start: call.start });
    }
    let offset = call.start.checked_sub(item_len)?;
    let after = starts.partition_point(|s| *s <= offset);
    let writer = after.checked_sub(1)?;
    if writer >= index || call.end.checked_sub(item_len)? > *starts.get(after)? {
        return None;
    }
    Some(CallAt::Expansion {
        expansion: u32::try_from(writer).ok()?,
        start: offset.checked_sub(*starts.get(writer)?)?,
    })
}

/// A `macro_rules!` or `macro` written in a body: its name and its definition's text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalMacro<'s> {
    pub name: &'s str,
    pub form: LocalForm<'s>,
}

/// The body of a macro a body defines, by its kind and where its tokens live.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalForm<'s> {
    /// `macro_rules! m { rules }` in the item's own text: the rules, inside the delimiters,
    /// with any item-level marks on their words.
    Rules { text: &'s str, marks: InputMarks<'s> },
    /// `macro_rules! m { rules }` in an earlier body expansion: tokens `start..end`
    /// (delimiters included) in that expansion's stream, keeping every token's hygiene context.
    RulesExpanded { expansion: u32, start: u32, end: u32 },
    /// `macro m(params) { body }` or `macro m { arms }` in the item's own text: the trees after
    /// the name, their delimiters kept (body/by_name.rs `macro2_of_stream` splits them),
    /// with any item-level marks on their words.
    Macro2 { text: &'s str, marks: InputMarks<'s> },
    /// `macro m(params) { body }` or `macro m { arms }` in an earlier body expansion: tokens
    /// `start..end` (the trees after the name, delimiters kept) in that expansion's stream.
    Macro2Expanded { expansion: u32, start: u32, end: u32 },
}

/// What a body macro call expanded to, as the expander writes it: the expansion's words
/// ([`blaze_expand::body_words`]), the key of the call it expanded (which joins the body
/// read list), and whether the expanded macro is defined in another crate (non-local).
pub struct BodyOut<'a> {
    pub key: ContentId,
    pub words: blaze_expand::BodyWords<'a>,
    /// Whether the macro that produced this expansion is defined in a crate other than the
    /// body's own crate: rustc warns (`semicolon_in_expressions_from_non_local_macros`) on a
    /// single trailing `;` in expression position from another crate's macro, while denying
    /// (`semicolon_in_expressions_from_macros`) one from the crate's own.
    pub non_local: bool,
}

impl<'a> BodyOut<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> BodyOut<'a> {
        BodyOut {
            key: ContentId([0; 32]),
            words: blaze_expand::BodyWords::new_in(alloc),
            non_local: false,
        }
    }
}

/// Macro expansion: blaze-expand's, through the caller, who resolves each call's path.
///
/// A call carries the mark of its path's first word ([`BodyCall::path_mark`]):
/// `None` for a word as written in a file, the word's mark when a macro wrote
/// it. A `$crate` a macro wrote names the macro's crate only through that mark; where the name is
/// looked up is `mark_site::site_of` of it, never the text alone.
pub trait Expand {
    /// Expands a macro call in a body into `out`. A new body's calls start when
    /// [`Expand::begin_body`] is called. `cfg` is the set the body is lowered under: a `cfg!`
    /// of the call (or of its eager input) is answered by it, as the body's `#[cfg]`s are
    /// ([`crate::body::cfg_outcome`]), never by the expander's host.
    fn expand_body<'out>(
        &mut self,
        call: BodyCall<'_>,
        cfg: &mut dyn crate::body::Cfg,
        out: &mut BodyOut<'out>,
    ) -> Expansion using alloc: Alloc<'out>;

    /// A new body's lowering starts: the expansions of the last are no longer asked for.
    fn begin_body(&mut self) {}
}
