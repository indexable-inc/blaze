//! An [`Expand`] whose calls' paths are resolved by one [`MacroNames`]: a real build's is
//! the caller's resolver (the names library's `Names::macro_definition` in the body's
//! module, any crate). [`Lists`], the stand-in by last name over blaze-expand's builtins and
//! the caller's `macro_rules!` definitions, stays only for tests and census runs that have no
//! names. A macro lookup with no definition returns [`Expansion::Unsupported`] and
//! keeps its typed reason in a [`MacroFinding`]. The definitions and the host
//! ([`ExpandCx`]: the environment, cfg, included files, positions) are the caller's.
//!
//! An eager builtin (`concat!`, `env!`, `include_str!` and their kin) whose input has macro
//! calls is answered as blaze-expand asks ([`blaze_expand::Expanded::NeedsExpanded`]): each
//! nested call expanded as an eager input, sealed by its key, and the call made again with
//! the answers, to [`EAGER_DEPTH`] deep.

use blaze_expand::{
    BuiltinDerive, BuiltinFn, Call, CallSite, DefAt, DefSite, Delim, Eager, ExpandCx, Expanded, Export, GuardedVec, Hole, HoleOf, Inside, LitKind, LocalInner,
    LexError, MacroDefinition, NestedCall, NestedKind, Place, PlaceOf, Prepared, ProcKind, Raw, ReadAnswer, ReadKind, Reads, Spacing, StreamError, TokenKind, TokenStream, call_key, expand, expand_prepared, lex,
};
use blaze_ids::ContentId;
use blaze_own::{Alloc, DropWith, FixedString, cap};
use blaze_surface::{CrateItemKey, Edition};

use crate::body::expand::{BodyCall, BodyOut, CallInput, Expand, Expansion, InputMarks, LocalForm, LocalMacro, MacroLookupError};
use crate::scratch::{Guarded, guard, string, vector};

/// How deep eager inputs nest (`concat!(concat!(..))`) before the call is refused.
pub const EAGER_DEPTH: u32 = 8;

/// The definition a macro call's path names.
pub enum Resolved<'d, 'a> {
    /// A definition: a builtin, a proc macro (its expansion reaches the [`ExpandCx`]'s
    /// `run_proc_macro`), or a `macro_rules!` or `macro` prepared at each call.
    Def(MacroDefinition<'a>),
    /// A `macro_rules!` or `macro` the caller prepared once.
    Prepared(&'d Prepared<'d>),
    /// A `macro_rules!` or `macro` whose rules did not compile, kept once with the compile's
    /// error (blaze-scope's `Kept::Failed`): every call of it fails with `error`, never a
    /// compile tried again at each call.
    Failed { def: &'d MacroDefinition<'d>, error: blaze_expand::ExpandError },
}

/// What a call's path names for `kind` (a function-like call, an attribute or a derive), as
/// the caller resolves it (blaze-scope's `Names::macro_definition`
/// in the body's module), or [`Lists`]. An error is a path that names no macro: a body call's
/// [`MacroFinding`], an item-form call's [`NoMacro::expansion`], never looked up another way.
pub trait MacroNames<'d> {
    fn resolve<'a>(&self, path: &str, at: PathAt, kind: ProcKind, alloc: Alloc<'a>) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
    where
        'd: 'a;

    /// Where a `macro_rules!` the body itself writes is defined: the body's crate, which its
    /// `$crate` names. `None` when the resolver does not know it: a call of such a macro is
    /// then [`NoMacro::LocalWithoutCrate`], a finding, never resolved another way.
    fn local_site(&self) -> Option<DefSite> {
        None
    }

    /// The module of the innermost block an EXPANSION wrote that holds the body call at `call`
    /// (a range of `expansions.text`). A path of the call read at the call site is read there
    /// ([`PathAt::block`]). `Ok(None)`: no block an expansion wrote holds the call and binds
    /// names, so the path is read at the written call's block ([`PathAt::written`]). `Err`
    /// names why that block cannot be read. The default knows no blocks: `Ok(None)`.
    fn expansion_block(&self, expansions: crate::body::expand::Expansions<'_>, call: blaze_surface::Range) -> Result<Option<blaze_surface::ItemKey>, &'static str> {
        let _ = (expansions, call);
        Ok(None)
    }
}

/// Whether a call's `path` (as written, or an expansion's words with spaces) is read at the
/// call site by the Reference's rules ("Macros By Example", "Hygiene": `macro_rules!` "have
/// mixed-site hygiene ... other symbols are looked up at the macro invocation site"). It is
/// read there unless it starts at a root (`::`, `crate`, `$crate`, `self`, `super`, `Self`),
/// its first word has an opaque (def-site) mark, or it is a single-segment bare call carrying
/// a `#[macro_export(local_inner_macros)]` mark.
pub fn call_site_path(path: &str, mark: Option<crate::body::mark_site::TextMark>) -> bool {
    let absolute = path.trim_start().starts_with(':');
    let mut parts = path.split(|c: char| c == ':' || c.is_whitespace()).filter(|s| !s.is_empty());
    let first = parts.next().unwrap_or("");
    let segment_count = if first.is_empty() { 0 } else { 1 + parts.count() };
    !absolute
        && !first.is_empty()
        && !matches!(first, "$crate" | "crate" | "self" | "super" | "Self" | "{{root}}" | "<qualified>")
        && !mark.is_some_and(|m| m.transparency == blaze_expand::Transparency::Opaque)
        && crate::body::mark_site::local_inner_crate(mark, first, segment_count, absolute).is_none()
}

/// Expansion and template capture must select the same lexical definition.
pub(super) fn local_index(
    path: &str, mark: Option<crate::body::mark_site::TextMark>, locals: &[LocalMacro<'_>],
) -> Option<usize> {
    if locals.is_empty() || path.contains(':') || !call_site_path(path, mark) {
        return None;
    }
    let name = strip_raw_ident(path.trim());
    locals.iter().rposition(|l| strip_raw_ident(l.name) == name)
}

/// Why a call's path names no macro.
#[derive(Clone, Copy, Debug)]
pub enum NoMacro<'a> {
    /// No macro of its last name in [`Lists`] (the stand-in with no names).
    NotListed,
    /// Its mark gives the path no site (`crate::body::mark_site::site_of`): `$crate` no expansion
    /// wrote, or a relative path under a def-site mark with no module.
    Site(crate::body::mark_site::SiteRefused),
    /// The path as written is not a path (an empty segment, `$crate` past the first segment).
    NotAPath,
    /// A `macro_rules!` of the body names it, and the resolver gives no crate to define it in.
    LocalWithoutCrate,
    /// The names library's answer: the path names nothing usable, a procedural macro the
    /// caller has no runner for, or a source that makes no definition of this shape.
    Names(MacroLookupError<'a>),
    /// The call stands in a block an expansion wrote, and the resolver cannot read that block's
    /// names ([`MacroNames::expansion_block`]): the words name why. The path is not read at
    /// an outer block in its place, because the block may bind its first segment.
    Block(&'static str),
}


impl core::fmt::Display for NoMacro<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NoMacro::NotListed => f.write_str("no macro of this name in the stand-in lists"),
            NoMacro::Site(why) => write!(f, "{why}"),
            NoMacro::NotAPath => f.write_str("not a path"),
            NoMacro::LocalWithoutCrate => f.write_str("a `macro_rules!` of the body, and the resolver names no crate for it"),
            NoMacro::Names(MacroLookupError::NotFound(e) | MacroLookupError::Need(e) | MacroLookupError::Path(e)) => write!(f, "{e}"),
            NoMacro::Names(MacroLookupError::RefusedPath(e)) => write!(f, "{e} (a macro call of a module the path passes through was refused)"),
            NoMacro::Names(MacroLookupError::NoSource { krate, .. }) => {
                write!(f, "a macro of crate {krate} with no source (procedural, or not read)")
            }
            NoMacro::Names(MacroLookupError::Refused { category, cause }) => {
                write!(f, "its source makes no definition: {category} ({cause})")
            }
            NoMacro::Block(why) => write!(f, "the call stands in a block a macro expansion wrote, whose names cannot be read: {why} (statement.item.scope)"),
        }
    }
}

/// A body macro call that was not expanded, and is no error of the call itself: the call's
/// range (of the body's text: past the item's length, of an expansion appended to it), its
/// path as written and why.
#[derive(Debug)]
pub struct MacroFinding<'a> {
    pub at: blaze_surface::Range,
    pub path: crate::Guarded<'a, cap::String>,
    pub why: NotExpanded<'a>,
}

/// Why a body call has no expansion while the call itself is not in error.
#[derive(Debug)]
pub enum NotExpanded<'a> {
    /// Its path names no macro.
    NoMacro(NoMacro<'a>),
    /// It expanded, and its reads could not join the body's read list: an expansion whose
    /// reads are not kept would be a record valid past a change to what it read, so the call
    /// is not taken.
    ReadList(ReadLimit),
    /// Its path named a macro and expanding it failed: the expansion's own typed error.
    Failed(Failure<'a>),
}

/// Why a call whose path named a macro has no expansion: the call's own error or the
/// expander's stop, typed, so a body's finding names it (never a bare "failed").
#[derive(Debug)]
pub enum Failure<'a> {
    /// The expansion's first error ([`blaze_expand::Diagnostic::is_error`]), and the text that
    /// error names (its message, its expected token, its variable or path) from the
    /// expansion's notes.
    Diagnostic { diagnostic: blaze_expand::Diagnostic, text: crate::Guarded<'a, cap::String> },
    /// The expander stopped ([`blaze_expand::ExpandError`]).
    Expand(blaze_expand::ExpandError),
    /// The call's input, or a `macro_rules!` of the body, does not lex.
    Lex(LexError),
    /// The call's input could not be copied out of its stream.
    Stream(StreamError),
    /// The call's input has no delimiters around it.
    NoDelimiters,
    /// The body's `macro` it names is neither `macro m(params) { body }` nor `macro m { arms }`.
    Macro2Shape,
    /// The call's input is in an expansion this body has not made.
    NoExpansion { expansion: u32 },
    /// An eager macro's input holds a call that is not function-like.
    EagerNotFnLike { kind: NestedKind },
    /// An eager macro asked for its input's calls again, or past [`EAGER_DEPTH`] eager inputs.
    EagerAgain { depth: u32 },
}

impl core::fmt::Display for Failure<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        use blaze_expand::{Diagnostic as D, IncludeFailure as I};
        match self {
            // The expander's own words for a file the call reads (blaze-expand failed.rs
            // `Failed`'s display: "including `gen.in`: no such file"), as rustc names it at the
            // call ("couldn't read `src/gen.in`"): one wording for a body's call and a module's.
            Failure::Diagnostic { diagnostic: D::Include { why: why @ (I::Missing | I::NotUtf8 | I::DoesNotLex), .. }, text } => {
                let why = match why {
                    I::Missing => "no such file",
                    I::NotUtf8 => "not UTF-8",
                    I::DoesNotLex | I::Outside => "does not lex",
                };
                write!(f, "its expansion's error Include: including `{}`: {why}", text.as_str())
            }
            Failure::Diagnostic { diagnostic, text } => write!(f, "its expansion's error {}: `{}`", diagnostic_name(diagnostic), text.as_str()),
            Failure::Expand(e) => write!(f, "the expander stopped: {e:?}"),
            Failure::Lex(e) => write!(f, "its input does not lex: {e:?}"),
            Failure::Stream(e) => write!(f, "its input could not be copied: {e}"),
            Failure::NoDelimiters => f.write_str("its input has no delimiters"),
            Failure::Macro2Shape => f.write_str("the body's `macro` it names is neither `macro m(..) {..}` nor `macro m {..}`"),
            Failure::NoExpansion { expansion } => write!(f, "its input is in expansion {expansion}, which this body has not made"),
            Failure::EagerNotFnLike { kind } => write!(f, "an eager input holds a {kind:?} call"),
            Failure::EagerAgain { depth } => write!(f, "an eager macro asked for its input's calls again (eager depth {depth}, bound {EAGER_DEPTH})"),
        }
    }
}

/// A diagnostic's variant, as a name.
fn diagnostic_name(d: &blaze_expand::Diagnostic) -> &'static str {
    use blaze_expand::Diagnostic as D;
    match d {
        D::NoRuleMatched { .. } => "NoRuleMatched",
        D::Binding { .. } => "Binding",
        D::LeftoverTokens { .. } => "LeftoverTokens",
        D::LimitExceeded => "LimitExceeded",
        D::UnexpectedToken { .. } => "UnexpectedToken",
        D::BadDefinition { .. } => "BadDefinition",
        D::CompileError { .. } => "CompileError",
        D::EnvNotDefined { .. } => "EnvNotDefined",
        D::Include { why: blaze_expand::IncludeFailure::Outside, .. } => "Include (the path leaves the unit's source root: decision D60)",
        D::Include { .. } => "Include",
        D::Derive { .. } => "Derive",
        D::Builtin { .. } => "Builtin",
        D::ProcMacro { .. } => "ProcMacro",
        D::ProcMacroPanicked { .. } => "ProcMacroPanicked",
    }
}

/// The text a diagnostic names, from its expansion's `notes`.
fn diagnostic_text<'a>(d: &blaze_expand::Diagnostic, notes: &[u8]) -> crate::Guarded<'a, cap::String> using alloc: Alloc<'a> {
    use blaze_expand::Diagnostic as D;
    let t = match *d {
        D::NoRuleMatched { expected, .. } => expected,
        D::Binding { message, .. }
        | D::BadDefinition { message }
        | D::CompileError { message }
        | D::Derive { message }
        | D::Builtin { message, .. }
        | D::ProcMacro { message, .. }
        | D::ProcMacroPanicked { message } => message,
        D::EnvNotDefined { name, .. } => name,
        D::Include { path, .. } => path,
        D::LeftoverTokens { .. } | D::LimitExceeded | D::UnexpectedToken { .. } => blaze_expand::Text::EMPTY,
    };
    // The expander writes its notes as whole `str`s; a range off them is named as such.
    let slice = usize::try_from(t.at)
        .ok()
        .zip(usize::try_from(t.len).ok())
        .and_then(|(at, len)| notes.get(at..at.saturating_add(len)));
    let text = match slice.map(core::str::from_utf8) {
        Some(Ok(text)) => text,
        Some(Err(_)) | None => "(a range off the expansion's notes)",
    };
    crate::Guarded::from_str(text)
}

/// The bound a body's read list met.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadLimit {
    /// The list would pass `cap` reads ([`BODY_READ_CAP`], or [`ByName::with_read_cap`]'s).
    Cap(u32),
    /// The list's table would pass its encoding's bound.
    Table(StreamError),
}

/// The most reads one body's list holds ([`ByName::reads`]): far past any real body (a body
/// of tempo reads at most a few), and a bound on the record.
pub const BODY_READ_CAP: u32 = 1 << 16;

impl core::fmt::Display for NotExpanded<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NotExpanded::NoMacro(why) => write!(f, "{why}"),
            NotExpanded::ReadList(ReadLimit::Cap(cap)) => write!(f, "its reads would pass the body's read list's cap of {cap}"),
            NotExpanded::ReadList(ReadLimit::Table(e)) => write!(f, "its reads would pass the body's read list's bound: {e}"),
            NotExpanded::Failed(why) => write!(f, "{why}"),
        }
    }
}

/// Where a call's path is written: in a file's text (`mark: None`, resolved in the body's
/// module), or by a macro, whose words carry its mark: an expansion lowered in the body, or the
/// text of an item a macro wrote ([`BodyCall::path_mark`]). Its crate is what `$crate` (or the
/// `crate` an item text writes for it) names, and an opaque mark (`macro`) resolves at its
/// module.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PathAt {
    pub mark: Option<crate::body::mark_site::TextMark>,
    /// The range in the body's own text (item-relative, rule 71) of the call written there that
    /// this call is, or that it came from through expansions ([`BodyCall::written`]); `None`
    /// for a call outside a body's text (an item's, an eager call's input). A resolver
    /// that knows the body's blocks reads a call-site path in the innermost block holding the
    /// range (the Reference, "Statements": an item a block declares is in scope in that block
    /// only; an `extern crate .. as` in a derive's `const _: () = { .. };` is one).
    pub written: Option<blaze_surface::Range>,
    /// The module of the innermost block an expansion wrote that holds the call
    /// ([`MacroNames::expansion_block`]). When set, a call-site path is read there, before
    /// `written`'s block: proptest's `prop_assert!` writes `extern crate alloc;` and
    /// `alloc::format!(..)` in one `if` block of its expansion. `None` for a call that no such
    /// block holds.
    pub block: Option<blaze_surface::ItemKey>,
}

impl PathAt {
    /// The mark on the first word of the path that ends just before `open` (the call's `!`
    /// is at `open - 1`) in `stream`: walked back by the path's grammar (the Reference,
    /// "Paths": words joined by `::`), a word, then `::` and a word again while the path goes
    /// on; a keyword before the path (`return m!()`) is no segment of it.
    ///
    /// An invisible group's delimiters are no tokens of the path: a `$p:path` fragment is
    /// passed on in one (blaze-expand rules/transcribe.rs `var`), and the Reference, "Macros
    /// By Example", lets a `path` fragment name the macro of a call (`$p!(..)`). Its words keep
    /// the marks of the text that wrote them, so a `$crate` handed in as `$crate::m` names the
    /// crate of the macro that WROTE it (antithesis_sdk 0.3.0's `assert_sometimes_greater_than!`
    /// writes `$crate::numeric_guidance_helper!($crate::assert_sometimes, ..)`, whose
    /// transcriber calls `$assert!(..)`). Stopping at the group's `)` left the call with no
    /// mark, and its `$crate` was refused as written outside an expansion.
    fn before(stream: &TokenStream<'_>, open: u32) -> PathAt {
        let tokens = stream.tokens();
        let kind = |i: usize| tokens.get(i).map(|t| t.kind);
        let invisible = |i| matches!(kind(i), Some(TokenKind::Open(Delim::Invisible) | TokenKind::Close(Delim::Invisible)));
        // The token before `i` that is no invisible delimiter.
        let prev = |mut i: usize| -> Option<usize> {
            while i > 0 {
                i -= 1;
                if !invisible(i) {
                    return Some(i);
                }
            }
            None
        };
        let colon = |i: usize| matches!(kind(i), Some(TokenKind::Punct { char: ':', .. }));
        // From the `!`; each step moves to an earlier token, so the walk ends.
        let mut at = usize::try_from(open).unwrap_or(tokens.len()).saturating_sub(1).min(tokens.len());
        let mut first = None;
        while let Some(word) = prev(at) {
            if !matches!(kind(word), Some(TokenKind::Ident { .. })) {
                break;
            }
            first = Some(word);
            match prev(word).and_then(|second| Some((second, prev(second)?))) {
                Some((second, colon_one)) if colon(second) && colon(colon_one) => at = colon_one,
                Some(_) | None => break,
            }
        }
        PathAt { mark: first.and_then(|it| tokens.get(it)).and_then(|t| stream.non_transparent_mark(t.ctx)).map(crate::body::mark_site::TextMark::of), written: None, block: None }
    }

    /// The first identifier token of the path in `start..end` of `stream`, skipping any
    /// leading `::`, `$`, or `Delim::Invisible` delimiters (e.g. a `$p:path` fragment's
    /// invisible group: [`PathAt::before`]).
    fn of_range(stream: &TokenStream<'_>, start: usize, end: usize) -> PathAt {
        let slice = stream.tokens().get(start..end).unwrap_or(&[]);
        let first = slice.iter().find(|t| matches!(t.kind, TokenKind::Ident { .. }));
        let mark = first.and_then(|t| stream.non_transparent_mark(t.ctx));
        PathAt { mark: mark.map(crate::body::mark_site::TextMark::of), written: None, block: None }
    }
}

/// The stand-in resolution by a path's last name: blaze-expand's builtins, then `rules` (the
/// last of a name winning), then `then` when given (a proc-macro resolver).
pub struct Lists<'d> {
    pub rules: &'d [(&'d str, Prepared<'d>)],
    /// Where a builtin is defined: `$crate` of its expansion names this crate.
    pub builtin_at: DefAt,
    pub then: Option<&'d dyn MacroNames<'d>>,
}

impl<'d> MacroNames<'d> for Lists<'d> {
    fn resolve<'a>(&self, path: &str, at: PathAt, kind: ProcKind, alloc: Alloc<'a>) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
    where
        'd: 'a,
    {
        let name = last_name(path).ok_or(NoMacro::NotAPath)?;
        let rules = || self.rules.iter().rev().find(|(n, _)| *n == name).map(|(_, p)| Resolved::Prepared(p));
        let found = match kind {
            ProcKind::FnLike => match (0..=u8::MAX).map_while(BuiltinFn::from_byte).find(|it| it.name() == name) {
                Some(which) => Some(Resolved::Def(MacroDefinition::builtin_fn(which, self.builtin_at, alloc))),
                None => rules(),
            },
            ProcKind::Attr => rules(),
            ProcKind::Derive => (0..=u8::MAX)
                .map_while(BuiltinDerive::from_byte)
                .find(|it| it.name() == name)
                .map(|which| Resolved::Def(MacroDefinition::builtin_derive(which, self.builtin_at, alloc))),
        };
        match (found, self.then) {
            (Some(found), _) => Ok(found),
            (None, Some(then)) => then.resolve(path, at, kind, alloc),
            (None, None) => Err(NoMacro::NotListed),
        }
    }

    /// The stand-in has one crate: the builtins'.
    fn local_site(&self) -> Option<DefSite> {
        Some(self.builtin_at.site)
    }
}

/// Where [`ByName`] resolves: its own [`Lists`], or the caller's resolver.
enum Names<'d> {
    Lists(Lists<'d>),
    Caller(&'d dyn MacroNames<'d>),
}

/// The expander: see the module's doc.
pub struct ByName<'d, 'a, C> {
    names: Names<'d>,
    cx: C,
    buffers: Guarded<'a, BodyBuffers<'a>>,
    /// This body's read list: every outside read its expansions made (an `env!` name and
    /// value, an `include_str!`/`include_bytes!`/`include!` path and content digest), in call
    /// order, eager inputs' included. The body's record keeps it: a changed answer reruns
    /// exactly the bodies that read it.
    reads: Reads<'a>,
    /// The most reads `reads` takes ([`BODY_READ_CAP`] unless [`ByName::with_read_cap`]).
    read_cap: u32,
    alloc: Alloc<'a>,
}

#[blaze::linear]
struct BodyBuffers<'a> {
    /// This body's expansions, by [`CallInput::Expanded`]'s `expansion`: each one's key and
    /// tokens, while the body is lowered.
    expansions: cap::Vec<(ContentId, TokenStream<'a>)>,
    /// This body's calls whose path named no macro.
    findings: cap::Vec<MacroFinding<'a>>,
    /// This body's calls whose expansion joined reads to `reads`, each with its span
    /// ([`crate::body::call_reads::CallReads`]): where a proc macro's read is placed (D111).
    call_reads: cap::Vec<crate::body::call_reads::CallReads<'a>>,
}

impl<'a> DropWith<Alloc<'a>> for BodyBuffers<'a> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { expansions, findings, call_reads } = self;
        expansions.drop_with(alloc);
        findings.drop_with(alloc);
        call_reads.drop_with(alloc);
    }
}

/// Why a call has no expansion.
enum Refused<'a> {
    /// No macro of the name.
    Unknown(NoMacro<'a>),
    /// Its reads could not join the body's read list.
    ReadList(ReadLimit),
    /// The expansion is an error, or eager inputs nest too deep.
    Failed(Failure<'a>),
}

// TokenStream::copy_in indexes each source token directly. Validate the whole
// range (including any delimiters) before stripping or copying any of it.
fn token_range(
    stream: &TokenStream<'_>, start: usize, end: usize, strip: bool,
) -> Option<core::ops::Range<usize>> {
    let tokens = stream.tokens().get(start..end)?;
    if strip {
        if tokens.len() < 2 || stream.close_of(start) != Some(end - 1) {
            return None;
        }
        Some(start + 1..end - 1)
    } else {
        Some(start..end)
    }
}

impl<'d: 'a, 'a, C: ExpandCx> ByName<'d, 'a, C> {
    /// Resolving by last name over blaze-expand's builtins and `rules` ([`Lists`]).
    pub fn new(rules: &'d [(&'d str, Prepared<'d>)], builtin_at: DefAt, cx: C, alloc: Alloc<'a>) -> Self {
        let names = Names::Lists(Lists { rules, builtin_at, then: None });
        Self::over(names, cx, alloc)
    }

    /// Resolving every call's path through `names` alone.
    pub fn with_names(names: &'d dyn MacroNames<'d>, cx: C, alloc: Alloc<'a>) -> Self {
        Self::over(Names::Caller(names), cx, alloc)
    }

    fn over(names: Names<'d>, cx: C, alloc: Alloc<'a>) -> Self {
        ByName {
            names,
            cx,
            buffers: guard(
                BodyBuffers { expansions: cap::Vec::new(), findings: cap::Vec::new(), call_reads: cap::Vec::new() },
                alloc,
            ),
            reads: Reads::new_in(alloc),
            read_cap: BODY_READ_CAP,
            alloc,
        }
    }

    /// The same expander with a body's read list bounded at `cap` reads: a call whose reads
    /// would pass it is a [`NotExpanded::ReadList`] finding.
    #[must_use]
    pub fn with_read_cap(mut self, cap: u32) -> Self {
        self.read_cap = cap;
        self
    }

    /// Joins an expansion's reads to the body's list, or names the bound it would pass.
    fn join_reads(&mut self, reads: &Reads<'_>) -> Result<(), ReadLimit> {
        if self.reads.list().len().checked_add(reads.list().len())
            .and_then(|n| u32::try_from(n).ok()).map_or(true, |n| n > self.read_cap) {
            return Err(ReadLimit::Cap(self.read_cap));
        }
        self.reads.extend(reads).map_err(ReadLimit::Table)
    }

    /// The body calls of the body lowered last whose path named no macro, in source order.
    pub fn findings(&self) -> &[MacroFinding<'a>] {
        &self.buffers.findings
    }

    /// The read list of the body lowered last ([`ByName::reads`]'s field doc).
    pub fn reads(&self) -> &Reads<'a> {
        &self.reads
    }

    /// The calls of the body lowered last whose expansion joined reads, in call order, each
    /// with its span of [`ByName::reads`] (blaze-ladder front2 `body_left` files D111 from them).
    pub fn call_reads(&self) -> &[crate::body::call_reads::CallReads<'a>] {
        &self.buffers.call_reads
    }

    /// Keeps the span of the read list the call at `at` (written `path`) joined since `before`
    /// reads, when it joined any.
    fn note_reads(&mut self, at: Option<blaze_surface::Range>, path: &str, shape: blaze_surface::CallShape, before: usize) {
        let after = self.reads.list().len();
        if after > before {
            with alloc = self.alloc {
                self.buffers.call_reads.reserve(1);
                let path = crate::Guarded::from_str(path);
                self.buffers.call_reads.push(crate::body::call_reads::CallReads { at, path, shape, reads: before..after });
            }
        }
    }

    fn note_finding(&mut self, at: blaze_surface::Range, path: &str, why: NotExpanded<'a>) {
        with alloc = self.alloc {
            self.buffers.findings.reserve(1);
            let path = crate::Guarded::from_str(path);
            self.buffers.findings.push(MacroFinding { at, path, why });
        }
    }

    fn resolve(&self, path: &str, at: PathAt, kind: ProcKind) -> Result<Resolved<'d, 'a>, NoMacro<'a>> {
        match &self.names {
            Names::Lists(lists) => lists.resolve(path, at, kind, self.alloc),
            Names::Caller(names) => names.resolve(path, at, kind, self.alloc),
        }
    }

    fn local_site(&self) -> Option<DefSite> {
        match &self.names {
            Names::Lists(lists) => lists.local_site(),
            Names::Caller(names) => names.local_site(),
        }
    }

    /// Copies tokens `start..end` (stripping outer delimiters when `strip_delims` is true)
    /// from an earlier body expansion and seals them with that expansion's key.
    fn expanded_slice(&self, expansion: u32, start: u32, end: u32, strip_delims: bool) -> Result<TokenStream<'a>, Refused<'a>> {
        let (key, tokens) =
            usize::try_from(expansion).ok().and_then(|i| self.buffers.expansions.get(i)).ok_or(Refused::Failed(Failure::NoExpansion { expansion }))?;
        let range = token_range(tokens, crate::wide(start), crate::wide(end), strip_delims).ok_or(Refused::Failed(Failure::NoDelimiters))?;
        let mut copy = tokens.copy_in(range, self.alloc).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
        copy.seal(*key);
        Ok(copy)
    }

    /// The `macro_rules!` or `macro` of the body a single-name `path` names (the last written
    /// of the name in scope), as a definition in the body's crate at `edition`.
    fn local(&self, written: LocalMacro<'_>, edition: Edition) -> Result<MacroDefinition<'a>, Refused<'a>> {
        let site = self.local_site().ok_or(Refused::Unknown(NoMacro::LocalWithoutCrate))?;
        let at = DefAt { site, edition, export: Export::Local, local_inner: LocalInner::No, transparency: None };
        let lex_text = |text: &str, marks: InputMarks<'_>| match marks.is_empty() {
            true => lex(text, edition, self.alloc),
            false => blaze_expand::lex_marked(text, edition, &|at| marks.mark_at(at), self.alloc),
        };
        match written.form {
            LocalForm::Rules { text, marks } => {
                lex_text(text, marks).map(|body| MacroDefinition::rules(body, at)).map_err(|e| Refused::Failed(Failure::Lex(e)))
            }
            LocalForm::RulesExpanded { expansion, start, end } => {
                self.expanded_slice(expansion, start, end, true).map(|body| MacroDefinition::rules(body, at))
            }
            LocalForm::Macro2 { text, marks } => lex_text(text, marks)
                .map_err(|e| Refused::Failed(Failure::Lex(e)))
                .and_then(|stream| macro2_of_stream(&stream, at, self.alloc).map_err(Refused::Failed)),
            LocalForm::Macro2Expanded { expansion, start, end } => self
                .expanded_slice(expansion, start, end, false)
                .and_then(|stream| macro2_of_stream(&stream, at, self.alloc).map_err(Refused::Failed)),
        }
    }

    /// Where the path of `call` is written: a call in text takes its first word's mark from the
    /// lowering (the item's own words keep theirs when a macro wrote the item: a `$crate` it
    /// wrote is the word `crate` there, its crate only in the mark).
    fn path_at(&self, call: &BodyCall<'_>) -> PathAt {
        match call.input {
            CallInput::Text(_) => PathAt { mark: call.path_mark, written: Some(call.written), block: None },
            // A call an expansion wrote: its path's mark from its first word, and the written
            // call it came from (`BodyCall::written`), where a call-site path is read.
            CallInput::Expanded { expansion, start, .. } => {
                let at = usize::try_from(expansion).ok().and_then(|i| self.buffers.expansions.get(i)).map_or(PathAt::default(), |(_, tokens)| PathAt::before(tokens, start));
                PathAt { written: Some(call.written), ..at }
            }
        }
    }

    /// The tokens inside `call`'s delimiters and its [`CallSite`] (imported into the returned
    /// stream so `site.ctx` is a context of `Call::input`). A text input is lexed with its words'
    /// `marks` (blaze-expand `lex_marked`); an expanded input takes its tokens and path context
    /// from the outer expansion stream before sealing with that expansion's key.
    fn input_and_site(
        &self,
        input: CallInput<'_>,
        marks: InputMarks<'_>,
        at: PathAt,
        edition: Edition,
    ) -> Result<(TokenStream<'a>, CallSite), Refused<'a>> {
        match input {
            CallInput::Text(text) => {
                let lexed = match marks.is_empty() {
                    true => lex(text, edition, self.alloc),
                    false => blaze_expand::lex_marked(text, edition, &|at| marks.mark_at(at), self.alloc),
                }
                .map_err(|e| Refused::Failed(Failure::Lex(e)))?;
                let range = token_range(&lexed, 0, lexed.len(), true).ok_or(Refused::Failed(Failure::NoDelimiters))?;
                let mut stream = lexed.copy_in(range, self.alloc).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                let site = CallSite::from_text_mark(at.mark, &mut stream, edition).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                Ok((stream, site))
            }
            CallInput::Expanded { expansion, start, end } => {
                let (key, tokens) = usize::try_from(expansion)
                    .ok()
                    .and_then(|i| self.buffers.expansions.get(i))
                    .ok_or(Refused::Failed(Failure::NoExpansion { expansion }))?;
                let range = token_range(tokens, crate::wide(start), crate::wide(end), true).ok_or(Refused::Failed(Failure::NoDelimiters))?;
                let s = range.start - 1;
                let mut copy = tokens.copy_in(range, self.alloc).map_err(|err| Refused::Failed(Failure::Stream(err)))?;
                let site = CallSite::before_open(tokens, s, &mut copy, edition).map_err(|err| Refused::Failed(Failure::Stream(err)))?;
                copy.seal(*key);
                Ok((copy, site))
            }
        }
    }

    /// One frame on [`ByName::call`]'s explicit eager-expansion stack.
    #[expect(clippy::too_many_arguments, reason = "eager macro frame inputs, each named")]
    fn call_frame(
        &self,
        path: &str,
        at: PathAt,
        input: TokenStream<'a>,
        site: CallSite,
        edition: Edition,
        inside: Inside,
        depth: u32,
        scope: &CallScope<'_>,
        written: Option<u32>,
    ) -> Result<CallFrame<'d, 'a>, Refused<'a>> {
        // The written call this one is, or is nested in through eager input: a nested call's
        // own `PathAt` has none (`PathAt::of`), so the outermost's is carried down.
        let written = at.written.map(|range| range.start).or(written);
        // Use the feed's mark for the outer call so the capture stack and
        // expander agree even when the path was forwarded as a fragment.
        let mark = if depth == 0 { scope.call.path_mark.or(at.mark) } else { at.mark };
        let local = local_index(path, mark, scope.call.locals);
        let resolved = match local {
            Some(i) => Resolved::Def(self.local(*scope.call.locals.get(i).ok_or(Refused::Unknown(NoMacro::NotListed))?, edition)?),
            None => {
                // Resolve each path at its own site. The enclosing expansion
                // stays available to eager children of absolute calls.
                let mut at = at;
                let call = scope.call;
                if call.range.start >= call.expansions.item_len && call_site_path(path, at.mark) {
                    let block = scope.block.get_or_init(|| match &self.names {
                        Names::Lists(_) => Ok(None),
                        Names::Caller(names) => names.expansion_block(call.expansions, call.range),
                    });
                    at.block = (*block).map_err(|why| Refused::Unknown(NoMacro::Block(why)))?;
                }
                self.resolve(path, at, ProcKind::FnLike).map_err(Refused::Unknown)?
            }
        };
        Ok(CallFrame {
            input,
            site,
            resolved,
            inside,
            depth,
            written,
            written_range: at.written,
            local: local.is_some(),
            answers: vector::<TokenStream<'a>>(self.alloc),
            pending: None,
        })
    }

    /// Expands `name!(input)`: its key, its expansion's tokens, and whether the macro is defined
    /// in a crate other than the caller's own (`non_local`).
    #[expect(clippy::too_many_arguments, reason = "body macro call inputs, each named")]
    fn call(
        &mut self,
        path: &str,
        at: PathAt,
        input: TokenStream<'a>,
        site: CallSite,
        edition: Edition,
        inside: Inside,
        depth: u32,
        body_call: BodyCall<'_>,
        mut cfg: Option<&mut (dyn crate::body::Cfg + '_)>,
        written: Option<u32>,
    ) -> Result<(ContentId, TokenStream<'a>, bool, bool), Refused<'a>> {
        let alloc = self.alloc;
        let mut parents = vector::<CallFrame<'d, 'a>>(alloc);
        let scope = CallScope { call: body_call, block: core::cell::OnceCell::new() };
        let mut current = self.call_frame(path, at, input, site, edition, inside, depth, &scope, written)?;
        loop {
            // Each completed child contributes one answer in the expander's order.
            if let Some(&n) = current.pending.as_ref().and_then(|calls| calls.get(current.answers.len())) {
                if n.kind != NestedKind::FnLike {
                    return Err(Refused::Failed(Failure::EagerNotFnLike { kind: n.kind }));
                }
                let path = token_range(&current.input, crate::wide(n.path.start), crate::wide(n.path.end), false)
                    .filter(|path| !path.is_empty()).ok_or(Refused::Unknown(NoMacro::NotAPath))?;
                let (path_start, path_end) = (path.start, path.end);
                let mut child_path = string(alloc);
                with alloc = alloc { push_path_text(&current.input, path_start, path_end, &mut child_path) };
                let inner = token_range(&current.input, crate::wide(n.args.start), crate::wide(n.args.end), true)
                    .ok_or(Refused::Failed(Failure::NoDelimiters))?;
                let mut args = current
                    .input
                    .copy_in(inner, self.alloc)
                    .map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                let child_site = CallSite::from_path(&current.input, path_start..path_end, &mut args, edition)
                    .map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                let child_at = PathAt {
                    written: current.written_range,
                    ..PathAt::of_range(&current.input, path_start, path_end)
                };
                let child = self.call_frame(
                    &child_path,
                    child_at,
                    args,
                    child_site,
                    edition,
                    Inside::EagerInput,
                    current.depth + 1,
                    &scope,
                    current.written,
                )?;
                with alloc = alloc {
                    parents.reserve(1);
                    parents.push(current);
                }
                current = child;
                continue;
            }
            let (key, result) = {
                let (def, prepared) = match &current.resolved {
                    Resolved::Def(def) => (def, None),
                    Resolved::Prepared(prepared) => (prepared.def(), Some(*prepared)),
                    // The kept compile error, as a call whose expansion stopped reports it.
                    Resolved::Failed { error, .. } => return Err(Refused::Failed(Failure::Expand(*error))),
                };
                let mut refs = vector::<&TokenStream<'a>>(alloc);
                with alloc = alloc {
                    for answer in current.answers.iter() {
                        refs.push(answer);
                    }
                }
                let call = Call {
                    kind: blaze_expand::CallKind::FnLike { args: &current.input },
                    site: current.site,
                    eager: Eager { inside: current.inside, answers: &refs },
                };
                let key = call_key(def, &call).0;
                let result = match cfg.as_deref_mut() {
                    Some(cfg) => {
                        let cx = BodyCx { host: &self.cx, cfg: core::cell::RefCell::new(cfg), alloc: self.alloc, written: current.written };
                        expand_with(def, prepared, &call, &cx, self.alloc)
                    }
                    None => expand_with(def, prepared, &call, &self.cx, self.alloc),
                };
                (key, result)
            };
            match result {
                // An expansion's reads join the body's list whether it succeeded or ended in
                // the call's error: a missing `include_str!` file or an unset `env!` is an
                // answer the error depends on (creating the file reruns the body).
                Ok(Expanded::Expansion(exp)) => {
                    self.join_reads(&exp.reads).map_err(Refused::ReadList)?;
                    if let Some(diagnostic) = exp.diagnostics.iter().find(|d| d.is_error()) {
                        let text = with alloc = alloc { diagnostic_text(diagnostic, &exp.notes) };
                        return Err(Refused::Failed(Failure::Diagnostic { diagnostic: *diagnostic, text }));
                    }
                    let tokens = if exp.holes.is_empty() {
                        exp.tokens
                    } else {
                        self.fill_holes(&exp.tokens, &exp.holes, current.written)?
                    };
                    if !parents.is_empty() {
                        let mut tokens = tokens;
                        tokens.seal(key);
                        // An eager-input call (e.g. `csi!("{};{}H")` inside `format_args!`, or
                        // `row_select!()` inside `concat!`) may expand to another macro call
                        // (`concat!("\x1B[", "{};{}H")`, `$crate::helper!(..)`): keep reducing
                        // single function-like calls up to `EAGER_DEPTH` before answering the
                        // enclosing eager builtin.
                        if let Some(next_call) = one_call(&tokens) {
                            if current.depth >= EAGER_DEPTH {
                                return Err(Refused::Failed(Failure::EagerAgain { depth: current.depth }));
                            }
                            let mut next_path = string(alloc);
                            with alloc = alloc { push_path_text(&tokens, next_call.path.0, next_call.path.1, &mut next_path) };
                            let mut next_args = tokens
                                .copy_in(next_call.open + 1..next_call.close, self.alloc)
                                .map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                            let next_site = CallSite::from_path(&tokens, next_call.path.0..next_call.path.1, &mut next_args, edition)
                                .map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                            let next_at = PathAt {
                                written: current.written_range,
                                ..PathAt::of_range(&tokens, next_call.path.0, next_call.path.1)
                            };
                            current = self.call_frame(
                                &next_path,
                                next_at,
                                next_args,
                                next_site,
                                edition,
                                Inside::EagerInput,
                                current.depth + 1,
                                &scope,
                                current.written,
                            )?;
                            continue;
                        }
                        if let Some(mut parent) = parents.pop() {
                            with alloc = alloc {
                                parent.answers.reserve(1);
                                parent.answers.push(tokens);
                            }
                            current = parent;
                        }
                    } else {
                        let def_krate = match &current.resolved {
                            Resolved::Def(def) => def.site().krate,
                            Resolved::Prepared(prepared) => prepared.def().site().krate,
                            Resolved::Failed { def, .. } => def.site().krate,
                        };
                        let non_local = self.local_site().is_some_and(|local| def_krate != local.krate);
                        return Ok((key, tokens, non_local, current.local));
                    }
                }
                Ok(Expanded::NeedsExpanded(nested)) if !nested.is_empty() && current.answers.is_empty() && current.depth < EAGER_DEPTH => {
                    current.pending = Some(nested);
                }
                Ok(Expanded::NeedsExpanded(_)) => return Err(Refused::Failed(Failure::EagerAgain { depth: current.depth })),
                Err(e) => return Err(Refused::Failed(Failure::Expand(e))),
            }
        }
    }

    /// Replaces placeholder tokens recorded in `holes` (`line!()`, `column!()`, `file!()`,
    /// `module_path!()` outside eager input) with the host's answer at `written`, recording each
    /// answered read. When the host refuses a position (e.g. a stub host with no place), the
    /// placeholder token stands.
    fn fill_holes(&mut self, from: &TokenStream<'a>, holes: &[Hole], written: Option<u32>) -> Result<TokenStream<'a>, Refused<'a>> {
        let mut out = TokenStream::new_in(self.alloc);
        let mut next_hole = 0usize;
        for at in 0..from.len() {
            let hole = holes.get(next_hole).filter(|h| usize::try_from(h.token).ok() == Some(at));
            let Some(hole) = hole else {
                out.push_from(from, at).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                continue;
            };
            next_hole += 1;
            let (ask, read_kind, number) = match hole.of {
                HoleOf::Line => (PlaceOf::Line, ReadKind::Line, true),
                HoleOf::Column => (PlaceOf::Column, ReadKind::Column, true),
                HoleOf::File => (PlaceOf::File, ReadKind::File, false),
                HoleOf::ModulePath => (PlaceOf::ModulePath, ReadKind::ModulePath, false),
            };
            let got = match written {
                Some(call) => self.cx.place_of_call(ask, call),
                None => self.cx.place(ask),
            };
            let Ok(place) = got else {
                out.push_from(from, at).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                continue;
            };
            if usize::try_from(self.read_cap).is_ok_and(|cap| self.reads.list().len() >= cap) {
                return Err(Refused::ReadList(ReadLimit::Cap(self.read_cap)));
            }
            self.reads.push(read_kind, "", ReadAnswer::of_place(place)).map_err(|e| Refused::ReadList(ReadLimit::Table(e)))?;
            let Some(tok) = from.tokens().get(at) else {
                continue;
            };
            let ctx = out.import_ctx(from, tok.ctx).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
            match (place, number) {
                (Place::Number(value), true) => {
                    use core::fmt::Write;
                    let mut text = FixedString::<13>::new();
                    if write!(text, "{value}u32").is_err() {
                        return Err(Refused::Failed(Failure::Stream(StreamError::TooLarge { table: blaze_expand::Table::Text })));
                    }
                    let kind = TokenKind::Literal { kind: LitKind::Integer, suffix_len: 3, spacing: Spacing::Alone };
                    out.push(kind, text.as_str(), ctx).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                }
                (Place::Text(value), false) => {
                    // `TokenStream` stores the unquoted body of `LitKind::Str` and wraps it in
                    // `"` quotes on print (matching `blaze_expand::builtin::push_str_literal`).
                    let mut text = string(self.alloc);
                    with alloc = self.alloc {
                        for ch in value.chars() {
                            match ch {
                                '\\' => text.push_str("\\\\"),
                                '"' => text.push_str("\\\""),
                                '\n' => text.push_str("\\n"),
                                '\r' => text.push_str("\\r"),
                                '\t' => text.push_str("\\t"),
                                '\0' => text.push_str("\\0"),
                                c if c.is_control() => {
                                    use core::fmt::Write;
                                    let mut escaped = FixedString::<10>::new();
                                    write!(escaped, "\\u{{{:x}}}", u32::from(c))
                                        .map_err(|_| Refused::Failed(Failure::Stream(StreamError::TooLarge { table: blaze_expand::Table::Text })))?;
                                    text.push_str(escaped.as_str());
                                }
                                c => text.push(c),
                            }
                        }
                    }
                    let kind = TokenKind::Literal { kind: LitKind::Str, suffix_len: 0, spacing: Spacing::Alone };
                    out.push(kind, text.as_str(), ctx).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                }
                (Place::Text(_), true) | (Place::Number(_), false) => {
                    out.push_from(from, at).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                }
            }
        }
        Ok(out)
    }
}

/// One lazy lookup per eager call tree. An absolute call with no
/// call-site children never needs a readable block.
struct CallScope<'s> {
    call: BodyCall<'s>,
    block: core::cell::OnceCell<Result<Option<blaze_surface::ItemKey>, &'static str>>,
}

/// One frame on [`ByName::call`]'s eager-input stack.
struct CallFrame<'d, 'a> {
    input: TokenStream<'a>,
    site: CallSite,
    resolved: Resolved<'d, 'a>,
    inside: Inside,
    depth: u32,
    written: Option<u32>,
    written_range: Option<blaze_surface::Range>,
    local: bool,
    answers: Guarded<'a, cap::Vec<TokenStream<'a>>>,
    /// Keep the expander's original column only when it requests eager input.
    pending: Option<GuardedVec<'a, NestedCall>>,
}

/// The body's `macro` whose trees after its name are `stream`, defined `at`: `(params) { body }`
/// one function-like rule, `{ arms }` arms as a `macro_rules!` has; the params and the body
/// are the tokens inside their delimiters, as blaze-scope makes a module's `macro`
/// (task/lower.rs, `ItemDetail::MacroDef`).
fn macro2_of_stream<'a>(stream: &TokenStream<'_>, at: DefAt, alloc: Alloc<'a>) -> Result<MacroDefinition<'a>, Failure<'a>> {
    use blaze_expand::Delim;
    let tokens = stream.tokens();
    let group = |open: usize, delim: Delim| {
        if tokens.get(open)?.kind == TokenKind::Open(delim) {
            stream.close_of(open)
        } else {
            None
        }
    };
    let inside = |open: usize, close: usize| stream.copy_in(open + 1..close, alloc).map_err(Failure::Stream);
    let (params, body_open) = match group(0, Delim::Paren) {
        Some(close) => (Some(inside(0, close)?), close + 1),
        None => (None, 0),
    };
    let body_close = group(body_open, Delim::Brace).ok_or(Failure::Macro2Shape)?;
    if body_close + 1 != tokens.len() {
        return Err(Failure::Macro2Shape);
    }
    Ok(MacroDefinition::macro2(params, inside(body_open, body_close)?, at))
}

/// [`expand_prepared`] of a definition prepared once, else [`expand`].
fn expand_with<'a>(
    def: &MacroDefinition<'_>,
    prepared: Option<&Prepared<'_>>,
    call: &Call<'_>,
    cx: &impl ExpandCx,
    alloc: Alloc<'a>,
) -> Result<Expanded<'a>, blaze_expand::ExpandError> {
    match prepared {
        Some(prepared) => expand_prepared(prepared, call, cx, alloc),
        None => expand(def, call, cx, alloc),
    }
}

/// The host of one body call: its `cfg!` answered by the set the body is lowered under
/// ([`crate::body::cfg_outcome`]), the one answer its `#[cfg]`s get too; every other read is the
/// caller's host's. A host answering `cfg!` on its own could disagree with the body's
/// `#[cfg]`s, or refuse what the body's set answers.
struct BodyCx<'x, 'c, 'm, C> {
    host: &'x C,
    cfg: core::cell::RefCell<&'x mut (dyn crate::body::Cfg + 'c)>,
    /// The predicate's scratch.
    alloc: Alloc<'m>,
    /// The first byte, in the body's own text (item-relative, rule 71), of the written call
    /// this expansion comes from ([`BodyCall::written`]): what `line!()`/`column!()` in eager
    /// input place (core `line!`: "the first macro invocation leading up to the expansion"),
    /// asked of the host by [`ExpandCx::place_of_call`]. `None`: no written call (the host's
    /// `place`, which refuses them).
    written: Option<u32>,
}

impl<C: ExpandCx> ExpandCx for BodyCx<'_, '_, '_, C> {
    fn env(&self, name: &str) -> Result<Option<&str>, blaze_expand::HostError> {
        self.host.env(name)
    }

    fn cfg(&self, predicate: &TokenStream<'_>) -> Result<bool, blaze_expand::HostError> {
        crate::body::cfg_outcome(predicate, &mut **self.cfg.borrow_mut(), self.alloc)
    }

    fn cfg_version_enabled(&self) -> bool {
        self.cfg.borrow().cfg_version_enabled()
    }

    fn blaze_edition(&self) -> Option<blaze_expand::BlazeEdition> {
        self.host.blaze_edition()
    }

    fn allows_library_macros(&self, krate: CrateItemKey) -> bool {
        self.host.allows_library_macros(krate)
    }

    fn include(&self, path: &str, how: blaze_expand::IncludeAs) -> Result<blaze_expand::Included<'_>, blaze_expand::HostError> {
        self.host.include(path, how)
    }

    fn place(&self, what: blaze_expand::PlaceOf) -> Result<blaze_expand::Place<'_>, blaze_expand::HostError> {
        match self.written {
            Some(call) => self.host.place_of_call(what, call),
            None => self.host.place(what),
        }
    }

    fn run_proc_macro<'b>(
        &self,
        def: &MacroDefinition<'_>,
        call: blaze_expand::ProcCall<'_>,
        alloc: Alloc<'b>,
    ) -> Result<blaze_expand::Produced<'b>, blaze_expand::HostError> {
        self.host.run_proc_macro(def, call, alloc)
    }
}

/// A single function-like macro call found in an eager-input expansion (`path!(args)`).
struct EagerCall {
    path: (usize, usize),
    open: usize,
    close: usize,
}

/// Peel enclosing invisible groups in linear time. Once the outer pair
/// validates the whole stream, the shallowest later non-close determines
/// how many leading openers stay open until the final run of closes.
fn peeled(stream: &TokenStream<'_>) -> (usize, usize) {
    let tokens = stream.tokens();
    let mut wrappers = tokens.iter().take_while(|t| t.kind == TokenKind::Open(Delim::Invisible)).count();
    if wrappers == 0 || stream.close_of(0) != tokens.len().checked_sub(1) {
        return (0, tokens.len());
    }
    let mut depth = wrappers;
    for token in tokens.iter().skip(wrappers) {
        if matches!(token.kind, TokenKind::Close(_)) {
            depth -= 1;
        } else {
            wrappers = wrappers.min(depth);
            if matches!(token.kind, TokenKind::Open(_)) {
                depth += 1;
            }
        }
    }
    (wrappers, tokens.len() - wrappers)
}

fn is_punct(stream: &TokenStream<'_>, at: usize, c: char) -> bool {
    matches!(stream.tokens().get(at).map(|t| t.kind), Some(TokenKind::Punct { char, .. }) if char == c)
}

fn is_colons(stream: &TokenStream<'_>, at: usize) -> bool {
    is_punct(stream, at, ':') && is_punct(stream, at + 1, ':')
}

/// `$crate` at `at`: either a `$` followed by `crate`, or one `$crate` identifier token.
fn dollar_crate(stream: &TokenStream<'_>, at: usize) -> Option<usize> {
    if is_punct(stream, at, '$')
        && matches!(stream.tokens().get(at + 1).map(|t| t.kind), Some(TokenKind::Ident { .. }))
        && stream.text_at(at + 1) == "crate"
    {
        return Some(2);
    }
    (matches!(stream.tokens().get(at)?.kind, TokenKind::Ident { .. }) && stream.text_at(at) == "$crate").then_some(1)
}

/// The stream as ONE function-like call `path!(..)` (any delimiter; path segments words or
/// `$crate`, joined by `::`, a leading `::` allowed, `Delim::Invisible` wrappers peeled), or
/// `None`.
fn one_call(stream: &TokenStream<'_>) -> Option<EagerCall> {
    let (lo, hi) = peeled(stream);
    let tokens = stream.tokens();
    let skip_inv = |mut i: usize| -> usize {
        while i < hi
            && tokens.get(i).is_some_and(|t| matches!(t.kind, TokenKind::Open(Delim::Invisible) | TokenKind::Close(Delim::Invisible)))
        {
            i += 1;
        }
        i
    };
    let path_start = skip_inv(lo);
    let mut i = path_start;
    if is_colons(stream, i) {
        i = skip_inv(i + 2);
    }
    let mut last_ident;
    loop {
        match (dollar_crate(stream, i), tokens.get(i).map(|t| t.kind)) {
            (Some(n), _) => {
                last_ident = None;
                i = skip_inv(i + n);
            }
            (None, Some(TokenKind::Ident { .. })) => {
                last_ident = Some(i);
                i = skip_inv(i + 1);
            }
            (None, None | Some(TokenKind::Punct { .. } | TokenKind::Literal { .. } | TokenKind::Open(_) | TokenKind::Close(_))) => return None,
        }
        if is_colons(stream, i) {
            i = skip_inv(i + 2);
        } else {
            break;
        }
    }
    let last = last_ident?;
    if tokens.get(last).is_some_and(|t| matches!(t.kind, TokenKind::Ident { raw: Raw::No, .. }))
        && matches!(
            stream.text_at(last),
            "crate"
                | "self"
                | "super"
                | "Self"
                | "$crate"
                | "if"
                | "while"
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
    {
        return None;
    }
    let path = (path_start, i);
    if !is_punct(stream, i, '!') {
        return None;
    }
    let open = i + 1;
    if !matches!(tokens.get(open)?.kind, TokenKind::Open(Delim::Paren | Delim::Bracket | Delim::Brace)) {
        return None;
    }
    let close = stream.close_of(open)?;
    (close + 1 == hi).then_some(EagerCall { path, open, close })
}

/// Appends the path `stream`'s tokens `start..end` write (`a::b`, `$crate::b`, `::core::concat`)
/// to `out`, skipping `Delim::Invisible` wrappers.
fn push_path_text(stream: &TokenStream<'_>, start: usize, end: usize, out: &mut cap::String) using alloc: Alloc<'_> {
    for at in start..end {
        match stream.tokens().get(at).map(|t| t.kind) {
            Some(TokenKind::Ident { .. }) => out.push_str(stream.text_at(at)),
            Some(TokenKind::Punct { char: ':', .. }) => out.push(':'),
            Some(TokenKind::Punct { char: '$', .. }) => out.push('$'),
            None | Some(TokenKind::Punct { .. } | TokenKind::Literal { .. } | TokenKind::Open(_) | TokenKind::Close(_)) => {}
        }
    }
}

/// The last name of a path as written (`a::b`, or in an expansion `a : : b`).
fn last_name(path: &str) -> Option<&str> {
    path.rsplit(|c: char| !(c.is_alphanumeric() || c == '_')).find(|it| !it.is_empty())
}

impl<'d: 'a, 'a, C: ExpandCx> Expand for ByName<'d, 'a, C> {

    fn expand_body<'out>(
        &mut self, call: BodyCall<'_>, cfg: &mut dyn crate::body::Cfg, out: &mut BodyOut<'out>,
    ) -> Expansion using alloc: Alloc<'out> {
        let at = self.path_at(&call);
        let before = self.reads.list().len();
        let result = self
            .input_and_site(call.input, call.input_marks, at, call.edition)
            .and_then(|(input, site)| self.call(call.path, at, input, site, call.edition, Inside::Plain, 0, call, Some(cfg), None));
        // Its reads (an eager input's nested calls' included) joined on success and on the
        // call's error alike (`call`): placed at this call.
        self.note_reads(Some(call.range), call.path, blaze_surface::CallShape::FnLike, before);
        match result {
            Ok((key, tokens, non_local, local)) => {
                // The canonical expansion key fingerprints content. A local
                // template also needs a lexical identity: distinct invocations
                // may have identical content yet see different bindings. Use
                // the same identity when sealing tokens forwarded to children.
                let hygiene = if local {
                    let mut h = blaze_ids::Hasher::new("blaze zir local macro invocation 1");
                    h.id(&key).part(&call.range.start.to_le_bytes()).finish()
                } else {
                    key
                };
                out.key = key;
                out.words = blaze_expand::body_words(&tokens, hygiene, alloc);
                out.non_local = non_local;
                with alloc = self.alloc {
                    self.buffers.expansions.reserve(1);
                    self.buffers.expansions.push((hygiene, tokens));
                }
                Expansion::Expanded
            }
            Err(Refused::Unknown(why)) => {
                self.note_finding(call.range, call.path, NotExpanded::NoMacro(why));
                Expansion::Unsupported
            }
            Err(Refused::ReadList(limit)) => {
                self.note_finding(call.range, call.path, NotExpanded::ReadList(limit));
                Expansion::Failed
            }
            Err(Refused::Failed(why)) => {
                self.note_finding(call.range, call.path, NotExpanded::Failed(why));
                Expansion::Failed
            }
        }
    }

    fn begin_body(&mut self) {
        self.buffers.expansions.clear();
        self.buffers.findings.clear();
        self.buffers.call_reads.clear();
        self.reads = Reads::new_in(self.alloc);
    }
}

#[inline]
fn strip_raw_ident(name: &str) -> &str {
    name.strip_prefix("r#").unwrap_or(name)
}

#[cfg(test)]
mod eager_tests {
    use super::{Alloc, BuiltinFn, ByName, DefSite, Edition, MacroDefinition, MacroNames, NoMacro, PathAt, ProcKind, Resolved, last_name};
    use crate::body::feed::macro_tests::{NoHost, def_at};
    use crate::body::{Expansions, NoModule, TestCfg, lower_body_expanding};
    use blaze_surface::{ContentId, ItemKey, Range};

    const BLOCK: ItemKey = ItemKey(ContentId([17; 32]));

    struct Names;

    impl<'d> MacroNames<'d> for Names {
        fn resolve<'a>(
            &self, path: &str, at: PathAt, _: ProcKind, alloc: Alloc<'a>,
        ) -> Result<Resolved<'d, 'a>, NoMacro<'a>>
        where
            'd: 'a,
        {
            let builtin = match last_name(path) {
                Some("concat") if path.trim_start().starts_with(':') => BuiltinFn::Concat,
                // Only the expansion block imports this alias of stringify!.
                Some("pick") if at.block == Some(BLOCK) => BuiltinFn::Stringify,
                Some(_) | None => return Err(NoMacro::NotListed),
            };
            Ok(Resolved::Def(MacroDefinition::builtin_fn(builtin, def_at(), alloc)))
        }

        fn local_site(&self) -> Option<DefSite> {
            Some(def_at().site)
        }

        fn expansion_block(&self, expansions: Expansions<'_>, call: Range) -> Result<Option<ItemKey>, &'static str> {
            assert!(expansions.holding(call.start).is_some());
            Ok(Some(BLOCK))
        }
    }

    #[test]
    fn absolute_eager_parent_preserves_the_childs_expansion_block() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut expand = ByName::with_names(&Names, NoHost, alloc);
        let src = "fn f() {
            macro_rules! outer { () => {{ use crate::inner::pick; ::core::concat!(pick!(inside)) }} }
            outer!()
        }";
        let body = lower_body_expanding(src, Edition::E2024, &mut TestCfg, &mut NoModule, &mut expand, alloc)
            .map_err(|_| "lower eager parent")?;
        assert!(expand.findings().is_empty(), "{:?}", expand.findings());
        let text = body.view().expansion_text(1).map_err(|_| "concat expansion")?;
        assert_eq!(text.trim(), "\"inside\"");
        Ok(())
    }
}
