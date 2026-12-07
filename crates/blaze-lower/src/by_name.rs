//! An [`Expand`] whose calls' paths are resolved by one [`MacroNames`]: a real build's is
//! [`crate::scoped::Scoped`] (the names library's `Names::macro_definition` in the body's
//! module, any crate). [`Lists`], the stand-in by last name over blaze-expand's builtins and
//! the caller's `macro_rules!` definitions, stays only for tests and census runs that have no
//! names. It never guesses past its resolver (a body call's path it names no macro for is
//! [`Expansion::Unsupported`] and a [`MacroFinding`]; an item-form call's is
//! [`Expansion::Unsupported`] only when the path was read and names nothing, else
//! [`Expansion::Unresolved`] with why, [`NoMacro::expansion`]). Sans-IO: the definitions and the host
//! ([`ExpandCx`]: the environment, cfg, included files, positions) are the caller's.
//!
//! An eager builtin (`concat!`, `env!`, `include_str!` and their kin) whose input has macro
//! calls is answered as blaze-expand asks ([`blaze_expand::Expanded::NeedsExpanded`]): each
//! nested call expanded as an eager input, sealed by its key, and the call made again with
//! the answers, to [`EAGER_DEPTH`] deep.

use blaze_expand::{
    BuiltinDerive, BuiltinFn, Call, CallSite, DefAt, DefSite, Delim, DeriveFacts, Eager, ExpandCx, Expanded, Export, Hole, HoleOf, Inside, LitKind, LocalInner,
    LexError, MacroDefinition, NestedCall, NestedKind, Place, PlaceOf, Prepared, ProcKind, Raw, ReadAnswer, ReadKind, Reads, Spacing, StreamError, TokenKind, TokenStream, call_key, expand, expand_prepared, lex, prepare,
};
use blaze_ids::ContentId;
use blaze_own::{AString, AVec, Alloc, DropWith, LinearGuard, Vec, cap};
use blaze_surface::Edition;

use crate::driver::{BodyCall, BodyOut, CallInput, Expand, Expansion, InputMarks, LocalForm, LocalMacro, Unresolved};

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
/// the caller resolves it: [`crate::scoped::Scoped`] (blaze-scope's `Names::macro_definition`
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
    fn expansion_block(&self, expansions: crate::driver::Expansions<'_>, call: blaze_surface::Range) -> Result<Option<blaze_surface::ItemKey>, &'static str> {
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
pub fn call_site_path(path: &str, mark: Option<crate::mark_site::TextMark>) -> bool {
    let absolute = path.trim_start().starts_with(':');
    let mut parts = path.split(|c: char| c == ':' || c.is_whitespace()).filter(|s| !s.is_empty());
    let first = parts.next().unwrap_or("");
    let segment_count = if first.is_empty() { 0 } else { 1 + parts.count() };
    !absolute
        && !first.is_empty()
        && !matches!(first, "$crate" | "crate" | "self" | "super" | "Self" | "{{root}}" | "<qualified>")
        && !mark.is_some_and(|m| m.transparency == blaze_expand::Transparency::Opaque)
        && crate::mark_site::local_inner_crate(mark, first, segment_count, absolute).is_none()
}

/// Why a call's path names no macro.
#[derive(Clone, Copy, Debug)]
pub enum NoMacro<'a> {
    /// No macro of its last name in [`Lists`] (the stand-in with no names).
    NotListed,
    /// Its mark gives the path no site (`crate::mark_site::site_of`): `$crate` no expansion
    /// wrote, or a relative path under a def-site mark with no module.
    Site(crate::mark_site::SiteRefused),
    /// The path as written is not a path (an empty segment, `$crate` past the first segment).
    NotAPath,
    /// A `macro_rules!` of the body names it, and the resolver gives no crate to define it in.
    LocalWithoutCrate,
    /// The names library's answer: the path names nothing usable, a procedural macro the
    /// caller has no runner for, or a source that makes no definition of this shape.
    Names(blaze_scope::resolve::MacroDefError<'a>),
    /// The call stands in a block an expansion wrote, and the resolver cannot read that block's
    /// names ([`MacroNames::expansion_block`]): the words name why. The path is not read at
    /// an outer block in its place, because the block may bind its first segment.
    Block(&'static str),
}

impl NoMacro<'_> {
    /// What an item-form call (an item macro call, an attribute, a derive) whose path named no
    /// macro became: [`Expansion::Unsupported`] only when the path was read and names nothing
    /// of the name (not listed, blaze-scope's `Why::NotFound`); every other refusal is
    /// [`Expansion::Unresolved`] with its cause, a step over records not held yet a Need
    /// ([`Unresolved::Need`]). Never "no macro" for a path that was not read.
    pub fn expansion(&self) -> Expansion {
        use blaze_scope::names::Why;
        use blaze_scope::resolve::MacroDefError;
        let why = match *self {
            NoMacro::NotListed => return Expansion::Unsupported,
            NoMacro::Names(MacroDefError::Path(e)) => match e.why {
                Why::NotFound => return Expansion::Unsupported,
                Why::NotRead { .. } => Unresolved::Need(e),
                _ => Unresolved::Path(e),
            },
            NoMacro::Names(MacroDefError::NoSource { krate, .. }) => Unresolved::NoSource { krate },
            NoMacro::Names(MacroDefError::Refused(_)) => Unresolved::NoDefinition,
            NoMacro::Site(why) => Unresolved::Site(why),
            NoMacro::NotAPath => Unresolved::NotAPath,
            NoMacro::LocalWithoutCrate => Unresolved::LocalWithoutCrate,
            NoMacro::Block(why) => Unresolved::Block(why),
        };
        Expansion::Unresolved(why)
    }
}

impl core::fmt::Display for NoMacro<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NoMacro::NotListed => f.write_str("no macro of this name in the stand-in lists"),
            NoMacro::Site(why) => write!(f, "{why}"),
            NoMacro::NotAPath => f.write_str("not a path"),
            NoMacro::LocalWithoutCrate => f.write_str("a `macro_rules!` of the body, and the resolver names no crate for it"),
            NoMacro::Names(blaze_scope::resolve::MacroDefError::Path(e)) => write!(f, "{e}"),
            NoMacro::Names(blaze_scope::resolve::MacroDefError::NoSource { krate, .. }) => {
                write!(f, "a macro of crate {krate} with no source (procedural, or not read)")
            }
            NoMacro::Names(blaze_scope::resolve::MacroDefError::Refused(note)) => write!(f, "its source makes no definition: {note:?}"),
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
    pub path: AString<'a>,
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
    Diagnostic { diagnostic: blaze_expand::Diagnostic, text: AString<'a> },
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
                write!(f, "its expansion's error Include: including `{text}`: {why}")
            }
            Failure::Diagnostic { diagnostic, text } => write!(f, "its expansion's error {}: `{text}`", diagnostic_name(diagnostic)),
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
fn diagnostic_text<'a>(d: &blaze_expand::Diagnostic, notes: &[u8], alloc: Alloc<'a>) -> AString<'a> {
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
    let mut out = AString::new_in(alloc);
    // The expander writes its notes as whole `str`s; a range off them is named as such.
    let slice = usize::try_from(t.at)
        .ok()
        .zip(usize::try_from(t.len).ok())
        .and_then(|(at, len)| notes.get(at..at.saturating_add(len)));
    match slice.map(core::str::from_utf8) {
        Some(Ok(text)) => out.push_str(text),
        _ => out.push_str("(a range off the expansion's notes)"),
    }
    out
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
    pub mark: Option<crate::mark_site::TextMark>,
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
        let invisible = |i: usize| matches!(tokens[i].kind, TokenKind::Open(blaze_expand::Delim::Invisible) | TokenKind::Close(blaze_expand::Delim::Invisible));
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
        let colon = |i: usize| matches!(tokens[i].kind, TokenKind::Punct { char: ':', .. });
        // From the `!`; each step moves to an earlier token, so the walk ends.
        let mut at = (open as usize).saturating_sub(1).min(tokens.len());
        let mut first = None;
        while let Some(word) = prev(at) {
            if !matches!(tokens[word].kind, TokenKind::Ident { .. }) {
                break;
            }
            first = Some(word);
            match prev(word).and_then(|second| Some((second, prev(second)?))) {
                Some((second, colon_one)) if colon(second) && colon(colon_one) => at = colon_one,
                _ => break,
            }
        }
        PathAt { mark: first.and_then(|it| tokens.get(it)).and_then(|t| stream.non_transparent_mark(t.ctx)).map(crate::mark_site::TextMark::of), written: None, block: None }
    }

    /// The first identifier token of the path in `start..end` of `stream`, skipping any
    /// leading `::`, `$`, or `Delim::Invisible` delimiters (e.g. a `$p:path` fragment's
    /// invisible group: [`PathAt::before`]).
    fn of_range(stream: &TokenStream<'_>, start: usize, end: usize) -> PathAt {
        let slice = stream.tokens().get(start..end).unwrap_or(&[]);
        let first = slice.iter().find(|t| matches!(t.kind, TokenKind::Ident { .. }));
        let mark = first.and_then(|t| stream.non_transparent_mark(t.ctx));
        PathAt { mark: mark.map(crate::mark_site::TextMark::of), written: None, block: None }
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
    buffers: LinearGuard<(BodyBuffers<'a>, Alloc<'a>), fn((BodyBuffers<'a>, Alloc<'a>))>,
    /// This body's read list: every outside read its expansions made (an `env!` name and
    /// value, an `include_str!`/`include_bytes!`/`include!` path and content digest), in call
    /// order, eager inputs' included. The body's record keeps it: a changed answer reruns
    /// exactly the bodies that read it.
    reads: Reads<'a>,
    /// The most reads `reads` takes ([`BODY_READ_CAP`] unless [`ByName::with_read_cap`]).
    read_cap: u32,
    alloc: Alloc<'a>,
}

struct BodyBuffers<'a> {
    /// This body's expansions, by [`CallInput::Expanded`]'s `expansion`: each one's key and
    /// tokens, while the body is lowered.
    expansions: cap::Vec<(ContentId, TokenStream<'a>)>,
    /// This body's calls whose path named no macro.
    findings: cap::Vec<MacroFinding<'a>>,
    /// This body's calls whose expansion joined reads to `reads`, each with its span
    /// ([`crate::call_reads::CallReads`]): where a proc macro's read is placed (D111).
    call_reads: cap::Vec<crate::call_reads::CallReads<'a>>,
}

impl<'a> BodyBuffers<'a> {
    fn release((buffers, alloc): (Self, Alloc<'a>)) {
        let Self { expansions, findings, call_reads } = buffers;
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
            buffers: LinearGuard::new(
                (BodyBuffers { expansions: cap::Vec::new(), findings: cap::Vec::new(), call_reads: cap::Vec::new() }, alloc),
                BodyBuffers::release as fn(_),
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
        if self.reads.list().len() + reads.list().len() > self.read_cap as usize {
            return Err(ReadLimit::Cap(self.read_cap));
        }
        self.reads.extend(reads).map_err(ReadLimit::Table)
    }

    /// The body calls of the body lowered last whose path named no macro, in source order.
    pub fn findings(&self) -> &[MacroFinding<'a>] {
        &self.buffers.0.findings
    }

    /// The read list of the body lowered last ([`ByName::reads`]'s field doc).
    pub fn reads(&self) -> &Reads<'a> {
        &self.reads
    }

    /// The calls of the body lowered last whose expansion joined reads, in call order, each
    /// with its span of [`ByName::reads`] (blaze-ladder front2 `body_left` files D111 from them).
    pub fn call_reads(&self) -> &[crate::call_reads::CallReads<'a>] {
        &self.buffers.0.call_reads
    }

    /// Keeps the span of the read list the call at `at` (written `path`) joined since `before`
    /// reads, when it joined any.
    fn note_reads(&mut self, at: Option<blaze_surface::Range>, path: &str, shape: blaze_surface::CallShape, before: usize) {
        let after = self.reads.list().len();
        if after > before {
            let mut written = AString::new_in(self.alloc);
            written.push_str(path);
            with alloc = self.alloc { self.buffers.0.call_reads.push(crate::call_reads::CallReads { at, path: written, shape, reads: before..after }) };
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
            self.buffers.0.expansions.get(expansion as usize).ok_or(Refused::Failed(Failure::NoExpansion { expansion }))?;
        let (s, e) = (
            usize::try_from(start).map_err(|_| Refused::Failed(Failure::NoDelimiters))?,
            usize::try_from(end).map_err(|_| Refused::Failed(Failure::NoDelimiters))?,
        );
        let range = match strip_delims {
            true => {
                if e < s.saturating_add(2) {
                    return Err(Refused::Failed(Failure::NoDelimiters));
                }
                s + 1..e - 1
            }
            false => s..e,
        };
        let mut copy = tokens.copy_in(range, self.alloc).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
        copy.seal(*key);
        Ok(copy)
    }

    /// The `macro_rules!` or `macro` of the body a single-name `path` names (the last written
    /// of the name in scope), as a definition in the body's crate at `edition`.
    fn local(&self, path: &str, locals: &[LocalMacro<'_>], edition: Edition) -> Option<Result<MacroDefinition<'a>, Refused<'a>>> {
        let name = path.trim();
        let written = locals.iter().rev().find(|l| l.name == name)?;
        let Some(site) = self.local_site() else { return Some(Err(Refused::Unknown(NoMacro::LocalWithoutCrate))) };
        let at = DefAt { site, edition, export: Export::Local, local_inner: LocalInner::No, transparency: None };
        let lex_text = |text: &str, marks: InputMarks<'_>| match marks.is_empty() {
            true => lex(text, edition, self.alloc),
            false => blaze_expand::lex_marked(text, edition, &|at| marks.mark_at(at), self.alloc),
        };
        Some(match written.form {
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
        })
    }

    /// Where the path of `call` is written: a call in text takes its first word's mark from the
    /// lowering (the item's own words keep theirs when a macro wrote the item: a `$crate` it
    /// wrote is the word `crate` there, its crate only in the mark).
    fn path_at(&self, call: &BodyCall<'_>) -> PathAt {
        match call.input {
            CallInput::Text(_) => PathAt { mark: call.path_mark, written: Some(call.range), block: None },
            // A call an expansion wrote: its path's mark from its first word, and the written
            // call it came from (`BodyCall::written`), where a call-site path is read.
            CallInput::Expanded { expansion, start, .. } => {
                let at = self.buffers.0.expansions.get(expansion as usize).map_or(PathAt::default(), |(_, tokens)| PathAt::before(tokens, start));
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
                let len = lexed.len();
                if len < 2 {
                    return Err(Refused::Failed(Failure::NoDelimiters));
                }
                let mut stream = lexed.copy_in(1..len - 1, self.alloc).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                let site = CallSite::from_text_mark(at.mark, &mut stream, edition).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                Ok((stream, site))
            }
            CallInput::Expanded { expansion, start, end } => {
                let (key, tokens) = usize::try_from(expansion)
                    .ok()
                    .and_then(|i| self.buffers.0.expansions.get(i))
                    .ok_or(Refused::Failed(Failure::NoExpansion { expansion }))?;
                let (s, e) = (
                    usize::try_from(start).map_err(|_| Refused::Failed(Failure::NoDelimiters))?,
                    usize::try_from(end).map_err(|_| Refused::Failed(Failure::NoDelimiters))?,
                );
                if e < s.saturating_add(2) {
                    return Err(Refused::Failed(Failure::NoDelimiters));
                }
                let mut copy = tokens.copy_in(s + 1..e - 1, self.alloc).map_err(|err| Refused::Failed(Failure::Stream(err)))?;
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
        locals: &[LocalMacro<'_>],
        written: Option<u32>,
    ) -> Result<CallFrame<'d, 'a>, Refused<'a>> {
        // The written call this one is, or is nested in through eager input: a nested call's
        // own `PathAt` has none (`PathAt::of`), so the outermost's is carried down.
        let written = at.written.map(|range| range.start).or(written);
        let def_site_only = at.mark.is_some_and(|m| m.transparency == blaze_expand::Transparency::Opaque)
            || crate::mark_site::local_inner_crate(at.mark, path.trim(), 1, false).is_some();
        let resolved = match if def_site_only { None } else { self.local(path, locals, edition) } {
            Some(def) => Resolved::Def(def?),
            None => self.resolve(path, at, ProcKind::FnLike).map_err(Refused::Unknown)?,
        };
        Ok(CallFrame {
            input,
            site,
            resolved,
            inside,
            depth,
            written,
            written_range: at.written,
            block: at.block,
            answers: LinearGuard::new((cap::Vec::new(), self.alloc), release_answers as fn(_)),
            pending: Vec::new_in(self.alloc),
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
        locals: &[LocalMacro<'_>],
        mut cfg: Option<&mut (dyn crate::Cfg + '_)>,
        written: Option<u32>,
    ) -> Result<(ContentId, TokenStream<'a>, bool), Refused<'a>> {
        let alloc = self.alloc;
        let mut parents = LinearGuard::new(
            cap::Vec::new(),
            move |v: cap::Vec<CallFrame<'d, 'a>>| with alloc = alloc { v.free() },
        );
        let mut current = self.call_frame(path, at, input, site, edition, inside, depth, locals, written)?;
        loop {
            if let Some(n) = current.pending.pop() {
                if n.kind != NestedKind::FnLike {
                    return Err(Refused::Failed(Failure::EagerNotFnLike { kind: n.kind }));
                }
                let path_start = usize::try_from(n.path.start).unwrap_or(0);
                let path_end = usize::try_from(n.path.end).unwrap_or(0);
                let mut child_path = LinearGuard::new(cap::String::new(), move |s: cap::String| with alloc = alloc { s.free() });
                with alloc = alloc { push_path_text(&current.input, path_start, path_end, &mut child_path) };
                let inner = n.inner();
                let inner_start = usize::try_from(inner.start).unwrap_or(0);
                let inner_end = usize::try_from(inner.end).unwrap_or(0);
                let mut args = current
                    .input
                    .copy_in(inner_start..inner_end, self.alloc)
                    .map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                let child_site = CallSite::from_path(&current.input, path_start..path_end, &mut args, edition)
                    .map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                let child_at = PathAt {
                    written: current.written_range,
                    block: current.block,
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
                    locals,
                    current.written,
                )?;
                with alloc = alloc { parents.push(current) };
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
                let mut refs = LinearGuard::new(
                    with alloc = alloc { cap::Vec::with_capacity(current.answers.0.len()) },
                    move |v: cap::Vec<&TokenStream<'_>>| with alloc = alloc { v.free() },
                );
                with alloc = alloc { refs.extend_from_iter(current.answers.0.iter()) };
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
                        let text = diagnostic_text(diagnostic, &exp.notes, self.alloc);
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
                            let mut next_path = LinearGuard::new(cap::String::new(), move |s: cap::String| with alloc = alloc { s.free() });
                            with alloc = alloc { push_path_text(&tokens, next_call.path.0, next_call.path.1, &mut next_path) };
                            let mut next_args = tokens
                                .copy_in(next_call.open + 1..next_call.close, self.alloc)
                                .map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                            let next_site = CallSite::from_path(&tokens, next_call.path.0..next_call.path.1, &mut next_args, edition)
                                .map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                            let next_at = PathAt {
                                written: current.written_range,
                                block: current.block,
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
                                locals,
                                current.written,
                            )?;
                            continue;
                        }
                        if let Some(mut parent) = parents.pop() {
                            with alloc = alloc { parent.answers.0.push(tokens) };
                            current = parent;
                        }
                    } else {
                        let def_krate = match &current.resolved {
                            Resolved::Def(def) => def.site().krate,
                            Resolved::Prepared(prepared) => prepared.def().site().krate,
                            Resolved::Failed { def, .. } => def.site().krate,
                        };
                        let non_local = self.local_site().is_some_and(|local| def_krate != local.krate);
                        return Ok((key, tokens, non_local));
                    }
                }
                Ok(Expanded::NeedsExpanded(mut nested)) if current.answers.0.is_empty() && current.depth < EAGER_DEPTH => {
                    nested.reverse();
                    current.pending = nested;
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
                    let mut text = AString::new_in(self.alloc);
                    let _ = write!(text, "{value}u32");
                    let kind = TokenKind::Literal { kind: LitKind::Integer, suffix_len: 3, spacing: Spacing::Alone };
                    out.push(kind, text.as_str(), ctx).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                }
                (Place::Text(value), false) => {
                    use core::fmt::Write;
                    // `TokenStream` stores the unquoted body of `LitKind::Str` and wraps it in
                    // `"` quotes on print (matching `blaze_expand::builtin::push_str_literal`).
                    let mut text = AString::new_in(self.alloc);
                    for ch in value.chars() {
                        match ch {
                            '\\' => text.push_str("\\\\"),
                            '"' => text.push_str("\\\""),
                            '\n' => text.push_str("\\n"),
                            '\r' => text.push_str("\\r"),
                            '\t' => text.push_str("\\t"),
                            '\0' => text.push_str("\\0"),
                            c if c.is_control() => {
                                let _ = write!(text, "\\u{{{:x}}}", u32::from(c));
                            }
                            c => text.push(c),
                        }
                    }
                    let kind = TokenKind::Literal { kind: LitKind::Str, suffix_len: 0, spacing: Spacing::Alone };
                    out.push(kind, text.as_str(), ctx).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                }
                _ => {
                    out.push_from(from, at).map_err(|e| Refused::Failed(Failure::Stream(e)))?;
                }
            }
        }
        Ok(out)
    }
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
    block: Option<blaze_surface::ItemKey>,
    answers: LinearGuard<(cap::Vec<TokenStream<'a>>, Alloc<'a>), fn((cap::Vec<TokenStream<'a>>, Alloc<'a>))>,
    pending: AVec<'a, NestedCall>,
}

fn release_answers<'a>((answers, alloc): (cap::Vec<TokenStream<'a>>, Alloc<'a>)) {
    answers.drop_with(alloc);
}

/// The body's `macro` whose trees after its name are `stream`, defined `at`: `(params) { body }`
/// one function-like rule, `{ arms }` arms as a `macro_rules!` has; the params and the body
/// are the tokens inside their delimiters, as blaze-scope makes a module's `macro`
/// (task/lower.rs, `ItemDetail::MacroDef`).
fn macro2_of_stream<'a>(stream: &TokenStream<'_>, at: DefAt, alloc: Alloc<'a>) -> Result<MacroDefinition<'a>, Failure<'a>> {
    use blaze_expand::Delim;
    let tokens = stream.tokens();
    let group = |open: usize, delim: Delim| match tokens.get(open).map(|t| t.kind) {
        Some(TokenKind::Open(d)) if d == delim => stream.close_of(open),
        _ => None,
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
/// ([`crate::cfg_outcome`]), the one answer its `#[cfg]`s get too; every other read is the
/// caller's host's. A host answering `cfg!` on its own could disagree with the body's
/// `#[cfg]`s, or refuse what the body's set answers.
struct BodyCx<'x, 'c, 'm, C> {
    host: &'x C,
    cfg: core::cell::RefCell<&'x mut (dyn crate::Cfg + 'c)>,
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
        crate::cfg_outcome(predicate, &mut **self.cfg.borrow_mut(), self.alloc)
    }

    fn cfg_version_enabled(&self) -> bool {
        self.cfg.borrow().cfg_version_enabled()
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

/// `lo..hi` of `stream` without the invisible groups around all of it.
fn peeled(stream: &TokenStream<'_>, mut lo: usize, mut hi: usize) -> (usize, usize) {
    let tokens = stream.tokens();
    while hi >= lo + 2
        && tokens.get(lo).is_some_and(|t| t.kind == TokenKind::Open(Delim::Invisible))
        && stream.close_of(lo) == Some(hi - 1)
    {
        lo += 1;
        hi -= 1;
    }
    (lo, hi)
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
    match stream.tokens().get(at).map(|t| t.kind) {
        Some(TokenKind::Ident { .. }) if stream.text_at(at) == "$crate" => Some(1),
        _ => None,
    }
}

/// The stream as ONE function-like call `path!(..)` (any delimiter; path segments words or
/// `$crate`, joined by `::`, a leading `::` allowed, `Delim::Invisible` wrappers peeled), or
/// `None`.
fn one_call(stream: &TokenStream<'_>) -> Option<EagerCall> {
    let (lo, hi) = peeled(stream, 0, stream.len());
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
            _ => return None,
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
    match tokens.get(open).map(|t| t.kind) {
        Some(TokenKind::Open(Delim::Paren | Delim::Bracket | Delim::Brace)) => {}
        _ => return None,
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
            _ => {}
        }
    }
}

/// The last name of a path as written (`a::b`, or in an expansion `a : : b`).
fn last_name(path: &str) -> Option<&str> {
    path.rsplit(|c: char| !(c.is_alphanumeric() || c == '_')).find(|it| !it.is_empty())
}

impl<'d: 'a, 'a, C: ExpandCx> Expand for ByName<'d, 'a, C> {
    fn expand(
        &mut self,
        path: &str,
        path_mark: Option<crate::mark_site::TextMark>,
        input: &str,
        input_marks: InputMarks<'_>,
        edition: Edition,
        cfg: &mut dyn crate::Cfg,
        out: &mut BodyOut<'_>,
    ) -> Expansion {
        let at = PathAt { mark: path_mark, written: None, block: None };
        let result = self
            .input_and_site(CallInput::Text(input), input_marks, at, edition)
            .and_then(|(input, site)| self.call(path, at, input, site, edition, Inside::Plain, 0, &[], Some(cfg), None));
        match result {
            Ok((key, tokens, non_local)) => {
                out.key = key;
                out.words = blaze_expand::body_words(&tokens, key, *out.words.words.allocator());
                out.non_local = non_local;
                Expansion::Expanded
            }
            // "No macro of the name" only for a path read and found to name none; a path the
            // resolver could not read carries why (`NoMacro::expansion`).
            Err(Refused::Unknown(why)) => why.expansion(),
            // A text call has no range to report at: the caller sees the failure.
            Err(Refused::ReadList(_) | Refused::Failed(_)) => Expansion::Failed,
        }
    }

    fn expand_body(&mut self, call: BodyCall<'_>, cfg: &mut dyn crate::Cfg, out: &mut BodyOut<'_>) -> Expansion {
        let mut at = self.path_at(&call);
        // A call an expansion wrote, with a path read at the call site: read in the innermost
        // block around it, which may be a block that expansion wrote (`PathAt::block`).
        // A body's own `macro_rules!` of a one-word path is in textual scope first (`call`'s
        // `local`), and no block is read for it.
        let local = !at.mark.is_some_and(|m| m.local_inner || m.transparency == blaze_expand::Transparency::Opaque)
            && call.locals.iter().any(|l| l.name == call.path.trim());
        if !local && call.range.start >= call.expansions.item_len && call_site_path(call.path, at.mark) {
            let block = match &self.names {
                Names::Lists(_) => Ok(None),
                Names::Caller(names) => names.expansion_block(call.expansions, call.range),
            };
            match block {
                Ok(block) => at.block = block,
                Err(why) => {
                    let mut path = AString::new_in(self.alloc);
                    path.push_str(call.path);
                    with alloc = self.alloc { self.buffers.0.findings.push(MacroFinding { at: call.range, path, why: NotExpanded::NoMacro(NoMacro::Block(why)) }) };
                    return Expansion::Unsupported;
                }
            }
        }
        let before = self.reads.list().len();
        let result = self
            .input_and_site(call.input, call.input_marks, at, call.edition)
            .and_then(|(input, site)| self.call(call.path, at, input, site, call.edition, Inside::Plain, 0, call.locals, Some(cfg), None));
        // Its reads (an eager input's nested calls' included) joined on success and on the
        // call's error alike (`call`): placed at this call.
        self.note_reads(Some(call.range), call.path, blaze_surface::CallShape::FnLike, before);
        match result {
            Ok((key, tokens, non_local)) => {
                out.key = key;
                out.words = blaze_expand::body_words(&tokens, key, *out.words.words.allocator());
                out.non_local = non_local;
                with alloc = self.alloc { self.buffers.0.expansions.push((key, tokens)) };
                Expansion::Expanded
            }
            Err(Refused::Unknown(why)) => {
                let mut path = AString::new_in(self.alloc);
                path.push_str(call.path);
                with alloc = self.alloc { self.buffers.0.findings.push(MacroFinding { at: call.range, path, why: NotExpanded::NoMacro(why) }) };
                Expansion::Unsupported
            }
            Err(Refused::ReadList(limit)) => {
                let mut path = AString::new_in(self.alloc);
                path.push_str(call.path);
                with alloc = self.alloc { self.buffers.0.findings.push(MacroFinding { at: call.range, path, why: NotExpanded::ReadList(limit) }) };
                Expansion::Failed
            }
            Err(Refused::Failed(why)) => {
                let mut path = AString::new_in(self.alloc);
                path.push_str(call.path);
                with alloc = self.alloc { self.buffers.0.findings.push(MacroFinding { at: call.range, path, why: NotExpanded::Failed(why) }) };
                Expansion::Failed
            }
        }
    }

    fn begin_body(&mut self) {
        self.buffers.0.expansions.clear();
        self.buffers.0.findings.clear();
        self.buffers.0.call_reads.clear();
        self.reads = Reads::new_in(self.alloc);
    }

    /// An attribute macro (a `macro_rules!` `attr(..)` arm, as `#[bstd::main]`, or a proc
    /// macro); a path that names none is no attribute macro (`#[inline]`, `#[allow(..)]`).
    fn attr(
        &mut self,
        path: &str,
        path_mark: Option<crate::mark_site::TextMark>,
        args: Option<&TokenStream<'_>>,
        item: &TokenStream<'_>,
        edition: Edition,
        out: &mut BodyOut<'_>,
    ) -> Expansion {
        // An inert attribute (`#[inline]`) is a path found to name no macro
        // (`Expansion::Unsupported`); a path the resolver could not read is refused with why.
        let resolved = match self.resolve(path, PathAt { mark: path_mark, written: None, block: None }, ProcKind::Attr) {
            Ok(resolved) => resolved,
            Err(why) => return why.expansion(),
        };
        let def;
        let own;
        let prepared = match resolved {
            Resolved::Prepared(prepared) => prepared,
            // Its rules did not compile (the error kept once): the attribute's expansion failed.
            Resolved::Failed { .. } => return Expansion::Failed,
            Resolved::Def(d) => {
                def = d;
                let Ok(p) = prepare(&def) else { return Expansion::Failed };
                own = p;
                &own
            }
        };
        let owned;
        let (item, site) = match path_mark {
            Some(mark) => {
                let mut copy = item.clone_in(self.alloc);
                let Ok(site) = CallSite::from_text_mark(Some(mark), &mut copy, edition) else { return Expansion::Failed };
                owned = copy;
                (&owned, site)
            }
            None => (item, CallSite::root(edition)),
        };
        let call = Call::attr(args, item, site);
        let key = call_key(prepared.def(), &call).0;
        let before = self.reads.list().len();
        let outcome = match expand_prepared(prepared, &call, &self.cx, self.alloc) {
            // Reads join the list on an error too (see `call`).
            Ok(Expanded::Expansion(exp)) => {
                if self.join_reads(&exp.reads).is_err() || exp.diagnostics.iter().any(blaze_expand::Diagnostic::is_error) {
                    Expansion::Failed
                } else {
                    out.key = key;
                    out.words = blaze_expand::body_words(&exp.tokens, key, *out.words.words.allocator());
                    Expansion::Expanded
                }
            }
            _ => Expansion::Failed,
        };
        self.note_reads(None, path, blaze_surface::CallShape::Attr, before);
        outcome
    }

    /// A derive: the language's (`Clone`, `Copy`, `Debug`, `Default`, `PartialEq`, `Eq`,
    /// `PartialOrd`, `Ord`, `Hash`, `ConstParamTy`, written by blaze-expand's `derive` as the
    /// Reference specifies them), or a proc macro's.
    fn derive(
        &mut self,
        path: &str,
        path_mark: Option<crate::mark_site::TextMark>,
        item: &TokenStream<'_>,
        facts: DeriveFacts,
        edition: Edition,
        out: &mut BodyOut<'_>,
    ) -> Expansion {
        let def = match self.resolve(path, PathAt { mark: path_mark, written: None, block: None }, ProcKind::Derive) {
            Ok(Resolved::Def(def)) => def,
            // A `macro_rules!` is no derive.
            Ok(Resolved::Prepared(_) | Resolved::Failed { .. }) => return Expansion::Unresolved(Unresolved::NotADerive),
            Err(why) => return why.expansion(),
        };
        let owned;
        let (item, site) = match path_mark {
            Some(mark) => {
                let mut copy = item.clone_in(self.alloc);
                let Ok(site) = CallSite::from_text_mark(Some(mark), &mut copy, edition) else { return Expansion::Failed };
                owned = copy;
                (&owned, site)
            }
            None => (item, CallSite::root(edition)),
        };
        let call = Call::derive(item, facts, site);
        let key = call_key(&def, &call).0;
        let before = self.reads.list().len();
        let outcome = match expand(&def, &call, &self.cx, self.alloc) {
            // Reads join the list on an error too (see `call`).
            Ok(Expanded::Expansion(exp)) => {
                if self.join_reads(&exp.reads).is_err() || exp.diagnostics.iter().any(blaze_expand::Diagnostic::is_error) {
                    Expansion::Failed
                } else {
                    out.key = key;
                    out.words = blaze_expand::body_words(&exp.tokens, key, *out.words.words.allocator());
                    Expansion::Expanded
                }
            }
            _ => Expansion::Failed,
        };
        self.note_reads(None, path, blaze_surface::CallShape::Derive, before);
        outcome
    }
}
