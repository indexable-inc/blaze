//! What one macro call makes: [`Expansion`], a portable value written as one record.

use core::fmt;

use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;

use blaze_id::{ContentId, Portable};

use crate::{
    cx::{ExpandCx, HostError, Place, PlaceOf},
    error::{StreamError, Table},
    guarded::{Guarded, GuardedVec, guard},
    limit::check_table,
    tokens::{Edition, Mark, Sink, Text, TokenHygiene, TokenStream, Transparency, lex, text_range},
};

/// Where a token of an expansion came from: an index into one of the call's or the
/// definition's streams, or made by the expansion. Never an offset (rule 71): the reader maps
/// an index to a place through the stream it placed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TokenOrigin {
    /// The token at this index of the call's input ([`crate::Call::input`]).
    Input(u32),
    /// Of the attribute's arguments.
    AttrArgs(u32),
    /// Of the definition's body.
    Def(u32),
    /// Of a `macro m(params)` definition's parameters.
    Params(u32),
    /// Made by the expansion, with this transparency.
    Made(Transparency),
}

impl TokenOrigin {
    fn parts(self) -> (u8, u32) {
        match self {
            TokenOrigin::Input(at) => (0, at),
            TokenOrigin::AttrArgs(at) => (1, at),
            TokenOrigin::Def(at) => (2, at),
            TokenOrigin::Params(at) => (3, at),
            TokenOrigin::Made(transparency) => (4, u32::from(transparency.byte())),
        }
    }

    fn encode<S: Sink>(self, out: &mut S) {
        let (tag, value) = self.parts();
        out.put(&[tag]);
        out.put(&value.to_be_bytes());
    }

    /// Packed origin in stream-token coordinates, shared by expansion records and ZIR.
    pub fn to_word(self) -> u64 {
        let (tag, value) = self.parts();
        u64::from(value) << 3 | u64::from(tag)
    }

    pub fn from_word(word: u64) -> Option<Self> {
        let value = u32::try_from(word >> 3).ok()?;
        Some(match word & 0b111 {
            0 => Self::Input(value),
            1 => Self::AttrArgs(value),
            2 => Self::Def(value),
            3 => Self::Params(value),
            4 => Self::Made(Transparency::from_byte(u8::try_from(value).ok()?)?),
            _ => return None,
        })
    }
}

/// Tokens `start..end` of a stream: the schema's one `Range`, here counting tokens.
pub use blaze_surface::Range;

/// A range's canonical bytes, in a key or a content hash.
fn encode_range<S: Sink>(range: Range, out: &mut S) {
    out.put(&range.start.to_be_bytes());
    out.put(&range.end.to_be_bytes());
}

/// What a nested macro call is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NestedKind {
    /// `path!(..)`, `path![..]` or `path! {..}`.
    FnLike,
    /// `macro_rules! name {..}`: a definition, its body a template not scanned.
    MacroRules,
    /// `macro name(..) {..}` or `macro name {..}`.
    Macro2,
}

/// How a nested call's path resolves.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PathScope {
    /// As written, by its tokens' hygiene.
    AsWritten,
    /// As `$crate::name!`: a single-name call the body of a `local_inner_macros` macro wrote.
    DefCrate,
}

/// A macro call in a stream, not expanded: listed for the caller, which resolves its path and
/// expands it as a call of its own.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NestedCall {
    pub kind: NestedKind,
    /// The path's tokens (for a definition, the `macro_rules` or `macro` keyword).
    pub path: Range,
    /// For a definition, its name's token.
    pub name: Option<u32>,
    /// The group of the arguments or the body, delimiters included; for a `macro m(..) {..}`
    /// the parameters' group is `params`.
    pub args: Range,
    pub params: Option<Range>,
    pub scope: PathScope,
}

impl NestedCall {
    /// The tokens inside the arguments' delimiters.
    pub fn inner(&self) -> Range {
        Range { start: self.args.start + 1, end: self.args.end - 1 }
    }

    fn encode<S: Sink>(self, out: &mut S) {
        let kind = match self.kind {
            NestedKind::FnLike => 0,
            NestedKind::MacroRules => 1,
            NestedKind::Macro2 => 2,
        };
        let scope = match self.scope {
            PathScope::AsWritten => 0,
            PathScope::DefCrate => 1,
        };
        out.put(&[kind, scope]);
        encode_range(self.path, out);
        out.put(&self.name.map_or(u32::MAX, |it| it).to_be_bytes());
        encode_range(self.args, out);
        match self.params {
            None => out.put(&[0]),
            Some(params) => {
                out.put(&[1]);
                encode_range(params, out);
            }
        }
    }
}

/// A position the reader fills when it places the expansion.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum HoleOf {
    /// `line!()`: the `0u32` token becomes the line of the outermost call.
    Line = 0,
    /// `column!()`: its column.
    Column = 1,
    /// `file!()`: the `""` token becomes the path of its file.
    File = 2,
    /// `module_path!()`: the `""` token becomes the path of the module the call is in.
    ModulePath = 3,
}

impl HoleOf {
    pub(crate) fn byte(self) -> u8 {
        match self {
            Self::Line => 0,
            Self::Column => 1,
            Self::File => 2,
            Self::ModulePath => 3,
        }
    }

    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Line),
            1 => Some(Self::Column),
            2 => Some(Self::File),
            3 => Some(Self::ModulePath),
            _ => None,
        }
    }
}

/// A placeholder token of the expansion and what fills it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Hole {
    pub token: u32,
    pub of: HoleOf,
}

/// What kind of outside fact was read.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ReadKind {
    /// An env var by name.
    Env,
    /// One atom of a cfg predicate (`unix`, `feature = "x"`), its subject the atom's text: a
    /// predicate records one read per atom it evaluated, in evaluation order, never its whole
    /// text (cx.rs `Recorder::cfg`; D152 and D158 read these as cfg cells).
    Cfg,
    /// An included file by the path written, as text.
    IncludeStr,
    /// An included file, as bytes.
    IncludeBytes,
    /// A line inside eager input.
    Line,
    /// A column inside eager input.
    Column,
    /// The file's path inside eager input.
    File,
    /// The module's path inside eager input.
    ModulePath,
    /// A read a proc macro's run made, its subject the sandbox's own name for it.
    ProcMacro,
    /// A crate-root `#![feature(..)]` gate read (e.g. `"cfg_version"`), answered as a bool so
    /// toggling the feature invalidates kept expansions that depend on it.
    CrateFeature,
}

/// What the read was told.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ReadAnswer {
    /// Nothing there: no such variable or file.
    Absent,
    /// The digest of the value.
    Digest(ContentId),
    Bool(bool),
    Number(u32),
}

/// One outside read.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Read {
    pub kind: ReadKind,
    /// What was asked: a name, a path or a predicate's text, a range of the reads' text.
    pub subject: Text,
    pub answer: ReadAnswer,
}

/// An expansion's reads, in the order they were made, with the text of their subjects.
pub struct Reads<'a> {
    list: Guarded<'a, CapVec<Read>>,
    text: Guarded<'a, CapVec<u8>>,
}

impl Clone for Reads<'_> {
    fn clone(&self) -> Self {
        let alloc = self.list.1;
        with alloc = alloc {
            Reads {
                list: guard(CapVec::from_slice(self.list()), alloc),
                text: guard(CapVec::from_slice(&self.text.0), alloc),
            }
        }
    }
}

impl fmt::Debug for Reads<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Reads").field("list", &self.list()).field("text", &self.text.0.as_slice()).finish()
    }
}

impl<'a> Reads<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Reads<'a> {
        Reads { list: guard(CapVec::new(), alloc), text: guard(CapVec::new(), alloc) }
    }

    pub fn push(
        &mut self,
        kind: ReadKind,
        subject: &str,
        answer: ReadAnswer,
    ) -> Result<(), StreamError> {
        check_table::<Read>(self.list.0.len(), 1, Table::Reads)?;
        check_table::<u8>(self.text.0.len(), subject.len(), Table::Reads)?;
        let range = text_range(self.text.0.len(), subject.len(), Table::Reads)?;
        with alloc = self.list.1 {
            let too_large = |_| StreamError::TooLarge { table: Table::Reads };
            self.list.0.try_reserve(1).map_err(too_large)?;
            self.text.0.try_extend_from_slice(subject.as_bytes()).map_err(too_large)?;
            self.list.0.push(Read { kind, subject: range, answer });
        }
        Ok(())
    }

    /// Appends `other`'s reads.
    pub fn extend(&mut self, other: &Reads<'_>) -> Result<(), StreamError> {
        // Validate and reserve both columns before publishing any rows.
        check_table::<Read>(self.list.0.len(), other.list.0.len(), Table::Reads)?;
        check_table::<u8>(self.text.0.len(), other.text.0.len(), Table::Reads)?;
        with alloc = self.list.1 {
            let too_large = |_| StreamError::TooLarge { table: Table::Reads };
            self.list.0.try_reserve(other.list.0.len()).map_err(too_large)?;
            self.text.0.try_reserve(other.text.0.len()).map_err(too_large)?;
        }
        for read in other.list() {
            self.push(read.kind, other.subject(read), read.answer)?;
        }
        Ok(())
    }

    pub fn list(&self) -> &[Read] {
        &self.list.0
    }

    pub fn subject(&self, read: &Read) -> &str {
        read.subject.of(&self.text.0)
    }

    /// The reads' canonical bytes.
    pub fn encode<S: Sink>(&self, out: &mut S) {
        out.put(&crate::tokens::index(self.list().len()).to_be_bytes());
        for read in self.list() {
            let kind = match read.kind {
                ReadKind::Env => 0,
                ReadKind::Cfg => 1,
                ReadKind::IncludeStr => 2,
                ReadKind::IncludeBytes => 3,
                ReadKind::Line => 4,
                ReadKind::Column => 5,
                ReadKind::File => 6,
                ReadKind::ModulePath => 7,
                ReadKind::ProcMacro => 8,
                ReadKind::CrateFeature => 9,
            };
            out.put(&[kind]);
            let subject = self.subject(read);
            out.put(&crate::tokens::index(subject.len()).to_be_bytes());
            out.put(subject.as_bytes());
            match read.answer {
                ReadAnswer::Absent => out.put(&[0]),
                ReadAnswer::Digest(digest) => {
                    out.put(&[1]);
                    out.put(&digest.0);
                }
                ReadAnswer::Bool(value) => out.put(&[2, u8::from(value)]),
                ReadAnswer::Number(value) => {
                    out.put(&[3]);
                    out.put(&value.to_be_bytes());
                }
            }
        }
    }
}

impl ReadAnswer {
    /// What a read of the environment variable whose value is `value` records.
    pub(crate) fn of_env(value: Option<&str>) -> ReadAnswer {
        match value {
            Some(value) => ReadAnswer::Digest(ContentId::of("blaze v2 expand env value 1", value.as_bytes())),
            None => ReadAnswer::Absent,
        }
    }

    /// What a read of a place answered `place` records.
    pub fn of_place(place: Place<'_>) -> ReadAnswer {
        match place {
            Place::Number(value) => ReadAnswer::Number(value),
            Place::Text(value) => ReadAnswer::Digest(ContentId::of("blaze v2 expand place 1", value.as_bytes())),
        }
    }
}

/// What asking a read list again found ([`Reads::hold`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Held {
    /// Every read is answered today as it was.
    Holds,
    /// The read at `read` is answered otherwise today.
    Moved { read: usize },
    /// The read at `read` cannot be asked again by its subject (an included file is named by
    /// where it is in the root, not by the path the call wrote; a proc macro's read is its
    /// sandbox's): the expansion is not known unchanged, and is not kept ([`Reads::askable`]).
    NotAskable { read: usize, kind: ReadKind },
    /// The read at `read` holds a subject that does not read back (a cfg predicate's text
    /// that does not lex): the reads are broken, which is not the world having moved and not
    /// a read that cannot be asked; its holder reports it (rule 3).
    Unreadable { read: usize },
}

impl Reads<'_> {
    /// Whether every read can be asked again by [`Reads::hold`]: else the first that cannot.
    pub fn askable(&self) -> Result<(), (usize, ReadKind)> {
        for (read, it) in self.list().iter().enumerate() {
            match it.kind {
                ReadKind::Env | ReadKind::Cfg | ReadKind::Line | ReadKind::Column | ReadKind::File | ReadKind::ModulePath | ReadKind::CrateFeature => {}
                kind @ (ReadKind::IncludeStr | ReadKind::IncludeBytes | ReadKind::ProcMacro) => return Err((read, kind)),
            }
        }
        Ok(())
    }

    /// Asks `cx` each read again, in the order they were made, and stops at the first that is
    /// answered otherwise: a kept expansion is today's only when this says [`Held::Holds`]. A
    /// cfg read's subject is its predicate's text, lexed again in `edition` (the call's).
    pub fn hold(&self, cx: &impl ExpandCx, edition: Edition, alloc: Alloc<'_>) -> Result<Held, HostError> {
        for (read, it) in self.list().iter().enumerate() {
            let subject = self.subject(it);
            let place = |what: PlaceOf| cx.place(what).map(ReadAnswer::of_place);
            let today = match it.kind {
                ReadKind::Env => ReadAnswer::of_env(cx.env(subject)?),
                ReadKind::Cfg => match lex(subject, edition, alloc) {
                    Ok(predicate) => ReadAnswer::Bool(cx.cfg(&predicate)?),
                    Err(_) => return Ok(Held::Unreadable { read }),
                },
                ReadKind::Line => place(PlaceOf::Line)?,
                ReadKind::Column => place(PlaceOf::Column)?,
                ReadKind::File => place(PlaceOf::File)?,
                ReadKind::ModulePath => place(PlaceOf::ModulePath)?,
                ReadKind::CrateFeature => match subject {
                    "cfg_version" => ReadAnswer::Bool(cx.cfg_version_enabled()),
                    _ => return Ok(Held::NotAskable { read, kind: it.kind }),
                },
                kind @ (ReadKind::IncludeStr | ReadKind::IncludeBytes | ReadKind::ProcMacro) => {
                    return Ok(Held::NotAskable { read, kind });
                }
            };
            if today != it.answer {
                return Ok(Held::Moved { read });
            }
        }
        Ok(Held::Holds)
    }
}

impl<'b> PartialEq<Reads<'b>> for Reads<'_> {
    fn eq(&self, other: &Reads<'b>) -> bool {
        self.list() == other.list() && self.text.0.as_slice() == other.text.0.as_slice()
    }
}

/// Why an include failed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IncludeFailure {
    Missing,
    /// `include_str!` or `include!` of a file that is not UTF-8.
    NotUtf8,
    /// `include!` of a file that does not lex.
    DoesNotLex,
    /// A path that leaves the unit's source root (decision D60: [`crate::include_target`]).
    Outside,
}

impl IncludeFailure {
    fn byte(self) -> u8 {
        match self {
            IncludeFailure::Missing => 0,
            IncludeFailure::NotUtf8 => 1,
            IncludeFailure::DoesNotLex => 2,
            IncludeFailure::Outside => 3,
        }
    }
}

/// A macro call's own error, a value of its expansion: the record keeps it, and a reader
/// reports it where it places the call. An expansion with an error ([`Diagnostic::is_error`])
/// has no tokens.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Diagnostic {
    /// No rule of the `rules` rules matched. `closest` is the rule that got furthest (its index
    /// in definition order; the first of equals; `None` where the matcher kept no tracker),
    /// `token` the token it stopped at (`None` at the end of the input), `expected` what that
    /// rule wanted there, both as rustc words them; `at` where.
    NoRuleMatched { rules: u32, closest: Option<u32>, token: Option<Text>, expected: Text, at: Option<TokenOrigin> },
    /// A rule matched and its transcription failed (a binding used at the wrong depth).
    Binding { message: Text, at: Option<TokenOrigin> },
    /// A rule left input unmatched.
    LeftoverTokens { at: Option<TokenOrigin> },
    /// The matcher's own bound was hit.
    LimitExceeded,
    /// An unexpected token in a rule.
    UnexpectedToken { at: Option<TokenOrigin> },
    /// The definition's rules do not parse.
    BadDefinition { message: Text },
    /// `compile_error!(message)`.
    CompileError { message: Text },
    /// `env!(name)` of a variable not set; `message` its second argument.
    EnvNotDefined { name: Text, message: Option<Text> },
    /// `include_str!` or `include_bytes!` of `path` failed.
    Include { path: Text, why: IncludeFailure },
    /// A builtin derive refused the item.
    Derive { message: Text },
    /// A builtin macro's arguments are not what it takes.
    Builtin { message: Text, at: Option<TokenOrigin> },
    /// A proc macro's own diagnostic, `proc_macro::Diagnostic::emit`: its level, its message,
    /// and the token its first span names.
    ProcMacro { level: ProcLevel, message: Text, at: Option<TokenOrigin> },
    /// The proc macro panicked; its panic message.
    ProcMacroPanicked { message: Text },
}

impl Diagnostic {
    /// Whether the call failed: an expansion with an error has no tokens; a proc macro's
    /// warning, note or help sits beside its tokens.
    pub fn is_error(&self) -> bool {
        !matches!(self, Diagnostic::ProcMacro { level: ProcLevel::Warning | ProcLevel::Note | ProcLevel::Help, .. })
    }
}

/// A proc macro diagnostic's level, as `proc_macro::Level` has them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ProcLevel {
    Error,
    Warning,
    Note,
    Help,
}

impl ProcLevel {
    /// The diagnostic tag shared by expansion records and the proc-macro bridge.
    pub fn byte(self) -> u8 {
        match self {
            ProcLevel::Error => 0,
            ProcLevel::Warning => 1,
            ProcLevel::Note => 2,
            ProcLevel::Help => 3,
        }
    }

    pub fn from_byte(byte: u8) -> Option<ProcLevel> {
        Some(match byte {
            0 => ProcLevel::Error,
            1 => ProcLevel::Warning,
            2 => ProcLevel::Note,
            3 => ProcLevel::Help,
            _ => return None,
        })
    }
}

/// One macro call's expansion.
#[derive(Clone, Debug)]
pub struct Expansion<'a> {
    /// The tokens, position-independent.
    pub tokens: TokenStream<'a>,
    /// Each token's origin, a column parallel to `tokens`.
    pub origins: GuardedVec<'a, TokenOrigin>,
    /// The macro calls in `tokens`, not expanded.
    pub nested: GuardedVec<'a, NestedCall>,
    /// The placeholders the reader fills.
    pub holes: GuardedVec<'a, Hole>,
    pub reads: Reads<'a>,
    pub diagnostics: GuardedVec<'a, Diagnostic>,
    /// The text the diagnostics' [`Text`]s are ranges of.
    pub notes: GuardedVec<'a, u8>,
    /// The rule that matched, for a declarative macro.
    pub arm: Option<u32>,
}

impl<'a> Expansion<'a> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Expansion<'a> {
        with alloc = alloc {
            Expansion {
                tokens: TokenStream::new_in(alloc),
                origins: GuardedVec::empty(),
                nested: GuardedVec::empty(),
                holes: GuardedVec::empty(),
                reads: Reads::new_in(alloc),
                diagnostics: GuardedVec::empty(),
                notes: GuardedVec::empty(),
                arm: None,
            }
        }
    }

    pub(crate) fn note(&mut self, text: &str) -> Result<Text, StreamError> {
        self.notes.try_reserve(text.len(), Table::Notes)?;
        let range = text_range(self.notes.len(), text.len(), Table::Notes)?;
        self.notes.extend_from_slice(text.as_bytes());
        Ok(range)
    }

    /// A note of what `value` displays, written in place.
    pub(crate) fn note_display(&mut self, value: &impl fmt::Display) -> Result<Text, StreamError> {
        struct To<'v, 'a>(&'v mut GuardedVec<'a, u8>);
        impl fmt::Write for To<'_, '_> {
            fn write_str(&mut self, text: &str) -> fmt::Result {
                self.0.try_reserve(text.len(), Table::Notes).map_err(|_| fmt::Error)?;
                self.0.extend_from_slice(text.as_bytes());
                Ok(())
            }
        }
        let start = self.notes.len();
        let mut to = To(&mut self.notes);
        if fmt::Write::write_fmt(&mut to, format_args!("{value}")).is_err() {
            self.notes.truncate(start);
            return Err(StreamError::TooLarge { table: Table::Notes });
        }
        text_range(start, self.notes.len() - start, Table::Notes)
    }

    /// A note's text.
    pub fn note_text(&self, text: Text) -> &str {
        text.of(&self.notes)
    }

    /// What resolves the names of token `at`: `$crate`'s crate, def-site and local hygiene.
    /// Outside the stream there is no mark, with the root edition E2015.
    pub fn hygiene(&self, at: usize) -> TokenHygiene {
        match self.tokens.tokens().get(at) {
            Some(token) => self.tokens.hygiene(token.ctx),
            None => TokenHygiene { mark: None, edition: Edition::E2015 },
        }
    }

    /// The innermost non-transparent mark of token `at` ([`TokenStream::non_transparent_mark`]):
    /// skips [`Transparency::Transparent`] (`call_site`) marks so `$crate` and def-site hygiene
    /// attribute to the enclosing non-transparent macro, or `None` at the call's crate.
    pub fn non_transparent_mark(&self, at: usize) -> Option<Mark> {
        self.tokens.tokens().get(at).and_then(|token| self.tokens.non_transparent_mark(token.ctx))
    }

    /// The [`crate::origin_column::TextMark`] of token `at` ([`TokenStream::text_mark_of`]):
    /// preserves the innermost non-transparent mark for hygiene (including the full context
    /// chain's [`crate::local_hygiene`] keyed by `this`), or else the innermost
    /// [`Transparency::Transparent`] mark so edition-gated checks read the emitting macro's
    /// edition.
    pub fn text_mark_of(&self, at: usize, this: ContentId) -> Option<crate::origin_column::TextMark> {
        self.tokens.tokens().get(at).and_then(|token| self.tokens.text_mark_of(token.ctx, this))
    }

    /// The expansion's canonical bytes: equal expansions, and only they, give equal bytes.
    pub fn encode<S: Sink>(&self, out: &mut S) {
        out.put(b"blaze v2 expansion 1");
        self.tokens.encode(out);
        for origin in self.origins.iter() {
            origin.encode(out);
        }
        out.put(&crate::tokens::index(self.nested.len()).to_be_bytes());
        for nested in self.nested.iter() {
            nested.encode(out);
        }
        out.put(&crate::tokens::index(self.holes.len()).to_be_bytes());
        for hole in self.holes.iter() {
            out.put(&hole.token.to_be_bytes());
            out.put(&[hole.of.byte()]);
        }
        self.reads.encode(out);
        out.put(&crate::tokens::index(self.diagnostics.len()).to_be_bytes());
        for diagnostic in self.diagnostics.iter() {
            self.encode_diagnostic(*diagnostic, out);
        }
        out.put(&self.arm.map_or(u32::MAX, |it| it).to_be_bytes());
    }

    fn encode_diagnostic<S: Sink>(&self, diagnostic: Diagnostic, out: &mut S) {
        let text = |out: &mut S, text: Text| {
            let text = self.note_text(text);
            out.put(&crate::tokens::index(text.len()).to_be_bytes());
            out.put(text.as_bytes());
        };
        let origin = |out: &mut S, at: Option<TokenOrigin>| match at {
            None => out.put(&[0]),
            Some(origin) => {
                out.put(&[1]);
                origin.encode(out);
            }
        };
        match diagnostic {
            Diagnostic::NoRuleMatched { rules, closest, token, expected, at } => {
                out.put(&[0]);
                out.put(&rules.to_be_bytes());
                match closest {
                    None => out.put(&[0]),
                    Some(arm) => {
                        out.put(&[1]);
                        out.put(&arm.to_be_bytes());
                    }
                }
                match token {
                    None => out.put(&[0]),
                    Some(token) => {
                        out.put(&[1]);
                        text(out, token);
                    }
                }
                text(out, expected);
                origin(out, at);
            }
            Diagnostic::Binding { message, at } => {
                out.put(&[1]);
                text(out, message);
                origin(out, at);
            }
            Diagnostic::LeftoverTokens { at } => {
                out.put(&[2]);
                origin(out, at);
            }
            Diagnostic::LimitExceeded => out.put(&[3]),
            Diagnostic::UnexpectedToken { at } => {
                out.put(&[4]);
                origin(out, at);
            }
            Diagnostic::BadDefinition { message } => {
                out.put(&[5]);
                text(out, message);
            }
            Diagnostic::CompileError { message } => {
                out.put(&[6]);
                text(out, message);
            }
            Diagnostic::EnvNotDefined { name, message } => {
                out.put(&[7]);
                text(out, name);
                match message {
                    None => out.put(&[0]),
                    Some(message) => {
                        out.put(&[1]);
                        text(out, message);
                    }
                }
            }
            Diagnostic::Include { path, why } => {
                out.put(&[8, why.byte()]);
                text(out, path);
            }
            Diagnostic::Derive { message } => {
                out.put(&[9]);
                text(out, message);
            }
            Diagnostic::Builtin { message, at } => {
                out.put(&[10]);
                text(out, message);
                origin(out, at);
            }
            Diagnostic::ProcMacro { level, message, at } => {
                out.put(&[11, level.byte()]);
                text(out, message);
                origin(out, at);
            }
            Diagnostic::ProcMacroPanicked { message } => {
                out.put(&[12]);
                text(out, message);
            }
        }
    }
}

impl<'b> PartialEq<Expansion<'b>> for Expansion<'_> {
    fn eq(&self, other: &Expansion<'b>) -> bool {
        self.tokens == other.tokens
            && self.origins.as_slice() == other.origins.as_slice()
            && self.nested.as_slice() == other.nested.as_slice()
            && self.holes.as_slice() == other.holes.as_slice()
            && self.reads == other.reads
            && self.diagnostics.as_slice() == other.diagnostics.as_slice()
            && self.notes.as_slice() == other.notes.as_slice()
            && self.arm == other.arm
    }
}

/// What [`crate::expand`] gives.
#[derive(Debug)]
pub enum Expanded<'a> {
    Expansion(Expansion<'a>),
    /// An eager macro whose input has macro calls: expand each (as [`crate::Inside::EagerInput`]),
    /// seal each answer, and call again with them in [`crate::Eager::answers`], in this order.
    /// The ranges are of the call's input.
    NeedsExpanded(GuardedVec<'a, NestedCall>),
}

// SAFETY: indices in the call and definition streams or a closed transparency value.
unsafe impl Portable for TokenOrigin {}
// SAFETY: closed enums.
unsafe impl Portable for NestedKind {}
// SAFETY: closed enums.
unsafe impl Portable for PathScope {}
// SAFETY: ranges and indices of the expansion's own tokens and closed enums.
unsafe impl Portable for NestedCall {}
// SAFETY: a closed enum.
unsafe impl Portable for HoleOf {}
// SAFETY: an index of the expansion's own tokens and a closed enum.
unsafe impl Portable for Hole {}
// SAFETY: a closed enum.
unsafe impl Portable for ReadKind {}
// SAFETY: a content digest, a bool or a number.
unsafe impl Portable for ReadAnswer {}
// SAFETY: the closed kind and answer travel with the subject's range in Reads.
unsafe impl Portable for Read {}
// SAFETY: the ordered reads and their subject bytes travel together. The guards'
// allocator handles and storage addresses are excluded from the encoding.
unsafe impl Portable for Reads<'_> {}
// SAFETY: a closed enum.
unsafe impl Portable for IncludeFailure {}
// SAFETY: counts, ranges of the expansion's notes and `TokenOrigin`s.
unsafe impl Portable for Diagnostic {}
// SAFETY: the stream, reads, notes, rule index and ordered columns above are
// encoded by value. Their ranges name the accompanying tables or source streams.
// The guard pointers and allocation metadata have no part in the record.
unsafe impl Portable for Expansion<'_> {}

#[cfg(test)]
mod hold_tests {
    use super::{Held, ReadAnswer, ReadKind, Reads};
    use crate::Edition;
    use crate::extent_tests::NoCx;

    /// A cfg read whose recorded predicate does not lex is `Unreadable` (the reads are broken),
    /// never `NotAskable` (a read that cannot be asked, which a holder answers by expanding
    /// again). The control: the same read with a predicate that lexes is asked (NoCx answers
    /// `false`, so the `true` it recorded has moved).
    #[test]
    fn a_cfg_read_that_does_not_lex_is_unreadable_not_unaskable() {
        let alloc = blaze_own::testing::heap().alloc();
        let held = |predicate: &str| {
            let mut reads = Reads::new_in(alloc);
            reads.push(ReadKind::Cfg, predicate, ReadAnswer::Bool(true)).expect("fits");
            reads.hold(&NoCx, Edition::E2021, alloc).expect("the host answers")
        };
        assert_eq!(held("\"unterminated"), Held::Unreadable { read: 0 });
        assert_eq!(held("unix"), Held::Moved { read: 0 });
    }
}
