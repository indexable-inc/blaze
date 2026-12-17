//! blaze's server of the pinned `proc_macro` bridge: the state one expansion's requests are
//! answered from, a sans-IO state machine. The driver ([`crate::host`]) hands it each request's
//! bytes and the module's output; it never touches the module, the clock or the disk.
//!
//! A token stream is flat, as blaze-expand's is: a group is its opening token, its tokens and
//! its closing token, so no walk here recurses. Each stream the client holds is a handle into
//! [`Server::streams`]; an owned handle the client passes back is taken out, as rustc's server
//! does.
//!
//! A span is a handle into [`Server::spans`]: where it points (a token of the call's input or
//! of its attribute's arguments, or none) and whose hygiene it has. Nothing in a span is a
//! position in a file: `line`, `column`, `local_file` and `byte_range` are refused
//! ([`ServerError::Position`], rule 71), `source_text` prints the tokens it covers, and `file`
//! is answered for a token written in the file holding the call ([`ProcCall::file`]), and for
//! `call_site` and `mixed_site` (one place: the call's path) of a call written in that file
//! ([`ProcCall::call_path`]); either answer is a read of the run ([`Server::asked_file`]).
//! `def_site`'s file (the macro's definition) is refused ([`ServerError::FileOfDefSite`]).
//! The output's spans become
//! [`TokenOrigin`]s: the input's token for a span of the input, [`TokenOrigin::Made`] of the
//! site's transparency for `call_site` (transparent), `mixed_site` (semi-opaque) and `def_site`
//! (opaque). `resolved_at` keeps the location of one span and the hygiene of the other, and the
//! hygiene is what the origin follows.

use std::fmt::Write as _;

use blaze_build_script::guarded::GuardedVec;
use blaze_expand::{
    CallPath, Ctx, Delim, Edition, HostError, LitKind, ProcCall, ProcDiagnostic, ProcKind, ProcLevel, ProcLimit, Produced, Raw, Reads,
    Spacing, Text, TokenKind, TokenOrigin, TokenStream, Transparency, lex,
};
use blaze_own::Alloc;
use blaze_own::cap::{String as CapString, Vec as CapVec};

use crate::{
    guarded::{Guarded, guard},
    protocol::Method,
    record,
    wire::{Malformed, Reader, Writer},
};

/// Groups imported from source and groups assembled over RPC share this bound.
const MAX_GROUP_DEPTH: usize = 4096;

fn check_rpc(len: usize, growth: usize) -> Result<(), ServerError> {
    if len.saturating_add(growth) > crate::confined_worker::MAX_PAYLOAD_BYTES {
        return Err(ServerError::Limit(ProcLimit::Output));
    }
    Ok(())
}

/// A scalar string reply, including the bridge's eight-byte length.
fn reply_string(w: &mut Writer<'_, '_>, text: &str) -> Result<(), ServerError> {
    check_rpc(w.out.len(), 8usize.saturating_add(text.len()))?;
    w.str(text);
    Ok(())
}

/// The most tokens the streams of one expansion hold together, the most bytes of symbol text,
/// spans and issued handles. Text also bounds each spelling and the tracked name and
/// diagnostic tables. Each table's entry count is capped by the handle limit.
/// An expansion past a limit is stopped by [`ProcLimit::Output`].
#[derive(Clone, Copy, Debug)]
pub struct ServerLimits {
    pub tokens: usize,
    pub text: usize,
    pub spans: usize,
    pub handles: usize,
}

impl ServerLimits {
    /// Far past what serde's, clap's or `sol!`'s largest expansions in tempo make (each under a
    /// million tokens), and small enough that a runaway module stops before it fills memory.
    pub const STANDARD: ServerLimits =
        ServerLimits { tokens: 1 << 24, text: 1 << 28, spans: 1 << 24, handles: 1 << 22 };
}

/// Why the server stopped an expansion: the module sent what no client of the pinned bridge
/// sends, or went past a limit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ServerError {
    /// A request the bridge never sends, in `method`.
    Malformed { method: Option<Method>, what: Malformed },
    /// A request tag past the bridge's methods.
    NoSuchMethod(u8),
    /// A handle the server never gave, or gave and took back.
    NoSuchStream { method: Method, handle: u32 },
    NoSuchSpan { method: Method, handle: u64 },
    /// A `Punct` whose character is not one rustc's lexer makes.
    BadPunct(char),
    /// An input group's delimiters do not pair.
    UnbalancedGroup { at: usize },
    /// A limit of [`ServerLimits`].
    Limit(ProcLimit),
    /// Bytes after a request's last argument.
    Trailing { method: Method },
    /// A question about where a span sits in its file (`line`, `column`, `local_file`,
    /// `byte_range`), which is not served.
    Position { method: Method },
    /// `file` of a call whose file the host does not answer (a toolchain crate's, a host told
    /// no file): `why`, as the host gave it. No path is made up (rule 3).
    FileUnknown { why: HostError },
    /// `file` of a `def_site` span: the file of the proc macro's definition, a path in its
    /// crate's sources that rustc takes from the crate's metadata (a machine's folder for a
    /// dependency), which is not told to the server and enters no key.
    FileOfDefSite,
    /// `file` of a `call_site` or `mixed_site` span of a call whose path an expansion made
    /// ([`blaze_expand::CallPath::Made`]): the call site sits in the file of the macro that
    /// made the path, which is not told to the server.
    FileOfMadeCall,
    /// `file` of a token an expansion made (no root context): its file is where the macro
    /// that wrote it is defined, which the server is not told.
    FileOfMadeToken,
    /// Attribute arguments given to a call of `kind`, which takes none.
    ArgumentsOnNonAttribute { kind: ProcKind },
}

impl std::fmt::Display for ServerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ServerError::Malformed { method: Some(method), what } => {
                write!(f, "sent `{}` {what}", method.name())
            }
            ServerError::Malformed { method: None, what } => write!(f, "gave as its output {what}"),
            ServerError::NoSuchMethod(tag) => write!(f, "sent the request tag {tag}, which no method of the pinned bridge has"),
            ServerError::NoSuchStream { method, handle } => {
                write!(f, "passed `{}` the token stream {handle}, which it does not hold", method.name())
            }
            ServerError::NoSuchSpan { method, handle } => {
                write!(f, "passed `{}` the span {handle}, which the server never gave", method.name())
            }
            ServerError::BadPunct(ch) => write!(f, "made a `Punct` from {ch:?}, which is not punctuation"),
            ServerError::UnbalancedGroup { at } => write!(f, "received an unmatched delimiter at token {at}"),
            ServerError::Limit(limit) => write!(f, "went past its {limit:?} limit"),
            ServerError::Trailing { method } => write!(f, "sent `{}` bytes after its last argument", method.name()),
            ServerError::Position { method } => write!(
                f,
                "asked `{}`, where a span sits in its file, which blaze does not answer: an expansion is keyed by its item, not its place (rule 71)",
                method.name()
            ),
            ServerError::FileUnknown { why } => {
                write!(f, "asked `span_file` of a call whose file the host does not answer ({why}): no path is made up (rule 3)")
            }
            ServerError::FileOfDefSite => write!(
                f,
                "asked `span_file` of `def_site`, the file of the macro's own definition, which blaze does not answer: only the file holding the call is told to the macro"
            ),
            ServerError::FileOfMadeCall => write!(
                f,
                "asked `span_file` of `call_site` or `mixed_site` of a call an expansion made, which blaze does not answer: the call site sits in the file of the macro that made the call, which is not told to the macro"
            ),
            ServerError::FileOfMadeToken => write!(
                f,
                "asked `span_file` of a token a macro wrote, which blaze does not answer: its file is where that macro is defined, which is not told to the macro"
            ),
            ServerError::ArgumentsOnNonAttribute { kind } => write!(f, "was given attribute arguments on a {kind:?} call, which takes none"),
        }
    }
}

/// A symbol: a range of [`Server::text`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Sym {
    at: u32,
    len: u32,
}

/// A span handle, nonzero.
type SpanId = u32;

/// One token of a server stream.
#[derive(Clone, Copy, Debug)]
enum Tok {
    /// A group's opening, with its three spans.
    Open { delim: Delim, open: SpanId, close: SpanId, entire: SpanId },
    Close { delim: Delim },
    Ident { sym: Sym, raw: bool, span: SpanId },
    Punct { ch: u8, joint: bool, span: SpanId },
    Literal { kind: LitKind, sym: Sym, suffix: Option<Sym>, span: SpanId },
}

/// Which token sequence a span points into.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Source {
    Input,
    /// Of the attribute's arguments.
    Attr,
    /// The call's path: `call_site` and `mixed_site` (one place, two hygienes), and what
    /// `from_str` and `literal_from_str` make.
    CallSite,
    /// The macro's definition: `def_site`.
    DefSite,
}

/// Keep the token as well as its edge. After a token and before the next
/// one are distinct file locations, even when neither covers any text.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Side {
    Before,
    After,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Place {
    source: Source,
    start: (u32, Side),
    end: (u32, Side),
}

impl Place {
    fn token(source: Source, at: u32) -> Self {
        Self { source, start: (at, Side::Before), end: (at, Side::After) }
    }
}

/// A span: where it points and the origin a token of it gets.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct SpanData {
    place: Place,
    hygiene: TokenOrigin,
}

/// The fixed handles of [`ExpnGlobals`](crate::protocol): `def_site`, `call_site`,
/// `mixed_site`.
const DEF_SITE: SpanId = 1;
const CALL_SITE: SpanId = 2;
const MIXED_SITE: SpanId = 3;

/// A diagnostic the macro emitted: its level, its message's range in `diag_text`, its first
/// span.
#[derive(Clone, Copy, Debug)]
struct Diag {
    level: ProcLevel,
    message: (u32, u32),
    span: Option<SpanId>,
}

/// What the module's run gave.
#[derive(Debug)]
pub enum Outcome {
    /// The stream of this handle; `None` for the empty stream (`proc_macro::TokenStream`
    /// holds an `Option` of the bridge's, and its encoding is that `Option`'s).
    Tokens(Option<u32>),
    /// A panic, with its message.
    Panicked(String),
}

/// What a `track_*` call told the server: the driver records each as a read.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Tracked {
    Env(String),
    Path(String),
}

/// One expansion's server.
pub struct Server {
    edition: Edition,
    limits: ServerLimits,
    /// Streams by handle - 1; `None` once taken back.
    streams: GuardedVec<'static, Option<GuardedVec<'static, Tok>>>,
    tokens: usize,
    /// Spans by handle - 1.
    spans: GuardedVec<'static, SpanData>,
    text: GuardedVec<'static, u8>,
    /// Original spellings for source_text, independent of normalized bridge handles.
    input: GuardedVec<'static, Tok>,
    attr: GuardedVec<'static, Tok>,
    diags: GuardedVec<'static, Diag>,
    diag_text: GuardedVec<'static, u8>,
    tracked_bytes: usize,
    tracked: GuardedVec<'static, Tracked>,
    /// The call's file as the host shows it ([`ProcCall::file`]), a range of `text`, or why
    /// the host does not answer it.
    file: Result<Sym, HostError>,
    /// Whether each token of the input, and of the attribute's arguments, was written in the
    /// file holding the call: a root context, no expansion made it. Only such a token's
    /// `file` is the call's.
    written_input: Guarded<'static, CapVec<bool>>,
    written_attr: Guarded<'static, CapVec<bool>>,
    /// Whether the call's path was written in the file holding the call: only then is that
    /// file `call_site`'s and `mixed_site`'s.
    call_path: CallPath,
    /// Whether `span_file` was answered: the driver then records the call's file as a read of
    /// the run (host.rs, sandbox.rs `CALL_FILE`), so a kept answer is taken only for a call
    /// whose file is shown the same.
    pub(crate) asked_file: bool,
    /// Requests answered: the expansion's span says how many.
    pub requests: u64,
    /// The runner's scratch for the bridge tables and `ts_from_str` lexer.
    scratch: Alloc<'static>,
}

fn origin_byte(origin: TokenOrigin) -> u8 {
    match origin {
        TokenOrigin::Input(_) => 0,
        TokenOrigin::AttrArgs(_) => 1,
        TokenOrigin::Def(_) | TokenOrigin::Params(_) => 2,
        TokenOrigin::Made(_) => 3,
    }
}

fn lit_write(w: &mut Writer<'_, '_>, kind: LitKind) {
    // DocStrRaw is record-only. The bridge sees the equivalent raw string.
    let kind = kind.without_doc_provenance();
    let [tag, hashes] = record::lit_bytes(kind);
    w.u8(tag);
    if matches!(tag, 5 | 7 | 9) {
        w.u8(hashes);
    }
}

fn lit_read(r: &mut Reader<'_>) -> Result<LitKind, Malformed> {
    let tag = r.u8()?;
    let hashes = if matches!(tag, 5 | 7 | 9) { r.u8()? } else { 0 };
    record::lit_of(tag, hashes)
        .filter(|kind| !matches!(kind, LitKind::DocStrRaw(_)))
        .ok_or(Malformed::Tag("the LitKind tag", tag))
}

/// The punctuation rustc's lexer makes one `Punct` of.
fn is_punct(ch: u8) -> bool {
    b"=<>!~+-*/%^&|@.,;:#$?'".contains(&ch)
}

/// The source slices needed before expansion lexing (which repairs groups),
/// also used to discover script modules. Skip trivia, keep quoted text whole,
/// and split punctuation. The lexer still owns validation of token contents.
pub(crate) fn source_tokens(text: &str) -> impl Iterator<Item = &str> {
    source_tokens_in(text, Edition::E2024)
}

fn source_tokens_in(text: &str, edition: Edition) -> impl Iterator<Item = &str> {
    fn word(c: char) -> bool {
        c == '_' || c.is_ascii_alphanumeric() || (!c.is_ascii() && !c.is_whitespace())
    }

    let mut chars = text.chars();
    std::iter::from_fn(move || loop {
        let start = chars.as_str();
        let ch = chars.next()?;
        match ch {
            c if c.is_whitespace() => continue,
            '/' if chars.as_str().starts_with('/') => {
                chars.find(|&c| c == '\n')?;
                continue;
            }
            '/' if chars.as_str().starts_with('*') => {
                chars.next()?;
                let mut depth = 1usize;
                while depth != 0 {
                    let c = chars.next()?;
                    if c == '/' && chars.as_str().starts_with('*') {
                        chars.next()?;
                        depth += 1;
                    } else if c == '*' && chars.as_str().starts_with('/') {
                        chars.next()?;
                        depth -= 1;
                    }
                }
                continue;
            }
            '"' | '\'' => {
                // A character contains one scalar or an escape. An apostrophe
                // before a word without a closing quote starts a lifetime.
                let mut look = chars.clone();
                if ch == '\'' && look.next().map_or(false, word) && !look.as_str().starts_with('\'') {
                    chars = chars.as_str().trim_start_matches(word).chars();
                } else {
                    while let Some(c) = chars.next() {
                        if c == ch {
                            break;
                        }
                        if c == '\\' {
                            chars.next();
                        }
                    }
                }
            }
            c if word(c) => {
                let tail = chars.as_str().trim_start_matches(word);
                let prefix = start.get(..start.len().checked_sub(tail.len())?)?;
                chars = tail.chars();
                if matches!(prefix, "r" | "br") || (prefix == "cr" && edition >= Edition::E2021) {
                    let after = tail.trim_start_matches('#');
                    if let Some(body) = after.strip_prefix('"') {
                        let hashes = tail.get(..tail.len().checked_sub(after.len())?)?;
                        chars = body.chars();
                        // Each failed match examines only the hashes up to the
                        // next non-hash byte, so all quote probes together are linear.
                        while chars.find(|&c| c == '"').is_some() {
                            if let Some(rest) = chars.as_str().strip_prefix(hashes) {
                                chars = rest.chars();
                                break;
                            }
                        }
                    } else if prefix == "r" {
                        if let Some(rest) = tail.strip_prefix('#').filter(|s| s.chars().next().map_or(false, word)) {
                            chars = rest.trim_start_matches(word).chars();
                        }
                    }
                }
            }
            _ => {}
        }
        return start.get(..start.len().checked_sub(chars.as_str().len())?);
    })
}

fn balanced_source(text: &str, edition: Edition, scratch: Alloc<'_>) -> Result<bool, ServerError> {
    // A bracket after trivia starts an inner attribute, not a shebang.
    let text = match text.strip_prefix("#!") {
        Some(rest) if source_tokens_in(rest, edition).next() != Some("[") => {
            rest.split_once('\n').map_or("", |(_, body)| body)
        }
        Some(_) | None => text,
    };
    let mut expected = GuardedVec::new_in(scratch);
    for token in source_tokens_in(text, edition) {
        match token {
            "(" => expected.push(')'),
            "[" => expected.push(']'),
            "{" => expected.push('}'),
            ")" | "]" | "}" => {
                if expected.pop() != token.chars().next() {
                    return Ok(false);
                }
            }
            _ => {}
        }
        if expected.len() > MAX_GROUP_DEPTH {
            return Err(ServerError::Limit(ProcLimit::Output));
        }
    }
    Ok(expected.is_empty())
}

/// Check each fragment before appending it, including escapes, quotes and raw delimiters.
struct Spelling {
    text: String,
    limit: usize,
}

impl std::fmt::Write for Spelling {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        if text.len() > self.limit - self.text.len() {
            return Err(std::fmt::Error);
        }
        self.text.push_str(text);
        Ok(())
    }
}

impl Spelling {
    fn append(&mut self, args: std::fmt::Arguments<'_>) -> Result<(), ServerError> {
        self.write_fmt(args).map_err(|_| ServerError::Limit(ProcLimit::Output))
    }

    fn literal(&mut self, kind: LitKind, sym: &str, suffix: &str) -> Result<(), ServerError> {
        match kind {
            LitKind::Byte => self.append(format_args!("b'{sym}'{suffix}")),
            LitKind::Char => self.append(format_args!("'{sym}'{suffix}")),
            LitKind::Integer | LitKind::Float | LitKind::Err => self.append(format_args!("{sym}{suffix}")),
            LitKind::Str => self.append(format_args!("\"{sym}\"{suffix}")),
            LitKind::ByteStr => self.append(format_args!("b\"{sym}\"{suffix}")),
            LitKind::CStr => self.append(format_args!("c\"{sym}\"{suffix}")),
            LitKind::StrRaw(n) | LitKind::DocStrRaw(n) | LitKind::ByteStrRaw(n) | LitKind::CStrRaw(n) => {
                let prefix = if matches!(kind, LitKind::ByteStrRaw(_)) {
                    "br"
                } else if matches!(kind, LitKind::CStrRaw(_)) {
                    "cr"
                } else {
                    "r"
                };
                let hashes = "#".repeat(usize::from(n));
                self.append(format_args!("{prefix}{hashes}\"{sym}\"{hashes}{suffix}"))
            }
        }
    }
}

fn literal_parts(text: &str, suffix_len: u32) -> Result<(&str, &str), ServerError> {
    let split = text.len().checked_sub(crate::wide(suffix_len)).ok_or(ServerError::Malformed {
        method: None,
        what: Malformed::Short("a literal suffix"),
    })?;
    if !text.is_char_boundary(split) {
        return Err(ServerError::Malformed { method: None, what: Malformed::NotUtf8 });
    }
    Ok(text.split_at(split))
}

/// Imported and newly constructed names share the bridge's symbol spelling.
/// Literal bodies and source paths are never identifiers.
fn symbol_name<'s>(text: &'s str, limit: usize, scratch: Alloc<'_>) -> Result<std::borrow::Cow<'s, str>, ServerError> {
    if text.is_ascii() {
        return Ok(std::borrow::Cow::Borrowed(text));
    }
    let mut parts = GuardedVec::new_in(scratch);
    parts.extend_from_iter(bstd::unicode::nfd_chars(text));
    let mut normalized = String::new();
    for &ch in bstd::unicode::compose_nfd(&mut parts) {
        if ch.len_utf8() > limit - normalized.len() {
            return Err(ServerError::Limit(ProcLimit::Output));
        }
        normalized.push(ch);
    }
    Ok(std::borrow::Cow::Owned(normalized))
}

fn output_offset(value: usize) -> Result<u32, ServerError> {
    u32::try_from(value).map_err(|_| ServerError::Limit(ProcLimit::Output))
}

impl Server {
    /// The server of one call of `edition`, and the bytes the client is run on
    /// (`ExpnGlobals` and the input's handles) written to `run_input`. The streams served
    /// follow the call's kind: an attribute macro always gets two, `(arguments, item)`, as
    /// rustc passes them, so `#[m]` gets empty arguments, never none (its client reads a
    /// handle for each); a derive or a fn-like macro gets its one input.
    pub fn new(edition: Edition, limits: ServerLimits, call: &ProcCall<'_>, scratch: Alloc<'static>, run_input: &mut GuardedVec<'_, u8>) -> Result<Server, ServerError> {
        // The bridge and the produced text tables can represent only u32 offsets.
        let limits = ServerLimits {
            text: limits.text.min(crate::wide(u32::MAX)),
            spans: limits.spans.min(crate::wide(u32::MAX)),
            tokens: limits.tokens.min(crate::wide(u32::MAX)),
            handles: limits.handles.min(crate::wide(u32::MAX)),
        };
        if limits.spans < crate::wide(MIXED_SITE) {
            return Err(ServerError::Limit(ProcLimit::Output));
        }
        let empty = TokenStream::new_in(scratch);
        let input = call.input;
        let attr = match call.kind {
            ProcKind::Attr => Some(call.attr_args.unwrap_or(&empty)),
            ProcKind::FnLike | ProcKind::Derive => match call.attr_args {
                None => None,
                Some(_) => return Err(ServerError::ArgumentsOnNonAttribute { kind: call.kind }),
            },
        };
        // The call's file is the text's first symbol: a path past the text limit stops the
        // expansion as any symbol past it does.
        let mut text = GuardedVec::new_in(scratch);
        let file = match call.file {
            Ok(file) if file.len() > limits.text => return Err(ServerError::Limit(ProcLimit::Output)),
            Ok(file) => {
                text.extend_from_slice(file.as_bytes());
                Ok(Sym { at: 0, len: output_offset(file.len())? })
            }
            Err(why) => Err(why),
        };
        let arg_tokens = attr.map_or(0, |args| args.tokens().len());
        if input.tokens().len() > limits.tokens || arg_tokens > limits.tokens - input.tokens().len() {
            return Err(ServerError::Limit(ProcLimit::Output));
        }
        let written = |stream: &TokenStream<'_>| {
            with alloc = scratch {
                let mut out = guard(CapVec::with_capacity(stream.tokens().len()), scratch);
                for token in stream.tokens() {
                    out.0.push(token.ctx.root_edition().is_some());
                }
                out
            }
        };
        let written_input = written(input);
        let written_attr = attr.map_or_else(|| guard(CapVec::new(), scratch), written);
        let mut server = Server {
            edition,
            limits,
            streams: GuardedVec::new_in(scratch),
            tokens: 0,
            spans: GuardedVec::new_in(scratch),
            text,
            input: GuardedVec::new_in(scratch),
            attr: GuardedVec::new_in(scratch),
            diags: GuardedVec::new_in(scratch),
            diag_text: GuardedVec::new_in(scratch),
            tracked_bytes: 0,
            tracked: GuardedVec::new_in(scratch),
            file,
            written_input,
            written_attr,
            call_path: call.call_path,
            asked_file: false,
            requests: 0,
            scratch,
        };
        let site = |source, t| SpanData { place: Place::token(source, 0), hygiene: TokenOrigin::Made(t) };
        server.spans.extend_from_slice(&[
            site(Source::DefSite, Transparency::Opaque),
            site(Source::CallSite, Transparency::Transparent),
            site(Source::CallSite, Transparency::SemiOpaque),
        ]);
        let mut item = server.import(input, |i| SpanData { place: Place::token(Source::Input, i), hygiene: TokenOrigin::Input(i) })?;
        server.input = item.clone();
        server.normalize_names(&mut item)?;
        let attr_handle = match attr {
            Some(attr) => {
                let mut args = server.import(attr, |i| SpanData { place: Place::token(Source::Attr, i), hygiene: TokenOrigin::AttrArgs(i) })?;
                server.attr = args.clone();
                server.normalize_names(&mut args)?;
                Some(server.hold(args)?)
            }
            None => None,
        };
        let item = server.hold(item)?;
        run_input.clear();
        let mut w = Writer { out: run_input };
        w.handle(DEF_SITE);
        w.handle(CALL_SITE);
        w.handle(MIXED_SITE);
        // `expand2`'s client reads `(attribute, item)`, as rustc passes them.
        if let Some(attr) = attr_handle {
            w.handle(attr);
        }
        w.handle(item);
        Ok(server)
    }

    pub(crate) fn take_tracked(&mut self) -> GuardedVec<'static, Tracked> {
        core::mem::replace(&mut self.tracked, GuardedVec::new_in(self.scratch))
    }

    fn span(&mut self, data: SpanData) -> Result<SpanId, ServerError> {
        if self.spans.len() >= self.limits.spans {
            return Err(ServerError::Limit(ProcLimit::Output));
        }
        self.spans.push(data);
        output_offset(self.spans.len())
    }

    fn span_data(&self, method: Method, handle: SpanId) -> Result<SpanData, ServerError> {
        handle
            .checked_sub(1)
            .and_then(|at| self.spans.get(crate::wide(at)).copied())
            .ok_or(ServerError::NoSuchSpan { method, handle: u64::from(handle) })
    }

    /// What `span_file` answers for `span`: the file holding the call, for a span whose first
    /// token was written in it (rustc's `Span::file` of a joined or resolved span is its first
    /// token's place's file), and for `call_site` / `mixed_site` of a call whose path was
    /// written in it (rustc's call site is the call's path: the `m!`, the attribute, the
    /// derive's name, in the file holding the item). `def_site`'s file, a made token's, a
    /// made call's site, or a call whose file the host does not answer is refused by name.
    fn file_of(&self, span: SpanData) -> Result<Sym, ServerError> {
        let lo = crate::wide(span.place.start.0);
        match span.place.source {
            Source::Input if self.written_input.0.get(lo) != Some(&true) => {
                return Err(ServerError::FileOfMadeToken);
            }
            Source::Attr if self.written_attr.0.get(lo) != Some(&true) => {
                return Err(ServerError::FileOfMadeToken);
            }
            Source::Input | Source::Attr => {}
            Source::CallSite => match self.call_path {
                CallPath::Written => {}
                CallPath::Made => return Err(ServerError::FileOfMadeCall),
            },
            Source::DefSite => return Err(ServerError::FileOfDefSite),
        }
        self.file.map_err(|why| ServerError::FileUnknown { why })
    }

    fn sym(&mut self, text: &str) -> Result<Sym, ServerError> {
        if text.len() > self.limits.text - self.text.len() {
            return Err(ServerError::Limit(ProcLimit::Output));
        }
        let at = output_offset(self.text.len())?;
        self.text.extend_from_slice(text.as_bytes());
        Ok(Sym { at, len: output_offset(text.len())? })
    }

    fn sym_text(&self, sym: Sym) -> &str {
        // Each symbol is a whole `&str` the server pushed.
        Text { at: sym.at, len: sym.len }.of(&self.text)
    }

    /// `stream`'s tokens as server tokens, the span of the token at `i` made by `span_of(i)`
    /// (whole groups get a span from their opening to their closing token).
    fn import(&mut self, stream: &TokenStream<'_>, span_of: impl Fn(u32) -> SpanData) -> Result<GuardedVec<'static, Tok>, ServerError> {
        let tokens = stream.tokens();
        if tokens.len() > self.limits.tokens - self.tokens {
            return Err(ServerError::Limit(ProcLimit::Output));
        }
        // Pair each opener once, including invisible groups. Searching forward
        // independently at every opener visits inner tokens once per ancestor.
        let mut closes = GuardedVec::new_in(self.scratch);
        closes.resize(tokens.len(), 0u32);
        let mut stack = GuardedVec::new_in(self.scratch);
        for (at, token) in tokens.iter().enumerate() {
            match token.kind {
                TokenKind::Open(delim) => {
                    if stack.len() >= MAX_GROUP_DEPTH {
                        return Err(ServerError::Limit(ProcLimit::Output));
                    }
                    stack.push((at, delim));
                }
                TokenKind::Close(delim) => {
                    let (open, expected) = stack.pop().ok_or(ServerError::UnbalancedGroup { at })?;
                    if delim != expected {
                        return Err(ServerError::UnbalancedGroup { at });
                    }
                    *closes.get_mut(open).ok_or(ServerError::UnbalancedGroup { at })? = output_offset(at)?;
                }
                TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Literal { .. } => {}
            }
        }
        if let Some((at, _)) = stack.pop() {
            return Err(ServerError::UnbalancedGroup { at });
        }
        let mut out = GuardedVec::with_capacity_in(tokens.len(), self.scratch);
        for (at, token) in tokens.iter().enumerate() {
            let i = output_offset(at)?;
            let text = stream.text_of(token);
            let tok = match token.kind {
                TokenKind::Open(delim) => {
                    let close = *closes.get(at).ok_or(ServerError::UnbalancedGroup { at })?;
                    let open = self.span(span_of(i))?;
                    let close_span = self.span(span_of(close))?;
                    let mut entire = span_of(i);
                    entire.place.end = span_of(close).place.end;
                    let entire = self.span(entire)?;
                    Tok::Open { delim, open, close: close_span, entire }
                }
                TokenKind::Close(delim) => Tok::Close { delim },
                TokenKind::Ident { raw, .. } => {
                    Tok::Ident { sym: self.sym(text)?, raw: raw == Raw::Yes, span: self.span(span_of(i))? }
                }
                TokenKind::Punct { char, spacing } => {
                    let ch = u8::try_from(char).map_err(|_| ServerError::BadPunct(char))?;
                    if !is_punct(ch) {
                        return Err(ServerError::BadPunct(char));
                    }
                    Tok::Punct { ch, joint: spacing == Spacing::Joint, span: self.span(span_of(i))? }
                }
                TokenKind::Literal { kind, suffix_len, .. } => {
                    let (body, suffix) = literal_parts(text, suffix_len)?;
                    // Match `rustc_expand/src/proc_macro_server.rs`: doc comments arrive at
                    // proc macros as cooked `LitKind::Str` literals (`escape_debug()`).
                    let (kind, sym) = match kind {
                        LitKind::DocStrRaw(_) => {
                            let mut escaped = guard(CapString::new(), self.scratch);
                            with alloc = self.scratch {
                                for ch in body.escape_debug() {
                                    if ch.len_utf8() > self.limits.text - self.text.len() - escaped.0.len() {
                                        return Err(ServerError::Limit(ProcLimit::Output));
                                    }
                                    escaped.0.push(ch);
                                }
                            }
                            (LitKind::Str, self.sym(escaped.0.as_str())?)
                        }
                        LitKind::Byte | LitKind::Char | LitKind::Integer | LitKind::Float
                        | LitKind::Str | LitKind::StrRaw(_) | LitKind::ByteStr | LitKind::ByteStrRaw(_)
                        | LitKind::CStr | LitKind::CStrRaw(_) | LitKind::Err => (kind, self.sym(body)?),
                    };
                    let suffix = if suffix.is_empty() { None } else { Some(self.sym(suffix)?) };
                    Tok::Literal { kind, sym, suffix, span: self.span(span_of(i))? }
                }
            };
            out.push(tok);
        }
        Ok(out)
    }

    /// Keep source spans on the original symbols. Only changed names need
    /// another entry in the bounded text table for the bridge.
    fn normalize_names(&mut self, tokens: &mut [Tok]) -> Result<(), ServerError> {
        for tok in tokens {
            let name = match tok {
                Tok::Ident { sym, .. } | Tok::Literal { suffix: Some(sym), .. } => sym,
                Tok::Open { .. } | Tok::Close { .. } | Tok::Punct { .. } | Tok::Literal { suffix: None, .. } => continue,
            };
            let spelling = self.sym_text(*name);
            if let std::borrow::Cow::Owned(normalized) = symbol_name(spelling, self.limits.text, self.scratch)? {
                if normalized != spelling {
                    *name = self.sym(&normalized)?;
                }
            }
        }
        Ok(())
    }

    /// A handle for `toks`.
    fn hold(&mut self, toks: GuardedVec<'static, Tok>) -> Result<u32, ServerError> {
        // Consuming a handle leaves a tombstone. Charge the slot for the whole run.
        if toks.len() > self.limits.tokens - self.tokens || self.streams.len() >= self.limits.handles {
            return Err(ServerError::Limit(ProcLimit::Output));
        }
        self.tokens += toks.len();
        self.streams.push(Some(toks));
        output_offset(self.streams.len())
    }

    fn take(&mut self, method: Method, handle: u32) -> Result<GuardedVec<'static, Tok>, ServerError> {
        let slot = handle.checked_sub(1).and_then(|at| self.streams.get_mut(crate::wide(at)));
        let toks = slot.and_then(Option::take).ok_or(ServerError::NoSuchStream { method, handle })?;
        self.tokens -= toks.len();
        Ok(toks)
    }

    fn get(&self, method: Method, handle: u32) -> Result<&[Tok], ServerError> {
        handle
            .checked_sub(1)
            .and_then(|at| self.streams.get(crate::wide(at)))
            .and_then(Option::as_deref)
            .ok_or(ServerError::NoSuchStream { method, handle })
    }

    /// Bound source and names before lexing or Unicode normalization allocates.
    fn read_text<'a>(&self, r: &mut Reader<'a>, method: Method) -> Result<&'a str, ServerError> {
        let text = r.str().map_err(|what| ServerError::Malformed { method: Some(method), what })?;
        if text.len() > self.limits.text {
            return Err(ServerError::Limit(ProcLimit::Output));
        }
        Ok(text)
    }

    /// Answers `request` into `reply` (cleared first).
    pub fn dispatch(&mut self, request: &[u8], reply: &mut GuardedVec<'_, u8>) -> Result<(), ServerError> {
        self.requests = self.requests.checked_add(1).ok_or(ServerError::Limit(ProcLimit::Output))?;
        reply.clear();
        check_rpc(request.len(), 0)?;
        let mut r = Reader::new(request);
        let tag = r.u8().map_err(|what| ServerError::Malformed { method: None, what })?;
        let method = Method::of(tag).ok_or(ServerError::NoSuchMethod(tag))?;
        let bad = |what| ServerError::Malformed { method: Some(method), what };
        // `Result::<_, PanicMessage>::Ok`: no request of this server fails by panicking.
        reply.push(0);
        let mut w = Writer { out: reply };
        match method {
            Method::TrackEnvVar | Method::TrackPath => {
                let name = r.str().map_err(bad)?;
                if self.tracked.len() >= self.limits.handles || name.len() > self.limits.text - self.tracked_bytes {
                    return Err(ServerError::Limit(ProcLimit::Output));
                }
                let tracked = if method == Method::TrackEnvVar {
                    if r.some().map_err(bad)? {
                        r.str().map_err(bad)?;
                    }
                    Tracked::Env(name.to_owned())
                } else {
                    Tracked::Path(name.to_owned())
                };
                self.tracked_bytes += name.len();
                self.tracked.push(tracked);
            }
            Method::LiteralFromStr => {
                let text = self.read_text(&mut r, method)?;
                match self.literal_from_str(text)? {
                    Some((kind, sym, suffix)) => {
                        w.ok(true);
                        lit_write(&mut w, kind);
                        reply_string(&mut w, &sym)?;
                        w.some(suffix.is_some());
                        if let Some(suffix) = &suffix {
                            reply_string(&mut w, suffix)?;
                        }
                        w.handle(CALL_SITE);
                    }
                    None => {
                        w.ok(false);
                        let mut error = Spelling { text: String::new(), limit: self.limits.text };
                        error.append(format_args!("{text:?} is not a literal"))?;
                        reply_string(&mut w, &error.text)?;
                    }
                }
            }
            Method::EmitDiagnostic => self.emit(&mut r, method)?,
            Method::TsDrop => {
                let handle = r.handle().map_err(bad)?;
                self.take(method, handle)?;
            }
            Method::TsClone => {
                let handle = r.handle().map_err(bad)?;
                let toks = self.get(method, handle)?;
                if toks.len() > self.limits.tokens - self.tokens || self.streams.len() >= self.limits.handles {
                    return Err(ServerError::Limit(ProcLimit::Output));
                }
                let copy = GuardedVec::from_slice_in(toks, self.scratch);
                let held = self.hold(copy)?;
                w.handle(held);
            }
            Method::TsIsEmpty => {
                let handle = r.handle().map_err(bad)?;
                let empty = self.get(method, handle)?.is_empty();
                w.bool(empty);
            }
            Method::TsExpandExpr => {
                // Eager expansion of an expression is not served: `Err(())`, which the client
                // reports to the macro as rustc's own refusal of a non-literal.
                self.get(method, r.handle().map_err(bad)?)?;
                w.ok(false);
            }
            Method::TsFromStr => {
                let text = self.read_text(&mut r, method)?;
                match self.from_str(text)? {
                    Some(toks) => {
                        let held = self.hold(toks)?;
                        w.ok(true);
                        w.handle(held);
                    }
                    None => {
                        w.ok(false);
                        w.str("cannot parse string into token stream");
                    }
                }
            }
            Method::TsToString => {
                let handle = r.handle().map_err(bad)?;
                let text = self.print(self.get(method, handle)?)?;
                reply_string(&mut w, &text)?;
            }
            Method::TsFromTokenTree => {
                let mut toks = GuardedVec::new_in(self.scratch);
                self.read_tree(&mut r, method, &mut toks)?;
                let held = self.hold(toks)?;
                w.handle(held);
            }
            Method::TsConcatTrees => {
                let mut toks = self.read_base(&mut r, method)?;
                let count = r.count().map_err(bad)?;
                for _ in 0..count {
                    self.read_tree(&mut r, method, &mut toks)?;
                }
                let held = self.hold(toks)?;
                w.handle(held);
            }
            Method::TsConcatStreams => {
                let mut toks = self.read_base(&mut r, method)?;
                let count = r.count().map_err(bad)?;
                for _ in 0..count {
                    let handle = r.handle().map_err(bad)?;
                    toks.extend_from_slice(&self.take(method, handle)?);
                }
                let held = self.hold(toks)?;
                w.handle(held);
            }
            Method::TsIntoTrees => {
                let handle = r.handle().map_err(bad)?;
                let toks = self.take(method, handle)?;
                self.write_trees(&toks, w.out)?;
            }
            Method::SpanDebug => {
                let span = self.span_data(method, r.handle().map_err(bad)?)?;
                let place = span.place;
                let (lo, hi) = (place.start.0, place.end.0);
                let text = match place.source {
                    Source::Input => format!("#{} input {lo}..={hi}", origin_byte(span.hygiene)),
                    Source::Attr => format!("#{} attribute {lo}..={hi}", origin_byte(span.hygiene)),
                    Source::CallSite | Source::DefSite => format!("#{} site", origin_byte(span.hygiene)),
                };
                w.str(&text);
            }
            Method::SpanParent => {
                self.span_data(method, r.handle().map_err(bad)?)?;
                w.some(false);
            }
            Method::SpanStart | Method::SpanEnd => {
                let handle = r.handle().map_err(bad)?;
                let mut span = self.span_data(method, handle)?;
                if span.place.start == span.place.end {
                    w.handle(handle);
                } else {
                    if method == Method::SpanStart {
                        span.place.end = span.place.start;
                    } else {
                        span.place.start = span.place.end;
                    }
                    w.handle(self.span(span)?);
                }
            }
            Method::SpanSource => {
                let handle = r.handle().map_err(bad)?;
                self.span_data(method, handle)?;
                w.handle(handle);
            }
            Method::SpanFile => {
                // The file holding the call (turso_macros' `get_caller_file` asks it of its
                // input's first token; harness-native-flecs-derive asks it of `call_site()`):
                // a read of the run, not of the item's place in the file.
                let span = self.span_data(method, r.handle().map_err(bad)?)?;
                let file = self.file_of(span)?;
                self.asked_file = true;
                reply_string(&mut w, self.sym_text(file))?;
            }
            Method::SpanByteRange | Method::SpanLine | Method::SpanColumn | Method::SpanLocalFile => {
                // Where the item sits in its file is not an input of an expansion (rule 71):
                // answering it would need a keyed read of the position, which the host does
                // not serve. Refused, never answered with a made-up place. `local_file` is a
                // path on this machine (rule 25), never answered.
                self.span_data(method, r.handle().map_err(bad)?)?;
                return Err(ServerError::Position { method });
            }
            Method::SpanJoin => {
                let a = r.handle().map_err(bad)?;
                let b = r.handle().map_err(bad)?;
                let (da, db) = (self.span_data(method, a)?, self.span_data(method, b)?);
                if da.place.source == db.place.source {
                    let place = Place {
                        source: da.place.source,
                        start: da.place.start.min(db.place.start),
                        end: da.place.end.max(db.place.end),
                    };
                    let joined = self.span(SpanData { place, hygiene: da.hygiene })?;
                    w.some(true);
                    w.handle(joined);
                } else {
                    w.some(false);
                }
            }
            Method::SpanSubspan => {
                self.span_data(method, r.handle().map_err(bad)?)?;
                r.bound().map_err(bad)?;
                r.bound().map_err(bad)?;
                w.some(false);
            }
            Method::SpanResolvedAt => {
                let a = self.span_data(method, r.handle().map_err(bad)?)?;
                let at = self.span_data(method, r.handle().map_err(bad)?)?;
                let span = self.span(SpanData { place: a.place, hygiene: at.hygiene })?;
                w.handle(span);
            }
            Method::SpanSourceText => {
                let handle = r.handle().map_err(bad)?;
                let span = self.span_data(method, handle)?;
                let source = match span.place.source {
                    Source::Input => Some(&self.input),
                    Source::Attr => Some(&self.attr),
                    Source::CallSite | Source::DefSite => None,
                };
                if let Some(toks) = source {
                    let invalid = ServerError::NoSuchSpan { method, handle: u64::from(handle) };
                    let offset = |(token, side): (u32, Side)| {
                        crate::wide(token).checked_add(usize::from(side == Side::After)).ok_or(invalid)
                    };
                    let range = offset(span.place.start)?..offset(span.place.end)?;
                    let text = self.print(toks.get(range).ok_or(invalid)?)?;
                    w.some(true);
                    reply_string(&mut w, &text)?;
                } else {
                    w.some(false);
                }
            }
            Method::SpanSaveSpan => {
                let handle = r.handle().map_err(bad)?;
                self.span_data(method, handle)?;
                w.usize(u64::from(handle));
            }
            Method::SpanRecoverProcMacroSpan => {
                let id = r.usize().map_err(bad)?;
                let handle = u32::try_from(id).map_err(|_| ServerError::NoSuchSpan { method, handle: id })?;
                self.span_data(method, handle)?;
                w.handle(handle);
            }
            Method::SymbolNormalizeAndValidateIdent => {
                let text = self.read_text(&mut r, method)?;
                let mut chars = text.chars();
                if chars.next().map_or(false, |c| c == '_' || bstd::unicode::is_xid_start(c))
                    && chars.all(bstd::unicode::is_xid_continue)
                {
                    w.ok(true);
                    reply_string(&mut w, &symbol_name(text, self.limits.text, self.scratch)?)?;
                } else {
                    w.ok(false);
                }
            }
        }
        if !r.is_empty() {
            return Err(ServerError::Trailing { method });
        }
        check_rpc(reply.len(), 0)
    }

    /// `Option<TokenStream>`: the base's tokens, taken, or none.
    fn read_base(&mut self, r: &mut Reader<'_>, method: Method) -> Result<GuardedVec<'static, Tok>, ServerError> {
        let bad = |what| ServerError::Malformed { method: Some(method), what };
        if r.some().map_err(bad)? {
            let handle = r.handle().map_err(bad)?;
            self.take(method, handle)
        } else {
            Ok(GuardedVec::new_in(self.scratch))
        }
    }

    /// One `TokenTree`, its group's stream taken, appended to `out` flat.
    fn read_tree(&mut self, r: &mut Reader<'_>, method: Method, out: &mut GuardedVec<'static, Tok>) -> Result<(), ServerError> {
        let bad = |what| ServerError::Malformed { method: Some(method), what };
        let tag = r.u8().map_err(bad)?;
        // Moving a held group into this stream leaves the inner token count
        // unchanged. Only the two delimiters are new.
        let additional = if tag == 0 { 2 } else { 1 };
        if out.len().saturating_add(additional) > self.limits.tokens - self.tokens {
            return Err(ServerError::Limit(ProcLimit::Output));
        }
        match tag {
            0 => {
                let tag = r.u8().map_err(bad)?;
                let delim = record::delim_of(tag).ok_or_else(|| bad(Malformed::Tag("the Delimiter tag", tag)))?;
                let inner = self.read_base(r, method)?;
                // Concatenation preserves depth. Wrapping a stream adds one level.
                // Short streams cannot contain enough pairs to reach the cap.
                if inner.len() >= 2 * MAX_GROUP_DEPTH {
                    let mut depth = 1usize;
                    for tok in inner.iter() {
                        match tok {
                            Tok::Open { .. } => {
                                if depth == MAX_GROUP_DEPTH {
                                    return Err(ServerError::Limit(ProcLimit::Output));
                                }
                                depth += 1;
                            }
                            Tok::Close { .. } => depth -= 1,
                            Tok::Punct { .. } | Tok::Ident { .. } | Tok::Literal { .. } => {}
                        }
                    }
                }
                let open = r.handle().map_err(bad)?;
                let close = r.handle().map_err(bad)?;
                let entire = r.handle().map_err(bad)?;
                for span in [open, close, entire] {
                    self.span_data(method, span)?;
                }
                out.push(Tok::Open { delim, open, close, entire });
                out.extend_from_slice(&inner);
                out.push(Tok::Close { delim });
            }
            1 => {
                let ch = r.u8().map_err(bad)?;
                let joint = r.bool().map_err(bad)?;
                let span = r.handle().map_err(bad)?;
                self.span_data(method, span)?;
                if !is_punct(ch) {
                    return Err(ServerError::BadPunct(char::from(ch)));
                }
                out.push(Tok::Punct { ch, joint, span });
            }
            2 => {
                let text = self.read_text(r, method)?;
                if text.starts_with("k#") {
                    return Err(bad(Malformed::ForcedKeyword));
                }
                let sym = self.sym(&symbol_name(text, self.limits.text, self.scratch)?)?;
                let raw = match r.u8().map_err(bad)? {
                    0 => false,
                    1 => true,
                    // ForcedKeyword (2) spells k#name. The parser rejects it and
                    // blaze_expand::Raw cannot represent it as an ordinary name.
                    other => return Err(bad(Malformed::Tag("IdentKind", other))),
                };
                let span = r.handle().map_err(bad)?;
                self.span_data(method, span)?;
                out.push(Tok::Ident { sym, raw, span });
            }
            3 => {
                let kind = lit_read(r).map_err(bad)?;
                let text = r.str().map_err(bad)?;
                let sym = self.sym(text)?;
                let suffix = if r.some().map_err(bad)? {
                    let text = self.read_text(r, method)?;
                    Some(self.sym(&symbol_name(text, self.limits.text, self.scratch)?)?)
                } else {
                    None
                };
                let span = r.handle().map_err(bad)?;
                self.span_data(method, span)?;
                out.push(Tok::Literal { kind, sym, suffix, span });
            }
            other => return Err(bad(Malformed::Tag("the TokenTree tag", other))),
        }
        Ok(())
    }

    /// A clone shares symbols until it leaves the server. Charge each occurrence
    /// before materializing the repeated bytes in a reply or produced stream.
    fn bound_text(left: usize, tok: &Tok) -> Result<usize, ServerError> {
        let (sym, suffix) = match *tok {
            Tok::Ident { sym, .. } => (sym, None),
            Tok::Literal { sym, suffix, .. } => (sym, suffix),
            Tok::Open { .. } | Tok::Close { .. } | Tok::Punct { .. } => return Ok(left),
        };
        left.checked_sub(crate::wide(sym.len))
            .and_then(|n| n.checked_sub(suffix.map_or(0, |s| crate::wide(s.len))))
            .ok_or(ServerError::Limit(ProcLimit::Output))
    }

    /// `Vec<TokenTree>` of `toks`' top level, each group's inside a new handle.
    fn write_trees(&mut self, toks: &[Tok], out: &mut GuardedVec<'_, u8>) -> Result<(), ServerError> {
        let mut left = self.limits.text;
        let count_at = out.len();
        Writer { out }.usize(0);
        let mut count = 0u64;
        let mut i = 0;
        while let Some(tok) = toks.get(i) {
            // Nested symbols stay behind group handles until those streams are requested.
            let remaining = Self::bound_text(left, tok)?;
            let payload = left - remaining;
            left = remaining;
            count += 1;
            match *tok {
                Tok::Open { delim, open, close, entire } => {
                    let end = close_index(toks, i)?;
                    let inner = toks.get(i + 1..end).ok_or(ServerError::UnbalancedGroup { at: i })?;
                    check_rpc(out.len(), if inner.is_empty() { 15 } else { 19 })?;
                    let mut w = Writer { out };
                    w.u8(0);
                    w.u8(record::delim_byte(delim));
                    if inner.is_empty() {
                        w.some(false);
                    } else {
                        let copy = GuardedVec::from_slice_in(inner, self.scratch);
                        let held = self.hold(copy)?;
                        let mut w = Writer { out };
                        w.some(true);
                        w.handle(held);
                    }
                    let mut w = Writer { out };
                    w.handle(open);
                    w.handle(close);
                    w.handle(entire);
                    i = end + 1;
                    continue;
                }
                Tok::Close { .. } => return Err(ServerError::UnbalancedGroup { at: i }),
                Tok::Ident { sym, raw, span } => {
                    check_rpc(out.len(), payload.saturating_add(14))?;
                    let mut w = Writer { out };
                    w.u8(2);
                    w.str(self.sym_text(sym));
                    w.u8(u8::from(raw));
                    w.handle(span);
                }
                Tok::Punct { ch, joint, span } => {
                    check_rpc(out.len(), 7)?;
                    let mut w = Writer { out };
                    w.u8(1);
                    w.u8(ch);
                    w.bool(joint);
                    w.handle(span);
                }
                Tok::Literal { kind, sym, suffix, span } => {
                    let mut w = Writer { out };
                    w.u8(3);
                    lit_write(&mut w, kind);
                    // Symbol length, suffix option and optional length, then span.
                    check_rpc(w.out.len(), payload.saturating_add(if suffix.is_some() { 21 } else { 13 }))?;
                    w.str(self.sym_text(sym));
                    w.some(suffix.is_some());
                    if let Some(suffix) = suffix {
                        w.str(self.sym_text(suffix));
                    }
                    w.handle(span);
                }
            }
            i += 1;
        }
        Writer { out }.set_usize(count_at, count)
            .map_err(|what| ServerError::Malformed { method: Some(Method::TsIntoTrees), what })?;
        Ok(())
    }

    /// Invalid source is an ordinary parse failure. Exhausting a stream budget stops the run.
    fn lex_source(&self, text: &str) -> Result<Option<TokenStream<'static>>, ServerError> {
        use blaze_expand::{LexError, StreamError};
        match lex(text, self.edition, self.scratch) {
            Ok(stream) => Ok(Some(stream)),
            Err(LexError::Stream(StreamError::TooLarge { .. })) => Err(ServerError::Limit(ProcLimit::Output)),
            Err(LexError::Refused { .. } | LexError::Stream(
                StreamError::ForcedKeyword | StreamError::MalformedAttribute { .. } | StreamError::NoSuchContext { .. }
            )) => Ok(None),
        }
    }

    /// `text` lexed as the edition's tokens, each spanned `call_site`; `None` when it is not
    /// tokens.
    fn from_str(&mut self, text: &str) -> Result<Option<GuardedVec<'static, Tok>>, ServerError> {
        if !balanced_source(text, self.edition, self.scratch)? {
            return Ok(None);
        }
        let Some(stream) = self.lex_source(text)? else { return Ok(None) };
        if stream.tokens().iter().any(|t| matches!(t.kind, TokenKind::Literal { kind: LitKind::Err, .. })) {
            return Ok(None);
        }
        let site = SpanData { place: Place::token(Source::CallSite, 0), hygiene: TokenOrigin::Made(Transparency::Transparent) };
        let mut tokens = self.import(&stream, |_| site)?;
        self.normalize_names(&mut tokens)?;
        Ok(Some(tokens))
    }

    /// `text` as one literal (a `-` before a number is part of it, as rustc reads it).
    fn literal_from_str(&mut self, text: &str) -> Result<Option<(LitKind, String, Option<String>)>, ServerError> {
        let Some(stream) = self.lex_source(text)? else { return Ok(None) };
        let tokens = stream.tokens();
        let (minus, token) = match tokens {
            [token] => ("", token),
            [minus, token] if matches!(minus.kind, TokenKind::Punct { char: '-', .. }) => ("-", token),
            [] | [_, _] | [_, _, _, ..] => return Ok(None),
        };
        let TokenKind::Literal { kind, suffix_len, .. } = token.kind else { return Ok(None) };
        if kind == LitKind::Err || (!minus.is_empty() && !matches!(kind, LitKind::Integer | LitKind::Float)) {
            return Ok(None);
        }
        let all = stream.text_of(token);
        let (body, suffix) = literal_parts(all, suffix_len)?;
        // The lexer drops trivia and shebangs, but Literal::from_str requires
        // exactly the literal spelling. It also folds CRLF and drops a lone
        // underscore suffix, both of which belong to the token.
        let mut spelling = Spelling { text: String::new(), limit: self.limits.text };
        spelling.append(format_args!("{minus}"))?;
        spelling.literal(kind, body, suffix)?;
        let spelling = spelling.text;
        let normalized;
        let source = if text.contains("\r\n") {
            normalized = text.replace("\r\n", "\n");
            normalized.as_str()
        } else {
            text
        };
        if source != spelling.as_str() && !(suffix.is_empty() && source.strip_suffix('_') == Some(spelling.as_str())) {
            return Ok(None);
        }
        let suffix = if suffix.is_empty() {
            None
        } else {
            Some(symbol_name(suffix, self.limits.text, self.scratch)?.into_owned())
        };
        Ok(Some((kind, format!("{minus}{body}"), suffix)))
    }

    /// `toks` printed as rustc's `TokenStream::to_string` spaces them: a space between two
    /// tokens, but none after a joint `Punct`, an opening delimiter, or before a closing one.
    fn print(&self, toks: &[Tok]) -> Result<String, ServerError> {
        let mut out = Spelling { text: String::new(), limit: self.limits.text };
        let mut glue = true;
        for tok in toks {
            let closing = matches!(tok, Tok::Close { .. });
            if !glue && !closing {
                out.append(format_args!(" "))?;
            }
            glue = false;
            match *tok {
                Tok::Open { delim, .. } => {
                    out.append(format_args!("{}", match delim {
                        Delim::Paren => "(",
                        Delim::Brace => "{",
                        Delim::Bracket => "[",
                        Delim::Invisible => "",
                    }))?;
                    glue = true;
                }
                Tok::Close { delim } => out.append(format_args!("{}", match delim {
                    Delim::Paren => ")",
                    Delim::Brace => "}",
                    Delim::Bracket => "]",
                    Delim::Invisible => "",
                }))?,
                Tok::Ident { sym, raw, .. } => {
                    if raw {
                        out.append(format_args!("r#"))?;
                    }
                    out.append(format_args!("{}", self.sym_text(sym)))?;
                }
                Tok::Punct { ch, joint, .. } => {
                    out.append(format_args!("{}", char::from(ch)))?;
                    glue = joint;
                }
                Tok::Literal { kind, sym, suffix, .. } => {
                    let suffix = suffix.map_or("", |it| self.sym_text(it));
                    out.literal(kind, self.sym_text(sym), suffix)?;
                }
            }
        }
        Ok(out.text)
    }

    /// `emit_diagnostic`: the diagnostic and its children, each kept with its first span.
    fn emit(&mut self, r: &mut Reader<'_>, method: Method) -> Result<(), ServerError> {
        let bad = |what| ServerError::Malformed { method: Some(method), what };
        // Diagnostics left to read at each depth: the walk of the tree, without recursion.
        let mut left = GuardedVec::new_in(self.scratch);
        left.push(1);
        while let Some(top) = left.last_mut() {
            if *top == 0 {
                left.pop();
                continue;
            }
            *top -= 1;
            let tag = r.u8().map_err(bad)?;
            let level = record::level_of(tag).ok_or_else(|| bad(Malformed::Tag("the Level tag", tag)))?;
            let message = r.str().map_err(bad)?;
            let spans = r.count().map_err(bad)?;
            let mut first = None;
            for _ in 0..spans {
                let span = r.handle().map_err(bad)?;
                self.span_data(method, span)?;
                first.get_or_insert(span);
            }
            if self.diags.len() >= self.limits.handles || message.len() > self.limits.text - self.diag_text.len() {
                return Err(ServerError::Limit(ProcLimit::Output));
            }
            let at = output_offset(self.diag_text.len())?;
            self.diag_text.extend_from_slice(message.as_bytes());
            self.diags.push(Diag { level, message: (at, output_offset(message.len())?), span: first });
            let children = r.count().map_err(bad)?;
            left.push(children);
        }
        Ok(())
    }

    /// What the run gave: `Result<TokenStream, PanicMessage>`.
    pub fn outcome(&self, output: &[u8]) -> Result<Outcome, ServerError> {
        check_rpc(output.len(), 0)?;
        let mut r = Reader::new(output);
        let bad = |what| ServerError::Malformed { method: None, what };
        let ok = r.u8().map_err(bad)?;
        let outcome = match ok {
            0 => Outcome::Tokens(if r.some().map_err(bad)? { Some(r.handle().map_err(bad)?) } else { None }),
            1 => {
                // `PanicMessage` is encoded as `Option<&str>`.
                let message = if r.some().map_err(bad)? { r.str().map_err(bad)? } else { "a panic with no message" };
                if message.len() > self.limits.text - self.diag_text.len() {
                    return Err(ServerError::Limit(ProcLimit::Output));
                }
                Outcome::Panicked(message.to_owned())
            }
            other => return Err(bad(Malformed::Tag("the Result tag", other))),
        };
        if !r.is_empty() {
            return Err(bad(Malformed::Short("the output, which has bytes after its end")));
        }
        Ok(outcome)
    }

    /// The stream `handle` (none for a panic) as blaze tokens with their origins, the
    /// diagnostics, and `reads`, in `alloc`.
    pub fn produce<'a>(&mut self, handle: Option<u32>, panicked: Option<&str>, reads: Reads<'a>, alloc: Alloc<'a>) -> Result<Produced<'a>, ProduceError> {
        let toks = match handle {
            Some(handle) => self.take(Method::TsDrop, handle).map_err(ProduceError::Server)?,
            None => GuardedVec::new_in(self.scratch),
        };
        toks.iter().try_fold(self.limits.text, Self::bound_text).map_err(ProduceError::Server)?;
        let mut out = with alloc = alloc { record::new_produced(TokenStream::new_in(alloc), reads) };
        let Produced { tokens, origins, text, diagnostics, .. } = &mut out;
        let ctx = Ctx::root(self.edition);
        let origin = |span| self.span_data(Method::TsDrop, span).map(|data| data.hygiene).map_err(ProduceError::Server);
        let mut closes = guard(CapVec::new(), alloc);
        for (at, tok) in toks.iter().enumerate() {
            match *tok {
                Tok::Open { delim, open, close, .. } => {
                    tokens.open(delim, ctx).map_err(ProduceError::Stream)?;
                    origins.push(origin(open)?);
                    with alloc = alloc { closes.0.push((delim, close, at)) };
                }
                Tok::Close { delim } => {
                    let Some((expected, close, _)) = closes.0.pop() else {
                        return Err(ProduceError::Server(ServerError::UnbalancedGroup { at }));
                    };
                    if delim != expected {
                        return Err(ProduceError::Server(ServerError::UnbalancedGroup { at }));
                    }
                    tokens.close(delim, ctx).map_err(ProduceError::Stream)?;
                    origins.push(origin(close)?);
                }
                Tok::Ident { sym, raw, span } => {
                    let kind = TokenKind::Ident { raw: if raw { Raw::Yes } else { Raw::No }, spacing: Spacing::Alone };
                    tokens.push(kind, self.sym_text(sym), ctx).map_err(ProduceError::Stream)?;
                    origins.push(origin(span)?);
                }
                Tok::Punct { ch, joint, span } => {
                    let spacing = if joint { Spacing::Joint } else { Spacing::Alone };
                    tokens.punct(char::from(ch), spacing, ctx).map_err(ProduceError::Stream)?;
                    origins.push(origin(span)?);
                }
                Tok::Literal { kind, sym, suffix, span } => {
                    let mut body = self.sym_text(sym);
                    if matches!(kind, LitKind::Integer | LitKind::Float) {
                        if let Some(rest) = body.strip_prefix('-') {
                            if tokens.tokens().len() >= self.limits.tokens - (toks.len() - at) {
                                return Err(ProduceError::Server(ServerError::Limit(ProcLimit::Output)));
                            }
                            tokens.punct('-', Spacing::Alone, ctx).map_err(ProduceError::Stream)?;
                            origins.push(origin(span)?);
                            body = rest;
                        }
                    }
                    let suffix = suffix.map_or("", |it| self.sym_text(it));
                    let text = with alloc = alloc {
                        let mut text = guard(CapString::with_capacity(body.len() + suffix.len()), alloc);
                        text.0.push_str(body);
                        text.0.push_str(suffix);
                        text
                    };
                    tokens.literal(kind, text.0.as_str(), output_offset(suffix.len()).map_err(ProduceError::Server)?, ctx).map_err(ProduceError::Stream)?;
                    origins.push(origin(span)?);
                }
            }
        }
        if let Some((_, _, at)) = closes.0.pop() {
            return Err(ProduceError::Server(ServerError::UnbalancedGroup { at }));
        }
        for diag in self.diags.iter() {
            let (at, len) = diag.message;
            let message = Text { at: output_offset(text.len()).map_err(ProduceError::Server)?, len };
            let bytes = self.diag_text.get(crate::wide(at)..).and_then(|rest| rest.get(..crate::wide(len)))
                .ok_or(ProduceError::Server(ServerError::Malformed { method: Some(Method::EmitDiagnostic), what: Malformed::Short("diagnostic text") }))?;
            text.extend_from_slice(bytes);
            let at = diag.span.map(&origin).transpose()?;
            diagnostics.push(ProcDiagnostic::Emitted { level: diag.level, message, at });
        }
        if let Some(panicked) = panicked {
            if panicked.len() > self.limits.text - text.len() {
                return Err(ProduceError::Server(ServerError::Limit(ProcLimit::Output)));
            }
            let message = Text { at: output_offset(text.len()).map_err(ProduceError::Server)?, len: output_offset(panicked.len()).map_err(ProduceError::Server)? };
            text.extend_from_slice(panicked.as_bytes());
            diagnostics.push(ProcDiagnostic::Panicked { message });
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use crate::TestValue as _;
    use blaze_expand::{lex, CallPath, Edition, LitKind, ProcCall, ProcKind, Reads, TokenKind};
    use blaze_own::Alloc;

    use super::{GuardedVec, Server, ServerLimits, SpanId, Tok};

    fn start_server(src: &str, kind: ProcKind) -> (Server, Alloc<'static>) {
        let alloc = Alloc::global();
        let input = lex(src, Edition::E2021, alloc).required("the test input lexes");
        let call = ProcCall { kind, input: &input, attr_args: None, file: Ok("src/lib.rs"), call_path: CallPath::Written };
        let mut run_input = GuardedVec::new_in(Alloc::global());
        let server = Server::new(Edition::E2021, ServerLimits::STANDARD, &call, alloc, &mut run_input).required("the server starts");
        (server, alloc)
    }

    #[test]
    fn imported_names_and_suffixes_compose_but_literal_bodies_do_not() {
        use crate::protocol::Method;
        use crate::wire::{Reader, Writer};

        let (mut server, _) = start_server("r#cafe\u{301} \"e\u{301}\"e\u{301}", ProcKind::FnLike);
        let input = server.get(Method::TsClone, 1).required("input stream");
        let Tok::Ident { sym, raw: true, span: ident } = input[0] else { panic!("expected raw name") };
        assert_eq!(server.sym_text(sym), "café");
        let Tok::Literal { sym, suffix: Some(suffix), span: literal, .. } = input[1] else { panic!("expected suffix") };
        assert_eq!(server.sym_text(sym), "e\u{301}");
        assert_eq!(server.sym_text(suffix), "é");
        for (span, expected) in [(ident, "r#cafe\u{301}"), (literal, "\"e\u{301}\"e\u{301}")] {
            let mut request = GuardedVec::from_slice_in(&[Method::SpanSourceText.tag()], Alloc::global());
            Writer { out: &mut request }.handle(span);
            let mut reply = GuardedVec::new_in(Alloc::global());
            server.dispatch(&request, &mut reply).required("valid bridge request");
            let mut r = Reader::new(&reply);
            assert_eq!(r.u8().required("reply byte"), 0);
            assert!(r.some().required("option tag"));
            assert_eq!(r.str().required("reply string"), expected);
        }
        let mut request = GuardedVec::from_slice_in(&[Method::LiteralFromStr.tag()], Alloc::global());
        Writer { out: &mut request }.str("\"e\u{301}\"e\u{301}");
        let mut reply = GuardedVec::new_in(Alloc::global());
        server.dispatch(&request, &mut reply).required("valid bridge request");
        let mut r = Reader::new(&reply);
        assert_eq!(r.u8().required("reply byte"), 0);
        assert_eq!(r.u8().required("reply byte"), 0);
        assert_eq!(super::lit_read(&mut r).required("literal kind"), LitKind::Str);
        assert_eq!(r.str().required("reply string"), "e\u{301}");
        assert!(r.some().required("option tag"));
        assert_eq!(r.str().required("reply string"), "é");
    }

    #[test]
    fn bridge_normalizes_new_identifiers_to_nfc() {
        use crate::protocol::Method;
        use crate::wire::{Reader, Writer};

        let (mut server, _) = start_server("", ProcKind::FnLike);
        for (src, expected) in [("cafe\u{301}", "café"), ("각", "각"), ("a\u{305}\u{301}", "a\u{305}\u{301}")] {
            let mut request = GuardedVec::from_slice_in(&[Method::SymbolNormalizeAndValidateIdent.tag()], Alloc::global());
            Writer { out: &mut request }.str(src);
            let mut reply = GuardedVec::new_in(Alloc::global());
            server.dispatch(&request, &mut reply).required("valid bridge request");
            let mut r = Reader::new(&reply);
            assert_eq!(r.u8().required("reply byte"), 0);
            assert_eq!(r.u8().required("reply byte"), 0);
            assert_eq!(r.str().required("reply string"), expected);
            assert!(r.is_empty());
        }
        for invalid in ["", "\u{301}e", "a b", "r#é", "x🦀"] {
            let mut request = GuardedVec::from_slice_in(&[Method::SymbolNormalizeAndValidateIdent.tag()], Alloc::global());
            Writer { out: &mut request }.str(invalid);
            let mut reply = GuardedVec::new_in(Alloc::global());
            server.dispatch(&request, &mut reply).required("valid bridge request");
            assert_eq!(reply.as_slice(), &[0, 1]);
        }
    }

    #[test]
    fn bridge_refuses_forced_keywords_instead_of_erasing_the_prefix() {
        use crate::protocol::Method;
        use crate::wire::{Malformed, Writer};

        let (mut server, _) = start_server("", ProcKind::FnLike);
        let mut request = GuardedVec::from_slice_in(&[Method::TsFromTokenTree.tag()], Alloc::global());
        let mut w = Writer { out: &mut request };
        w.u8(2);
        w.str("gen");
        w.u8(2);
        w.handle(super::CALL_SITE);
        assert!(matches!(
            server.dispatch(&request, &mut GuardedVec::new_in(Alloc::global())),
            Err(super::ServerError::Malformed { method: Some(Method::TsFromTokenTree), what: Malformed::Tag(_, 2) })
        ));
        for tag in [0, 1] {
            let mut request = GuardedVec::from_slice_in(&[Method::TsFromTokenTree.tag()], Alloc::global());
            let mut w = Writer { out: &mut request };
            w.u8(2);
            w.str("k#gen");
            w.u8(tag);
            w.handle(super::CALL_SITE);
            assert!(matches!(
                server.dispatch(&request, &mut GuardedVec::new_in(Alloc::global())),
                Err(super::ServerError::Malformed { what: Malformed::ForcedKeyword, .. })
            ));
        }
    }

    #[test]
    fn literal_parse_requires_the_whole_spelling() {
        let (mut server, _) = start_server("", ProcKind::FnLike);
        for src in [" 1", "1 ", "1/**/", "- 1", "-/* gap */1", "#!bin\n1"] {
            assert!(server.literal_from_str(src).required("bridge succeeds").is_none(), "{src}");
        }
        for src in ["-1i32", "1.0f64", "\"a\r\nb\"", "r#\"/* x */\"#"] {
            assert!(server.literal_from_str(src).required("bridge succeeds").is_some(), "{src}");
        }
    }

    #[test]
    fn exhausted_token_span_symbol_and_handle_tables_refuse_growth() {
        use super::{ProcLimit, ServerError};
        use crate::protocol::Method;

        let (mut server, alloc) = start_server("x", ProcKind::FnLike);
        let limit = ServerError::Limit(ProcLimit::Output);
        server.limits.spans = server.spans.len();
        let span = *server.spans.first().required("site span");
        assert_eq!(server.span(span), Err(limit));
        server.limits.text = server.text.len();
        assert!(matches!(server.sym("y"), Err(e) if e == limit));
        server.limits.tokens = server.tokens;
        assert_eq!(server.hold(server.input.clone()), Err(limit));
        server.limits.handles = server.streams.len();
        let taken = server.take(Method::TsDrop, 1).required("input handle");
        assert_eq!(server.tokens, 0);
        assert_eq!(server.hold(taken), Err(limit));
        assert_eq!(server.hold(GuardedVec::new_in(alloc)), Err(limit));
    }

    #[test]
    fn rpc_bounds_include_bytes_already_written() {
        use crate::confined_worker::MAX_PAYLOAD_BYTES;
        let limit = Err(super::ServerError::Limit(super::ProcLimit::Output));
        assert_eq!(super::check_rpc(9, MAX_PAYLOAD_BYTES - 9), Ok(()));
        assert_eq!(super::check_rpc(9, MAX_PAYLOAD_BYTES - 8), limit);
        assert_eq!(super::check_rpc(9, usize::MAX), limit);
    }

    #[test]
    fn source_and_rpc_wrapping_share_the_group_limit() {
        use super::{Delim, MAX_GROUP_DEPTH, ProcLimit, ServerError};
        use crate::protocol::Method;
        use crate::wire::Writer;

        let src = format!("{}x{}", "(".repeat(MAX_GROUP_DEPTH), ")".repeat(MAX_GROUP_DEPTH));
        let (mut server, alloc) = start_server(&src, ProcKind::FnLike);
        assert!(matches!(server.from_str(&format!("({src})")), Err(ServerError::Limit(ProcLimit::Output))));
        let mut request = GuardedVec::new_in(alloc);
        let mut w = Writer { out: &mut request };
        w.u8(Method::TsFromTokenTree.tag());
        w.u8(0);
        w.u8(crate::record::delim_byte(Delim::Paren));
        w.some(true);
        w.handle(1);
        for _ in 0..3 {
            w.handle(super::CALL_SITE);
        }
        assert_eq!(server.dispatch(&request, &mut GuardedVec::new_in(alloc)), Err(ServerError::Limit(ProcLimit::Output)));
    }

    #[test]
    fn failed_hold_keeps_the_token_count_and_expand_checks_its_borrow() {
        use crate::protocol::Method;
        let (mut server, _) = start_server("x", ProcKind::FnLike);
        server.limits.tokens = 1;
        let copy = server.input.clone();
        assert!(server.hold(copy).is_err());
        assert_eq!(server.tokens, 1);
        let mut request = GuardedVec::from_slice_in(&[Method::TsExpandExpr.tag()], Alloc::global());
        crate::wire::Writer { out: &mut request }.handle(2);
        assert!(matches!(server.dispatch(&request, &mut GuardedVec::new_in(Alloc::global())), Err(super::ServerError::NoSuchStream { handle: 2, .. })));
    }

    #[test]
    fn source_tokens_preserves_module_names_and_quoted_paths() {
        let src = r##"/* mod fake; */ #[path = r#"foo/[mod x;]/file.rs"#] mod r#type;"##;
        let tokens: Vec<_> = super::source_tokens(src).collect();
        assert_eq!(tokens, ["#", "[", "path", "=", r##"r#"foo/[mod x;]/file.rs"#"##, "]", "mod", "r#type", ";"]);
    }

    #[test]
    fn balance_respects_shebangs_and_edition_specific_prefixes() {
        let balanced_source = |text: &str, edition| super::balanced_source(text, edition, Alloc::global()).required("shallow source");

        assert!(balanced_source("#!/bin/tool (\nfn f() {}", Edition::E2021));
        assert!(!balanced_source("#! [cfg(]", Edition::E2021));
        assert!(!balanced_source("#!/bin/tool\n(", Edition::E2021));
        assert!(balanced_source(r#"re"(""#, Edition::E2021));
        assert!(balanced_source(r#"re"\"(""#, Edition::E2021));
        assert!(balanced_source(r#"cr"\"(""#, Edition::E2018));
        assert!(!balanced_source(r#"cr"\"(""#, Edition::E2021));

        let (mut server, _) = start_server("", ProcKind::FnLike);
        assert!(server.from_str("#!/bin/tool (\nfn f() {}").required("bridge succeeds").is_some());
        // Expansion lexing refuses Blaze regex literals even when delimiters balance.
        assert!(server.from_str(r#"re"(""#).required("bridge succeeds").is_none());
    }

    #[test]
    fn from_str_refuses_delimiters_that_expansion_lexing_would_repair() {
        let (mut server, _) = start_server("", ProcKind::FnLike);
        for src in ["(1", ")", "([)", "(]", "{ [ } ]", "{ /* } */", r##"r#"{ "#]"##] {
            assert!(server.from_str(src).required("bridge succeeds").is_none(), "{src}");
        }
        for src in [
            r##"("(", r#"["#, '(', /* /* ( */ */ 1)"##,
            r###"[br##"("] "##, cr#"}"#, b')', '\'', '\u{28}']"###,
            r#"{"\"}", b"\"", c"["}"#,
            "fn f<'a>(x: &'a str) { // ]\n 'outer: loop { break 'outer; } }",
            "({[]})",
        ] {
            assert!(server.from_str(src).required("bridge succeeds").is_some(), "{src}");
        }
    }

    #[test]
    fn import_pairs_every_nested_group_with_its_own_endpoints() {
        use super::{Place, Side, Source};

        let depth = 2000u32;
        let src = format!("{}x{}", "(".repeat(crate::wide(depth)), ")".repeat(crate::wide(depth)));
        let (server, _) = start_server(&src, ProcKind::FnLike);
        let place = |id: SpanId| server.spans[crate::wide(id) - 1].place;
        for lo in 0..depth {
            let hi = 2 * depth - lo;
            let Tok::Open { open, close, entire, .. } = server.input[crate::wide(lo)] else {
                panic!("missing opener at {lo}");
            };
            assert_eq!(place(open), Place::token(Source::Input, lo));
            assert_eq!(place(close), Place::token(Source::Input, hi));
            assert_eq!(place(entire), Place { source: Source::Input, start: (lo, Side::Before), end: (hi, Side::After) });
        }
    }

    #[test]
    fn span_endpoints_are_empty_and_join_without_losing_hygiene() {
        use crate::protocol::Method;
        use crate::wire::{Reader, Writer};

        fn ask(server: &mut Server, method: Method, spans: &[SpanId]) -> GuardedVec<'static, u8> {
            let mut request = GuardedVec::from_slice_in(&[method.tag()], Alloc::global());
            for &span in spans {
                Writer { out: &mut request }.handle(span);
            }
            let mut reply = GuardedVec::new_in(Alloc::global());
            server.dispatch(&request, &mut reply).required("valid span request");
            assert_eq!(reply[0], 0);
            reply
        }
        fn handle(server: &mut Server, method: Method, spans: &[SpanId]) -> SpanId {
            let reply = ask(server, method, spans);
            let mut r = Reader::new(&reply[1..]);
            if method == Method::SpanJoin {
                assert!(r.some().required("option tag"));
            }
            r.handle().required("reply handle")
        }
        fn source_text(server: &mut Server, span: SpanId) -> String {
            let reply = ask(server, Method::SpanSourceText, &[span]);
            let mut r = Reader::new(&reply[1..]);
            assert!(r.some().required("option tag"));
            r.str().required("reply string").to_owned()
        }

        let (mut server, _) = start_server("(α)", ProcKind::FnLike);
        let Tok::Open { open, close, entire, .. } = server.input[0] else { panic!("expected group") };
        let resolved = handle(&mut server, Method::SpanResolvedAt, &[entire, super::MIXED_SITE]);
        let start = handle(&mut server, Method::SpanStart, &[resolved]);
        let end = handle(&mut server, Method::SpanEnd, &[resolved]);
        for endpoint in [start, end] {
            assert_eq!(source_text(&mut server, endpoint), "");
            assert_eq!(handle(&mut server, Method::SpanStart, &[endpoint]), endpoint);
            assert_eq!(handle(&mut server, Method::SpanEnd, &[endpoint]), endpoint);
            let reply = ask(&mut server, Method::SpanFile, &[endpoint]);
            assert_eq!(Reader::new(&reply[1..]).str().required("reply string"), "src/lib.rs");
        }
        let joined = handle(&mut server, Method::SpanJoin, &[end, start]);
        assert_eq!(server.spans[crate::wide(joined) - 1], server.spans[crate::wide(resolved) - 1]);
        assert_eq!(source_text(&mut server, joined), "(α)");
        let left = handle(&mut server, Method::SpanEnd, &[open]);
        let right = handle(&mut server, Method::SpanStart, &[close]);
        let inner = handle(&mut server, Method::SpanJoin, &[left, right]);
        assert_eq!(source_text(&mut server, inner), "α");
    }

    fn produce_literal(kind: LitKind, text: &str) -> blaze_expand::TokenStream<'static> {
        let (mut server, alloc) = start_server("input", ProcKind::FnLike);
        let sym = server.sym(text).required("the literal text fits");
        let span = SpanId::try_from(server.spans.len()).required("span count fits a handle");
        let stream = GuardedVec::from_slice_in(&[Tok::Literal { kind, sym, suffix: None, span }], alloc);
        let handle = server.hold(stream).required("the output stream is held");
        server.produce(Some(handle), None, Reads::new_in(alloc), alloc).required("the output is produced").tokens
    }

    /// What `span_file` of the span `pick` chooses answers, for the input `input` of a call in
    /// `file` (its path written there): the string, or why it was refused; and whether the
    /// server then records the call's file as a read.
    fn span_file(
        input: &blaze_expand::TokenStream<'_>,
        file: Result<&str, blaze_expand::HostError>,
        method: crate::protocol::Method,
        pick: impl Fn(&Server) -> SpanId,
    ) -> (Result<String, super::ServerError>, bool) {
        span_file_of(ProcKind::FnLike, CallPath::Written, input, file, method, pick)
    }

    /// [`span_file`] of a call of `kind` whose path is `call_path`.
    fn span_file_of(
        kind: ProcKind,
        call_path: CallPath,
        input: &blaze_expand::TokenStream<'_>,
        file: Result<&str, blaze_expand::HostError>,
        method: crate::protocol::Method,
        pick: impl Fn(&Server) -> SpanId,
    ) -> (Result<String, super::ServerError>, bool) {
        let call = ProcCall { kind, input, attr_args: None, file, call_path };
        let mut run_input = GuardedVec::new_in(Alloc::global());
        let mut server = Server::new(Edition::E2021, ServerLimits::STANDARD, &call, Alloc::global(), &mut run_input).required("the server starts");
        let mut request = GuardedVec::from_slice_in(&[method.tag()], Alloc::global());
        crate::wire::Writer { out: &mut request }.handle(pick(&server));
        let mut reply = GuardedVec::new_in(Alloc::global());
        let answered = server.dispatch(&request, &mut reply).map(|()| {
            let mut r = crate::wire::Reader::new(&reply);
            assert_eq!(r.u8().required("the reply's tag"), 0, "an `Ok` reply");
            r.str().required("a string").to_owned()
        });
        (answered, server.asked_file)
    }

    fn span_of(server: &Server, at: usize) -> SpanId {
        match server.input[at] {
            Tok::Ident { span, .. } | Tok::Punct { span, .. } | Tok::Literal { span, .. } => span,
            Tok::Open { open, .. } => open,
            Tok::Close { .. } => panic!("a close has no span of its own"),
        }
    }

    /// turso_macros' `get_caller_file` (macros/src/lib.rs:1690) asks
    /// `first_token.span().start().file()` of its input: 25 of turso's errors (c1647
    /// check.out) were its refusal. A token written in the call's file answers the call's
    /// file as the host shows it, and the run records it as a read. The twin: a host that does
    /// not answer the file refuses it, naming why, and records nothing. The controls:
    /// `def_site`, a token an expansion made, and `line` stay refused.
    #[test]
    fn span_file_answers_the_calls_file_for_a_token_written_in_it() {
        use crate::protocol::Method;
        use blaze_expand::{Ctx, CtxNode, DefSite, HostAsk, HostError, HostWhy, Mark, MarkOf, Transparency};

        let mut input = lex("x > 0", Edition::E2021, Alloc::global()).required("the input lexes");
        let site = DefSite { krate: crate::hook::crate_key("m"), module: None };
        let mark = Mark { of: MarkOf::This, transparency: Transparency::SemiOpaque, edition: Edition::E2021, site, local_inner: false };
        let made = input.context(CtxNode { parent: Ctx::root(Edition::E2021), mark }).required("a context");
        input.ident("y", made).required("a made token");
        let file = Ok("crates/core/src/lib.rs");

        let first = span_file(&input, file, Method::SpanFile, |s| span_of(s, 0));
        assert_eq!(first, (Ok("crates/core/src/lib.rs".to_owned()), true), "the real case: the call's file, recorded");
        // Any token written in the item answers the same even at an empty endpoint.
        let punct = span_file(&input, file, Method::SpanFile, |s| span_of(s, 1));
        assert_eq!(punct, (Ok("crates/core/src/lib.rs".to_owned()), true));

        let refused = HostError { ask: HostAsk::Place, why: HostWhy::Refused };
        let twin = span_file(&input, Err(refused), Method::SpanFile, |s| span_of(s, 0));
        assert_eq!(twin, (Err(super::ServerError::FileUnknown { why: refused }), false), "no file known: refused, no read");

        let def = span_file(&input, file, Method::SpanFile, |_| super::DEF_SITE);
        assert_eq!(def, (Err(super::ServerError::FileOfDefSite), false));
        let made = span_file(&input, file, Method::SpanFile, |s| span_of(s, 3));
        assert_eq!(made, (Err(super::ServerError::FileOfMadeToken), false));
        let line = span_file(&input, file, Method::SpanLine, |s| span_of(s, 0));
        assert_eq!(line, (Err(super::ServerError::Position { method: Method::SpanLine }), false), "`line` stays refused (rule 71)");
    }

    /// harness-native-flecs-derive asks `Span::call_site().file()` (lib.rs:148): 299 errors of
    /// a whole-workspace `blaze check` were its refusal. A derive written in its file answers
    /// the call's file as the host shows it (workspace-relative, never the machine's folder),
    /// and the run records it as a read, as a written token's file is (host.rs `CALL_FILE`):
    /// so the same item text in two files is answered, and kept (table.rs `list_holds`), apart.
    /// `mixed_site` is the same place. The twins: a call whose path an expansion made refuses
    /// both, naming why, and records nothing; `def_site` stays refused; a host that answers no
    /// file refuses `call_site` as it refuses a token's. Removing the `Source::CallSite` arm of
    /// `file_of` (back to refusing every site) fails the first four asserts; answering
    /// `CallPath::Made` as `Written` fails the made-call twin.
    #[test]
    fn span_file_answers_the_calls_file_for_call_site_and_mixed_site_of_a_written_call() {
        use crate::protocol::Method;
        use blaze_expand::{HostAsk, HostError, HostWhy};

        let item = lex("struct Position { x: f32 }", Edition::E2021, Alloc::global()).required("the item lexes");
        let ask = |call_path, file, site| span_file_of(ProcKind::Derive, call_path, &item, file, Method::SpanFile, move |_| site);
        let (a, b): (Result<&str, HostError>, Result<&str, HostError>) = (Ok("crates/harness/a/src/lib.rs"), Ok("crates/harness/b/src/lib.rs"));

        assert_eq!(ask(CallPath::Written, a, super::CALL_SITE), (Ok("crates/harness/a/src/lib.rs".to_owned()), true), "the real case");
        assert_eq!(ask(CallPath::Written, b, super::CALL_SITE), (Ok("crates/harness/b/src/lib.rs".to_owned()), true), "the same item in another file");
        assert_eq!(ask(CallPath::Written, a, super::MIXED_SITE), (Ok("crates/harness/a/src/lib.rs".to_owned()), true), "`mixed_site`: the call site's place");
        assert_eq!(ask(CallPath::Written, b, super::MIXED_SITE), (Ok("crates/harness/b/src/lib.rs".to_owned()), true));

        assert_eq!(ask(CallPath::Made, a, super::CALL_SITE), (Err(super::ServerError::FileOfMadeCall), false), "a made call's site");
        assert_eq!(ask(CallPath::Made, a, super::MIXED_SITE), (Err(super::ServerError::FileOfMadeCall), false));
        assert_eq!(ask(CallPath::Written, a, super::DEF_SITE), (Err(super::ServerError::FileOfDefSite), false), "`def_site` stays refused");
        let refused = HostError { ask: HostAsk::Place, why: HostWhy::Refused };
        assert_eq!(ask(CallPath::Written, Err(refused), super::CALL_SITE), (Err(super::ServerError::FileUnknown { why: refused }), false));
        // `line` of the call site stays refused: a file-absolute position (rule 71).
        let line = span_file_of(ProcKind::Derive, CallPath::Written, &item, a, Method::SpanLine, |_| super::CALL_SITE);
        assert_eq!(line, (Err(super::ServerError::Position { method: Method::SpanLine }), false));
    }

    #[test]
    fn a_literal_payload_keeps_a_leading_minus_inside_strings_but_splits_numeric_minus() {
        let string = produce_literal(LitKind::Str, "-output");
        assert!(matches!(string.tokens()[0].kind, TokenKind::Literal { kind: LitKind::Str, suffix_len: 0, .. }));
        assert_eq!(string.text_at(0), "-output");

        let integer = produce_literal(LitKind::Integer, "-1");
        assert_eq!(integer.tokens().len(), 2);
        assert!(matches!(integer.tokens()[0].kind, TokenKind::Punct { char: '-', .. }));
        assert!(matches!(integer.tokens()[1].kind, TokenKind::Literal { kind: LitKind::Integer, .. }));
        assert_eq!(integer.text_at(1), "1");
    }

    #[test]
    fn doc_comments_import_as_cooked_str_while_explicit_raw_doc_stays_raw() {
        let src = "/// hello \"world\"\n/// it's a \\n backslash\n/** multi\nline */\n#[doc = r\" explicit raw\"]\nstruct S;";
        let (server, alloc) = start_server(src, ProcKind::Derive);

        // Collect (LitKind, body) for every literal imported into the proc-macro server stream.
        let mut lits = super::guard(super::CapVec::new(), alloc);
        with alloc = alloc {
            for tok in &server.input {
                if let Tok::Literal { kind, sym, suffix, .. } = *tok {
                    assert!(suffix.is_none());
                    lits.0.push((kind, server.sym_text(sym)));
                }
            }
        }
        assert_eq!(
            lits.0.as_slice(),
            &[
                (LitKind::Str, " hello \\\"world\\\""),
                (LitKind::Str, " it\\'s a \\\\n backslash"),
                (LitKind::Str, " multi\\nline "),
                (LitKind::StrRaw(0), " explicit raw"),
            ],
            "doc comments must arrive at proc macros as cooked Str (escape_debug), while explicit #[doc = r\"...\"] stays StrRaw"
        );
    }
}

/// Why the output could not be made blaze tokens.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProduceError {
    Server(ServerError),
    Stream(blaze_expand::StreamError),
}

/// The index of the `Close` matching the `Open` at `open`.
fn close_index(toks: &[Tok], open: usize) -> Result<usize, ServerError> {
    let mut depth = 0usize;
    for (i, tok) in toks.iter().enumerate().skip(open) {
        match tok {
            Tok::Open { .. } => depth += 1,
            Tok::Close { .. } => {
                depth -= 1;
                if depth == 0 {
                    return Ok(i);
                }
            }
            Tok::Ident { .. } | Tok::Punct { .. } | Tok::Literal { .. } => {}
        }
    }
    Err(ServerError::UnbalancedGroup { at: open })
}
