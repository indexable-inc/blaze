//! Local transcript discovery: the types a conversation is described by, and a thin driver over std's file system
//! around the pure record parser ([`parser`]).
//!
//! Driver over std's file system. std stays in the functions below because the harness has no bstd `main` yet (no
//! `Cx`, no `Fs` grant): each `std::fs` call is one bstd capability call once it does (the crate's report lists them).
//! Every decision (what a record means, what a conversation is called, what is too large) is the parser's or a
//! constant here; the driver only lists, stats and reads. Paths are UTF-8 text: the index keys sources by their path's
//! text, so a name that is not UTF-8 is refused where it is met, naming it.
use core::alloc::Allocator;

use blaze_data::{Cursor, FromValue, Map, ShapeError, ToValue, Value};
use blaze_own::{AllocFailure, Erased, String};
use blaze_sys::Errno;
use blaze_text::{Put, PutDisplay, Show, Writes};
use bstd::safety::key_runs;
use harness_proto::OwnedVec;
use harness_proto::event::Event;

use crate::Scratch;
use crate::metadata::MetadataError;

/// Which agent wrote a transcript, and so which record format it is in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Provider {
    /// Claude Code's JSONL under `<claude>/projects`.
    Claude,
    /// Codex's rollout JSONL under `<codex>/sessions` and `<codex>/archived_sessions`.
    Codex,
    /// Harness's own `harness-chat/1` CBOR log, `<harness>/objects/s<N>/chat`.
    Harness,
}

impl Provider {
    /// Its name: a session key's prefix and the index's `source_agent` column.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Provider::Claude => "claude",
            Provider::Codex => "codex",
            Provider::Harness => "harness",
        }
    }
}

/// Search metadata, not an invitation to resume the external agent.
///
/// On the wire (the index's `session` column, deterministic CBOR) it is a map with one key per field named as the
/// field, `harness_id` null when there is none: the shape serde's derive wrote before, which existing indexes hold.
pub struct Session<A: Allocator> {
    pub key: String<A>,
    pub agent: String<A>,
    pub chat_id: String<A>,
    pub title: String<A>,
    pub cwd: String<A>,
    pub model: String<A>,
    pub effort: String<A>,
    pub updated_ms: u64,
    /// The transcript's path, UTF-8.
    pub path: String<A>,
    pub harness_id: Option<u64>,
}

impl<A: Allocator> Session<A> {
    /// A copy in `alloc`.
    ///
    /// # Errors
    /// The allocator's refusal.
    pub fn try_copy_in<B: Allocator + Copy>(&self, alloc: B) -> Result<Session<B>, AllocFailure> {
        Ok(Session {
            key: self.key.try_clone_in(alloc)?,
            agent: self.agent.try_clone_in(alloc)?,
            chat_id: self.chat_id.try_clone_in(alloc)?,
            title: self.title.try_clone_in(alloc)?,
            cwd: self.cwd.try_clone_in(alloc)?,
            model: self.model.try_clone_in(alloc)?,
            effort: self.effort.try_clone_in(alloc)?,
            updated_ms: self.updated_ms,
            path: self.path.try_clone_in(alloc)?,
            harness_id: self.harness_id,
        })
    }
}

/// Field by field, whatever the allocators (a derive would ask `A: PartialEq`).
impl<A: Allocator, B: Allocator> PartialEq<Session<B>> for Session<A> {
    fn eq(&self, o: &Session<B>) -> bool {
        self.key == o.key
            && self.agent == o.agent
            && self.chat_id == o.chat_id
            && self.title == o.title
            && self.cwd == o.cwd
            && self.model == o.model
            && self.effort == o.effort
            && self.updated_ms == o.updated_ms
            && self.path == o.path
            && self.harness_id == o.harness_id
    }
}

impl<A: Allocator, B: Allocator + Copy> ToValue<B> for Session<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut map = Map::with_capacity_in(10, alloc);
        let mut entry = |key: &str, value: Value<B>| _ = map.insert(String::from_str_in(key, alloc), value);
        entry("key", self.key.to_value(alloc));
        entry("agent", self.agent.to_value(alloc));
        entry("chat_id", self.chat_id.to_value(alloc));
        entry("title", self.title.to_value(alloc));
        entry("cwd", self.cwd.to_value(alloc));
        entry("model", self.model.to_value(alloc));
        entry("effort", self.effort.to_value(alloc));
        entry("updated_ms", self.updated_ms.to_value(alloc));
        entry("path", self.path.to_value(alloc));
        // Always written, null for none: serde wrote an `Option` without `skip_serializing_if` so.
        entry("harness_id", self.harness_id.to_value(alloc));
        Value::Map(map)
    }
}

/// Keys this reader does not know are skipped, as serde's derive skipped them; a missing or null `harness_id` is none.
impl<A: Allocator + Clone> FromValue<A> for Session<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let (session, _skipped) = c.fields_allowing_extra(|f| {
            Ok::<_, ShapeError<A>>(Session {
                key: f.take("key")?,
                agent: f.take("agent")?,
                chat_id: f.take("chat_id")?,
                title: f.take("title")?,
                cwd: f.take("cwd")?,
                model: f.take("model")?,
                effort: f.take("effort")?,
                updated_ms: f.take("updated_ms")?,
                path: f.take("path")?,
                harness_id: f.take_opt("harness_id")?,
            })
        })?;
        Ok(session)
    }
}

/// One transcript file as discovery found it.
pub struct Source<A: Allocator> {
    /// UTF-8.
    pub path: String<A>,
    pub provider: Provider,
    pub modified_ms: u64,
    pub len: u64,
    pub harness_id: Option<u64>,
}

/// A transcript read: its session, its events, and the text search indexes.
pub struct Parsed<A: Allocator> {
    pub session: Session<A>,
    pub events: OwnedVec<Event<A>, A>,
    pub text: String<A>,
}

/// Where each provider keeps its state, as text.
pub struct Roots<A: Allocator> {
    /// Claude's config directory (contains `projects`).
    pub claude: String<A>,
    /// Codex's home (contains `sessions` and `archived_sessions`).
    pub codex: String<A>,
    pub harness: String<A>,
}

/// The environment's values [`Roots::new`] reads, handed in by the program's `main` (its `Env` grant): nothing here
/// reads the environment.
#[derive(Clone, Copy)]
pub struct RootVars<'v> {
    /// `$HOME`.
    pub home: Option<&'v str>,
    /// `$CLAUDE_CONFIG_DIR`, else `$HOME/.claude`.
    pub claude_config_dir: Option<&'v str>,
    /// `$CODEX_HOME`, else `$HOME/.codex`.
    pub codex_home: Option<&'v str>,
    /// `$HARNESS_HOME`, else `$HOME/.harness`.
    pub harness_home: Option<&'v str>,
}

/// Why [`Roots::new`] has no places.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RootsError {
    /// `$HOME` is not set, and a provider's own variable does not name its place.
    NoHome,
}

impl Show for RootsError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            RootsError::NoHome => _ = out.str("chat library: HOME is not set"),
        }
    }
}

impl<A: Allocator + Copy> Roots<A> {
    /// Each provider's place: its own variable, else its directory under `$HOME`.
    ///
    /// # Errors
    /// [`RootsError::NoHome`] when `$HOME` is not set (as before, whether or not every provider's own variable is).
    pub fn new(vars: RootVars<'_>, alloc: A) -> Result<Roots<A>, RootsError> {
        let home = vars.home.ok_or(RootsError::NoHome)?;
        let place = |own: Option<&str>, under: &str| match own {
            Some(own) => String::from_str_in(own, alloc),
            None => join_in(home, under, alloc),
        };
        Ok(Roots {
            claude: place(vars.claude_config_dir, ".claude"),
            codex: place(vars.codex_home, ".codex"),
            harness: place(vars.harness_home, ".harness"),
        })
    }

    /// A copy in its own allocator.
    #[must_use]
    pub fn copy(&self) -> Roots<A> {
        let alloc = *self.claude.allocator();
        Roots {
            claude: String::from_str_in(&self.claude, alloc),
            codex: String::from_str_in(&self.codex, alloc),
            harness: String::from_str_in(&self.harness, alloc),
        }
    }
}

pub(crate) const MAX_SOURCE: u64 = 4 << 30;
pub(crate) const MAX_RECORD: u64 = 64 << 20;
pub(crate) const MAX_SNAPSHOT: u64 = 512 << 20;
const MAX_FILES: usize = 100_000;
const MAX_DEPTH: usize = 16;
pub(crate) use harness_proto::log::MAGIC;

/// `base/rest` in `alloc` (no second `/` when `base` ends with one).
pub(crate) fn join_in<A: Allocator>(base: &str, rest: &str, alloc: A) -> String<A> {
    let mut out = String::with_capacity_in(base.len().saturating_add(1).saturating_add(rest.len()).min(4096), alloc);
    out.push_str(base);
    if !base.ends_with('/') {
        out.push('/');
    }
    out.push_str(rest);
    out
}

/// The last part of `path`.
pub(crate) fn file_name(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

/// The path above `path`'s last part: `/` for a part at the root, None for a lone part.
pub(crate) fn parent(path: &str) -> Option<&str> {
    match path.trim_end_matches('/').rfind('/') {
        Some(0) => Some("/"),
        Some(i) => path.get(..i),
        None => None,
    }
}

/// The last part without its extension, as `Path::file_stem` reads one (a leading dot is no extension).
pub(crate) fn file_stem(path: &str) -> &str {
    let name = file_name(path);
    match name.rfind('.') {
        None | Some(0) => name,
        Some(i) => name.get(..i).unwrap_or(name),
    }
}

/// What the OS said about a file call: its error number, or that std gave none (std's own `Unsupported` and the like).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Os {
    Errno(Errno),
    /// std reported an error with no OS number.
    Unnumbered,
}

impl Os {
    pub(crate) fn of(e: &std::io::Error) -> Os {
        match e.raw_os_error().and_then(|n| u16::try_from(n).ok()) {
            Some(n) => Os::Errno(Errno::from_raw(n)),
            None => Os::Unnumbered,
        }
    }

    pub(crate) fn not_found(self) -> bool {
        self == Os::Errno(Errno::from_raw(ENOENT))
    }
}

/// `ENOENT`, the same number on macOS and Linux.
const ENOENT: u16 = 2;

impl Show for Os {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Os::Errno(Errno::Unlisted(n)) => _ = out.str("os error ").int(n),
            Os::Errno(e) => _ = out.str(e.what()).str(" (").str(e.name()).str(")"),
            Os::Unnumbered => _ = out.str("an error the OS gave no number for"),
        }
    }
}

/// A transcript that cannot be found or read: the path, and why.
pub struct SourceError<A: Allocator> {
    pub path: String<A>,
    pub why: SourceWhy<A>,
}

/// Why a source failed.
pub enum SourceWhy<A: Allocator> {
    /// Growing the discovered source list.
    Catalogue(AllocFailure),
    /// Listing the directory.
    List(Os),
    /// Its kind, length or modification time.
    Stat(Os),
    Open(Os),
    /// Reading at `line` (JSONL) or byte `at` (a harness log).
    Read { at: Place, os: Os },
    /// Its modification time is before 1970.
    BeforeEpoch(std::time::SystemTimeError),
    /// Discovery went deeper than `most` directory levels.
    TooDeep { most: usize },
    /// Discovery found more than `most` transcripts.
    TooManyFiles { most: usize },
    /// A name in this directory is not UTF-8 (shown with U+FFFD for each bad byte).
    NotUtf8 { name: String<A> },
    /// The file is past the source limit.
    TooLarge { len: u64, most: u64 },
    /// The file grew past the source limit while it was read.
    GrewPast { at: Place, most: u64 },
    /// A JSONL line past the record limit (`read` bytes of it were read).
    RecordTooLarge { line: usize, read: u64, most: u64 },
    /// A session from outside Harness whose agent has no transcript format here.
    UnknownProvider { agent: String<A> },
    /// The records it holds.
    Parse { at: Place, why: ParseWhy<A> },
    /// The provider metadata [`read_session`] applies.
    Metadata(MetadataError<A>),
}

/// Where in a source: a JSONL line (from 1) or a log's byte offset.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Place {
    Whole,
    Line(usize),
    Byte(u64),
}

impl Show for Place {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Place::Whole => {}
            Place::Line(n) => _ = out.str(" line ").int(n),
            Place::Byte(at) => _ = out.str(" byte ").int(at),
        }
    }
}

impl<A: Allocator> Show for SourceError<A> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let path = self.path.as_str();
        match &self.why {
            SourceWhy::Catalogue(error) => _ = out.str("listing chat source ").str(path).str(": ").put_display(error),
            SourceWhy::List(os) => _ = out.str("chat discovery ").str(path).str(": ").show(os),
            SourceWhy::Stat(os) => _ = out.str("chat source ").str(path).str(": ").show(os),
            SourceWhy::Open(os) => _ = out.str("chat source ").str(path).str(": ").show(os),
            SourceWhy::Read { at, os } => _ = out.str("chat source ").str(path).show(at).str(": ").show(os),
            SourceWhy::BeforeEpoch(error) => {
                _ = out.str("chat source ").str(path).str(": modification time before epoch by ").debug(&error.duration());
            }
            SourceWhy::TooDeep { most } => {
                _ = out.str("chat discovery ").str(path).str(" exceeds ").int(*most).str(" directory levels");
            }
            SourceWhy::TooManyFiles { most } => {
                _ = out.str("chat discovery ").str(path).str(" exceeds ").int(*most).str(" transcript files");
            }
            SourceWhy::NotUtf8 { name } => {
                _ = out.str("chat discovery ").str(path).str(": the name ").debug(name.as_str()).str(" is not UTF-8");
            }
            SourceWhy::TooLarge { len, most } => {
                _ = out.str("chat source ").str(path).str(" is ").int(*len).str(" bytes, exceeding the ").int(*most).str("-byte source limit");
            }
            SourceWhy::GrewPast { at, most } => {
                _ = out.str("chat source ").str(path).str(" exceeds the ").int(*most).str("-byte source limit while reading").show(at);
            }
            SourceWhy::RecordTooLarge { line, read, most } => {
                _ = out
                    .str("chat source ")
                    .str(path)
                    .str(" line ")
                    .int(*line)
                    .str(" exceeds the ")
                    .int(*most)
                    .str("-byte record limit (read at least ")
                    .int(*read)
                    .str(" bytes)");
            }
            SourceWhy::UnknownProvider { agent } => {
                _ = out.str("chat source ").str(path).str(": unknown provider ").debug(agent.as_str());
            }
            SourceWhy::Parse { at, why } => why.show_at(path, *at, out),
            SourceWhy::Metadata(e) => _ = out.show(e),
        }
    }
}

/// The bridge `{}` and `core::error::Error` need; the text is [`Show`]'s.
impl<A: Allocator> core::fmt::Display for SourceError<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// For `unwrap` in tests: the same text.
impl<A: Allocator> core::fmt::Debug for SourceError<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl<A: Allocator> From<ParseError<A>> for SourceError<A> {
    fn from(ParseError { path, at, why }: ParseError<A>) -> Self {
        // Preserve the parser's path even when growing the event list exhausted the grant.
        Self { path, why: SourceWhy::Parse { at, why } }
    }
}

impl<A: Allocator> core::error::Error for SourceError<A> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let SourceWhy::Catalogue(error) | SourceWhy::Parse { why: ParseWhy::Events(error), .. } = &self.why {
            return Some(error);
        }
        if let SourceWhy::BeforeEpoch(error) = &self.why {
            return Some(error);
        }
        None
    }
}

fn fail<A: Allocator + Copy>(path: &str, why: SourceWhy<A>, alloc: A) -> SourceError<A> {
    SourceError { path: String::from_str_in(path, alloc), why }
}

/// `bytes` as text, each byte that is no UTF-8 as U+FFFD.
pub(crate) fn lossy_in<A: Allocator>(bytes: &[u8], alloc: A) -> String<A> {
    let mut out = String::with_capacity_in(bytes.len().min(4096), alloc);
    for chunk in bytes.utf8_chunks() {
        out.push_str(chunk.valid());
        if !chunk.invalid().is_empty() {
            out.push('\u{FFFD}');
        }
    }
    out
}

fn modified<A: Allocator + Copy>(m: &std::fs::Metadata, path: &str, alloc: A) -> Result<u64, SourceError<A>> {
    let t = m.modified().map_err(|e| fail(path, SourceWhy::Stat(Os::of(&e)), alloc))?;
    let since = t.duration_since(std::time::UNIX_EPOCH).map_err(|e| fail(path, SourceWhy::BeforeEpoch(e), alloc))?;
    Ok(u64::try_from(since.as_millis()).unwrap_or(u64::MAX))
}

/// Discover only transcript files. Symlinks are not traversed; credentials are never opened.
///
/// # Errors
/// A directory that cannot be listed (a missing root is none), a name that is not UTF-8,
/// a tree past the limits, or a catalogue that cannot grow.
pub fn discover<A: Allocator + Copy>(roots: &Roots<A>, alloc: A) -> Result<OwnedVec<Source<A>, A>, SourceError<A>> {
    let mut out = OwnedVec::new_in(alloc); // the worker's source catalogue, bounded by MAX_FILES
    for (root, under, provider) in [
        (&roots.claude, "projects", Provider::Claude),
        (&roots.codex, "sessions", Provider::Codex),
        (&roots.codex, "archived_sessions", Provider::Codex),
        (&roots.harness, "codex-home/sessions", Provider::Codex),
        (&roots.harness, "objects", Provider::Harness),
    ] {
        let root = join_in(root, under, alloc);
        walk(&root, provider, 0, &mut out, alloc)?;
    }
    out.as_mut_slice().sort_by(|a, b| a.path.as_str().cmp(b.path.as_str()));
    // Overlapping roots can name the same transcript. Keep the first stamp in each run.
    let mut kept = 0;
    let mut read = 0;
    while let Some(run) = out.get(read..).and_then(|rest| key_runs(rest, |s| s.path.as_str()).next()) {
        let first = read;
        read += run.len();
        out.as_mut_slice().swap(kept, first);
        kept += 1;
    }
    out.truncate(kept);
    Ok(out)
}

/// A harness object directory's number: `s<N>`.
fn object_number(name: &str) -> Option<u64> {
    name.strip_prefix('s')?.parse().ok()
}

fn walk<A: Allocator + Copy>(root: &str, provider: Provider, depth: usize, out: &mut OwnedVec<Source<A>, A>, alloc: A) -> Result<(), SourceError<A>> {
    let entries = match std::fs::read_dir(root) {
        Ok(e) => e,
        Err(e) if depth == 0 && Os::of(&e).not_found() => return Ok(()),
        Err(e) => return Err(fail(root, SourceWhy::List(Os::of(&e)), alloc)),
    };
    if depth > MAX_DEPTH {
        return Err(fail(root, SourceWhy::TooDeep { most: MAX_DEPTH }, alloc));
    }
    for entry in entries {
        let entry = entry.map_err(|e| fail(root, SourceWhy::List(Os::of(&e)), alloc))?;
        let name = entry.file_name();
        let name_bytes = name.as_encoded_bytes();
        let ty = entry.file_type().map_err(|e| {
            let path = join_in(root, &lossy_in(name_bytes, alloc), alloc);
            fail(&path, SourceWhy::Stat(Os::of(&e)), alloc)
        })?;
        let is_dir = ty.is_dir();
        // Which entries matter is decided on the name's bytes, so a name that is not UTF-8 is refused only where it
        // would be walked or indexed.
        let wanted = if is_dir {
            provider != Provider::Harness || (depth == 0 && core::str::from_utf8(name_bytes).ok().and_then(object_number).is_some())
        } else if ty.is_file() {
            if provider == Provider::Harness { name_bytes == b"chat" } else { name_bytes.ends_with(b".jsonl") && name_bytes.len() > b".jsonl".len() }
        } else {
            false
        };
        if !wanted {
            continue;
        }
        let Ok(name) = core::str::from_utf8(name_bytes) else {
            return Err(fail(root, SourceWhy::NotUtf8 { name: lossy_in(name_bytes, alloc) }, alloc));
        };
        let path = join_in(root, name, alloc);
        if is_dir {
            walk(&path, provider, depth + 1, out, alloc)?;
            continue;
        }
        if out.len() >= MAX_FILES {
            return Err(fail(&path, SourceWhy::TooManyFiles { most: MAX_FILES }, alloc));
        }
        let meta = entry.metadata().map_err(|e| fail(&path, SourceWhy::Stat(Os::of(&e)), alloc))?;
        let harness_id = if provider == Provider::Harness { object_number(file_name(root)) } else { None };
        let modified_ms = modified(&meta, &path, alloc)?;
        out.try_push(Source { path, provider, modified_ms, len: meta.len(), harness_id })
            .map_err(|refused| SourceError { path: refused.value.path, why: SourceWhy::Catalogue(refused.why) })?;
    }
    Ok(())
}

/// Whether `path` contains a `..` parent-directory traversal component.
pub(crate) fn has_parent_dir(path: &std::path::Path) -> bool {
    path.components().any(|c| matches!(c, std::path::Component::ParentDir))
}

/// Open a regular file without following a trailing symlink or blocking on a FIFO/device,
/// and reject `..` traversal components.
pub(crate) fn open_regular_nofollow(path: &std::path::Path) -> Result<(std::fs::File, std::fs::Metadata), Os> {
    if has_parent_dir(path) {
        return Err(Os::Errno(Errno::Inval));
    }
    #[cfg(unix)]
    let file = {
        use std::os::unix::fs::OpenOptionsExt;
        use blaze_sys::posix::io::OpenFlags;
        let flags = OpenFlags::NO_FOLLOW.with(OpenFlags::NONBLOCK).bits();
        std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(i32::from_ne_bytes(flags.to_ne_bytes()))
            .open(path)
            .map_err(|e| Os::of(&e))?
    };
    #[cfg(not(unix))]
    let file = {
        let lmeta = std::fs::symlink_metadata(path).map_err(|e| Os::of(&e))?;
        if lmeta.file_type().is_symlink() {
            return Err(Os::Errno(Errno::Loop));
        }
        if !lmeta.is_file() {
            let err = if lmeta.is_dir() { Errno::IsDir } else { Errno::Inval };
            return Err(Os::Errno(err));
        }
        std::fs::File::open(path).map_err(|e| Os::of(&e))?
    };
    let meta = file.metadata().map_err(|e| Os::of(&e))?;
    if !meta.is_file() {
        let err = if meta.is_dir() { Errno::IsDir } else { Errno::Inval };
        return Err(Os::Errno(err));
    }
    Ok((file, meta))
}

/// Read a selected source without changing or locking the provider's log.
///
/// # Errors
/// The file cannot be opened or read, is past the limits, or holds a malformed complete record.
pub fn read<A: Allocator + Copy>(source: &Source<A>, alloc: A) -> Result<Parsed<A>, SourceError<A>> {
    use std::io::{BufReader, Read};
    let path = source.path.as_str();
    let (file, meta) = open_regular_nofollow(std::path::Path::new(path)).map_err(|os| fail(path, SourceWhy::Open(os), alloc))?;
    let len = meta.len();
    if len > MAX_SOURCE {
        return Err(fail(path, SourceWhy::TooLarge { len, most: MAX_SOURCE }, alloc));
    }
    // Capture this byte extent once: an external writer cannot keep the reader chasing new appends forever.
    let mut reader = BufReader::new(file.take(len));
    match source.provider {
        Provider::Harness => read_harness(source, &mut reader, alloc),
        Provider::Claude | Provider::Codex => read_jsonl(source, &mut reader, alloc),
    }
}

/// Appends to `line` up to and including the next `\n`, or to the end, reading at most `most` bytes more; how many it
/// appended (0 at the end).
fn read_line(reader: &mut impl std::io::BufRead, line: &mut Scratch<'_, u8>, most: u64) -> std::io::Result<u64> {
    let mut read = 0u64;
    loop {
        let buf = reader.fill_buf()?;
        if buf.is_empty() {
            return Ok(read);
        }
        let room = usize::try_from(most - read).unwrap_or(usize::MAX);
        let (end, done) = match buf.iter().position(|b| *b == b'\n') {
            Some(i) if i < room => (i + 1, true),
            Some(_) | None => (buf.len().min(room), false),
        };
        let part = buf.get(..end).ok_or(std::io::ErrorKind::InvalidData)?;
        line.extend_from_slice(part);
        reader.consume(end);
        read += u64::try_from(end).map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
        if done || read >= most {
            return Ok(read);
        }
    }
}

fn read_jsonl<A: Allocator + Copy>(source: &Source<A>, reader: &mut impl std::io::BufRead, alloc: A) -> Result<Parsed<A>, SourceError<A>> {
    let path = source.path.as_str();
    let mut state = parser::State::new(source, alloc);
    let erased = Erased::new(alloc);
    let mut line = Scratch::new(erased.handle()); // one reusable record buffer, bounded by MAX_RECORD
    let mut total = 0u64;
    let mut n = 0usize;
    loop {
        line.values.clear();
        let read = read_line(reader, &mut line, MAX_RECORD + 1)
            .map_err(|e| fail(path, SourceWhy::Read { at: Place::Line(n + 1), os: Os::of(&e) }, alloc))?;
        if read == 0 {
            break;
        }
        total += read;
        if total > MAX_SOURCE {
            return Err(fail(path, SourceWhy::GrewPast { at: Place::Line(n + 1), most: MAX_SOURCE }, alloc));
        }
        if read > MAX_RECORD {
            return Err(fail(path, SourceWhy::RecordTooLarge { line: n + 1, read, most: MAX_RECORD }, alloc));
        }
        if !state.json_line(line.as_slice(), n)? {
            break;
        }
        n += 1;
    }
    state.finish().map_err(SourceError::from)
}

fn read_harness<A: Allocator + Copy>(source: &Source<A>, reader: &mut impl std::io::Read, alloc: A) -> Result<Parsed<A>, SourceError<A>> {
    use std::io::ErrorKind;
    let path = source.path.as_str();
    let mut state = parser::State::new(source, alloc);
    let mut magic = [0u8; MAGIC.len()];
    match reader.read_exact(&mut magic) {
        Ok(()) => {}
        // A log shorter than its header has none: the parser names it.
        Err(e) if e.kind() == ErrorKind::UnexpectedEof => magic = [0; MAGIC.len()],
        Err(e) => return Err(fail(path, SourceWhy::Read { at: Place::Byte(0), os: Os::of(&e) }, alloc)),
    }
    state.harness_header(&magic)?;
    let mut at = u64::try_from(MAGIC.len()).unwrap_or(u64::MAX);
    let erased = Erased::new(alloc);
    let mut payload = Scratch::new(erased.handle()); // one CBOR frame, reused and bounded by frame::MAX_FRAME
    let mut chunk = [0u8; 64 << 10];
    loop {
        let mut head = [0u8; harness_proto::frame::HEAD];
        match reader.read_exact(&mut head) {
            Ok(()) => {}
            // A torn final append: the frames before it stand.
            Err(e) if e.kind() == ErrorKind::UnexpectedEof => break,
            Err(e) => return Err(fail(path, SourceWhy::Read { at: Place::Byte(at), os: Os::of(&e) }, alloc)),
        }
        let (ty, len) = state.harness_head(&head, at)?;
        let frame_len = u64::try_from(head.len().saturating_add(len)).unwrap_or(u64::MAX);
        let next = at.saturating_add(frame_len);
        if next > MAX_SOURCE {
            return Err(fail(path, SourceWhy::GrewPast { at: Place::Byte(at), most: MAX_SOURCE }, alloc));
        }
        // Read incrementally so a truncated frame header claiming MAX_FRAME cannot preallocate 64 MiB.
        payload.values.clear();
        let mut left = len;
        while left > 0 {
            let want = left.min(chunk.len());
            let Some(dst) = chunk.get_mut(..want) else {
                return Err(fail(path, SourceWhy::Read { at: Place::Byte(at), os: Os::Errno(Errno::Inval) }, alloc));
            };
            match reader.read(dst) {
                Ok(0) => break,
                Ok(n) => {
                    let Some(got) = dst.get(..n) else {
                        return Err(fail(path, SourceWhy::Read { at: Place::Byte(at), os: Os::Errno(Errno::Inval) }, alloc));
                    };
                    payload.extend_from_slice(got);
                    left = left.saturating_sub(n);
                }
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                Err(e) => return Err(fail(path, SourceWhy::Read { at: Place::Byte(at), os: Os::of(&e) }, alloc)),
            }
        }
        if left > 0 {
            break;
        }
        state.harness_event(ty, payload.as_slice(), at)?;
        at = next;
    }
    state.finish().map_err(SourceError::from)
}

/// Read a chat the index found, with its provider's current metadata. `roots` are the places the index was refreshed
/// from; a source under another home reads that home's metadata instead.
///
/// # Errors
/// As [`read`], and the provider's metadata failing to read.
pub fn read_session<A: Allocator + Copy>(session: &Session<A>, roots: &Roots<A>, alloc: A) -> Result<Parsed<A>, SourceError<A>> {
    let path = session.path.as_str();
    if has_parent_dir(std::path::Path::new(path)) {
        return Err(fail(path, SourceWhy::Open(Os::Errno(Errno::Inval)), alloc));
    }
    let m = std::fs::symlink_metadata(path).map_err(|e| fail(path, SourceWhy::Stat(Os::of(&e)), alloc))?;
    if m.file_type().is_symlink() {
        return Err(fail(path, SourceWhy::Open(Os::Errno(Errno::Loop)), alloc));
    }
    if !m.is_file() {
        let err = if m.is_dir() { Errno::IsDir } else { Errno::Inval };
        return Err(fail(path, SourceWhy::Open(Os::Errno(err)), alloc));
    }
    let provider = match (session.harness_id, session.agent.as_str()) {
        (Some(_), _) => Provider::Harness,
        (None, "claude") => Provider::Claude,
        (None, "codex") => Provider::Codex,
        (None, agent) => return Err(fail(path, SourceWhy::UnknownProvider { agent: String::from_str_in(agent, alloc) }, alloc)),
    };
    let mut parsed = read(
        &Source { path: String::from_str_in(path, alloc), provider, modified_ms: modified(&m, path, alloc)?, len: m.len(), harness_id: session.harness_id },
        alloc,
    )?;
    let mut roots = roots.copy();
    let named = |dirs: &[&str]| ancestors(path).find(|p| dirs.contains(&file_name(p))).and_then(parent);
    match provider {
        Provider::Harness => {
            if let Some(home) = parent(path).and_then(parent).and_then(parent) {
                roots.harness = String::from_str_in(home, alloc);
            }
        }
        Provider::Claude => {
            if let Some(home) = named(&["projects"]) {
                roots.claude = String::from_str_in(home, alloc);
            }
        }
        Provider::Codex => {
            if let Some(home) = named(&["sessions", "archived_sessions"]) {
                roots.codex = String::from_str_in(home, alloc);
            }
        }
    }
    let metadata = crate::metadata(&roots, alloc).map_err(|e| fail(path, SourceWhy::Metadata(e), alloc))?;
    crate::apply_metadata(&mut parsed.session, &metadata);
    Ok(parsed)
}

/// `path`, then each path above it.
fn ancestors(path: &str) -> impl Iterator<Item = &str> {
    core::iter::successors(Some(path), |p| parent(p))
}

mod parser;
pub use parser::{ParseError, ParseWhy, parse};

#[cfg(test)]
mod tests;
