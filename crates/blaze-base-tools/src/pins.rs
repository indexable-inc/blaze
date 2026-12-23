//! `tools/pins/base-tools.json`, form 1: the pinned base tool set of each platform (D192), read with
//! the tree's no_std pull reader ([`blaze_json::Reader`]) and written with its event writer.
//!
//! The schema (every key once, each required, nothing else; an unknown key is refused):
//!
//! ```text
//! {
//!   "comment": <string>,
//!   "form": 1,
//!   "release": "https://..." | "PENDING",          where the archives are fetched from
//!   "platforms": {
//!     "<triple>": {                                  one of [`Platform::ALL`]
//!       "archive": "<file name>",                    [A-Za-z0-9._+-], no folder
//!       "digest": "<64 lower-case hex>" | "PENDING", the archive's SHA-256
//!       "size": <bytes> | "PENDING",                 pending exactly when `digest` is
//!       "programs": { "<group>": ["<name>", ...] },  the archive's bin/, each name once
//!       "answers": {
//!         "hostname": "<text>",
//!         "uname": { "m": .., "o": .., "p": .., "r": .., "s": .., "v": .. }
//!       }
//!     }
//!   }
//! }
//! ```
//!
//! A group's name is `[a-z_]` words and says nothing to the reader: the set is the names of
//! every group, read sorted ([`Row::programs`]), so two files listing one set in different
//! orders give equal sets. An answer is printable ASCII (it is a line of `etc/answers`,
//! [`crate::answers_file`]). A digest still `PENDING` reads here (the file is whole); it is the
//! set ([`crate::BaseSet::from_row`]) that refuses it by name.

use core::fmt;

use blaze_data::Int;
use blaze_json::{Event, Limits, Reader, Str, StreamError, Writer};
use blaze_own::cap::{BTreeSet, Vec};
use blaze_own::{Alloc, AllocFailure, FixedVec, LinearGuard};

use crate::guard;

/// The file's path in a checkout, for messages.
pub const PATH: &str = blaze_pins::BASE_TOOLS_PATH;
/// The one form read and written here (the file's `form`).
pub const FORM: u64 = 1;
/// What a value not yet known is spelled as.
pub const PENDING: &str = "PENDING";
/// The most programs one platform's set lists (rule 18): past it the file is refused
/// ([`PinsWhy::TooMany`]). The table of D192 has 61.
pub const MOST_PROGRAMS: usize = 256;
/// The longest program, group, archive or answer text, in bytes.
pub const MOST_NAME: usize = 128;

/// A platform a base tool set is built for: the host a step runs on. Closed: a new platform is
/// a visible edit here and a row of the file.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Platform {
    Aarch64AppleDarwin,
    Aarch64UnknownLinuxGnu,
    X86_64UnknownLinuxGnu,
}

impl Platform {
    /// Every platform, sorted by triple.
    pub const ALL: [Platform; 3] = [Platform::Aarch64AppleDarwin, Platform::Aarch64UnknownLinuxGnu, Platform::X86_64UnknownLinuxGnu];

    pub const fn triple(self) -> &'static str {
        match self {
            Platform::Aarch64AppleDarwin => "aarch64-apple-darwin",
            Platform::Aarch64UnknownLinuxGnu => "aarch64-unknown-linux-gnu",
            Platform::X86_64UnknownLinuxGnu => "x86_64-unknown-linux-gnu",
        }
    }

    pub fn from_triple(triple: &str) -> Option<Platform> {
        Platform::ALL.into_iter().find(|platform| platform.triple() == triple)
    }

    /// Whether a process there loads Apple's system libraries (libSystem, dyld): then every
    /// program of the set holds [`crate::FromMachine::SystemLibraries`].
    pub const fn is_apple(self) -> bool {
        matches!(self, Platform::Aarch64AppleDarwin)
    }
}

impl fmt::Display for Platform {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.triple())
    }
}

/// A value the file pins, or `PENDING`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pinned<T> {
    Pending,
    Is(T),
}

/// What the set's `uname` prints for each flag (`-n` is [`Answers::hostname`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Uname<'t> {
    /// `-m`, the machine (`arm64`).
    pub m: &'t str,
    /// `-o`, the operating system (`Darwin`, `GNU/Linux`).
    pub o: &'t str,
    /// `-p`, the processor (`arm`, `unknown`).
    pub p: &'t str,
    /// `-r`, the release (`20.0.0`: the deployment minimum's kernel, never the machine's).
    pub r: &'t str,
    /// `-s`, the system's name (`Darwin`).
    pub s: &'t str,
    /// `-v`, the version.
    pub v: &'t str,
}

/// The fixed answers of the set's wrappers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Answers<'t> {
    /// What `hostname` and `uname -n` print (`localhost`).
    pub hostname: &'t str,
    pub uname: Uname<'t>,
}

/// One group of a row's programs, as the file lists it.
#[derive(PartialEq, Eq, Debug)]
pub struct Group<'t, 'a> {
    pub name: &'t str,
    pub programs: blaze_own::Vec<&'t str, Alloc<'a>>,
}

/// One platform's row.
#[derive(PartialEq, Eq, Debug)]
pub struct Row<'t, 'a> {
    pub platform: Platform,
    pub archive: &'t str,
    /// The archive's SHA-256.
    pub digest: Pinned<[u8; 32]>,
    /// The archive's size in bytes: pending exactly when the digest is.
    pub size: Pinned<u64>,
    /// In the file's order.
    pub groups: blaze_own::Vec<Group<'t, 'a>, Alloc<'a>>,
    pub answers: Answers<'t>,
}

impl<'t> Row<'t, '_> {
    /// Every program of every group, sorted (each is once: the reader refuses a second).
    pub fn programs(&self) -> Result<Vec<&'t str>, AllocFailure> using alloc: Alloc<'_> {
        // Public rows can be constructed without the reader's program limit.
        let capacity = self.groups.iter().fold(0usize, |count, group| {
            count.saturating_add(group.programs.len()).min(MOST_PROGRAMS)
        });
        let mut out = guard(Vec::<&str>::try_with_capacity(capacity)?, alloc);
        for group in self.groups.iter() {
            out.try_extend_from_slice(group.programs.as_slice())?;
        }
        out.sort_unstable();
        Ok(LinearGuard::dismiss(out))
    }
}

/// The whole file, read.
#[derive(PartialEq, Eq, Debug)]
pub struct PinsFile<'t, 'a> {
    /// As written, escapes and all.
    pub comment: Str<'t>,
    pub release: Pinned<&'t str>,
    /// In file order, with at most one row for each platform.
    pub rows: FixedVec<Row<'t, 'a>, { Platform::ALL.len() }>,
}

/// Why the file was refused: where in it, what was found there, and what was wrong.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PinsError<'t> {
    /// 1-based.
    pub line: usize,
    pub column: usize,
    /// The key or name at fault, as written; empty where there is none.
    pub found: &'t str,
    pub why: PinsWhy,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PinsWhy {
    /// A program or group, or the index of names, could not grow.
    Memory(AllocFailure),
    /// The text is no JSON.
    Json(blaze_json::What),
    /// `form` is not [`FORM`].
    Form,
    /// Not the schema's shape: what was wanted.
    Shape(&'static str),
    /// A key the object already has.
    TwoKeys,
    /// A key the object does not take.
    UnknownKey,
    /// A required key the object lacks.
    Missing(&'static str),
    /// A platform key that is not one of [`Platform::ALL`].
    UnknownPlatform,
    /// A program, group, archive or answer outside its form.
    BadName,
    /// A program a row lists twice.
    TwoPrograms,
    /// More than [`MOST_PROGRAMS`] programs in a row.
    TooMany,
    /// A digest neither `PENDING` nor 64 lower-case hex digits.
    Digest(blaze_hex::DecodeError),
    /// `digest` and `size` not both pending or both pinned.
    HalfPinned,
}

impl fmt::Display for PinsError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{PATH}:{}:{}: ", self.line, self.column)?;
        let found = self.found.escape_debug();
        match self.why {
            PinsWhy::Memory(why) => write!(f, "could not store `{found}`: {why}")?,
            PinsWhy::Json(what) => write!(f, "{what}")?,
            PinsWhy::Form => write!(f, "`form` is not {FORM}")?,
            PinsWhy::Shape(wanted) => write!(f, "{wanted} was wanted")?,
            PinsWhy::TwoKeys => write!(f, "`{found}` is given twice")?,
            PinsWhy::UnknownKey => write!(f, "`{found}` is no key of the schema (form {FORM})")?,
            PinsWhy::Missing(key) => write!(f, "`{key}` is missing")?,
            PinsWhy::UnknownPlatform => write!(f, "`{found}` is no platform a base tool set is built for")?,
            PinsWhy::BadName => write!(f, "`{found}` is not of a name's form")?,
            PinsWhy::TwoPrograms => write!(f, "`{found}` is listed twice in one platform's programs")?,
            PinsWhy::TooMany => write!(f, "more than {MOST_PROGRAMS} programs in one platform")?,
            PinsWhy::Digest(why) => write!(f, "`{found}` is neither {PENDING} nor 64 lower-case hex digits: {why}")?,
            PinsWhy::HalfPinned => write!(f, "`digest` and `size` must be both {PENDING} or both pinned")?,
        }
        f.write_str(" (D192)")
    }
}

impl core::error::Error for PinsError<'_> {}

impl<'t, 'a> PinsFile<'t, 'a> {
    /// The file in `text`, every row checked against the schema; held in `alloc`.
    pub fn parse(text: &'t str, alloc: Alloc<'a>) -> Result<PinsFile<'t, 'a>, PinsError<'t>> {
        let reader = Reader::new_in(text.as_bytes(), Limits::SHIPPED, alloc).map_err(|e| error_at(text, e.at, "", PinsWhy::Json(e.what)))?;
        let mut parse = Parse { reader, text, at: 0 };
        let file = with alloc = alloc { parse.file() }?;
        match parse.reader.next() {
            Ok(None) => Ok(file),
            Ok(Some(item)) => Err(error_at(text, item.at, "", PinsWhy::Shape("the end of the text"))),
            Err(e) => Err(error_at(text, e.at, "", PinsWhy::Json(e.what))),
        }
    }

    /// The row of `platform`, if the file has one.
    pub fn row(&self, platform: Platform) -> Option<&Row<'t, 'a>> {
        self.rows.iter().find(|row| row.platform == platform)
    }

    /// The file as compact JSON in the schema's key order: what [`PinsFile::parse`] reads back
    /// equal (the round trip), and what a tool that pins a built archive writes.
    pub fn write<'b>(&self, alloc: Alloc<'b>) -> Result<blaze_own::String<Alloc<'b>>, StreamError> {
        // blaze_json::Writer borrows a blaze_own::String<Alloc<'_>> directly.
        let mut out = blaze_own::String::new_in(alloc);
        let mut w = Writer::new_in(&mut out, alloc);
        // A function, not a binding of `Str::plain`: each text gets its own lifetime.
        fn plain(text: &str) -> Str<'_> {
            Str::plain(text)
        }
        put(&mut w, &[Event::StartMap, Event::Key(plain("comment")), Event::Text(self.comment)])?;
        put(&mut w, &[Event::Key(plain("form")), Event::Int(Int::from_u64(FORM)), Event::Key(plain("release"))])?;
        let release = match self.release {
            Pinned::Pending => PENDING,
            Pinned::Is(url) => url,
        };
        put(&mut w, &[Event::Text(plain(release)), Event::Key(plain("platforms")), Event::StartMap])?;
        for row in self.rows.iter() {
            let mut hex = [0u8; 64];
            let digest = match &row.digest {
                Pinned::Pending => PENDING,
                Pinned::Is(digest) => blaze_hex::encode_array_str(digest, &mut hex),
            };
            let size = match row.size {
                Pinned::Pending => Event::Text(plain(PENDING)),
                Pinned::Is(bytes) => Event::Int(Int::from_u64(bytes)),
            };
            put(&mut w, &[Event::Key(plain(row.platform.triple())), Event::StartMap])?;
            put(&mut w, &[Event::Key(plain("archive")), Event::Text(plain(row.archive))])?;
            put(&mut w, &[Event::Key(plain("digest")), Event::Text(plain(digest)), Event::Key(plain("size")), size])?;
            put(&mut w, &[Event::Key(plain("programs")), Event::StartMap])?;
            for group in row.groups.iter() {
                put(&mut w, &[Event::Key(plain(group.name)), Event::StartList])?;
                for program in group.programs.iter() {
                    w.event(&Event::Text(plain(program)))?;
                }
                w.event(&Event::EndList)?;
            }
            let answers = &row.answers;
            let uname = &answers.uname;
            put(&mut w, &[Event::EndMap, Event::Key(plain("answers")), Event::StartMap])?;
            put(&mut w, &[Event::Key(plain("hostname")), Event::Text(plain(answers.hostname)), Event::Key(plain("uname")), Event::StartMap])?;
            for (flag, value) in [("m", uname.m), ("o", uname.o), ("p", uname.p), ("r", uname.r), ("s", uname.s), ("v", uname.v)] {
                put(&mut w, &[Event::Key(plain(flag)), Event::Text(plain(value))])?;
            }
            put(&mut w, &[Event::EndMap, Event::EndMap, Event::EndMap])?;
        }
        put(&mut w, &[Event::EndMap, Event::EndMap])?;
        w.finish()?;
        Ok(out)
    }
}

fn put(w: &mut Writer<'_, Alloc<'_>, Alloc<'_>>, events: &[Event<'_>]) -> Result<(), StreamError> {
    for event in events {
        w.event(event)?;
    }
    Ok(())
}


/// A program's, group's or archive's name: `[A-Za-z0-9._+-]`, not `.` or `..`, at most
/// [`MOST_NAME`] bytes. A group's is lower-case words (`[a-z_]`).
pub(crate) fn name_ok(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= MOST_NAME
        && name != "."
        && name != ".."
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'+' | b'-'))
}

fn group_ok(name: &str) -> bool {
    !name.is_empty() && name.len() <= MOST_NAME && name.bytes().all(|b| b.is_ascii_lowercase() || b == b'_')
}

/// An answer: printable ASCII, a line of `etc/answers`.
pub(crate) fn answer_ok(text: &str) -> bool {
    !text.is_empty() && text.len() <= MOST_NAME && !text.ends_with(' ') && text.bytes().all(|b| (0x20..0x7f).contains(&b))
}

fn release_ok(url: &str) -> bool {
    let Some(rest) = url.strip_prefix("https://") else { return false };
    if !answer_ok(url) || url.contains([' ', '\\']) {
        return false;
    }
    for escape in rest.split('%').skip(1) {
        if !escape.as_bytes().get(..2).map_or(false, |digits| digits.iter().all(u8::is_ascii_hexdigit)) {
            return false;
        }
    }
    let authority = rest.split(['/', '?', '#']).next().unwrap_or("");
    let server = match authority.split_once('@') {
        None => authority,
        Some((user, host)) if !user.is_empty() && !host.contains('@') && !user.contains(['[', ']']) => host,
        Some(_) => return false,
    };
    let tail = if let Some(literal) = server.strip_prefix('[') {
        let Some((ip, tail)) = literal.split_once(']') else { return false };
        if ip.parse::<core::net::Ipv6Addr>().is_err() {
            return false;
        }
        tail
    } else {
        let host = server.split(':').next().unwrap_or("");
        if host.is_empty()
            || host.starts_with('.')
            || host.contains("..")
            || !host.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'))
        {
            return false;
        }
        let Some(tail) = server.strip_prefix(host) else { return false };
        tail
    };
    match tail.strip_prefix(':') {
        None => tail.is_empty(),
        Some(port) => port.bytes().all(|b| b.is_ascii_digit()) && matches!(port.parse::<u16>(), Ok(1..=u16::MAX)),
    }
}

fn error_at<'t>(text: &'t str, at: usize, found: &'t str, why: PinsWhy) -> PinsError<'t> {
    let (line, column) = blaze_json::line_col(text.as_bytes(), at);
    PinsError { line, column, found, why }
}

/// Which of an object's keys were seen: one flag per key of its schema.
struct Seen<const N: usize> {
    keys: &'static [&'static str; N],
    seen: [bool; N],
}

impl<const N: usize> Seen<N> {
    const fn of(keys: &'static [&'static str; N]) -> Self {
        Self { keys, seen: [false; N] }
    }

    /// The first key of the schema not seen.
    fn missing(&self) -> Option<&'static str> {
        self.keys.iter().copied().zip(self.seen).find_map(|(key, seen)| (!seen).then_some(key))
    }
}

struct Parse<'t, 'a> {
    reader: Reader<'t, Alloc<'a>>,
    text: &'t str,
    /// The offset of the last event read.
    at: usize,
}

impl<'t, 'a> Parse<'t, 'a> {
    fn error(&self, found: &'t str, why: PinsWhy) -> PinsError<'t> {
        error_at(self.text, self.at, found, why)
    }

    fn shape(&self, wanted: &'static str) -> PinsError<'t> {
        self.error("", PinsWhy::Shape(wanted))
    }

    fn next(&mut self) -> Result<Event<'t>, PinsError<'t>> {
        match self.reader.next() {
            Ok(Some(item)) => {
                self.at = item.at;
                Ok(item.event)
            }
            Ok(None) => Err(self.shape("more text")),
            Err(e) => Err(error_at(self.text, e.at, "", PinsWhy::Json(e.what))),
        }
    }

    fn want_map(&mut self) -> Result<(), PinsError<'t>> {
        let Event::StartMap = self.next()? else { return Err(self.shape("an object")) };
        Ok(())
    }

    /// The next key of the open map, or `None` at its end. Keys are written without escapes.
    fn key(&mut self) -> Result<Option<&'t str>, PinsError<'t>> {
        match self.next()? {
            Event::Key(key) => key.as_plain().map(Some).ok_or_else(|| self.shape("a key without escapes")),
            Event::EndMap => Ok(None),
            Event::Null | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_)
            | Event::StartList | Event::EndList | Event::StartMap => Err(self.shape("a key")),
        }
    }

    /// The next key of the open map, marked seen in `seen` (refused when it is no key of the
    /// schema or given twice), or `None` at the map's end (refused when a key is missing).
    fn schema_key<const N: usize>(&mut self, seen: &mut Seen<N>) -> Result<Option<&'static str>, PinsError<'t>> {
        let Some(key) = self.key()? else {
            return match seen.missing() {
                Some(missing) => Err(self.error("", PinsWhy::Missing(missing))),
                None => Ok(None),
            };
        };
        let Some((known, slot)) = seen.keys.iter().copied().zip(seen.seen.iter_mut()).find(|(have, _)| *have == key) else {
            return Err(self.error(key, PinsWhy::UnknownKey));
        };
        if *slot {
            return Err(self.error(key, PinsWhy::TwoKeys));
        }
        *slot = true;
        Ok(Some(known))
    }

    /// A string written without escapes.
    fn plain(&mut self, wanted: &'static str) -> Result<&'t str, PinsError<'t>> {
        let Event::Text(text) = self.next()? else { return Err(self.shape(wanted)) };
        text.as_plain().ok_or_else(|| self.shape(wanted))
    }

    fn file(&mut self) -> Result<PinsFile<'t, 'a>, PinsError<'t>> using alloc: Alloc<'a> {
        self.want_map()?;
        let mut seen = Seen::of(&["comment", "form", "release", "platforms"]);
        let mut comment = Str::plain("");
        let mut release = Pinned::Pending;
        let mut rows = FixedVec::new();
        while let Some(key) = self.schema_key(&mut seen)? {
            match key {
                "comment" => {
                    let Event::Text(text) = self.next()? else { return Err(self.shape("a string")) };
                    comment = text;
                }
                "form" => {
                    if !matches!(self.next()?, Event::Int(n) if n.as_u64() == Some(FORM)) {
                        return Err(self.error("", PinsWhy::Form));
                    }
                }
                "release" => {
                    let url = self.plain("a URL or PENDING")?;
                    release = match url {
                        PENDING => Pinned::Pending,
                        url if release_ok(url) => Pinned::Is(url),
                        _ => return Err(self.error(url, PinsWhy::Shape("an https URL or PENDING"))),
                    };
                }
                _ => {
                    self.want_map()?;
                    while let Some(triple) = self.key()? {
                        let Some(platform) = Platform::from_triple(triple) else {
                            return Err(self.error(triple, PinsWhy::UnknownPlatform));
                        };
                        if rows.iter().any(|row: &Row<'t, 'a>| row.platform == platform) {
                            return Err(self.error(triple, PinsWhy::TwoKeys));
                        }
                        let row = self.row(platform)?;
                        rows.push(row).map_err(|full| {
                            self.error(full.value.platform.triple(), PinsWhy::Shape("at most one row per platform"))
                        })?;
                    }
                }
            }
        }
        Ok(PinsFile { comment, release, rows })
    }

    fn row(&mut self, platform: Platform) -> Result<Row<'t, 'a>, PinsError<'t>> using alloc: Alloc<'a> {
        self.want_map()?;
        let mut seen = Seen::of(&["archive", "digest", "size", "programs", "answers"]);
        let (mut archive, mut digest, mut size) = ("", Pinned::Pending, Pinned::Pending);
        let mut groups = blaze_own::Vec::new_in(alloc);
        let mut answers = Answers { hostname: "", uname: Uname { m: "", o: "", p: "", r: "", s: "", v: "" } };
        let mut digest_at = 0;
        while let Some(key) = self.schema_key(&mut seen)? {
            match key {
                "archive" => {
                    archive = self.plain("the archive's file name")?;
                    if !name_ok(archive) {
                        return Err(self.error(archive, PinsWhy::BadName));
                    }
                }
                "digest" => {
                    let text = self.plain("a digest or PENDING")?;
                    digest_at = self.at;
                    digest = match text {
                        PENDING => Pinned::Pending,
                        hex => Pinned::Is(blaze_hex::decode_lower_array::<32>(hex.as_bytes())
                            .map_err(|why| self.error(hex, PinsWhy::Digest(why)))?),
                    };
                }
                "size" => {
                    size = match self.next()? {
                        Event::Text(text) if text.as_plain() == Some(PENDING) => Pinned::Pending,
                        Event::Int(n) => match n.as_u64() {
                            Some(bytes) if bytes > 0 => Pinned::Is(bytes),
                            Some(_) | None => return Err(self.shape("a size of at least one byte")),
                        },
                        Event::Null | Event::Bool(_) | Event::Float(_) | Event::Text(_) | Event::Key(_)
                        | Event::StartList | Event::EndList | Event::StartMap | Event::EndMap => return Err(self.shape("a size in bytes or PENDING")),
                    };
                }
                "programs" => self.groups(&mut groups)?,
                _ => answers = self.answers()?,
            }
        }
        if matches!(digest, Pinned::Pending) != matches!(size, Pinned::Pending) {
            return Err(error_at(self.text, digest_at, "", PinsWhy::HalfPinned));
        }
        Ok(Row { platform, archive, digest, size, groups, answers })
    }

    fn groups(&mut self, groups: &mut blaze_own::Vec<Group<'t, 'a>, Alloc<'a>>) -> Result<(), PinsError<'t>> using alloc: Alloc<'a> {
        self.want_map()?;
        // Keep the public arrays in file order without rescanning earlier groups.
        let mut group_names = guard(BTreeSet::<&str>::new(), alloc);
        let mut program_names = guard(BTreeSet::<&str>::new(), alloc);
        while let Some(name) = self.key()? {
            if !group_ok(name) {
                return Err(self.error(name, PinsWhy::BadName));
            }
            if !group_names.try_insert(name).map_err(|e| self.error(name, PinsWhy::Memory(e.why)))? {
                return Err(self.error(name, PinsWhy::TwoKeys));
            }
            let Event::StartList = self.next()? else { return Err(self.shape("a list of program names")) };
            let mut programs = blaze_own::Vec::new_in(alloc);
            loop {
                let program = match self.next()? {
                    Event::EndList => break,
                    Event::Text(text) => text.as_plain().ok_or_else(|| self.shape("a program name without escapes"))?,
                    Event::Null | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Key(_)
                    | Event::StartList | Event::StartMap | Event::EndMap => return Err(self.shape("a program name")),
                };
                if !name_ok(program) {
                    return Err(self.error(program, PinsWhy::BadName));
                }
                if !program_names.try_insert(program).map_err(|e| self.error(program, PinsWhy::Memory(e.why)))? {
                    return Err(self.error(program, PinsWhy::TwoPrograms));
                }
                if program_names.len() > MOST_PROGRAMS {
                    return Err(self.error(program, PinsWhy::TooMany));
                }
                programs.try_push(program).map_err(|e| self.error(program, PinsWhy::Memory(e.why)))?;
            }
            groups.try_push(Group { name, programs }).map_err(|e| self.error(name, PinsWhy::Memory(e.why)))?;
        }
        Ok(())
    }

    fn answers(&mut self) -> Result<Answers<'t>, PinsError<'t>> {
        self.want_map()?;
        let mut seen = Seen::of(&["hostname", "uname"]);
        let mut answers = Answers { hostname: "", uname: Uname { m: "", o: "", p: "", r: "", s: "", v: "" } };
        while let Some(key) = self.schema_key(&mut seen)? {
            match key {
                "hostname" => answers.hostname = self.answer()?,
                _ => {
                    self.want_map()?;
                    let mut flags = Seen::of(&["m", "o", "p", "r", "s", "v"]);
                    while let Some(flag) = self.schema_key(&mut flags)? {
                        let value = self.answer()?;
                        let uname = &mut answers.uname;
                        match flag {
                            "m" => uname.m = value,
                            "o" => uname.o = value,
                            "p" => uname.p = value,
                            "r" => uname.r = value,
                            "s" => uname.s = value,
                            _ => uname.v = value,
                        }
                    }
                }
            }
        }
        Ok(answers)
    }

    fn answer(&mut self) -> Result<&'t str, PinsError<'t>> {
        let text = self.plain("an answer without escapes")?;
        if !answer_ok(text) {
            return Err(self.error(text, PinsWhy::BadName));
        }
        Ok(text)
    }
}
