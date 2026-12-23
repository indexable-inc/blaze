//! The tar reader: a sans-IO state machine fed the archive in any pieces. Each
//! [`Reader::step`] takes what it can of its input and hands out at most one [`Event`]: an
//! entry, a piece of the current file's bytes, or the end. File bytes are handed out from the
//! caller's input as they come, never buffered; metadata (a pax header, a GNU long name,
//! at most [`Limits::most_meta`] bytes) and the current names are kept alongside a component index.
//!
//! Refuse malformed headers, truncated archives, devices and entries over the caller's bounds.
//! Paths must be relative UTF-8 without NUL, newline, backslash, drive prefixes, `.git` or parent components.
//! Each normalized name can be declared once. Only directories may have children.
//! With [`Links::Inside`], hard links require an earlier file. Symbolic targets
//! must also omit every parent component. No symbolic link can stand at
//! a traversed directory in either header order under ASCII case folding.
//!
//! With these held, writing the entries in order under one directory, every link last (as
//! blaze-fetch does), writes nothing outside it and follows no link. The reader knows nothing
//! of what is already on disk: a destination must start empty.

// adapted from makepad/relax (MIT), libs/relax/base/src/tar.rs: the number fields (octal and
// base-256), the checksum, the GNU `L`/`K` and pax `path`/`linkpath`/`size` records and the ustar
// prefix; written here as a state machine fed in pieces, with the path rules above.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::sync::atomic::{AtomicBool, Ordering};

use blaze_own::{
    Alloc, Erased, Int as _, cap::Vec,
    planted::{NoPlant, Planted},
};

use crate::{
    error::{Error, Field, Name, PathWhy, Why},
    path::{IndexedEntry, Paths, normalize, path_length},
    plant::TarPlant,
};

pub(crate) const BLOCK: usize = 512;

pub(crate) fn padding(size: u64) -> u16 {
    // A tar block is 2^9 bytes. The low nine bits of -size give its padding.
    let [lo, hi, ..] = size.wrapping_neg().to_le_bytes();
    u16::from_le_bytes([lo, hi]) & 511
}

/// The next header and both mandatory end blocks fit in the archive cursor.
/// Padding is computed from the body alone, without rounding size upward.
pub(crate) struct VerifiedExtent {
    next: u64,
    pad: u16,
}

impl VerifiedExtent {
    pub(crate) fn new(at: u64, size: u64) -> Option<Self> {
        let pad = padding(size);
        let next = at.checked_add(BLOCK.widen_to::<u64>())?.checked_add(size)?.checked_add(u64::from(pad))?;
        next.checked_add((2 * BLOCK).widen_to::<u64>())?;
        Some(Self { next, pad })
    }

    pub(crate) fn next(&self) -> u64 {
        self.next
    }
}

/// Only complete, checksummed non-end blocks can be decoded.
struct VerifiedBlock<'a>(&'a [u8; BLOCK]);

impl<'a> VerifiedBlock<'a> {
    fn check(h: &'a [u8; BLOCK]) -> Result<Self, Why> {
        // Historical implementations summed signed chars. Both conventions
        // count the checksum field as eight spaces.
        let mut computed = 0u64;
        let mut signed = 0i32;
        for (i, &byte) in h.iter().enumerate() {
            let b = if (148..156).contains(&i) { b' ' } else { byte };
            computed += u64::from(b);
            signed += i32::from(i8::from_ne_bytes([b]));
        }
        let checksum = h.get(148..156).ok_or(Why::Truncated)?;
        if !checksum.iter().any(u8::is_ascii_digit) || *checksum.first().ok_or(Why::Truncated)? & 0x80 != 0 {
            return Err(Why::Number(Field::Checksum));
        }
        let stored = number(checksum, Field::Checksum)?;
        if stored != computed && u64::try_from(signed) != Ok(stored) {
            return Err(Why::Checksum { stored, computed });
        }
        Ok(Self(h))
    }

    fn decode(self) -> Result<VerifiedHeader<'a>, Why> {
        let h = self.0;
        let kind = *h.get(156).ok_or(Why::Truncated)?;
        let size = number(h.get(124..136).ok_or(Why::Truncated)?, Field::Size)?;
        Ok(VerifiedHeader { block: self, kind, size })
    }
}

struct VerifiedHeader<'a> {
    block: VerifiedBlock<'a>,
    kind: u8,
    size: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Extension {
    LongName,
    LongLink,
    Pax,
    Global,
}

impl VerifiedHeader<'_> {
    fn extension(&self) -> Option<Extension> {
        match self.kind {
            b'L' => Some(Extension::LongName),
            b'K' => Some(Extension::LongLink),
            b'x' => Some(Extension::Pax),
            b'g' => Some(Extension::Global),
            _ => None,
        }
    }
}

/// Whether an archive may hold links.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Links {
    /// Any link is refused.
    Refuse,
    /// Links are taken when they stay inside (see the module).
    Inside,
}

/// How much an archive may hold: every field is the caller's choice.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// The most bytes of a path or link target.
    pub most_path: u32,
    /// The most bytes of a pax header or GNU long name.
    pub most_meta: u32,
    /// The most bytes of one file.
    pub most_entry: u64,
    /// The most bytes of the files together.
    pub most_total: u64,
    /// The most entries, metadata headers included.
    pub most_entries: u32,
    pub links: Links,
}

/// What an entry is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind<'a> {
    /// A regular file; its bytes follow as [`Event::Data`].
    File,
    Dir,
    /// A symbolic link: its target as written and as resolved from the top (normal form).
    Symlink { target: &'a str, resolved: &'a str },
    /// A hard link to an earlier file's path (normal form).
    HardLink { target: &'a str },
}

/// One entry's header.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Entry<'a> {
    /// Its path from the top, in normal form (see [`crate::path`]).
    pub path: &'a str,
    pub kind: Kind<'a>,
    /// The bytes of a file; 0 for anything else.
    pub size: u64,
    /// The permission bits (`0o7777` at most).
    pub mode: u32,
    /// Seconds since 1970 as the header says them.
    pub mtime: u64,
}

/// What a step found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Event<'a> {
    Entry(Entry<'a>),
    /// The next bytes of the current file, from the step's input; `last` on its final piece.
    Data { bytes: &'a [u8], last: bool },
    /// The archive's end: its two zero blocks were read. Nothing more is taken.
    End,
}

/// One step's result.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Step<'a> {
    /// Bytes of the step's input taken.
    pub consumed: usize,
    /// `None`: all of the input was taken and more is needed.
    pub event: Option<Event<'a>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    /// A header block is being taken.
    Header,
    /// One zero block was read: the block being taken must be zero too, the archive's end.
    SecondZero,
    Meta { kind: Extension, left: u64, pad: u64 },
    Body { left: u64, pad: u64 },
    Skip { left: u64 },
    Failed(Why),
    End,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Tag {
    File,
    Dir,
    Symlink,
    HardLink,
}

/// What the machine found, before it is lent out as an [`Event`].
enum Out {
    Need,
    Entry { indexed: IndexedEntry, size: u64, mode: u32, mtime: u64 },
    Data { from: usize, to: usize, last: bool },
    End,
}

/// Even a local header containing only ignored keys requires a following entry.
/// GNU and pax share the same slots so neither can overwrite the other's name.
struct Overrides {
    // Names are staged directly in raw and target until the entry consumes them.
    path: bool,
    link: bool,
    size: Option<u64>,
}

impl Overrides {
    const EMPTY: Self = Self { path: false, link: false, size: None };
}

/// The tar reader: see the module. `P` is the plant seam (D165): shipped code names
/// [`Reader`], this with [`NoPlant`].
pub struct PlantedReader<A: Allocator, P> {
    alloc: A,
    inner: ReaderState<P>,
    // finish takes a shared borrow. Only step can advance the cursor, so
    // this one-way EOF latch publishes no other memory.
    truncated: AtomicBool,
}

struct ReaderState<P> {
    limits: Limits,
    state: State,
    header: [u8; BLOCK],
    have: usize,
    meta: Vec<u8>,
    pending: Option<Overrides>,
    raw: Vec<u8>,
    path: Vec<u8>,
    diagnostic: Name,
    target: Vec<u8>,
    resolved: Vec<u8>,
    paths: Paths,
    /// Bytes of the archive taken, the entry's header offset and index, and the files' total.
    offset: u64,
    entry_at: u64,
    entries: u32,
    total: u64,
    plant: P,
}

/// The reader as it ships: [`PlantedReader`] with no plant.
pub type Reader<A> = PlantedReader<A, NoPlant>;

impl<A: Allocator + Clone> PlantedReader<A, NoPlant> {
    /// A reader held to `limits`, its buffers in `alloc`.
    pub fn new_in(limits: Limits, alloc: A) -> Reader<A> {
        PlantedReader::new_planted(limits, alloc, NoPlant)
    }
}

impl<A: Allocator + Clone, P: Planted<TarPlant>> PlantedReader<A, P> {
    /// [`Reader::new_in`] with its plant seam: `plant` is a control's [`TarPlant`].
    pub fn new_planted(limits: Limits, alloc: A, plant: P) -> PlantedReader<A, P> {
        let state = ReaderState {
            limits,
            state: State::Header,
            header: [0; BLOCK],
            have: 0,
            meta: Vec::new(),
            pending: None,
            raw: Vec::new(),
            path: Vec::new(),
            diagnostic: Name::NONE,
            target: Vec::new(),
            resolved: Vec::new(),
            paths: Paths::new(),
            offset: 0,
            entry_at: 0,
            entries: 0,
            total: 0,
            plant,
        };
        PlantedReader { alloc, inner: state, truncated: AtomicBool::new(false) }
    }

    /// Takes what it can of `input`. After a refusal, every step and finish return that error.
    pub fn step<'a>(&'a mut self, input: &'a [u8]) -> Result<Step<'a>, Error> {
        if self.truncated.load(Ordering::Relaxed) {
            return Err(self.truncation());
        }
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.inner.step(input) }
    }
}

impl<A: Allocator, P> Drop for PlantedReader<A, P> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() {
            self.inner.meta.clear_and_free();
            self.inner.raw.clear_and_free();
            self.inner.path.clear_and_free();
            self.inner.target.clear_and_free();
            self.inner.resolved.clear_and_free();
            self.inner.paths.release();
        }
    }
}

impl<P: Planted<TarPlant>> ReaderState<P> {
    fn step<'a>(&'a mut self, input: &'a [u8]) -> Result<Step<'a>, Error> using alloc: Alloc<'_> {
        let mut at = 0;
        let out = self.advance(input, &mut at);
        let out = match self.offset.checked_add(at.widen_to::<u64>()) {
            Some(end) => {
                self.offset = end;
                out
            }
            None => Err(Why::Number(Field::Size)),
        };
        let event = out.and_then(|out| match out {
            Out::Need => Ok(None),
            Out::End => Ok(Some(Event::End)),
            Out::Data { from, to, last } => {
                let bytes = input.get(from..to).ok_or(Why::Truncated)?;
                Ok(Some(Event::Data { bytes, last }))
            }
            Out::Entry { indexed, size, mode, mtime } => {
                let path = core::str::from_utf8(&self.path).map_err(|e| Why::Path(PathWhy::NotUtf8(e)))?;
                let kind = match indexed.tag() {
                    Tag::File => Kind::File,
                    Tag::Dir => Kind::Dir,
                    Tag::Symlink => Kind::Symlink {
                        target: target_text(&self.target)?,
                        resolved: target_text(&self.resolved)?,
                    },
                    Tag::HardLink => Kind::HardLink { target: target_text(&self.resolved)? },
                };
                Ok(Some(Event::Entry(Entry { path, kind, size, mode, mtime })))
            }
        });
        match event {
            Ok(event) => Ok(Step { consumed: at, event }),
            Err(why) => {
                // A failed header may have updated only part of the path index.
                self.state = State::Failed(why);
                Err(self.error(why))
            }
        }
    }

    fn advance(&mut self, input: &[u8], at: &mut usize) -> Result<Out, Why> using alloc: Alloc<'_> {
        loop {
            let rest = input.get(*at..).ok_or(Why::Truncated)?;
            match self.state {
                State::End => return Ok(Out::End),
                State::Failed(why) => return Err(why),
                State::Header | State::SecondZero => {
                    let space = self.header.get_mut(self.have..).ok_or(Why::Truncated)?;
                    let n = space.len().min(rest.len());
                    let bytes = rest.get(..n).ok_or(Why::Truncated)?;
                    space.get_mut(..n).ok_or(Why::Truncated)?.copy_from_slice(bytes);
                    self.have += n;
                    *at += n;
                    if self.have < BLOCK {
                        return Ok(Out::Need);
                    }
                    self.have = 0;
                    // `offset` counts the input of earlier steps; this step's is `at`.
                    let block = BLOCK.widen_to::<u64>();
                    self.entry_at = self.offset.checked_add((*at).widen_to::<u64>())
                        .and_then(|end| end.checked_sub(block))
                        .ok_or(Why::Number(Field::Size))?;
                    if let Some(out) = self.header()? {
                        return Ok(out);
                    }
                }
                State::Meta { kind, left, pad } => {
                    let n = usize::try_from(left).unwrap_or(usize::MAX).min(rest.len());
                    self.meta.try_extend_from_slice(rest.get(..n).ok_or(Why::Truncated)?).map_err(Why::Alloc)?;
                    *at += n;
                    let consumed = n.widen_to::<u64>();
                    if consumed == left {
                        self.state = State::Skip { left: pad };
                        self.extension(kind)?;
                    } else {
                        self.state = State::Meta { kind, left: left - consumed, pad };
                        return Ok(Out::Need);
                    }
                }
                State::Skip { left } => {
                    let n = usize::try_from(left).unwrap_or(usize::MAX).min(rest.len());
                    *at += n;
                    let consumed = n.widen_to::<u64>();
                    if consumed == left {
                        self.state = State::Header;
                    } else {
                        self.state = State::Skip { left: left - consumed };
                        return Ok(Out::Need);
                    }
                }
                State::Body { left, pad } => {
                    if rest.is_empty() {
                        return Ok(Out::Need);
                    }
                    let n = usize::try_from(left).unwrap_or(usize::MAX).min(rest.len());
                    let from = *at;
                    *at += n;
                    let consumed = n.widen_to::<u64>();
                    let last = consumed == left;
                    self.state = match last {
                        true => State::Skip { left: pad },
                        false => State::Body { left: left - consumed, pad },
                    };
                    return Ok(Out::Data { from, to: *at, last });
                }
            }
        }
    }

    /// A whole header block: an end block, a metadata header, or an entry (`Some`).
    fn header(&mut self) -> Result<Option<Out>, Why> using alloc: Alloc<'_> {
        let bytes = self.header;
        let h = &bytes;
        let second = self.state == State::SecondZero;
        if h.iter().all(|&b| b == 0) {
            if self.pending.is_some() {
                return Err(Why::Truncated);
            }
            self.state = match second {
                true => State::End,
                false => State::SecondZero,
            };
            return Ok(second.then_some(Out::End));
        }
        if second {
            return Err(Why::EndBlock);
        }
        self.diagnostic = Name::NONE;
        self.entries = self.entries.checked_add(1).ok_or(Why::EntriesOver { most: self.limits.most_entries })?;
        if self.entries > self.limits.most_entries {
            return Err(Why::EntriesOver { most: self.limits.most_entries });
        }
        let header = VerifiedBlock::check(h)?.decode()?;
        match header.extension() {
            Some(kind) => {
                let size = header.size;
                if size > u64::from(self.limits.most_meta) {
                    return Err(Why::MetaOver { size, most: self.limits.most_meta });
                }
                // GNU names contain at most the path and one terminating NUL.
                // Refuse an impossible length before buffering any of it.
                let most = self.limits.most_path;
                if matches!(kind, Extension::LongName | Extension::LongLink) && size > u64::from(most) + 1 {
                    let why = PathWhy::TooLong { len: u32::try_from(size).unwrap_or(u32::MAX), most };
                    return Err(if kind == Extension::LongName { Why::Path(why) } else { Why::Target(why) });
                }
                let extent = VerifiedExtent::new(self.entry_at, size).ok_or(Why::Number(Field::Size))?;
                let pad = u64::from(extent.pad);
                // Grow only as bytes arrive. A truncated header alone must
                // never allocate its entire claimed payload.
                self.meta.clear();
                self.state = State::Meta { kind, left: size, pad };
                Ok(None)
            }
            None => self.entry_header(header),
        }
    }

    fn entry_header(&mut self, header: VerifiedHeader<'_>) -> Result<Option<Out>, Why> using alloc: Alloc<'_> {
        let VerifiedHeader { block, kind, size: header_size } = header;
        let h = block.0;
        let mode = number(h.get(100..108).ok_or(Why::Truncated)?, Field::Mode)?;
        let [lo, hi, ..] = mode.to_le_bytes();
        let mode = u32::from(u16::from_le_bytes([lo, hi]) & 0o7777);
        let mtime = number(h.get(136..148).ok_or(Why::Truncated)?, Field::Mtime)?;
        let ustar = h.get(257..263).ok_or(Why::Truncated)? == b"ustar\0";
        let overrides = self.pending.take().unwrap_or(Overrides::EMPTY);
        let name = cstring(h.get(..100).ok_or(Why::Truncated)?).map_err(Why::Path)?;
        let prefix = if ustar {
            cstring(h.get(345..500).ok_or(Why::Truncated)?).map_err(Why::Path)?
        } else {
            &[]
        };
        if !overrides.path {
            self.raw.clear();
            if !prefix.is_empty() {
                if name.first() == Some(&b'/') {
                    return Err(Why::Path(PathWhy::Absolute));
                }
                self.raw.try_extend_from_slice(prefix).map_err(Why::Alloc)?;
                self.raw.try_extend_from_slice(b"/").map_err(Why::Alloc)?;
            }
            self.raw.try_extend_from_slice(name).map_err(Why::Alloc)?;
        }
        // A pax `size` stands for the header's (which holds at most 8 GiB in octal).
        let size = overrides.size.unwrap_or(header_size);
        let tag = match kind {
            0 | b'0' | b'7' if !ustar && self.raw.last() == Some(&b'/') => Tag::Dir,
            0 | b'0' | b'7' => Tag::File,
            b'5' => Tag::Dir,
            b'1' => Tag::HardLink,
            b'2' => Tag::Symlink,
            b'3' | b'4' | b'6' => return Err(Why::Device(kind)),
            other => return Err(Why::Kind(other)),
        };
        if overrides.link && !matches!(tag, Tag::Symlink | Tag::HardLink) {
            return Err(Why::PaxRecord);
        }
        if self.raw.is_empty() {
            return Err(Why::Path(PathWhy::Empty));
        }
        // The name first, so a refusal from here on names the entry.
        self.diagnostic = Name::of(&self.raw);
        let path = normalize(&self.raw, self.limits.most_path, &mut self.path, self.plant, Why::Path, Why::Alloc)?;
        self.diagnostic = Name::of(path.bytes());
        let file = tag == Tag::File;
        if file {
            if size > self.limits.most_entry {
                return Err(Why::EntryOver { size, most: self.limits.most_entry });
            }
            self.total = self.total.checked_add(size).ok_or(Why::TotalOver { most: self.limits.most_total })?;
            if self.total > self.limits.most_total {
                return Err(Why::TotalOver { most: self.limits.most_total });
            }
        } else if size != 0 || header_size != 0 {
            // Consuming a body on a link or directory would hide the next
            // header from readers that honor the type's zero-length layout.
            return Err(Why::Number(Field::Size));
        }
        let extent = VerifiedExtent::new(self.entry_at, size).ok_or(Why::Number(Field::Size))?;
        let pad = u64::from(extent.pad);
        if path.bytes().is_empty() && tag != Tag::Dir {
            return Err(Why::Path(PathWhy::Empty));
        }
        if tag != Tag::Dir && (self.raw.ends_with(b"/") || self.raw.ends_with(b"/.")) {
            return Err(Why::Path(PathWhy::NotNormal));
        }
        if matches!(tag, Tag::Symlink | Tag::HardLink) {
            if self.limits.links == Links::Refuse {
                return Err(Why::LinksRefused);
            }
            let link = cstring(h.get(157..257).ok_or(Why::Truncated)?).map_err(Why::Target)?;
            if !overrides.link {
                self.target.clear();
                self.target.try_extend_from_slice(link).map_err(Why::Alloc)?;
            }
        }
        if path.bytes().is_empty() {
            // The top directory has no body and needs no index entry.
            self.state = State::Header;
            return Ok(None);
        }
        let indexed = self.paths.record(path, tag, &self.target, &mut self.resolved, self.limits.most_path, self.plant)?;
        self.state = match size {
            0 => State::Header,
            _ => State::Body { left: size, pad },
        };
        Ok(Some(Out::Entry { indexed, size, mode, mtime }))
    }

    /// A metadata header's bytes taken into the next entry's extensions.
    fn extension(&mut self, kind: Extension) -> Result<(), Why> using alloc: Alloc<'_> {
        let mut data = self.meta.as_slice();
        let global = kind == Extension::Global;
        if data.is_empty() || (global && self.pending.is_some()) {
            return Err(Why::PaxRecord);
        }
        let mut fields = self.pending.take().unwrap_or(Overrides::EMPTY);
        while !data.is_empty() {
            let VerifiedRecord { key, val, rest } = kind.record(data)?;
            // Global headers can carry archive-wide metadata (e.g. git's
            // commit comment), but POSIX forbids these per-entry keys.
            match key {
                b"path" | b"linkpath" | b"size" if global => return Err(Why::PaxRecord),
                b"path" | b"linkpath" => {
                    let (slot, name, why): (_, _, fn(PathWhy) -> Why) = if key == b"path" {
                        (&mut fields.path, &mut self.raw, Why::Path)
                    } else {
                        (&mut fields.link, &mut self.target, Why::Target)
                    };
                    if *slot {
                        return Err(Why::PaxRecord);
                    }
                    if val.is_empty() {
                        return Err(why(PathWhy::Empty));
                    }
                    path_length(val, self.limits.most_path).map_err(why)?;
                    if val.contains(&0) {
                        return Err(why(PathWhy::Nul));
                    }
                    name.clear();
                    name.try_extend_from_slice(val).map_err(Why::Alloc)?;
                    *slot = true;
                }
                b"size" => {
                    if fields.size.is_some() {
                        return Err(Why::PaxRecord);
                    }
                    fields.size = Some(decimal(val)?);
                }
                // Sparse payloads can masquerade as regular files. Their
                // stored bytes are not the logical contents of the entry.
                b"SCHILY.realsize" | b"SUN.holesdata" => return Err(Why::Kind(b'S')),
                b"SCHILY.filetype" if val == b"sparse" => return Err(Why::Kind(b'S')),
                _ if key.starts_with(b"GNU.sparse.") => return Err(Why::Kind(b'S')),
                _ if val.contains(&0) => return Err(Why::PaxRecord),
                _ => {}
            }
            data = rest;
        }
        if !global {
            self.pending = Some(fields);
        }
        Ok(())
    }
}

fn target_text(bytes: &[u8]) -> Result<&str, Why> {
    core::str::from_utf8(bytes).map_err(|e| Why::Target(PathWhy::NotUtf8(e)))
}

impl<P> ReaderState<P> {
    fn error(&self, why: Why) -> Error {
        let entry = if let Why::EntriesOver { most } = why { most } else { self.entries.saturating_sub(1) };
        Error { entry, at: self.entry_at, name: self.diagnostic, why }
    }
}

impl<A: Allocator, P> PlantedReader<A, P> {
    /// Declare EOF. A premature EOF permanently refuses subsequent input.
    pub fn finish(&self) -> Result<(), Error> {
        match self.inner.state {
            State::End => Ok(()),
            State::Failed(why) => Err(self.inner.error(why)),
            State::Header | State::SecondZero | State::Meta { .. } | State::Body { .. } | State::Skip { .. } => {
                self.truncated.store(true, Ordering::Relaxed);
                Err(self.truncation())
            }
        }
    }

    fn truncation(&self) -> Error {
        Error {
            entry: self.inner.entries.saturating_sub(1),
            at: self.inner.offset,
            name: Name::NONE,
            why: Why::Truncated,
        }
    }

    /// Bytes of the archive taken so far.
    pub fn offset(&self) -> u64 {
        self.inner.offset
    }
}

/// Fixed fields may be full or NUL-padded, never two names separated by NUL.
fn cstring(bytes: &[u8]) -> Result<&[u8], PathWhy> {
    let name = bytes.split(|&b| b == 0).next().unwrap_or(bytes);
    if bytes.iter().skip(name.len()).any(|&b| b != 0) {
        return Err(PathWhy::Nul);
    }
    Ok(name)
}

/// A number field: base-256 when its first byte has the top bit, else octal digits after
/// spaces, ended by a NUL or space and then only those.
pub(crate) fn number(field: &[u8], which: Field) -> Result<u64, Why> {
    let bad = Why::Number(which);
    let (&first, rest) = field.split_first().ok_or(bad)?;
    if first & 0x80 != 0 {
        if first & 0x40 != 0 {
            return Err(bad);
        }
        return rest.iter().try_fold(u64::from(first & 0x7f), |n, &b| {
            n.checked_mul(256).and_then(|n| n.checked_add(u64::from(b))).ok_or(bad)
        });
    }
    let mut digits = field.iter().copied().skip_while(|&b| b == b' ');
    let mut n = 0u64;
    while let Some(b) = digits.next() {
        if b == 0 || b == b' ' {
            if digits.any(|b| b != 0 && b != b' ') {
                return Err(bad);
            }
            break;
        }
        if !b.is_ascii_digit() || b > b'7' {
            return Err(bad);
        }
        n = n.checked_mul(8).and_then(|n| n.checked_add(u64::from(b - b'0'))).ok_or(bad)?;
    }
    Ok(n)
}

/// Decimal digits, at least one, none else.
fn decimal(bytes: &[u8]) -> Result<u64, Why> {
    if bytes.is_empty() {
        return Err(Why::Number(Field::Pax));
    }
    bytes.iter().try_fold(0u64, |n, &b| match b.is_ascii_digit() {
        true => n.checked_mul(10).and_then(|n| n.checked_add(u64::from(b - b'0'))).ok_or(Why::Number(Field::Pax)),
        false => Err(Why::Number(Field::Pax)),
    })
}

/// A framed extension record. The suffix is strictly shorter than the input,
/// so applying a record cannot repeat it or skip into a subsequent value.
struct VerifiedRecord<'a> {
    key: &'a [u8],
    val: &'a [u8],
    rest: &'a [u8],
}

impl Extension {
    fn record(self, data: &[u8]) -> Result<VerifiedRecord<'_>, Why> {
        match self {
            Extension::LongName | Extension::LongLink => {
                let key: &[u8] = if self == Extension::LongName { b"path" } else { b"linkpath" };
                let val = data.strip_suffix(b"\0").unwrap_or(data);
                Ok(VerifiedRecord { key, val, rest: &[] })
            }
            Extension::Pax | Extension::Global => pax_record(data),
        }
    }
}

fn pax_record(data: &[u8]) -> Result<VerifiedRecord<'_>, Why> {
    let digits = data.split(|&b| b == b' ').next().ok_or(Why::PaxRecord)?;
    let Ok(len) = usize::try_from(decimal(digits)?) else {
        return Err(Why::Number(Field::Pax));
    };
    let record = data.get(digits.len()..len)
        .and_then(|bytes| bytes.strip_prefix(b" "))
        .and_then(|bytes| bytes.strip_suffix(b"\n"))
        .ok_or(Why::PaxRecord)?;
    let mut parts = record.splitn(2, |&b| b == b'=');
    let key = parts.next().ok_or(Why::PaxRecord)?;
    let value = parts.next().ok_or(Why::PaxRecord)?;
    if key.is_empty() || key.iter().any(|b| b.is_ascii_control() || *b == b' ') {
        return Err(Why::PaxRecord);
    }
    Ok(VerifiedRecord { key, val: value, rest: data.get(len..).ok_or(Why::PaxRecord)? })
}
