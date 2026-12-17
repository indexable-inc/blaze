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

use blaze_own::{
    Vec,
    planted::{NoPlant, Planted},
};

use crate::{
    error::{Error, Field, Name, PathWhy, Why},
    path::{Paths, normalize},
    plant::TarPlant,
};

pub(crate) const BLOCK: usize = 512;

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
    Meta { kind: u8, left: u64, pad: u64 },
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
    Entry,
    Data { from: usize, to: usize, last: bool },
    End,
}

/// Even a local header containing only ignored keys requires a following entry.
/// GNU and pax share the same slots so neither can overwrite the other's name.
struct Overrides<A: Allocator> {
    path: Option<Vec<u8, A>>,
    link: Option<Vec<u8, A>>,
    size: Option<u64>,
}

impl<A: Allocator> Overrides<A> {
    const EMPTY: Self = Self { path: None, link: None, size: None };
}

/// The tar reader: see the module. `P` is the plant seam (D165): shipped code names
/// [`Reader`], this with [`NoPlant`].
pub struct PlantedReader<A: Allocator, P> {
    limits: Limits,
    state: State,
    header: [u8; BLOCK],
    have: usize,
    meta: Vec<u8, A>,
    pending: Option<Overrides<A>>,
    raw: Vec<u8, A>,
    path: Vec<u8, A>,
    target: Vec<u8, A>,
    resolved: Vec<u8, A>,
    paths: Paths<A>,
    tag: Tag,
    size: u64,
    mode: u32,
    mtime: u64,
    /// Bytes of the archive taken, the entry's header offset and index, and the files' total.
    offset: u64,
    entry_at: u64,
    entries: u32,
    total: u64,
    alloc: A,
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
        PlantedReader {
            limits,
            state: State::Header,
            header: [0; BLOCK],
            have: 0,
            meta: Vec::new_in(alloc.clone()),
            pending: None,
            raw: Vec::new_in(alloc.clone()),
            path: Vec::new_in(alloc.clone()),
            target: Vec::new_in(alloc.clone()),
            resolved: Vec::new_in(alloc.clone()),
            paths: Paths::new_in(alloc.clone()),
            tag: Tag::File,
            size: 0,
            mode: 0,
            mtime: 0,
            offset: 0,
            entry_at: 0,
            entries: 0,
            total: 0,
            alloc,
            plant,
        }
    }

    /// Takes what it can of `input`. After a refusal, every step and finish return that error.
    pub fn step<'a>(&'a mut self, input: &'a [u8]) -> Result<Step<'a>, Error> {
        let mut at = 0;
        let out = self.advance(input, &mut at);
        let out = match self.offset.checked_add(at as u64) {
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
            Out::Entry => {
                let path = core::str::from_utf8(&self.path).map_err(|_| Why::Path(PathWhy::NotUtf8))?;
                let kind = match self.tag {
                    Tag::File => Kind::File,
                    Tag::Dir => Kind::Dir,
                    Tag::Symlink => Kind::Symlink {
                        target: target_text(&self.target)?,
                        resolved: target_text(&self.resolved)?,
                    },
                    Tag::HardLink => Kind::HardLink { target: target_text(&self.resolved)? },
                };
                Ok(Some(Event::Entry(Entry { path, kind, size: self.size, mode: self.mode, mtime: self.mtime })))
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

    fn advance(&mut self, input: &[u8], at: &mut usize) -> Result<Out, Why> {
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
                    self.entry_at = self.offset.checked_add(*at as u64)
                        .and_then(|end| end.checked_sub(BLOCK as u64))
                        .ok_or(Why::Number(Field::Size))?;
                    if let Some(out) = self.header()? {
                        return Ok(out);
                    }
                }
                State::Meta { kind, left, pad } => {
                    let n = usize::try_from(left).unwrap_or(usize::MAX).min(rest.len());
                    self.meta.try_extend_from_slice(rest.get(..n).ok_or(Why::Truncated)?).map_err(Why::Alloc)?;
                    *at += n;
                    if n as u64 == left {
                        self.state = State::Skip { left: pad };
                        self.extension(kind)?;
                    } else {
                        self.state = State::Meta { kind, left: left - n as u64, pad };
                        return Ok(Out::Need);
                    }
                }
                State::Skip { left } => {
                    let n = usize::try_from(left).unwrap_or(usize::MAX).min(rest.len());
                    *at += n;
                    if n as u64 == left {
                        self.state = State::Header;
                    } else {
                        self.state = State::Skip { left: left - n as u64 };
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
                    let last = n as u64 == left;
                    self.state = match last {
                        true => State::Skip { left: pad },
                        false => State::Body { left: left - n as u64, pad },
                    };
                    return Ok(Out::Data { from, to: *at, last });
                }
            }
        }
    }

    /// A whole header block: an end block, a metadata header, or an entry (`Some`).
    fn header(&mut self) -> Result<Option<Out>, Why> {
        let h = &self.header;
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
        self.path.clear();
        self.entries = self.entries.checked_add(1).ok_or(Why::EntriesOver { most: self.limits.most_entries })?;
        if self.entries > self.limits.most_entries {
            return Err(Why::EntriesOver { most: self.limits.most_entries });
        }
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
        let kind = *h.get(156).ok_or(Why::Truncated)?;
        let size = number(h.get(124..136).ok_or(Why::Truncated)?, Field::Size)?;
        match kind {
            b'L' | b'K' | b'x' | b'g' => {
                if size > u64::from(self.limits.most_meta) {
                    return Err(Why::MetaOver { size, most: self.limits.most_meta });
                }
                // GNU names contain at most the path and one terminating NUL.
                // Refuse an impossible length before buffering any of it.
                let most = self.limits.most_path;
                if matches!(kind, b'L' | b'K') && size > u64::from(most) + 1 {
                    let why = PathWhy::TooLong { len: u32::try_from(size).unwrap_or(u32::MAX), most };
                    return Err(if kind == b'L' { Why::Path(why) } else { Why::Target(why) });
                }
                let pad = (BLOCK as u64 - size % BLOCK as u64) % BLOCK as u64;
                // Grow only as bytes arrive. A truncated header alone must
                // never allocate its entire claimed payload.
                self.meta.clear();
                self.state = State::Meta { kind, left: size, pad };
                Ok(None)
            }
            _ => self.entry_header(kind, size),
        }
    }

    fn entry_header(&mut self, kind: u8, header_size: u64) -> Result<Option<Out>, Why> {
        let h = self.header;
        let ustar = h.get(257..263).ok_or(Why::Truncated)? == b"ustar\0";
        self.raw.clear();
        let overrides = self.pending.take().unwrap_or(Overrides::EMPTY);
        let name = cstring(h.get(..100).ok_or(Why::Truncated)?).map_err(Why::Path)?;
        let prefix = if ustar {
            cstring(h.get(345..500).ok_or(Why::Truncated)?).map_err(Why::Path)?
        } else {
            &[]
        };
        match overrides.path {
            Some(long) => self.raw = long,
            None => {
                if !prefix.is_empty() {
                    self.raw.try_extend_from_slice(prefix).map_err(Why::Alloc)?;
                    self.raw.try_extend_from_slice(b"/").map_err(Why::Alloc)?;
                }
                self.raw.try_extend_from_slice(name).map_err(Why::Alloc)?;
            }
        }
        // A pax `size` stands for the header's (which holds at most 8 GiB in octal).
        let size = overrides.size.unwrap_or(header_size);
        let pad = (BLOCK as u64 - size % BLOCK as u64) % BLOCK as u64;
        let long_link = overrides.link;
        self.mode = (number(h.get(100..108).ok_or(Why::Truncated)?, Field::Mode)? & 0o7777) as u32;
        self.mtime = number(h.get(136..148).ok_or(Why::Truncated)?, Field::Mtime)?;
        self.tag = match kind {
            0 | b'0' | b'7' if !ustar && self.raw.last() == Some(&b'/') => Tag::Dir,
            0 | b'0' | b'7' => Tag::File,
            b'5' => Tag::Dir,
            b'1' => Tag::HardLink,
            b'2' => Tag::Symlink,
            b'3' | b'4' | b'6' => return Err(Why::Device(kind)),
            other => return Err(Why::Kind(other)),
        };
        if long_link.is_some() && !matches!(self.tag, Tag::Symlink | Tag::HardLink) {
            return Err(Why::PaxRecord);
        }
        if self.raw.is_empty() {
            return Err(Why::Path(PathWhy::Empty));
        }
        // The name first, so a refusal from here on names the entry.
        self.path.try_extend_from_slice(&self.raw).map_err(Why::Alloc)?;
        normalize(&self.raw, self.limits.most_path, &mut self.resolved, self.plant, Why::Path, Why::Alloc)?;
        core::mem::swap(&mut self.path, &mut self.resolved);
        let file = self.tag == Tag::File;
        if file {
            if size > self.limits.most_entry {
                return Err(Why::EntryOver { size, most: self.limits.most_entry });
            }
            self.total = self.total.checked_add(size).ok_or(Why::TotalOver { most: self.limits.most_total })?;
            if self.total > self.limits.most_total {
                return Err(Why::TotalOver { most: self.limits.most_total });
            }
            self.entry_at.checked_add(BLOCK as u64 + pad)
                .and_then(|offset| offset.checked_add(size))
                .ok_or(Why::Number(Field::Size))?;
        } else if size != 0 || header_size != 0 {
            // Consuming a body on a link or directory would hide the next
            // header from readers that honor the type's zero-length layout.
            return Err(Why::Number(Field::Size));
        }
        if self.path.is_empty() && self.tag != Tag::Dir {
            return Err(Why::Path(PathWhy::Empty));
        }
        if self.tag != Tag::Dir && (self.raw.ends_with(b"/") || self.raw.ends_with(b"/.")) {
            return Err(Why::Path(PathWhy::NotNormal));
        }
        if matches!(self.tag, Tag::Symlink | Tag::HardLink) {
            if self.limits.links == Links::Refuse {
                return Err(Why::LinksRefused);
            }
            self.target.clear();
            let link = cstring(h.get(157..257).ok_or(Why::Truncated)?).map_err(Why::Target)?;
            let written = long_link.as_deref().unwrap_or(link);
            self.target.try_extend_from_slice(written).map_err(Why::Alloc)?;
        }
        if !self.path.is_empty() {
            self.paths.record(&self.path, self.tag, &self.target, &mut self.resolved, self.limits.most_path, self.plant)?;
        }
        self.size = size;
        self.state = match size {
            0 => State::Skip { left: 0 },
            _ => State::Body { left: size, pad },
        };
        if self.path.is_empty() {
            // The top directory itself (`./`): nothing to make.
            return Ok(None);
        }
        Ok(Some(Out::Entry))
    }

    /// A metadata header's bytes taken into the next entry's extensions.
    fn extension(&mut self, kind: u8) -> Result<(), Why> {
        let mut data = self.meta.as_slice();
        let global = kind == b'g';
        if data.is_empty() || (global && self.pending.is_some()) {
            return Err(Why::PaxRecord);
        }
        let mut fields = self.pending.take().unwrap_or(Overrides::EMPTY);
        while !data.is_empty() {
            let (key, val, len) = match kind {
                b'L' => (b"path".as_slice(), data.strip_suffix(b"\0").unwrap_or(data), data.len()),
                b'K' => (b"linkpath".as_slice(), data.strip_suffix(b"\0").unwrap_or(data), data.len()),
                b'x' | b'g' => pax_record(data)?,
                other => return Err(Why::Kind(other)),
            };
            // Global headers can carry archive-wide metadata (e.g. git's
            // commit comment), but POSIX forbids these per-entry keys.
            match key {
                b"path" | b"linkpath" | b"size" if global => return Err(Why::PaxRecord),
                b"path" | b"linkpath" => {
                    let (slot, why): (_, fn(PathWhy) -> Why) = if key == b"path" {
                        (&mut fields.path, Why::Path)
                    } else {
                        (&mut fields.link, Why::Target)
                    };
                    if slot.is_some() {
                        return Err(Why::PaxRecord);
                    }
                    if val.is_empty() {
                        return Err(why(PathWhy::Empty));
                    }
                    if val.len() > self.limits.most_path as usize {
                        let len = u32::try_from(val.len()).unwrap_or(u32::MAX);
                        return Err(why(PathWhy::TooLong { len, most: self.limits.most_path }));
                    }
                    if val.contains(&0) {
                        return Err(why(PathWhy::Nul));
                    }
                    let mut name = Vec::new_in(self.alloc.clone());
                    name.try_extend_from_slice(val).map_err(Why::Alloc)?;
                    *slot = Some(name);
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
            data = data.get(len..).ok_or(Why::PaxRecord)?;
        }
        if !global {
            self.pending = Some(fields);
        }
        Ok(())
    }
}

fn target_text(bytes: &[u8]) -> Result<&str, Why> {
    core::str::from_utf8(bytes).map_err(|_| Why::Target(PathWhy::NotUtf8))
}

impl<A: Allocator, P> PlantedReader<A, P> {
    fn error(&self, why: Why) -> Error {
        let entry = if let Why::EntriesOver { most } = why { most } else { self.entries.saturating_sub(1) };
        Error { entry, at: self.entry_at, name: Name::of(&self.path), why }
    }

    /// The input ended: an error unless the archive did.
    pub fn finish(&self) -> Result<(), Error> {
        match self.state {
            State::End => Ok(()),
            State::Failed(why) => Err(self.error(why)),
            State::Header | State::SecondZero | State::Meta { .. } | State::Body { .. } | State::Skip { .. } => Err(Error {
                entry: self.entries.saturating_sub(1),
                at: self.offset,
                name: Name::NONE,
                why: Why::Truncated,
            }),
        }
    }

    /// Bytes of the archive taken so far.
    pub fn offset(&self) -> u64 {
        self.offset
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

/// One pax record at the start of `data`: its key, its value and its whole length.
fn pax_record(data: &[u8]) -> Result<(&[u8], &[u8], usize), Why> {
    let digits = data.split(|&b| b == b' ').next().ok_or(Why::PaxRecord)?;
    let len = decimal(digits).map_err(|_| Why::PaxRecord)?;
    let len = usize::try_from(len).map_err(|_| Why::PaxRecord)?;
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
    Ok((key, value, len))
}
