//! The deterministic tar writer: ustar headers whose every field is a function of the entry's
//! path, kind and size. Times are 0, owners 0 with no names, modes 0o644 (0o755 for an
//! executable or a directory), devices 0. A path that fits splits into ustar's prefix and name
//! at its first `/` that fits; one that does not, or a link target past 100 bytes, gets a pax
//! header of fixed name before it. So equal entries give equal bytes, on any machine.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{
    Alloc, AllocFailure, Erased, Int as _, Vec, cap,
    planted::{NoPlant, Planted},
};

use crate::{
    error::{Name, PathWhy},
    path::{VerifiedLinkTarget, normalize},
    plant::TarPlant,
    read::{BLOCK, VerifiedExtent, padding},
};

/// What to write.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Make<'a> {
    File { exec: bool },
    Dir,
    /// A relative symbolic link without parent steps. The reader checks archive-wide conflicts.
    Symlink { target: &'a str },
}

/// Why a write was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WriteWhy {
    /// The path is not one the reader would take as it is.
    Path(PathWhy),
    /// An empty or malformed link target.
    Target(PathWhy),
    /// The bytes differ from the declared size or exceed the reader's metadata capacity.
    Size { declared: u64, written: u64 },
    /// An entry begun before the last ended, bytes with no file open, or anything after the end.
    Order,
    Alloc(AllocFailure),
}

/// A refused write, naming the entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WriteError {
    pub name: Name,
    pub why: WriteWhy,
}

impl fmt::Display for WriteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "blaze_tar: writing {}: ", self.name)?;
        match self.why {
            WriteWhy::Path(why) => write!(f, "the path {why}"),
            WriteWhy::Target(why) => write!(f, "the link target {why}"),
            WriteWhy::Size { declared, written } => {
                write!(f, "{written} bytes written to an entry of {declared}")
            }
            WriteWhy::Order => f.write_str("out of order (begin, data, end; then finish)"),
            WriteWhy::Alloc(failure) => write!(f, "{failure}"),
        }
    }
}

impl core::error::Error for WriteError {}

/// Where a writer is: one state, no flags beside it (C5).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stage {
    /// Between entries: the next is begun, or the archive finished.
    Between { at: u64 },
    /// An entry is open: `written` of its `size` bytes so far.
    Open { name: Name, size: u64, written: u64, next: u64 },
    /// The end blocks are written: nothing more is taken.
    Finished,
}

/// The tar writer: [`Writer::begin`], [`Writer::data`] to the size given, [`Writer::end`], for
/// each entry, then [`Writer::finish`]. `P` is the plant seam (D165): shipped code names
/// [`Writer`], this with [`NoPlant`].
///
/// Each call either appends its complete output or leaves both bytes and stage
/// unchanged. After a failed streaming call retry from the same position.
/// Only a successful finish makes the accumulated stream a complete archive.
pub struct PlantedWriter<P> {
    stage: Stage,
    plant: P,
}

/// The writer as it ships: [`PlantedWriter`] with no plant.
pub type Writer = PlantedWriter<NoPlant>;

/// The largest size an 11-digit octal field holds.
const OCTAL_MOST: u64 = (1 << 33) - 1;
const PAX_NAME: &[u8] = b"././@PaxHeader";

enum Payload<'a> {
    Stream(u64),
    Complete(&'a [u8]),
}

/// A refused reservation leaves the byte stream unchanged. After success,
/// appending up to the reserved count (including padding) cannot fail.
pub(crate) trait Output {
    fn room(&mut self, additional: usize) -> Result<(), AllocFailure>;
    fn extend_reserved(&mut self, bytes: &[u8]);

    fn append(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> {
        self.room(bytes.len())?;
        self.extend_reserved(bytes);
        Ok(())
    }

    fn pad(&mut self, size: u64);
}

impl<B: Allocator> Output for Vec<u8, B> {
    fn room(&mut self, additional: usize) -> Result<(), AllocFailure> {
        self.try_reserve(additional)
    }

    fn extend_reserved(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }

    fn pad(&mut self, size: u64) {
        // The reservation includes exactly this padding.
        self.resize(self.len() + usize::from(padding(size)), 0);
    }
}

impl PlantedWriter<NoPlant> {
    #[expect(clippy::new_without_default, reason = "blaze's types have no `Default`: a value is made by name")]
    pub const fn new() -> Writer {
        PlantedWriter::new_planted(NoPlant)
    }
}

impl<P: Planted<TarPlant>> PlantedWriter<P> {
    /// [`Writer::new`] with its plant seam: `plant` is a control's [`TarPlant`].
    pub const fn new_planted(plant: P) -> PlantedWriter<P> {
        PlantedWriter { stage: Stage::Between { at: 0 }, plant }
    }

    /// An entry's header (and a pax header before it, if its names need one).
    pub fn begin<B: Allocator + Clone>(
        &mut self,
        path: &str,
        make: Make<'_>,
        size: u64,
        out: &mut Vec<u8, B>,
    ) -> Result<(), WriteError> {
        let erased = Erased::new(out.allocator().clone());
        with alloc = erased.handle() { self.begin_into(path, make, size, out) }
    }

    pub(crate) fn begin_into(
        &mut self,
        path: &str,
        make: Make<'_>,
        size: u64,
        out: &mut impl Output,
    ) -> Result<(), WriteError> using alloc: Alloc<'_> {
        self.publish(path, make, Payload::Stream(size), out)
    }

    /// Stage and output commit together. All fallible work ends at room().
    fn publish(
        &mut self,
        path: &str,
        make: Make<'_>,
        payload: Payload<'_>,
        out: &mut impl Output,
    ) -> Result<(), WriteError> using alloc: Alloc<'_> {
        let size = match &payload {
            Payload::Stream(size) => *size,
            Payload::Complete(bytes) => bytes.len().widen_to::<u64>(),
        };
        let name = Name::of(path.as_bytes());
        let fail = |why| WriteError { name, why };
        let Stage::Between { at } = self.stage else {
            return Err(fail(WriteWhy::Order));
        };
        let mut full = cap::Vec::new();
        let verified = normalize(
            path.as_bytes(), u32::MAX, &mut full, self.plant, WriteWhy::Path, WriteWhy::Alloc,
        ).map_err(fail)?;
        if verified.bytes().is_empty() {
            return Err(fail(WriteWhy::Path(PathWhy::Empty)));
        }
        if verified.bytes() != path.as_bytes() {
            return Err(fail(WriteWhy::Path(PathWhy::NotNormal)));
        }
        if size != 0 && !matches!(make, Make::File { .. }) {
            return Err(fail(WriteWhy::Size { declared: 0, written: size }));
        }
        let target = match make {
            Make::Symlink { target } => {
                VerifiedLinkTarget::check(target.as_bytes(), u32::MAX, WriteWhy::Target, |_| Ok(()))
                    .map_err(fail)?.bytes()
            }
            Make::File { .. } | Make::Dir => b"",
        };
        // The name as written: a directory's ends in `/`.
        if make == Make::Dir {
            full.try_push(b'/').map_err(|e| fail(WriteWhy::Alloc(e.why)))?;
        }
        let split = split(&full);
        let long_link = target.len() > 100;
        let big = size > OCTAL_MOST;
        let add = |len: usize, additional: usize| {
            len.checked_add(additional).ok_or_else(|| fail(WriteWhy::Alloc(
                AllocFailure::CapacityOverflow { what: "tar output", len, additional },
            )))
        };
        let reserve = match &payload {
            Payload::Stream(_) => BLOCK,
            Payload::Complete(bytes) => add(add(BLOCK, bytes.len())?, usize::from(padding(size)))?,
        };
        // PAX supplies the complete names. A byte prefix might cut a UTF-8 scalar
        // or turn a component like `..file` into a parent step in the base header.
        let (prefix, name_part) = split.unwrap_or((&[], b"PaxEntry"));
        let link: &[u8] = if long_link { b"." } else { target };
        let (kind, mode) = match make {
            Make::File { exec: false } => (b'0', 0o644),
            Make::File { exec: true } => (b'0', 0o755),
            Make::Dir => (b'5', 0o755),
            Make::Symlink { .. } => (b'2', 0o777),
        };
        let field_size = match self.plant.has(TarPlant::SizeShort) && size > 0 {
            true => size - 1,
            false => size,
        };
        let block = header(prefix, name_part, kind, mode, field_size.min(OCTAL_MOST), link).map_err(fail)?;
        let advance = |offset, len| {
            VerifiedExtent::new(offset, len).map(|extent| extent.next())
                .ok_or_else(|| fail(WriteWhy::Size { declared: len, written: 0 }))
        };
        let next = if split.is_none() || long_link || big {
            let mut records = cap::Vec::new();
            if split.is_none() {
                pax_record(b"path", &full, &mut records).map_err(fail)?;
            }
            if long_link {
                pax_record(b"linkpath", target, &mut records).map_err(fail)?;
            }
            if big {
                let mut digits = [0u8; 20];
                let text = decimal(size, &mut digits);
                pax_record(b"size", text, &mut records).map_err(fail)?;
            }
            let records_len = records.len().widen_to::<u64>();
            let pax = header(b"", PAX_NAME, b'x', 0o644, records_len, b"").map_err(fail)?;
            // Reserve through the entry header before publishing a pax override.
            let meta = add(add(BLOCK, records.len())?, usize::from(padding(records_len)))?;
            let next = advance(advance(at, records_len)?, size)?;
            out.room(add(meta, reserve)?).map_err(|e| fail(WriteWhy::Alloc(e)))?;
            out.extend_reserved(&pax);
            out.extend_reserved(&records);
            out.pad(records_len);
            next
        } else {
            let next = advance(at, size)?;
            out.room(reserve).map_err(|e| fail(WriteWhy::Alloc(e)))?;
            next
        };
        out.extend_reserved(&block);
        match payload {
            Payload::Stream(_) => self.stage = Stage::Open { name, size, written: 0, next },
            Payload::Complete(bytes) => {
                out.extend_reserved(bytes);
                out.pad(size);
                self.stage = Stage::Between { at: next };
            }
        }
        Ok(())
    }

    /// The next bytes of the open file.
    pub fn data<B: Allocator>(&mut self, bytes: &[u8], out: &mut Vec<u8, B>) -> Result<(), WriteError> {
        self.data_into(bytes, out)
    }

    pub(crate) fn data_into(&mut self, bytes: &[u8], out: &mut impl Output) -> Result<(), WriteError> {
        let Stage::Open { name, size, written, .. } = &mut self.stage else {
            return Err(WriteError { name: Name::NONE, why: WriteWhy::Order });
        };
        let len = bytes.len().widen_to::<u64>();
        let now = written.checked_add(len).ok_or(WriteError {
            name: *name,
            why: WriteWhy::Size { declared: *size, written: u64::MAX },
        })?;
        if now > *size {
            return Err(WriteError { name: *name, why: WriteWhy::Size { declared: *size, written: now } });
        }
        out.append(bytes).map_err(|e| WriteError { name: *name, why: WriteWhy::Alloc(e) })?;
        *written = now;
        Ok(())
    }

    /// The open entry ended: its bytes padded to a block.
    pub fn end<B: Allocator>(&mut self, out: &mut Vec<u8, B>) -> Result<(), WriteError> {
        self.end_into(out)
    }

    pub(crate) fn end_into(&mut self, out: &mut impl Output) -> Result<(), WriteError> {
        let Stage::Open { name, size, written, next } = self.stage else {
            return Err(WriteError { name: Name::NONE, why: WriteWhy::Order });
        };
        if written != size {
            return Err(WriteError { name, why: WriteWhy::Size { declared: size, written } });
        }
        out.room(usize::from(padding(size))).map_err(|e| WriteError { name, why: WriteWhy::Alloc(e) })?;
        out.pad(size);
        self.stage = Stage::Between { at: next };
        Ok(())
    }

    /// The archive's end: two zero blocks.
    pub fn finish<B: Allocator>(&mut self, out: &mut Vec<u8, B>) -> Result<(), WriteError> {
        self.finish_into(out)
    }

    pub(crate) fn finish_into(&mut self, out: &mut impl Output) -> Result<(), WriteError> {
        if !matches!(self.stage, Stage::Between { .. }) {
            return Err(WriteError { name: Name::NONE, why: WriteWhy::Order });
        }
        out.append(&[0; 2 * BLOCK]).map_err(|e| WriteError { name: Name::NONE, why: WriteWhy::Alloc(e) })?;
        self.stage = Stage::Finished;
        Ok(())
    }

    /// One whole entry: [`Writer::begin`], its bytes, [`Writer::end`].
    pub fn entry<B: Allocator + Clone>(
        &mut self,
        path: &str,
        make: Make<'_>,
        bytes: &[u8],
        out: &mut Vec<u8, B>,
    ) -> Result<(), WriteError> {
        let erased = Erased::new(out.allocator().clone());
        with alloc = erased.handle() { self.entry_into(path, make, bytes, out) }
    }

    pub(crate) fn entry_into(
        &mut self,
        path: &str,
        make: Make<'_>,
        bytes: &[u8],
        out: &mut impl Output,
    ) -> Result<(), WriteError> using alloc: Alloc<'_> {
        self.publish(path, make, Payload::Complete(bytes), out)
    }
}

/// `full` as ustar's (prefix, name): the name at most 100 bytes, the prefix at most 155, split
/// at a `/`; `None` if no split fits.
fn split(full: &[u8]) -> Option<(&[u8], &[u8])> {
    if full.len() <= 100 {
        return Some((&[], full));
    }
    // Split at the first `/` that leaves the name at most 100 bytes; a directory's own
    // trailing `/` stays with its name.
    let body = full.strip_suffix(b"/").unwrap_or(full);
    for (i, &b) in body.iter().enumerate() {
        if b == b'/' {
            let name = full.get(i..)?.strip_prefix(b"/")?;
            if name.len() <= 100 {
                return match i <= 155 && i > 0 {
                    true => Some((full.get(..i)?, name)),
                    false => None,
                };
            }
        }
    }
    None
}

/// One ustar header block.
fn header(prefix: &[u8], name: &[u8], kind: u8, mode: u32, size: u64, link: &[u8]) -> Result<[u8; BLOCK], WriteWhy> {
    fn put(field: &mut [u8], bytes: &[u8]) -> Result<(), PathWhy> {
        let most = u32::try_from(field.len()).unwrap_or(u32::MAX);
        let len = u32::try_from(bytes.len()).unwrap_or(u32::MAX);
        field.get_mut(..bytes.len()).ok_or(PathWhy::TooLong { len, most })?.copy_from_slice(bytes);
        Ok(())
    }
    let mut h = [0u8; BLOCK];
    let short = WriteWhy::Size { declared: 512, written: BLOCK.widen_to::<u64>() };
    put(h.get_mut(..100).ok_or(short)?, name).map_err(WriteWhy::Path)?;
    octal(h.get_mut(100..108).ok_or(short)?, u64::from(mode));
    octal(h.get_mut(108..116).ok_or(short)?, 0);
    octal(h.get_mut(116..124).ok_or(short)?, 0);
    octal(h.get_mut(124..136).ok_or(short)?, size);
    octal(h.get_mut(136..148).ok_or(short)?, 0);
    *h.get_mut(156).ok_or(short)? = kind;
    put(h.get_mut(157..257).ok_or(short)?, link).map_err(WriteWhy::Target)?;
    h.get_mut(257..263).ok_or(short)?.copy_from_slice(b"ustar\0");
    h.get_mut(263..265).ok_or(short)?.copy_from_slice(b"00");
    octal(h.get_mut(329..337).ok_or(short)?, 0);
    octal(h.get_mut(337..345).ok_or(short)?, 0);
    put(h.get_mut(345..500).ok_or(short)?, prefix).map_err(WriteWhy::Path)?;
    h.get_mut(148..156).ok_or(short)?.fill(b' ');
    let sum: u64 = h.iter().map(|&b| u64::from(b)).sum();
    octal(h.get_mut(148..155).ok_or(short)?, sum);
    Ok(h)
}

/// `value` as zero-padded octal digits filling `field` but its last byte, which is NUL.
fn octal(field: &mut [u8], mut value: u64) {
    let mut bytes = field.iter_mut().rev();
    if let Some(nul) = bytes.next() {
        *nul = 0;
    }
    for byte in bytes {
        let [digit, ..] = value.to_le_bytes();
        *byte = b'0' + (digit & 7);
        value >>= 3;
    }
}

fn decimal(mut value: u64, buf: &mut [u8; 20]) -> &[u8] {
    let mut digits = 0;
    for byte in buf.iter_mut().rev() {
        let [digit, ..] = (value % 10).to_le_bytes();
        *byte = b'0' + digit;
        digits += 1;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    buf.get(buf.len() - digits..).unwrap_or(buf)
}

/// A pax record `<len> <key>=<value>\n`, whose length counts its own digits.
fn pax_record(key: &[u8], value: &[u8], out: &mut cap::Vec<u8>) -> Result<(), WriteWhy> using alloc: Alloc<'_> {
    let limit = u64::from(u32::MAX);
    let over = |written| WriteWhy::Size { declared: limit, written };
    let rest = 3u64
        .checked_add(key.len().widen_to::<u64>())
        .and_then(|n| n.checked_add(value.len().widen_to::<u64>()))
        .ok_or_else(|| over(u64::MAX))?;
    let mut len_u64 = rest.checked_add(1).ok_or_else(|| over(u64::MAX))?;
    let mut digits = [0u8; 20];
    while decimal(len_u64, &mut digits).len().widen_to::<u64>().checked_add(rest) != Some(len_u64) {
        len_u64 = len_u64.checked_add(1).ok_or_else(|| over(u64::MAX))?;
    }
    // Limits::most_meta is u32. Enforcing the combined limit also proves the
    // 11-octal-digit size in the metadata header cannot truncate.
    let written = out.len().widen_to::<u64>().checked_add(len_u64).ok_or_else(|| over(u64::MAX))?;
    if written > limit {
        return Err(over(written));
    }
    let len = usize::try_from(len_u64).map_err(|_| over(written))?;
    out.try_reserve(len).map_err(WriteWhy::Alloc)?;
    out.extend_from_slice(decimal(len_u64, &mut digits));
    out.push(b' ');
    out.extend_from_slice(key);
    out.push(b'=');
    out.extend_from_slice(value);
    out.push(b'\n');
    Ok(())
}
