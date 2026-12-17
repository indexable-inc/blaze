//! zlib framing (RFC 1950): a two-byte header, a raw DEFLATE stream, and the Adler-32 of the
//! output, big-endian. Git's loose objects and the objects of a pack are zlib streams.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{FixedVec, Vec};

use crate::{
    byte_count,
    checksum::Adler32,
    deflate::{Deflate, DeflateError, Level},
    error::{Error, Format, Why},
    inflate::{Fed, Inflate, InflateInto, Limits},
};

const HEADER: u64 = 2;

/// The bytes a trailer reads after the bit buffer's tail, and those past it.
pub(crate) struct Trailer<const N: usize> {
    pub(crate) bytes: [u8; N],
    have: usize,
    pub(crate) over: FixedVec<u8, 8>,
}

impl<const N: usize> Trailer<N> {
    pub(crate) const EMPTY: Trailer<N> = Trailer { bytes: [0; N], have: 0, over: FixedVec::new() };

    /// The inflater's tail taken: the trailer's first bytes, then what lies past the stream.
    pub(crate) fn from_tail(&mut self, tail: &[u8]) -> Result<(), Why> {
        let taken = self.take(tail);
        let mut over = FixedVec::new();
        let Ok(()) = over.try_extend(tail.iter().skip(taken).copied()) else {
            return Err(Why::AfterEnd { extra: byte_count(tail.len() - taken) });
        };
        self.over = over;
        Ok(())
    }

    /// Bytes of `input` taken until the trailer is whole.
    pub(crate) fn take(&mut self, input: &[u8]) -> usize {
        let before = self.have;
        for (slot, &byte) in self.bytes.iter_mut().skip(before).zip(input) {
            *slot = byte;
            self.have += 1;
        }
        self.have - before
    }

    pub(crate) fn is_whole(&self) -> bool {
        self.have == N
    }
}

/// Whether an encoder has written its frame's header yet.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Begun {
    /// Nothing written.
    No,
    /// The header is out.
    Written,
}

/// Where a zlib frame is: one state, no flags beside it (C5).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stage {
    /// The first header byte, if available.
    Header { cmf: Option<u8> },
    /// The DEFLATE stream, then the trailer, until the trailer is whole and checked.
    Stream { window: usize },
    /// The trailer checked: the stream is read.
    Done,
    Failed(Error),
}

/// The zlib frame around either inflater: the header, the running Adler-32 and the trailer.
struct Frame {
    stage: Stage,
    adler: Adler32,
    trailer: Trailer<4>,
    /// Bytes of input taken, the frame's included.
    taken: u64,
}

impl Frame {
    const NEW: Frame = Frame {
        stage: Stage::Header { cmf: None },
        adler: Adler32::new(),
        trailer: Trailer::EMPTY,
        taken: 0,
    };

    /// Return the advertised window only after validating CMF and FLG.
    fn head(&mut self, input: &[u8], at: &mut usize) -> Result<Option<usize>, Error> {
        while let Stage::Header { cmf } = self.stage {
            let Some(&byte) = input.get(*at) else {
                return Ok(None);
            };
            *at += 1;
            match cmf {
                None => self.stage = Stage::Header { cmf: Some(byte) },
                Some(cmf) => {
                    if let Err(why) = check_header(cmf, byte) {
                        let error = Error::new(Format::Zlib, 0, why);
                        self.stage = Stage::Failed(error);
                        return Err(error);
                    }
                    self.stage = Stage::Stream { window: 1usize << (8 + (cmf >> 4)) };
                }
            }
        }
        match self.stage {
            Stage::Failed(error) => Err(error),
            Stage::Header { .. } | Stage::Done => Ok(None),
            Stage::Stream { window } => Ok(Some(window)),
        }
    }

    /// Account for read-ahead even when the trailer fails its checksum.
    fn progress(&mut self, input: &[u8], mut at: usize, ended: bool) -> Result<Fed, Error> {
        if ended && !self.is_done() {
            let rest = input.get(at..).ok_or_else(|| self.fail(Why::Truncated))?;
            at += self.trailer.take(rest);
        }
        self.taken = self.taken.saturating_add(byte_count(at));
        if !self.is_done() && self.trailer.is_whole() {
            let stored = u32::from_be_bytes(self.trailer.bytes);
            let computed = self.adler.finish();
            if stored != computed {
                let error = Error::new(Format::Zlib, self.stream_len() - 4, Why::Adler32 { stored, computed });
                self.stage = Stage::Failed(error);
                return Err(error);
            }
            self.stage = Stage::Done;
        }
        Ok(Fed { consumed: at, done: self.is_done() })
    }

    fn is_done(&self) -> bool {
        self.stage == Stage::Done
    }

    fn finish(&self) -> Result<(), Error> {
        match self.stage {
            Stage::Done => Ok(()),
            Stage::Failed(error) => Err(error),
            Stage::Header { .. } | Stage::Stream { .. } => Err(Error::new(Format::Zlib, self.taken, Why::Truncated)),
        }
    }

    fn over(&self) -> &[u8] {
        self.trailer.over.as_slice()
    }

    fn stream_len(&self) -> u64 {
        self.taken - byte_count(self.trailer.over.len())
    }

    fn fail(&mut self, why: Why) -> Error {
        let error = Error::new(Format::Zlib, self.taken, why);
        self.stage = Stage::Failed(error);
        error
    }
}

/// A streaming zlib reader appending to the caller's vector.
pub struct ZlibDecoder<A: Allocator> {
    inflate: Inflate<A>,
    frame: Frame,
}

impl<A: Allocator + Clone> ZlibDecoder<A> {
    pub fn new_in(limits: Limits, alloc: A) -> ZlibDecoder<A> {
        ZlibDecoder { inflate: Inflate::new_in(limits, alloc), frame: Frame::NEW }
    }
}

impl<A: Allocator> ZlibDecoder<A> {
    /// Takes what it can of `input`, appending the output to `out`; see [`Inflate::feed`].
    pub fn feed<B: Allocator>(&mut self, input: &[u8], out: &mut Vec<u8, B>) -> Result<Fed, Error> {
        let mut at = 0;
        if let Some(window) = self.frame.head(input, &mut at)? {
            if !self.inflate.is_done() {
                self.inflate.set_window(window);
                let before = out.len();
                let rest = input.get(at..).ok_or_else(|| self.frame.fail(Why::Truncated))?;
                let fed = self.inflate.feed(rest, out).map_err(|e| {
                    let error = e.framed(Format::Zlib, HEADER);
                    self.frame.stage = Stage::Failed(error);
                    error
                })?;
                let appended = out.as_slice().get(before..).ok_or_else(|| self.frame.fail(Why::Truncated))?;
                self.frame.adler.update(appended);
                at += fed.consumed;
                if fed.done {
                    self.frame.trailer.from_tail(self.inflate.tail()).map_err(|why| self.frame.fail(why))?;
                }
            }
        }
        self.frame.progress(input, at, self.inflate.is_done())
    }

    /// The input ended: an error unless the stream did.
    pub fn finish(&self) -> Result<(), Error> {
        self.frame.finish()
    }

    /// Bytes taken that lie past the stream's end (the bit buffer's read-ahead): the next
    /// thing's first bytes.
    pub fn over(&self) -> &[u8] {
        self.frame.over()
    }

    /// Bytes of the input the stream itself took: what was taken less [`ZlibDecoder::over`].
    pub fn stream_len(&self) -> u64 {
        self.frame.stream_len()
    }

    pub fn written(&self) -> u64 {
        self.inflate.written()
    }
}

/// A streaming zlib reader writing into one slice the caller sized (see [`InflateInto`]).
pub struct ZlibInto {
    inflate: InflateInto,
    frame: Frame,
}

impl ZlibInto {
    pub const fn new(limits: Limits) -> ZlibInto {
        ZlibInto { inflate: InflateInto::new(limits), frame: Frame::NEW }
    }

    /// Takes what it can of `input`, writing the output into `out` after the
    /// [`ZlibInto::written`] bytes already there; see [`InflateInto::feed`].
    pub fn feed(&mut self, input: &[u8], out: &mut [u8]) -> Result<Fed, Error> {
        let mut at = 0;
        if let Some(window) = self.frame.head(input, &mut at)? {
            if !self.inflate.is_done() {
                self.inflate.set_window(window);
                let limit = Why::OutputOver { most: byte_count(out.len()) };
                let Ok(before) = usize::try_from(self.inflate.written()) else {
                    return Err(self.frame.fail(limit));
                };
                let rest = input.get(at..).ok_or_else(|| self.frame.fail(Why::Truncated))?;
                let fed = self.inflate.feed(rest, out).map_err(|e| {
                    let error = e.framed(Format::Zlib, HEADER);
                    self.frame.stage = Stage::Failed(error);
                    error
                })?;
                let Ok(after) = usize::try_from(self.inflate.written()) else {
                    return Err(self.frame.fail(limit));
                };
                let appended = out.get(before..after).ok_or_else(|| self.frame.fail(limit))?;
                self.frame.adler.update(appended);
                at += fed.consumed;
                if fed.done {
                    self.frame.trailer.from_tail(self.inflate.tail()).map_err(|why| self.frame.fail(why))?;
                }
            }
        }
        self.frame.progress(input, at, self.inflate.is_done())
    }

    pub fn finish(&self) -> Result<(), Error> {
        self.frame.finish()
    }

    pub fn over(&self) -> &[u8] {
        self.frame.over()
    }

    pub fn stream_len(&self) -> u64 {
        self.frame.stream_len()
    }

    /// Bytes written into the slice.
    pub fn written(&self) -> u64 {
        self.inflate.written()
    }
}

/// The header refused or not: method 8, a window of at most 32 KiB, the check, no dictionary.
fn check_header(cmf: u8, flg: u8) -> Result<(), Why> {
    let check = (u16::from(cmf) << 8 | u16::from(flg)) % 31 == 0;
    if cmf & 0x0f != 8 || cmf >> 4 > 7 || !check {
        return Err(Why::ZlibHeader { cmf, flg });
    }
    if flg & 0x20 != 0 {
        return Err(Why::ZlibDictionary);
    }
    Ok(())
}

/// A streaming zlib writer. Its header says the level as zlib's does (`FLEVEL` 0 for store and
/// fast, 2 for default), so equal input and level give equal bytes.
pub struct ZlibEncoder<A: Allocator> {
    deflate: Deflate<A>,
    level: Level,
    adler: Adler32,
    head: Begun,
}

impl<A: Allocator + Clone> ZlibEncoder<A> {
    pub fn new_in(level: Level, alloc: A) -> ZlibEncoder<A> {
        ZlibEncoder { deflate: Deflate::new_in(level, alloc), level, adler: Adler32::new(), head: Begun::No }
    }
}

impl<A: Allocator> ZlibEncoder<A> {
    fn start<B: Allocator>(&mut self, out: &mut Vec<u8, B>) -> Result<(), DeflateError> {
        if self.head == Begun::No {
            let flg = match self.level {
                Level::Store | Level::Fast => 0x01,
                Level::Default => 0x9c,
            };
            out.try_extend_from_slice(&[0x78, flg]).map_err(DeflateError::Alloc)?;
            self.head = Begun::Written;
        }
        Ok(())
    }

    pub fn write<B: Allocator>(&mut self, input: &[u8], out: &mut Vec<u8, B>) -> Result<(), DeflateError> {
        self.start(out)?;
        self.deflate.write(input, out)?;
        self.adler.update(input);
        Ok(())
    }

    pub fn finish<B: Allocator>(&mut self, out: &mut Vec<u8, B>) -> Result<(), DeflateError> {
        self.start(out)?;
        self.deflate.finish(out)?;
        out.try_extend_from_slice(&self.adler.finish().to_be_bytes()).map_err(DeflateError::Alloc)
    }
}
