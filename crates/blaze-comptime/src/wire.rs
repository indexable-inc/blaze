//! The wire between a compile-time process and blaze: one frame per [`Call`] or [`Answer`], a
//! 4-byte big-endian length then one deterministic CBOR array `[tag, fields..]` (blaze-cbor:
//! shortest heads, definite lengths), every length capped by [`WireLimits`] before anything is
//! sized by it. The tags are the variants' order in call.rs; a new variant is a new tag at the
//! end and a new [`crate::PROTOCOL`].
//!
//! The same length prefix as the launcher's run wire (blaze-launch wire.rs), so one reader of
//! frames serves both; the caps are this protocol's own, since a file answer or a macro's
//! output is far past the launcher's 16 MiB.

#![blaze::sans_io]

use blaze_cbor::{Reader, major, write::{Head, head_len as cbor_uint_len}};
use blaze_own::{Alloc, cap::Vec};

use crate::call::{Answer, Call, ClockKind, FileKind, Stream, SysError, Want, Words};

/// The caps of the wire (D165: a field each, drawn down by the simulation).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WireLimits {
    /// The most bytes of one frame's body.
    pub most_frame: u32,
    /// The most bytes of one path or variable name.
    pub most_name: u32,
    /// The most bytes of one word list (arguments, the environment, a listing).
    pub most_words: u32,
    /// The most random bytes one call asks for.
    pub most_random: u32,
}

impl WireLimits {
    /// 256 MiB a frame (a macro's output may be 2^28 bytes: host.rs `Limits.output`), 4 KiB a
    /// name (`PATH_MAX`), 1 MiB a word list (`ARG_MAX` is of that order), 1 MiB of randomness.
    pub const SHIPPED: WireLimits = WireLimits { most_frame: 256 << 20, most_name: 4096, most_words: 1 << 20, most_random: 1 << 20 };

    /// Whether this call fits an empty send buffer, including its CBOR headers.
    pub fn call_fits(self, call: &Call<'_>) -> bool {
        call_body_len(call, self).and_then(|body| frame_size(len64(body), 0, self)).is_ok()
    }

    /// Largest random payload whose reply fits this frame, or zero if none fits.
    pub fn random_payload_limit(self) -> u32 {
        let mut high = self.most_random;
        if byte_reply_fits(high, self) {
            return high;
        }
        let mut low = 0;
        while high - low > 1 {
            let mid = low + (high - low) / 2;
            if byte_reply_fits(mid, self) {
                low = mid;
            } else {
                high = mid;
            }
        }
        low
    }
}

/// Why bytes are not a frame.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WireError {
    /// A frame's length is past [`WireLimits::most_frame`].
    Frame { len: u64, most: u32 },
    /// The body is not the CBOR this protocol writes, or a field is past its cap.
    Cbor(blaze_cbor::Error),
    /// A tag no variant has.
    Tag { tag: u64 },
    /// A tag with the wrong number of fields.
    Fields { tag: u64, len: usize },
    /// A word list not ended by a NUL.
    Words,
}

impl From<blaze_cbor::Error> for WireError {
    fn from(error: blaze_cbor::Error) -> WireError {
        WireError::Cbor(error)
    }
}

/// The first whole frame at the start of `buf`: its body and the bytes it took, or `None` when
/// `buf` holds only part of one.
pub fn split_frame(buf: &[u8], limits: WireLimits) -> Result<Option<(&[u8], usize)>, WireError> {
    let Some(head) = buf.first_chunk::<4>() else { return Ok(None) };
    let len = u32::from_be_bytes(*head);
    let end = frame_size(u64::from(len), 0, limits)?;
    match buf.get(4..end) {
        Some(body) => Ok(Some((body, end))),
        None => Ok(None),
    }
}

// The prefix and the existing output must fit in the same addressable slice.
fn frame_size(len: u64, start: usize, limits: WireLimits) -> Result<usize, WireError> {
    let room = ((usize::MAX >> 1) - 4).checked_sub(start).ok_or(WireError::Frame { len, most: 0 })?;
    let most = limits.most_frame.min(u32::try_from(room).unwrap_or(u32::MAX));
    if len > u64::from(most) {
        return Err(WireError::Frame { len, most });
    }
    usize::try_from(len + 4).map_err(|_| WireError::Frame { len, most })
}

// Random, Words and Listing each encode a single byte string after the tag.
pub(crate) fn byte_reply_fits(len: u32, limits: WireLimits) -> bool {
    let n = u64::from(len);
    frame_size(2 + len64(cbor_uint_len(n)) + n, 0, limits).is_ok()
}

fn wide(n: u32) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

fn len64(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(u64::MAX)
}

fn int_bits(n: i32) -> u64 {
    u64::from(u32::from_be_bytes(n.to_be_bytes()))
}

fn bits_int(n: u64) -> Result<i32, WireError> {
    let n = u32::try_from(n).map_err(|_| WireError::Cbor(blaze_cbor::Error { at: 0, why: "an i32's bits past u32" }))?;
    Ok(i32::from_be_bytes(n.to_be_bytes()))
}

/// Opens a frame: its length is patched by [`close`].
fn open(out: &mut Vec<u8>, body: usize, limits: WireLimits) -> Result<usize, WireError> using alloc: Alloc<'_> {
    let start = out.len();
    out.reserve(frame_size(len64(body), start, limits)?);
    out.extend_from_slice(&[0; 4]);
    Ok(start)
}

fn close(out: &mut Vec<u8>, start: usize, limits: WireLimits) -> Result<(), WireError> {
    let len = out.len() - start - 4;
    let len32 = match u32::try_from(len) {
        Ok(n) if n <= limits.most_frame => n,
        Ok(_) | Err(_) => {
            out.truncate(start);
            return Err(WireError::Frame { len: len64(len), most: limits.most_frame });
        }
    };
    out[start..start + 4].copy_from_slice(&len32.to_be_bytes());
    Ok(())
}

fn head(out: &mut Vec<u8>, tag: u64, fields: u64) using alloc: Alloc<'_> {
    field(out, major::ARRAY, fields + 1);
    field(out, major::UINT, tag);
}

fn maybe(out: &mut Vec<u8>, bytes: Option<&[u8]>) using alloc: Alloc<'_> {
    match bytes {
        None => field(out, major::ARRAY, 0),
        Some(bytes) => {
            field(out, major::ARRAY, 1);
            byte_string(out, bytes);
        }
    }
}

fn field(out: &mut Vec<u8>, major: u8, n: u64) using alloc: Alloc<'_> {
    out.extend_from_slice(Head::new(major, n).as_bytes());
}

fn byte_string(out: &mut Vec<u8>, bytes: &[u8]) using alloc: Alloc<'_> {
    field(out, major::BYTES, len64(bytes.len()));
    out.extend_from_slice(bytes);
}

fn cbor_bytes_len(bytes: &[u8]) -> usize {
    cbor_uint_len(len64(bytes.len())).saturating_add(bytes.len())
}

fn capped(n: u64, most: u32, why: &'static str) -> Result<(), WireError> {
    if n > u64::from(most) {
        return Err(WireError::Cbor(blaze_cbor::Error { at: 0, why }));
    }
    Ok(())
}

fn name_len(bytes: &[u8], limits: WireLimits) -> Result<usize, WireError> {
    capped(len64(bytes.len()), limits.most_name, "a path or name")?;
    Ok(cbor_bytes_len(bytes))
}

fn words_len(words: Words<'_>, limits: WireLimits) -> Result<usize, WireError> {
    let bytes = words.as_bytes();
    capped(len64(bytes.len()), limits.most_words, "a word list")?;
    Words::new(bytes).ok_or(WireError::Words)?;
    Ok(cbor_bytes_len(bytes))
}

fn cbor_maybe_len(bytes: Option<&[u8]>, limits: WireLimits) -> Result<usize, WireError> {
    match bytes {
        None => Ok(1),
        Some(bytes) => {
            capped(len64(bytes.len()), limits.most_words, "a variable's value")?;
            Ok(1usize.saturating_add(cbor_bytes_len(bytes)))
        }
    }
}

fn call_body_len(call: &Call<'_>, limits: WireLimits) -> Result<usize, WireError> {
    // Array header (1 byte for 1..=5 elements) + tag (1 byte for 0..=23).
    const HEAD: usize = 2;
    Ok(match *call {
        Call::Hello { protocol } => HEAD + cbor_uint_len(u64::from(protocol)),
        Call::Look { path, .. } => HEAD.saturating_add(name_len(path, limits)?).saturating_add(1),
        Call::Env { name } | Call::CreateDir { path: name } | Call::Remove { path: name } | Call::TrackPath { path: name } | Call::Denied { name } => {
            HEAD.saturating_add(name_len(name, limits)?)
        }
        Call::EnvAll | Call::Args | Call::Cwd | Call::Thread | Call::Socket => HEAD,
        Call::Clock { .. } => HEAD + 1,
        Call::Random { len } => {
            capped(u64::from(len), limits.most_random, "random length")?;
            HEAD + cbor_uint_len(u64::from(len))
        }
        Call::Write { bytes, .. } => HEAD.saturating_add(1).saturating_add(cbor_bytes_len(bytes)),
        Call::WriteFile { path, at, bytes } => HEAD.saturating_add(name_len(path, limits)?).saturating_add(cbor_uint_len(at)).saturating_add(cbor_bytes_len(bytes)),
        Call::SetLen { path, len } => HEAD.saturating_add(name_len(path, limits)?).saturating_add(cbor_uint_len(len)),
        Call::Rename { from, to } => HEAD.saturating_add(name_len(from, limits)?).saturating_add(name_len(to, limits)?),
        Call::Sleep { ns } => HEAD + cbor_uint_len(ns),
        Call::Spawn { program, args, env, cwd } => HEAD
            .saturating_add(name_len(program, limits)?)
            .saturating_add(words_len(args, limits)?)
            .saturating_add(words_len(env, limits)?)
            .saturating_add(name_len(cwd, limits)?),
        Call::Bridge { method, args } => HEAD.saturating_add(cbor_uint_len(u64::from(method))).saturating_add(cbor_bytes_len(args)),
        Call::TrackEnv { name, value } => HEAD.saturating_add(name_len(name, limits)?).saturating_add(cbor_maybe_len(value, limits)?),
        Call::Return { output } => HEAD.saturating_add(cbor_bytes_len(output)),
        Call::Exit { code } => HEAD + cbor_uint_len(int_bits(code)),
    })
}

fn answer_body_len(answer: &Answer<'_>, limits: WireLimits) -> Result<usize, WireError> {
    // Array header (1 byte for 1..=4 elements) + tag (1 byte for 0..=11).
    const HEAD: usize = 2;
    Ok(match *answer {
        Answer::Hello { protocol } => HEAD + cbor_uint_len(u64::from(protocol)),
        Answer::File { bytes } | Answer::Bridge { reply: bytes } => HEAD.saturating_add(cbor_bytes_len(bytes)),
        Answer::Random { bytes } => {
            capped(len64(bytes.len()), limits.most_random, "random bytes")?;
            HEAD.saturating_add(cbor_bytes_len(bytes))
        }
        Answer::Stat { len, .. } => HEAD + 1 + cbor_uint_len(len),
        Answer::Listing { names } | Answer::Words { words: names } => HEAD.saturating_add(words_len(names, limits)?),
        Answer::Value { value } => HEAD.saturating_add(cbor_maybe_len(value, limits)?),
        Answer::Clock { ns } => HEAD + cbor_uint_len(ns),
        Answer::Done => HEAD,
        Answer::Spawned { status, stdout, stderr } => {
            HEAD.saturating_add(cbor_uint_len(int_bits(status))).saturating_add(cbor_bytes_len(stdout)).saturating_add(cbor_bytes_len(stderr))
        }
        Answer::Error(_) => HEAD + 1,
    })
}

/// `call` as one frame at the end of `out`; on an error `out` is as it was.
pub fn write_call(call: &Call<'_>, out: &mut Vec<u8>, limits: WireLimits) -> Result<(), WireError> using alloc: Alloc<'_> {
    let start = open(out, call_body_len(call, limits)?, limits)?;
    match *call {
        Call::Hello { protocol } => {
            head(out, 0, 1);
            field(out, major::UINT, u64::from(protocol));
        }
        Call::Look { path, want } => {
            head(out, 1, 2);
            byte_string(out, path);
            field(out, major::UINT, match want {
                Want::Read => 0,
                Want::Stat => 1,
                Want::List => 2,
            });
        }
        Call::Env { name } => {
            head(out, 2, 1);
            byte_string(out, name);
        }
        Call::EnvAll => head(out, 3, 0),
        Call::Args => head(out, 4, 0),
        Call::Cwd => head(out, 5, 0),
        Call::Clock { which } => {
            head(out, 6, 1);
            field(out, major::UINT, match which {
                ClockKind::Wall => 0,
                ClockKind::Monotonic => 1,
            });
        }
        Call::Random { len } => {
            head(out, 7, 1);
            field(out, major::UINT, u64::from(len));
        }
        Call::Write { stream, bytes } => {
            head(out, 8, 2);
            field(out, major::UINT, match stream {
                Stream::Out => 1,
                Stream::Err => 2,
            });
            byte_string(out, bytes);
        }
        Call::WriteFile { path, at, bytes } => {
            head(out, 9, 3);
            byte_string(out, path);
            field(out, major::UINT, at);
            byte_string(out, bytes);
        }
        Call::SetLen { path, len } => {
            head(out, 10, 2);
            byte_string(out, path);
            field(out, major::UINT, len);
        }
        Call::CreateDir { path } => {
            head(out, 11, 1);
            byte_string(out, path);
        }
        Call::Remove { path } => {
            head(out, 12, 1);
            byte_string(out, path);
        }
        Call::Rename { from, to } => {
            head(out, 13, 2);
            byte_string(out, from);
            byte_string(out, to);
        }
        Call::Sleep { ns } => {
            head(out, 14, 1);
            field(out, major::UINT, ns);
        }
        Call::Thread => head(out, 15, 0),
        Call::Socket => head(out, 16, 0),
        Call::Spawn { program, args, env, cwd } => {
            head(out, 17, 4);
            byte_string(out, program);
            byte_string(out, args.as_bytes());
            byte_string(out, env.as_bytes());
            byte_string(out, cwd);
        }
        Call::Bridge { method, args } => {
            head(out, 18, 2);
            field(out, major::UINT, u64::from(method));
            byte_string(out, args);
        }
        Call::TrackEnv { name, value } => {
            head(out, 19, 2);
            byte_string(out, name);
            maybe(out, value);
        }
        Call::TrackPath { path } => {
            head(out, 20, 1);
            byte_string(out, path);
        }
        Call::Return { output } => {
            head(out, 21, 1);
            byte_string(out, output);
        }
        Call::Exit { code } => {
            head(out, 22, 1);
            field(out, major::UINT, int_bits(code));
        }
        Call::Denied { name } => {
            head(out, 23, 1);
            byte_string(out, name);
        }
    }
    close(out, start, limits)
}

struct Fields<'f> {
    r: Reader<'f>,
    tag: u64,
    len: usize,
    limits: WireLimits,
}

impl<'f> Fields<'f> {
    fn open(body: &'f [u8], limits: WireLimits) -> Result<Fields<'f>, WireError> {
        frame_size(len64(body.len()), 0, limits)?;
        let mut r = Reader::new(body);
        let len = r.array(8, "frame fields")?;
        if len == 0 {
            return Err(WireError::Fields { tag: 0, len });
        }
        let tag = r.uint()?;
        Ok(Fields { r, tag, len: len - 1, limits })
    }

    fn expect(&self, n: usize) -> Result<(), WireError> {
        if self.len == n { Ok(()) } else { Err(WireError::Fields { tag: self.tag, len: self.len }) }
    }

    fn name(&mut self) -> Result<&'f [u8], WireError> {
        Ok(self.r.bytes(wide(self.limits.most_name), "a path or name")?)
    }

    fn data(&mut self) -> Result<&'f [u8], WireError> {
        Ok(self.r.bytes(wide(self.limits.most_frame), "a frame's bytes")?)
    }

    fn random(&mut self) -> Result<&'f [u8], WireError> {
        Ok(self.r.bytes(wide(self.limits.most_random), "random bytes")?)
    }

    fn words(&mut self) -> Result<Words<'f>, WireError> {
        Words::new(self.r.bytes(wide(self.limits.most_words), "a word list")?).ok_or(WireError::Words)
    }

    fn uint(&mut self, most: u64, what: &'static str) -> Result<u64, WireError> {
        Ok(self.r.uint_most(most, what)?)
    }

    fn narrow<T: TryFrom<u64>>(&mut self, most: u64, why: &'static str) -> Result<T, WireError> {
        let at = self.r.at();
        T::try_from(self.uint(most, why)?).map_err(|_| WireError::Cbor(blaze_cbor::Error { at, why }))
    }

    fn maybe(&mut self) -> Result<Option<&'f [u8]>, WireError> {
        match self.r.array(1, "an optional value")? {
            0 => Ok(None),
            _ => Ok(Some(self.r.bytes(wide(self.limits.most_words), "a variable's value")?)),
        }
    }

    fn end<T>(self, value: T) -> Result<T, WireError> {
        self.r.end()?;
        Ok(value)
    }
}

/// One frame's body read as a call.
pub fn read_call(body: &[u8], limits: WireLimits) -> Result<Call<'_>, WireError> {
    let mut f = Fields::open(body, limits)?;
    let call = match f.tag {
        0 => {
            f.expect(1)?;
            Call::Hello { protocol: f.narrow(u64::from(u32::MAX), "protocol")? }
        }
        1 => {
            f.expect(2)?;
            let path = f.name()?;
            let want = match f.uint(2, "want")? {
                0 => Want::Read,
                1 => Want::Stat,
                _ => Want::List,
            };
            Call::Look { path, want }
        }
        2 => {
            f.expect(1)?;
            Call::Env { name: f.name()? }
        }
        3 => {
            f.expect(0)?;
            Call::EnvAll
        }
        4 => {
            f.expect(0)?;
            Call::Args
        }
        5 => {
            f.expect(0)?;
            Call::Cwd
        }
        6 => {
            f.expect(1)?;
            Call::Clock { which: if f.uint(1, "clock")? == 0 { ClockKind::Wall } else { ClockKind::Monotonic } }
        }
        7 => {
            f.expect(1)?;
            let most = u64::from(f.limits.most_random);
            Call::Random { len: f.narrow(most, "random length")? }
        }
        8 => {
            f.expect(2)?;
            let stream = match f.uint(2, "stream")? {
                1 => Stream::Out,
                2 => Stream::Err,
                tag => return Err(WireError::Tag { tag }),
            };
            Call::Write { stream, bytes: f.data()? }
        }
        9 => {
            f.expect(3)?;
            let path = f.name()?;
            let at = f.uint(u64::MAX, "offset")?;
            Call::WriteFile { path, at, bytes: f.data()? }
        }
        10 => {
            f.expect(2)?;
            let path = f.name()?;
            Call::SetLen { path, len: f.uint(u64::MAX, "length")? }
        }
        11 => {
            f.expect(1)?;
            Call::CreateDir { path: f.name()? }
        }
        12 => {
            f.expect(1)?;
            Call::Remove { path: f.name()? }
        }
        13 => {
            f.expect(2)?;
            let from = f.name()?;
            Call::Rename { from, to: f.name()? }
        }
        14 => {
            f.expect(1)?;
            Call::Sleep { ns: f.uint(u64::MAX, "sleep")? }
        }
        15 => {
            f.expect(0)?;
            Call::Thread
        }
        16 => {
            f.expect(0)?;
            Call::Socket
        }
        17 => {
            f.expect(4)?;
            let program = f.name()?;
            let args = f.words()?;
            let env = f.words()?;
            Call::Spawn { program, args, env, cwd: f.name()? }
        }
        18 => {
            f.expect(2)?;
            let method = f.narrow(255, "bridge method")?;
            Call::Bridge { method, args: f.data()? }
        }
        19 => {
            f.expect(2)?;
            let name = f.name()?;
            Call::TrackEnv { name, value: f.maybe()? }
        }
        20 => {
            f.expect(1)?;
            Call::TrackPath { path: f.name()? }
        }
        21 => {
            f.expect(1)?;
            Call::Return { output: f.data()? }
        }
        22 => {
            f.expect(1)?;
            Call::Exit { code: bits_int(f.uint(u64::from(u32::MAX), "exit code")?)? }
        }
        23 => {
            f.expect(1)?;
            Call::Denied { name: f.name()? }
        }
        tag => return Err(WireError::Tag { tag }),
    };
    f.end(call)
}

fn sys_tag(error: SysError) -> u64 {
    match error {
        SysError::NotFound => 0,
        SysError::NotADir => 1,
        SysError::IsADir => 2,
        SysError::ReadOnly => 3,
        SysError::Unsupported => 4,
        SysError::Invalid => 5,
        SysError::NoSpace => 6,
        SysError::TooLarge => 7,
        SysError::Exists => 8,
        SysError::NotEmpty => 9,
    }
}

const SYS_ERRORS: [SysError; 10] = [
    SysError::NotFound,
    SysError::NotADir,
    SysError::IsADir,
    SysError::ReadOnly,
    SysError::Unsupported,
    SysError::Invalid,
    SysError::NoSpace,
    SysError::TooLarge,
    SysError::Exists,
    SysError::NotEmpty,
];

/// `answer` as one frame at the end of `out`; on an error `out` is as it was.
pub fn write_answer(answer: &Answer<'_>, out: &mut Vec<u8>, limits: WireLimits) -> Result<(), WireError> using alloc: Alloc<'_> {
    let start = open(out, answer_body_len(answer, limits)?, limits)?;
    match *answer {
        Answer::Hello { protocol } => {
            head(out, 0, 1);
            field(out, major::UINT, u64::from(protocol));
        }
        Answer::File { bytes } => {
            head(out, 1, 1);
            byte_string(out, bytes);
        }
        Answer::Stat { kind, len } => {
            head(out, 2, 2);
            field(out, major::UINT, match kind {
                FileKind::File => 0,
                FileKind::Dir => 1,
            });
            field(out, major::UINT, len);
        }
        Answer::Listing { names } => {
            head(out, 3, 1);
            byte_string(out, names.as_bytes());
        }
        Answer::Value { value } => {
            head(out, 4, 1);
            maybe(out, value);
        }
        Answer::Words { words } => {
            head(out, 5, 1);
            byte_string(out, words.as_bytes());
        }
        Answer::Clock { ns } => {
            head(out, 6, 1);
            field(out, major::UINT, ns);
        }
        Answer::Random { bytes } => {
            head(out, 7, 1);
            byte_string(out, bytes);
        }
        Answer::Done => head(out, 8, 0),
        Answer::Spawned { status, stdout, stderr } => {
            head(out, 9, 3);
            field(out, major::UINT, int_bits(status));
            byte_string(out, stdout);
            byte_string(out, stderr);
        }
        Answer::Bridge { reply } => {
            head(out, 10, 1);
            byte_string(out, reply);
        }
        Answer::Error(error) => {
            head(out, 11, 1);
            field(out, major::UINT, sys_tag(error));
        }
    }
    close(out, start, limits)
}

/// One frame's body read as an answer.
pub fn read_answer(body: &[u8], limits: WireLimits) -> Result<Answer<'_>, WireError> {
    let mut f = Fields::open(body, limits)?;
    let answer = match f.tag {
        0 => {
            f.expect(1)?;
            Answer::Hello { protocol: f.narrow(u64::from(u32::MAX), "protocol")? }
        }
        1 => {
            f.expect(1)?;
            Answer::File { bytes: f.data()? }
        }
        2 => {
            f.expect(2)?;
            let kind = if f.uint(1, "file kind")? == 0 { FileKind::File } else { FileKind::Dir };
            Answer::Stat { kind, len: f.uint(u64::MAX, "length")? }
        }
        3 => {
            f.expect(1)?;
            Answer::Listing { names: f.words()? }
        }
        4 => {
            f.expect(1)?;
            Answer::Value { value: f.maybe()? }
        }
        5 => {
            f.expect(1)?;
            Answer::Words { words: f.words()? }
        }
        6 => {
            f.expect(1)?;
            Answer::Clock { ns: f.uint(u64::MAX, "clock")? }
        }
        7 => {
            f.expect(1)?;
            Answer::Random { bytes: f.random()? }
        }
        8 => {
            f.expect(0)?;
            Answer::Done
        }
        9 => {
            f.expect(3)?;
            let status = bits_int(f.uint(u64::from(u32::MAX), "status")?)?;
            let stdout = f.data()?;
            Answer::Spawned { status, stdout, stderr: f.data()? }
        }
        10 => {
            f.expect(1)?;
            Answer::Bridge { reply: f.data()? }
        }
        11 => {
            f.expect(1)?;
            let at: usize = f.narrow(len64(SYS_ERRORS.len() - 1), "error")?;
            Answer::Error(SYS_ERRORS[at])
        }
        tag => return Err(WireError::Tag { tag }),
    };
    f.end(answer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::{DropWith, LinearGuard};

    #[test]
    fn direct_reads_cap_the_whole_body_and_reject_malformed_cbor() {
        let limits = WireLimits { most_frame: 2, ..WireLimits::SHIPPED };
        let hello = &[0x82, 0, 1];
        assert!(matches!(read_call(hello, limits), Err(WireError::Frame { .. })));
        assert!(matches!(read_answer(hello, limits), Err(WireError::Frame { .. })));
        for body in [
            &[0x82, 0][..], &[0x82, 0, 1, 0], &[0x82, 0, 0x40],
            &[0x82, 0x18, 0, 1], &[0x82, 0x18, 24, 0],
        ] {
            assert!(read_call(body, WireLimits::SHIPPED).is_err());
            assert!(read_answer(body, WireLimits::SHIPPED).is_err());
        }
    }

    #[test]
    fn frame_must_fit_prefix_and_previous_output() {
        let limits = WireLimits { most_frame: u32::MAX, ..WireLimits::SHIPPED };
        let start = (usize::MAX >> 1) - 6;
        assert_eq!(frame_size(2, start, limits), Ok(6));
        assert!(frame_size(3, start, limits).is_err());
        let split = split_frame(&u32::MAX.to_be_bytes(), limits).map(|pair| pair.is_none());
        if usize::BITS <= 32 {
            assert!(matches!(split, Err(WireError::Frame { .. })));
        } else {
            assert_eq!(split, Ok(true));
        }
        let small = WireLimits { most_frame: 27, ..limits };
        assert!(byte_reply_fits(23, small));
        assert!(!byte_reply_fits(24, small));
    }

    #[test]
    fn writers_enforce_field_caps_before_appending() {
        let limits = WireLimits { most_name: 1, most_words: 1, most_random: 1, ..WireLimits::SHIPPED };
        let heap = blaze_own::testing::heap().alloc();
        let mut out = LinearGuard::new(Vec::new(), |bytes| bytes.drop_with(heap));
        with alloc = heap {
            write_call(&Call::Args, &mut out, limits).unwrap();
            for call in [
                Call::Rename { from: b"a", to: b"bb" },
                Call::TrackEnv { name: b"v", value: Some(b"xx") },
                Call::Random { len: 2 },
            ] {
                assert!(matches!(write_call(&call, &mut out, limits), Err(WireError::Cbor(_))));
            }
            for answer in [
                Answer::Random { bytes: b"xx" },
                Answer::Value { value: Some(b"xx") },
                Answer::Words { words: Words::new(b"a\0").unwrap() },
            ] {
                assert!(matches!(write_answer(&answer, &mut out, limits), Err(WireError::Cbor(_))));
            }
        }
        assert_eq!(&out[..], &[0, 0, 0, 2, 0x81, 4]);
    }
}
