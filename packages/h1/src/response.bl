//! The response parser: a sans-IO codec fed the response in any pieces ([`Response::feed`] and
//! [`Response::feed_head`], each answering what it took as a [`Fed`]; [`Response::closed`] is its
//! finish, the connection's end), its body appended to the caller's vector as it comes. The head
//! is kept (at most [`Limits::most_head`] bytes, [`Limits::most_headers`] lines); the body is
//! bounded by [`Limits::most_body`] before a byte past it is written, and a chunk-size line by
//! [`Limits::most_chunk_line`].
//!
//! [`State`] records progress through the head, framed body and end. The first error from
//! feeding or closing is terminal. The parser retains its progress for diagnostics, including
//! the status and headers of a response that exceeded the body limit.
//!
//! **Framing** (RFC 9112 section 6.3): no body for a HEAD request, a 204 or a 304; `chunked`
//! when `Transfer-Encoding` says so; `Content-Length` bytes when it says so; else the body ends
//! when the connection does ([`Response::closed`]). A response with both `Content-Length` and
//! `Transfer-Encoding`, repeated `Content-Length`, or a body coding other than `chunked` is
//! refused, never guessed at. Interim responses (1xx but 101) are read past.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{
    Alloc, DropWith, Erased, cap::Vec,
    planted::{NoPlant, Planted},
    replace_linear,
};

use crate::{
    error::{Error, Why},
    out::Out,
    plant::H1Plant,
    request::{Range, is_token},
};

/// How much a response may hold (D165: every cap of the parser is a field here): every field is
/// the caller's choice, and [`Limits::SHIPPED`] is what blaze's own clients ship with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// The most bytes across interim and final heads, and separately across the trailer section.
    pub most_head: u32,
    /// The most header lines per head, and separately in the trailer section.
    pub most_headers: u16,
    /// The most bytes of the body.
    pub most_body: u64,
    /// The most bytes of one chunk-size line, its extensions and CRLF included.
    pub most_chunk_line: u16,
}

impl Limits {
    /// The values blaze's clients ship with: a 64 KiB head of at most 100 lines, a chunk-size
    /// line of at most 4096 bytes, and a body bounded by the caller alone.
    pub const SHIPPED: Limits =
        Limits { most_head: 65_536, most_headers: 100, most_body: u64::MAX, most_chunk_line: 4096 };
}

/// The method of the request a response answers, as far as its framing cares (RFC 9112 section
/// 6.3): the answer to a HEAD request has no body, whatever its head says.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Method {
    /// The request was a HEAD: its answer's body is empty.
    Head,
    /// Any other method: its answer's head frames its body.
    Other,
}

/// What a [`Response`] is made from ([`Response::new`], rule 83).
///
/// A call's named arguments: write it as a literal in the call that takes it (rule 83).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ResponseOpts<A> {
    /// The caps the response is held to.
    pub limits: Limits,
    /// The method of the request it answers.
    pub method: Method,
    /// The allocator for the head, header index and chunk metadata line.
    pub alloc: A,
}

/// What one [`Response::feed`] did: the codec's progress.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fed {
    /// Bytes of this call's input taken. Less than it was given only once the response ended.
    pub consumed: usize,
    pub done: bool,
}

/// The range a `206` says it holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ContentRange {
    pub first: u64,
    pub last: u64,
    /// The whole resource's length, unless the server says `*`.
    pub complete: Option<u64>,
}

/// One header: its name's and value's offsets in the head.
#[derive(Clone, Copy)]
struct Field {
    name: (u32, u32),
    value: (u32, u32),
}

impl Field {
    fn parts(self, head: &[u8]) -> Option<(&[u8], &[u8])> {
        let (Ok(start), Ok(end), Ok(first), Ok(last)) = (
            usize::try_from(self.name.0),
            usize::try_from(self.name.1),
            usize::try_from(self.value.0),
            usize::try_from(self.value.1),
        ) else {
            return None;
        };
        Some((head.get(start..end)?, head.get(first..last)?))
    }
}

/// Non-framing singletons in one head. Only ETag may appear in a trailer.
const SINGLETONS: [(&[u8], Why); 9] = [
    (b"host", Why::HeaderLine),
    (b"range", Why::HeaderLine),
    (b"etag", Why::HeaderLine),
    (b"location", Why::Location),
    (b"content-range", Why::ContentRange),
    (b"content-type", Why::HeaderLine),
    (b"content-location", Why::HeaderLine),
    (b"authorization", Why::HeaderLine),
    (b"proxy-authorization", Why::HeaderLine),
];

#[derive(Default)]
pub(crate) struct Singletons {
    seen: [bool; SINGLETONS.len()],
}

impl Singletons {
    /// Record a header, identifying the repeated singleton on a duplicate.
    pub(crate) fn record(&mut self, name: &[u8]) -> Option<Why> {
        for (&(field, why), slot) in SINGLETONS.iter().zip(self.seen.iter_mut()) {
            if name.eq_ignore_ascii_case(field) {
                return core::mem::replace(slot, true).then_some(why);
            }
        }
        None
    }
}

/// The `x` of a status line's `HTTP/1.x`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Version {
    Http10,
    Http11,
}

/// The head's facts, known once it is whole.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Whole {
    status: u16,
    version: Version,
    /// The `Content-Length` the head gave, whatever framed the body.
    length: Option<u64>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Chunk {
    Size,
    Data { left: u64 },
    DataCr,
    DataLf,
    Trailer { fields: u16, bytes: u32, etag: bool },
}

/// How a whole head says its body is read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Framing {
    Empty,
    Length { left: u64 },
    Chunked(Chunk),
    Close,
}

/// The parser's one state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    /// The head is not yet whole; the line being read starts at `line_start` of the head's bytes.
    Head { line_start: usize },
    /// The head is whole, and the body is being read as `framing` says.
    Body { whole: Whole, framing: Framing },
    /// The response has ended; `framing` is how its body was read, where it stopped.
    Ended { whole: Whole, framing: Framing },
}

/// The response parser: see the module.
pub struct Response<A: Allocator> {
    limits: Limits,
    method: Method,
    /// One allocator for all three buffers, borrowed only during growth and teardown.
    alloc: Erased<A>,
    head: Vec<u8>,
    interim_bytes: usize,
    /// One size or trailer line, reused across chunks. Never contains body data.
    line: Vec<u8>,
    fields: Vec<Field>,
    state: State,
    failure: Option<Error>,
    body: u64,
    taken: u64,
}

impl<A: Allocator> Drop for Response<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        // Pair teardown guards the remaining buffers even if a release unwinds.
        let head = replace_linear(&mut self.head, Vec::new());
        let line = replace_linear(&mut self.line, Vec::new());
        let fields = replace_linear(&mut self.fields, Vec::new());
        (head, (line, fields)).drop_with(self.alloc.handle());
    }
}

impl<A: Allocator + Clone> Response<A> {
    /// The parser `opts` describe: held to `opts.limits`, for the answer to a request of
    /// `opts.method`, its head kept in `opts.alloc`.
    pub fn new(opts: ResponseOpts<A>) -> Response<A> {
        Response {
            limits: opts.limits,
            method: opts.method,
            alloc: Erased::new(opts.alloc),
            head: Vec::new(),
            interim_bytes: 0,
            line: Vec::new(),
            fields: Vec::new(),
            state: State::Head { line_start: 0 },
            failure: None,
            body: 0,
            taken: 0,
        }
    }

    /// A parser held to `limits`, for the answer to a request whose method was HEAD or not.
    ///
    /// Deprecated (C2: a bool parameter is an enum): write
    /// `Response::new(ResponseOpts { limits, method: Method::Head or Method::Other, alloc })`.
    pub fn new_in(limits: Limits, head_request: bool, alloc: A) -> Response<A> {
        let method = if head_request { Method::Head } else { Method::Other };
        Response::new(ResponseOpts { limits, method, alloc })
    }
}

impl<A: Allocator> Response<A> {
    /// Takes what it can of `input`, appending the body's bytes to `out`.
    pub fn feed<O: Out + ?Sized>(&mut self, input: &[u8], out: &mut O) -> Result<Fed, Error> {
        self.feed_planted(input, out, NoPlant)
    }

    /// [`Response::feed`] with its plant seam (D165): `plant` is [`NoPlant`] where it ships and an
    /// [`H1Plant`] under a control.
    pub fn feed_planted<O: Out + ?Sized>(
        &mut self,
        input: &[u8],
        out: &mut O,
        plant: impl Planted<H1Plant>,
    ) -> Result<Fed, Error> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        let mut at = 0;
        let ran = self.run(input, &mut at, out, plant);
        self.progress(at, ran)
    }

    /// Takes the head alone from `input`, interim heads read past, stopping where the body
    /// starts: for a client that reads a body only as fast as its asker takes it. `consumed`
    /// is all of `input` until the head is whole.
    pub fn feed_head(&mut self, input: &[u8]) -> Result<Fed, Error> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        let mut at = 0;
        let mut ran = Ok(());
        while let State::Head { line_start } = self.state {
            match self.head_line(line_start, input, &mut at) {
                Ok(true) => {}
                Ok(false) => break,
                Err(why) => {
                    ran = Err(why);
                    break;
                }
            }
        }
        self.progress(at, ran)
    }

    fn progress(&mut self, at: usize, ran: Result<(), Why>) -> Result<Fed, Error> {
        // Only the diagnostic wire offset saturates. Body counts are checked before output.
        self.taken = self.taken.saturating_add(u64::try_from(at).unwrap_or(u64::MAX));
        if let Err(why) = ran {
            return Err(self.fail(why));
        }
        Ok(Fed { consumed: at, done: self.is_done() })
    }

    fn fail(&mut self, why: Why) -> Error {
        let error = Error { at: self.taken, why };
        self.failure = Some(error);
        error
    }

    /// The head's facts and the body's framing, once the head is whole.
    fn framed(&self) -> Option<(Whole, Framing)> {
        match self.state {
            State::Head { .. } => None,
            State::Body { whole, framing } | State::Ended { whole, framing } => Some((whole, framing)),
        }
    }

    /// The `Content-Length` that frames the body, once the head is whole; none for a body
    /// framed otherwise or for none (a HEAD request's, a 204's, a 304's).
    pub fn content_length(&self) -> Option<u64> {
        match self.framed() {
            Some((whole, Framing::Length { .. })) => whole.length,
            None | Some((_, Framing::Empty | Framing::Close | Framing::Chunked(_))) => None,
        }
    }

    /// Whether the connection can take another request once this response has ended: HTTP/1.1
    /// with no `Connection: close`, or HTTP/1.0 with `Connection: keep-alive`, and a body not
    /// ended by the close (RFC 9112 section 9.3).
    pub fn reusable(&self) -> bool {
        if self.failure.is_some() {
            return false;
        }
        let Some((whole, framing)) = self.framed() else {
            return false;
        };
        let (mut close, mut keep_alive) = (false, false);
        for (name, value) in self.headers() {
            if name.eq_ignore_ascii_case(b"connection") {
                for token in value.split(|&b| b == b',') {
                    let token = strip_trailing_ows(skip_ows(token));
                    close |= token.eq_ignore_ascii_case(b"close");
                    keep_alive |= token.eq_ignore_ascii_case(b"keep-alive");
                }
            }
        }
        let keep = match whole.version {
            Version::Http11 => !close,
            Version::Http10 => keep_alive && !close,
        };
        keep && framing != Framing::Close
    }

    /// The connection ended (the codec's finish): the body ends with it when nothing else
    /// frames it, and is cut short otherwise.
    pub fn closed(&mut self) -> Result<(), Error> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        match self.state {
            State::Ended { .. } => Ok(()),
            State::Body { whole, framing: Framing::Close } => {
                self.state = State::Ended { whole, framing: Framing::Close };
                Ok(())
            }
            State::Head { .. }
            | State::Body { framing: Framing::Empty | Framing::Length { .. } | Framing::Chunked(_), .. } => {
                Err(self.fail(Why::Truncated { body: self.body }))
            }
        }
    }

    /// Whether the response has ended.
    pub fn is_done(&self) -> bool {
        matches!(self.state, State::Ended { .. })
    }

    /// Whether the head is whole (so [`Response::status`] and the headers are known).
    pub fn has_head(&self) -> bool {
        !matches!(self.state, State::Head { .. })
    }

    /// The status, once the head is whole ([`Response::has_head`]); 0 before.
    pub fn status(&self) -> u16 {
        self.framed().map_or(0, |(whole, _)| whole.status)
    }

    /// The first header named `name` (any case), its value trimmed.
    pub fn header(&self, name: &str) -> Option<&[u8]> {
        self.headers().find(|(n, _)| n.eq_ignore_ascii_case(name.as_bytes())).map(|(_, v)| v)
    }

    /// Every header, in order.
    pub fn headers(&self) -> impl Iterator<Item = (&[u8], &[u8])> {
        let head: &[u8] = &self.head;
        self.fields.iter().map_while(move |f| f.parts(head))
    }

    /// Bytes of body so far.
    pub fn body_len(&self) -> u64 {
        self.body
    }

    /// The range this response holds, checked against the range `asked` for: a 206 whose
    /// `Content-Range` starts where asked, ends where asked or at the resource's end, and
    /// whose `Content-Length` (if any) is its length.
    pub fn ranged(&self, asked: Range) -> Result<ContentRange, Error> {
        let fail = |why| Error { at: 0, why };
        let (status, length) = self.framed().map_or((0, None), |(whole, _)| (whole.status, whole.length));
        if status != 206 {
            return Err(fail(Why::RangeStatus { status }));
        }
        let value = self.header("content-range").ok_or(fail(Why::ContentRange))?;
        let got = content_range(value).ok_or(fail(Why::ContentRange))?;
        let mismatch = fail(Why::RangeMismatch { first: got.first, last: got.last });
        let ends_right = match (asked.last, got.complete) {
            (Some(last), Some(complete)) => {
                got.last == last || (got.last < last && got.last.checked_add(1) == Some(complete))
            }
            (Some(last), None) => got.last == last,
            (None, Some(complete)) => got.last.checked_add(1) == Some(complete),
            (None, None) => true,
        };
        if got.first != asked.first || !ends_right {
            return Err(mismatch);
        }
        let span = got.last.checked_sub(got.first).and_then(|n| n.checked_add(1)).ok_or(fail(Why::ContentRange))?;
        if length.is_some_and(|len| len != span)
            || (self.method == Method::Other && (self.body > span || (self.is_done() && self.body != span)))
        {
            return Err(mismatch);
        }
        Ok(got)
    }

    /// One line of the head from `input[*at..]`, the line being read starting at `line_start`
    /// of the head's bytes, the head parsed at its blank line: false when the input ran out
    /// before the line's end.
    fn head_line(&mut self, line_start: usize, input: &[u8], at: &mut usize) -> Result<bool, Why> {
        let most = self.limits.most_head;
        let malformed = if line_start == 0 { Why::StatusLine } else { Why::HeaderLine };
        let limit = usize::try_from(most).map_err(Why::Size)?
            .checked_sub(self.interim_bytes).ok_or(Why::HeadOver { most })?;
        let complete = with alloc = self.alloc.handle() {
            read_line(&mut self.head, input, at, limit, Why::HeadOver { most }, malformed)
        }?;
        if !complete {
            return Ok(false);
        }
        let line = self.head.get(line_start..).ok_or(malformed)?;
        if line == b"\r\n" {
            self.parse_head()?;
        } else {
            self.state = State::Head { line_start: self.head.len() };
        }
        Ok(true)
    }

    fn run<O: Out + ?Sized>(
        &mut self,
        input: &[u8],
        at: &mut usize,
        out: &mut O,
        plant: impl Planted<H1Plant>,
    ) -> Result<(), Why> {
        loop {
            let rest = input.get(*at..).ok_or(Why::AfterEnd)?;
            match self.state {
                State::Ended { .. } => return Ok(()),
                State::Head { line_start } => {
                    if !self.head_line(line_start, input, at)? {
                        return Ok(());
                    }
                }
                State::Body { whole, framing: Framing::Empty } => {
                    self.state = State::Ended { whole, framing: Framing::Empty };
                }
                State::Body { whole, framing: Framing::Length { left } } => {
                    if rest.is_empty() {
                        return Ok(());
                    }
                    let left = self.emit_part(rest, at, left, out)?;
                    let framing = Framing::Length { left };
                    self.state = match left == 0 {
                        true => State::Ended { whole, framing },
                        false => State::Body { whole, framing },
                    };
                }
                State::Body { whole, framing: Framing::Close } => {
                    if whole.status == 205 && !rest.is_empty() {
                        return Err(Why::BodyOver { most: 0 });
                    }
                    self.emit(rest, out)?;
                    *at = input.len();
                    return Ok(());
                }
                State::Body { whole, framing: Framing::Chunked(chunk) } => {
                    if rest.is_empty() {
                        return Ok(());
                    }
                    self.chunk(whole, chunk, input, at, out, plant)?;
                }
            }
        }
    }

    /// Consume at most the remaining length of a fixed body or a data chunk.
    fn emit_part<O: Out + ?Sized>(
        &mut self,
        rest: &[u8],
        at: &mut usize,
        left: u64,
        out: &mut O,
    ) -> Result<u64, Why> {
        let n = rest.len().min(usize::try_from(left).unwrap_or(usize::MAX));
        let bytes = rest.get(..n).ok_or(Why::AfterEnd)?;
        let end = at.checked_add(n).ok_or(Why::AfterEnd)?;
        let remaining = left.checked_sub(u64::try_from(n).map_err(Why::Size)?).ok_or(Why::AfterEnd)?;
        self.emit(bytes, out)?;
        *at = end;
        Ok(remaining)
    }

    fn body_after(&self, amount: u64) -> Result<u64, Why> {
        let most = self.limits.most_body;
        self.body.checked_add(amount).filter(|&n| n <= most).ok_or(Why::BodyOver { most })
    }

    fn emit<O: Out + ?Sized>(&mut self, bytes: &[u8], out: &mut O) -> Result<(), Why> {
        let amount = u64::try_from(bytes.len()).map_err(Why::Size)?;
        let body = self.body_after(amount)?;
        out.try_put(bytes).map_err(Why::Alloc)?;
        self.body = body;
        Ok(())
    }

    /// Advance over chunk data or a single metadata line. The caller guarantees nonempty input.
    fn chunk<O: Out + ?Sized>(
        &mut self,
        whole: Whole,
        chunk: Chunk,
        input: &[u8],
        at: &mut usize,
        out: &mut O,
        plant: impl Planted<H1Plant>,
    ) -> Result<(), Why> {
        let rest = input.get(*at..).ok_or(Why::AfterEnd)?;
        let next = match chunk {
            Chunk::Data { left } => {
                let left = self.emit_part(rest, at, left, out)?;
                match left == 0 {
                    true => Chunk::DataCr,
                    false => Chunk::Data { left },
                }
            }
            Chunk::Size => {
                if *at == 0 && plant.has(H1Plant::SizeLineRestarts) {
                    self.line.clear();
                }
                let most = self.limits.most_chunk_line;
                let over = Why::ChunkLineOver { most };
                let complete = with alloc = self.alloc.handle() {
                    read_line(&mut self.line, input, at, usize::from(most), over, Why::ChunkSize)
                }?;
                if !complete {
                    return Ok(());
                }
                let left = chunk_size(self.line.strip_suffix(b"\r\n").ok_or(Why::ChunkSize)?)?;
                if whole.status == 205 && left != 0 {
                    return Err(Why::BodyOver { most: 0 });
                }
                self.body_after(left)?;
                self.line.clear();
                if left == 0 {
                    Chunk::Trailer { fields: 0, bytes: 0, etag: self.header("etag").is_some() }
                } else {
                    Chunk::Data { left }
                }
            }
            Chunk::DataCr if rest.first() == Some(&b'\r') => {
                *at = at.checked_add(1).ok_or(Why::ChunkEnd)?;
                Chunk::DataLf
            }
            Chunk::DataLf if rest.first() == Some(&b'\n') => {
                *at = at.checked_add(1).ok_or(Why::ChunkEnd)?;
                Chunk::Size
            }
            Chunk::DataCr | Chunk::DataLf => return Err(Why::ChunkEnd),
            Chunk::Trailer { fields, bytes, etag } => {
                let most = self.limits.most_head;
                let room = most.checked_sub(bytes).ok_or(Why::HeadOver { most })?;
                let limit = usize::try_from(room).map_err(Why::Size)?;
                let complete = with alloc = self.alloc.handle() {
                    read_line(&mut self.line, input, at, limit, Why::HeadOver { most }, Why::HeaderLine)
                }?;
                if !complete {
                    return Ok(());
                }
                if self.line.len() == 2 {
                    self.state = State::Ended { whole, framing: Framing::Chunked(chunk) };
                    return Ok(());
                }
                if fields >= self.limits.most_headers {
                    return Err(Why::HeadersOver { most: self.limits.most_headers });
                }
                let (name, _) = field_parts(self.line.strip_suffix(b"\r\n").ok_or(Why::HeaderLine)?)?;
                let is_etag = name.eq_ignore_ascii_case(b"etag");
                let forbidden: &[&[u8]] = &[
                    b"content-length", b"transfer-encoding", b"connection", b"trailer", b"upgrade",
                    b"content-encoding", b"te", b"expect", b"if-match", b"if-none-match",
                    b"if-modified-since", b"if-unmodified-since", b"if-range",
                ];
                if (is_etag && etag)
                    || (!is_etag && SINGLETONS.iter().any(|(field, _)| name.eq_ignore_ascii_case(field)))
                    || forbidden.iter().any(|field| name.eq_ignore_ascii_case(field))
                {
                    return Err(Why::HeaderLine);
                }
                let line_len = u32::try_from(self.line.len()).map_err(Why::Size)?;
                let bytes = bytes.checked_add(line_len).ok_or(Why::HeadOver { most })?;
                self.line.clear();
                let fields = fields.checked_add(1).ok_or(Why::HeadersOver { most: self.limits.most_headers })?;
                Chunk::Trailer { fields, bytes, etag: etag || is_etag }
            }
        };
        self.state = State::Body { whole, framing: Framing::Chunked(next) };
        Ok(())
    }

    /// The whole head parsed, and the body's framing chosen.
    fn parse_head(&mut self) -> Result<(), Why> {
        self.fields.clear();
        let head: &[u8] = &self.head;
        let mut lines = head.split_inclusive(|&b| b == b'\n');
        let first = lines.next().ok_or(Why::StatusLine)?;
        let (version, status) = status_line(first.strip_suffix(b"\r\n").ok_or(Why::StatusLine)?)?;
        let most = self.limits.most_head;
        let field_offset = |n: usize| u32::try_from(n).map_err(Why::Size);
        let mut offset = first.len();
        for raw_line in lines {
            let start = offset;
            offset = offset.checked_add(raw_line.len()).ok_or(Why::HeadOver { most })?;
            let line = raw_line.strip_suffix(b"\r\n").ok_or(Why::HeaderLine)?;
            if line.is_empty() {
                break;
            }
            if self.fields.len() >= usize::from(self.limits.most_headers) {
                return Err(Why::HeadersOver { most: self.limits.most_headers });
            }
            let (name, raw) = field_parts(line)?;
            let colon = start.checked_add(name.len()).ok_or(Why::HeaderLine)?;
            // read_line permits only SP and HTAB among ASCII whitespace in the value.
            let trimmed = skip_ows(raw);
            let lead = raw.len().checked_sub(trimmed.len()).ok_or(Why::HeaderLine)?;
            let v0 = colon.checked_add(1).and_then(|n| n.checked_add(lead)).ok_or(Why::HeaderLine)?;
            let v1 = v0.checked_add(strip_trailing_ows(trimmed).len()).ok_or(Why::HeaderLine)?;
            let field = Field {
                name: (field_offset(start)?, field_offset(colon)?),
                value: (field_offset(v0)?, field_offset(v1)?),
            };
            with alloc = self.alloc.handle() {
                self.fields.try_push(field).map_err(|refused| Why::Alloc(refused.why))?;
            }
        }
        if status == 101 {
            return Err(Why::Switching);
        }
        let (framing, length) = self.framing(version, status)?;
        if status < 200 {
            // An interim response: the real one follows.
            self.interim_bytes = self.interim_bytes.checked_add(self.head.len()).ok_or(Why::HeadOver { most })?;
            self.head.clear();
            self.fields.clear();
            self.state = State::Head { line_start: 0 };
            return Ok(());
        }
        let whole = Whole { status, version, length };
        self.state = match framing {
            Framing::Empty | Framing::Length { left: 0 } => State::Ended { whole, framing },
            Framing::Length { .. } | Framing::Chunked(_) | Framing::Close => State::Body { whole, framing },
        };
        // The bound is told after the head is recorded, so a refused head still says what it
        // answered (`status`, the headers): a ranged request's 404 with a body longer than the
        // range is named by its status (bstd requests.rs `read_answer`), not by a zero.
        if let Framing::Length { left } = framing {
            if left > self.limits.most_body {
                return Err(Why::BodyOver { most: self.limits.most_body });
            }
        }
        Ok(())
    }

    /// How the body of a response of `status` is framed, and the `Content-Length` its head gave.
    fn framing(&self, version: Version, status: u16) -> Result<(Framing, Option<u64>), Why> {
        let forbidden = status < 200 || status == 204;
        let empty = self.method == Method::Head || forbidden || status == 304;
        let mut metadata_chunked = None;
        let mut coding: Option<&[u8]> = None;
        let mut length: Option<u64> = None;
        let mut seen = Singletons::default();
        for field in self.fields.iter() {
            let (name, value) = field.parts(&self.head).ok_or(Why::HeaderLine)?;
            if name.eq_ignore_ascii_case(b"transfer-encoding") {
                if empty {
                    metadata_chunked = check_coding_metadata(value, metadata_chunked)?;
                } else if coding.is_some() {
                    return Err(Why::TransferEncoding);
                }
                coding = Some(value);
            } else if name.eq_ignore_ascii_case(b"content-length") {
                let n = digits(value).ok_or(Why::ContentLength)?;
                if length.is_some() || (status == 205 && n != 0) {
                    return Err(Why::ContentLength);
                }
                length = Some(n);
            } else if let Some(why) = seen.record(name) {
                return Err(why);
            }
        }
        if let Some(coding) = coding {
            if length.is_some() {
                return Err(Why::LengthAndChunked);
            }
            // On HEAD and 304 the coding describes a hypothetical GET body (RFC 9112 §6.1).
            // No decoder is needed, but conflicting framing remains an error.
            if forbidden || version == Version::Http10
                || (empty && metadata_chunked.is_none())
                || (!empty && !coding.eq_ignore_ascii_case(b"chunked"))
            {
                return Err(Why::TransferEncoding);
            }
        }
        if forbidden && length.is_some() {
            return Err(Why::ContentLength);
        }
        let framing = if empty {
            Framing::Empty
        } else if coding.is_some() {
            Framing::Chunked(Chunk::Size)
        } else if let Some(left) = length {
            Framing::Length { left }
        } else {
            Framing::Close
        };
        Ok((framing, length))
    }
}

/// Append through the first CRLF. Only HTAB is allowed among ASCII controls within a line.
/// Inspect only new bytes and at most one saved CR.
/// Never search the rest of a large input after the section budget runs out.
fn read_line(
    buf: &mut Vec<u8>,
    input: &[u8],
    at: &mut usize,
    limit: usize,
    over: Why,
    malformed: Why,
) -> Result<bool, Why> using alloc: Alloc<'_> {
    let input = input.get(*at..).ok_or(malformed)?;
    let room = limit.checked_sub(buf.len()).ok_or(over)?;
    let mut cr = buf.last() == Some(&b'\r');
    for (i, &byte) in input.iter().take(room).enumerate() {
        if cr != (byte == b'\n') {
            *at = at.checked_add(i).ok_or(over)?;
            return Err(malformed);
        }
        if cr {
            let line = input.get(..=i).ok_or(malformed)?;
            let end = at.checked_add(line.len()).ok_or(over)?;
            buf.try_extend_from_slice(line).map_err(Why::Alloc)?;
            *at = end;
            return Ok(true);
        }
        cr = byte == b'\r';
        if !cr && !field_byte(byte) {
            *at = at.checked_add(i).ok_or(over)?;
            return Err(malformed);
        }
    }
    if input.len() > room {
        *at = at.checked_add(room).ok_or(over)?;
        return Err(over);
    }
    let end = at.checked_add(input.len()).ok_or(over)?;
    buf.try_extend_from_slice(input).map_err(Why::Alloc)?;
    *at = end;
    Ok(false)
}

pub(crate) fn field_byte(byte: u8) -> bool {
    byte == b'\t' || (byte >= b' ' && byte != 0x7f)
}

fn field_parts(line: &[u8]) -> Result<(&[u8], &[u8]), Why> {
    let colon = line.iter().position(|&b| b == b':').ok_or(Why::HeaderLine)?;
    let name = line.get(..colon).ok_or(Why::HeaderLine)?;
    let raw = line.get(colon..).and_then(|s| s.strip_prefix(b":")).ok_or(Why::HeaderLine)?;
    if !is_token(name) {
        return Err(Why::HeaderLine);
    }
    Ok((name, raw))
}

fn skip_ows(mut rest: &[u8]) -> &[u8] {
    while let [b' ' | b'\t', tail @ ..] = rest {
        rest = tail;
    }
    rest
}

fn strip_trailing_ows(mut rest: &[u8]) -> &[u8] {
    while let [prefix @ .., b' ' | b'\t'] = rest {
        rest = prefix;
    }
    rest
}

fn take_token(rest: &[u8]) -> Option<(&[u8], &[u8])> {
    let end = rest.iter().position(|&b| matches!(b, b',' | b';' | b'=' | b' ' | b'\t')).unwrap_or(rest.len());
    let (token, tail) = rest.get(..end).zip(rest.get(end..))?;
    is_token(token).then_some((token, tail))
}

/// Both chunk extensions and transfer parameters allow a token or quoted-string.
/// read_line already excluded controls other than HTAB, including in quoted-pairs.
fn after_value(input: &[u8]) -> Option<&[u8]> {
    let Some(mut quoted) = input.strip_prefix(b"\"") else {
        return take_token(input).map(|(_, tail)| tail);
    };
    loop {
        if let Some(tail) = quoted.strip_prefix(b"\"") {
            return Some(tail);
        }
        let pair = quoted.strip_prefix(b"\\").unwrap_or(quoted);
        quoted = pair.get(1..)?;
    }
}

/// HEAD and 304 can describe codings we cannot decode. A comma inside a quoted
/// parameter is data. Across field lines, None means no coding yet and Some(true)
/// means chunked ended the list. The head limit bounds ignored empty elements.
fn check_coding_metadata(mut rest: &[u8], mut chunked: Option<bool>) -> Result<Option<bool>, Why> {
    loop {
        rest = skip_ows(rest);
        while let Some(tail) = rest.strip_prefix(b",") {
            rest = skip_ows(tail);
        }
        if rest.is_empty() {
            return Ok(chunked);
        }
        if chunked == Some(true) {
            return Err(Why::TransferEncoding);
        }
        let (coding, tail) = take_token(rest).ok_or(Why::TransferEncoding)?;
        rest = skip_ows(tail);
        chunked = Some(coding.eq_ignore_ascii_case(b"chunked"));
        if chunked == Some(true) && rest.starts_with(b";") {
            return Err(Why::TransferEncoding);
        }
        while let Some(param) = rest.strip_prefix(b";") {
            let (_, tail) = take_token(skip_ows(param)).ok_or(Why::TransferEncoding)?;
            let raw = skip_ows(tail).strip_prefix(b"=").ok_or(Why::TransferEncoding)?;
            rest = skip_ows(after_value(skip_ows(raw)).ok_or(Why::TransferEncoding)?);
        }
        if rest.is_empty() {
            return Ok(chunked);
        }
        rest = rest.strip_prefix(b",").ok_or(Why::TransferEncoding)?;
    }
}

/// RFC 9112 §7.1.1 permits whitespace around separators, not after the last extension.
fn chunk_size(line: &[u8]) -> Result<u64, Why> {
    let mut value = 0u64;
    let mut rest = line;
    // The line budget bounds leading zeroes. Checked arithmetic bounds the value.
    while let [byte, tail @ ..] = rest {
        let Some(digit) = char::from(*byte).to_digit(16) else {
            break;
        };
        value = value.checked_mul(16).and_then(|n| n.checked_add(u64::from(digit))).ok_or(Why::ChunkSize)?;
        rest = tail;
    }
    if rest.len() == line.len() {
        return Err(Why::ChunkSize);
    }
    while !rest.is_empty() {
        let name = skip_ows(rest).strip_prefix(b";").ok_or(Why::ChunkSize)?;
        let (_, tail) = take_token(skip_ows(name)).ok_or(Why::ChunkSize)?;
        rest = tail;
        if let Some(raw) = skip_ows(rest).strip_prefix(b"=") {
            rest = after_value(skip_ows(raw)).ok_or(Why::ChunkSize)?;
        }
    }
    Ok(value)
}

/// `HTTP/1.x NNN reason`: the version, and the status.
fn status_line(line: &[u8]) -> Result<(Version, u16), Why> {
    let rest = line.strip_prefix(b"HTTP/1.").ok_or(Why::StatusLine)?;
    let [minor @ (b'0' | b'1'), b' ', a @ b'1'..=b'5', b, c, b' ', ..] = rest else {
        return Err(Why::StatusLine);
    };
    let code = digits(&[*a, *b, *c]).ok_or(Why::StatusLine)?;
    let version = if *minor == b'1' { Version::Http11 } else { Version::Http10 };
    Ok((version, u16::try_from(code).map_err(Why::Size)?))
}

/// Decimal digits only, including all representable 20-digit lengths.
fn digits(value: &[u8]) -> Option<u64> {
    if value.is_empty() {
        return None;
    }
    let mut n = 0u64;
    for &byte in value {
        if !byte.is_ascii_digit() {
            return None;
        }
        n = n.checked_mul(10)?.checked_add(u64::from(byte.checked_sub(b'0')?))?;
    }
    Some(n)
}

/// `bytes first-last/complete` (or `/*`).
fn content_range(value: &[u8]) -> Option<ContentRange> {
    if !value.get(..6)?.eq_ignore_ascii_case(b"bytes ") {
        return None;
    }
    let mut parts = value.get(6..)?.splitn(2, |&b| b == b'/');
    let mut span = parts.next()?.splitn(2, |&b| b == b'-');
    let first = digits(span.next()?)?;
    let last = digits(span.next()?)?;
    let complete = match parts.next()? {
        b"*" => None,
        n => Some(digits(n)?),
    };
    if last < first || complete.is_some_and(|c| last >= c) {
        return None;
    }
    Some(ContentRange { first, last, complete })
}
