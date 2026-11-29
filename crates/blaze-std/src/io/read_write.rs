//! Bytes read and written in order over bstd's streams: std's `io::{Read, Write, BufRead}`,
//! as two traits and one buffered reader, every wait under the caller's [`Cx`] (its deadline,
//! its cancellation, its span), every buffer the caller's.
//!
//! | std | here | over |
//! |---|---|---|
//! | `Read::read` | [`ReadSome::read_some`] | `&Conn`, `&In`, [`FileCursor`], [`BufReader`] |
//! | `Write::write_all`, `Write::flush` | [`WriteAll::write_all`], [`WriteAll::flush_held`] | `&Conn`, `&Out`, [`FileAppend`] |
//! | `BufReader::new(r)` | [`BufReader::try_new`] over a buffer the caller lends | any [`ReadSome`] |
//! | `BufRead::fill_buf`, `consume`, `read_until`, `read_line` | [`BufReader::fill`], [`BufReader::consume`], [`BufReader::read_until`], [`BufReader::read_line`] | |
//!
//! What std decides and these do not:
//!
//! - **No hidden buffer, no hidden allocation.** A [`BufReader`]'s buffer is a slice its caller
//!   lends (a frame's, a stack array): its size is the caller's, and nothing grows. What a
//!   read appends to ([`BufReader::read_until`]) is the caller's [`Bytes`], in the caller's
//!   frame, and a line longer than the caller's bound is a refusal ([`BufError::TooLong`]),
//!   never an unbounded read.
//! - **A file has no cursor of its own.** bstd's [`File`] reads and writes at positions; a
//!   stream over one says where it starts ([`FileCursor`]) or that it appends, and how durably
//!   ([`FileAppend`]'s [`Unsynced`]: the device is never waited for through these traits;
//!   [`File::flush`] is that wait, called by name).
//! - **Flushing is not syncing.** [`WriteAll::flush_held`] hands over what a writer holds back
//!   (an [`Out`]'s world buffer); it never waits for a disk. Named so it is not read as
//!   [`File::flush`], which does.
//! - **Each error is its stream's own** ([`FsError`], [`NetError`], [`InError`],
//!   [`OutError`]): the trait's `Error` is the source's type, never a catch-all `io::Error`.
//!
//! **The core is sans-IO.** The buffered reader's window ([`Window`]: which lent bytes are
//! held, where the next read goes, where a byte is found) takes no `Cx` and no capability; the
//! reader is the thin driver that feeds it what [`ReadSome::read_some`] brings.

use blaze_text::{Put, PutDisplay as _, Show, Writes as _};

use crate::{
    Stopped,
    cx::Cx,
    fs::{File, FsError, ReadWrite, Rights, Unsynced},
    input::{In, InError},
    mem::Bytes,
    net::{Conn, NetError},
    out::{Out, OutError},
};

/// A source of bytes read in order (std's `io::Read`).
pub trait ReadSome {
    /// The source's own error, naming it.
    type Error;

    /// Up to `into.len()` bytes into the front of `into`, waiting under `cx` for at least one;
    /// how many. `0` is the end of the source, or an empty `into`. The cost is the source's: one
    /// effect a call for the streams of the world, a copy out of held bytes for a
    /// [`BufReader`].
    fn read_some(&mut self, cx: &Cx, into: &mut [u8]) -> Result<usize, Self::Error>;
}

/// A sink of bytes written in order (std's `io::Write`).
pub trait WriteAll {
    /// The sink's own error, naming it.
    type Error;

    /// Every byte of `bytes`, in order, or the error that stopped them: all or an error, as
    /// std.md's second rule says (a sink that may take less says how much by its own call).
    fn write_all(&mut self, cx: &Cx, bytes: &[u8]) -> Result<(), Self::Error>;

    /// What this sink holds back handed on now (an [`Out`]'s world buffer, written); nothing for
    /// a sink that holds nothing. Never a wait for a disk: that is [`File::flush`].
    fn flush_held(&mut self, cx: &Cx) -> Result<(), Self::Error>;
}

/// A connection's received bytes: each call one receive ([`Conn::read_into`], waited for),
/// `0` once the peer hung up. A byte limit on the connection's `Net` applies as there.
impl ReadSome for &Conn {
    type Error = NetError;

    fn read_some(&mut self, cx: &Cx, into: &mut [u8]) -> Result<usize, NetError> {
        let conn: &Conn = self;
        conn.read_into(into).wait(cx)
    }
}

/// Every byte sent ([`Conn::send_all`]); a connection holds nothing back, so `flush_held` is
/// nothing.
impl WriteAll for &Conn {
    type Error = NetError;

    fn write_all(&mut self, cx: &Cx, bytes: &[u8]) -> Result<(), NetError> {
        self.send_all(cx, bytes)
    }

    fn flush_held(&mut self, _cx: &Cx) -> Result<(), NetError> {
        Ok(())
    }
}

/// Standard input: each call one read ([`In::read_into`], waited for), `0` once it ended.
impl ReadSome for &In {
    type Error = InError;

    fn read_some(&mut self, cx: &Cx, into: &mut [u8]) -> Result<usize, InError> {
        let input: &In = self;
        input.read_into(into).wait(cx)
    }
}

/// The stream's bytes, appended to its world's buffer ([`Out::write_all`]) and written as the
/// out module says; `flush_held` is [`Out::flush`].
impl WriteAll for &Out {
    type Error = OutError;

    fn write_all(&mut self, cx: &Cx, bytes: &[u8]) -> Result<(), OutError> {
        let out: &Out = self;
        out.write_all(cx, bytes)
    }

    fn flush_held(&mut self, cx: &Cx) -> Result<(), OutError> {
        let out: &Out = self;
        out.flush(cx)
    }
}

/// A file read in order from a position: std's `File` as a `Read`, with the cursor a value of
/// its own. Each [`ReadSome::read_some`] is one positional read ([`File::read_into`], waited
/// for) at the cursor, which moves by what it read; `0` at the end of the file.
pub struct FileCursor<'f, P: Rights> {
    file: &'f File<P>,
    at: u64,
}

impl<'f, P: Rights> FileCursor<'f, P> {
    /// A cursor over `file` at byte `at` (std's `seek(SeekFrom::Start(at))`). Free.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn at(file: &'f File<P>, at: u64) -> FileCursor<'f, P> {
        FileCursor { file, at }
    }

    /// Where the next read starts.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn position(&self) -> u64 {
        self.at
    }
}

impl<P: Rights> ReadSome for FileCursor<'_, P> {
    type Error = FsError;

    fn read_some(&mut self, cx: &Cx, into: &mut [u8]) -> Result<usize, FsError> {
        let read = self.file.read_into(into, self.at).wait(cx)?;
        self.at += read as u64;
        Ok(read)
    }
}

/// A file written in order at its end: std's `File` opened to append, as a `Write`. Each
/// [`WriteAll::write_all`] is one [`File::append_unsynced`] with the [`Unsynced`] its maker
/// chose; nothing is held back (`flush_held` is nothing), and nothing waits for the device:
/// the file's [`File::flush`], or its close, is that, called by name.
pub struct FileAppend<'f> {
    file: &'f File<ReadWrite>,
    unsynced: Unsynced,
}

impl<'f> FileAppend<'f> {
    /// Appends to `file`, each with `unsynced` (`Unsynced::No`: nothing asked of the device;
    /// `Unsynced::Started`: write-back begun after each). Free.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn to(file: &'f File<ReadWrite>, unsynced: Unsynced) -> FileAppend<'f> {
        FileAppend { file, unsynced }
    }
}

impl WriteAll for FileAppend<'_> {
    type Error = FsError;

    fn write_all(&mut self, cx: &Cx, bytes: &[u8]) -> Result<(), FsError> {
        self.file.append_unsynced(cx, bytes, self.unsynced)
    }

    fn flush_held(&mut self, _cx: &Cx) -> Result<(), FsError> {
        Ok(())
    }
}

/// A buffered reader's window over the bytes it was lent: which are held (read and not yet
/// taken), and where the next read goes. A sans-IO core: it reads nothing itself.
struct Window<'b> {
    buf: &'b mut [u8],
    start: usize,
    end: usize,
}

impl Window<'_> {
    /// The bytes read and not yet taken.
    fn held(&self) -> &[u8] {
        &self.buf[self.start..self.end]
    }

    /// The first `n` held bytes taken. More than are held is the caller's bug, named.
    fn consume(&mut self, n: usize) {
        let held = self.end - self.start;
        assert!(n <= held, "bstd::io BufReader::consume of {n} bytes, and {held} are held: a caller's bug");
        self.start += n;
        if self.start == self.end {
            self.start = 0;
            self.end = 0;
        }
    }

    /// Where the next read goes: everything after what is held, the held bytes first moved to
    /// the front (one copy of what is held, only when some were taken before).
    fn room(&mut self) -> &mut [u8] {
        if self.start > 0 {
            self.buf.copy_within(self.start..self.end, 0);
            self.end -= self.start;
            self.start = 0;
        }
        &mut self.buf[self.end..]
    }

    /// `n` bytes were read into [`Window::room`].
    fn filled(&mut self, n: usize) {
        let room = self.buf.len() - self.end;
        assert!(n <= room, "bstd::io BufReader: a read of {n} bytes into {room} of room: a source's bug");
        self.end += n;
    }
}

/// What [`BufReader::try_new`] takes.
#[blaze::args]
pub struct BufReaderOpts<'b, R> {
    /// The source read from.
    pub inner: R,
    /// The buffer reads go into: its length is the most one read asks for. Lent for the
    /// reader's life; nothing is allocated.
    pub buf: &'b mut [u8],
}

/// [`BufReader::try_new`] was lent an empty buffer, which no read could go into.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct EmptyBuffer;

impl Show for EmptyBuffer {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("bstd::io BufReader::try_new: an empty buffer, which no read can go into");
    }
}

/// The bounds of one [`BufReader::read_until`].
#[blaze::args]
pub struct Until {
    /// The byte that ends the read; it is appended too.
    pub byte: u8,
    /// The most bytes appended, `byte` included: one more is [`BufError::TooLong`].
    pub most: usize,
}

/// Why a [`BufReader::read_until`] stopped short.
pub enum BufError<E> {
    /// The source's error.
    Read(E),
    /// The caller's [`Bytes`] had no room ([`Stopped::OutOfMemory`] naming its arena).
    Full(Stopped),
    /// `most` bytes were appended and `byte` had not come: the bytes appended stay appended,
    /// and the reader holds what follows them.
    TooLong { most: usize },
}

impl<E: Show> Show for BufError<E> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("bstd::io BufReader::read_until: ");
        match self {
            BufError::Read(error) => {
                out.show(error);
            }
            BufError::Full(stopped) => {
                // `Stopped` has no `Show` yet: its `Display`, by the named costly path.
                out.str("the caller's bytes are full: ").put_display(stopped);
            }
            BufError::TooLong { most } => {
                out.str("no end byte within the bound of ").int(*most).str(" bytes");
            }
        }
    }
}

/// A source read through a buffer its caller lends (std's `BufReader` and `BufRead`): a
/// small read is served from what one larger read brought. Each read of the source asks for at
/// most the buffer's length; a [`ReadSome::read_some`] into a slice at least as long as the
/// buffer, with nothing held, reads straight into it, with no copy.
pub struct BufReader<'b, R> {
    inner: R,
    window: Window<'b>,
}

impl<'b, R: ReadSome> BufReader<'b, R> {
    /// `opts.inner` read through `opts.buf`. Free. An empty buffer is [`EmptyBuffer`].
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn try_new(opts: BufReaderOpts<'b, R>) -> Result<BufReader<'b, R>, EmptyBuffer> {
        let BufReaderOpts { inner, buf } = opts;
        if buf.is_empty() {
            return Err(EmptyBuffer);
        }
        Ok(BufReader { inner, window: Window { buf, start: 0, end: 0 } })
    }

    /// The bytes held, reading once into the buffer when none are (std's `fill_buf`): empty
    /// only at the end of the source. Take some with [`BufReader::consume`].
    pub fn fill(&mut self, cx: &Cx) -> Result<&[u8], R::Error> {
        if self.window.held().is_empty() {
            let read = self.inner.read_some(cx, self.window.room())?;
            self.window.filled(read);
        }
        Ok(self.window.held())
    }

    /// The first `n` held bytes taken (std's `consume`). More than are held panics, naming it:
    /// a caller's bug (std's quietly takes what there is).
    pub fn consume(&mut self, n: usize) {
        self.window.consume(n);
    }

    /// The bytes held now, read nothing.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn held(&self) -> &[u8] {
        self.window.held()
    }

    /// The bytes up to and including the first `until.byte`, appended to `into`; how many.
    /// Fewer, without the byte, at the end of the source; `0` at the end. Bounded by
    /// `until.most` ([`BufError::TooLong`]) and by `into`'s arena ([`BufError::Full`]). Each
    /// read of the source is one [`ReadSome::read_some`] of at most the buffer's length, under
    /// `cx`; finding the byte is one scan of what each read brought.
    pub fn read_until(&mut self, cx: &Cx, until: Until, into: &mut Bytes<'_>) -> Result<usize, BufError<R::Error>> {
        let Until { byte, most } = until;
        let mut appended = 0;
        loop {
            let held = self.fill(cx).map_err(BufError::Read)?;
            if held.is_empty() {
                return Ok(appended);
            }
            let (take, found) = match held.iter().position(|&each| each == byte) {
                Some(at) => (at + 1, true),
                None => (held.len(), false),
            };
            if appended + take > most {
                let room = most - appended;
                into.try_extend(&held[..room]).map_err(BufError::Full)?;
                self.window.consume(room);
                return Err(BufError::TooLong { most });
            }
            into.try_extend(&held[..take]).map_err(BufError::Full)?;
            self.window.consume(take);
            appended += take;
            if found {
                return Ok(appended);
            }
        }
    }

    /// [`BufReader::read_until`] a line feed: one line, its `\n` kept (std's `read_line`, as
    /// bytes: whether they are text is the caller's to check, once).
    pub fn read_line(&mut self, cx: &Cx, most: usize, into: &mut Bytes<'_>) -> Result<usize, BufError<R::Error>> {
        self.read_until(cx, Until { byte: b'\n', most }, into)
    }

    /// The source back, with the bytes read from it and not taken (std's `into_inner` loses
    /// those; here they are handed over).
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn into_parts(self) -> Unread<'b, R> {
        let BufReader { inner, window } = self;
        let Window { buf, start, end } = window;
        Unread { inner, held: &buf[start..end] }
    }
}

/// What [`BufReader::into_parts`] gives: the source, and what was read from it and not taken.
pub struct Unread<'b, R> {
    pub inner: R,
    pub held: &'b [u8],
}

/// Held bytes first; a read into a slice at least as long as the buffer, with nothing held,
/// goes straight to the source.
impl<R: ReadSome> ReadSome for BufReader<'_, R> {
    type Error = R::Error;

    fn read_some(&mut self, cx: &Cx, into: &mut [u8]) -> Result<usize, R::Error> {
        if self.window.held().is_empty() && into.len() >= self.window.buf.len() {
            return self.inner.read_some(cx, into);
        }
        let held = self.fill(cx)?;
        let n = held.len().min(into.len());
        into[..n].copy_from_slice(&held[..n]);
        self.window.consume(n);
        Ok(n)
    }
}

/// Known answers on the simulation: a file read through a reader of every small buffer size
/// gives its bytes back whole and its lines one by one, the cursor and the appender move as
/// they say, and a line longer than its bound is refused, naming the bound.
#[cfg(test)]
mod tests {
    use core::time::Duration;

    use super::{BufError, BufReader, BufReaderOpts, FileAppend, FileCursor, ReadSome, Until, WriteAll};
    use crate::{
        fs::{Content, Durable, Unsynced},
        io::Io,
        mem::{Bytes, TASK_FRAME},
        path::Path,
    };

    const TEXT: &[u8] = b"first line\n\nthird, longer than any buffer here\nlast, no feed";

    fn path(raw: &str) -> Path {
        match Path::new(raw) {
            Ok(path) => path,
            Err(_) => panic!("a test's path is relative and plain"),
        }
    }

    #[test]
    fn a_buffered_file_reads_back_whole_and_by_line() {
        let io = Io::sim(11);
        let Ok(cx) = io.cx(Duration::from_secs(600), TASK_FRAME) else { panic!("a test's root frame") };
        let Ok(fs) = io.need_fs() else { panic!("Io::sim offers fs") };
        let dir = fs.root();
        let at = path("lines.txt");
        if dir.publish_synced(&cx, &at, Content::bytes(TEXT)).is_err() {
            panic!("the simulated disk takes a publish");
        }
        let Ok(file) = dir.open_read(&cx, &at) else { panic!("the published file opens") };
        for size in 1..=7usize {
            let mut lent = [0u8; 7];
            let Ok(mut reader) = BufReader::try_new(BufReaderOpts { inner: FileCursor::at(&file, 0), buf: &mut lent[..size] }) else {
                panic!("a lent buffer of {size} bytes");
            };
            let mut lines = Bytes::new_in(cx.frame(), "bstd::io read_write test lines");
            let mut each = std::vec::Vec::new();
            loop {
                let before = lines.len();
                match reader.read_line(&cx, 1 << 10, &mut lines) {
                    Ok(0) => break,
                    Ok(n) => each.push(lines.as_slice()[before..before + n].to_vec()),
                    Err(_) => panic!("a line within its bound reads"),
                }
            }
            assert_eq!(lines.as_slice(), TEXT, "buffer of {size}: the lines are the file");
            let want: std::vec::Vec<std::vec::Vec<u8>> = TEXT.split_inclusive(|&b| b == b'\n').map(<[u8]>::to_vec).collect();
            assert_eq!(each, want, "buffer of {size}: each line once, its feed kept");
            assert_eq!(reader.into_parts().inner.position(), TEXT.len() as u64);
        }
    }

    #[test]
    fn a_line_past_its_bound_is_refused_and_the_rest_is_held() {
        let io = Io::sim(12);
        let Ok(cx) = io.cx(Duration::from_secs(600), TASK_FRAME) else { panic!("a test's root frame") };
        let Ok(fs) = io.need_fs() else { panic!("Io::sim offers fs") };
        let dir = fs.root();
        let at = path("long.txt");
        if dir.publish_synced(&cx, &at, Content::bytes(TEXT)).is_err() {
            panic!("the simulated disk takes a publish");
        }
        let Ok(file) = dir.open_read(&cx, &at) else { panic!("the published file opens") };
        let mut lent = [0u8; 4];
        let Ok(mut reader) = BufReader::try_new(BufReaderOpts { inner: FileCursor::at(&file, 0), buf: &mut lent }) else {
            panic!("a lent buffer");
        };
        let mut into = Bytes::new_in(cx.frame(), "bstd::io read_write test bound");
        match reader.read_until(&cx, Until { byte: b'\n', most: 5 }, &mut into) {
            Err(BufError::TooLong { most: 5 }) => {}
            _ => panic!("a line of 11 bytes under a bound of 5 is refused, naming the bound"),
        }
        assert_eq!(into.as_slice(), b"first", "what was appended stays");
        let mut rest = [0u8; 16];
        let Ok(n) = reader.read_some(&cx, &mut rest) else { panic!("the reader goes on") };
        assert!(n > 0 && TEXT[5..].starts_with(&rest[..n]), "the bytes after the bound come next");
        assert!(BufReader::try_new(BufReaderOpts { inner: FileCursor::at(&file, 0), buf: &mut [] }).is_err(), "an empty buffer is refused");
    }

    #[test]
    fn an_appender_writes_in_order_at_the_end() {
        let io = Io::sim(13);
        let Ok(cx) = io.cx(Duration::from_secs(600), TASK_FRAME) else { panic!("a test's root frame") };
        let Ok(fs) = io.need_fs() else { panic!("Io::sim offers fs") };
        let dir = fs.root();
        let at = path("log.txt");
        let Ok(file) = dir.create(&cx, &at) else { panic!("a file is made") };
        let mut append = FileAppend::to(&file, Unsynced::No);
        let wrote = append.write_all(&cx, b"one ").and_then(|()| append.write_all(&cx, b"two")).and_then(|()| append.flush_held(&cx));
        assert!(wrote.is_ok(), "the simulated disk takes appends");
        if file.close(&cx, Durable::No).is_err() {
            panic!("the file closes");
        }
        let mut read = Bytes::new_in(cx.frame(), "bstd::io read_write test append");
        assert!(dir.read_all(&cx, &at, &mut read).is_ok());
        assert_eq!(read.as_slice(), b"one two");
    }
}
