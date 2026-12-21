const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "default io writes advance the slice and propagate writer errors" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "writer",
        \\use std::io::Write;
        \\struct Sink { pos: usize, limit: usize, interrupt: bool }
        \\impl Write for Sink {
        \\    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        \\        assert!(!buf.is_empty());
        \\        if self.interrupt {
        \\            self.interrupt = false;
        \\            return Err(std::io::Error::from_raw_os_error(4));
        \\        }
        \\        if self.pos == self.limit { return Ok(0); }
        \\        if self.pos > self.limit { return Err(std::io::Error::from_raw_os_error(32)); }
        \\        assert_eq!(buf[0], b"abc1.250000!\n"[self.pos]);
        \\        self.pos += 1;
        \\        Ok(1)
        \\    }
        \\    fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
        \\}
        \\#[test] fn check_writer() {
        \\    let mut sink = Sink { pos: 0, limit: 13, interrupt: true };
        \\    sink.write_all(b"abc").unwrap();
        \\    assert!(!sink.interrupt);
        \\    let w = &mut sink;
        \\    write!(w, "{secs:0.6}", secs = 1.25f64).unwrap();
        \\    writeln!(w, "!").unwrap();
        \\    assert_eq!(w.pos, 13);
        \\    w.write_all(b"").unwrap();
        \\    assert_eq!(w.write_all(b"x").unwrap_err().kind(), std::io::ErrorKind::WriteZero);
        \\    w.limit = 0;
        \\    let err = write!(w, "x").unwrap_err();
        \\    assert_eq!(err.kind(), std::io::ErrorKind::BrokenPipe);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "formatted writes dispatch to byte and text overrides through mutable references" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "formatted_writers",
        \\use std::io::Write;
        \\struct Output { calls: usize }
        \\impl Write for Output {
        \\    fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> { Ok(0) }
        \\    fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
        \\    fn write_all(&mut self, buf: &[u8]) -> std::io::Result<()> {
        \\        if self.calls == 0 { assert_eq!(buf, b"1.250000"); }
        \\        else { assert_eq!(buf, b"0.500000\n"); }
        \\        self.calls += 1;
        \\        Ok(())
        \\    }
        \\}
        \\fn report<W: Write>(mut w: W) -> std::io::Result<()> {
        \\    write!(w, "{secs:0.6}", secs = 1.25f64)?;
        \\    writeln!(w, "{:.6}", 0.5f32)
        \\}
        \\enum Text { Empty, Written }
        \\impl std::fmt::Write for Text {
        \\    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        \\        assert_eq!(s, "done\n");
        \\        *self = Text::Written;
        \\        Ok(())
        \\    }
        \\}
        \\#[test] fn check_output() {
        \\    let mut out = Output { calls: 0 };
        \\    report(&mut out).unwrap();
        \\    assert_eq!(out.calls, 2);
        \\    let mut text = Text::Empty;
        \\    writeln!(&mut text, "done").unwrap();
        \\    assert!(matches!(text, Text::Written));
        \\    let mut bare = Text::Empty;
        \\    writeln!(bare, "done").unwrap();
        \\    assert!(matches!(bare, Text::Written));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic writer dispatch preserves chained mutable accessor types and reborrows" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "borrowed_writer",
        \\use std::io;
        \\use std::io::Write;
        \\struct Stream(usize);
        \\impl io::Write for Stream {
        \\    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        \\        assert_eq!(buf[0], b"\n1.250000"[self.0 % 9]);
        \\        self.0 += 1;
        \\        Ok(1)
        \\    }
        \\    fn flush(&mut self) -> io::Result<()> { Ok(()) }
        \\}
        \\struct Wrapper<W> { inner: W }
        \\impl<W> Wrapper<W> {
        \\    fn get_mut(&mut self) -> &mut W { &mut self.inner }
        \\}
        \\struct Worker<W> { out: Wrapper<W> }
        \\fn worker_for<W: Write>(out: Wrapper<W>) -> Worker<W> {
        \\    Worker { out: out }
        \\}
        \\impl<W> Worker<W> {
        \\    fn printer(&mut self) -> &mut Wrapper<W> { &mut self.out }
        \\}
        \\fn print<W: Write>(mut w: W) -> io::Result<()> {
        \\    write!(w, "\n")?;
        \\    write!(w, "{secs:0.6}", secs = 1.25f64)
        \\}
        \\#[test] fn check_borrows() {
        \\    let wrapped: Wrapper<Stream> = Wrapper { inner: Stream(0) };
        \\    let mut worker = worker_for(wrapped);
        \\    let w = worker.printer().get_mut();
        \\    print(w).unwrap();
        \\    assert_eq!(worker.out.inner.0, 9);
        \\    let mut w = worker.printer().get_mut();
        \\    print(&mut w).unwrap();
        \\    assert_eq!(worker.out.inner.0, 18);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "formatted writes distinguish same-named streams across modules" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "scoped_writers",
        \\use std::io::Write;
        \\mod left {
        \\    use std::io;
        \\    pub struct Stream { pub count: usize }
        \\    impl io::Write for Stream {
        \\        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        \\            self.count += buf.len();
        \\            Ok(buf.len())
        \\        }
        \\        fn flush(&mut self) -> io::Result<()> { Ok(()) }
        \\    }
        \\}
        \\mod right {
        \\    use std::io;
        \\    pub struct Stream { pub count: usize }
        \\    impl io::Write for Stream {
        \\        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        \\            self.count += 10;
        \\            Ok(buf.len())
        \\        }
        \\        fn flush(&mut self) -> io::Result<()> { Ok(()) }
        \\    }
        \\}
        \\fn report<W: Write>(mut s: W) -> std::io::Result<()> {
        \\    write!(s, "\n")
        \\}
        \\#[test] fn check_streams() {
        \\    let mut a = left::Stream { count: 0 };
        \\    let mut b = right::Stream { count: 0 };
        \\    report(&mut a).unwrap();
        \\    let mut borrowed = &mut b;
        \\    report(&mut borrowed).unwrap();
        \\    assert_eq!(a.count, 1);
        \\    assert_eq!(b.count, 10);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "BufWriter forwards writes and returns the populated inner vector" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "buf_writer",
        \\use std::io::Write;
        \\#[test] fn check_buf_writer() {
        \\    let mut out = std::io::BufWriter::new(std::io::stdout());
        \\    assert_eq!(out.write(b"").unwrap(), 0usize);
        \\    out.write_all(b"").unwrap();
        \\    out.flush().unwrap();
        \\    assert!(out.into_inner().is_ok());
        \\    let mut buf = std::io::BufWriter::new(Vec::<u8>::new());
        \\    assert_eq!(buf.write(b"a").unwrap(), 1usize);
        \\    buf.by_ref().write_all(b"bc").unwrap();
        \\    assert_eq!(buf.get_ref().len(), 0usize);
        \\    buf.flush().unwrap();
        \\    assert_eq!(buf.get_ref().len(), 3usize);
        \\    let bytes = buf.into_inner().unwrap();
        \\    assert_eq!(bytes.as_slice(), b"abc");
        \\    let mut bytes2 = Vec::<u8>::new();
        \\    {
        \\        let mut small = std::io::BufWriter::with_capacity(3usize, &mut bytes2);
        \\        small.write_all(b"ab").unwrap();
        \\        small.write_all(b"c").unwrap();
        \\        small.write_all(b"d").unwrap();
        \\        small.get_mut();
        \\        small.write_all(b"e").unwrap();
        \\    }
        \\    assert_eq!(bytes2.as_slice(), b"abcde");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "locked stdout and stderr support formatted and byte writes" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fd_write",
        \\use std::io::Write;
        \\#[test] fn check_locked_output() {
        \\    // Zig's test runner uses stdout for IPC.
        \\    if false {
        \\        assert!(writeln!(std::io::stdout().lock(), "stdout").is_ok());
        \\        assert!(writeln!(std::io::stderr().lock(), "stderr").is_ok());
        \\    }
        \\    assert!(write!(std::io::stdout().lock(), "").is_ok());
        \\    assert!(write!(std::io::stderr().lock(), "").is_ok());
        \\    let mut out = std::io::stdout().lock();
        \\    let mut err = std::io::stderr().lock();
        \\    assert_eq!(out.write(b"").unwrap(), 0usize);
        \\    assert!(err.write_all(b"").is_ok());
        \\    if let Err(e) = write!(err, "{}", "") {
        \\        if e.kind() == std::io::ErrorKind::BrokenPipe {
        \\            std::process::exit(0);
        \\        } else {
        \\            std::process::exit(2);
        \\        }
        \\    }
        \\    assert!(out.flush().is_ok());
        \\    assert!(err.flush().is_ok());
        \\    drop(out);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "file and locked stdin share mutable byte slice reads" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fd_read",
        \\use std::io::{self, Read};
        \\use std::fs::File;
        \\fn read_one(file: &mut File, buf: &mut [u8]) -> io::Result<usize> {
        \\    file.read(buf)
        \\}
        \\#[test] fn check_read() {
        \\    assert!(File::open("").is_err());
        \\    let mut file = File::open("build.zig").unwrap();
        \\    let mut buf = [0u8; 1];
        \\    assert_eq!(read_one(&mut file, &mut buf).unwrap(), 1usize);
        \\    assert_ne!(buf[0], 0u8);
        \\    let array_ref = &mut buf;
        \\    assert_eq!(file.read(array_ref).unwrap(), 1usize);
        \\    drop(file);
        \\    let mut input = io::stdin().lock();
        \\    let _ = input.read(&mut buf[..0]);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "io empty through impl Read and BufReader, repeat and sink" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "io_adapters",
        \\use std::io::{self, BufRead, BufReader, Read, Write};
        \\fn consume(r: impl std::io::Read) {
        \\    let mut reader = BufReader::new(r);
        \\    assert_eq!(reader.fill_buf().unwrap().len(), 0usize);
        \\}
        \\fn check_eof(r: &mut dyn std::io::Read) {
        \\    let mut buf = [1u8; 1];
        \\    assert_eq!(r.read(&mut buf).unwrap(), 0usize);
        \\    assert_eq!(buf[0], 1u8);
        \\}
        \\#[test] fn check_adapters() {
        \\    consume(std::io::empty());
        \\    let mut empty: io::Empty = io::empty();
        \\    check_eof(&mut empty);
        \\    let mut text = String::from("prefix");
        \\    assert_eq!(empty.read_to_string(&mut text).unwrap(), 0usize);
        \\    assert_eq!(text.len(), 6usize);
        \\    let mut bytes = [0u8; 3];
        \\    let mut source: io::Repeat = io::repeat(b'x');
        \\    assert_eq!(source.read(&mut bytes[..]).unwrap(), 3usize);
        \\    assert_eq!(bytes[0], b'x');
        \\    assert_eq!(bytes[2], b'x');
        \\    let mut dest: std::io::Sink = std::io::sink();
        \\    assert_eq!(dest.write(&bytes[..]).unwrap(), 3usize);
        \\    dest.write_all(&bytes[..]).unwrap();
        \\    dest.flush().unwrap();
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "BufReader preserves unread bytes and appends across refills" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "buffered",
        \\use std::io::{BufRead, BufReader, Read};
        \\#[test] fn check_buffered() {
        \\    let input: &[u8] = "abc:next\nend".as_bytes();
        \\    let mut reader = BufReader::new(input);
        \\    assert_eq!(reader.fill_buf().unwrap()[0], b'a');
        \\    reader.consume(1);
        \\    assert_eq!(reader.fill_buf().unwrap()[0], b'b');
        \\    let mut bytes: Vec<u8> = vec![b'!'];
        \\    assert_eq!(reader.read_until(b':', &mut bytes).unwrap(), 3usize);
        \\    assert_eq!(bytes.len(), 4usize);
        \\    assert_eq!(bytes[0], b'!');
        \\    assert_eq!(bytes[3], b':');
        \\    let mut text = String::from(">");
        \\    assert_eq!(reader.read_line(&mut text).unwrap(), 5usize);
        \\    assert_eq!(text.as_str(), ">next\n");
        \\    assert_eq!(reader.read_line(&mut text).unwrap(), 3usize);
        \\    assert_eq!(reader.read_line(&mut text).unwrap(), 0usize);
        \\    assert_eq!(text.as_str(), ">next\nend");
        \\}
        \\#[test] fn check_refill() {
        \\    let input: &[u8] = "abcd\nz".as_bytes();
        \\    let mut reader = BufReader::with_capacity(2usize, input);
        \\    assert_eq!(reader.fill_buf().unwrap().len(), 2usize);
        \\    let mut line = String::new();
        \\    assert_eq!(reader.read_line(&mut line).unwrap(), 5usize);
        \\    assert_eq!(line.as_str(), "abcd\n");
        \\    let mut tail = [0u8; 1];
        \\    assert_eq!(reader.read(&mut tail[..]).unwrap(), 1usize);
        \\    assert_eq!(tail[0], b'z');
        \\    assert_eq!(reader.fill_buf().unwrap().len(), 0usize);
        \\}
        \\#[test] fn check_slice() {
        \\    let mut input: &[u8] = "abc".as_bytes();
        \\    assert_eq!(input.fill_buf().unwrap().len(), 3usize);
        \\    input.consume(2usize);
        \\    assert_eq!(input.len(), 1usize);
        \\    assert_eq!(input.fill_buf().unwrap()[0], b'c');
        \\    input.consume(1usize);
        \\    assert_eq!(input.fill_buf().unwrap().len(), 0usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "Read take clamps reads, shares a borrowed cursor and charges only bytes read" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "read_take",
        \\use std::io::Read;
        \\#[test] fn check_take() {
        \\    let mut input: &[u8] = "abcdef".as_bytes();
        \\    let mut buf = [0u8; 4];
        \\    {
        \\        let mut limited = input.by_ref().take(2u64);
        \\        assert_eq!(limited.read(&mut buf).unwrap(), 2usize);
        \\        assert_eq!(buf[1], b'b');
        \\        assert_eq!(buf[2], 0u8);
        \\        assert_eq!(limited.limit(), 0u64);
        \\        assert_eq!(limited.read(&mut buf).unwrap(), 0usize);
        \\        limited.set_limit(1u64);
        \\        assert_eq!(limited.read(&mut buf).unwrap(), 1usize);
        \\        assert_eq!(buf[0], b'c');
        \\    }
        \\    assert_eq!(input.len(), 3usize);
        \\    let mut owned: std::io::Take<&[u8]> = input.take(8u64);
        \\    assert_eq!(owned.get_ref().len(), 3usize);
        \\    assert_eq!(owned.get_mut().read(&mut buf[..1]).unwrap(), 1usize);
        \\    assert_eq!(buf[0], b'd');
        \\    assert_eq!(owned.read(&mut buf).unwrap(), 2usize);
        \\    assert_eq!(owned.limit(), 6u64);
        \\    assert_eq!(owned.read(&mut buf).unwrap(), 0usize);
        \\    assert_eq!(owned.limit(), 6u64);
        \\    assert_eq!(owned.into_inner().len(), 0usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "io free functions use slice and custom Read implementations" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "io_read_copy",
        \\use std::io::{self, Read};
        \\struct Reader { left: usize }
        \\impl Read for Reader {
        \\    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        \\        if self.left == 0 || buf.is_empty() { return Ok(0); }
        \\        self.left -= 1;
        \\        buf[0] = b'x';
        \\        Ok(1)
        \\    }
        \\}
        \\#[test] fn check_read_copy() {
        \\    assert_eq!(std::io::read_to_string(b"hello".as_slice()).unwrap(), "hello");
        \\    assert_eq!(std::io::read_to_string(Reader { left: 2 }).unwrap(), "xx");
        \\    let mut prefix = String::from("a");
        \\    let mut custom = Reader { left: 1 };
        \\    assert_eq!(custom.read_to_string(&mut prefix).unwrap(), 1usize);
        \\    assert_eq!(prefix, "ax");
        \\    let mut reader = Reader { left: 3 };
        \\    let mut out = Vec::<u8>::new();
        \\    assert_eq!(io::copy(&mut reader, &mut out).unwrap(), 3u64);
        \\    assert_eq!(out.as_slice(), b"xxx".as_slice());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Display and Debug distinguish same-named Error types from std::io::Error" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "error_fmt",
        \\use std::fmt::Display;
        \\mod left {
        \\    pub struct Error { pub inner: u64 }
        \\    impl std::fmt::Display for Error {
        \\        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "L{}", self.inner) }
        \\    }
        \\    impl std::fmt::Debug for Error {
        \\        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "Left({})", self.inner) }
        \\    }
        \\}
        \\mod right {
        \\    pub struct Error { pub code: u64 }
        \\    impl std::fmt::Debug for Error {
        \\        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "Right({})", self.code) }
        \\    }
        \\}
        \\impl Display for right::Error {
        \\    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "R{}", self.code) }
        \\}
        \\struct Wrapped(std::io::Error);
        \\impl Display for Wrapped {
        \\    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { self.0.fmt(f) }
        \\}
        \\#[test] fn check_errors() {
        \\    let a = left::Error { inner: 1 };
        \\    let b = right::Error { code: 2 };
        \\    let io = std::io::Error::other("disk");
        \\    assert_eq!(format!("{} {}", a, b), "L1 R2");
        \\    assert_eq!(format!("{:?} {:?}", b, a), "Right(2) Left(1)");
        \\    assert!(format!("{:?}", io).contains("disk"));
        \\    assert_eq!(format!("{}", Wrapped(io)), "disk");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "sync_channel backpressure and rendezvous" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sync_channel",
        \\use std::sync::mpsc;
        \\use std::thread;
        \\#[test] fn check_full() {
        \\    let (tx, rx) = mpsc::sync_channel::<u32>(1);
        \\    tx.send(7u32).unwrap();
        \\    let worker = thread::spawn(move || tx.send(9u32).is_err());
        \\    drop(rx);
        \\    assert!(worker.join().unwrap());
        \\}
        \\#[test] fn check_handoff() {
        \\    let (tx, rx) = mpsc::sync_channel::<u32>(0);
        \\    let worker = thread::spawn(move || {
        \\        tx.send(3u32).unwrap();
        \\        tx.send(5u32).unwrap();
        \\    });
        \\    assert_eq!(rx.recv().unwrap(), 3u32);
        \\    assert_eq!(rx.recv().unwrap(), 5u32);
        \\    worker.join().unwrap();
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}
