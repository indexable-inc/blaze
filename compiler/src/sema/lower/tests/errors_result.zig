const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "anyhow ensure evaluates messages only on failure and returns Err" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "ensures",
        \\use anyhow::ensure;
        \\fn validate(n: u8) -> anyhow::Result<u8> {
        \\    ensure!(n > 0);
        \\    let mut calls = 0u8;
        \\    anyhow::ensure!(n <= 3, "too many: {}", { calls += 1; n });
        \\    Ok(calls)
        \\}
        \\#[test] fn check_ensure() {
        \\    assert!(validate(0).is_err());
        \\    assert_eq!(validate(3).unwrap(), 0u8);
        \\    assert_eq!(validate(4).unwrap_err().to_string(), "too many: 4");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "io Error other preserves formatted message and kind through into" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "io_other",
        \\enum Failure { Io(std::io::Error) }
        \\impl From<std::io::Error> for Failure {
        \\    fn from(err: std::io::Error) -> Self { Failure::Io(err) }
        \\}
        \\fn fail(path: &str) -> Option<Failure> {
        \\    let err = std::io::Error::other(format!("missing {}", path));
        \\    return Some(err.into());
        \\}
        \\#[test] fn check_other() {
        \\    if let Some(Failure::Io(err)) = fail("file") {
        \\        let explicit = std::io::Error::new(std::io::ErrorKind::Other, "missing file");
        \\        assert_eq!(err.kind(), explicit.kind());
        \\        assert_eq!(err.kind(), std::io::ErrorKind::Other);
        \\        assert_eq!(format!("{}", err), "missing file");
        \\        assert!(err.raw_os_error().is_none());
        \\        assert!(err.get_ref().is_some());
        \\        assert_eq!(err.downcast::<String>().unwrap(), "missing file");
        \\        assert!(explicit.into_inner().is_some());
        \\    } else { panic!(); }
        \\    let raw = std::io::Error::from_raw_os_error(0);
        \\    assert_eq!(raw.raw_os_error().unwrap(), 0);
        \\    assert!(raw.get_ref().is_none());
        \\    assert!(raw.into_inner().is_none());
        \\    let simple = std::io::Error::from(std::io::ErrorKind::InvalidData);
        \\    assert_eq!(simple.kind(), std::io::ErrorKind::InvalidData);
        \\    assert!(simple.raw_os_error().is_none());
        \\    assert!(simple.get_ref().is_none());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "anyhow chain preserves the underlying io error across return" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "causes",
        \\use anyhow::Context;
        \\fn fail() -> anyhow::Result<u8> {
        \\    Err(anyhow::Error::new(std::io::Error::from_raw_os_error(32)))
        \\}
        \\fn broken() -> bool {
        \\    match fail() {
        \\        Ok(_) => false,
        \\        Err(err) => {
        \\            for cause in err.chain() {
        \\                if let Some(ioerr) = cause.downcast_ref::<std::io::Error>() {
        \\                    if ioerr.kind() == std::io::ErrorKind::BrokenPipe { return true; }
        \\                }
        \\            }
        \\            eprintln!("{:#}", err);
        \\            false
        \\        }
        \\    }
        \\}
        \\#[test] fn check_cause() {
        \\    assert!(broken());
        \\    let wrapped = fail().context("read").with_context(|| "outer");
        \\    assert_eq!(wrapped.unwrap_err().chain().count(), 3usize);
        \\    let mut calls = 0usize;
        \\    let ok: Result<u8, std::io::Error> = Ok(9u8);
        \\    assert_eq!(ok.with_context(|| { calls += 1; "ignored" }).unwrap(), 9u8);
        \\    assert_eq!(calls, 0usize);
        \\    let message = anyhow::anyhow!("plain");
        \\    assert!(message.downcast_ref::<std::io::Error>().is_none());
        \\    let zero = anyhow::Error::new(std::io::Error::from_raw_os_error(0));
        \\    assert!(zero.downcast_ref::<std::io::Error>().is_some());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "FromStr infers the context success type from a later field assignment" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "parse_context",
        \\use std::str::FromStr;
        \\use anyhow::Context;
        \\struct Format { width: usize }
        \\impl FromStr for Format {
        \\    type Err = anyhow::Error;
        \\    fn from_str(s: &str) -> Result<Self, Self::Err> {
        \\        if s.is_empty() { return Err(anyhow::anyhow!("empty")); }
        \\        Ok(Format { width: s.len() })
        \\    }
        \\}
        \\struct Args { format: Format }
        \\fn update(args: &mut Args, s: &str) -> anyhow::Result<()> {
        \\    let format = s.parse().context("invalid format")?;
        \\    args.format = format;
        \\    Ok(())
        \\}
        \\#[test] fn check_parse() {
        \\    let mut args = Args { format: Format { width: 0 } };
        \\    update(&mut args, "abc").unwrap();
        \\    assert_eq!(args.format.width, 3usize);
        \\    assert!(update(&mut args, "").is_err());
        \\    let other: Format = "ab".parse().with_context(|| "bad").unwrap();
        \\    assert_eq!(other.width, 2usize);
        \\    assert_eq!("a".parse::<Format>().unwrap().width, 1usize);
        \\    assert_eq!(str::parse::<Format>("abcd").unwrap().width, 4usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "boxed error messages and explicit Display delegation" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "messages",
        \\enum Report {
        \\    Context(u64, Box<dyn std::error::Error + Send + Sync + 'static>),
        \\    Message(Box<dyn std::error::Error + Send + Sync + 'static>),
        \\}
        \\impl From<String> for Report {
        \\    fn from(s: String) -> Self { Report::Context(1, s.into()) }
        \\}
        \\impl<'a> From<&'a str> for Report {
        \\    fn from(s: &'a str) -> Self { Report::Message(s.into()) }
        \\}
        \\impl std::fmt::Display for Report {
        \\    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        \\        match self {
        \\            Report::Context(_, msg) | Report::Message(msg) => write!(f, "{}", msg),
        \\        }
        \\    }
        \\}
        \\impl std::fmt::Debug for Report {
        \\    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        \\        std::fmt::Display::fmt(self, f)
        \\    }
        \\}
        \\fn report(s: &str) -> Report { Report::Message(s.into()) }
        \\#[test] fn check_message() {
        \\    assert_eq!(Report::from("owned".to_owned()).to_string(), "owned");
        \\    assert_eq!(Report::from("borrowed").to_string(), "borrowed");
        \\    assert_eq!(format!("{:?}", report("failed")), "failed");
        \\    let e: Box<dyn std::error::Error> = "-10".parse::<u32>().unwrap_err().into();
        \\    assert_eq!(format!("{}", &e), "invalid digit found in string");
        \\    let bad: Box<dyn std::error::Error> = "bad".into();
        \\    assert_eq!(format!("{}", bad), "bad");
        \\    assert_eq!(format!("{:?}", "x"), "\"x\"");
        \\    assert_eq!(format!("{} {}", 'o', 111u32), "o 111");
        \\    assert_eq!(format!("{:?}", vec!["a", "b"]), "[\"a\", \"b\"]");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "map calls pointer and option constructors on the payload" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "constructors",
        \\use std::sync::Arc;
        \\#[test] fn check_constructors() {
        \\    let shared = Some(7usize).map(Arc::new).unwrap();
        \\    let boxed = Some(9usize).map(Box::new).unwrap();
        \\    assert_eq!(*shared, 7usize);
        \\    assert_eq!(*boxed, 9usize);
        \\    assert_eq!(Some(11usize).map(Some).unwrap().unwrap(), 11usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Result alias resolves omitted error in its module and explicit error in caller" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alias_defaults",
        \\mod api {
        \\    pub struct MyErr { pub code: usize }
        \\    impl MyErr { pub fn code(&self) -> usize { self.code } }
        \\    pub type Result<T, E = MyErr> = std::result::Result<T, E>;
        \\}
        \\struct MyErr { detail: usize }
        \\impl MyErr { fn detail(&self) -> usize { self.detail } }
        \\fn defaulted() -> api::Result<usize> { Err(api::MyErr { code: 3 }) }
        \\fn explicit() -> api::Result<usize, MyErr> { Err(MyErr { detail: 7 }) }
        \\#[test] fn check_alias_defaults() {
        \\    assert_eq!(defaulted().unwrap_err().code(), 3usize);
        \\    assert_eq!(explicit().unwrap_err().detail(), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Option predicates short circuit and cloned loads only present references" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "option_predicate",
        \\#[test] fn check_option_predicate() {
        \\    let present: Option<usize> = Some(7usize);
        \\    let missing: Option<usize> = None;
        \\    assert!(present.as_ref().is_some_and(|n| *n == 7usize));
        \\    assert!(!present.as_ref().cloned().is_some_and(|n| n == 8usize));
        \\    assert_eq!(present.as_ref().cloned().unwrap(), 7usize);
        \\    assert!(missing.as_ref().cloned().is_none());
        \\    assert!(!missing.is_some_and(|_| { assert!(false); true }));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "recursive Error struct variants preserve shorthand depth and user io Error conversion" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "recursive_error",
        \\mod dependency { pub struct Error(i32); }
        \\struct OtherErr(i32);
        \\impl From<OtherErr> for Error {
        \\    fn from(_err: OtherErr) -> Self {
        \\        Self::Loop { ancestor: 0usize, child: 0usize }
        \\    }
        \\}
        \\impl From<OtherErr> for std::io::Error {
        \\    fn from(err: OtherErr) -> Self {
        \\        std::io::Error::from_raw_os_error(err.0 + 1)
        \\    }
        \\}
        \\enum Error {
        \\    WithDepth { depth: usize, err: Box<Error> },
        \\    Loop { ancestor: usize, child: usize },
        \\    Io(std::io::Error),
        \\}
        \\impl Error {
        \\    fn wrap(depth: usize, err: OtherErr) -> Error {
        \\        if depth == 2usize {
        \\            return Error::WithDepth {
        \\                depth,
        \\                err: Box::new(Error::Loop { ancestor: 1usize, child: depth }),
        \\            };
        \\        }
        \\        Error::WithDepth {
        \\            depth,
        \\            err: Box::new(Error::Io(std::io::Error::from(err))),
        \\        }
        \\    }
        \\}
        \\#[test] fn check_recursive_error() {
        \\    if let Error::WithDepth { depth, err } = Error::wrap(2usize, OtherErr(0)) {
        \\        assert_eq!(depth, 2usize);
        \\        if let Error::Loop { ancestor, child } = *err {
        \\            assert_eq!(ancestor, 1usize);
        \\            assert_eq!(child, 2usize);
        \\        } else { panic!(); }
        \\    } else { panic!(); }
        \\    if let Error::WithDepth { depth, err } = Error::wrap(3usize, OtherErr(31)) {
        \\        assert_eq!(depth, 3usize);
        \\        if let Error::Io(io) = *err {
        \\            assert_eq!(io.raw_os_error().unwrap(), 32);
        \\        } else { panic!(); }
        \\    } else { panic!(); }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "bool then calls its closure only on true and then_some evaluates eagerly" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "bool_then",
        \\struct Builder { enabled: bool }
        \\impl Builder {
        \\    fn enable(&mut self) -> &mut Builder { self.enabled = true; self }
        \\}
        \\#[test] fn check_then() {
        \\    let mut calls = 0usize;
        \\    let absent = false.then(|| { calls += 1usize; calls });
        \\    assert!(absent.is_none());
        \\    assert_eq!(calls, 0usize);
        \\    let present = true.then(|| { calls += 1usize; calls });
        \\    assert_eq!(present.unwrap(), 1usize);
        \\    assert_eq!(calls, 1usize);
        \\    let eager = false.then_some({ calls += 1usize; calls });
        \\    assert!(eager.is_none());
        \\    assert_eq!(calls, 2usize);
        \\    assert_eq!(true.then_some(7u8).unwrap(), 7u8);
        \\    let config = Builder { enabled: true };
        \\    let built = config.enabled.then(|| {
        \\        let mut builder = Builder { enabled: false };
        \\        builder.enable();
        \\        builder
        \\    });
        \\    assert!(built.unwrap().enabled);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "unit Result pattern and empty byte array view" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "unit_result",
        \\struct Utf8Error { offset: usize }
        \\impl Utf8Error {
        \\    fn valid_up_to(&self) -> usize { self.offset }
        \\    fn error_len(&self) -> Option<usize> { Some(1) }
        \\}
        \\fn chunk_len(res: Result<(), Utf8Error>) -> usize {
        \\    match res {
        \\        Ok(()) => [].as_bstr().len(),
        \\        Err(e) => e.valid_up_to() + e.error_len().unwrap_or(0),
        \\    }
        \\}
        \\#[test] fn check_chunks() {
        \\    assert_eq!(chunk_len(Ok(())), 0usize);
        \\    assert_eq!(chunk_len(Err(Utf8Error { offset: 3 })), 4usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Result unwrap_or and unwrap_or_default select scalar and slice values" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "result_fallbacks",
        \\#[test] fn check_result_fallbacks() {
        \\    assert_eq!(usize::try_from(7u64).unwrap_or(usize::MAX), 7usize);
        \\    assert_eq!(u8::try_from(300u64).unwrap_or(255u8), 255u8);
        \\    assert_eq!(Result::<u32, ()>::Err(()).unwrap_or_default(), 0u32);
        \\    assert_eq!(Result::<&str, ()>::Err(()).unwrap_or("fallback"), "fallback");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Option and Result combinators preserve nested payloads and select the correct branch" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "variant_combinators",
        \\#[test] fn check_options() {
        \\    let missing: Option<usize> = None;
        \\    let value = Some(7usize);
        \\    let disabled: Option<Option<usize>> = Some(missing);
        \\    let inherited: Option<Option<usize>> = None;
        \\    let limit = Some(value);
        \\    assert!(disabled.or(limit).unwrap().is_none());
        \\    assert_eq!(inherited.or(limit).flatten().unwrap(), 7usize);
        \\    assert_eq!(missing.or(value).unwrap(), 7usize);
        \\    assert_eq!(value.or_else(|| { assert!(false); missing }).unwrap(), 7usize);
        \\    assert!(missing.or_else(|| value).filter(|n| *n == 7usize).is_some_and(|n| n == 7usize));
        \\    assert!(missing.and(limit).is_none());
        \\    assert!(value.xor(value).is_none());
        \\    let pair = missing.xor(value).zip(disabled).unwrap();
        \\    assert_eq!(pair.0, 7usize);
        \\    assert!(pair.1.is_none());
        \\}
        \\#[test] fn check_results() {
        \\    let ok: Result<usize, u8> = Ok(5usize);
        \\    let err: Result<usize, u8> = Err(3u8);
        \\    let fallback: Result<usize, Option<usize>> = Ok(9usize);
        \\    let next: Result<Option<usize>, u8> = Ok(Some(11usize));
        \\    assert_eq!(ok.or(fallback).unwrap(), 5usize);
        \\    assert_eq!(err.or(fallback).unwrap(), 9usize);
        \\    assert_eq!(ok.and(next).unwrap().unwrap(), 11usize);
        \\    assert_eq!(err.and(next).unwrap_err(), 3u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "File::open maps errors through a sink's projected error type" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sink",
        \\use std::fs::File;
        \\trait SinkError: Sized { fn error_io(e: std::io::Error) -> Self; }
        \\impl SinkError for std::io::Error {
        \\    fn error_io(e: std::io::Error) -> Self { e }
        \\}
        \\trait Sink { type Error: SinkError; }
        \\struct Output;
        \\impl Sink for Output { type Error = std::io::Error; }
        \\impl<'a, S: Sink> Sink for &'a mut S { type Error = S::Error; }
        \\fn search_path<S: Sink>(_sink: S) -> Result<(), S::Error> {
        \\    let _file = File::open("").map_err(S::Error::error_io)?;
        \\    Ok(())
        \\}
        \\#[test] fn check_search_path() {
        \\    let mut sink = Output;
        \\    assert!(search_path(&mut sink).is_err());
        \\    assert!(search_path(Output).is_err());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "qualified Ok and Err retain the user enum discriminants" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "variants",
        \\enum Outcome { Special(u32), Ok(u32), Err(u32) }
        \\struct Pair { a: u64, b: u64 }
        \\enum Envelope<T> { Empty, Ok(T) }
        \\fn make() -> Envelope<Pair> { Envelope::Ok(Pair { a: 17, b: 25 }) }
        \\fn read(x: Outcome) -> u32 {
        \\    match x { Outcome::Special(_) => 0, Outcome::Ok(n) => n, Outcome::Err(n) => n + 1 }
        \\}
        \\#[test] fn check_variants() {
        \\    assert_eq!(read(Outcome::Ok(42)), 42);
        \\    assert_eq!(read(Outcome::Err(41)), 42);
        \\    let sum = match make() { Envelope::Ok(p) => p.a + p.b, Envelope::Empty => 0 };
        \\    assert_eq!(sum, 42u64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_variants", 1);
}
