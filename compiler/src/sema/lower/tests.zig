const root = @import("../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const lowerWorkspace = root.lowerWorkspace;

test "exit lowering maps Mach-O Result main to Darwin status" {
    const gpa = std.testing.allocator;
    for ([_][]const u8{ "fn main() -> Result<(), i32> { Err(7) }", "fn main() -> Result<(), i32> { Ok(()) }" }) |source| {
        var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "entry", source, .{});
        defer ws.deinit(gpa);
        try std.testing.expectEqual(0, ws.totalParseErrors());
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        try std.testing.expectEqual(0, res.error_count);
        var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
        defer tctx.deinit(gpa);
        try std.testing.expectEqual(0, tctx.error_count);
        var out = try lowerWorkspace(gpa, &ws, &res, &tctx, .{ .emit_macho_entry = true });
        defer out.deinit(gpa);
        const entry = out.module.functions.items[out.entry_fn.?];
        const insts = entry.insts;
        const syscall = insts.get(std.mem.indexOfScalar(root.ssa.Op, insts.items(.op), .syscall) orelse return error.MissingExit);
        const status = insts.get(entry.call_args.items[syscall.lhs]);
        try std.testing.expectEqual(.select, status.op);
        try std.testing.expectEqual(1, insts.get(status.rhs).constVal());
        try std.testing.expectEqual(0, insts.get(status.aux).constVal());
        const failed = insts.get(status.lhs);
        try std.testing.expectEqual(.cmp_ne, failed.op);
        try std.testing.expectEqual(0, insts.get(failed.rhs).constVal());
        const tag = insts.get(failed.lhs);
        try std.testing.expectEqual(.load64, tag.op);
        try std.testing.expectEqual(entry.call_args.items[0], tag.lhs);
        try std.testing.expectEqual(0, tag.rhs);
    }
}

test "exit lowering faults in the SFI guard and returns a nonzero trap status" {
    const gpa = std.testing.allocator;
    var b = try root.ssa.SsaBuilder.init(gpa, "trap", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    try root.emitExit(&b, .{ .mode = .sfi }, .u64, try b.constU64(101));
    var func = try b.finish();
    defer func.deinit(gpa);
    const insts = func.insts;
    const guard = insts.get(std.mem.indexOfScalar(root.ssa.Op, insts.items(.op), .sfi_load64) orelse return error.MissingGuard);
    try std.testing.expectEqual(0xffff_fff8, insts.get(guard.lhs).constVal());
    const ret = insts.get(insts.len - 1);
    try std.testing.expectEqual(.ret, ret.op);
    const status = insts.get(ret.lhs);
    try std.testing.expectEqual(.bit_or, status.op);
    try std.testing.expectEqual(101, insts.get(status.lhs).constVal());
    try std.testing.expectEqual(0xdead_0000_0000_0000, insts.get(status.rhs).constVal());
}

test "filtered tests run through the panic boundary and preserve pair values" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "pairs",
        \\fn twice(x: u128) -> u128 { x + x }
        \\fn parts(text: &str) -> Vec<&str> {
        \\    let mut results = vec![];
        \\    results.push(&text[1..3]);
        \\    results
        \\}
        \\struct Steps { pos: usize }
        \\impl Iterator for Steps {
        \\    type Item = usize;
        \\    fn next(&mut self) -> Option<usize> {
        \\        if self.pos == 3 { return None; }
        \\        self.pos += 1;
        \\        Some(self.pos)
        \\    }
        \\}
        \\trait Score { fn score(&self) -> usize; fn bonus(&self) -> usize { 2 } }
        \\struct Point { x: usize }
        \\impl Point { fn bonus(&self) -> usize { 99 } }
        \\impl Score for Point { fn score(&self) -> usize { self.x } }
        \\struct Double { x: usize }
        \\impl Score for Double { fn score(&self) -> usize { self.x * 2 } }
        \\fn score_of(p: &dyn Score) -> usize { p.score() + p.bonus() }
        \\#[test] fn check_dispatch() {
        \\    let p = Point { x: 42 };
        \\    assert_eq!(score_of(&p), 44);
        \\    assert_eq!(p.bonus(), 99);
        \\    let q = Double { x: 5 };
        \\    let scores: &[&dyn Score] = &[&p, &q];
        \\    let mut total = 0usize;
        \\    for s in scores.iter().copied() { total += s.score(); }
        \\    assert_eq!(total, 52);
        \\    for &s in scores.iter() { total += s.score(); }
        \\    assert_eq!(total, 104);
        \\    for (i, s) in scores.iter().enumerate() { total += i * s.score(); }
        \\    assert_eq!(total, 114);
        \\}
        \\#[test] fn check_bytes() {
        \\    let mut s = String::from("ab");
        \\    s.push_str("ca");
        \\    assert_eq!(s.as_str(), "abca");
        \\    assert_eq!(s.as_bytes().rfind_byte(b'a').unwrap(), 3);
        \\    assert_eq!(memchr::memchr_iter(b'a', s.as_bytes()).count(), 2);
        \\    assert!(std::fs::read("").is_err());
        \\    assert!(std::fs::read_to_string("build.zig").is_ok());
        \\    assert!(std::fs::write("", b"abc").is_err());
        \\    assert!(std::io::stderr().write_all(b"").is_ok());
        \\    assert_eq!(std::env::args().count(), 1);
        \\    assert_eq!(std::env::args().next().unwrap().as_str(), "<memory>");
        \\}
        \\#[test] #[should_panic] fn check_failure() { assert_ne!(1, 1); }
        \\#[test] fn check_wide() {
        \\    assert!(u128::MAX.checked_add(1).is_none());
        \\    assert_eq!(i128::MIN.saturating_sub(1), i128::MIN);
        \\    assert_eq!(-17i128 / 5i128, -3i128);
        \\    assert_eq!(3u128.pow(4), 81u128);
        \\    let n = 1u128 << 80;
        \\    assert_eq!(twice(n) / 2u128, n);
        \\    assert_eq!(n % 3u128, 1u128);
        \\}
        \\fn owned_row(iter: impl Iterator<Item = String>) -> Vec<String> {
        \\    iter.collect()
        \\}
        \\#[test] fn check_vectors() {
        \\    let words = vec![String::from("a"), String::from("b")];
        \\    let mut rows = vec![vec![]];
        \\    for _ in 0..2 {
        \\        let mut next = Vec::new();
        \\        for row in rows {
        \\            for word in &words {
        \\                let mut copy = row.clone();
        \\                copy.push(word);
        \\                next.push(copy);
        \\            }
        \\        }
        \\        rows = next;
        \\    }
        \\    assert_eq!(rows.len(), 4);
        \\    for row in &rows {
        \\        let owned = owned_row(row.into_iter().map(Into::into));
        \\        assert_eq!(owned.len(), 2);
        \\    }
        \\    assert_eq!(rows[1][0].as_str(), "a");
        \\    assert_eq!(rows[1][1].as_str(), "b");
        \\    assert_eq!(parts("abc"), vec!["bc"]);
        \\    let steps = Steps { pos: 0 };
        \\    assert_eq!(steps.count(), 3);
        \\    let mut look = Steps { pos: 0 }.peekable();
        \\    assert!(look.next_if_eq(&2usize).is_none());
        \\    assert_eq!(look.next_if(|x| *x == 1usize).unwrap(), 1usize);
        \\    assert_eq!(look.count(), 2usize);
        \\    let mut mapped = (0usize..3usize).map(|x| x + 1usize).peekable();
        \\    *mapped.peek_mut().unwrap() = 9usize;
        \\    assert_eq!(mapped.next().unwrap(), 9usize);
        \\    assert_eq!(mapped.count(), 2usize);
        \\    let ranges = vec![1usize..4usize, 5usize..8usize];
        \\    assert_eq!(ranges[1].start, 5);
        \\    assert_eq!(ranges, vec![1usize..4usize, 5usize..8usize]);
        \\    let text = "abc";
        \\    assert_eq!(text.as_bytes().get(1..).unwrap(), b"bc");
        \\    let (x, y) = (4usize, 7usize);
        \\    assert_eq!(x + y, 11);
        \\    let mut v: Vec<usize> = vec![3, 4];
        \\    v.push(5);
        \\    assert_eq!(v[2], 5);
        \\    assert_eq!(v.iter().copied().sum::<usize>(), 12);
        \\    let w: Vec<usize> = v.iter().rev().copied().map(|n| n + 1).collect();
        \\    assert_eq!(w, vec![6usize, 5usize, 4usize]);
        \\}
        \\#[test] #[ignore] fn check_ignored() { panic!(); }
        \\#[test] fn unrelated() { panic!(); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 5);
    try runLoweredTests(&ws, "wide$", 1);
}

test "ripgrep searcher lines with upstream Match" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    const root_node = "/Volumes/Projects/tmp/big-repos/ripgrep/crates/";
    var dir = std.Io.Dir.openDirAbsolute(io, root_node, .{}) catch |err| switch (err) {
        error.FileNotFound => return error.SkipZigTest,
        else => return err,
    };
    defer dir.close(io);
    const lines = try dir.readFileAlloc(io, "searcher/src/lines.rs", gpa, .limited(1024 * 1024));
    defer gpa.free(lines);
    const matcher = try dir.readFileAlloc(io, "matcher/src/lib.rs", gpa, .limited(1024 * 1024));
    defer gpa.free(matcher);
    const source = try std.mem.concat(gpa, u8, &.{ matcher, "\nmod lines {\n", lines, "\n}\n" });
    defer gpa.free(source);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, io, "searcher", source, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "lines::tests::", 13);
}

fn runLoweredTests(ws: *workspace.Workspace, filter: []const u8, expected: usize) !void {
    const jit = @import("../../codegen/jit.zig");
    const arm = @import("../../codegen/aarch64.zig");
    const opt = @import("../../ir/opt.zig");
    const gpa = std.testing.allocator;
    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, ws, &res);
    defer tc.deinit(gpa);
    var empty = try lowerWorkspace(gpa, ws, &res, &tc, .{ .test_mode = true, .test_filter = "absent" });
    defer empty.deinit(gpa);
    try std.testing.expectEqual(0, empty.module.functions.items.len);
    var out = try lowerWorkspace(gpa, ws, &res, &tc, .{
        .test_mode = true,
        .test_filter = filter,
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer out.deinit(gpa);
    try std.testing.expectEqual(expected, out.test_fns.items.len);
    _ = try opt.optimizeModule(gpa, &out.module);
    try opt.validateModule(gpa, &out.module);
    var compiled = try arm.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    // Mirror process startup with a deterministic environment, independent of the host.
    const argv = [_]?[*:0]const u8{ "test", null, "KEY_EXTRA=wrong", "KEY=a=b", "EMPTY=", "BAD=\xff", "HOME=/home/test", "TMPDIR=", null };
    std.mem.writeInt(u64, arena.globals[0..8], 1, .little);
    std.mem.writeInt(u64, arena.globals[8..16], @intFromPtr(&argv), .little);
    for (out.test_fns.items) |entry| {
        const result = try arena.callTest(entry.fn_id);
        errdefer std.debug.print("failed {s}\n", .{entry.name});
        if (entry.should_panic) {
            try std.testing.expectEqual(jit.TestOutcome{ .panicked = 101 }, result);
        } else {
            try std.testing.expect(result == .passed);
        }
    }
}

test "slice prefix and suffix preserve element type and stride" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_strip",
        \\use std::ffi::OsStr;
        \\use std::os::unix::ffi::OsStrExt;
        \\use std::path::Path;
        \\#[test] fn check_strip() {
        \\    let path = b"/foo/bar".as_slice();
        \\    let rest: &[u8] = path.strip_prefix(b"/foo").unwrap();
        \\    assert!(rest.last().is_some_and(|&b| b != b'/'));
        \\    assert!(!rest.first().is_some_and(|&b| b != b'/'));
        \\    let os = OsStr::from_bytes(rest);
        \\    assert_eq!(Path::new(os).as_os_str().as_encoded_bytes(), b"/bar".as_slice());
        \\    assert_eq!(path.strip_suffix(b"/bar").unwrap(), b"/foo".as_slice());
        \\    assert!(rest.strip_prefix(path).is_none());
        \\    let words = [1u16, 300u16, 7u16];
        \\    let tail: &[u16] = words.strip_prefix(&[1u16]).unwrap();
        \\    assert!(tail.starts_with(&[300u16]) && tail.ends_with(&[7u16]));
        \\    assert_eq!(tail.to_vec().strip_suffix(&[7u16]).unwrap()[0], 300u16);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "string boundaries and non-overlapping replacements" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "strings",
        \\#[test] fn check_trim() {
        \\    assert_eq!("~/src".strip_prefix('~').unwrap(), "/src");
        \\    assert_eq!("xαα".to_owned().strip_suffix("α").unwrap(), "xα");
        \\    assert!("x".strip_prefix("xx").is_none());
        \\    assert!("ab".strip_suffix("a").is_none());
        \\    assert_eq!("abc".strip_suffix("").unwrap(), "abc");
        \\    assert_eq!("　 <<abc>>  ".trim().trim_start_matches('<').trim_end_matches('>'), "abc");
        \\    assert_eq!("   ".trim(), "");
        \\    assert_eq!("　abc ".to_owned().trim_start(), "abc ");
        \\    assert_eq!(" abc　".to_owned().trim_end(), " abc");
        \\    assert_eq!("ααxα".trim_matches('α'), "x");
        \\    let prefix_chars: &[_] = &[' ', '-', '+', '*', '>', '#', '/'];
        \\    assert_eq!("> -/x".trim_start_matches(prefix_chars), "x");
        \\    assert_eq!("αx🦀α".trim_end_matches(&['α', '🦀']), "αx");
        \\    assert_eq!("α-x-α".trim_matches(['-', 'α']), "x");
        \\    assert_eq!("ααxα".trim_matches(|c| c == 'α'), "x");
        \\    assert_eq!("ababxab".to_owned().trim_matches("ab"), "x");
        \\    assert_eq!("abc".trim_start_matches(""), "abc");
        \\}
        \\#[test] fn check_replace() {
        \\    assert_eq!("aaabcaa".replace("aa", "X").as_str(), "XabcX");
        \\    assert_eq!("a\nb".replace('\n', " ").as_str(), "a b");
        \\    assert_eq!("αxα".replace('α', "y").as_str(), "yxy");
        \\    assert_eq!("ab".replace("", "-").as_str(), "-a-b-");
        \\}
        \\#[test] fn check_words() {
        \\    assert_eq!(" a　bc  d ".split_whitespace().count(), 3);
        \\    assert_eq!("a=>b=>".split("=>").count(), 3);
        \\    assert_eq!("".lines().count(), 0);
        \\    assert_eq!("\n\n".lines().count(), 2);
        \\    assert_eq!("ab\r\nc\r".lines().map(|s| s.len()).sum::<usize>(), 4);
        \\    let parts: Vec<String> = " <a> => <b> ".replace("b","c").split("=>").map(|part| part.trim().trim_start_matches('<').trim_end_matches('>').to_owned()).collect();
        \\    assert_eq!(parts.len(), 2);
        \\    assert_eq!(parts[1].as_str(), "c");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "Arc unsizing uses only the declared trait's receiver slots" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\use alloc::sync::Arc;
        \\mod other { pub trait Strategy { fn should_run() -> bool; fn score(&self) -> usize; } }
        \\trait Strategy { fn score(&self) -> usize; }
        \\struct First { n: usize }
        \\struct Second { n: usize }
        \\impl Strategy for First { fn score(&self) -> usize { self.n } }
        \\impl Strategy for Second { fn score(&self) -> usize { self.n + 1 } }
        \\impl other::Strategy for First {
        \\    fn should_run() -> bool { true }
        \\    fn score(&self) -> usize { 99 }
        \\}
        \\fn choose(first: bool) -> Arc<dyn Strategy> {
        \\    if first { return Arc::new(First { n: 3 }); }
        \\    Arc::new(Second { n: 4 })
        \\}
        \\#[test] fn check_slots() {
        \\    assert_eq!(choose(true).score(), 3usize);
        \\    assert_eq!(choose(false).score(), 5usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_slots", 1);
}

test "inherent calls use the declaring type and forward concrete iterators" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\struct Reader { start: usize }
        \\use std::ffi::OsString;
        \\fn drain(input: impl Iterator<Item = OsString>) -> usize { input.count() }
        \\fn remaining<I>(input: I) -> usize
        \\where I: IntoIterator, I::Item: Into<OsString> {
        \\    drain(input.into_iter().map(Into::into))
        \\}
        \\impl Reader {
        \\    fn new() -> Reader { Reader { start: 2 } }
        \\    fn read<I, O>(&self, input: I, out: &mut usize) -> usize
        \\    where I: IntoIterator<Item = O>, O: Into<std::ffi::OsString> {
        \\        *out = remaining(input);
        \\        self.start
        \\    }
        \\}
        \\mod other {
        \\    pub struct Reader { byte: u8 }
        \\    impl Reader {
        \\        pub fn new(byte: u8) -> Reader { Reader { byte } }
        \\        pub fn read(&self, text: &str) -> usize { assert_eq!(self.byte, 3u8); text.len() }
        \\    }
        \\}
        \\#[test] fn check_dispatch() {
        \\    let r = Reader::new();
        \\    let mut n = 99usize;
        \\    assert_eq!(r.read(std::env::args_os().skip(1), &mut n), 2usize);
        \\    assert_eq!(n, 0usize);
        \\    let args: Vec<std::ffi::OsString> = Vec::new();
        \\    assert_eq!(r.read(args.into_iter(), &mut n), 2usize);
        \\    assert_eq!(other::Reader::new(3u8).read("abc"), 3usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "custom hasher alias preserves entry values and borrowed byte keys" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "map_alias",
        \\type H = std::collections::hash_map::DefaultHasher;
        \\type MyMap<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<H>>;
        \\#[test] fn check_entry() {
        \\    let mut m: MyMap<Vec<u8>, Vec<usize>> = MyMap::default();
        \\    let slice: &[u8] = "abc".as_bytes();
        \\    m.entry(slice.to_vec()).or_insert(vec![]).push(7usize);
        \\    assert!(m.contains_key(slice));
        \\    m.entry(slice.to_vec()).or_insert_with(Vec::new).push(6usize);
        \\    m.entry(slice.to_vec()).and_modify(|v| v.push(8usize)).or_default();
        \\    m.get_mut(slice).unwrap().push(9usize);
        \\    assert_eq!(m.get(slice).unwrap().len(), 4usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "reserved byte keys and distinct set counts" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "collections",
        \\use std::collections::{HashMap, BTreeSet};
        \\use std::borrow::Cow;
        \\#[test] fn check_sets() {
        \\    let mut index = HashMap::with_capacity(2usize);
        \\    assert_eq!(index.insert(b"abc".to_vec(), 7usize), None);
        \\    assert_eq!(index.insert(vec![42u8], 8usize), None);
        \\    assert_eq!(index.get("abc".as_bytes()).copied(), Some(7usize));
        \\    let a = BTreeSet::from_iter("abab".as_bytes().windows(2).map(Cow::Borrowed));
        \\    let b = BTreeSet::from_iter(vec![Cow::Owned(b"ab".to_vec()), Cow::Owned(b"zz".to_vec())]);
        \\    assert_eq!(a.union(&b).count(), 3usize);
        \\    assert_eq!(a.intersection(&b).count(), 1usize);
        \\    assert_eq!(char::from(65u8), 'A');
        \\    assert_eq!(f64::from(17u32), 17.0);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "boxed generic iterators poll only on demand" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\use std::cell::Cell;
        \\fn passthrough<'a, I: Iterator<Item = usize> + 'a>(it: I)
        \\    -> Box<dyn Iterator<Item = usize> + 'a> { Box::new(it) }
        \\#[test] fn check_stream() {
        \\    let polls = Cell::new(0usize);
        \\    let source = (1usize..6usize).filter_map(|n| {
        \\        polls.set(polls.get() + 1usize);
        \\        if n == 2usize { None } else { Some(n) }
        \\    });
        \\    let mut it = passthrough(source);
        \\    // Catch eager collection before running the unbounded case.
        \\    assert_eq!(polls.get(), 0usize);
        \\    assert_eq!(it.next(), Some(1usize));
        \\    assert_eq!(polls.get(), 1usize);
        \\    assert_eq!(it.next(), Some(3usize));
        \\    assert_eq!(polls.get(), 3usize);
        \\    let infinite = std::iter::repeat(7usize).map(|x| x + 1);
        \\    let mut stream = passthrough(infinite);
        \\    assert_eq!(stream.next(), Some(8usize));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "slab rollover preserves live allocations and page layouts" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\#[test] fn check_slab() {
        \\    let live = Box::new(99usize);
        \\    for i in 0usize..10001usize {
        \\        let b = Box::new(i);
        \\        let mut v = Vec::new();
        \\        for j in 0usize..35usize { v.push(i + j); }
        \\        let mut s = String::from("abc");
        \\        s.push_str("0123456789012345678901234567890123456789");
        \\        assert_eq!(s.len(), 43usize);
        \\        assert_eq!(v[0], *b);
        \\        assert_eq!(v[34], i + 34usize);
        \\    }
        \\    {
        \\        let mut large = vec![1u8; 70001usize];
        \\        large.push(2u8);
        \\        assert_eq!(large[70000], 1u8);
        \\        assert_eq!(large[70001], 2u8);
        \\    }
        \\    assert_eq!(*live, 99usize);
        \\    unsafe {
        \\        let small = std::alloc::Layout::new::<u64>();
        \\        let p = std::alloc::alloc_zeroed(small);
        \\        assert_eq!(*(p as *mut u64), 0u64);
        \\        std::alloc::dealloc(p, small);
        \\        let Ok(layout) = std::alloc::Layout::from_size_align(128usize, 64usize) else { panic!() };
        \\        let q = std::alloc::alloc_zeroed(layout);
        \\        assert_eq!((q as usize) % 64usize, 0usize);
        \\        assert_eq!(*q.add(127usize), 0u8);
        \\        std::alloc::dealloc(q, layout);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "owned vector cursor persists across calls" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "cursor",
        \\type Cursor = std::vec::IntoIter<usize>;
        \\fn make(v: Vec<usize>) -> Cursor { v.into_iter() }
        \\fn boxed<'a>(v: Vec<usize>) -> Box<dyn Iterator<Item = usize> + 'a> {
        \\    Box::new(v.into_iter().map(|n| n + 1))
        \\}
        \\fn drain(it: impl Iterator<Item = usize>) -> Cursor {
        \\    it.collect::<Vec<_>>().into_iter()
        \\}
        \\fn forward<I: IntoIterator<Item = usize>>(it: I) -> Cursor {
        \\    drain(it.into_iter().map(Into::into))
        \\}
        \\fn project(v: Vec<usize>, first: bool) -> Box<dyn Iterator<Item = usize>> {
        \\    fn attach(it: impl Iterator<Item = usize>, f: impl Fn(usize) -> usize)
        \\        -> impl Iterator<Item = (usize, usize)> {
        \\        it.map(move |n| (n, f(n)))
        \\    }
        \\    let rows: Vec<_> = match first {
        \\        true => attach(v.into_iter(), |n| n + 1usize).collect(),
        \\        false => attach(v.into_iter(), |n| n + 2usize).collect(),
        \\    };
        \\    Box::new(rows.into_iter().map(|(_, key)| key))
        \\}
        \\#[test] fn check_cursor() -> Result<(), usize> {
        \\    let mut projected = 0usize;
        \\    for key in project(vec![2usize, 3usize], false) { projected += key; }
        \\    assert_eq!(projected, 9usize);
        \\    let mut sum = 0usize;
        \\    for n in boxed(vec![1usize, 2usize]) { sum += n; }
        \\    assert_eq!(sum, 5usize);
        \\    let mut forwarded = forward((1usize..4usize).map(|n| n + 1));
        \\    assert_eq!(forwarded.next(), Some(2usize));
        \\    assert_eq!(forwarded.count(), 2usize);
        \\    let mut it = make(vec![2usize, 4usize, 6usize, 8usize]);
        \\    assert_eq!(it.next(), Some(2usize));
        \\    assert_eq!(it.as_slice().len(), 3usize);
        \\    assert_eq!(it.clone().count(), 3usize);
        \\    assert_eq!(it.size_hint().0, 3usize);
        \\    let rest: Vec<usize> = it.clone().collect();
        \\    assert_eq!(rest.iter().position(|&n| n == 6usize), Some(1usize));
        \\    let mut total = 0usize;
        \\    for n in it.clone() { total += n; }
        \\    assert_eq!(total, 18usize);
        \\    assert_eq!(it.nth(1), Some(6usize));
        \\    let tail = &mut it;
        \\    assert_eq!(tail.len(), 1usize);
        \\    assert_eq!(tail.next_back(), Some(8usize));
        \\    assert_eq!(it.as_slice().len(), 0usize);
        \\    assert!(it.next().is_none());
        \\    Ok(())
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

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

test "generic FnMut byte lines support slice and Vec membership and byte array equality" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "byte_lines",
        \\fn visit<F: FnMut(&[u8]) -> Result<bool, std::io::Error>>(mut f: F) {
        \\    assert!(f(&[b'-']).unwrap());
        \\    assert!(!f(b"--").unwrap());
        \\    assert!(!f(b"x").unwrap());
        \\    assert!(f(b"x\x00").is_err());
        \\}
        \\#[test] fn check_lines() {
        \\    let ints: &[i32] = &[-3, 7];
        \\    assert!(ints.contains(&-3));
        \\    assert!(["abc", "def"].contains(&"def"));
        \\    assert!(![String::from("abc")].contains(&String::from("ab")));
        \\    visit(|slice| {
        \\        if slice.contains(&b'\x00') {
        \\            return Err(std::io::Error::other("NUL"));
        \\        }
        \\        let vec = vec![7u32, 42u32];
        \\        assert!(vec.contains(&42u32));
        \\        assert!(!vec.contains(&2u32));
        \\        Ok(slice == b"-")
        \\    });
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

test "projected and module-qualified functions share callback and direct dispatch" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "projection",
        \\use std::io;
        \\trait Convert: Sized {
        \\    fn code(n: i32) -> Self;
        \\    fn message<T: std::fmt::Display>(value: T) -> Self { Self::code(42) }
        \\}
        \\impl Convert for io::Error {
        \\    fn code(n: i32) -> Self { io::Error::from_raw_os_error(n) }
        \\}
        \\trait Source { type Failure: Convert; }
        \\struct Input;
        \\impl Source for Input { type Failure = io::Error; }
        \\fn convert<S: Source>(_: S, r: Result<u8, i32>) -> Result<u8, S::Failure> {
        \\    r.map_err(S::Failure::code)
        \\}
        \\fn direct<S: Source>(_: S) -> S::Failure { <S as Source>::Failure::code(13) }
        \\#[test] fn check_projection() {
        \\    assert_eq!(convert(Input, Err(7)).unwrap_err().raw_os_error().unwrap(), 7);
        \\    assert_eq!(direct(Input).raw_os_error().unwrap(), 13);
        \\    let r: Result<u8, &str> = Err("bad");
        \\    assert_eq!(r.map_err(io::Error::message).unwrap_err().raw_os_error().unwrap(), 42);
        \\    assert_eq!(io::Error::message(5u64).raw_os_error().unwrap(), 42);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic parser callbacks accept qualified FromStr and closures" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "callbacks",
        \\use std::str::FromStr;
        \\fn apply<F, T, E>(text: &str, f: F) -> Result<T, E>
        \\where F: FnOnce(&str) -> Result<T, E> { f(text) }
        \\#[test] fn check_callbacks() {
        \\    assert_eq!(apply("-1.25e1", <f32 as FromStr>::from_str).unwrap(), -12.5f32);
        \\    assert_eq!(apply("+.25", <f64 as FromStr>::from_str).unwrap(), 0.25f64);
        \\    let err = apply("1e-", <f64 as FromStr>::from_str).unwrap_err();
        \\    assert_eq!(err.to_string(), "invalid float literal");
        \\    let bad = apply("-10", |s| match s { "11" => Ok(0_i32), _ => Err("bad") });
        \\    assert_eq!(bad.unwrap_err(), "bad");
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

test "thread sleep waits for Duration and thread calls resolve through imports" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "threads",
        \\use std::thread;
        \\use std::thread::{sleep as pause, panicking};
        \\#[test] fn check_thread() {
        \\    use std::thread::yield_now;
        \\    let dur = std::time::Duration::from_millis(1);
        \\    let start = std::time::Instant::now();
        \\    std::thread::sleep(dur);
        \\    assert!(start.elapsed().as_millis() >= 1u128);
        \\    pause(std::time::Duration::ZERO);
        \\    thread::yield_now();
        \\    yield_now();
        \\    assert!(!panicking());
        \\    assert!(!std::thread::panicking());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "time conversions, equal instants and named fixed precision fields" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "time",
        \\use std::time::{Duration, Instant};
        \\#[test] fn check_time() {
        \\    let start = Instant::now();
        \\    assert_eq!(start.duration_since(start), Duration::ZERO);
        \\    assert_eq!(start.checked_duration_since(start).unwrap().as_nanos(), 0u128);
        \\    assert_eq!(start.saturating_duration_since(start).as_secs(), 0);
        \\    let d = Duration::new(2, 1_004_005_600);
        \\    assert_eq!(d.as_secs(), 3);
        \\    assert_eq!(d.as_millis(), 3004u128);
        \\    assert_eq!(d.as_micros(), 3004005u128);
        \\    assert_eq!(d.subsec_nanos(), 4005600);
        \\    assert_eq!(Duration::from_secs(1).as_nanos(), 1000000000u128);
        \\    assert_eq!(Duration::from_millis(500).as_secs_f32(), 0.5f32);
        \\    assert_eq!(Duration::from_micros(1200).subsec_millis(), 1);
        \\    assert_eq!(Duration::from_nanos(1200).subsec_micros(), 1);
        \\    assert_eq!(format!("{secs:0.6}s {n}", n = d.as_secs(), secs = d.as_secs_f64()), "3.004006s 3");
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

test "shared directory cache keeps weak payload identity across lock scopes" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "cache",
        \\use std::sync::{Arc, Weak, RwLock};
        \\use std::collections::HashMap;
        \\use std::ffi::{OsString, OsStr};
        \\#[test] fn check_cache() {
        \\    let cache: Arc<RwLock<HashMap<OsString, Weak<usize>>>> = Arc::new(RwLock::new(HashMap::new()));
        \\    let value = Arc::new(42usize);
        \\    let a = Arc::clone(&value);
        \\    let b = Clone::clone(&value);
        \\    let c = value.clone();
        \\    assert_eq!(Arc::strong_count(&value), 4usize);
        \\    drop(a);
        \\    drop(b);
        \\    drop(c);
        \\    assert_eq!(Arc::strong_count(&value), 1usize);
        \\    let w = Arc::downgrade(&value);
        \\    assert_eq!(Arc::weak_count(&value), 1usize);
        \\    drop(w);
        \\    assert_eq!(Arc::weak_count(&value), 0usize);
        \\    let key = OsStr::new("parent");
        \\    {
        \\        let mut map = cache.write().unwrap();
        \\        map.insert(key.to_os_string(), Arc::downgrade(&value));
        \\        assert!(cache.try_read().is_err());
        \\    }
        \\    let map = cache.read().unwrap();
        \\    let weak = map.get(key).unwrap();
        \\    let hit = weak.upgrade().unwrap();
        \\    assert!(Arc::ptr_eq(&value, &hit));
        \\    assert_eq!(*Weak::clone(weak).upgrade().unwrap(), 42usize);
        \\    assert!(Weak::new().upgrade().is_none());
        \\}
        \\#[test] fn check_guards() {
        \\    let mut lock = RwLock::new(1usize);
        \\    *lock.get_mut().unwrap() = 3usize;
        \\    {
        \\        let a = lock.read().unwrap();
        \\        let b = lock.try_read().unwrap();
        \\        assert_eq!(*a, *b);
        \\        assert!(lock.try_write().is_err());
        \\    }
        \\    {
        \\        let mut w = lock.try_write().unwrap();
        \\        *w += 1usize;
        \\    }
        \\    for i in 0usize..2usize {
        \\        let mut w = lock.write().unwrap();
        \\        if i == 0usize { continue; }
        \\        *w += 1usize;
        \\    }
        \\    assert_eq!(lock.into_inner().unwrap(), 5usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "scoped mutex mapping, atomic updates and boxed mutable captures" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sync",
        \\use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        \\#[test] fn check_lock() {
        \\    let m = Some(3usize).map(std::sync::Mutex::new).unwrap();
        \\    {
        \\        let mut guard = m.lock().unwrap();
        \\        *guard += 4usize;
        \\    }
        \\    let guard = m.lock().unwrap();
        \\    assert_eq!(*guard, 7usize);
        \\}
        \\#[test] fn check_atomic() {
        \\    let flag = AtomicBool::new(false);
        \\    flag.store(true, Ordering::Release);
        \\    assert!(flag.load(Ordering::Acquire));
        \\    assert!(flag.swap(false, Ordering::SeqCst));
        \\    assert!(!flag.load(Ordering::Relaxed));
        \\    let count = AtomicUsize::new(4);
        \\    assert_eq!(count.fetch_add(3, Ordering::AcqRel), 4usize);
        \\    assert_eq!(count.load(Ordering::SeqCst), 7usize);
        \\}
        \\#[test] fn check_box() {
        \\    let mut n = 1usize;
        \\    let mut f = Box::new(move |x: usize| -> usize { n += x; n });
        \\    assert_eq!(f(2usize), 3usize);
        \\    assert_eq!(f(4usize), 7usize);
        \\}
        \\#[test] fn check_erased() {
        \\    let n = 4usize;
        \\    let f: std::sync::Arc<dyn Fn(usize) -> usize + Send + Sync> = std::sync::Arc::new(move |x| x + n);
        \\    let g = move |x: usize| -> usize { f(x) };
        \\    assert_eq!(g(3usize), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 4);
}

test "deferred join drains messages from cloned senders in order" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "channel",
        \\#[test] fn check_channel() {
        \\    let (tx, rx) = std::sync::mpsc::channel::<usize>();
        \\    let reader = std::thread::spawn(move || -> usize {
        \\        let mut digits = 0usize;
        \\        for digit in rx.iter() { digits = digits * 10usize + digit; }
        \\        digits
        \\    });
        \\    let other = tx.clone();
        \\    tx.send(4usize).unwrap();
        \\    drop(tx);
        \\    other.send(2usize).unwrap();
        \\    drop(other);
        \\    assert_eq!(reader.join().unwrap(), 42usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "path buffers preserve component boundaries and independent storage" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "paths",
        \\#[test] fn check_paths() {
        \\    let os = std::ffi::OsStr::new("/tmp/config").to_os_string();
        \\    let config = std::path::PathBuf::from(os);
        \\    assert_eq!(config.as_path().to_str().unwrap(), "/tmp/config");
        \\    let path = std::path::Path::new("/tmp//./a.tar.gz");
        \\    assert!(path.is_absolute());
        \\    assert!(!path.starts_with("/tm"));
        \\    assert!(path.ends_with("tmp/a.tar.gz"));
        \\    assert_eq!(path.components().count(), 3usize);
        \\    assert_eq!(path.strip_prefix("/tmp").unwrap().to_str().unwrap(), "a.tar.gz");
        \\    assert_eq!(path.file_stem().unwrap().to_str().unwrap(), "a.tar");
        \\    let mut buf = path.to_path_buf();
        \\    assert!(buf.pop());
        \\    buf.push("b");
        \\    assert_eq!(buf.as_path().to_str().unwrap(), "/tmp/b");
        \\    assert_eq!(path.with_extension("xz").to_str().unwrap(), "/tmp//./a.tar.xz");
        \\    assert_eq!(buf.with_file_name(".hidden").to_str().unwrap(), "/tmp/.hidden");
        \\    assert_eq!(path.extension().unwrap().to_str().unwrap(), "gz");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic borrowed Encode dispatch selects str, primitive and owned String impls" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\trait Encode { fn encode(&self) -> usize; }
        \\impl Encode for str { fn encode(&self) -> usize { self.len() } }
        \\macro_rules! numeric {
        \\    ($ty:ident) => { impl Encode for $ty { fn encode(&self) -> usize { *self as usize } } }
        \\}
        \\numeric!(u64);
        \\impl Encode for String { fn encode(&self) -> usize { self.len() + 10 } }
        \\fn run<T: Encode>(v: &T) -> usize { v.encode() }
        \\fn run_text<T: Encode + ?Sized>(v: &T) -> usize { v.encode() }
        \\#[test] fn check_encode() {
        \\    assert_eq!(run_text("summary"), 7usize);
        \\    assert_eq!((&"abc").encode(), 3usize);
        \\    let n = 42u64;
        \\    assert_eq!(run(&n), 42usize);
        \\    assert_eq!(n.encode(), 42usize);
        \\    let s = String::from("abc");
        \\    assert_eq!(run(&s), 13usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "atomic-gated function accepts a static trait reference from a concrete const" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\trait Log { fn level(&self) -> usize; }
        \\struct Logger(());
        \\struct NopLogger;
        \\impl Log for Logger { fn level(&self) -> usize { 7 } }
        \\impl Log for NopLogger { fn level(&self) -> usize { 0 } }
        \\const LOGGER: &'static Logger = &Logger(());
        \\static mut DEFAULT: &'static dyn Log = &NopLogger;
        \\#[cfg(target_has_atomic = "ptr")]
        \\fn level(log: &'static dyn Log) -> usize { log.level() }
        \\#[test] fn check_logger() {
        \\    assert!(cfg!(target_has_atomic = "ptr"));
        \\    assert_eq!(level(LOGGER), 7usize);
        \\    let default_log = unsafe { DEFAULT };
        \\    assert_eq!(level(default_log), 0usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "const trait reference slice preserves each vtable through iteration" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dispatch",
        \\mod scores {
        \\    pub trait Score { fn value(&self) -> usize { 3 } }
        \\    pub const ITEMS: &[&dyn Score] = &[&First, &Second, &First];
        \\    struct First;
        \\    struct Second;
        \\    impl Score for First {}
        \\    impl Score for Second { fn value(&self) -> usize { 7 } }
        \\}
        \\#[test] fn check_items() {
        \\    let mut n = 0usize;
        \\    for &item in scores::ITEMS.iter() { n = n * 10 + item.value(); }
        \\    assert_eq!(n, 373usize);
        \\    for item in scores::ITEMS.iter().copied() { n += item.value(); }
        \\    assert_eq!(n, 386usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "qualified constants and statics use the declaring module" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "qualified",
        \\const N: usize = 1;
        \\mod outer {
        \\    pub const N: usize = 2;
        \\    static TEXT: &'static str = "parent\n";
        \\    pub mod inner {
        \\        const N: usize = 3;
        \\        pub fn check() {
        \\            assert_eq!(super::TEXT.trim_end(), "parent");
        \\            assert_eq!(crate::outer::N, 2);
        \\            assert_eq!(super::super::N, 1);
        \\            assert_eq!(self::N, 3);
        \\            assert_eq!(super::inner::N, 3);
        \\        }
        \\    }
        \\}
        \\#[test] fn check_paths() { outer::inner::check(); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "scoped recursive defaults, shared static initialization and argv extension" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "flags",
        \\mod markers { pub struct Format; }
        \\#[derive(Default)] struct Format { bytes: Vec<u8>, path: std::path::PathBuf }
        \\#[derive(Default)] enum Choice { First, #[default] Second }
        \\enum Mode { Off, On }
        \\impl Default for Mode { fn default() -> Self { Mode::On } }
        \\#[derive(Default)] struct Flags {
        \\    format: Format, choice: Choice, mode: Mode, special: Option<u8>,
        \\    quiet: bool, count: usize, text: String, keys: std::collections::BTreeSet<u8>,
        \\}
        \\fn shared(n: usize) -> &'static usize {
        \\    use std::sync::OnceLock;
        \\    static VALUE: OnceLock<usize> = OnceLock::new();
        \\    VALUE.get_or_init(|| n)
        \\}
        \\#[test] fn check_flags() {
        \\    let mut flags = Flags::default();
        \\    assert!(!flags.quiet);
        \\    assert_eq!(flags.count, 0);
        \\    assert!(flags.format.bytes.is_empty());
        \\    assert!(flags.special.take().is_none());
        \\    assert!(matches!(flags.choice, Choice::Second));
        \\    assert!(matches!(flags.mode, Mode::On));
        \\    let format: Format = Default::default();
        \\    assert!(format.bytes.is_empty());
        \\    assert_eq!(*shared(7), 7);
        \\    assert_eq!(*shared(9), 7);
        \\    static OTHER: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
        \\    assert!(OTHER.get().is_none());
        \\    assert!(OTHER.set(3).is_ok());
        \\    assert_eq!(OTHER.set(4).unwrap_err(), 4);
        \\    assert_eq!(*OTHER.get().unwrap(), 3);
        \\    let mut args: Vec<std::ffi::OsString> = Vec::new();
        \\    args.extend(std::env::args_os().skip(1));
        \\    assert!(args.is_empty());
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

test "iterator closure preserves a qualified Result alias and lazy Option fallback" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alias_iter",
        \\struct Error { other: bool }
        \\mod events {
        \\    pub struct Error { pub level: usize }
        \\    impl Error { pub fn depth(&self) -> usize { self.level } }
        \\    pub type Result<T> = ::std::result::Result<T, Error>;
        \\}
        \\struct Cursor { pending: Option<events::Result<usize>> }
        \\impl Iterator for Cursor {
        \\    type Item = events::Result<usize>;
        \\    fn next(&mut self) -> Option<events::Result<usize>> {
        \\        self.pending.take().or_else(|| Some(Ok(7usize)))
        \\    }
        \\}
        \\#[test] fn check_alias() {
        \\    let mut it = Some(Cursor { pending: Some(Err(events::Error { level: 3 })) });
        \\    let ev = match it.as_mut().and_then(|c| c.next()) {
        \\        Some(ev) => ev,
        \\        None => panic!("missing event"),
        \\    };
        \\    let depth = match ev { Err(e) => e.depth(), Ok(n) => n };
        \\    assert_eq!(depth, 3usize);
        \\    assert_eq!(it.as_mut().and_then(|c| c.next()).unwrap().unwrap(), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "closure path results specialize generic arguments and unit parameters stay bound" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "closure_path",
        \\fn wrap<P: AsRef<std::path::Path>>(p: P) -> std::path::PathBuf {
        \\    p.as_ref().to_path_buf()
        \\}
        \\fn after_unit(unit: (), n: usize) -> usize { let _ = unit; n }
        \\#[test] fn check_closure_path() {
        \\    let dir = std::path::Path::new("/tmp");
        \\    let make_git = || dir.join(".git");
        \\    assert_eq!(wrap(make_git()).to_str().unwrap(), "/tmp/.git");
        \\    assert_eq!(after_unit((), 7usize), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic PathBuf borrow takes precedence over AsRef on str" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "path_borrow",
        \\use std::path::{Path, PathBuf};
        \\struct Other;
        \\impl AsRef<Other> for str {
        \\    fn as_ref(&self) -> &Other { &Other }
        \\}
        \\struct Paths { items: Vec<PathBuf> }
        \\impl Paths {
        \\    fn add<P: AsRef<Path>>(&mut self, path: P) {
        \\        self.items.push(path.as_ref().to_path_buf());
        \\    }
        \\}
        \\#[test] fn check_path_borrow() {
        \\    let input = vec![PathBuf::from("first"), PathBuf::from("second")];
        \\    let mut paths = Paths { items: vec![] };
        \\    paths.add(&input[0]);
        \\    for path in input.iter().skip(1) { paths.add(path); }
        \\    assert_eq!(paths.items.len(), 2usize);
        \\    assert_eq!(paths.items[0].as_path().to_str().unwrap(), "first");
        \\    assert_eq!(paths.items[1].as_path().to_str().unwrap(), "second");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic method retains a concrete slice hint alongside a borrowed path" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_hint",
        \\use std::fs;
        \\use std::path::Path;
        \\struct Scan { ready: bool }
        \\impl Scan {
        \\    fn inspect<P: AsRef<Path>>(&self, path: P, entries: &[fs::DirEntry]) -> (Scan, Option<usize>) {
        \\        let _dir: &Path = path.as_ref();
        \\        (Scan { ready: self.ready }, Some(entries.len()))
        \\    }
        \\}
        \\fn allowed(scan: Option<&Scan>) -> bool {
        \\    scan.is_none_or(|s| s.ready)
        \\}
        \\#[test] fn check_slice_hint() {
        \\    let scan = Scan { ready: false };
        \\    let (next, count) = scan.inspect(Path::new("."), &[]);
        \\    assert_eq!(count.unwrap(), 0usize);
        \\    assert!(!allowed(Some(&next)));
        \\    assert!(allowed(None));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "command builder owns arguments and distinguishes a nonzero exit from spawn failure" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "process",
        \\use std::process::{Command, Stdio};
        \\use std::io::Read;
        \\#[test] fn check_command() {
        \\    let mut cmd = Command::new("/bin/sh");
        \\    cmd.arg("-c").args(["exit 7"]).stdin(Stdio::null());
        \\    assert_eq!(format!("{:?}", cmd), "\"/bin/sh\" \"-c\" \"exit 7\"");
        \\    let status = cmd.status().unwrap();
        \\    assert!(!status.success());
        \\    assert_eq!(status.code().unwrap(), 7i32);
        \\    let mut child = cmd.stdout(Stdio::piped()).stderr(Stdio::inherit()).spawn().unwrap();
        \\    drop(cmd);
        \\    let pipe = child.stdout.take().unwrap();
        \\    drop(pipe);
        \\    assert_eq!(child.wait().unwrap().code().unwrap(), 7i32);
        \\    assert_eq!(child.wait().unwrap().code().unwrap(), 7i32);
        \\    assert!(Command::new("/no/such/program").spawn().is_err());
        \\    let out = Command::new("/bin/sh").arg("-c").arg("printf hi; printf err >&2").output().unwrap();
        \\    assert!(out.status.success());
        \\    assert_eq!(out.stdout.len(), 2usize);
        \\    assert_eq!(out.stderr.len(), 3usize);
        \\    let file = std::fs::File::open("build.zig").unwrap();
        \\    let mut cat = Command::new("/bin/cat");
        \\    cat.stdin(Stdio::from(file)).stdout(Stdio::piped());
        \\    let mut reader = cat.spawn().unwrap();
        \\    drop(cat);
        \\    let mut pipe = reader.stdout.take().unwrap();
        \\    let mut bytes = Vec::new();
        \\    let count = pipe.read_to_end(&mut bytes).unwrap();
        \\    drop(pipe);
        \\    assert!(reader.wait().unwrap().success());
        \\    assert_eq!(count, std::fs::read("build.zig").unwrap().len());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "borrowed and owned Cow paths display through format" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "cow_path",
        \\use std::borrow::Cow;
        \\use std::path::{Path, PathBuf};
        \\#[test] fn check_cow_path() {
        \\    assert_eq!(format!("{}", Cow::Borrowed(Path::new("a/b")).display()), "a/b");
        \\    assert_eq!(format!("{}", Cow::Owned(PathBuf::from("c/d")).display()), "c/d");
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

test "mutable enum patterns borrow the original payload through a dereference" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "payload_borrow",
        \\enum Printer { Standard(usize), Summary(usize) }
        \\fn advance(printer: &mut Printer) {
        \\    match *printer {
        \\        Printer::Standard(ref mut p) => { *p += 1usize; }
        \\        Printer::Summary(ref mut p) => { *p += 2usize; }
        \\    }
        \\}
        \\#[test] fn check_borrow() {
        \\    let mut printer = Printer::Summary(3usize);
        \\    advance(&mut printer);
        \\    match printer {
        \\        Printer::Standard(_) => assert!(false),
        \\        Printer::Summary(n) => assert_eq!(n, 5usize),
        \\    }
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

test "local DirEntry methods coexist with std::fs::DirEntry methods" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dir_entry_scope",
        \\struct DirEntry { symlink: bool }
        \\impl DirEntry {
        \\    fn new_raw(symlink: bool) -> DirEntry { DirEntry { symlink } }
        \\    fn path_is_symlink(&self) -> bool { self.symlink }
        \\}
        \\fn check_entry(raw: Option<std::fs::DirEntry>) -> bool {
        \\    if let Some(entry) = raw {
        \\        let _name = entry.file_name();
        \\    }
        \\    let local: DirEntry = DirEntry::new_raw(true);
        \\    local.path_is_symlink()
        \\}
        \\#[test] fn check_dir_entry_scope() {
        \\    assert!(check_entry(None));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Vec resize, resize_with, append and overlapping slice copy_within" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "vec_resize",
        \\#[test] fn check_resize() {
        \\    let mut bytes = vec![1u8];
        \\    bytes.resize(4, 7);
        \\    assert_eq!(bytes, vec![1u8, 7, 7, 7]);
        \\    bytes.resize(2, 9);
        \\    assert_eq!(bytes, vec![1u8, 7]);
        \\    let mut next = 7u8;
        \\    bytes.resize_with(5, || { next += 1; next });
        \\    assert_eq!(bytes, vec![1u8, 7, 8, 9, 10]);
        \\    bytes.resize_with(1, || { next += 1; next });
        \\    assert_eq!(next, 10u8);
        \\    assert_eq!(bytes.len(), 1);
        \\}
        \\#[test] fn check_rows() {
        \\    let mut rows = vec![(1usize, 2usize)];
        \\    rows.resize(4, (3usize, 4usize));
        \\    assert_eq!(rows[3].1, 4usize);
        \\    rows.resize(2, (0usize, 0usize));
        \\    let mut tail = vec![(5usize, 6usize), (7usize, 8usize)];
        \\    rows.append(&mut tail);
        \\    assert_eq!(tail.len(), 0);
        \\    assert_eq!(rows.len(), 4);
        \\    assert_eq!(rows[1].0, 3usize);
        \\    assert_eq!(rows[2].1, 6usize);
        \\    assert_eq!(rows[3].0, 7usize);
        \\}
        \\#[test] fn check_capacity_and_fill() {
        \\    let mut v = vec![1usize, 2, 3];
        \\    v.reserve_exact(8);
        \\    assert!(v.capacity() >= 11);
        \\    v.shrink_to(5);
        \\    assert!(v.capacity() >= 5);
        \\    v.shrink_to_fit();
        \\    assert_eq!(v.capacity(), v.len());
        \\    assert_eq!(v, vec![1usize, 2, 3]);
        \\    v.fill(7);
        \\    assert_eq!(v, vec![7usize, 7, 7]);
        \\    let mut n = 0usize;
        \\    v.as_mut_slice().fill_with(|| { n += 1; n });
        \\    assert_eq!(v, vec![1usize, 2, 3]);
        \\}
        \\fn left(buf: &mut [usize]) { buf.copy_within(1..5, 0); }
        \\#[test] fn check_overlap() {
        \\    let mut v = vec![1usize, 2, 3, 4, 5];
        \\    v.copy_within(..=3, 1);
        \\    assert_eq!(v, vec![1usize, 1, 2, 3, 4]);
        \\    left(v.as_mut_slice());
        \\    assert_eq!(v, vec![1usize, 2, 3, 4, 4]);
        \\}
        \\#[test] #[should_panic] fn check_dest() {
        \\    let mut v = vec![1usize, 2];
        \\    v.copy_within(.., 1);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 5);
}

test "Vec split, compaction and splice preserve ownership and order" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "vec_edits",
        \\#[test] fn check_split() {
        \\    let mut rows = vec![(1usize, 2usize), (3usize, 4usize), (5usize, 6usize)];
        \\    let tail = rows.split_off(1);
        \\    assert_eq!(rows.len(), 1);
        \\    rows.push((7usize, 8usize));
        \\    assert_eq!(tail.len(), 2);
        \\    assert_eq!(tail[0].0, 3usize);
        \\    assert_eq!(tail[1].1, 6usize);
        \\    let mut text = String::from("éabc");
        \\    let suffix = text.split_off(2);
        \\    assert_eq!(text.as_str(), "é");
        \\    assert_eq!(suffix.as_str(), "abc");
        \\}
        \\#[test] #[should_panic] fn check_bounds() {
        \\    let mut v = vec![1usize];
        \\    v.split_off(2);
        \\}
        \\#[test] #[should_panic] fn check_boundary() {
        \\    let mut text = String::from("é");
        \\    text.split_off(1);
        \\}
        \\#[test] fn check_compact() {
        \\    let mut v = vec![0usize, 1, 1, 2, 4, 1];
        \\    v.retain_mut(|x| { *x += 1; *x > 1 });
        \\    assert_eq!(v, vec![2usize, 2, 3, 5, 2]);
        \\    v.dedup();
        \\    assert_eq!(v, vec![2usize, 3, 5, 2]);
        \\    v.dedup_by(|later, earlier| {
        \\        if *later == 3 { *earlier += 10; true } else { false }
        \\    });
        \\    assert_eq!(v, vec![12usize, 5, 2]);
        \\}
        \\#[test] fn check_splice() {
        \\    let mut v = vec![1usize, 2, 3, 4];
        \\    let removed: Vec<usize> = v.splice(1..3, core::iter::once(7usize)).collect();
        \\    assert_eq!(removed, vec![2usize, 3]);
        \\    assert_eq!(v, vec![1usize, 7, 4]);
        \\    v.splice(1..1, vec![8usize, 9, 10]);
        \\    assert_eq!(v, vec![1usize, 8, 9, 10, 7, 4]);
        \\    let mut other = vec![5usize, 6, 7];
        \\    let range = 1usize..=3usize;
        \\    v.splice(range, other.drain(..2));
        \\    assert_eq!(v, vec![1usize, 5, 6, 7, 4]);
        \\    assert_eq!(other, vec![7usize]);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 5);
}

test "Vec sort_by moves whole tuples and preserves ties through borrowed patterns" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sort_pairs",
        \\#[test] fn check_pairs() {
        \\    let mut rows: Vec<(usize, i64)> = Vec::new();
        \\    rows.push((10usize, 4i64));
        \\    rows.push((20usize, -1i64));
        \\    rows.push((30usize, 4i64));
        \\    rows.push((40usize, 2i64));
        \\    let descending = true;
        \\    rows.sort_by(|(_, a), (_, b)| {
        \\        let order = a.cmp(b);
        \\        if descending { order.reverse() } else { order }
        \\    });
        \\    assert_eq!(rows[0].0, 10usize);
        \\    assert_eq!(rows[1].0, 30usize);
        \\    assert_eq!(rows[2].0, 40usize);
        \\    assert_eq!(rows[3].0, 20usize);
        \\    assert_eq!(rows[3].1, -1i64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "clone visits active payloads and calls custom Clone inside a vector" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "nested_clone",
        \\struct Number { n: usize }
        \\impl Clone for Number {
        \\    fn clone(&self) -> Self { Number { n: self.n + 1 } }
        \\}
        \\#[derive(Clone)]
        \\enum Entry { Empty, Values(Vec<Number>) }
        \\#[derive(Clone)]
        \\struct Config { value: Option<Result<Entry, Number>> }
        \\#[test] fn check_nested() {
        \\    let cfg = Config { value: Some(Ok(Entry::Values(vec![Number { n: 4usize }]))) };
        \\    let copy = cfg.clone();
        \\    match copy.value.unwrap().unwrap() {
        \\        Entry::Values(items) => assert_eq!(items[0].n, 5usize),
        \\        Entry::Empty => assert!(false),
        \\    }
        \\    let err: Result<Entry, Number> = Err(Number { n: 7usize });
        \\    match err.clone() {
        \\        Err(number) => assert_eq!(number.n, 8usize),
        \\        Ok(_) => assert!(false),
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "structural ordering compares active variants and lexicographic prefixes" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "structural_order",
        \\use std::cmp::Ordering;
        \\#[test] fn check_depth() {
        \\    let none: Option<usize> = None;
        \\    let lo = Some(2usize);
        \\    let hi = Some(3usize);
        \\    assert!(none < lo && none <= none && hi > lo && lo >= lo);
        \\    assert!(hi.is_some() && lo.is_some() && lo < hi);
        \\    assert_eq!(none.cmp(&none), Ordering::Equal);
        \\    assert_eq!(hi.partial_cmp(&lo).unwrap(), Ordering::Greater);
        \\}
        \\#[test] fn check_lexical() {
        \\    let a = (1usize, "z");
        \\    let b = (2usize, "a");
        \\    let c = (2usize, "ab");
        \\    assert!(a < b && b <= b && c > b && c >= c);
        \\    assert!("a" < "ab" && "z" <= "z" && "b" > "aa" && "ab" >= "ab");
        \\    assert_eq!(b.cmp(&c), Ordering::Less);
        \\    let short = String::from("a");
        \\    let long = String::from("ab");
        \\    assert!(short < long);
        \\}
        \\#[test] fn check_result() {
        \\    let ok: Result<usize, usize> = Ok(9usize);
        \\    let err: Result<usize, usize> = Err(1usize);
        \\    assert!(ok < err && err < Err(2usize) && ok > Ok(8usize));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "Vec sort_by compares paths in reverse through ref parameters" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sort_paths",
        \\use std::path::Path;
        \\use std::cmp::Ordering;
        \\struct Entry { path: &'static Path, id: usize }
        \\impl Entry { fn path(&self) -> &Path { self.path } }
        \\#[test] fn check_paths() {
        \\    let mut rows: Vec<Entry> = Vec::new();
        \\    rows.push(Entry { path: Path::new("dir/a"), id: 1usize });
        \\    rows.push(Entry { path: Path::new("dir/z"), id: 2usize });
        \\    rows.sort_by(|ref x, ref y| x.path().cmp(y.path()).reverse());
        \\    assert_eq!(rows[0].id, 2usize);
        \\    assert_eq!(rows[1].id, 1usize);
        \\    assert_eq!(rows[0].path().cmp(rows[1].path()), Ordering::Greater);
        \\}
        \\#[test] fn check_ordering_reverse() {
        \\    assert_eq!(Ordering::Equal.reverse(), Ordering::Equal);
        \\    assert_eq!(Ordering::Greater.reverse(), Ordering::Less);
        \\}
        \\#[test] fn check_path_normalization() {
        \\    assert_eq!(Path::new("a//./b").cmp(Path::new("a/b")), Ordering::Equal);
        \\}
        \\#[test] fn check_path_component_prefix() {
        \\    assert_eq!(Path::new("a/b").cmp(Path::new("a-")), Ordering::Less);
        \\    assert_eq!(Path::new("a-").cmp(Path::new("a/b")), Ordering::Greater);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 4);
}

test "Vec sort_by orders optional metadata timestamps with missing times last" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sort_times",
        \\use std::cmp::Ordering;
        \\use std::time::SystemTime;
        \\#[test] fn check_times() {
        \\    let md = std::fs::metadata(".").unwrap();
        \\    let modified: SystemTime = md.modified().unwrap();
        \\    let accessed = md.accessed().unwrap();
        \\    let created = md.created().unwrap();
        \\    assert_eq!(modified.cmp(&modified), Ordering::Equal);
        \\    assert_eq!(accessed.cmp(&created), created.cmp(&accessed).reverse());
        \\    let mut rows: Vec<(usize, Option<SystemTime>)> = Vec::new();
        \\    rows.push((1usize, None));
        \\    rows.push((2usize, Some(modified)));
        \\    rows.push((3usize, Some(modified)));
        \\    rows.sort_by(|(_, a), (_, b)| match (*a, *b) {
        \\        (Some(x), Some(y)) => x.cmp(&y),
        \\        (Some(_), None) => Ordering::Less,
        \\        (None, Some(_)) => Ordering::Greater,
        \\        (None, None) => Ordering::Equal,
        \\    });
        \\    assert_eq!(rows[0].0, 2usize);
        \\    assert_eq!(rows[1].0, 3usize);
        \\    assert_eq!(rows[2].0, 1usize);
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

test "cfg-gated signed atomic alias shares storage across atomic and mutable access" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_alias",
        \\use core::sync::atomic::Ordering;
        \\#[cfg(target_has_atomic = "64")]
        \\type MyAtomic = core::sync::atomic::AtomicI64;
        \\#[test] fn check_alias() {
        \\    let mut value = MyAtomic::new(0);
        \\    assert_eq!(value.load(Ordering::Relaxed), 0i64);
        \\    value.store(-3i64, Ordering::Release);
        \\    assert_eq!(value.fetch_add(5i64, Ordering::AcqRel), -3i64);
        \\    assert_eq!(*value.get_mut(), 2i64);
        \\    *value.get_mut() = 9i64;
        \\    assert_eq!(value.load(Ordering::Acquire), 9i64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "nested atomic Ordering alias coexists with cmp Ordering" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_alias",
        \\use std::{cmp::Ordering, sync::atomic::{AtomicBool, Ordering as AtomicOrdering}};
        \\fn order(o: AtomicOrdering) -> AtomicOrdering { o }
        \\#[test] fn check_alias() {
        \\    let flag = AtomicBool::new(false);
        \\    flag.store(true, AtomicOrdering::SeqCst);
        \\    assert!(flag.load(order(AtomicOrdering::Acquire)));
        \\    assert!(flag.swap(false, AtomicOrdering::AcqRel));
        \\    flag.store(true, AtomicOrdering::Release);
        \\    assert!(flag.load(AtomicOrdering::Relaxed));
        \\    assert_eq!(Ordering::Less.reverse(), Ordering::Greater);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "atomic reexports preserve Ordering for compiler_fence and swap" {
    const gpa = std.testing.allocator;
    inline for (.{ "{AtomicUsize, Ordering, compiler_fence}", "*" }) |imports| {
        var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_reexport",
            \\mod prim { pub mod atomic {
            \\    pub use core::sync::atomic::{AtomicUsize, Ordering, compiler_fence};
            \\} }
            \\use crate::prim::atomic::
        ++ imports ++ ";\n" ++
            \\fn swap_val(a: &AtomicUsize, ord: Ordering) -> usize {
            \\    compiler_fence(ord);
            \\    a.swap(5, ord)
            \\}
            \\#[test] fn check_swap() {
            \\    let a = AtomicUsize::new(7);
            \\    assert_eq!(swap_val(&a, Ordering::AcqRel), 7usize);
            \\    assert_eq!(a.load(Ordering::Acquire), 5usize);
            \\}
        , .{ .include_tests = true });
        defer ws.deinit(gpa);
        try runLoweredTests(&ws, "check_", 1);
    }
}

test "grouped imports through a reexported atomic module preserve swap types" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_module_reexport",
        \\mod primitive { pub mod sync { pub use core::sync::atomic; } }
        \\use crate::primitive::sync::atomic::{AtomicUsize, Ordering};
        \\fn swap_val(a: &AtomicUsize, ord: Ordering) -> usize { a.swap(5, ord) }
        \\#[test] fn check_swap() {
        \\    let a = AtomicUsize::new(7);
        \\    assert_eq!(swap_val(&a, Ordering::AcqRel), 7usize);
        \\    assert_eq!(a.load(Ordering::Acquire), 5usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "atomic ordering flows through branches, parameters and patterns" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_order",
        \\use core::sync::atomic::{AtomicUsize, Ordering};
        \\fn read_order(order: Ordering) -> Ordering {
        \\    match order {
        \\        Ordering::Release => Ordering::Acquire,
        \\        _ => Ordering::Relaxed,
        \\    }
        \\}
        \\#[test] fn check_order() {
        \\    let value = AtomicUsize::new(0);
        \\    let order = if value.load(Ordering::Relaxed) == 0 { Ordering::Release } else { Ordering::Relaxed };
        \\    value.store(7, order);
        \\    core::sync::atomic::fence(order);
        \\    assert_eq!(read_order(order), Ordering::Acquire);
        \\    assert_eq!(read_order(Ordering::Relaxed), Ordering::Relaxed);
        \\    assert_eq!(value.load(read_order(order)), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "atomic compare exchange returns observed values and preserves state on failure" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "exchange",
        \\use std::sync::atomic::{AtomicUsize, Ordering};
        \\static STATE: AtomicUsize = AtomicUsize::new(3usize);
        \\#[test] fn check_exchange() {
        \\    assert_eq!(STATE.compare_exchange(3usize, 7usize, Ordering::AcqRel, Ordering::Acquire).unwrap(), 3usize);
        \\    core::hint::spin_loop();
        \\    match STATE.compare_exchange(3usize, 9usize, Ordering::SeqCst, Ordering::Relaxed) {
        \\        Ok(_) => assert!(false),
        \\        Err(old) => assert_eq!(old, 7usize),
        \\    }
        \\    assert!(STATE.compare_exchange_weak(3usize, 11usize, Ordering::Relaxed, Ordering::Relaxed).is_err());
        \\    assert_eq!(STATE.load(Ordering::Acquire), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "env lookup matches whole keys and distinguishes absent empty and non-Unicode values" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "environment",
        \\use std::env;
        \\use std::ffi::OsStr;
        \\#[test] fn check_env_paths() {
        \\    assert_eq!(std::env::home_dir().unwrap().as_path().to_str().unwrap(), "/home/test");
        \\    assert_eq!(std::env::temp_dir().as_path().to_str().unwrap(), "/tmp");
        \\    let mut i = 0usize;
        \\    let expected = ["/a", "/b", "", "/c"];
        \\    for p in std::env::split_paths(OsStr::new("/a:/b::/c")) {
        \\        assert_eq!(p.as_path().to_str().unwrap(), expected[i]);
        \\        i += 1;
        \\    }
        \\    assert_eq!(i, 4usize);
        \\    let paths = env::var_os("HOME").unwrap();
        \\    for p in env::split_paths(&paths) {
        \\        assert_eq!(p.join("child").as_path().to_str().unwrap(), "/home/test/child");
        \\    }
        \\}
        \\#[test] fn check_env() {
        \\    let os = std::env::var_os("KEY").unwrap();
        \\    assert_eq!(os.into_string().unwrap().as_str(), "a=b");
        \\    assert_eq!(std::env::var("KEY").unwrap().as_str(), "a=b");
        \\    assert_eq!(std::env::var("EMPTY").unwrap().len(), 0usize);
        \\    assert!(std::env::var_os("KE").is_none());
        \\    assert!(std::env::var("MISSING").is_err());
        \\    assert!(std::env::var_os("BAD").is_some());
        \\    assert!(std::env::var("BAD").is_err());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "LazyLock initializes static strings and dependent borrowed choices once on demand" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "lazy_docs",
        \\use std::sync::LazyLock;
        \\use std::sync::atomic::{AtomicUsize, Ordering};
        \\static CALLS: AtomicUsize = AtomicUsize::new(0usize);
        \\fn make_title() -> String {
        \\    CALLS.fetch_add(1usize, Ordering::Relaxed);
        \\    "title".to_string()
        \\}
        \\static TITLE: LazyLock<String> = LazyLock::new(make_title);
        \\fn doc_long() -> &'static str {
        \\    static DOC: LazyLock<String> = LazyLock::new(|| {
        \\        CALLS.fetch_add(1usize, Ordering::Relaxed);
        \\        let mut doc = String::new();
        \\        doc.push_str("links");
        \\        doc
        \\    });
        \\    &DOC
        \\}
        \\fn doc_choices() -> &'static [&'static str] {
        \\    static CHOICES: LazyLock<Vec<String>> = LazyLock::new(|| {
        \\        CALLS.fetch_add(1usize, Ordering::Relaxed);
        \\        let mut names: Vec<String> = Vec::new();
        \\        names.push("one".to_string());
        \\        names.push("two".to_string());
        \\        names
        \\    });
        \\    static BORROWED: LazyLock<Vec<&'static str>> = LazyLock::new(|| {
        \\        CALLS.fetch_add(1usize, Ordering::Relaxed);
        \\        CHOICES.iter().map(|name| &**name).collect()
        \\    });
        \\    let direct: &'static [&'static str] = &BORROWED;
        \\    assert_eq!(direct.len(), 2usize);
        \\    &*BORROWED
        \\}
        \\#[test] fn check_docs() {
        \\    assert_eq!(CALLS.load(Ordering::Relaxed), 0usize);
        \\    assert_eq!(doc_long(), "links");
        \\    assert_eq!(doc_long(), "links");
        \\    assert_eq!(CALLS.load(Ordering::Relaxed), 1usize);
        \\    assert_eq!(doc_choices().len(), 2usize);
        \\    assert_eq!(doc_choices()[0], "one");
        \\    assert_eq!(doc_choices()[1], "two");
        \\    assert_eq!(CALLS.load(Ordering::Relaxed), 3usize);
        \\    assert_eq!(std::sync::LazyLock::force(&TITLE).as_str(), "title");
        \\    assert_eq!(TITLE.as_str(), "title");
        \\    assert_eq!(CALLS.load(Ordering::Relaxed), 4usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "OnceLock rejects replacement and get_mut borrows the stored value" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "once_methods",
        \\use std::sync::OnceLock;
        \\use std::cell::OnceCell;
        \\#[test] fn check_lock() {
        \\    let mut cell: OnceLock<u64> = OnceLock::new();
        \\    assert!(cell.get().is_none());
        \\    assert!(cell.get_mut().is_none());
        \\    cell.set(11u64).unwrap();
        \\    if let Err(value) = cell.set(22u64) {
        \\        assert_eq!(*cell.get().unwrap(), 11u64);
        \\        *cell.get_mut().unwrap() = value;
        \\    }
        \\    assert_eq!(*cell.get().unwrap(), 22u64);
        \\}
        \\#[test] fn check_cell() {
        \\    let mut cell: OnceCell<u64> = OnceCell::default();
        \\    assert_eq!(*cell.get_or_init(|| 3u64), 3u64);
        \\    assert_eq!(*cell.get_or_init(|| 4u64), 3u64);
        \\    assert_eq!(cell.take().unwrap(), 3u64);
        \\    assert!(cell.get().is_none());
        \\    cell.set(5u64).unwrap();
        \\    assert_eq!(cell.into_inner().unwrap(), 5u64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "ReadDir entry errors resolve overloaded From for io::Error" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "read_dir_from",
        \\enum MyError { Io(std::io::Error), Other }
        \\impl From<std::io::Error> for MyError {
        \\    fn from(err: std::io::Error) -> Self { MyError::Io(err) }
        \\}
        \\impl From<&str> for MyError {
        \\    fn from(_msg: &str) -> Self { MyError::Other }
        \\}
        \\#[test] fn check_entries() {
        \\    for entry in std::fs::read_dir(".").unwrap() {
        \\        match entry {
        \\            Ok(_) => {},
        \\            Err(err) => { let _ = MyError::from(err); }
        \\        }
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Unix directory entries and path metadata expose inode numbers" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "dir_entry_inode",
        \\use std::fs;
        \\use std::os::unix::fs::{DirEntryExt, MetadataExt};
        \\#[test] fn check_inode() {
        \\    let mut entries = fs::read_dir(".").unwrap();
        \\    let ent = entries.next().unwrap().unwrap();
        \\    assert_ne!(ent.ino(), 0u64);
        \\    assert_eq!(ent.ino(), ent.metadata().unwrap().ino());
        \\    let md = fs::metadata("build.zig").unwrap();
        \\    assert_eq!(md.ino(), fs::symlink_metadata("build.zig").unwrap().ino());
        \\    assert!(md.dev() != 0u64 || md.mode() != 0u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "File metadata and path metadata identify the same Unix file" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "file_identity",
        \\use std::os::unix::fs::MetadataExt;
        \\use std::os::unix::io::{AsRawFd, FromRawFd, IntoRawFd, RawFd};
        \\#[test] fn check_identity() {
        \\    let file = std::fs::File::open("build.zig").unwrap();
        \\    let fd: RawFd = file.as_raw_fd();
        \\    let owned = file.into_raw_fd();
        \\    assert_eq!(fd, owned);
        \\    let restored = unsafe { std::fs::File::from_raw_fd(owned) };
        \\    let md = restored.metadata().unwrap();
        \\    drop(restored);
        \\    let path = std::fs::metadata("build.zig").unwrap();
        \\    let dir = std::fs::metadata(".").unwrap();
        \\    assert_eq!(md.dev(), path.dev());
        \\    assert_eq!(md.ino(), path.ino());
        \\    assert_eq!(md.dev(), dir.dev());
        \\    assert_ne!(md.ino(), dir.ino());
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

test "iterator map forwards borrowed Result payload to impl Fn inside and_then" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "metadata_callback",
        \\use std::fs::Metadata;
        \\use std::io;
        \\use std::path::PathBuf;
        \\use std::time::SystemTime;
        \\fn timestamps(
        \\    paths: impl Iterator<Item = PathBuf>,
        \\    get: impl Fn(&Metadata) -> io::Result<SystemTime>,
        \\) -> impl Iterator<Item = (PathBuf, Option<SystemTime>)> {
        \\    paths.map(move |path| {
        \\        let time = path.metadata().and_then(|m| get(&m)).ok();
        \\        (path, time)
        \\    })
        \\}
        \\#[test] fn check_timestamps() {
        \\    let paths = vec![PathBuf::from("."), PathBuf::from("build.zig/child")];
        \\    let rows: Vec<_> = timestamps(paths.into_iter(), |md| md.modified()).collect();
        \\    assert_eq!(rows.len(), 2usize);
        \\    assert!(rows[0].1.is_some());
        \\    assert!(rows[1].1.is_none());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic slice calls infer elements from borrowed vectors, arrays and slices" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "generic_slice",
        \\fn join_all<P: AsRef<str>>(items: &[P]) -> usize {
        \\    items.len()
        \\}
        \\#[test] fn check_join_all() {
        \\    assert_eq!(join_all(&vec![String::from("a"), String::from("b")]), 2usize);
        \\    assert_eq!(join_all(&["x", "y"]), 2usize);
        \\    assert_eq!(join_all(&[String::from("z")][..]), 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "RefCell vector borrows release on drop, scope exit and temporary use" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "refcell_vec",
        \\use std::cell::RefCell;
        \\fn append(bytes: &mut Vec<u8>) { bytes.push(7u8); }
        \\fn length(bytes: &Vec<u8>) -> usize { bytes.len() }
        \\#[test] fn check_refcell() {
        \\    let cell: RefCell<Vec<u8>> = RefCell::new(vec![0; 8 * (1 << 10)]);
        \\    let first = cell.borrow();
        \\    let second = cell.try_borrow().unwrap();
        \\    assert_eq!(first.len(), 8192usize);
        \\    drop(first);
        \\    assert!(cell.try_borrow_mut().is_err());
        \\    drop(second);
        \\    {
        \\        let mut writer = cell.try_borrow_mut().unwrap();
        \\        assert!(cell.try_borrow().is_err());
        \\        writer.clear();
        \\    }
        \\    append(&mut *cell.borrow_mut());
        \\    assert_eq!(length(&*cell.borrow()), 1usize);
        \\    let copy = cell.clone();
        \\    assert_eq!(RefCell::clone(&copy).into_inner().len(), 1usize);
        \\    cell.borrow_mut().clear();
        \\    assert_eq!(copy.into_inner()[0], 7u8);
        \\    let old = cell.replace(vec![3u8]);
        \\    assert_eq!(old.len(), 0usize);
        \\    let taken = cell.take();
        \\    assert_eq!(taken[0], 3u8);
        \\    assert_eq!(cell.borrow().len(), 0usize);
        \\    let mut empty: RefCell<Vec<u8>> = RefCell::default();
        \\    empty.get_mut().push(5u8);
        \\    assert_eq!(empty.into_inner()[0], 5u8);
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

test "lower regression patterns" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "patterns",
        \\use std::borrow::Cow;
        \\fn classify(c: Cow<'_, str>) -> usize {
        \\    match c {
        \\        Cow::Borrowed("") => 0,
        \\        Cow::Borrowed(_) => 1,
        \\        Cow::Owned(s) => s.len(),
        \\    }
        \\}
        \\#[test] fn check_cow() {
        \\    assert_eq!(classify(Cow::Borrowed("")), 0);
        \\    assert_eq!(classify(Cow::Borrowed("hi")), 1);
        \\    assert_eq!(classify(Cow::Owned(String::from("hi"))), 2);
        \\    let mut lines: Vec<Cow<'_, str>> = Vec::new();
        \\    let line = "hello world";
        \\    let mut result = if line.is_empty() { Cow::Owned(String::new()) } else { Cow::from("") };
        \\    result += &line[0..5];
        \\    result += &line[5..];
        \\    lines.push(result);
        \\    let mut out = String::new();
        \\    for part in lines.iter() { out.push_str(part); }
        \\    assert_eq!(out, line);
        \\}
        \\#[test] fn check_result() {
        \\    let e: Result<&u32, usize> = Err(0);
        \\    assert_eq!(match e { Ok(&7) => 1, Err(1) => 2, Err(0) => 3, _ => 4 }, 3);
        \\    let v: Result<usize, &u32> = Ok(0);
        \\    assert_eq!(match v { Err(&7) => 1, Ok(1) => 2, Ok(0) => 3, _ => 4 }, 3);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "lower regression ip" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "ip",
        \\use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
        \\#[test] fn check_ip() {
        \\    let a = IpAddr::V4(Ipv4Addr::new(127,0,0,1));
        \\    let b = IpAddr::V6(Ipv6Addr::from([0u8;16]));
        \\    match a { IpAddr::V4(Ipv4Addr::UNSPECIFIED) => assert!(false), IpAddr::V4(v4) => assert!(v4.is_loopback()), _ => assert!(false) }
        \\    match b { IpAddr::V6(Ipv6Addr::LOCALHOST) => assert!(false), IpAddr::V6(v6) => assert!(v6.is_unspecified()), _ => assert!(false) }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lower regression padding" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "padding",
        \\#[test] fn check_padding() {
        \\    assert_eq!(format!("{:>8}", "hi"), "      hi");
        \\    assert_eq!(format!("{:<8}", "hi"), "hi      ");
        \\    assert_eq!(format!("{:^8}", "hi"), "   hi   ");
        \\    assert_eq!(format!("{:.3}", "hello"), "hel");
        \\    assert_eq!(format!("{:->6}", "hi"), "----hi");
        \\    assert_eq!(format!("{:>5.3}", "é猫abc"), "  é猫a");
        \\    assert_eq!(format!("{:0>5}", 42), "00042");
        \\    assert_eq!(format!("{:>5}", true), " true");
        \\    assert_eq!(format!("{:<2}", 'x'), "x ");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lower regression floats" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "floats",
        \\#[test] fn check_floats() {
        \\    assert_eq!(format!("{:.2}", f64::NAN), "NaN");
        \\    assert_eq!(format!("{:.2}", f64::INFINITY), "inf");
        \\    assert_eq!(format!("{:.2}", f64::NEG_INFINITY), "-inf");
        \\    assert_eq!(format!("{:.2}", -0.0f64), "-0.00");
        \\    assert_eq!(format!("{:.2}", 1000000000000.0f64), "1000000000000.00");
        \\    assert_eq!(format!("{:.2}", 100000000000000000000.0f64), "100000000000000000000.00");
        \\    assert_eq!(format!("{:>6.2}", 1.5f32), "  1.50");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lower regression parallelism" {
    const gpa = std.testing.allocator;
    const expected = try std.fmt.allocPrint(gpa, "{d}usize", .{try std.Thread.getCpuCount()});
    defer gpa.free(expected);
    const source = try std.mem.replaceOwned(u8, gpa,
        \\#[test] fn check_parallelism() {
        \\    let count = std::thread::available_parallelism().map_or(0, |n| n.get());
        \\    assert!(count >= 1usize);
        \\    assert_eq!(count, EXPECTED);
        \\}
    , "EXPECTED", expected);
    defer gpa.free(source);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "parallelism", source, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lower regression scope" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "scope",
        \\#[test] fn check_scope() {
        \\    let mut a = 0usize;
        \\    let mut b = 0usize;
        \\    std::thread::scope(|s| {
        \\        s.spawn(|| { a += 1; });
        \\        let h = s.spawn(|| { b += 1; });
        \\        h.join().unwrap();
        \\    });
        \\    assert_eq!(a, 1usize);
        \\    assert_eq!(b, 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lower regression unwind" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "unwind",
        \\#[test] fn check_unwind() {
        \\    assert_eq!(std::panic::catch_unwind(|| 42usize).unwrap(), 42);
        \\    assert!(std::panic::catch_unwind(|| panic!("first")).is_err());
        \\    let recovered = std::panic::catch_unwind(|| {
        \\        std::panic::catch_unwind(|| panic!("nested")).is_err()
        \\    });
        \\    assert!(recovered.unwrap());
        \\    let outer = std::panic::catch_unwind(|| {
        \\        let inner = std::panic::catch_unwind(|| panic!("inner"));
        \\        if inner.is_err() { panic!("outer"); }
        \\        0usize
        \\    });
        \\    assert!(outer.is_err());
        \\    assert_eq!(std::panic::catch_unwind(|| 7usize).unwrap(), 7);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lower regression utf8" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "utf8",
        \\#[test] fn check_utf8() {
        \\    assert!(fast_utf8_valid_up_to(b"abc").is_none());
        \\    assert_eq!(fast_utf8_valid_up_to(b"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa").unwrap(), 64usize);
        \\    assert_eq!(fast_utf8_valid_up_to(b"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\xc3x").unwrap(), 62usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Rung 9: IsTerminal, mem::swap/take, cmp::min/max, thread::scope, JoinHandle<T>, and static mut dyn Trait" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "rung9_thread",
        \\use std::fs::File;
        \\use std::io::IsTerminal;
        \\use std::sync::Arc;
        \\struct Worker { handle: Option<std::thread::JoinHandle<usize>> }
        \\fn start(n: usize) -> Worker {
        \\    Worker { handle: Some(std::thread::spawn(move || n + 1)) }
        \\}
        \\struct Holder { f: Box<dyn FnMut(usize) -> usize> }
        \\trait Value { fn value(&self) -> usize; }
        \\struct Number(usize);
        \\impl Value for Number { fn value(&self) -> usize { self.0 } }
        \\static FIRST: Number = Number(1);
        \\static SECOND: Number = Number(2);
        \\static mut CURRENT: &'static dyn Value = &FIRST;
        \\#[test] fn check_thread() {
        \\    let f = File::open("/dev/null").unwrap();
        \\    assert!(!f.is_terminal());
        \\    let mut a = 3usize;
        \\    let mut b = 8usize;
        \\    std::mem::swap(&mut a, &mut b);
        \\    assert_eq!(a, 8usize);
        \\    assert_eq!(b, 3usize);
        \\    assert_eq!(std::cmp::min(a, b), 3usize);
        \\    assert_eq!(std::cmp::max(a, b), 8usize);
        \\    assert_eq!(std::mem::take(&mut a), 8usize);
        \\    assert_eq!(a, 0usize);
        \\    let mut empty = Vec::new().into_iter();
        \\    let mut items = vec![1usize, 2].into_iter();
        \\    std::mem::swap(&mut empty, &mut items);
        \\    assert!(items.next().is_none());
        \\    assert_eq!(empty.next().unwrap(), 1usize);
        \\    assert_eq!(empty.next().unwrap(), 2usize);
        \\    assert!(std::thread::available_parallelism().map_or(0, |n| n.get()) >= 1usize);
        \\    let result = std::thread::scope(|s| {
        \\        let h = s.spawn(|| 41usize + 1);
        \\        h.join().unwrap()
        \\    });
        \\    assert_eq!(result, 42usize);
        \\    let mut worker = start(12usize);
        \\    assert_eq!(worker.handle.take().unwrap().join().unwrap(), 13usize);
        \\    assert!(worker.handle.is_none());
        \\    let mut sum = 1usize;
        \\    let mut holder = Holder { f: Box::new(move |x| { sum += x; sum }) };
        \\    assert_eq!((holder.f)(10), 11usize);
        \\    assert_eq!((holder.f)(2), 13usize);
        \\    let twice: Arc<dyn Fn(usize) -> usize> = Arc::new(|x| x * 2);
        \\    assert_eq!(twice(7), 14usize);
        \\    unsafe {
        \\        assert_eq!(CURRENT.value(), 1usize);
        \\        CURRENT = &SECOND;
        \\        assert_eq!(CURRENT.value(), 2usize);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Rung 9: structural Debug, Option/Result as_deref, char/str/Vec/Iterator/Path methods, and local enums" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "rung9_methods",
        \\use std::borrow::Cow;
        \\use std::io::{BufRead, BufReader};
        \\use std::path::Path;
        \\use std::sync::Arc;
        \\#[derive(Debug)]
        \\enum Payload { Item(usize) }
        \\#[derive(Debug)]
        \\struct Wrap(Payload);
        \\#[test] fn check_local_enum() {
        \\    enum State { A, B }
        \\    let state = match State::A { State::A => State::B, State::B => State::A };
        \\    assert!(matches!(state, State::B));
        \\}
        \\#[test] fn check_debug() {
        \\    assert_eq!(format!("{:?}", Wrap(Payload::Item(7))).as_str(), "Wrap(Item(7))");
        \\}
        \\#[test] fn check_cow() {
        \\    assert_eq!(format!("{}", Cow::from("hi")).as_str(), "hi");
        \\}
        \\#[test] fn check_format_args() {
        \\    assert_eq!(format!("{}", format_args!("x{}", 3usize)).as_str(), "x3");
        \\}
        \\#[test] fn check_as_deref_vec() {
        \\    let bytes = Some(vec![4u8, 5]);
        \\    assert_eq!(bytes.as_deref().unwrap()[1], 5u8);
        \\    let none_bytes: Option<Vec<u8>> = None;
        \\    assert!(none_bytes.as_deref().is_none());
        \\}
        \\#[test] fn check_as_deref_string() {
        \\    let text: String = From::from("abc");
        \\    assert_eq!(Some(text).as_deref().unwrap(), "abc");
        \\}
        \\#[test] fn check_as_deref_result() {
        \\    let ok: Result<String, usize> = Ok(String::from("yes"));
        \\    assert_eq!(ok.as_deref().unwrap(), "yes");
        \\}
        \\#[test] fn check_chars() {
        \\    assert!('a'.is_ascii());
        \\    assert!('\n'.is_control());
        \\    assert!(!'é'.is_ascii());
        \\    assert_eq!('é'.len_utf8(), 2usize);
        \\    let mut buf = [0u8; 4];
        \\    assert_eq!('é'.encode_utf8(&mut buf), "é");
        \\}
        \\#[test] fn check_split() {
        \\    assert_eq!("a,b,".split_terminator(',').count(), 2usize);
        \\    assert_eq!("a,b".split_inclusive(',').next().unwrap(), "a,");
        \\    let (left, right) = "abc".split_at(1);
        \\    assert_eq!(left, "a");
        \\    assert_eq!(right, "bc");
        \\}
        \\#[test] fn check_char_indices() {
        \\    let (index, ch) = "éx".char_indices().nth(1).unwrap();
        \\    assert_eq!(index, 2usize);
        \\    assert_eq!(ch, 'x');
        \\}
        \\#[test] fn check_vec() {
        \\    let mut v = vec![1usize, 8, 2, 2, 9, 3];
        \\    assert!(v.capacity() >= 6usize);
        \\    assert_eq!(v.remove(1), 8usize);
        \\    assert_eq!(v.swap_remove(3), 9usize);
        \\    assert_eq!(v[3], 3usize);
        \\    v.truncate(3);
        \\    v.reverse();
        \\    v.dedup_by(|a, b| *a == *b);
        \\    assert_eq!(v.len(), 2usize);
        \\    assert_eq!(v[0], 2usize);
        \\    assert_eq!(v.into_iter().next_back().unwrap(), 1usize);
        \\}
        \\#[test] fn check_string_bytes() {
        \\    let mut s = String::with_capacity(8);
        \\    s.push_str("hi");
        \\    assert_eq!(s.into_bytes()[1], b'i');
        \\}
        \\#[test] fn check_concat() {
        \\    let joined: String = ["ab", "cd"].concat();
        \\    assert_eq!(joined.as_str(), "abcd");
        \\}
        \\#[test] fn check_arc_slice() {
        \\    let shared = Arc::<[usize]>::from(vec![6usize, 7]);
        \\    assert_eq!(shared[1], 7usize);
        \\}
        \\#[test] fn check_cycle() {
        \\    assert_eq!((1usize..4).cycle().nth(4).unwrap(), 2usize);
        \\}
        \\#[test] fn check_chain() {
        \\    assert_eq!((0usize..2).chain(5usize..7).last().unwrap(), 6usize);
        \\}
        \\#[test] fn check_for_each() {
        \\    let mut total = 0usize;
        \\    (1usize..4).for_each(|n| total += n);
        \\    assert_eq!(total, 6usize);
        \\}
        \\#[test] fn check_find_map() {
        \\    assert_eq!((0usize..5).find_map(|n| if n > 2 { Some(n) } else { None }).unwrap(), 3usize);
        \\}
        \\#[test] fn check_while_adapters() {
        \\    assert_eq!((0usize..8).skip_while(|n| *n < 2).take_while(|n| *n < 5).count(), 3usize);
        \\}
        \\#[test] fn check_repeat_with() {
        \\    assert_eq!(std::iter::repeat_with(|| 9usize).nth(2).unwrap(), 9usize);
        \\}
        \\#[test] fn check_ancestors() {
        \\    assert_eq!(Path::new("/a/b/c").ancestors().count(), 4usize);
        \\}
        \\#[test] fn check_split_paths() {
        \\    assert_eq!(std::env::split_paths("/x:/y").count(), 2usize);
        \\}
        \\#[test] fn check_buf_lines() {
        \\    assert_eq!(BufReader::new(b"a\r\nb\n".as_slice()).lines().count(), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 23);
}

test "Rung 9: AtomicPtr, UnsafeCell, thread_local!, Mutex::try_lock, and dyn io::Read" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "rung9_ptr",
        \\use std::cell::UnsafeCell;
        \\use std::sync::atomic::{AtomicPtr, Ordering};
        \\use std::sync::Mutex;
        \\thread_local! { static TL_VAL: usize = 99; }
        \\fn read_pair(read_from: &mut dyn std::io::Read) {
        \\    let mut buf = [0u8; 2];
        \\    assert_eq!(read_from.read(&mut buf).unwrap(), 2usize);
        \\    assert_eq!(buf[0], b'a');
        \\    assert_eq!(buf[1], b'b');
        \\}
        \\#[test] fn check_ptr() {
        \\    let slot: AtomicPtr<usize> = AtomicPtr::new(core::ptr::null_mut());
        \\    let raw = Box::into_raw(Box::new(42usize));
        \\    let old = slot.compare_exchange(core::ptr::null_mut(), raw, Ordering::SeqCst, Ordering::SeqCst).unwrap();
        \\    assert!(old.is_null());
        \\    let ptr = slot.compare_exchange(raw, core::ptr::null_mut(), Ordering::SeqCst, Ordering::SeqCst).unwrap();
        \\    unsafe {
        \\        assert_eq!(*ptr.as_ref().unwrap(), 42usize);
        \\        let owned = Box::from_raw(ptr);
        \\        assert_eq!(*owned, 42usize);
        \\    }
        \\    let cell = UnsafeCell::new(None::<usize>);
        \\    unsafe { *cell.get() = Some(7); }
        \\    assert_eq!(cell.into_inner(), Some(7));
        \\    assert_eq!(TL_VAL.with(|v| *v), 99usize);
        \\    assert!(Mutex::new(10usize).try_lock().is_ok());
        \\    let mut input: &[u8] = b"abc".as_slice();
        \\    read_pair(&mut input);
        \\    assert_eq!(input.len(), 1usize);
        \\    assert_eq!(input[0], b'c');
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "prelude and qualified drop consume raw Box temporaries alongside a Drop impl" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "drop_box",
        \\use std::sync::atomic::AtomicPtr;
        \\struct Slot { data: AtomicPtr<usize>, drops: *mut usize }
        \\impl Slot {
        \\    fn discard(&self, ptr: *mut usize) {
        \\        drop(unsafe { Box::from_raw(ptr) });
        \\    }
        \\}
        \\impl Drop for Slot {
        \\    fn drop(&mut self) {
        \\        let ptr = *self.data.get_mut();
        \\        if !ptr.is_null() {
        \\            unsafe { *self.drops += 1usize; }
        \\            core::mem::drop(unsafe { Box::from_raw(ptr) });
        \\        }
        \\    }
        \\}
        \\#[test] fn check_drop() {
        \\    let ptr = Box::into_raw(Box::new(42usize));
        \\    let mut drops = 0usize;
        \\    let slot = Slot { data: AtomicPtr::new(ptr), drops: &mut drops };
        \\    slot.discard(Box::into_raw(Box::new(7usize)));
        \\    let owned = Box::new(slot);
        \\    std::mem::drop(owned);
        \\    assert_eq!(drops, 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "marker fields and volatile access through uninitialized storage survive a Box round trip" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "marker_storage",
        \\use std::marker::PhantomData;
        \\use core::mem::MaybeUninit;
        \\struct Entry { marker: PhantomData<u32>, value: u32 }
        \\#[test] fn check_storage() {
        \\    let mut slot = MaybeUninit::<u32>::uninit();
        \\    unsafe {
        \\        core::ptr::write_volatile(slot.as_mut_ptr(), 37u32);
        \\        let value = core::ptr::read_volatile(slot.as_ptr());
        \\        let raw = Box::into_raw(Box::new(Entry { marker: PhantomData, value }));
        \\        let entry = Box::from_raw(raw);
        \\        assert_eq!(entry.value, 37u32);
        \\        assert_eq!(core::mem::size_of::<Entry>(), 4usize);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "module-qualified UFCS selects the named impl and its generic default" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "qualified_ufcs",
        \\mod codec { pub mod ser {
        \\    pub trait Map {
        \\        fn bump(&mut self);
        \\        fn entry<K, V>(&mut self, _key: K, value: V) -> V { self.bump(); value }
        \\        fn end(self) -> usize;
        \\    }
        \\    pub trait Record { fn end(self) -> usize; }
        \\} }
        \\struct Map { count: usize }
        \\impl codec::ser::Record for Map { fn end(self) -> usize { 99 } }
        \\impl codec::ser::Map for Map {
        \\    fn bump(&mut self) { self.count += 1; }
        \\    fn end(self) -> usize { self.count }
        \\}
        \\#[test] fn check_qualified() {
        \\    let mut map = Map { count: 0 };
        \\    assert_eq!(codec::ser::Map::entry(&mut map, true, 42usize), 42usize);
        \\    assert_eq!(codec::ser::Map::end(map), 1usize);
        \\    assert_eq!(codec::ser::Record::end(Map { count: 0 }), 99usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "default formatter and inferred Self bind through a mutable reference impl" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "serializer_defaults",
        \\trait Formatter { fn write_null<W>(&mut self, writer: &mut W) -> usize; }
        \\struct DefaultFmt;
        \\impl Formatter for DefaultFmt {
        \\    fn write_null<W>(&mut self, writer: &mut W) -> usize { 42 }
        \\}
        \\struct Serializer<W, F = DefaultFmt> { writer: W, formatter: F }
        \\impl<W> Serializer<W> {
        \\    fn new(w: W) -> Self { Serializer::with_formatter(w, DefaultFmt) }
        \\}
        \\impl<W, F> Serializer<W, F> {
        \\    fn with_formatter(writer: W, formatter: F) -> Self { Serializer { writer, formatter } }
        \\}
        \\trait Ser { fn serialize_unit(self) -> usize; }
        \\impl<'a, W, F> Ser for &'a mut Serializer<W, F> where F: Formatter {
        \\    fn serialize_unit(self) -> usize { self.formatter.write_null(&mut self.writer) }
        \\}
        \\fn serialize<S: Ser>(s: S) -> usize { s.serialize_unit() }
        \\#[test] fn check_default_formatter() {
        \\    let mut ser = Serializer::new(7usize);
        \\    assert_eq!(serialize(&mut ser), 42usize);
        \\    assert_eq!(ser.writer, 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "closure deduplicates strings with an inferred captured HashSet and Vec" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "captured_patterns",
        \\#[test] fn check_patterns() {
        \\    let mut seen = std::collections::HashSet::new();
        \\    let mut patterns = Vec::with_capacity(4usize);
        \\    let mut add = |pat: String| {
        \\        if !seen.contains(&pat) {
        \\            seen.insert(pat.clone());
        \\            patterns.push(pat);
        \\        }
        \\    };
        \\    add(String::from("a"));
        \\    add(String::from("a"));
        \\    add(String::from("b"));
        \\    assert_eq!(patterns.len(), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "vec! filters cfg elements and infers FromStr from the return type" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "vec_parse",
        \\use std::str::FromStr;
        \\struct MyType { byte: u8 }
        \\impl FromStr for MyType {
        \\    type Err = ();
        \\    fn from_str(s: &str) -> Result<Self, Self::Err> {
        \\        Ok(MyType { byte: s.as_bytes()[0] })
        \\    }
        \\}
        \\fn defaults() -> Vec<MyType> {
        \\    vec![
        \\        #[cfg(unix)] "a".parse().unwrap(),
        \\        #[cfg(windows)] "b".parse().unwrap(),
        \\        "c".parse().unwrap(),
        \\    ]
        \\}
        \\#[test] fn check_defaults() {
        \\    let values = defaults();
        \\    assert_eq!(values.len(), 2usize);
        \\    #[cfg(unix)] assert_eq!(values[0].byte, b'a');
        \\    #[cfg(windows)] assert_eq!(values[0].byte, b'b');
        \\    assert_eq!(values[1].byte, b'c');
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

test "any on split clones leaves the original iterator intact" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "split_clone",
        \\#[test] fn check_split_clone() {
        \\    let s = "a,b,c";
        \\    let parts = s.split(',');
        \\    assert!(parts.clone().any(|t| t == "b"));
        \\    assert!(!parts.clone().any(|t| t == "z"));
        \\    let mut out = Vec::<&str>::new();
        \\    for p in parts { out.push(p); }
        \\    assert_eq!(out.len(), 3usize);
        \\    assert_eq!(out[0], "a");
        \\    assert_eq!(out[2], "c");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "binary search compares reversed label bytes and reports insertion points" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "binary_search",
        \\use core::cmp::Ordering;
        \\static LABELS: [&'static str; 3] = ["z", "ba", "ab"];
        \\fn lookup(candidate: &[u8]) -> Result<usize, usize> {
        \\    LABELS.binary_search_by(|probe| {
        \\        let bytes = probe.as_bytes();
        \\        let c = bytes.len().cmp(&candidate.len());
        \\        if c != Ordering::Equal { return c; }
        \\        let left = bytes.iter().rev();
        \\        let right = candidate.iter().rev();
        \\        left.cmp(right)
        \\    })
        \\}
        \\#[test] fn check_search() {
        \\    assert_eq!(lookup(b"ab").unwrap(), 2usize);
        \\    assert_eq!(lookup(b"z").unwrap(), 0usize);
        \\    let values = [2u16, 4u16, 8u16];
        \\    let needle = 4u16;
        \\    assert_eq!(values.binary_search(&needle).unwrap(), 1usize);
        \\    let pos = match values.binary_search_by_key(&6u16, |x| *x * 2u16) {
        \\        Ok(_) => 99usize, Err(i) => i,
        \\    };
        \\    assert_eq!(pos, 1usize);
        \\    assert_eq!(values.partition_point(|x| *x < needle), 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "stored Peekable<Chars> restores the cached character and cursor" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "peekable_chars",
        \\struct Parser<'a> {
        \\    chars: std::iter::Peekable<std::str::Chars<'a>>,
        \\}
        \\impl<'a> Parser<'a> {
        \\    fn parse(&mut self) {
        \\        assert_eq!(*self.chars.peek().unwrap(), 'é');
        \\        let saved = self.chars.clone();
        \\        assert_eq!(self.chars.peek().copied().unwrap(), 'é');
        \\        assert_eq!(self.chars.next().unwrap(), 'é');
        \\        assert_eq!(self.chars.peek().copied().unwrap(), 'x');
        \\        self.chars = saved;
        \\        assert_eq!(self.chars.next().unwrap(), 'é');
        \\        assert_eq!(self.chars.next().unwrap(), 'x');
        \\        assert!(self.chars.peek().is_none());
        \\        assert!(self.chars.next().is_none());
        \\    }
        \\}
        \\#[test] fn check_backtrack() {
        \\    let mut parser = Parser { chars: "éx".chars().peekable() };
        \\    parser.parse();
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Deref and DerefMut through Vec coerce to shared and mutable slices" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "deref_vec_slice",
        \\struct Tokens(Vec<u32>);
        \\impl std::ops::Deref for Tokens {
        \\    type Target = Vec<u32>;
        \\    fn deref(&self) -> &Vec<u32> { &self.0 }
        \\}
        \\impl std::ops::DerefMut for Tokens {
        \\    fn deref_mut(&mut self) -> &mut Vec<u32> { &mut self.0 }
        \\}
        \\fn sum(xs: &[u32]) -> u32 { xs[0] + xs[1] }
        \\fn inc(xs: &mut [u32]) { xs[1] += 1; }
        \\#[test] fn check_tokens() {
        \\    let mut tokens = Tokens(vec![10u32, 20u32]);
        \\    assert_eq!(sum(&tokens), 30);
        \\    inc(&mut tokens);
        \\    assert_eq!(sum(&tokens), 31);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic struct variant through Self associated result and field inference" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "compound_map",
        \\struct Ser<W, F> { writer: W, fmt: F }
        \\enum Compound<'a, W: 'a, F: 'a> {
        \\    Map { ser: &'a mut Ser<W, F>, flag: bool },
        \\}
        \\trait Serializer {
        \\    type SerializeMap;
        \\    fn make(self) -> Result<Self::SerializeMap, ()>;
        \\}
        \\impl<'a, W, F> Serializer for &'a mut Ser<W, F> {
        \\    type SerializeMap = Compound<'a, W, F>;
        \\    fn make(self) -> Result<Self::SerializeMap, ()> {
        \\        Ok(Compound::Map { ser: self, flag: true })
        \\    }
        \\}
        \\trait SerializeMap<W> { fn write(self, value: W) -> bool; }
        \\impl<'a, W, F> SerializeMap<W> for Compound<'a, W, F> {
        \\    fn write(self, value: W) -> bool {
        \\        match self {
        \\            Compound::Map { ser, flag } => { ser.writer = value; flag }
        \\        }
        \\    }
        \\}
        \\#[test] fn check_map() {
        \\    let writer = 0u32;
        \\    let fmt = 1u8;
        \\    let mut s = Ser { writer, fmt };
        \\    if let Ok(map) = (&mut s).make() { assert!(map.write(42u32)); }
        \\    assert_eq!(s.writer, 42u32);
        \\    let inferred = Compound::Map { flag: false, ser: &mut s };
        \\    assert!(!inferred.write(7u32));
        \\    assert_eq!(s.writer, 7u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "enum iterator collects by mutable reference and by value" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "enum_iterator",
        \\enum Stream { Items(std::vec::IntoIter<u32>), Empty }
        \\impl Iterator for Stream {
        \\    type Item = u32;
        \\    fn next(&mut self) -> Option<u32> {
        \\        match *self {
        \\            Stream::Items(ref mut it) => it.next(),
        \\            Stream::Empty => None,
        \\        }
        \\    }
        \\}
        \\impl Stream {
        \\    fn drain(&mut self) -> Vec<u32> { self.collect::<Vec<_>>() }
        \\}
        \\#[test] fn check_stream() {
        \\    let mut stream = Stream::Items(vec![3u32, 7u32].into_iter());
        \\    let items = stream.drain();
        \\    assert_eq!(items.len(), 2);
        \\    assert_eq!(items[1], 7u32);
        \\    assert!(stream.next().is_none());
        \\    let stream = Stream::Items(items.into_iter());
        \\    let v: Vec<_> = stream.collect();
        \\    assert_eq!(v.len(), 2);
        \\    assert_eq!(v[0], 3u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "method calls auto-deref a generic guard into the original Vec" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "guard_methods",
        \\struct Guard<'a, T>(&'a mut T);
        \\impl<'a, T> std::ops::Deref for Guard<'a, T> {
        \\    type Target = T;
        \\    fn deref(&self) -> &T { self.0 }
        \\}
        \\impl<'a, T> std::ops::DerefMut for Guard<'a, T> {
        \\    fn deref_mut(&mut self) -> &mut T { self.0 }
        \\}
        \\#[test] fn check_guard() {
        \\    let mut v = Vec::<i32>::new();
        \\    let mut g = Guard(&mut v);
        \\    g.push(10);
        \\    assert_eq!(g.last().copied(), Some(10));
        \\    assert_eq!(g.len(), 1);
        \\    assert_eq!(v.len(), 1);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "OpenOptions chains open readable and writable Unix descriptors" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "open_options",
        \\use std::io::{Read, Write};
        \\use std::os::unix::io::AsRawFd;
        \\#[test] fn check_options() {
        \\    let mut file = std::fs::OpenOptions::new().read(true).open("build.zig").unwrap();
        \\    assert!(file.as_raw_fd() >= 0);
        \\    let mut buf = [0u8; 1];
        \\    assert_eq!(file.read(&mut buf[..]).unwrap(), 1usize);
        \\    assert_ne!(buf[0], 0u8);
        \\    let mut out = std::fs::File::options().write(true).create(true).truncate(true).open("/dev/null").unwrap();
        \\    out.write_all(b"x").unwrap();
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Vec extend infers items from owned vectors, arrays and options before push" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "vec_extend",
        \\struct Item { value: u32 }
        \\#[test] fn check_extend() {
        \\    let mut out = Vec::with_capacity(2);
        \\    out.extend(vec![1u32, 2]);
        \\    out.extend([3u32, 4]);
        \\    out.extend(Some(5u32));
        \\    assert_eq!(out, vec![1u32, 2, 3, 4, 5]);
        \\    let source: Vec<Item> = vec![Item { value: 7 }];
        \\    let mut items = Vec::with_capacity(2);
        \\    items.extend(source);
        \\    items.push(Item { value: 9 });
        \\    assert_eq!(items.len(), 2);
        \\    assert_eq!(items[0].value, 7u32);
        \\    assert_eq!(items[1].value, 9u32);
        \\    let mut text = String::new();
        \\    text.extend("abc".chars());
        \\    text.extend(["d", "ef"]);
        \\    assert_eq!(text.as_str(), "abcdef");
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

test "Deref to a byte slice supports methods, indexing, slicing and coercion" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "deref_byte_slice",
        \\struct View(Vec<u8>);
        \\impl std::ops::Deref for View {
        \\    type Target = [u8];
        \\    fn deref(&self) -> &[u8] { self.0.as_slice() }
        \\}
        \\fn take(s: &[u8]) -> usize { s.len() }
        \\#[test] fn check_view() {
        \\    let v = View(vec![10u8, 20u8, 30u8]);
        \\    assert_eq!(v.len(), 3usize);
        \\    assert!(!v.is_empty());
        \\    assert_eq!(v.as_ptr(), (&v[..]).as_ptr());
        \\    assert_eq!(take(v.as_ref()), 3usize);
        \\    assert_eq!(v[1], 20u8);
        \\    let prefix = &v[..2];
        \\    assert_eq!(prefix.len(), 2usize);
        \\    assert_eq!(take(&v), 3usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "float classify matches FpCategory at both IEEE normal boundaries" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fp_category",
        \\use core::num::FpCategory;
        \\fn category(c: FpCategory) -> u8 {
        \\    match c {
        \\        FpCategory::Nan | FpCategory::Infinite => 1,
        \\        FpCategory::Zero => 2,
        \\        FpCategory::Normal => 3,
        \\        FpCategory::Subnormal => 4,
        \\    }
        \\}
        \\#[test] fn check_classify() {
        \\    let x = f32::from_bits(0x7fc00001u32);
        \\    assert!(x.is_nan() && !x.is_finite());
        \\    assert_eq!(x.to_bits(), 0x7fc00001u32);
        \\    let nan = x.classify();
        \\    let y = f64::from_bits(0xfff0000000000000u64);
        \\    assert!(y.is_infinite() && !y.is_finite());
        \\    assert_eq!(y.to_bits(), 0xfff0000000000000u64);
        \\    let inf = f64::classify(y);
        \\    assert!(f32::from_bits(1u32).is_subnormal());
        \\    assert!(f64::from_bits(0x0010000000000000u64).is_normal());
        \\    assert!(nan == FpCategory::Nan && inf == FpCategory::Infinite && nan != inf);
        \\    assert_eq!(category(nan), 1u8);
        \\    assert_eq!(category(inf), 1u8);
        \\    assert_eq!(category(f32::from_bits(0x80000000u32).classify()), 2u8);
        \\    assert_eq!(category(f64::from_bits(0u64).classify()), 2u8);
        \\    assert_eq!(category(f32::from_bits(0x00800000u32).classify()), 3u8);
        \\    assert_eq!(category(f64::from_bits(0x0010000000000000u64).classify()), 3u8);
        \\    assert_eq!(category(f32::from_bits(0x007fffffu32).classify()), 4u8);
        \\    assert_eq!(category(f64::from_bits(0x000fffffffffffffu64).classify()), 4u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "try_for_each and try_fold preserve the first failure and iterator position" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "try_iter",
        \\fn below_limit(n: u32, limit: u32) -> Result<(), u32> {
        \\    if n < limit { Ok(()) } else { Err(n) }
        \\}
        \\#[test] fn check_try_iter() {
        \\    let mut all = vec![1u32, 2, 3].into_iter();
        \\    assert!(all.try_for_each(|n| below_limit(n, 4)).is_ok());
        \\    assert!(all.next().is_none());
        \\    let mut it = vec![1u32, 2, 3].into_iter();
        \\    let failed = it.try_for_each(|n| below_limit(n, 2));
        \\    assert_eq!(failed.unwrap_err(), 2u32);
        \\    assert_eq!(it.next().unwrap(), 3u32);
        \\    let pairs = vec![(1u32, 2u32), (5u32, 3u32)];
        \\    assert_eq!(pairs.into_iter().try_for_each(|(k, v)| below_limit(k, v)).unwrap_err(), 5u32);
        \\    let sum = vec![1u32, 2, 3].into_iter().try_fold(10u32, |a, n| Some(a + n));
        \\    assert_eq!(sum.unwrap(), 16u32);
        \\    let mut rest = vec![1u32, 2, 3].into_iter();
        \\    assert!(rest.try_fold(0u32, |a, n| if n != 2 { Some(a + n) } else { None }).is_none());
        \\    assert_eq!(rest.next().unwrap(), 3u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "struct inference follows a dereferenced mutable match binding" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "projected_field",
        \\struct Buffer<T> { value: T }
        \\struct View<'a, T> { buf: &'a mut Buffer<T> }
        \\enum Slot<'a, T> { Full { buf: &'a mut Buffer<T> } }
        \\fn update(slot: &mut Slot<u64>) {
        \\    match slot {
        \\        Slot::Full { buf } => {
        \\            let view = View { buf: *buf };
        \\            view.buf.value = 40;
        \\            buf.value += 2;
        \\        }
        \\    }
        \\}
        \\#[test] fn check_reborrow() {
        \\    let mut buf: Buffer<u64> = Buffer { value: 0u64 };
        \\    let mut slot: Slot<u64> = Slot::Full { buf: &mut buf };
        \\    update(&mut slot);
        \\    assert_eq!(buf.value, 42);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Cell snapshots Copy aggregates and exposes live storage" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "cell_storage",
        \\use core::cell::Cell;
        \\struct Pair<T> { ptr: *mut T, len: usize }
        \\impl<T> Copy for Pair<T> {}
        \\impl<T> Clone for Pair<T> { fn clone(&self) -> Self { *self } }
        \\#[test] fn check_cell() {
        \\    let mut n = 1u32;
        \\    let p = &mut n as *mut u32;
        \\    let c = Cell::new(Pair { ptr: p, len: 3usize });
        \\    let saved = c.get();
        \\    c.set(Pair { ptr: p, len: 5usize });
        \\    let old = c.replace(saved);
        \\    assert_eq!(old.len, 5usize);
        \\    assert_eq!(c.into_inner().len, 3usize);
        \\    let mut v = Cell::new(9u32);
        \\    assert_eq!(v.take(), 9u32);
        \\    assert_eq!(v.get(), 0u32);
        \\    *v.get_mut() = 7u32;
        \\    let a = [2u32, 4u32];
        \\    unsafe { assert_eq!(*v.as_ptr(), 7u32); assert_eq!(*a.get_unchecked(1usize), 4u32); }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "builtin associated defaults use the concrete impl target" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "builtin_default",
        \\use std::{borrow::Cow, ffi::OsStr, path::Path, vec::Vec};
        \\trait ByteVec: Sized + Default {
        \\    fn from_path_lossy(path: &Path) -> Cow<'_, [u8]> {
        \\        Vec::from_os_str_lossy(path.as_os_str())
        \\    }
        \\    fn from_os_str_lossy(s: &OsStr) -> Cow<'_, [u8]> {
        \\        #[cfg(unix)]
        \\        fn imp(s: &OsStr) -> Cow<'_, [u8]> {
        \\            use std::os::unix::ffi::OsStrExt;
        \\            Cow::Borrowed(s.as_bytes())
        \\        }
        \\        imp(s)
        \\    }
        \\    fn make() -> Self { Self::default() }
        \\}
        \\impl ByteVec for Vec<u8> {}
        \\#[test] fn check_bytes() {
        \\    assert_eq!(Vec::make().len(), 0usize);
        \\    match Vec::from_path_lossy(Path::new("abc")) {
        \\        Cow::Borrowed(bytes) => assert_eq!(bytes, b"abc".as_slice()),
        \\        Cow::Owned(_) => assert!(false),
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Unix borrowed descriptors clone independently and preserve file type" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "borrowed_fd",
        \\use std::fs::File;
        \\use std::os::fd::{AsFd, AsRawFd, FromRawFd, IntoRawFd, OwnedFd};
        \\use std::os::unix::fs::FileTypeExt;
        \\#[test] fn check_descriptors() {
        \\    let stdin = std::io::stdin();
        \\    assert_eq!(stdin.as_fd().as_raw_fd(), 0);
        \\    assert_eq!(std::io::stdout().as_fd().as_raw_fd(), 1);
        \\    assert_eq!(std::io::stderr().as_fd().as_raw_fd(), 2);
        \\    let fd = stdin.as_fd().try_clone_to_owned().unwrap();
        \\    assert_ne!(fd.as_fd().as_raw_fd(), 0);
        \\    let file = File::from(fd);
        \\    assert!(file.metadata().is_ok());
        \\    drop(file);
        \\    let null = File::open("/dev/null").unwrap();
        \\    let copy = null.as_fd().as_fd().try_clone_to_owned().unwrap();
        \\    let raw = copy.into_raw_fd();
        \\    assert_ne!(raw, null.as_raw_fd());
        \\    let owned = unsafe { OwnedFd::from_raw_fd(raw) };
        \\    assert_eq!(owned.as_raw_fd(), raw);
        \\    let restored = File::from(owned);
        \\    assert_eq!(restored.as_raw_fd(), raw);
        \\    let ft = restored.metadata().unwrap().file_type();
        \\    assert!(ft.is_char_device());
        \\    assert!(!ft.is_file());
        \\    assert!(!ft.is_fifo());
        \\    assert!(!ft.is_socket());
        \\    assert!(!ft.is_block_device());
        \\    drop(restored);
        \\    drop(null);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "unchecked scalar, borrowed and owned UTF-8, payloads and hints" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "unchecked",
        \\#[test] fn check_unchecked() {
        \\    core::hint::spin_loop();
        \\    let cp = core::hint::black_box(Some(0xe9u32));
        \\    let mut bytes = vec![0xc3u8, 0xa8u8];
        \\    unsafe {
        \\        *bytes.get_unchecked_mut(1usize) = 0xa9u8;
        \\        let c = char::from_u32_unchecked(cp.unwrap_unchecked());
        \\        assert_eq!(c, 'é');
        \\        assert_eq!(str::from_utf8_unchecked(&bytes[..]), "é");
        \\        assert_eq!(std::str::from_utf8_unchecked_mut(&mut bytes[..]).len(), 2usize);
        \\        assert_eq!(String::from_utf8_unchecked(bytes).as_str(), "é");
        \\        let ok: Result<u32, u32> = Ok(7u32);
        \\        let err: Result<u32, u32> = Err(9u32);
        \\        assert_eq!(ok.unwrap_unchecked(), 7u32);
        \\        assert_eq!(err.unwrap_err_unchecked(), 9u32);
        \\        if c != 'é' { core::hint::unreachable_unchecked(); }
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "char predicates, radix digits and Unicode scalar boundaries" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "char_properties",
        \\#[test] fn check_chars() {
        \\    assert!("a界²".chars().all(|c| c.is_alphanumeric()));
        \\    assert!(!'_'.is_alphanumeric());
        \\    assert!('界'.is_alphabetic());
        \\    assert!('²'.is_numeric());
        \\    assert!(!'²'.is_digit(10));
        \\    assert!('ß'.is_lowercase());
        \\    assert!('𐐀'.is_uppercase());
        \\    assert!('\u{2003}'.is_whitespace());
        \\    assert!(!'\u{2003}'.is_ascii_whitespace());
        \\    assert!(char::from(0x9fu8).is_control());
        \\    assert_eq!('F'.to_digit(16).unwrap(), 15u32);
        \\    assert!('g'.to_digit(16).is_none());
        \\    assert!(char::from_u32(0xd800).is_none());
        \\    assert!(char::from_u32(0x110000).is_none());
        \\    assert_eq!(char::from_u32(0x10ffff).unwrap().len_utf8(), 4);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Unix path separator as a function item and lexical absolute paths" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "path_functions",
        \\use std::path::{Path, is_separator};
        \\#[test] fn check_separator() {
        \\    assert!(!is_separator('\\'));
        \\    assert!(std::path::is_separator(std::path::MAIN_SEPARATOR));
        \\    assert_eq!(std::path::MAIN_SEPARATOR_STR, "/");
        \\    assert!("/child".starts_with(std::path::is_separator));
        \\    let pred: fn(char) -> bool = is_separator;
        \\    assert!(pred('/'));
        \\    assert!(Some('/').map(is_separator).unwrap_or(false));
        \\    assert!(!Some('x').map_or(true, is_separator));
        \\}
        \\#[test] fn check_absolute() {
        \\    assert!(std::path::absolute("").is_err());
        \\    let p = std::path::absolute(Path::new("/a//./b/../c/")).unwrap();
        \\    assert_eq!(p.as_path().to_str().unwrap(), "/a/b/../c/");
        \\    let rel = std::path::absolute("./child").unwrap();
        \\    let expected = std::env::current_dir().unwrap().join("child");
        \\    assert_eq!(rel.as_path().to_str().unwrap(), expected.as_path().to_str().unwrap());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "block import of path separator without a module import" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "block_separator",
        \\#[test] fn check_block() {
        \\    use std::path::is_separator;
        \\    assert!(is_separator(char::from(47u8)));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "structural equality and clone recurse through token alternates" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "recursive_tokens",
        \\#[derive(Clone, Debug, Eq, PartialEq)]
        \\struct Tokens(Vec<Token>);
        \\#[derive(Clone, Debug, Eq, PartialEq)]
        \\enum Token { Literal(char), Alternates(Vec<Tokens>) }
        \\#[test] fn check_tokens() {
        \\    let token = Token::Alternates(vec![Tokens(vec![Token::Literal('a')])]);
        \\    let copy = token.clone();
        \\    assert_eq!(format!("{:?}", copy).as_str(), "Alternates([Tokens([Literal('a')])])");
        \\    assert!(token == copy);
        \\    assert!(copy != Token::Alternates(vec![Tokens(vec![Token::Literal('b')])]));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "default map alias infers nested tuple vectors through a wrapper" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "infer_map_alias",
        \\mod fnv {
        \\    type H = std::collections::hash_map::DefaultHasher;
        \\    pub type HashMap<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<H>>;
        \\}
        \\struct Wrap(fnv::HashMap<Vec<u8>, Vec<(usize, i32)>>);
        \\fn build(k: Vec<u8>) -> Result<Wrap, i32> {
        \\    let mut exts = fnv::HashMap::default();
        \\    exts.insert(k.clone(), vec![]);
        \\    exts.get_mut(&k).unwrap().push((7usize, -3i32));
        \\    Ok(Wrap(exts))
        \\}
        \\#[test] fn check_build() {
        \\    let wrap = build(vec![42u8]).unwrap();
        \\    let pair = wrap.0.get(&vec![42u8]).unwrap()[0];
        \\    assert_eq!(pair.0, 7usize);
        \\    assert_eq!(pair.1, -3i32);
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

test "for chains a conditionally empty vector's iterator with a borrowed field" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "chain_field",
        \\struct Item { digit: usize }
        \\struct Builder { items: Vec<Item> }
        \\fn make_items() -> Vec<Item> { vec![Item { digit: 1usize }] }
        \\impl Builder {
        \\    fn build(&self, cond: bool) -> usize {
        \\        let defaults = if cond { vec![] } else { make_items() };
        \\        let mut result = 0usize;
        \\        for x in defaults.iter().chain(&self.items) {
        \\            result = result * 10usize + x.digit;
        \\        }
        \\        result
        \\    }
        \\}
        \\#[test] fn check_chain() {
        \\    let b = Builder { items: vec![Item { digit: 2usize }, Item { digit: 3usize }] };
        \\    assert_eq!(b.build(false), 123usize);
        \\    assert_eq!(b.build(true), 23usize);
        \\    let mut left = vec![1usize];
        \\    let mut right = vec![2usize];
        \\    for x in left.iter_mut().chain(&mut right) { *x += 1usize; }
        \\    assert_eq!(right[0], 3usize);
        \\    assert_eq!(left.into_iter().chain(right).chain(Some(4usize)).count(), 3usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "slice constructors preserve element counts and alias the original storage" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_constructors",
        \\use std::slice;
        \\use core::slice::from_raw_parts;
        \\unsafe fn view<'a>(p: *const u32, n: usize) -> &'a [u32] {
        \\    unsafe { slice::from_raw_parts(p, n) }
        \\}
        \\#[test] fn check_slices() {
        \\    let mut a = [11u32, 22u32];
        \\    let p = &mut a as *mut [u32; 2] as *mut u32;
        \\    unsafe {
        \\        let s = core::slice::from_raw_parts_mut(p, 2usize);
        \\        assert_eq!(s.len(), 2usize);
        \\        s[1] = 33u32;
        \\        assert_eq!(view(p as *const u32, 2usize)[1], 33u32);
        \\        assert_eq!(from_raw_parts(p, 0usize).len(), 0usize);
        \\    }
        \\    let one = std::slice::from_mut(&mut a[0]);
        \\    assert_eq!(one.len(), 1usize);
        \\    one[0] = 44u32;
        \\    let shared = slice::from_ref(&a[0]);
        \\    assert_eq!(shared.len(), 1usize);
        \\    assert_eq!(shared[0], 44u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "slice splits preserve endpoint references and disjoint remainders" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_splits",
        \\struct Item { value: u64 }
        \\#[test] fn check_bytes() {
        \\    let bytes = "abc".as_bytes();
        \\    assert!(bytes.split_at_checked(4).is_none());
        \\    let (_, bytes) = bytes.split_at(0);
        \\    let (&byte, rest) = bytes.split_first().unwrap();
        \\    assert_eq!(byte, 97u8);
        \\    let (&last, middle) = rest.split_last().unwrap();
        \\    assert_eq!(last, 99u8);
        \\    assert_eq!(middle[0], 98u8);
        \\    let mut data = [1u8, 2u8];
        \\    assert!(data.split_at_mut_checked(3).is_none());
        \\    let (bytes, end) = data.split_at_mut_checked(2).unwrap();
        \\    assert!(end.is_empty());
        \\    let (a, tail) = bytes.split_first_mut().unwrap();
        \\    let (b, empty) = tail.split_last_mut().unwrap();
        \\    *a = 7u8;
        \\    *b = 9u8;
        \\    assert!(empty.split_first().is_none());
        \\    assert!(empty.split_last().is_none());
        \\    assert!(empty.split_first_mut().is_none());
        \\    assert!(empty.split_last_mut().is_none());
        \\    assert_eq!(data[0], 7u8);
        \\    assert_eq!(data[1], 9u8);
        \\}
        \\#[test] fn check_items() {
        \\    let mut data = vec![Item { value: 3u64 }, Item { value: 5u64 }];
        \\    let items: &[Item] = data.as_slice();
        \\    let (last, head) = items.split_last().unwrap();
        \\    assert_eq!(last.value, 5u64);
        \\    let (first, empty) = head.split_first().unwrap();
        \\    assert_eq!(first.value, 3u64);
        \\    assert!(empty.split_first().is_none());
        \\    assert!(empty.split_last().is_none());
        \\    let (b, head) = data.split_last_mut().unwrap();
        \\    let (a, empty) = head.split_first_mut().unwrap();
        \\    b.value = 11u64;
        \\    a.value = 13u64;
        \\    assert!(empty.split_first_mut().is_none());
        \\    assert!(empty.split_last_mut().is_none());
        \\    assert_eq!(data[0].value, 13u64);
        \\    assert_eq!(data[1].value, 11u64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "blanket Pointable members specialize to the concrete Owned argument" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "pointable",
        \\trait Pointable {
        \\    type Init;
        \\    const ALIGN: usize;
        \\    fn init(x: Self::Init) -> Self;
        \\    fn deref(x: &Self) -> &Self;
        \\    fn alignment_of(&self) -> usize;
        \\}
        \\impl<U> Pointable for U {
        \\    type Init = U;
        \\    const ALIGN: usize = core::mem::align_of::<U>();
        \\    fn init(x: Self::Init) -> Self { x }
        \\    fn deref(x: &Self) -> &Self { x }
        \\    fn alignment_of(&self) -> usize { Self::ALIGN }
        \\}
        \\struct Owned<T> { value: T }
        \\impl<T: Pointable> Owned<T> {
        \\    fn init(x: T::Init) -> Owned<T> { Owned { value: T::init(x) } }
        \\    fn deref(&self) -> &T { T::deref(&self.value) }
        \\    fn alignment(&self) -> usize { T::ALIGN }
        \\}
        \\struct Task { id: u32 }
        \\#[test] fn check_pointable() {
        \\    let task = Owned::<Task>::init(Task { id: 42u32 });
        \\    assert_eq!(task.deref().id, 42u32);
        \\    assert_eq!(task.alignment(), 4usize);
        \\    assert_eq!(task.value.alignment_of(), 4usize);
        \\    let byte = Owned::<u8>::init(7u8);
        \\    assert_eq!(<u8 as Pointable>::init(9u8), 9u8);
        \\    assert_eq!(*byte.deref(), 7u8);
        \\    assert_eq!(byte.alignment(), 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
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

test "later Cell replacement constrains a generic buffer allocated before pointer copy" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "buffer_copy",
        \\use core::cell::Cell;
        \\use core::mem::MaybeUninit;
        \\use core::ptr;
        \\#[derive(Clone, Copy)]
        \\struct Buffer<T> { ptr: *mut T }
        \\impl<T> Buffer<T> {
        \\    fn alloc(cap: usize) -> Self {
        \\        assert_eq!(cap, 1usize);
        \\        let p = Box::into_raw(Box::new(MaybeUninit::<T>::uninit()));
        \\        Buffer { ptr: p as *mut T }
        \\    }
        \\    fn at(&self, i: usize) -> *mut T { unsafe { self.ptr.add(i) } }
        \\}
        \\#[test] fn check_copy() {
        \\    let mut value = 0x12345678u32;
        \\    let cell = Cell::new(Buffer { ptr: &mut value as *mut u32 });
        \\    let old = cell.get();
        \\    let cap = 1usize;
        \\    let new = Buffer::alloc(cap);
        \\    let i = 0usize;
        \\    unsafe { ptr::copy_nonoverlapping(old.at(i), new.at(i), 1); }
        \\    cell.replace(new);
        \\    let copied = unsafe { Box::from_raw(cell.get().ptr) };
        \\    assert_eq!(*copied, 0x12345678u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "ptr operations scale counts, preserve overlapping sources and snapshot old values" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "ptr_ops",
        \\use std::ptr;
        \\#[test] fn check_scalar() {
        \\    let mut a = [11u32, 22u32, 0u32, 0u32];
        \\    let p = &mut a as *mut [u32; 4] as *mut u32;
        \\    unsafe {
        \\        ptr::copy_nonoverlapping(p, p.add(2), 2);
        \\        assert_eq!(ptr::read(p.add(3)), 22u32);
        \\        ptr::copy(p, p.add(1), 2);
        \\        ptr::write_bytes(p, 1u8, 2);
        \\        ptr::swap(p.add(1), p.add(2));
        \\        assert_eq!(ptr::replace(p.add(1), 33u32), 22u32);
        \\        assert_eq!(ptr::read(p.add(2)), 0x01010101u32);
        \\        ptr::write_volatile(p, 44u32);
        \\        assert_eq!(ptr::read_volatile(p), 44u32);
        \\        assert_eq!(ptr::read(p.add(1)), 33u32);
        \\    }
        \\}
        \\#[derive(Clone, Copy)]
        \\struct Pair { x: u64, y: u64 }
        \\#[test] fn check_swap_borrowed_fields() {
        \\    let mut pair = (Pair { x: 1, y: 2 }, Pair { x: 3, y: 4 });
        \\    let (ref mut a, ref mut b) = pair;
        \\    core::mem::swap(a, b);
        \\    assert_eq!(pair.0.x, 3u64);
        \\    assert_eq!(pair.0.y, 4u64);
        \\    assert_eq!(pair.1.x, 1u64);
        \\    assert_eq!(pair.1.y, 2u64);
        \\}
        \\#[test] fn check_struct() {
        \\    let mut a = [Pair { x: 1, y: 2 }, Pair { x: 3, y: 4 }, Pair { x: 5, y: 6 }];
        \\    let p = &mut a as *mut [Pair; 3] as *mut Pair;
        \\    unsafe {
        \\        std::ptr::copy_nonoverlapping(p, p.add(2), 1);
        \\        assert_eq!(ptr::read(p.add(2)).y, 2u64);
        \\        core::ptr::copy(p, p.add(1), 2);
        \\        ptr::write_bytes(p, 0u8, 2);
        \\        ptr::swap(p.add(1), p.add(2));
        \\        let old = ptr::replace(p.add(1), Pair { x: 7, y: 8 });
        \\        assert_eq!(old.x, 3u64);
        \\        assert_eq!(old.y, 4u64);
        \\        assert_eq!(ptr::read(p.add(2)).y, 0u64);
        \\        ptr::write_volatile(p, Pair { x: 9, y: 10 });
        \\        let got = ptr::read_volatile(p);
        \\        assert_eq!(got.y, 10u64);
        \\        assert_eq!(ptr::read(p.add(1)).y, 8u64);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "reborrow a custom Deref vector and destructure borrowed enum items" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "deref_tokens",
        \\enum Token { Literal(char), Wildcard }
        \\struct Tokens(Vec<Token>);
        \\impl std::ops::Deref for Tokens {
        \\    type Target = Vec<Token>;
        \\    fn deref(&self) -> &Vec<Token> { &self.0 }
        \\}
        \\impl std::ops::DerefMut for Tokens {
        \\    fn deref_mut(&mut self) -> &mut Vec<Token> { &mut self.0 }
        \\}
        \\struct Glob { tokens: Tokens }
        \\impl Glob {
        \\    fn literal(&self) -> Option<String> {
        \\        let mut lit = String::new();
        \\        for t in &*self.tokens {
        \\            let Token::Literal(c) = *t else { return None };
        \\            lit.push(c);
        \\        }
        \\        Some(lit)
        \\    }
        \\}
        \\#[test] fn check_literal() {
        \\    let mut g = Glob { tokens: Tokens(vec![Token::Literal('a'), Token::Literal('b')]) };
        \\    let Some(lit) = g.literal() else { panic!() };
        \\    assert_eq!(lit, "ab");
        \\    let v = &mut *g.tokens;
        \\    v.push(Token::Wildcard);
        \\    assert!(g.literal().is_none());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "AtomicPtr load preserves the raw receiver for an aggregate pointee" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "lazy_poll",
        \\use std::sync::atomic::{AtomicPtr, Ordering};
        \\struct Lazy<T, F> { data: AtomicPtr<T>, create: F }
        \\impl<T, F> Lazy<T, F> {
        \\    fn poll(&self) -> Option<&T> {
        \\        let ptr = self.data.load(Ordering::Acquire);
        \\        if ptr.is_null() { return None; }
        \\        Some(unsafe { &*ptr })
        \\    }
        \\}
        \\#[test] fn check_poll() {
        \\    let mut value: Option<usize> = None;
        \\    let lazy: Lazy<Option<usize>, usize> = Lazy {
        \\        data: AtomicPtr::new(core::ptr::null_mut()), create: 0usize,
        \\    };
        \\    assert!(lazy.poll().is_none());
        \\    lazy.data.store(&mut value as *mut Option<usize>, Ordering::Release);
        \\    assert!(lazy.poll().is_some());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "closure resolves a module imported by a grouped block use" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "block_module",
        \\mod sub { pub struct Config; }
        \\mod outer {
        \\    pub mod a {
        \\        pub struct A;
        \\        impl A { pub fn value() -> usize { 2 } }
        \\    }
        \\    pub mod b { pub mod sub {
        \\        pub struct Config(pub usize);
        \\        impl Config { pub fn new() -> Self { Config(40) } }
        \\    } }
        \\}
        \\#[test] fn check_grouped_use() {
        \\    use outer::{a::A, b::sub};
        \\    let g = || sub::Config::new();
        \\    assert_eq!(g().0 + A::value(), 42);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "qualified From infers the Formatter specialization from a borrowed source" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "formatter_from",
        \\struct AK { a: usize }
        \\struct BK { b: usize }
        \\struct A(AK);
        \\struct B(BK);
        \\mod error {
        \\    use crate::{A, B, AK, BK};
        \\    pub struct Formatter<'e, E> { kind: &'e E }
        \\    impl<'e> From<&'e A> for Formatter<'e, AK> {
        \\        fn from(x: &'e A) -> Self { Self { kind: &x.0 } }
        \\    }
        \\    impl<'e> From<&'e B> for Formatter<'e, BK> {
        \\        fn from(x: &'e B) -> Self { Self { kind: &x.0 } }
        \\    }
        \\    pub trait Kind { fn number(&self) -> usize; }
        \\    impl Kind for AK { fn number(&self) -> usize { self.a + 1 } }
        \\    impl Kind for BK { fn number(&self) -> usize { self.b + 2 } }
        \\    impl<'e, E: Kind> Formatter<'e, E> {
        \\        pub fn fmt(&self, f: usize) -> usize { self.kind.number() + f }
        \\    }
        \\}
        \\impl A { fn fmt(&self, f: usize) -> usize { crate::error::Formatter::from(self).fmt(f) } }
        \\impl B { fn fmt(&self, f: usize) -> usize { crate::error::Formatter::from(self).fmt(f) } }
        \\#[test] fn check_formatter() {
        \\    assert_eq!(A(AK { a: 10 }).fmt(3), 14);
        \\    assert_eq!(B(BK { b: 20 }).fmt(4), 26);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "integer logarithms preserve wide maxima and itoa buffer length" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "integer_logs",
        \\fn log(value: u64, base: u64) -> u32 { value.ilog(base) }
        \\#[test] fn check_logs() {
        \\    assert_eq!(u8::MAX.ilog10(), 2);
        \\    assert_eq!(u64::MAX.ilog10(), 19);
        \\    assert_eq!(u128::MAX.ilog10(), 38);
        \\    assert_eq!(i128::MAX.ilog10(), 38);
        \\    let buf: [u8; i128::MAX.ilog10() as usize + 2] = [0u8; 40];
        \\    assert_eq!(core::mem::size_of::<[u8; i128::MAX.ilog10() as usize + 2]>(), 40);
        \\    assert_eq!(buf.len(), 40);
        \\    assert_eq!(u64::MAX.ilog2(), 63);
        \\    assert_eq!(log(80, 3), 3);
        \\    assert_eq!(log(81, 3), 4);
        \\    assert_eq!(u128::MAX.ilog2(), 127);
        \\    assert_eq!(i8::MIN.unsigned_abs(), 128u8);
        \\    let scale: u16 = 10_000.try_into().expect("fits");
        \\    assert_eq!(scale, 10000u16);
        \\    assert_eq!(core::mem::size_of::<[u8; 81u32.checked_ilog(3).unwrap() as usize]>(), 4);
        \\    assert!(0u8.checked_ilog10().is_none());
        \\    assert!((-1i32).checked_ilog2().is_none());
        \\    assert!(8usize.checked_ilog(1).is_none());
        \\    assert_eq!(81u32.checked_ilog(3).unwrap_or(0), 4);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "raw pointer distances distinguish elements from bytes in both directions" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "ptr_distances",
        \\#[test] fn check_distances() {
        \\    let mut words = [0u32; 4];
        \\    let p = words.as_mut_ptr();
        \\    let b = p.cast::<u8>() as *const u8;
        \\    unsafe {
        \\        assert_eq!(b.add(7).offset_from(b), 7isize);
        \\        assert_eq!(b.offset_from(b.add(7)), -7isize);
        \\        let q = p.add(3);
        \\        assert_eq!(q.offset_from(p), 3isize);
        \\        assert_eq!(p.offset_from(q), -3isize);
        \\        assert_eq!(q.offset_from_unsigned(p), 3usize);
        \\        assert_eq!(q.byte_offset_from(b), 12isize);
        \\        assert_eq!(p.byte_offset_from(q), -12isize);
        \\        assert_eq!(q.byte_sub(5).byte_offset_from_unsigned(p), 7usize);
        \\        assert_eq!(p.byte_add(5).byte_offset_from(b), 5isize);
        \\        assert_eq!(q.wrapping_offset(-2).offset_from(p), 1isize);
        \\        assert_eq!(q.wrapping_byte_offset(-2).byte_offset_from(p), 10isize);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "integer endian conversions and float bit patterns" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "primitive_bits",
        \\#[test] fn check_bits() {
        \\    let x = 0x12345678u32;
        \\    assert_eq!(x.to_le(), x);
        \\    assert_eq!(x.to_be(), 0x78563412u32);
        \\    assert_eq!(u32::from_le(x), x);
        \\    assert_eq!(u32::from_be(x), x.swap_bytes());
        \\    assert_eq!(1.0f64.to_bits(), 0x3ff0000000000000u64);
        \\    assert_eq!(f64::from_bits(0x8000000000000000u64).to_bits(), 0x8000000000000000u64);
        \\    assert_eq!(f32::from_bits(0x7fc01234u32).to_bits(), 0x7fc01234u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "closure local static unsizes an included array with a zero-sized alignment field" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "payload.bin", .data = "\x00\xff\x42" });
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\struct Block<B: ?Sized, A> { marker: [A; 0], data: B }
        \\#[test] fn check_local() {
        \\    let read = || {
        \\        static VALUE: &Block<[u8], u64> = &Block {
        \\            marker: [],
        \\            #[cfg(target_endian = "big")]
        \\            data: [0u8],
        \\            #[cfg(target_endian = "little")]
        \\            data: *include_bytes!("payload.bin"),
        \\        };
        \\        let bytes: &[u8] = &VALUE.data;
        \\        bytes
        \\    };
        \\    let bytes = read();
        \\    assert_eq!(bytes.len(), 3usize);
        \\    assert_eq!(bytes[1], 255u8);
        \\    assert_eq!((bytes.as_ptr() as usize) % 8usize, 0usize);
        \\    assert_eq!(read().as_ptr() as usize, bytes.as_ptr() as usize);
        \\    static VALUE: &[u8] = include_bytes!("payload.bin");
        \\    assert_eq!(VALUE[2], 66u8);
        \\}
    });
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, path, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_local", 1);
}

test "slice tail metadata counts elements after a padded prefix" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "tail",
        \\struct Packet<T: ?Sized> { tag: u8, words: T }
        \\#[test] fn check_offset() {
        \\    let words = &PACKET.words;
        \\    static PACKET: &Packet<[u32]> = &Packet { words: [17, 42], tag: 5 };
        \\    const COUNT: usize = 2;
        \\    assert_eq!(PACKET.tag, 5u8);
        \\    assert_eq!(PACKET.words.len(), COUNT);
        \\    assert_eq!(words[0], 17u32);
        \\    assert_eq!(words[1], 42u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_offset", 1);
}

test "transparent slice tail preserves mutable borrows and boxed raw pointer metadata" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_view",
        \\#[repr(transparent)]
        \\struct View { data: [u8] }
        \\impl AsMut<[u8]> for View {
        \\    fn as_mut(&mut self) -> &mut [u8] { &mut self.data }
        \\}
        \\impl AsMut<View> for [u8] {
        \\    fn as_mut(&mut self) -> &mut View { View::new_mut(self) }
        \\}
        \\impl View {
        \\    fn new_mut<B: ?Sized + AsMut<[u8]>>(input: &mut B) -> &mut View {
        \\        View::from_slice_mut(input.as_mut())
        \\    }
        \\    fn from_slice_mut(input: &mut [u8]) -> &mut View {
        \\        unsafe { &mut *(input as *mut [u8] as *mut View) }
        \\    }
        \\    fn from_slice(input: &[u8]) -> &View {
        \\        unsafe { &*(input as *const [u8] as *const View) }
        \\    }
        \\    fn wrap(input: Box<[u8]>) -> Box<View> {
        \\        unsafe { Box::from_raw(Box::into_raw(input) as _) }
        \\    }
        \\    fn unwrap_view(input: Box<View>) -> Box<[u8]> {
        \\        unsafe { Box::from_raw(Box::into_raw(input) as _) }
        \\    }
        \\}
        \\#[test] fn check_borrow() {
        \\    let mut bytes = [3u8, 5u8, 7u8];
        \\    let view = View::new_mut(&mut bytes);
        \\    assert_eq!(view.data.len(), 3usize);
        \\    View::new_mut(view).data[1] = 11u8;
        \\    let slice: &mut [u8] = &mut bytes;
        \\    View::new_mut(slice).data[2] = 13u8;
        \\    let shared = View::from_slice(&bytes);
        \\    assert_eq!(shared.data[1], 11u8);
        \\    assert_eq!(shared.data[2], 13u8);
        \\}
        \\#[test] fn check_box() {
        \\    let mut bytes = vec![17u8, 19u8];
        \\    View::new_mut(&mut bytes).data[0] = 23u8;
        \\    let mut boxed = bytes.into_boxed_slice();
        \\    View::new_mut(&mut boxed).data[1] = 29u8;
        \\    let ptr = boxed.as_ptr();
        \\    let view = View::wrap(boxed);
        \\    assert_eq!(view.data.len(), 2usize);
        \\    let result = View::unwrap_view(view);
        \\    assert_eq!(result.as_ptr(), ptr);
        \\    assert_eq!(result.len(), 2usize);
        \\    assert_eq!(result[0], 23u8);
        \\    assert_eq!(result[1], 29u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "owned unsized pointers preserve metadata across borrowed lookup and optional storage" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "owned_slices",
        \\use std::sync::Arc;
        \\use std::collections::HashMap;
        \\use std::collections::HashSet;
        \\fn first(s: &str) -> u8 { s.as_bytes()[0] }
        \\fn last(s: &[u32]) -> u32 { s[s.len() - 1] }
        \\#[test] fn check_names() {
        \\    let mut groups: HashMap<Arc<str>, usize> = HashMap::new();
        \\    let mut names: Vec<Option<Arc<str>>> = Vec::new();
        \\    let input = String::from("alpha");
        \\    let name = Arc::<str>::from(input.as_ref());
        \\    assert!(!groups.contains_key(&*name));
        \\    assert_eq!(first(&name), 97u8);
        \\    assert_eq!(name.len(), 5usize);
        \\    groups.insert(Arc::clone(&name), 7usize);
        \\    assert!(groups.contains_key("alpha"));
        \\    assert!(!groups.contains_key("alph"));
        \\    assert_eq!(*groups.get("alpha").unwrap(), 7usize);
        \\    names.push(None);
        \\    names.push(Some(name));
        \\    names.push(None);
        \\    assert!(names[0].as_deref().is_none());
        \\    assert_eq!(names[1].as_deref().unwrap(), "alpha");
        \\    assert!(names[2].as_deref().is_none());
        \\    assert_eq!(groups.remove("alpha").unwrap(), 7usize);
        \\    assert!(!groups.contains_key("alpha"));
        \\    assert_eq!(core::mem::size_of::<Arc<str>>(), 16usize);
        \\    let stride = core::mem::size_of::<Option<Arc<str>>>();
        \\    assert_eq!(stride, 24usize);
        \\    assert_eq!(stride, core::mem::size_of::<Option<&str>>());
        \\}
        \\#[test] fn check_keys() {
        \\    let mut keys: HashSet<Arc<str>> = HashSet::new();
        \\    let key: Arc<str> = "beta".into();
        \\    keys.insert(key.clone());
        \\    assert!(keys.contains("beta"));
        \\    assert!(keys.remove("beta"));
        \\    let mut groups: HashMap<Box<str>, usize> = HashMap::new();
        \\    let boxed = Box::<str>::from("gamma");
        \\    assert!(!boxed.is_empty());
        \\    assert_eq!(first(boxed.as_ref()), 103u8);
        \\    groups.insert(boxed, 9usize);
        \\    assert_eq!(*groups.get("gamma").unwrap(), 9usize);
        \\}
        \\#[test] fn check_words() {
        \\    let mut data = [17u32, 29u32, 500u32];
        \\    let slice: &[u32] = &data;
        \\    let words = Arc::<[u32]>::from(slice);
        \\    let boxed = Box::<[u32]>::from(slice);
        \\    data[2] = 0u32;
        \\    let other = words.clone();
        \\    assert_eq!(words.as_ptr(), other.as_ptr());
        \\    assert_eq!(other.len(), 3usize);
        \\    assert_eq!(last(&other), 500u32);
        \\    assert_eq!(last(&*boxed), 500u32);
        \\    assert_eq!(boxed[1], 29u32);
        \\    let cloned = boxed.clone();
        \\    assert_ne!(cloned.as_ptr(), boxed.as_ptr());
        \\    assert_eq!(cloned[2], 500u32);
        \\    let moved: Arc<[u32]> = Arc::from(vec![3u32, 5u32]);
        \\    assert_eq!(last(&moved), 5u32);
        \\    let empty = String::new().into_boxed_str();
        \\    assert!(empty.is_empty());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "range containment rejects negative signed probes against unsuffixed zero" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "signed_contains",
        \\fn neighbor(i: i64, end: i64) -> bool { (0..end).contains(&i) }
        \\fn displacement(d: i32) -> bool { (0..=32760).contains(&d) }
        \\#[test] fn check_signed_bounds() {
        \\    assert!(!neighbor(-1, 3));
        \\    assert!(neighbor(0, 3));
        \\    assert!(!neighbor(3, 3));
        \\    assert!(!displacement(-129));
        \\    assert!(displacement(32760));
        \\    assert!(!displacement(32761));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "const character ranges preserve inclusive endpoints through parameters" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "char_ranges",
        \\const R: core::ops::RangeInclusive<char> = 'a'..='z';
        \\fn includes(range: core::ops::RangeInclusive<char>, c: char) -> bool {
        \\    range.contains(&c)
        \\}
        \\#[test] fn check_bounds() {
        \\    let c = 'z';
        \\    assert!(R.contains(&c));
        \\    assert!(includes(R, c));
        \\    assert!(includes(R, 'a'));
        \\    assert!(!includes(R, '\x60'));
        \\    assert!(!includes(R, '{'));
        \\    assert!(!('a'..'z').contains(&c));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic iterator borrows share adapter cursors and generator captures" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "borrowed_iterators",
        \\fn through<I: Iterator<Item = char>>(stop: char, chars: &mut I) -> bool {
        \\    if chars.next() != Some('é') { return false; }
        \\    for c in chars {
        \\        if c == stop { return true; }
        \\    }
        \\    false
        \\}
        \\#[test] fn check_map() {
        \\    let mut indices = "éab!".char_indices();
        \\    assert!(through('b', &mut indices.by_ref().map(|(_, ch)| ch)));
        \\    let (index, ch) = indices.next().unwrap();
        \\    assert_eq!(index, 4usize);
        \\    assert_eq!(ch, '!');
        \\}
        \\#[test] fn check_generator() {
        \\    let mut input = "éab!".chars();
        \\    let mut generated = core::iter::from_fn(move || input.next());
        \\    assert!(through('b', &mut generated));
        \\    assert_eq!(generated.next(), Some('!'));
        \\    assert!(generated.next().is_none());
        \\}
        \\#[test] fn check_chain() {
        \\    let mut input = "é_ab!".chars().filter(|c| *c != '_')
        \\        .enumerate().filter_map(|(_, c)| Some(c));
        \\    assert!(through('b', input.by_ref()));
        \\    assert_eq!(input.next(), Some('!'));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "chained into resolves a lifetime bound and infers borrowed From sources" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "into_view",
        \\struct View<'h> { bytes: &'h [u8], flag: bool }
        \\impl<'h> View<'h> {
        \\    fn new<H: ?Sized + AsRef<[u8]>>(h: &'h H) -> View<'h> {
        \\        View { bytes: h.as_ref(), flag: false }
        \\    }
        \\    fn earliest(mut self, yes: bool) -> View<'h> {
        \\        self.flag = yes;
        \\        self
        \\    }
        \\}
        \\impl<'h, H: ?Sized + AsRef<[u8]>> From<&'h H> for View<'h> {
        \\    fn from(h: &'h H) -> View<'h> { View::new(h) }
        \\}
        \\fn check_view<'h, I: Into<View<'h>>>(input: I) -> usize {
        \\    let v = input.into().earliest(true);
        \\    assert!(v.flag);
        \\    v.bytes.len()
        \\}
        \\#[test] fn convert_borrowed() {
        \\    assert_eq!(check_view(b"hello".as_slice()), 5usize);
        \\    assert_eq!(check_view("world"), 5usize);
        \\    assert_eq!(check_view(b"abc"), 3usize);
        \\}
        \\#[test] fn convert_identity() {
        \\    assert_eq!(check_view(View::new("xy")), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "convert_", 2);
}

test "unannotated as_ref selects the target from where and inline bounds" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "as_ref_bounds",
        \\struct Buffer<P> { data: P }
        \\impl<P> Buffer<P> where P: AsRef<[u8]> {
        \\    fn first(&self) -> u8 {
        \\        let bytes = self.data.as_ref();
        \\        bytes[0]
        \\    }
        \\}
        \\fn change<P: AsMut<[u8]>>(p: &mut P) {
        \\    let bytes = p.as_mut();
        \\    bytes[0] = 7u8;
        \\}
        \\fn count_bytes<I, P>(items: I) -> usize
        \\where I: IntoIterator<Item = P>, P: AsRef<[u8]> {
        \\    let mut count = 0usize;
        \\    for (i, pat) in items.into_iter().enumerate() {
        \\        let pat = pat.as_ref();
        \\        for (depth, &b) in pat.iter().enumerate() {
        \\            count += 1usize;
        \\        }
        \\    }
        \\    count
        \\}
        \\fn as_str_len<P: AsRef<str>>(p: P) -> usize {
        \\    let s = p.as_ref();
        \\    s.len()
        \\}
        \\fn as_path_check<P: AsRef<std::path::Path>>(p: P) -> bool {
        \\    let path = p.as_ref();
        \\    path.is_absolute()
        \\}
        \\#[test] fn check_bytes() {
        \\    assert_eq!(count_bytes(["é", "abc"]), 5usize);
        \\    let text = "abc";
        \\    assert_eq!(count_bytes([&text, &text]), 6usize);
        \\    let owned = vec![String::from("ab"), String::from("c")];
        \\    assert_eq!(count_bytes(owned), 3usize);
        \\    let bytes: [&[u8]; 2] = [b"a".as_slice(), b"bc".as_slice()];
        \\    assert_eq!(count_bytes(bytes), 3usize);
        \\    let buffer = Buffer { data: "abc" };
        \\    assert_eq!(buffer.first(), b'a');
        \\    let mut data = [0u8, 1u8];
        \\    change(&mut data);
        \\    assert_eq!(data[0], 7u8);
        \\}
        \\#[test] fn check_str() {
        \\    assert_eq!(as_str_len(String::from("abc")), 3usize);
        \\    assert_eq!(as_str_len("é"), 2usize);
        \\}
        \\#[test] fn check_path() {
        \\    assert!(as_path_check("/abc"));
        \\    assert!(!as_path_check(String::from("abc")));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "VecDeque preserves logical order across wraparound and growth" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "deque",
        \\use std::collections::VecDeque;
        \\#[test] fn check_ring() {
        \\    let mut q = VecDeque::new();
        \\    for i in 0usize..512usize { q.push_back(i); }
        \\    for i in 0usize..384usize { assert_eq!(q.pop_front(), Some(i)); }
        \\    for i in 512usize..1100usize { q.push_back(i); }
        \\    q.push_front(383usize);
        \\    assert_eq!(q.len(), 717usize);
        \\    if let Some(x) = q.front() { assert_eq!(*x, 383usize); } else { assert!(false); }
        \\    if let Some(x) = q.back() { assert_eq!(*x, 1099usize); } else { assert!(false); }
        \\    assert_eq!(q.pop_back(), Some(1099usize));
        \\    let mut next = 383usize;
        \\    while let Some(id) = q.pop_front() {
        \\        assert_eq!(id, next);
        \\        next += 1usize;
        \\    }
        \\    assert_eq!(next, 1099usize);
        \\    assert!(q.is_empty());
        \\    assert!(q.pop_back().is_none());
        \\    drop(q);
        \\}
        \\#[test] fn check_access() {
        \\    let mut q = std::collections::VecDeque::with_capacity(4usize);
        \\    q.push_front(2usize);
        \\    q.push_back(3usize);
        \\    if let Some(x) = q.front_mut() { *x = 1usize; } else { assert!(false); }
        \\    if let Some(x) = q.back_mut() { *x = 4usize; } else { assert!(false); }
        \\    assert_eq!(q[0usize], 1usize);
        \\    if let Some(x) = q.get(1usize) { assert_eq!(*x, 4usize); } else { assert!(false); }
        \\    assert!(q.get(2usize).is_none());
        \\    let mut n = 0usize;
        \\    for x in q.iter() { n = n * 10usize + *x; }
        \\    assert_eq!(n, 14usize);
        \\    q.clear();
        \\    assert!(q.front().is_none());
        \\    assert!(q.back().is_none());
        \\    drop(q);
        \\}
        \\#[test] fn check_clone() {
        \\    let mut q = VecDeque::from(vec![String::from("tail")]);
        \\    q.push_front(String::from("head"));
        \\    let copy = q.clone();
        \\    q.clear();
        \\    assert_eq!(copy[0usize].as_str(), "head");
        \\    assert_eq!(copy[1usize].as_str(), "tail");
        \\    drop(copy);
        \\    drop(q);
        \\}
        \\#[test] fn check_owned() {
        \\    let mut q: alloc::collections::VecDeque<usize> = Default::default();
        \\    q.push_front(5usize);
        \\    q.push_back(6usize);
        \\    let mut n = 0usize;
        \\    for x in q { n = n * 10usize + x; }
        \\    let more = VecDeque::from([7usize, 8usize]);
        \\    for x in more.into_iter() { n = n * 10usize + x; }
        \\    assert_eq!(n, 5678usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 4);
}

test "AsRef byte target for an associated item inferred from a borrowed Vec" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "as_ref_borrowed_vec",
        \\fn generic_as_ref<I, P>(items: I) -> usize
        \\where I: IntoIterator<Item = P>, P: AsRef<[u8]> {
        \\    let mut n = 0usize;
        \\    for item in items.into_iter() {
        \\        let bytes = item.as_ref();
        \\        for &byte in bytes.iter() { n += byte as usize; }
        \\    }
        \\    n
        \\}
        \\#[test] fn check_borrowed() {
        \\    let items = vec![String::from("ab"), String::from("c")];
        \\    assert_eq!(generic_as_ref(&items), 294usize);
        \\    assert_eq!(items.len(), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "nested argument impl Trait specializes borrowed receivers, callbacks and containers" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "nested_apit",
        \\trait Counter {
        \\    fn read(&self) -> usize;
        \\    fn apply(&mut self, f: impl Fn(usize) -> usize);
        \\}
        \\struct A { value: usize }
        \\struct B { value: usize }
        \\impl Counter for A {
        \\    fn read(&self) -> usize { self.value }
        \\    fn apply(&mut self, f: impl Fn(usize) -> usize) { self.value = f(self.value); }
        \\}
        \\impl Counter for B {
        \\    fn read(&self) -> usize { self.value * 10usize }
        \\    fn apply(&mut self, f: impl Fn(usize) -> usize) { self.value = f(self.value) + 2usize; }
        \\}
        \\fn count(r: &impl Counter) -> usize { r.read() }
        \\fn bump(r: &mut impl Counter) { r.apply(|x| x + 1usize); }
        \\fn add(r: &mut impl Counter, amount: usize) { r.apply(|x| x + amount); }
        \\fn first(rs: &[impl Counter]) -> usize { rs[0usize].read() }
        \\fn both<T>(pair: (&impl Counter, &impl Counter), extra: T) -> usize {
        \\    pair.0.read() + pair.1.read()
        \\}
        \\fn optional(r: Option<impl Counter>) -> usize {
        \\    match r { Some(v) => v.read(), None => 0usize }
        \\}
        \\#[test] fn check_receivers() {
        \\    let mut a = A { value: 4usize };
        \\    let mut b = B { value: 4usize };
        \\    bump(&mut a);
        \\    bump(&mut b);
        \\    assert_eq!(a.value, 5usize);
        \\    assert_eq!(b.value, 7usize);
        \\    assert_eq!(count(&a), 5usize);
        \\    assert_eq!(count(&b), 70usize);
        \\    assert_eq!(both((&a, &b), 0usize), 75usize);
        \\    add(&mut a, 3usize);
        \\    assert_eq!(a.value, 8usize);
        \\}
        \\#[test] fn check_containers() {
        \\    let items = [B { value: 3usize }];
        \\    assert_eq!(first(&items), 30usize);
        \\    assert_eq!(optional(Some(A { value: 6usize })), 6usize);
        \\    assert_eq!(optional(Some(B { value: 6usize })), 60usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "boxed uninitialized slice round trips through thin and wide raw pointers" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "boxed_slots",
        \\use core::mem::MaybeUninit;
        \\use core::ptr;
        \\#[test] fn check_slots() {
        \\    let p = Box::into_raw((0..4).map(|_| MaybeUninit::<u32>::uninit())
        \\        .collect::<Box<[_]>>()).cast::<u32>();
        \\    unsafe {
        \\        ptr::write_volatile(p.add(2), 73u32);
        \\        let view = ptr::slice_from_raw_parts(p, 4).cast::<u32>();
        \\        assert_eq!(ptr::read_volatile(view.add(3).offset(-1isize)), 73u32);
        \\        let slots = Box::from_raw(ptr::slice_from_raw_parts_mut(
        \\            p.cast::<MaybeUninit<u32>>(), 4));
        \\        assert_eq!(slots.len(), 4usize);
        \\        drop(slots);
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "AtomicIsize get_mut aliases the slot read by load" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "atomic_slot",
        \\use core::sync::atomic::{AtomicIsize, Ordering};
        \\#[test] fn check_slot() {
        \\    let mut counter = AtomicIsize::new(5isize);
        \\    let slot = counter.get_mut();
        \\    assert_eq!(*slot, 5isize);
        \\    *slot = -7isize;
        \\    assert_eq!(counter.load(Ordering::Relaxed), -7isize);
        \\    *AtomicIsize::get_mut(&mut counter) = 9isize;
        \\    assert_eq!(counter.load(Ordering::Relaxed), 9isize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "collect slice owners with inferred and concrete elements and UTF-8 strings" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_owners",
        \\use std::sync::Arc;
        \\#[test] fn check_owners() {
        \\    let boxed = (0u32..3u32).collect::<Box<[u32]>>();
        \\    let inferred = (1u32..4u32).collect::<Arc<[_]>>();
        \\    let shared = (2u32..5u32).collect::<Arc<[u32]>>();
        \\    assert_eq!(boxed[1], 1u32);
        \\    assert_eq!(inferred[1], 2u32);
        \\    assert_eq!(shared[1], 3u32);
        \\    let text = "é".chars().collect::<Box<str>>();
        \\    let shared_text = "éa".chars().collect::<Arc<str>>();
        \\    assert_eq!(text.len(), 2usize);
        \\    assert_eq!(shared_text.len(), 3usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "encode_utf8 infers the element type of a local repeat array" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "infer_utf8_buffer",
        \\#[test] fn check_buffer() {
        \\    let c = 'é';
        \\    let mut buf = [0; 4];
        \\    let bytes = c.encode_utf8(&mut buf).as_bytes();
        \\    assert_eq!(bytes.len(), 2usize);
        \\    assert_eq!(bytes[0], 195u8);
        \\    assert_eq!(bytes[1], 169u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "empty local borrows infer slice and zero-length array elements" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "empty_borrows",
        \\fn take_mut_slice(s: &mut [Option<u32>]) -> usize { s.len() }
        \\fn take_slice(s: &[u64]) -> usize { s.len() }
        \\fn take_array(s: &[u16; 0]) -> usize { s.len() }
        \\#[test] fn check_empty() {
        \\    let slots = &mut [];
        \\    assert_eq!(take_mut_slice(slots), 0usize);
        \\    let empty = &[];
        \\    assert_eq!(take_slice(empty), 0usize);
        \\    let array = [];
        \\    assert_eq!(take_array(&array), 0usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "mutable slice parameter infers local array elements" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "infer_slice_element",
        \\fn takes_u16_slice(s: &mut [u16]) {
        \\    assert_eq!(s.len(), 3usize);
        \\    s[1] = 513u16;
        \\}
        \\#[test] fn check_arrays() {
        \\    let mut arr = [0; 3];
        \\    takes_u16_slice(&mut arr);
        \\    assert_eq!(arr[1], 513u16);
        \\    let mut list = [0, 1, 2];
        \\    takes_u16_slice(&mut list);
        \\    assert_eq!(list[1], 513u16);
        \\    assert_eq!(list[2], 2u16);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "indexed char fields from a returned slice encode into a temporary byte array" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "indexed_char_fields",
        \\struct Pair { start: char, end: char }
        \\struct Pairs { items: [Pair; 1] }
        \\impl Pairs {
        \\    fn ranges(&self) -> &[Pair] { &self.items }
        \\    fn literal(&self) -> Option<Vec<u8>> {
        \\        let rs = self.ranges();
        \\        if rs.len() == 1 && rs[0].start == rs[0].end {
        \\            Some(rs[0].start.encode_utf8(&mut [0; 4]).to_string().into_bytes())
        \\        } else {
        \\            None
        \\        }
        \\    }
        \\}
        \\fn singleton(c: char) -> Vec<u8> {
        \\    let pairs = Pairs { items: [Pair { start: c, end: c }] };
        \\    pairs.literal().unwrap()
        \\}
        \\fn equal(rs: &[Pair]) -> bool { rs[0].start == rs[0].end }
        \\struct BytePair { start: u8, end: u8 }
        \\fn bytes(rs: &[Pair]) -> Vec<BytePair> {
        \\    rs.iter().map(|r| BytePair {
        \\        start: u8::try_from(r.start).unwrap(),
        \\        end: u8::try_from(r.end).unwrap(),
        \\    }).collect()
        \\}
        \\#[test] fn check_fields() {
        \\    let pairs = Pairs { items: [Pair { start: 'a', end: 'z' }] };
        \\    assert!(!equal(pairs.ranges()));
        \\    assert!(pairs.literal().is_none());
        \\    let mapped = bytes(pairs.ranges());
        \\    assert_eq!(mapped[0].start, 97u8);
        \\    assert_eq!(mapped[0].end, 122u8);
        \\}
        \\#[test] fn check_encoded_bytes() {
        \\    let ascii = singleton('a');
        \\    assert_eq!(ascii.len(), 1usize);
        \\    assert_eq!(ascii[0], 97u8);
        \\    let accent = singleton('é');
        \\    assert_eq!(accent.len(), 2usize);
        \\    assert_eq!(accent[0], 195u8);
        \\    assert_eq!(accent[1], 169u8);
        \\    let crab = singleton('🦀');
        \\    assert_eq!(crab.len(), 4usize);
        \\    assert_eq!(crab[0], 240u8);
        \\    assert_eq!(crab[1], 159u8);
        \\    assert_eq!(crab[2], 166u8);
        \\    assert_eq!(crab[3], 128u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "checked char conversions preserve scalar values and reject invalid inputs" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "checked_char_conversions",
        \\#[test] fn check_conversions() {
        \\    assert_eq!(u8::try_from('A').unwrap(), 65u8);
        \\    assert_eq!(u8::try_from('ÿ').unwrap(), 255u8);
        \\    assert!(u8::try_from('Ā').is_err());
        \\    assert!(u8::try_from('🦀').is_err());
        \\    assert_eq!(u16::try_from('€').unwrap(), 8364u16);
        \\    assert!(u16::try_from('🦀').is_err());
        \\    assert_eq!(u32::from('🦀'), 129408u32);
        \\    assert_eq!(char::try_from(129408u32).unwrap(), '🦀');
        \\    assert!(char::try_from(0xd800u32).is_err());
        \\    assert!(char::try_from(0x110000u32).is_err());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "variant turbofish preserves payload types without an expected type" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "variant_turbofish",
        \\fn f<P, G, N>(p: P) -> usize
        \\where P: IntoIterator<Item = G>, G: IntoIterator<Item = Option<N>>, N: AsRef<str> {
        \\    let mut total = 0usize;
        \\    for group in p.into_iter() {
        \\        for item in group.into_iter() {
        \\            if let Some(name) = item {
        \\                let text = name.as_ref();
        \\                total += text.len();
        \\            }
        \\        }
        \\    }
        \\    total
        \\}
        \\#[test] fn check_nested() {
        \\    assert_eq!(f([[None::<&str>]]), 0usize);
        \\    assert_eq!(f([[Some::<&str>("abc")]]), 3usize);
        \\}
        \\#[test] fn check_option() {
        \\    let a = Option::<u32>::None;
        \\    let b = Option::None::<u32>;
        \\    assert_eq!(a.unwrap_or(1u32), 1u32);
        \\    assert_eq!(b.unwrap_or(2u32), 2u32);
        \\    assert!(core::option::Option::<u32>::None.is_none());
        \\    assert!(std::option::Option::<u32>::None.is_none());
        \\    assert_eq!(Option::<u32>::Some(3).unwrap(), 3u32);
        \\    assert_eq!(Some::<_>("abc").unwrap().len(), 3usize);
        \\}
        \\#[test] fn check_result() {
        \\    let ok = Ok::<u32, &str>(5);
        \\    let err = Err::<u32, &str>("e");
        \\    assert_eq!(match ok { Ok(n) => n, Err(s) => s.len() as u32 }, 5u32);
        \\    assert_eq!(err.unwrap_or(7u32), 7u32);
        \\    assert_eq!(Result::<u32, &str>::Ok(8).unwrap(), 8u32);
        \\    assert_eq!(Result::<u32, &str>::Err("e").unwrap_err(), "e");
        \\    assert_eq!(Ok::<_, &str>(9u32).unwrap(), 9u32);
        \\    assert_eq!(Err::<usize, _>("e").unwrap_err().len(), 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "nested IntoIterator preserves optional names after polling a local enumerate" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "group_names",
        \\use std::sync::Arc;
        \\struct N { unrelated: usize }
        \\struct GroupInfo { total: usize }
        \\impl GroupInfo {
        \\    fn new<P, G, N>(pattern_groups: P) -> GroupInfo
        \\    where P: IntoIterator<Item = G>, G: IntoIterator<Item = Option<N>>, N: AsRef<str> {
        \\        let mut info = GroupInfo { total: 0usize };
        \\        for (_, groups) in pattern_groups.into_iter().enumerate() {
        \\            let mut it = groups.into_iter().enumerate();
        \\            it.next();
        \\            for (_, maybe_name) in it {
        \\                info.add_explicit_group(maybe_name);
        \\            }
        \\        }
        \\        info
        \\    }
        \\    fn add_explicit_group<N: AsRef<str>>(&mut self, maybe_name: Option<N>) {
        \\        if let Some(name) = maybe_name {
        \\            let name = Arc::<str>::from(name.as_ref());
        \\            self.total += name.len();
        \\        }
        \\    }
        \\}
        \\#[test] fn check_empty() {
        \\    let info = GroupInfo::new(core::iter::empty::<[Option<&str>; 0]>());
        \\    assert_eq!(info.total, 0usize);
        \\}
        \\#[test] fn check_array() {
        \\    let info = GroupInfo::new([[None::<&str>]]);
        \\    assert_eq!(info.total, 0usize);
        \\    let named = GroupInfo::new([[Some("skip"), Some("abc")]]);
        \\    assert_eq!(named.total, 3usize);
        \\}
        \\fn mapped(captures: &[Vec<Option<Arc<str>>>]) -> GroupInfo {
        \\    GroupInfo::new(captures.iter().map(|x| x.iter().map(|y| y.as_ref())))
        \\}
        \\#[test] fn check_mapped() {
        \\    let mut names: Vec<Option<Arc<str>>> = Vec::new();
        \\    names.push(Some(Arc::<str>::from("skip")));
        \\    names.push(None);
        \\    names.push(Some(Arc::<str>::from("alpha")));
        \\    let mut more: Vec<Option<Arc<str>>> = Vec::new();
        \\    more.push(None);
        \\    more.push(Some(Arc::<str>::from("xy")));
        \\    let data = [names, more];
        \\    let info = mapped(data.as_slice());
        \\    assert_eq!(info.total, 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "alias impls share a nominal owner and retain concrete Self" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alias_impl",
        \\struct Wrap<T> { data: T }
        \\type OwnedWrap = Wrap<Vec<u32>>;
        \\impl<T> Wrap<T> {
        \\    fn generic_id(&self) -> usize { 1 }
        \\}
        \\impl OwnedWrap {
        \\    fn initial(x: u32) -> OwnedWrap { Self { data: vec![x] } }
        \\    fn push_one(&mut self, y: u32) { self.data.push(y); }
        \\}
        \\trait Count { fn count_items(&self) -> usize; }
        \\impl Count for OwnedWrap {
        \\    fn count_items(&self) -> usize { self.data.len() }
        \\}
        \\#[test] fn check_base() {
        \\    let mut w = Wrap::initial(10);
        \\    w.push_one(30);
        \\    assert_eq!(w.data[0], 10u32);
        \\    assert_eq!(w.data[1], 30u32);
        \\    assert_eq!(w.generic_id(), 1usize);
        \\}
        \\#[test] fn check_alias() {
        \\    let w = OwnedWrap::initial(20);
        \\    assert_eq!(w.data[0], 20u32);
        \\}
        \\#[test] fn check_trait() {
        \\    let w: Wrap<Vec<u32>> = Wrap { data: vec![1u32, 2u32] };
        \\    assert_eq!(w.count_items(), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "reexported alias chain resolves impl in the declaring module" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alias_chain",
        \\mod model {
        \\    pub struct Item<T> { pub value: T }
        \\    pub type Number = Item<u32>;
        \\    pub type Nested = Number;
        \\}
        \\pub use model::Nested as Local;
        \\impl Local {
        \\    fn create(value: u32) -> Self { Self { value } }
        \\}
        \\#[test] fn check_chain() {
        \\    let item = model::Item::create(42);
        \\    assert_eq!(item.value, 42u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "same-name alias methods dispatch by concrete receiver" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "alias_dispatch",
        \\struct Wrap<T> { data: T }
        \\type Small = Wrap<u8>;
        \\type Large = Wrap<u32>;
        \\impl Small { fn width(&self) -> usize { 1 } }
        \\impl Large { fn width(&self) -> usize { 4 } }
        \\trait Width { fn bytes(&self) -> usize; }
        \\impl Width for Small { fn bytes(&self) -> usize { 1 } }
        \\impl Width for Large { fn bytes(&self) -> usize { 4 } }
        \\#[test] fn check_width() {
        \\    let small: Wrap<u8> = Wrap { data: 1u8 };
        \\    let large: Wrap<u32> = Wrap { data: 1u32 };
        \\    assert_eq!(small.width(), 1usize);
        \\    assert_eq!(large.width(), 4usize);
        \\    assert_eq!(small.bytes(), 1usize);
        \\    assert_eq!(large.bytes(), 4usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "seven argument call projects matcher references through nested FnMut bounds" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "matcher_callback",
        \\trait MyMatcher {
        \\    type Captures;
        \\    type Error;
        \\    fn capture_index(&self, name: &str) -> Option<usize>;
        \\}
        \\impl<'a, M: MyMatcher + ?Sized> MyMatcher for &'a M {
        \\    type Captures = M::Captures;
        \\    type Error = M::Error;
        \\    fn capture_index(&self, name: &str) -> Option<usize> {
        \\        (**self).capture_index(name)
        \\    }
        \\}
        \\struct ConcreteMatcher { offset: usize }
        \\struct Groups { byte: u8 }
        \\impl MyMatcher for ConcreteMatcher {
        \\    type Captures = Groups;
        \\    type Error = u32;
        \\    fn capture_index(&self, name: &str) -> Option<usize> {
        \\        Some(self.offset + name.len())
        \\    }
        \\}
        \\impl Groups {
        \\    fn interpolate<N>(&self, mut lookup: N, dst: &mut Vec<u8>)
        \\    where N: FnMut(&str) -> Option<usize> {
        \\        if lookup("id") == Some(5usize) { dst.push(self.byte); }
        \\    }
        \\}
        \\fn run_with<M, F>(
        \\    m: M, a: &[u8], b: &[u8], r: std::ops::Range<usize>,
        \\    caps: &mut M::Captures, dst: &mut Vec<u8>, mut f: F,
        \\) -> Result<(), M::Error>
        \\where M: MyMatcher, F: FnMut(&M::Captures, &mut Vec<u8>) -> bool {
        \\    dst.extend(&a[r.start..r.end]);
        \\    if f(caps, dst) { dst.extend(b); }
        \\    Ok(())
        \\}
        \\struct Space { dst: Vec<u8>, caps: Groups, matches: Vec<usize> }
        \\fn replace(matcher: &ConcreteMatcher, space: &mut Space) -> Result<(), u32> {
        \\    let &mut Space { ref mut dst, ref mut caps, ref mut matches } = space;
        \\    let range = 1usize..2usize;
        \\    run_with(matcher, b"ab", b"!", range.clone(), caps, dst, |caps, dst| {
        \\        let start = dst.len();
        \\        caps.interpolate(|name| matcher.capture_index(name), dst);
        \\        matches.push(dst.len() - start);
        \\        true
        \\    })
        \\}
        \\#[test] fn check_replace() {
        \\    let matcher = ConcreteMatcher { offset: 3 };
        \\    let mut space = Space { dst: Vec::new(), caps: Groups { byte: 42 }, matches: Vec::new() };
        \\    assert!(replace(&matcher, &mut space).is_ok());
        \\    assert_eq!(space.matches[0], 1usize);
        \\    assert_eq!(space.dst.len(), 3usize);
        \\    assert_eq!(space.dst[0], b'b');
        \\    assert_eq!(space.dst[1], 42u8);
        \\    assert_eq!(space.dst[2], b'!');
        \\    let borrowed = &matcher;
        \\    let result: Result<(), u32> = run_with(
        \\        &borrowed, b"xy", b"!", 0usize..1usize, &mut space.caps, &mut space.dst,
        \\        |caps, dst| { dst.push(caps.byte); false },
        \\    );
        \\    assert!(result.is_ok());
        \\    assert_eq!(space.dst.len(), 5usize);
        \\    assert_eq!(space.dst[3], b'x');
        \\    assert_eq!(space.dst[4], 42u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_replace", 1);
}

test "Cell snapshots Wrapping payloads and infers the counter width" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "wrapping_cell",
        \\use core::cell::Cell;
        \\use core::num::Wrapping;
        \\struct Local { pin_count: Cell<Wrapping<usize>> }
        \\impl Local {
        \\    fn pin(&self) -> usize {
        \\        let count = self.pin_count.get();
        \\        self.pin_count.set(count + Wrapping(1));
        \\        count.0
        \\    }
        \\}
        \\#[test] fn check_counter() {
        \\    let local = Local { pin_count: Cell::new(Wrapping(usize::MAX)) };
        \\    assert_eq!(local.pin(), usize::MAX);
        \\    assert_eq!(local.pin(), 0usize);
        \\    let old = local.pin_count.replace(Wrapping(9));
        \\    assert_eq!(old.0, 1usize);
        \\    assert_eq!(local.pin_count.take().0, 9usize);
        \\    assert_eq!(local.pin_count.get().0, 0usize);
        \\    assert_eq!(core::mem::size_of::<Wrapping<usize>>(), core::mem::size_of::<usize>());
        \\}
        \\#[test] fn check_arithmetic() {
        \\    let high = Wrapping(u8::MAX) + Wrapping(1);
        \\    let low = Wrapping(0u8) - Wrapping(1);
        \\    assert_eq!(high.0, 0u8);
        \\    assert_eq!(low.0, u8::MAX);
        \\    assert_eq!((Wrapping(1) + low).0, 0u8);
        \\    assert_eq!((low >> 9usize).0, 127u8);
        \\    assert_eq!((Wrapping(1u8) << 8usize).0, 1u8);
        \\    assert_eq!((!low).0, 0u8);
        \\    assert_eq!((-low).0, 1u8);
        \\    assert_eq!(((low & Wrapping(15)) ^ Wrapping(3) | Wrapping(16)).0, 28u8);
        \\    assert_eq!((Wrapping(i64::MIN) / Wrapping(-1)).0, i64::MIN);
        \\    assert_eq!((Wrapping(i64::MIN) % Wrapping(-1)).0, 0i64);
        \\    let mut n: std::num::Wrapping<u8> = Wrapping::default();
        \\    n.0 = 128;
        \\    n *= Wrapping(2);
        \\    assert!(n == high);
        \\    n -= Wrapping(1);
        \\    assert!(n > high);
        \\    n += Wrapping(1);
        \\    assert_eq!(n.0, 0u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "UnsafeCell exposes ManuallyDrop storage for dereference, take and drop" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "manual_cell",
        \\use core::cell::UnsafeCell;
        \\use core::mem::ManuallyDrop;
        \\struct BoxStruct { start: usize, end: usize }
        \\impl BoxStruct {
        \\    fn width(&self) -> usize { self.end - self.start }
        \\}
        \\struct Owner { value: UnsafeCell<ManuallyDrop<BoxStruct>> }
        \\#[test] fn check_manual() {
        \\    let owner = Owner {
        \\        value: UnsafeCell::new(ManuallyDrop::new(BoxStruct { start: 2, end: 7 })),
        \\    };
        \\    unsafe {
        \\        let md = &mut *owner.value.get();
        \\        assert_eq!(md.width(), 5usize);
        \\        md.end = 11;
        \\        let borrowed: &BoxStruct = &**md;
        \\        assert_eq!(borrowed.width(), 9usize);
        \\        let taken = ManuallyDrop::take(md);
        \\        assert_eq!(taken.end, 11usize);
        \\        let mut other = ManuallyDrop::new(taken);
        \\        ManuallyDrop::drop(&mut other);
        \\    }
        \\    let m = ManuallyDrop::new(BoxStruct { start: 3, end: 4 });
        \\    assert_eq!(ManuallyDrop::into_inner(m).width(), 1usize);
        \\    assert_eq!(core::mem::size_of::<ManuallyDrop<BoxStruct>>(), core::mem::size_of::<BoxStruct>());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_manual", 1);
}

test "wildcard raw pointer casts infer the pointee for generic From" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "pointer_from",
        \\use core::marker::PhantomData;
        \\struct Entry { v: u32 }
        \\struct PtrBox<T> { raw: usize, _m: PhantomData<T> }
        \\impl<T> From<*const T> for PtrBox<T> {
        \\    fn from(p: *const T) -> Self {
        \\        Self::from_usize(p as usize)
        \\    }
        \\}
        \\impl<T> PtrBox<T> {
        \\    fn from_usize(raw: usize) -> Self { Self { raw, _m: PhantomData } }
        \\    fn as_ptr(&self) -> *const T { self.raw as *const T }
        \\}
        \\#[test] fn check_const() {
        \\    let e = Entry { v: 42 };
        \\    let r: &Entry = &e;
        \\    let b = PtrBox::from(r as *const _);
        \\    unsafe { assert_eq!((*b.as_ptr()).v, 42u32); }
        \\}
        \\#[test] fn check_mut() {
        \\    let mut e = Entry { v: 7 };
        \\    let p = (&mut e) as *mut _;
        \\    unsafe { (*p).v += 1; }
        \\    let q = p as *const _;
        \\    unsafe { assert_eq!((*q).v, 8u32); }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "generic From infers the target from an Option payload" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "option_from",
        \\struct Entry { v: u32 }
        \\struct Wrapper<'a, T> { value: Option<&'a T> }
        \\impl<'a, T> From<Option<&'a T>> for Wrapper<'a, T> {
        \\    fn from(value: Option<&'a T>) -> Self { Self { value } }
        \\}
        \\#[test] fn check_option() {
        \\    let e = Entry { v: 13 };
        \\    let w = Wrapper::from(Some(&e));
        \\    match w.value {
        \\        Some(r) => assert_eq!(r.v, 13u32),
        \\        None => assert!(false),
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_option", 1);
}

test "associated calls distinguish trait functions from inherent receivers" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "associated_calls",
        \\struct Node { v: u32 }
        \\impl Node {
        \\    fn finalize(&self) -> u32 { self.v }
        \\    fn read(&self) -> u32 { self.v }
        \\}
        \\trait Elem {
        \\    fn pick(entry: &u32) -> u32;
        \\    fn finalize(x: &u32, y: u32) -> u32;
        \\    fn element_of(entry: &u32) -> u32;
        \\    fn read(entry: &u32) -> u32;
        \\}
        \\impl Elem for Node {
        \\    fn pick(entry: &u32) -> u32 { *entry }
        \\    fn finalize(x: &u32, y: u32) -> u32 { *x + y }
        \\    fn element_of(entry: &u32) -> u32 { *entry }
        \\    fn read(entry: &u32) -> u32 { Self::element_of(entry) }
        \\}
        \\trait Other { fn pick(entry: &u32) -> u32; }
        \\impl Other for Node { fn pick(entry: &u32) -> u32 { *entry + 1 } }
        \\struct Runner<C> { node: C }
        \\impl<C: Other> Runner<C> {
        \\    fn invoke(&self, entry: &u32) -> u32 { C::pick(entry) }
        \\}
        \\fn run<C: Elem>(x: &u32, y: u32) -> u32 { C::finalize(x, y) }
        \\#[test] fn check_generic() {
        \\    assert_eq!(run::<Node>(&10, 32), 42u32);
        \\    let runner = Runner { node: Node { v: 17 } };
        \\    assert_eq!(runner.invoke(&10), 11u32);
        \\}
        \\#[test] fn check_receiver() {
        \\    let node = Node { v: 17 };
        \\    assert_eq!(node.finalize(), 17u32);
        \\    assert_eq!(Node::finalize(&node), 17u32);
        \\}
        \\#[test] fn check_concrete() {
        \\    let entry = 10u32;
        \\    assert_eq!(Node::finalize(&entry, 32), 42u32);
        \\    assert_eq!(Node::read(&entry), 10u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "RangeBounds borrows typed endpoints and distinguishes all six range forms" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "range_bounds",
        \\fn bounds_of<R: core::ops::RangeBounds<u8>>(range: R) -> (usize, Option<usize>) {
        \\    use core::ops::Bound;
        \\    let start = match range.start_bound() {
        \\        Bound::Included(&i) => usize::from(i),
        \\        Bound::Excluded(&i) => usize::from(i).checked_add(1).unwrap(),
        \\        Bound::Unbounded => 0,
        \\    };
        \\    let end = match range.end_bound() {
        \\        Bound::Included(&i) => Some(usize::from(i).checked_add(1).unwrap()),
        \\        Bound::Excluded(&i) => Some(usize::from(i)),
        \\        Bound::Unbounded => None,
        \\    };
        \\    (start, end)
        \\}
        \\fn verify(pair: (usize, Option<usize>), start: usize, end: usize) {
        \\    assert_eq!(pair.0, start);
        \\    assert_eq!(pair.1.unwrap_or(257usize), end);
        \\}
        \\#[test] fn check_bounds() {
        \\    verify(bounds_of(..), 0, 257);
        \\    verify(bounds_of(3u8..7u8), 3, 7);
        \\    verify(bounds_of(3u8..=7u8), 3, 8);
        \\    verify(bounds_of(5u8..), 5, 257);
        \\    verify(bounds_of(..9u8), 0, 9);
        \\    verify(bounds_of(..=9u8), 0, 10);
        \\    use core::ops::Bound;
        \\    verify(bounds_of((Bound::Excluded(3u8), Bound::Included(7u8))), 4, 8);
        \\}
        \\fn includes<R: core::ops::RangeBounds<u8>>(range: R, x: u8) -> bool {
        \\    range.contains(&x)
        \\}
        \\#[test] fn check_contains() {
        \\    assert!(includes(.., 0));
        \\    assert!(includes(.., 255));
        \\    assert!(includes(3u8..7u8, 3));
        \\    assert!(!includes(3u8..7u8, 7));
        \\    assert!(includes(3u8..=7u8, 7));
        \\    assert!(!includes(3u8..=7u8, 2));
        \\    assert!(includes(5u8.., 5));
        \\    assert!(!includes(5u8.., 4));
        \\    assert!(includes(..9u8, 8));
        \\    assert!(!includes(..9u8, 9));
        \\    assert!(includes(..=9u8, 9));
        \\    assert!(!includes(..=9u8, 10));
        \\    use core::ops::Bound;
        \\    assert!(!includes((Bound::Excluded(3u8), Bound::Included(7u8)), 3));
        \\    assert!(includes((Bound::Excluded(3u8), Bound::Included(7u8)), 7));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "Bound constructors and open slice indices" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "bound_values",
        \\use std::ops::Bound;
        \\fn decode(b: core::ops::Bound<u8>) -> usize {
        \\    match b {
        \\        Bound::Included(i) => usize::from(i),
        \\        Bound::Excluded(i) => usize::from(i) + 1,
        \\        Bound::Unbounded => 0,
        \\    }
        \\}
        \\#[test] fn check_values() {
        \\    assert_eq!(decode(Bound::Included(4u8)), 4usize);
        \\    assert_eq!(decode(Bound::Excluded(4u8)), 5usize);
        \\    assert_eq!(decode(Bound::Unbounded), 0usize);
        \\}
        \\#[test] fn check_indices() {
        \\    let bytes: &[u8] = &[1u8, 2u8, 3u8];
        \\    let all = &bytes[..];
        \\    let tail = &bytes[1..];
        \\    let head = &bytes[..1];
        \\    let prefix = &bytes[..=1];
        \\    assert_eq!(all.len(), 3usize);
        \\    assert_eq!(tail[0], 2u8);
        \\    assert_eq!(head.len(), 1usize);
        \\    assert_eq!(prefix.len(), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "inferred remap closure preserves nested ordered newtypes from repeated constants" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "state_remap",
        \\#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
        \\pub struct SmallIndex(u32);
        \\#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
        \\pub struct StateID(SmallIndex);
        \\impl StateID {
        \\    pub const ZERO: StateID = StateID(SmallIndex(0));
        \\}
        \\mod dfa {
        \\    pub const DEAD: crate::StateID = crate::StateID::ZERO;
        \\}
        \\mod other {
        \\    pub struct StateID(pub u32);
        \\    impl StateID {
        \\        pub const ZERO: StateID = StateID(99);
        \\    }
        \\}
        \\use crate::dfa::DEAD;
        \\struct Special { min_match: StateID, max_match: StateID }
        \\fn update(target: &mut Special) {
        \\    let as_index = |id: StateID| -> usize { (id.0).0 as usize };
        \\    let mut parts = vec![DEAD; 4];
        \\    let mut ids = vec![DEAD; 4];
        \\    parts[1] = StateID(SmallIndex(2));
        \\    ids[2] = StateID(SmallIndex(3));
        \\    let remap = |old| ids[as_index(parts[as_index(old)])];
        \\    let id = StateID(SmallIndex(1));
        \\    let x = remap(id);
        \\    if x < target.min_match { target.min_match = x; }
        \\    if x > target.max_match { target.max_match = x; }
        \\}
        \\#[test] fn check_remap() {
        \\    assert_eq!((other::StateID::ZERO).0, 99u32);
        \\    assert_eq!((DEAD.0).0, 0u32);
        \\    let mut target = Special { min_match: StateID(SmallIndex(4)), max_match: DEAD };
        \\    update(&mut target);
        \\    assert_eq!((target.min_match.0).0, 3u32);
        \\    assert_eq!((target.max_match.0).0, 3u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_remap", 1);
}

test "if and while let chains short circuit and scope bindings to the success path" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "let_chains",
        \\fn decode(flag: bool, count: usize, be: bool) -> usize {
        \\    let read = 7usize;
        \\    let mut calls = 0usize;
        \\    if flag && count == 0 && let Some((read, written)) = if be {
        \\        calls += 1;
        \\        Some((1usize, 2usize))
        \\    } else {
        \\        calls += 1;
        \\        Some((3usize, 4usize))
        \\    } {
        \\        assert_eq!(calls, 1usize);
        \\        read * 10 + written
        \\    } else {
        \\        assert_eq!(calls, 0usize);
        \\        read
        \\    }
        \\}
        \\#[test] fn check_decode() {
        \\    assert_eq!(decode(true, 0, true), 12usize);
        \\    assert_eq!(decode(true, 0, false), 34usize);
        \\    assert_eq!(decode(false, 0, true), 7usize);
        \\    assert_eq!(decode(true, 1, false), 7usize);
        \\}
        \\fn sum(opt1: Option<usize>, opt2: Option<usize>) -> usize {
        \\    if let Some(a) = opt1 && a > 5 && let Some(b) = opt2 { a + b } else { 0 }
        \\}
        \\#[test] fn check_sum() {
        \\    assert_eq!(sum(Some(6usize), Some(2usize)), 8usize);
        \\    assert_eq!(sum(Some(5usize), Some(2usize)), 0usize);
        \\    assert_eq!(sum(None, Some(2usize)), 0usize);
        \\    assert_eq!(sum(Some(6usize), None), 0usize);
        \\}
        \\#[test] fn check_capture() {
        \\    let a = 9usize;
        \\    let mut result = 0usize;
        \\    if let Some(a) = Some(2usize) && let Some(b) = Some(a + 1usize) && b > a {
        \\        let add = || a + b;
        \\        result = add();
        \\    }
        \\    assert_eq!(result, 5usize);
        \\    assert_eq!(a, 9usize);
        \\}
        \\fn take(mut limit: usize) -> usize {
        \\    let mut iter = vec![2usize, 3usize, 4usize].into_iter();
        \\    let mut total = 0usize;
        \\    let v = 10usize;
        \\    while limit > 0 && let Some(v) = iter.next() {
        \\        total += v;
        \\        limit -= 1;
        \\    }
        \\    total * v + iter.next().unwrap_or(0usize)
        \\}
        \\#[test] fn check_take() {
        \\    assert_eq!(take(0), 2usize);
        \\    assert_eq!(take(2), 54usize);
        \\    assert_eq!(take(5), 90usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 4);
}

fn collectBrokenTests(limit: u32) !root.LoweredModule {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "broken",
        \\#[test] fn first() {
        \\    let v = unknown_a();
        \\    v + 1;
        \\    3u32.absent_method();
        \\    std::foo::bar;
        \\}
        \\#[test] fn second() {
        \\    unknown_b();
        \\    absent_macro!();
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    return lowerWorkspace(gpa, &ws, &res, &tc, .{ .test_mode = true, .collect_errors = limit });
}

test "collect-errors collects multiple distinct lowering errors across functions and suppresses cascades" {
    var out = try collectBrokenTests(200);
    defer out.deinit(std.testing.allocator);
    const expected = [_]root.Diagnostic{
        .{ .kind = "UnknownFunction", .symbol = "unknown_a", .fn_name = "first", .line = 2 },
        .{ .kind = "UnknownMethod", .symbol = "absent_method", .fn_name = "first", .line = 4 },
        .{ .kind = "UnresolvedPath", .symbol = "std::foo::bar", .fn_name = "first", .line = 5 },
        .{ .kind = "UnknownFunction", .symbol = "unknown_b", .fn_name = "second", .line = 8 },
        .{ .kind = "UnexpandedMacro", .symbol = "absent_macro", .fn_name = "second", .line = 9 },
    };
    try std.testing.expectEqual(expected.len, out.diagnostics.items.len);
    for (expected) |want| {
        for (out.diagnostics.items) |diag| {
            if (diag.line != want.line) continue;
            try std.testing.expectEqualStrings(want.kind, diag.kind);
            try std.testing.expectEqualStrings(want.symbol, std.mem.trimStart(u8, diag.symbol, "."));
            try std.testing.expectEqualStrings(want.fn_name, diag.fn_name);
            try std.testing.expect(diag.file.len > 0 and diag.col > 0);
            break;
        } else return error.MissingDiagnostic;
    }
}

test "collect-errors respects the cap N" {
    var out = try collectBrokenTests(2);
    defer out.deinit(std.testing.allocator);
    try std.testing.expectEqual(2, out.diagnostics.items.len);
}

test "json-errors emits valid JSONL with kind/symbol/file/line/col/fn_name" {
    const gpa = std.testing.allocator;
    var out = try collectBrokenTests(200);
    defer out.deinit(gpa);
    var buf: [4096]u8 = undefined;
    var writer = std.Io.Writer.fixed(&buf);
    for (out.diagnostics.items) |diag| try root.writeJsonDiagnostic(&writer, diag);
    var lines = std.mem.splitScalar(u8, writer.buffered(), '\n');
    try std.testing.expectEqual(5, out.diagnostics.items.len);
    for (out.diagnostics.items) |diag| {
        const parsed = try std.json.parseFromSlice(root.Diagnostic, gpa, lines.next() orelse return error.MissingDiagnostic, .{});
        defer parsed.deinit();
        try std.testing.expectEqualDeep(diag, parsed.value);
    }
    try std.testing.expectEqualStrings("", lines.next() orelse return error.MissingNewline);
    try std.testing.expect(lines.next() == null);
}

test "JIT per-test watchdog kills infinite loop test and continues to next test" {
    const jit = @import("../../codegen/jit.zig");
    const arm = @import("../../codegen/aarch64.zig");
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "watchdog",
        \\#[test] fn hangs() { loop {} }
        \\#[test] fn ok() { assert_eq!(2 + 2, 4); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var out = try lowerWorkspace(gpa, &ws, &res, &tc, .{
        .test_mode = true,
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer out.deinit(gpa);
    try std.testing.expectEqual(2, out.test_fns.items.len);
    var compiled = try arm.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    const tests = out.test_fns.items;
    const hangs: usize = if (std.mem.endsWith(u8, tests[0].name, "hangs")) 0 else 1;
    try std.testing.expect(std.mem.endsWith(u8, tests[hangs].name, "hangs"));
    try std.testing.expect(std.mem.endsWith(u8, tests[1 - hangs].name, "ok"));
    const start = std.Io.Clock.Timestamp.now(std.testing.io, .boot);
    const outcome = try arena.callTestWithTimeout(tests[hangs].fn_id, 150);
    const elapsed = start.durationTo(std.Io.Clock.Timestamp.now(std.testing.io, .boot));
    try std.testing.expect(outcome == .timed_out);
    try std.testing.expect(elapsed.raw.toMilliseconds() < 1000);
    try std.testing.expect(try arena.callTestWithTimeout(tests[1 - hangs].fn_id, 1000) == .passed);
}

test "collect-errors preserves match control flow for inferred Result payloads" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "payload",
        \\fn main() {
        \\    let r: Result<_, u32> = Ok(42u32);
        \\    let n = match r { Ok(value) => value, Err(_) => 0u32 };
        \\    assert_eq!(n, 42u32);
        \\}
    , .{});
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var out = try lowerWorkspace(gpa, &ws, &res, &tc, .{ .collect_errors = 200 });
    defer out.deinit(gpa);
    try std.testing.expectEqual(0, out.diagnostics.items.len);
    try @import("../../ir/opt.zig").validateModule(gpa, &out.module);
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

test "boxed concrete iterators retain range and receiver state" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\struct Counter { current: u32 }
        \\impl Iterator for Counter {
        \\    type Item = u32;
        \\    fn next(&mut self) -> Option<u32> {
        \\        self.current += 1u32;
        \\        Some(self.current)
        \\    }
        \\}
        \\#[test] fn check_concrete() {
        \\    let mut r: Box<dyn Iterator<Item = u32>> = Box::new(1u32..4u32);
        \\    assert_eq!(r.next(), Some(1u32));
        \\    assert_eq!(r.next(), Some(2u32));
        \\    assert_eq!(r.next(), Some(3u32));
        \\    assert!(r.next().is_none());
        \\    assert!(r.next().is_none());
        \\    let mut wide: Box<dyn Iterator<Item = u128>> = Box::new(18446744073709551615u128..18446744073709551617u128);
        \\    assert_eq!(wide.next(), Some(18446744073709551615u128));
        \\    assert_eq!(wide.next(), Some(18446744073709551616u128));
        \\    assert!(wide.next().is_none());
        \\    let mut counter: Box<dyn Iterator<Item = u32>> = Box::new(Counter { current: 10u32 });
        \\    assert_eq!(counter.next(), Some(11u32));
        \\    assert_eq!(counter.next(), Some(12u32));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "AddAssign dispatches by-ref vs by-value rhs without self-recursion" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\use std::ops::AddAssign;
        \\struct Tally { total: usize, count: usize }
        \\impl AddAssign for Tally {
        \\    fn add_assign(&mut self, rhs: Tally) {
        \\        *self += &rhs;
        \\    }
        \\}
        \\impl<'a> AddAssign<&'a Tally> for Tally {
        \\    fn add_assign(&mut self, rhs: &'a Tally) {
        \\        self.total += rhs.total;
        \\        self.count += rhs.count;
        \\    }
        \\}
        \\#[test] fn check_add_assign() {
        \\    let mut a = Tally { total: 10usize, count: 1usize };
        \\    let b = Tally { total: 5usize, count: 2usize };
        \\    a += &b;
        \\    a += Tally { total: 7usize, count: 3usize };
        \\    assert_eq!(a.total, 22usize);
        \\    assert_eq!(a.count, 6usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lowered semantics range from" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "range_from",
        \\#[test] fn check_range_from() {
        \\    let mut sum = 0usize;
        \\    for n in 0usize.. { sum += n; if n == 4 { break; } }
        \\    assert_eq!(sum, 10usize);
        \\    assert_eq!((0usize..).take(5).sum::<usize>(), 10usize);
        \\    assert_eq!((0usize..).map(|x| x + 1).take(3).sum::<usize>(), 6usize);
        \\    assert_eq!((10usize..).zip(0usize..3).count(), 3usize);
        \\    let mut it = 7usize..;
        \\    assert_eq!(it.next(), Some(7usize));
        \\    assert_eq!(it.next(), Some(8usize));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lowered semantics inclusive max" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "inclusive_max",
        \\#[test] fn check_inclusive_max() {
        \\    assert_eq!((0u64..=u64::MAX).take(3).sum::<u64>(), 3u64);
        \\    assert_eq!((u64::MAX..=u64::MAX).count(), 1usize);
        \\    assert_eq!((0u64..=u64::MAX).rev().next(), Some(u64::MAX));
        \\    let mut it = u64::MAX..=u64::MAX;
        \\    assert_eq!(it.next(), Some(u64::MAX));
        \\    assert!(it.next().is_none());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lowered semantics float reduce" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "float_reduce",
        \\#[test] fn check_float_reduce() {
        \\    let a0 = [1.5f32, 2.0f32];
        \\    assert_eq!(a0.iter().copied().sum::<f32>(), 3.5f32);
        \\    assert_eq!(a0.iter().copied().product::<f32>(), 3.0f32);
        \\    assert_eq!(a0.iter().copied().take(0).product::<f32>(), 1.0f32);
        \\    let a1 = [1.5f64, 2.0f64];
        \\    assert_eq!(a1.iter().copied().sum::<f64>(), 3.5f64);
        \\    assert_eq!(a1.iter().copied().product::<f64>(), 3.0f64);
        \\    assert_eq!(a1.iter().copied().take(0).product::<f64>(), 1.0f64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lowered semantics inclusive slice" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "inclusive_slice",
        \\#[test] fn check_inclusive_slice() {
        \\    let a = [3u8, 4u8, 5u8, 6u8];
        \\    let s = &a[..];
        \\    assert_eq!(a[0..=2].len(), 3usize);
        \\    assert_eq!(s[0..=2].len(), 3usize);
        \\    assert_eq!(s[..=2].len(), 3usize);
        \\    let r = 0..=2;
        \\    let part = &s[r];
        \\    assert_eq!(part.len(), 3usize);
        \\    let to = ..=2;
        \\    assert_eq!(s[to].len(), 3usize);
        \\    let v = vec![1u8, 2u8, 3u8, 4u8];
        \\    assert_eq!(v[0..=2].len(), 3usize);
        \\    assert_eq!(&"abcd"[0..=2], "abc");
        \\    assert_eq!(s.get(0..=2).unwrap().len(), 3usize);
        \\    assert!(s.get(..=usize::MAX).is_none());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lowered semantics break pair" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "break_pair",
        \\#[test] fn check_break_pair() {
        \\    let text = loop { break "hello"; };
        \\    assert_eq!(text, "hello");
        \\    let a = [1u8, 2u8, 3u8];
        \\    let part = loop { break &a[1..]; };
        \\    assert_eq!(part.len(), 2usize);
        \\    let wide = loop { break 0x1_0000_0000_0000_0000u128; };
        \\    assert_eq!(wide >> 64, 1u128);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lowered semantics drop move" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "drop_move",
        \\use std::cell::Cell;
        \\thread_local! { static DROPS: Cell<u32> = const { Cell::new(0) }; }
        \\struct Marker;
        \\impl Drop for Marker {
        \\    fn drop(&mut self) { DROPS.with(|c| c.set(c.get() + 1)); }
        \\}
        \\fn take_marker(x: Marker) {}
        \\fn return_marker() -> Marker { let x = Marker; return x; }
        \\#[test] fn check_drop_move() {
        \\    { let a = Marker; std::mem::forget(a); }
        \\    DROPS.with(|c| assert_eq!(c.get(), 0));
        \\    { let a = Marker; let b = a; }
        \\    DROPS.with(|c| assert_eq!(c.get(), 1));
        \\    { let a = Marker; std::mem::drop(a); }
        \\    DROPS.with(|c| assert_eq!(c.get(), 2));
        \\    { let a = return_marker(); take_marker(a); }
        \\    DROPS.with(|c| assert_eq!(c.get(), 3));
        \\    { let b = loop { let a = Marker; break a; }; }
        \\    DROPS.with(|c| assert_eq!(c.get(), 4));
        \\    { let a = Marker; let take = |x: Marker| {}; take(a); }
        \\    DROPS.with(|c| assert_eq!(c.get(), 5));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}
