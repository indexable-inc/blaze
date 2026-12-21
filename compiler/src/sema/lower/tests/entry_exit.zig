const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const lowerWorkspace = root.lowerWorkspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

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
    const jit = @import("../../../codegen/jit.zig");
    const arm = @import("../../../codegen/aarch64.zig");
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
    try @import("../../../ir/opt.zig").validateModule(gpa, &out.module);
}
