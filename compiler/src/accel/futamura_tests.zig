const std = @import("std");
const builtin = @import("builtin");
const r = @import("../codegen/futamura_runtime.zig");
const io = std.testing.io;
const alloc = std.testing.allocator;
const expect = std.testing.expect;
const equal = std.testing.expectEqual;
const print = std.debug.print;
const Stamp = std.Io.Clock.Timestamp;

fn elapsed(start: Stamp) u64 {
    return @intCast(start.durationTo(Stamp.now(io, .boot)).raw.nanoseconds);
}

fn number(n: usize) f64 {
    return @floatFromInt(n);
}

const patterns = [_][]const u8{
    "foo|bar|baz",     "fn [a-z_][a-z0-9_]*", "unsafe|transmute|extern",
    "[A-Z][a-z0-9_]+", "pub fn [a-z_]+.*->",
};

fn compare(dfa: *const r.TableDfa, jit: *const r.FutamuraRegexJit, text: []const u8, cap: usize) !void {
    var a: [256]r.Match = undefined;
    var b: [256]r.Match = undefined;
    const n = dfa.findAll(text, a[0..cap]);
    try equal(n, jit.findAll(text, b[0..cap]));
    const end = @min(n, cap);
    try std.testing.expectEqualSlices(r.Match, a[0..end], b[0..end]);
}

test "unanchored regex specialization, sparse and dense transitions, EOF and short tails" {
    try equal(8, @sizeOf(r.Match));
    const more = [_][]const u8{
        "a|ab|abc",        "a(b|c)+d?", "[^0-9]+",         "a*",   ".*", "(ab)?c",
        "\\d+\\.\\w+\\s?", "ab\\|cd",   "abc|def|ghi|jkl", "a.*b",
    };
    for (patterns ++ more) |pattern| {
        const dfa = try r.TableDfa.compile(pattern);
        var jit = try r.FutamuraRegexJit.compile(io, pattern);
        defer jit.deinit();
        if (std.mem.eql(u8, pattern, "foo|bar|baz")) try expect(jit.uses_neon_prefilter);
        for ([_][]const u8{
            "",                                                                      "xxxxxxxx", "foofoobarbarbaz", "aabbabcabca\nb", "ab|cd 12.name_ \xff\x00",
            "pub fn parse_name(x: Node) -> Item ->\nfn item2 unsafeexterntransmute",
        }) |text| {
            for ([_]usize{ 0, 1, 256 }) |cap| try compare(&dfa, &jit, text, cap);
        }
        var tail: [140]u8 = @splat('!');
        for (1..tail.len + 1) |len| {
            const end = "foobarabc";
            const n = @min(len, end.len);
            @memcpy(tail[len - n .. len], end[end.len - n ..]);
            try compare(&dfa, &jit, tail[0..len], 256);
            @memset(tail[len - n .. len], '!');
        }
    }
}

test "independent leftmost-longest oracle" {
    const expected = [_]r.Match{ .{ .start = 1, .end = 4 }, .{ .start = 4, .end = 6 }, .{ .start = 7, .end = 8 } };
    const dfa = try r.TableDfa.compile("a|abc|ab");
    var out: [3]r.Match = undefined;
    try equal(3, dfa.findAll("xabcabxa", &out));
    try std.testing.expectEqualSlices(r.Match, &expected, &out);
}

const source =
    \\#[derive(Debug, Clone)]
    \\pub struct Cursor<'a> {
    \\    data: &'a [u8],
    \\    offset: usize,
    \\}
    \\impl<'a> Cursor<'a> {
    \\    pub fn advance(&mut self, len: usize) -> Option<&'a [u8]> {
    \\        let end = self.offset.checked_add(len)?;
    \\        let bytes = self.data.get(self.offset..end)?;
    \\        self.offset = end;
    \\        Some(bytes)
    \\    }
    \\    fn remaining(&self) -> usize {
    \\        self.data.len() - self.offset
    \\    }
    \\}
    \\pub fn parse_header(input: &[u8]) -> Option<u32> {
    \\    let mut cursor = Cursor { data: input, offset: 0 };
    \\    let magic = cursor.advance(4)?;
    \\    if magic != b"foob" { return None; }
    \\    Some(u32::from_le_bytes(cursor.advance(4)?.try_into().ok()?))
    \\}
    \\unsafe extern "C" fn decode(raw: *const u8, len: usize) -> u32 {
    \\    let input = unsafe { core::slice::from_raw_parts(raw, len) };
    \\    parse_header(input).unwrap_or_default()
    \\}
    \\
;

fn scan(engine: anytype, text: []const u8, out: []r.Match, count: usize) !u64 {
    const start = Stamp.now(io, .boot);
    const found = engine.findAll(text, out);
    const ns = elapsed(start);
    try equal(count, found);
    return ns;
}

test "4 MiB Rust source, every offset and ReleaseFast specialization throughput" {
    const text = try alloc.alloc(u8, 4 * 1024 * 1024);
    defer alloc.free(text);
    var offset: usize = 0;
    while (offset < text.len) {
        const n = @min(source.len, text.len - offset);
        @memcpy(text[offset..][0..n], source[0..n]);
        offset += n;
    }
    const a = try alloc.alloc(r.Match, text.len / 16);
    defer alloc.free(a);
    const b = try alloc.alloc(r.Match, a.len);
    defer alloc.free(b);
    const bench = "#\\[derive\\(\\w+";
    for (patterns ++ [_][]const u8{bench}) |pattern| {
        const dfa = try r.TableDfa.compile(pattern);
        var jit = try r.FutamuraRegexJit.compile(io, pattern);
        defer jit.deinit();
        const n = dfa.findAll(text, a);
        try expect(n > 0 and n <= a.len);
        try equal(n, jit.findAll(text, b));
        try std.testing.expectEqualSlices(r.Match, a[0..n], b[0..n]);
        const is_bench = std.mem.eql(u8, pattern, bench);
        if (is_bench) try expect(jit.uses_neon_prefilter);
        var table_ns: u64 = std.math.maxInt(u64);
        var native_ns: u64 = std.math.maxInt(u64);
        var compile_ns = jit.compile_ns;
        const iters: usize = if (is_bench) 5 else 3;
        for (0..iters) |_| {
            var fresh = try r.FutamuraRegexJit.compile(io, pattern);
            defer fresh.deinit();
            compile_ns = @min(compile_ns, fresh.compile_ns);
            table_ns = @min(table_ns, try scan(&dfa, text, a, n));
            native_ns = @min(native_ns, try scan(&fresh, text, b, n));
            try std.testing.expectEqualSlices(r.Match, a[0..n], b[0..n]);
        }
        const speedup = number(table_ns) / number(native_ns);
        print("4 MiB Rust, {s}, {d} matches, {d} states, {d} B, neon={any}, compile {d:.3} us, TableDfa {d:.2} GB/s, Futamura {d:.2} GB/s, {d:.2}x\n", .{
            pattern, n, jit.state_count, jit.code_bytes, jit.uses_neon_prefilter, number(compile_ns) / 1000, number(text.len) / number(table_ns), number(text.len) / number(native_ns), speedup,
        });
        if (builtin.mode == .fast) {
            if (is_bench) {
                try expect(compile_ns < 50_000);
                try expect(speedup >= 3);
            } else {
                try expect(compile_ns < 100_000);
            }
        }
    }
}

test "NEON nibble positions and every start key" {
    if (!r.native) return error.SkipZigTest;
    var jit = try r.FutamuraRegexJit.compile(std.testing.io, "a|b|c|d");
    defer jit.deinit();
    var input: [128]u8 = @splat('_');
    var out: [1]r.Match = undefined;
    for (0..64) |i| {
        input[i] = "abcd"[i % 4];
        try std.testing.expectEqual(1, jit.findAll(&input, &out));
        try std.testing.expectEqual(i, out[0].start);
        input[i] = '_';
    }
}
