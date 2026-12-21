const std = @import("std");
const t = std.testing;
const a = t.allocator;
const print = std.debug.print;
const l = @import("pmull_lexer.zig");
const Builder = @import("inproc_sfi_exec.zig").SfiBuilder;
const s = @import("in_daemon_sfi.zig");
const now = @import("platform.zig").now;

fn f(n: u64) f64 {
    return @floatFromInt(n);
}

test "prefix XOR basis and exhaustive repeated 16-bit patterns with both escape carries" {
    for (0..64) |i| {
        const b = @as(u64, 1) << @intCast(i);
        try t.expectEqual(0 -% b, l.prefixXor(b));
    }
    for (0..65536) |v| {
        const x = v * 0x0001000100010001;
        for ([_]bool{ false, true }) |initial| {
            var run = initial;
            var mask: u64 = 0;
            var prefix: u64 = 0;
            var odd = false;
            for (0..64) |i| {
                const b = @as(u64, 1) << @intCast(i);
                if (run) mask |= b;
                run = x & b != 0 and !run;
                odd = odd != (x & b != 0);
                if (odd) prefix |= b;
            }
            var carry = initial;
            try t.expectEqual(prefix, l.prefixXor(x));
            try t.expectEqual(mask, l.escaped(x, &carry));
            try t.expectEqual(run, carry);
        }
    }
}
test "quote after 0 through 129 backslashes at every alignment" {
    var buf: [256]u8 = undefined;
    var out: [256]l.Token = undefined;
    for (0..64) |pad| {
        for (0..130) |len| {
            @memset(buf[0..pad], ' ');
            buf[pad] = '"';
            const end = pad + 1 + len;
            @memset(buf[pad + 1 .. end], '\\');
            const tail = "\" // tail \"\nnext";
            @memcpy(buf[end..][0..tail.len], tail);
            const tok = try l.lexSimdInto(buf[0 .. end + tail.len], &out);
            try t.expectEqual(end + 1 + 10 * (len % 2), tok[0].end());
        }
    }
}
const sample =
    \\fn parse<'a>(s: &'a str) -> usize {
    \\    let q = '"'; let tick = '\''; let slash = '\\';
    \\    let a = "a\\\" // still here"; // " /* ' //
    \\    /* " /* nested */ // */ let b = r#" " // /* "#;
    \\    let c = r##" "# // "
    \\    /* raw */ "##; let d = r"//";
    \\    if s.len() > 0x10 { 123_456 } else { 0 }
    \\}
    \\
;
fn parity(src: []const u8) !u64 {
    const ref = try l.lexScalar(a, src);
    defer a.free(ref);
    const start = now();
    const actual = try l.lexSimd(a, src);
    const elapsed = now() - start;
    defer a.free(actual);
    try t.expectEqualSlices(l.Token, ref, actual);
    return elapsed;
}
test "Rust delimiters crossing all lanes" {
    var buf: [sample.len + 64]u8 = @splat(' ');
    for (0..64) |i| {
        @memcpy(buf[i..][0..sample.len], sample);
        _ = try parity(buf[0 .. i + sample.len]);
        buf[i] = ' ';
    }
    for ([_][]const u8{ "/* unterminated", "r###\"a\"##", "\"abc\\", "// \"", "'a: loop {}", "'λ' '\\x41' '\\u{1234}'", "arr#\"x\"# r#match", "a/**/b", "\"\\\"\"\"//\"" }) |src| _ = try parity(src);
}
fn report(label: []const u8, bytes: usize, ns: u64) void {
    print("{s} {d} bytes {d:.6} GB/s {d:.6} ms\n", .{ label, bytes, f(bytes) / f(ns), f(ns) / 1e6 });
}
test "ripgrep parity and aggregate SIMD time" {
    const io = t.io;
    const dir = std.Io.Dir.openDirAbsolute(io, "/Volumes/Projects/tmp/big-repos/ripgrep", .{ .iterate = true }) catch |err| switch (err) {
        error.FileNotFound => return error.SkipZigTest,
        else => return err,
    };
    defer dir.close(io);
    var walk = try dir.walk(a);
    defer walk.deinit();
    var bytes: usize = 0;
    var ns: u64 = 0;
    var files: usize = 0;
    while (try walk.next(io)) |entry| {
        if (entry.kind != .file or !std.mem.endsWith(u8, entry.basename, ".rs")) continue;
        const src = try entry.dir.readFileAlloc(io, entry.basename, a, .unlimited);
        defer a.free(src);
        ns += parity(src) catch |err| {
            print("failed in {s}\n", .{entry.path});
            return err;
        };
        bytes += src.len;
        files += 1;
    }
    if (files == 0) return error.SkipZigTest;
    print("{d} files ", .{files});
    report("ripgrep", bytes, ns);
}
test "parallel newline seams inside multiline raw strings and nested comments" {
    try t.expectEqual(8, @sizeOf(l.Token));
    const line = "identifier 42 ;\n";
    const body = comptime blk: {
        @setEvalBranchQuota(10000);
        var bytes: [line.len * 1024]u8 = undefined;
        for (0..1024) |i| @memcpy(bytes[i * line.len ..][0..line.len], line);
        break :blk bytes;
    };
    for ([_][]const u8{
        "let text = r##\"\n" ++ body ++ "\"# /*\n" ++ body ++ "\"##; after",
        "before /* outer /* inner\n" ++ body ++ body ++ "*/ outer */ after",
        "before \"\n" ++ body ++ body ++ "\" after",
    }) |src| {
        const expected = try l.lexScalar(a, src);
        defer a.free(expected);
        const actual = try l.lexParallel(a, src, 4);
        defer a.free(actual);
        try t.expectEqualSlices(u8, std.mem.sliceAsBytes(expected), std.mem.sliceAsBytes(actual));
    }
}
test "5 MiB Rust single and parallel" {
    const g = std.heap.c_allocator;
    const src = try g.alloc(u8, 5 * 1024 * 1024);
    defer g.free(src);
    var pos: usize = 0;
    while (pos + sample.len <= src.len) : (pos += sample.len) @memcpy(src[pos..][0..sample.len], sample);
    @memset(src[pos..], ' ');
    const one = try g.alloc(l.Token, src.len);
    defer g.free(one);
    const many = try g.alloc(l.Token, src.len);
    defer g.free(many);
    _ = try l.lexSimdInto(src, one);
    const runs = 5;
    const start = now();
    var single: []l.Token = undefined;
    for (0..runs) |_| single = try l.lexSimdInto(src, one);
    report("single", src.len, (now() - start) / runs);
    var pool: l.ParallelLexer = .{};
    try pool.init(18);
    defer pool.deinit();
    _ = try pool.lex(src, many);
    const mid = now();
    var parallel: []l.Token = undefined;
    for (0..runs) |_| parallel = try pool.lex(src, many);
    report("18 threads", src.len, (now() - mid) / runs);
    try t.expectEqualSlices(u8, std.mem.sliceAsBytes(single), std.mem.sliceAsBytes(parallel));
}

fn reject(words: []const u32) !void {
    s.verify(.capabilities, words) catch return;
    return error.UnexpectedAcceptance;
}
test "SFI rejects forbidden instructions and invalid control flow" {
    try reject(&.{});
    try reject(&.{0xd2800000});
    try reject(&.{0xd63f0320});
    for ([_]u32{
        0xd4000001, 0xd4000002, 0xd4000003, 0xd4200000, 0xd4400000,
        0xd61f0000, 0xd63f0000, 0xd65f03c0, 0xf9400000, 0xf9000000,
        0x14000002, 0x17ffffff, 0x34000040, 0x35000040, 0x54000040,
        0xffffffff,
    }) |w| try reject(&.{ w, 0xd61f0300 });
    for ([_]u32{ 18, 24, 25, 26, 27, 28, 29, 30, 31 }) |r| try reject(&.{ 0xd2800000 | r, 0xd61f0300 });
    try s.verify(.capabilities, &.{ 0x14000001, 0x34000020, 0x35000020, 0x54000020, 0xd61f0300 });
}
test "capture, reset window, clock, exit and denial" {
    if (!s.supported) return error.SkipZigTest;
    var storage: [16]u32 = undefined;
    var b = Builder{ .storage = &storage };
    try b.movz(1, 0);
    try b.movz(2, 1);
    try b.cap(.write_stdout);
    try b.movz(1, 37);
    try b.cap(.exit_code);
    try b.movz(0, 99);
    try b.exit();
    var h = try s.loadGuest(b.words());
    defer h.deinit();
    h.heap()[0] = 'Z';
    const first = try s.invoke(&h, 5, 0);
    try t.expectEqualStrings("Z", first.stdout);
    try t.expectEqual(37, first.exit_code);
    const second = try s.invoke(&h, 5, 4096);
    try t.expectEqualStrings("\x00", second.stdout);
    const denied = try s.invoke(&h, 0, 4096);
    try t.expectEqual(0, denied.stdout.len);
    try t.expectEqual(99, denied.exit_code);
    var clock = Builder{ .storage = &storage };
    try clock.cap(.clock_ns);
    try clock.exit();
    var c = try s.loadGuest(clock.words());
    defer c.deinit();
    try t.expectEqual(std.math.maxInt(u64), (try s.invoke(&c, 0, 4096)).value);
    const start = (try s.invoke(&c, 2, 4096)).value;
    try t.expect(start > 0 and (try s.invoke(&c, 2, 4096)).value >= start);
}
test "10000 warm isolated invocations versus spawn and wait" {
    if (!s.supported) return error.SkipZigTest;
    var storage: [16]u32 = undefined;
    var b = Builder{ .storage = &storage };
    try b.movz(0, 0);
    try b.exit();
    try t.expectEqual(0, try s.runOnce(b.words(), 0));
    const spawn = try s.benchPosixSpawnTrue(50);
    try benchGuest(b.words(), 0, "", spawn);
    var write = Builder{ .storage = &storage };
    try write.movz(1, 0);
    try write.movz(2, 1);
    try write.cap(.write_stdout);
    try write.movz(0, 0);
    try write.exit();
    try benchGuest(write.words(), 1, "\x00", spawn);
}
fn benchGuest(words: []const u32, caps: u32, expected: []const u8, spawn: u64) !void {
    var h = try s.loadGuest(words);
    defer h.deinit();
    _ = try s.invoke(&h, caps, 4096);
    var samples: [10000]u64 = undefined;
    var sum: u64 = 0;
    for (&samples) |*ns| {
        const start = now();
        const r = try s.invoke(&h, caps, 4096);
        ns.* = now() - start;
        sum += ns.*;
        try t.expectEqual(0, r.exit_code);
        try t.expectEqualStrings(expected, r.stdout);
    }
    std.mem.sort(u64, &samples, {}, std.sort.asc(u64));
    const avg = f(sum) / samples.len;
    print("{s} ", .{if (caps == 0) "exit(0)" else "write_stdout"});
    print("invoke avg {d:.3} ns ({d:.6} us), p99 {d} ns ({d:.3} us), spawn+wait {d} ns, {d:.2}x\n", .{ avg, avg / 1000, samples[9899], f(samples[9899]) / 1000, spawn, f(spawn) / avg });
    if (caps == 0 and @import("builtin").mode == .fast) try t.expect(avg < 1000);
}

test "indexed store and load, out-of-range capture" {
    if (!s.supported) return error.SkipZigTest;
    var storage: [16]u32 = undefined;
    var b = Builder{ .storage = &storage };
    try b.storeByte(7, 42);
    try b.loadByte(0, 4);
    try b.exit();
    try t.expectEqual(42, try s.runOnce(b.words(), 0));
    var write = Builder{ .storage = &storage };
    try write.movz(1, 65535);
    try write.movz(2, 2);
    try write.cap(.write_stdout);
    try write.exit();
    try t.expectEqual(-1, try s.runOnce(write.words(), 1));
}

test "warm output ranges survive changed token counts and newline positions" {
    var pool: l.ParallelLexer = .{};
    try pool.init(4);
    defer pool.deinit();
    var out: [128]l.Token = undefined;
    var src: [128]u8 = undefined;
    for ([_]u8{ ' ', ';', 'a', '"', '/', '!' }, 0..) |c, i| {
        @memset(&src, c);
        for (0..7) |k| src[16 * k + i] = '\n';
        const expected = try l.lexScalar(a, &src);
        defer a.free(expected);
        try t.expectEqualSlices(l.Token, expected, try pool.lex(&src, &out));
    }
}
