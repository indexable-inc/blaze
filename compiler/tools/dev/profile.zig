//! Convert macOS sample(1) call graphs without attaching to a process.
const std = @import("std");
const r = @import("run.zig");
const S = []const u8;
const A = std.mem.Allocator;

pub const usage =
    \\dev profile MAP REPORT COUNTS   import a saved macOS sample report for a native speed build
    \\  blaze build --opt speed --profile-map MAP
    \\  Capture an already running sandboxed build with sample PID 10 -file REPORT.
    \\  dev profile MAP REPORT COUNTS
    \\  blaze build --opt speed --profile COUNTS
    \\  Use new paths. Counts include callers and recursive frames. Zero means unseen in this run.
    \\
;

pub fn run(d: *r.Dev, args: []const S) !r.Exit {
    if (args.len != 3) return error.Usage;
    const dir = std.Io.Dir.cwd();
    const map = try dir.readFileAlloc(d.io, args[0], d.a, .limited(64 << 20));
    const report = try dir.readFileAlloc(d.io, args[1], d.a, .limited(256 << 20));
    const counts = try convert(d.a, map, report);
    try dir.writeFile(d.io, .{ .sub_path = args[2], .data = counts, .flags = .{ .exclusive = true } });
    try d.say("blaze build --opt speed --profile {s}\n", .{args[2]});
    return .ok;
}

fn imageBase(images: S, uuid: S) !u64 {
    if (uuid.len != 32) return error.InvalidMap;
    var lines = r.lines(images);
    while (lines.next()) |line| {
        const id = r.between(line, "<", ">") orelse continue;
        var at: usize = 0;
        for (id) |c| {
            if (c == '-') continue;
            if (at == uuid.len or std.ascii.toLower(c) != uuid[at]) break;
            at += 1;
        } else {
            if (at != uuid.len) continue;
            var fields = std.mem.tokenizeAny(u8, line, " \t");
            const start = fields.next() orelse return error.InvalidImage;
            if (!r.starts(start, "0x")) return error.InvalidImage;
            return std.fmt.parseInt(u64, start[2..], 16);
        }
    }
    return error.ProfileImageMismatch;
}

fn compare(pc: u64, start: u64) std.math.Order {
    return std.math.order(pc, start);
}

fn accumulate(graph: S, base: u64, starts: []const u64, end: u64, counts: []u64) !void {
    var lines = r.lines(graph);
    var seen = false;
    while (lines.next()) |line| {
        if (r.starts(line, "Total number in stack") or r.starts(line, "Sort by top of stack")) break;
        const marker = std.mem.findLast(u8, line, "[0x") orelse continue;
        // sample collapses multiple PCs of one frame. The count is for the
        // entire row, including PCs elided with an ellipsis.
        const addresses = line[marker + 3 ..];
        const stop = std.mem.findAny(u8, addresses, ",]") orelse return error.InvalidFrame;
        const address = try std.fmt.parseInt(u64, addresses[0..stop], 16);
        if (address < base) continue;
        const pc = address - base;
        if (pc >= end or pc < starts[0]) continue;
        const rest = std.mem.trimStart(u8, line, " \t+!:|");
        const space = std.mem.findAny(u8, rest, " \t") orelse return error.InvalidFrame;
        const hits = try std.fmt.parseInt(u64, rest[0..space], 10);
        const index = std.sort.upperBound(u64, starts, pc, compare) - 1;
        counts[index] = try std.math.add(u64, counts[index], hits);
        seen = seen or hits != 0;
    }
    if (!seen) return error.NoProgramSamples;
}

fn convert(a: A, map: S, report: S) !S {
    var rows = r.lines(map);
    var info = std.mem.tokenizeScalar(u8, rows.first(), ' ');
    if (!r.eql(info.next() orelse "", "blaze-macho-v1")) return error.ExpectedMachMap;
    const uuid = info.next() orelse return error.InvalidMap;
    const end = try std.fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16);
    const header = rows.next() orelse return error.InvalidMap;
    if (!r.starts(header, "blaze-samples-v1 ")) return error.InvalidMap;
    const n = std.mem.countScalar(u8, rows.rest(), '\n') + 1;
    if (n > map.len / 4) return error.InvalidMap;
    const starts = try a.alloc(u64, n);
    for (starts, 0..) |*start, i| {
        start.* = try std.fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16);
        if (start.* >= end or (i != 0 and start.* <= starts[i - 1])) return error.InvalidMap;
    }
    if (info.next() != null) return error.InvalidMap;

    const images = std.mem.find(u8, report, "\nBinary Images:") orelse return error.MissingBinaryImages;
    const base = try imageBase(report[images..], uuid);
    const graph = r.between(report, "Call graph:\n", "\nBinary Images:") orelse return error.MissingCallGraph;
    const counts = try a.alloc(u64, n);
    @memset(counts, 0);
    try accumulate(graph, base, starts, end, counts);

    var out: std.Io.Writer.Allocating = .init(a);
    try out.writer.print("{s}\n", .{header});
    for (counts) |count| {
        const row = rows.next() orelse return error.InvalidMap;
        if (!r.starts(row, "-\t")) return error.InvalidMap;
        try out.writer.print("{d}{s}\n", .{ count, row[1..] });
        if (out.written().len > 64 << 20) return error.ProfileTooLarge;
    }
    return out.written();
}

test "native samples count slid call graph frames once and reject stale reports" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const map = "blaze-macho-v1 abababababababababababababababab 4030 4000 4010 4020\nblaze-samples-v1 arm 1\n-\tf\n-\tg\n-\th\n";
    const images = "\nBinary Images:\n  0x100000 - 0x110000 +app (0) <ABABABAB-ABAB-ABAB-ABAB-ABABABABABAB> /app\n";
    const report = "Call graph:\n    7 Thread_42\n    + 7 ??? (in app)  [0x104000]\n    + ! 4 g  (in app) + 0,4,...  [0x104010,0x104014,...]\n    + : 3 f  (in app) + 8  [0x104008]\n    + | 1 start [0x104030]\nTotal number in stack:\n  4 g [0x104010]" ++ images;
    try t.expectEqualStrings("blaze-samples-v1 arm 1\n10\tf\n4\tg\n0\th\n", try convert(a, map, report));
    try t.expectError(error.ProfileImageMismatch, convert(a, map, "Call graph:\nBinary Images:\n"));
    try t.expectError(error.NoProgramSamples, convert(a, map, "Call graph:\n  1 other [0x1]" ++ images));
    try t.expectError(error.Overflow, convert(a, map, "Call graph:\n  18446744073709551615 f [0x104000]\n  1 f [0x104000]" ++ images));
}
