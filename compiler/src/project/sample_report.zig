//! Match a macOS sample report to an installed image by UUID and text range.
const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt;
const mem = std.mem;
const math = std.math;

pub fn rowsOf(text: S) mem.SplitIterator(u8, .scalar) {
    return mem.splitScalar(u8, mem.trimEnd(u8, text, "\r\n"), '\n');
}

/// What stands between the first `before` and the next `after`.
pub fn between(text: S, before: S, after: S) ?S {
    const from = (mem.find(u8, text, before) orelse return null) + before.len;
    const to = mem.findPos(u8, text, from, after) orelse return null;
    return text[from..to];
}

fn imageBase(images: S, uuid: S) !u64 {
    if (uuid.len != 32) return error.InvalidMap;
    var lines = rowsOf(images);
    while (lines.next()) |line| {
        const id = between(line, "<", ">") orelse continue;
        var at: usize = 0;
        for (id) |c| {
            if (c == '-') continue;
            if (at == uuid.len or std.ascii.toLower(c) != uuid[at]) break;
            at += 1;
        } else {
            if (at != uuid.len) continue;
            var fields = mem.tokenizeAny(u8, line, " \t");
            const start = fields.next() orelse return error.InvalidImage;
            if (!mem.startsWith(u8, start, "0x")) return error.InvalidImage;
            return fmt.parseInt(u64, start[2..], 16);
        }
    }
    return error.ProfileImageMismatch;
}

fn compare(pc: u64, start: u64) math.Order {
    return math.order(pc, start);
}

const Span = struct {
    start: u64,
    end: u64,
    index: usize,

    fn lessThan(_: void, a: Span, b: Span) bool {
        if (a.start != b.start) return a.start < b.start;
        return a.index < b.index;
    }

    fn comparePc(pc: u64, span: Span) math.Order {
        return math.order(pc, span.start);
    }
};

const Lookup = union(enum) {
    monotonic: []const u64,
    spans: []const Span,

    fn find(self: Lookup, pc: u64) ?usize {
        return switch (self) {
            .monotonic => |starts| if (starts.len == 0 or pc < starts[0])
                null
            else
                // Only the last function at a shared offset owns instructions.
                std.sort.upperBound(u64, starts, pc, compare) - 1,
            .spans => |spans| blk: {
                if (spans.len == 0 or pc < spans[0].start) break :blk null;
                const slot = std.sort.upperBound(Span, spans, pc, Span.comparePc);
                if (slot == 0) break :blk null;
                const span = spans[slot - 1];
                break :blk if (pc < span.end) span.index else null;
            },
        };
    }
};

fn accumulateFrames(graph: S, base: u64, lookup: Lookup, end: u64, counts: []u64) !void {
    var lines = rowsOf(graph);
    var seen = false;
    while (lines.next()) |line| {
        if (mem.startsWith(u8, line, "Total number in stack") or mem.startsWith(u8, line, "Sort by top of stack")) {
            break;
        }
        const marker = mem.findLast(u8, line, "[0x") orelse continue;
        // sample collapses multiple PCs of one frame. The count is for the
        // entire row, including PCs elided with an ellipsis.
        const addresses = line[marker + 3 ..];
        const stop = mem.findAny(u8, addresses, ",]") orelse return error.InvalidFrame;
        const address = try fmt.parseInt(u64, addresses[0..stop], 16);
        if (address < base) continue;
        const pc = address - base;
        if (pc >= end) continue;
        const index = lookup.find(pc) orelse continue;
        const rest = mem.trimStart(u8, line, " \t+!:|");
        const space = mem.findAny(u8, rest, " \t") orelse return error.InvalidFrame;
        const hits = try fmt.parseInt(u64, rest[0..space], 10);
        counts[index] = try math.add(u64, counts[index], hits);
        seen = seen or hits != 0;
    }
    if (!seen) return error.NoProgramSamples;
}

pub fn convert(a: A, map: S, report: S) !S {
    var rows = rowsOf(map);
    var info = mem.tokenizeScalar(u8, rows.first(), ' ');
    const tag = info.next() orelse "";
    const is_v2 = mem.eql(u8, tag, "blaze-macho-v2");
    if (!is_v2 and !mem.eql(u8, tag, "blaze-macho-v1")) return error.ExpectedMachMap;
    const uuid = info.next() orelse return error.InvalidMap;
    const end = try fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16);
    const header = rows.next() orelse return error.InvalidMap;
    if (!mem.startsWith(u8, header, "blaze-samples-v1 ")) return error.InvalidMap;
    const n = mem.countScalar(u8, rows.rest(), '\n') + 1;
    if (n > map.len / 4) return error.InvalidMap;

    const images = mem.find(u8, report, "\nBinary Images:") orelse return error.MissingBinaryImages;
    const base = try imageBase(report[images..], uuid);
    const graph = between(report, "Call graph:\n", "\nBinary Images:") orelse return error.MissingCallGraph;
    const counts = try a.alloc(u64, n);
    @memset(counts, 0);
    const has_code = try a.alloc(bool, n);

    if (is_v2) {
        const spans = try a.alloc(Span, n);
        var span_count: usize = 0;
        for (0..n) |i| {
            const token = info.next() orelse return error.InvalidMap;
            const colon = mem.findScalar(u8, token, ':') orelse return error.InvalidMap;
            const start = try fmt.parseInt(u64, token[0..colon], 16);
            const len = try fmt.parseInt(u64, token[colon + 1 ..], 16);
            const span_end = math.add(u64, start, len) catch return error.InvalidMap;
            if (span_end > end) return error.InvalidMap;
            has_code[i] = len != 0;
            if (len != 0) {
                spans[span_count] = .{ .start = start, .end = span_end, .index = i };
                span_count += 1;
            }
        }
        if (span_count == 0 or info.next() != null) return error.InvalidMap;
        mem.sort(Span, spans[0..span_count], {}, Span.lessThan);
        for (1..span_count) |i| {
            if (spans[i].start < spans[i - 1].end) return error.InvalidMap;
        }
        try accumulateFrames(graph, base, .{ .spans = spans[0..span_count] }, end, counts);
    } else {
        const starts = try a.alloc(u64, n);
        for (starts, 0..) |*start, i| {
            start.* = try fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16);
            // The linker retains a slot for every function. Empty bodies share
            // the next start, or the exclusive end when they come last.
            if (start.* > end or (i != 0 and start.* < starts[i - 1])) return error.InvalidMap;
        }
        if (starts[0] == end or info.next() != null) return error.InvalidMap;
        for (0..n) |i| {
            const limit = if (i + 1 < n) starts[i + 1] else end;
            has_code[i] = starts[i] != limit;
        }
        try accumulateFrames(graph, base, .{ .monotonic = starts }, end, counts);
    }

    var out: std.Io.Writer.Allocating = .init(a);
    try out.writer.print("{s}\n", .{header});
    for (counts, has_code) |count, present| {
        const row = rows.next() orelse return error.InvalidMap;
        if (!mem.startsWith(u8, row, "-\t")) return error.InvalidMap;
        // A body with no instructions cannot be sampled. Leave its count
        // unknown so applying the profile does not mark it cold.
        if (!present) {
            try out.writer.print("{s}\n", .{row});
        } else {
            try out.writer.print("{d}{s}\n", .{ count, row[1..] });
        }
        if (out.written().len > 64 << 20) return error.ProfileTooLarge;
    }
    return out.written();
}

test "sample_report v2 maps reordered function spans and skips empty functions" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const map =
        "blaze-macho-v2 abababababababababababababababab 4050 4030:10 4000:20 4020:0 4020:10\n" ++
        "blaze-samples-v1 arm 1\n-\tcold\n-\thot_a\n-\tabsent\n-\thot_b\n";
    const report =
        \\Call graph:
        \\  6 hot_a [0x104004]
        \\  4 hot_b [0x104024]
        \\  1 cold [0x104038]
        \\Binary Images:
        \\  0x100000 - 0x110000 +app (0) <ABABABAB-ABAB-ABAB-ABAB-ABABABABABAB> /app
    ;
    try t.expectEqualStrings(
        "blaze-samples-v1 arm 1\n1\tcold\n6\thot_a\n-\tabsent\n4\thot_b\n",
        try convert(a, map, report),
    );
}
