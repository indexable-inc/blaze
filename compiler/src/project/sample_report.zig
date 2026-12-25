//! Match a macOS sample report to an installed image by UUID and text range.
const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt;
const mem = std.mem;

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

fn compare(pc: u64, start: u64) std.math.Order {
    return std.math.order(pc, start);
}

fn accumulate(graph: S, base: u64, starts: []const u64, end: u64, counts: []u64) !void {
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
        if (pc >= end or pc < starts[0]) continue;
        const rest = mem.trimStart(u8, line, " \t+!:|");
        const space = mem.findAny(u8, rest, " \t") orelse return error.InvalidFrame;
        const hits = try fmt.parseInt(u64, rest[0..space], 10);
        // Only the last function at a shared offset owns instructions.
        const index = std.sort.upperBound(u64, starts, pc, compare) - 1;
        counts[index] = try std.math.add(u64, counts[index], hits);
        seen = seen or hits != 0;
    }
    if (!seen) return error.NoProgramSamples;
}

pub fn convert(a: A, map: S, report: S) !S {
    var rows = rowsOf(map);
    var info = mem.tokenizeScalar(u8, rows.first(), ' ');
    if (!mem.eql(u8, info.next() orelse "", "blaze-macho-v1")) return error.ExpectedMachMap;
    const uuid = info.next() orelse return error.InvalidMap;
    const end = try fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16);
    const header = rows.next() orelse return error.InvalidMap;
    if (!mem.startsWith(u8, header, "blaze-samples-v1 ")) return error.InvalidMap;
    const n = mem.countScalar(u8, rows.rest(), '\n') + 1;
    if (n > map.len / 4) return error.InvalidMap;
    const starts = try a.alloc(u64, n);
    for (starts, 0..) |*start, i| {
        start.* = try fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16);
        // The linker retains a slot for every function. Empty bodies share
        // the next start, or the exclusive end when they come last.
        if (start.* > end or (i != 0 and start.* < starts[i - 1])) return error.InvalidMap;
    }
    if (starts[0] == end or info.next() != null) return error.InvalidMap;

    const images = mem.find(u8, report, "\nBinary Images:") orelse return error.MissingBinaryImages;
    const base = try imageBase(report[images..], uuid);
    const graph = between(report, "Call graph:\n", "\nBinary Images:") orelse return error.MissingCallGraph;
    const counts = try a.alloc(u64, n);
    @memset(counts, 0);
    try accumulate(graph, base, starts, end, counts);

    var out: std.Io.Writer.Allocating = .init(a);
    try out.writer.print("{s}\n", .{header});
    for (counts, 0..) |count, i| {
        const row = rows.next() orelse return error.InvalidMap;
        if (!mem.startsWith(u8, row, "-\t")) return error.InvalidMap;
        // A body with no instructions cannot be sampled. Leave its count
        // unknown so applying the profile does not mark it cold.
        const limit = if (i + 1 < n) starts[i + 1] else end;
        if (starts[i] == limit) {
            try out.writer.print("{s}\n", .{row});
        } else {
            try out.writer.print("{d}{s}\n", .{ count, row[1..] });
        }
        if (out.written().len > 64 << 20) return error.ProfileTooLarge;
    }
    return out.written();
}
