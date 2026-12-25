//! Compare the static instructions in the two archived ARM64 text sections.
const std = @import("std");
const S = []const u8;
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
const Counts = std.StringHashMapUnmanaged(u64);
const Allocator = std.mem.Allocator;
const r = @import("run.zig");
const Dev = r.Dev;

/// Many workloads can share one program. Keep its short list of mnemonics
/// for the run, but release the disassembly as soon as it has been counted.
pub const Index = struct {
    files: std.StringHashMapUnmanaged(Counts) = .empty,

    fn load(index: *Index, d: *Dev, dir: S, name: S) !Counts {
        if (index.files.get(name)) |counts| return counts;
        const path = try d.path(&.{ dir, try d.fmt("{s}.s", .{name}) });
        const tmp = heap.page_allocator;
        const listing = try std.Io.Dir.cwd().readFileAlloc(d.io, path, tmp, .limited(256 << 20));
        defer tmp.free(listing);
        const counts = try count(d.a, listing);
        try index.files.putNoClobber(d.a, name, counts);
        return counts;
    }

    pub fn write(index: *Index, d: *Dev, dir: S, base: S, ours: S, theirs: S) !void {
        const wasm = mem.endsWith(u8, ours, ".wasm");
        assert(wasm == mem.endsWith(u8, theirs, ".wasm"));
        if (wasm) return;
        const left = try index.load(d, dir, ours);
        const right = try index.load(d, dir, theirs);
        try d.write(try d.fmt("{s}.code.tsv", .{base}), try compare(d.a, left, right));
    }
};

// otool -tvV prints an optional symbol before a word. Blood strips most
// symbols. A mnemonic here includes any alias or data directive otool chose.
fn count(a: Allocator, listing: S) !Counts {
    var lines = mem.splitScalar(u8, listing, '\n');
    _ = lines.next() orelse return error.BadListing;
    const section = lines.next() orelse return error.BadListing;
    if (!mem.eql(u8, section, "(__TEXT,__text) section")) return error.BadListing;
    var counts: Counts = .empty;
    while (lines.next()) |line| {
        if (line.len == 0) continue;
        if (line[line.len - 1] == ':' and mem.findScalar(u8, line, '\t') == null) continue;
        var fields = mem.tokenizeAny(u8, line, "\t ");
        const pc = fields.next() orelse return error.BadListing;
        if (pc.len != 16) return error.BadListing;
        for (pc) |digit| if (!std.ascii.isHex(digit)) return error.BadListing;
        const op = fields.next() orelse return error.BadListing;
        const entry = try counts.getOrPut(a, op);
        if (!entry.found_existing) {
            entry.key_ptr.* = try a.dupe(u8, op);
            entry.value_ptr.* = 0;
        }
        entry.value_ptr.* += 1;
    }
    if (counts.count() == 0) return error.BadListing;
    return counts;
}

fn less(_: void, a: S, b: S) bool {
    return mem.lessThan(u8, a, b);
}

fn row(a: Allocator, out: *ArrayList(u8), op: S, left: u64, right: u64) !void {
    const excess = @as(i64, @intCast(left)) - @as(i64, @intCast(right));
    try out.print(a, "{s}\t{d}\t{d}\t{d}\n", .{ op, left, right, excess });
}

fn compare(a: Allocator, left: Counts, right: Counts) !S {
    var ops: ArrayList(S) = .empty;
    var total = [2]u64{ 0, 0 };
    for ([_]Counts{ left, right }, 0..) |side, i| {
        var entries = side.iterator();
        while (entries.next()) |entry| {
            const op = entry.key_ptr.*;
            if (i == 0 or !left.contains(op)) try ops.append(a, op);
            total[i] += entry.value_ptr.*;
        }
        assert(total[i] > 0);
    }
    mem.sort(S, ops.items, {}, less);
    var out: ArrayList(u8) = .empty;
    try out.appendSlice(a, "mnemonic\tBlaze\tBlood\texcess\n");
    try row(a, &out, "total", total[0], total[1]);
    for (ops.items) |op| try row(a, &out, op, left.get(op) orelse 0, right.get(op) orelse 0);
    return out.items;
}

test "compare ARM64 listings without counting symbols or discarding a one-sided instruction" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ours = try count(a, "ours:\n(__TEXT,__text) section\n_first:\n0000000100000000\tadd\tx9, x9, #1\n" ++
        "_second:\n0000000100000004\tadd\tx9, x9, #2\n0000000100000008\tret\n");
    const theirs = try count(
        a,
        "stripped:\n(__TEXT,__text) section\n0000000100000000\tb.eq\t0x1234\n0000000100000004\tret\n",
    );
    try testing.expectEqualStrings("mnemonic\tBlaze\tBlood\texcess\n" ++
        "total\t3\t2\t1\nadd\t2\t0\t2\nb.eq\t0\t1\t-1\nret\t1\t1\t0\n", try compare(a, ours, theirs));
    try testing.expectError(error.BadListing, count(a, "empty:\n(__TEXT,__text) section\n"));
    try testing.expectError(
        error.BadListing,
        count(a, "other:\n(__TEXT,__data) section\n0000000100000000\tret\n"),
    );
    try testing.expectError(
        error.BadListing,
        count(a, "bad:\n(__TEXT,__text) section\n0000000100000000\tret\nbroken\n"),
    );
}
