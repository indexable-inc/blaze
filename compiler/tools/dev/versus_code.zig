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
        var edges: Backedges = .{};
        defer edges.deinit();
        const counts = try count(d.a, listing, &edges);
        const file = try d.path(&.{ dir, try d.fmt("{s}.backedges.tsv", .{name}) });
        try d.write(file, edges.rows.items);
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

// Keep prefix totals so nested branches cost one subtraction per range.
// The listing limit of 256 MiB bounds the line numbers and all three totals.
const Backedges = struct {
    const tmp = heap.page_allocator;
    const Prefix = struct { line: u32 = 0, branches: u32 = 0, calls: u32 = 0, sp_refs: u32 = 0 };
    const columns = "target_pc\tbranch_pc\tfirst_line\tlast_line\twords\tbranches\tcalls\tsp_refs\tbranch\n";

    base: u64 = 0,
    total: Prefix = .{},
    before: ArrayList(Prefix) = .empty,
    rows: ArrayList(u8) = .empty,

    fn deinit(edges: *Backedges) void {
        edges.before.deinit(tmp);
        edges.rows.deinit(tmp);
    }

    fn visit(edges: *Backedges, line: u32, pc: u64, op: S, operands: S) !void {
        // Do not invent a loop across a gap in the instruction addresses.
        if (edges.before.items.len == 0 or pc < edges.base or pc - edges.base != 4 * edges.before.items.len) {
            edges.before.clearRetainingCapacity();
            edges.base = pc;
        }
        edges.total.line = line;
        try edges.before.append(tmp, edges.total);
        const args = mem.sliceTo(operands, ';');
        if (r.has(args, "[sp")) edges.total.sp_refs += 1;
        if (r.eql(op, "bl") or r.eql(op, "blr")) edges.total.calls += 1;
        if (!directBranch(op)) return;
        edges.total.branches += 1;
        const last = if (mem.cutScalarLast(u8, args, ',')) |parts| parts[1] else args;
        const address = mem.trim(u8, last, " \t");
        if (!r.starts(address, "0x")) return;
        const target = std.fmt.parseInt(u64, address[2..], 16) catch return;
        if (target < edges.base or target > pc or (target - edges.base) % 4 != 0) return;
        const first: usize = @intCast((target - edges.base) / 4);
        assert(first < edges.before.items.len);
        const start = edges.before.items[first];
        assert(start.line <= line);
        try edges.rows.print(tmp, "{x:0>16}\t{x:0>16}\t{d}\t{d}\t{d}\t{d}\t{d}\t{d}\t{s}\n", .{
            target,
            pc,
            start.line,
            line,
            edges.before.items.len - first,
            edges.total.branches - start.branches,
            edges.total.calls - start.calls,
            edges.total.sp_refs - start.sp_refs,
            op,
        });
    }

    fn directBranch(op: S) bool {
        return r.eql(op, "b") or r.starts(op, "b.") or r.eql(op, "cbz") or r.eql(op, "cbnz") or
            r.eql(op, "tbz") or r.eql(op, "tbnz");
    }
};

// otool -tvV prints an optional symbol before a word. Blood strips most
// symbols. A mnemonic here includes any alias or data directive otool chose.
fn count(a: Allocator, listing: S, edges: *Backedges) !Counts {
    var lines = mem.splitScalar(u8, listing, '\n');
    _ = lines.next() orelse return error.BadListing;
    const section = lines.next() orelse return error.BadListing;
    if (!mem.eql(u8, section, "(__TEXT,__text) section")) return error.BadListing;
    try edges.rows.appendSlice(Backedges.tmp, Backedges.columns);
    var counts: Counts = .empty;
    var number: u32 = 2;
    while (lines.next()) |line| {
        number += 1;
        if (line.len == 0) continue;
        if (line[line.len - 1] == ':' and mem.findScalar(u8, line, '\t') == null) continue;
        var fields = mem.tokenizeAny(u8, line, "\t ");
        const pc = fields.next() orelse return error.BadListing;
        if (pc.len != 16) return error.BadListing;
        for (pc) |digit| if (!std.ascii.isHex(digit)) return error.BadListing;
        const op = fields.next() orelse return error.BadListing;
        try edges.visit(number, std.fmt.parseInt(u64, pc, 16) catch return error.BadListing, op, fields.rest());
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
    var left: Backedges = .{};
    defer left.deinit();
    var right: Backedges = .{};
    defer right.deinit();
    const ours = try count(a, "ours:\n(__TEXT,__text) section\n_first:\n0000000100000000\tadd\tx9, x9, #1\n" ++
        "_second:\n0000000100000004\tadd\tx9, x9, #2\n0000000100000008\tret\n", &left);
    const theirs = try count(
        a,
        "stripped:\n(__TEXT,__text) section\n0000000100000000\tb.eq\t0x1234\n0000000100000004\tret\n",
        &right,
    );
    try testing.expectEqualStrings("mnemonic\tBlaze\tBlood\texcess\n" ++
        "total\t3\t2\t1\nadd\t2\t0\t2\nb.eq\t0\t1\t-1\nret\t1\t1\t0\n", try compare(a, ours, theirs));
    try testing.expectError(error.BadListing, count(a, "empty:\n(__TEXT,__text) section\n", &left));
    try testing.expectError(
        error.BadListing,
        count(a, "other:\n(__TEXT,__data) section\n0000000100000000\tret\n", &left),
    );
    try testing.expectError(
        error.BadListing,
        count(a, "bad:\n(__TEXT,__text) section\n0000000100000000\tret\nbroken\n", &left),
    );
}

test "versus indexes nested ARM64 backedges in labeled and stripped listings once per binary" {
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var env = std.process.Environ.Map.init(a);
    const dir = try tmp.dir.realPathFileAlloc(testing.io, ".", a);
    var d: Dev = .{ .a = a, .io = testing.io, .env = &env, .root = dir, .compiler = "", .home = "" };
    const header = "image:\n(__TEXT,__text) section\n";
    const ours = try d.path(&.{ dir, "ours.s" });
    try d.write(ours, header ++ "_function:\n" ++
        "0000000100000010\tldr\tx0, [sp, #0x8]\n" ++
        "0000000100000014\tbl\t0x100000010\n\n" ++
        "0000000100000018\tadd\tx9, x9, #1 ; [sp]\n" ++
        "000000010000001c\ttbnz\tx9, #1, 0x100000018 ; loop\n" ++
        "0000000100000020\tcbz\tw0, 0x100000030\n" ++
        "0000000100000024\tb.ne\t0x100000010\n");
    try d.write(try d.path(&.{ dir, "theirs.s" }), header ++
        "0000000100000010\tblr\tx0\n0000000100000014\tb\t0x100000010\n" ++
        "0000000100000018\tb\t_external\n000000010000001c\tb\t0x100000004\n" ++
        "0000000100000024\tcbnz\tx0, 0x100000010\n");
    var index: Index = .{};
    try index.write(&d, dir, try d.path(&.{ dir, "first" }), "ours", "theirs");
    const columns = "target_pc\tbranch_pc\tfirst_line\tlast_line\twords\tbranches\tcalls\tsp_refs\tbranch\n";
    const file = try d.path(&.{ dir, "ours.backedges.tsv" });
    const expected = columns ++ "0000000100000018\t000000010000001c\t7\t8\t2\t1\t0\t0\ttbnz\n" ++
        "0000000100000010\t0000000100000024\t4\t10\t6\t3\t1\t1\tb.ne\n";
    try testing.expectEqualStrings(expected, try d.read(file));
    try testing.expectEqualStrings(
        columns ++ "0000000100000010\t0000000100000014\t3\t4\t2\t1\t1\t0\tb\n",
        try d.read(try d.path(&.{ dir, "theirs.backedges.tsv" })),
    );
    try d.write(ours, "the two workloads share one binary");
    try index.write(&d, dir, try d.path(&.{ dir, "second" }), "ours", "theirs");
    try testing.expectEqualStrings(expected, try d.read(file));
}
