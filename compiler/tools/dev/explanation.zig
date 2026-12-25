//! Count unknown obligations separately from the final values depending on them.
const std = @import("std");
const r = @import("run.zig");
const S = []const u8;
const A = std.mem.Allocator;
const V = std.json.Value;
const testing = std.testing;
const Counts = struct {
    functions: usize = 0,
    complete: usize = 0,
    values: usize = 0,
    known: usize = 0,
    reasons: std.StringArrayHashMapUnmanaged(usize) = .empty,

    fn unknown(c: *Counts, a: A, name: S) !void {
        const slot = try c.reasons.getOrPut(a, name);
        if (!slot.found_existing) {
            slot.key_ptr.* = try a.dupe(u8, name);
            slot.value_ptr.* = 0;
        }
        slot.value_ptr.* += 1;
    }
};

const Goal = enum { build, size, speed };
const Row = struct {
    version: u32,
    goal: Goal,
    equal: []const V,
    after: []const Block,
    lowering: ?V = null,
    const Block = struct { phis: []const V, instructions: []const V };
};
const Edge = struct { dst: i64, next: ?usize };
const Flow = struct {
    a: A,
    heads: std.AutoHashMapUnmanaged(i64, ?usize) = .empty,
    edges: std.ArrayList(Edge) = .empty,
    missing: std.AutoHashMapUnmanaged(i64, void) = .empty,
    work: std.ArrayList(i64) = .empty,

    fn mark(f: *Flow, id: i64) !void {
        if (!(try f.missing.getOrPut(f.a, id)).found_existing) try f.work.append(f.a, id);
    }

    fn edge(f: *Flow, x: i64, y: i64) !void {
        const h = try f.heads.getOrPut(f.a, x);
        try f.edges.append(f.a, .{ .dst = y, .next = if (h.found_existing) h.value_ptr.* else null });
        h.value_ptr.* = f.edges.items.len - 1;
    }

    fn propagate(f: *Flow) !void {
        while (f.work.pop()) |id| {
            var next = f.heads.get(id) orelse null;
            while (next) |i| {
                const e = f.edges.items[i];
                try f.mark(e.dst);
                next = e.next;
            }
        }
    }
};

fn count(a: A, tmp: A, totals: *[3]Counts, line: S) !void {
    // Module rows have no proof obligations. Classify by top-level key,
    // never by a substring of a symbol or by catching a parse failure.
    const value = try std.json.parseFromSliceLeaky(V, tmp, line, .{});
    if (value != .object) return error.InvalidRow;
    if (!value.object.contains("goal")) {
        if (value.object.get("version")) |version| {
            if (version != .integer or version.integer != 2) return error.UnsupportedVersion;
            if (value.object.contains("revision")) return;
        }
        for ([_]S{ "global", "entry", "indirect", "import" }) |key| if (value.object.contains(key)) return;
        return error.InvalidRow;
    }
    const row = try std.json.parseFromValueLeaky(Row, tmp, value, .{ .ignore_unknown_fields = true });
    if (row.version != 1 and row.version != 2) return error.UnsupportedVersion;
    const c = &totals[@backingInt(row.goal)];
    c.functions += 1;
    var flow = Flow{ .a = tmp };
    var complete = row.lowering == null;
    if (row.lowering) |why| try c.unknown(a, why.array.items[1].string);
    for (row.equal) |e| {
        const x = e.array.items;
        const why = x[2].array.items;
        if (r.eql(why[0].string, "unknown")) {
            complete = false;
            try c.unknown(a, why[1].string);
            if (x[1] == .integer) try flow.mark(x[1].integer);
        } else if (x[1] == .integer) try flow.edge(x[0].integer, x[1].integer);
    }
    c.complete += @intFromBool(complete);
    var values: std.ArrayList(i64) = .empty;
    for (row.after) |b| {
        for ([_][]const V{ b.phis, b.instructions }) |list| {
            for (list) |inst| {
                const v = inst.array.items;
                if (r.eql(v[2].string, "void")) continue;
                const id = v[0].integer;
                try values.append(tmp, id);
                for (v[3].array.items) |src| {
                    try flow.edge(if (src == .array) src.array.items[1].integer else src.integer, id);
                }
            }
        }
    }
    try flow.propagate();
    c.values += values.items.len;
    for (values.items) |id| c.known += @intFromBool(!flow.missing.contains(id));
}

pub const usage =
    \\dev explanation FILE...       count complete functions, final values and unknown steps by goal
    \\
;

pub fn run(d: *r.Dev, args: []const S) !r.Exit {
    if (args.len == 0) return error.Usage;
    var totals: [3]Counts = @splat(.{});
    var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer arena.deinit();
    for (args) |file| {
        const f = try std.Io.Dir.cwd().openFile(d.io, file, .{});
        defer f.close(d.io);
        var buf: [32768]u8 = undefined;
        var reader = f.reader(d.io, &buf);
        const input = &reader.interface;
        while (true) {
            defer _ = arena.reset(.retain_capacity);
            var line: std.Io.Writer.Allocating = .init(arena.allocator());
            _ = input.streamDelimiter(&line.writer, '\n') catch |err| switch (err) {
                error.EndOfStream => if (line.written().len == 0) break else return error.TruncatedRow,
                else => return err,
            };
            input.toss(1);
            try count(d.a, arena.allocator(), &totals, line.written());
        }
    }
    for (totals, std.enums.values(Goal)) |c, g| {
        if (c.functions == 0) continue;
        try d.say("{t} functions {d}/{d} values {d}/{d}\n", .{ g, c.complete, c.functions, c.known, c.values });
        for (c.reasons.keys(), c.reasons.values()) |k, v| try d.say("{t} {s} {d}\n", .{ g, k, v });
    }
    return .ok;
}

test "explanation follows unknowns across renumbering and dependencies" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var totals: [3]Counts = @splat(.{});
    try count(a, a, &totals, "{\"version\":2,\"revision\":\"abc\"}");
    try count(a, a, &totals, "{\"global\":0,\"name\":\"goal\"}");
    try testing.expectError(error.UnsupportedVersion, count(a, a, &totals, "{\"version\":3}"));
    try count(a, a, &totals,
        \\{"version":1,"goal":"build","equal":[[1,3,["unknown","memory"]],[3,-1,["same"]]],"after":[{"phis":[],"instructions":[[-1,"load","u64",[]],[-2,"const_u64","u64",[]],[-3,"add","u64",[-1,-2]]]}]}
    );
    try testing.expectEqual(1, totals[0].known);
    try testing.expectEqual(3, totals[0].values);
    try testing.expectEqual(0, totals[0].complete);
}
