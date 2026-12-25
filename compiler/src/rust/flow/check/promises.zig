//! Which lifetimes of the caller outlive which: by a promise of the signature, or for a projection because all that
//! its arguments hold does.
//!
//! Row `i` holds what outlives lifetime `i`. It is the least set with the promises about `i` in which every projection
//! is whose parts hold in the row. A projection comes in only after what its parts asked for, so whatever is in a row
//! has a proof that ends at promises. Two projections that hold each other therefore do not come in: each would be
//! right only if the other was, and nothing says that either is. A search that meets a question again below itself
//! must answer no for the same reason, and must not keep that no, which holds only while the question is open. The
//! rows need no such rule, because a question here is never open.
const std = @import("std");
const A = std.mem.Allocator;

/// Holds in a row that has all of `all`, or one of `any`.
pub const Part = struct {
    all: []const u64,
    any: []const u64 = &.{},
    /// `all` has something that outlives nothing, such as a loan.
    never: bool = false,

    fn holds(p: Part, row: []const u64) bool {
        for (p.any, 0..) |word, i| if (word & row[i] != 0) return true;
        if (p.never) return false;
        for (p.all, 0..) |word, i| if (word & ~row[i] != 0) return false;
        return true;
    }
};
pub const Projection = struct { of: usize, parts: []const Part };

pub const Rows = struct {
    a: A,
    /// Words of a row.
    span: usize = 0,
    words: []u64 = &.{},
    closed: []bool = &.{},
    projections: []const Projection = &.{},
    /// The projections with a part that asks for each lifetime.
    readers: []const []const u32 = &.{},
    work: std.ArrayList(u32) = .empty,
    /// How often a projection was looked at: for each row at most once, and once for each lifetime that a part asks
    /// for.
    steps: usize = 0,

    /// Rows for `n` lifetimes and, in the last one, `'static`.
    pub fn init(a: A, n: usize) !Rows {
        const span = (n + 63) / 64;
        const r: Rows = .{
            .a = a,
            .span = span,
            .words = try a.alloc(u64, (n + 1) * span),
            .closed = try a.alloc(bool, n + 1),
        };
        @memset(r.words, 0);
        @memset(r.closed, false);
        return r;
    }

    pub fn row(r: *const Rows, i: usize) []u64 {
        return r.words[i * r.span ..][0..r.span];
    }

    /// After all promises, and before the first `outlives` about a projection.
    pub fn hold(r: *Rows, projections: []const Projection) !void {
        r.projections = projections;
        const lists = try r.a.alloc(std.ArrayList(u32), 64 * r.span);
        @memset(lists, .empty);
        for (projections, 0..) |p, at| {
            for (p.parts) |part| {
                for ([_][]const u64{ part.all, part.any }) |set| {
                    var it: Iterator = .{ .words = set };
                    while (it.next()) |k| {
                        if (lists[k].getLastOrNull() != @as(u32, @intCast(at))) try lists[k].append(r.a, @intCast(at));
                    }
                }
            }
        }
        const readers = try r.a.alloc([]const u32, lists.len);
        for (lists, readers) |list, *out| out.* = list.items;
        r.readers = readers;
    }

    pub fn known(r: *const Rows, j: usize, i: usize) bool {
        return r.row(i)[j / 64] >> @truncate(j) & 1 != 0;
    }

    /// Whether `j` outlives `i`.
    pub fn outlives(r: *Rows, j: usize, i: usize) !bool {
        if (!r.closed[i]) try r.close(i);
        return r.known(j, i);
    }

    fn close(r: *Rows, i: usize) !void {
        const own = r.row(i);
        r.work.clearRetainingCapacity();
        for (0..r.projections.len) |at| try r.work.append(r.a, @intCast(at));
        while (r.work.pop()) |at| {
            const p = r.projections[at];
            if (r.known(p.of, i)) continue;
            r.steps += 1;
            for (p.parts) |part| {
                if (!part.holds(own)) break;
            } else {
                own[p.of / 64] |= @as(u64, 1) << @truncate(p.of);
                try r.work.appendSlice(r.a, r.readers[p.of]);
            }
        }
        r.closed[i] = true;
    }
};
pub const Iterator = struct {
    words: []const u64,
    at: usize = 0,

    pub fn next(it: *Iterator) ?usize {
        while (it.at < 64 * it.words.len) {
            const word = it.words[it.at / 64] >> @truncate(it.at);
            if (word == 0) {
                it.at = (it.at / 64 + 1) * 64;
                continue;
            }
            const found = it.at + @ctz(word);
            it.at = found + 1;
            return found;
        }
        return null;
    }
};

const t = std.testing;

fn bits(a: A, n: usize, members: []const usize) ![]u64 {
    const out = try a.alloc(u64, (n + 63) / 64);
    @memset(out, 0);
    for (members) |m| out[m / 64] |= @as(u64, 1) << @intCast(m % 64);
    return out;
}

test "rust.flow projections that hold each other prove nothing for each other" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // 0 is a lifetime that may outlive 4; 1 and 2 are projections that hold each other, and 3 holds 0.
    for ([_]bool{ false, true }) |promised| {
        var r: Rows = try .init(a, 5);
        for (0..5) |i| r.row(i)[0] |= @as(u64, 1) << @intCast(i);
        if (promised) r.row(4)[0] |= 1;
        try r.hold(&.{
            .{ .of = 1, .parts = &.{.{ .all = try bits(a, 5, &.{2}) }} },
            .{ .of = 2, .parts = &.{.{ .all = try bits(a, 5, &.{1}) }} },
            .{ .of = 3, .parts = &.{.{ .all = try bits(a, 5, &.{0}) }} },
        });
        for ([_]bool{ promised, false, false, promised, true }, 0..) |want, j| {
            try t.expectEqual(want, try r.outlives(j, 4));
        }
        // Each holds itself, and so outlives what the other is known to.
        try t.expect(try r.outlives(1, 2) and try r.outlives(2, 1));
    }
}

test "rust.flow a lifetime that some part cannot give keeps its projection out" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const one = try bits(a, 4, &.{0});
    const two = try bits(a, 4, &.{ 0, 1 });
    for ([_]struct { []const Part, bool }{
        .{ &.{.{ .all = one }}, true },
        .{ &.{.{ .all = two }}, false },
        .{ &.{.{ .all = two, .any = one }}, true },
        .{ &.{ .{ .all = one }, .{ .all = two } }, false },
        .{ &.{.{ .all = one, .never = true }}, false },
        .{ &.{.{ .all = one, .any = one, .never = true }}, true },
        .{ &.{}, true },
    }) |case| {
        var r: Rows = try .init(a, 4);
        r.row(3)[0] = 0b1001;
        try r.hold(&.{.{ .of = 2, .parts = case[0] }});
        try t.expectEqual(case[1], try r.outlives(2, 3));
    }
}

test "rust.flow each pair of lifetimes is looked at a few times, whether the proof holds or not" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Each projection of a layer holds both of the next one: 2^layers ways lead down.
    for ([_]usize{ 8, 32, 128 }) |layers| {
        for ([_]bool{ false, true }) |promised| {
            const n = 2 * layers + 2;
            var r: Rows = try .init(a, n);
            for (0..n) |i| r.row(i)[i / 64] |= @as(u64, 1) << @intCast(i % 64);
            if (promised) r.row(n - 1)[(n - 2) / 64] |= @as(u64, 1) << @intCast((n - 2) % 64);
            const list = try a.alloc(Projection, 2 * layers);
            for (list, 0..) |*p, i| {
                const below = 2 * (i / 2 + 1);
                const parts = try a.alloc(Part, 2);
                for (parts, 0..) |*part, k| part.* = .{ .all = try bits(a, n, &.{@min(below + k, n - 2)}) };
                p.* = .{ .of = i, .parts = parts };
            }
            try r.hold(list);
            try t.expectEqual(promised, try r.outlives(0, n - 1));
            // Once each, and at most once more for each of the two that it holds.
            try t.expect(r.steps <= 3 * list.len);
            // Another question about the same lifetime costs nothing.
            const before = r.steps;
            for (0..n - 2) |j| try t.expectEqual(promised, try r.outlives(j, n - 1));
            try t.expectEqual(before, r.steps);
        }
    }
}
