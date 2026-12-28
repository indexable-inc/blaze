//! The parts of a value that a move can take on their own.
const std = @import("std");
const g = @import("graph.zig");
const ty = @import("../types/ty.zig");

/// One step below a part, named the same way however a place writes it.
pub const Key = extern struct {
    parent: u32,
    index: u32,
    kind: enum(u32) { field, variant, box, element },

    /// Nothing moves out through a reference, a raw pointer or a computed
    /// index, so such a step has no key. `t` is the type before the step.
    pub fn of(ts: ty.Types, t: ty.Ty, parent: u32, step: g.Projection) ?Key {
        return switch (step) {
            .field => |f| .{ .parent = parent, .index = f.index, .kind = .field },
            .downcast => |v| .{ .parent = parent, .index = v, .kind = .variant },
            .deref => if (ts.tag(t) == .adt) .{ .parent = parent, .index = 0, .kind = .box } else null,
            .constant_index => |c| if (count(ts, t)) |n|
                .{ .parent = parent, .index = if (c.from_end) n - c.offset else c.offset, .kind = .element }
            else
                null,
            // A run of elements is several parts: see `Run`.
            .index, .subslice => null,
        };
    }
};

/// The elements that a place ending in a run of them, as `y` in `[x, y @ ..]`, has in an array of known length. Each
/// is a part of its own, so a run that moves takes them all. No place goes on after a run.
pub const Run = struct {
    from: u32,
    to: u32,

    /// More elements than this do not move as one run: each can need a flag for its drop.
    pub const max = 512;

    /// Only a valid subslice of an array of known length has element paths.
    pub fn of(ts: ty.Types, t: ty.Ty, step: g.Projection) ?Run {
        if (step != .subslice) return null;
        return bounds(count(ts, t) orelse return null, step.subslice);
    }

    fn bounds(n: u32, sub: @FieldType(g.Projection, "subslice")) ?Run {
        if (sub.to > n) return null;
        const to = if (sub.from_end) n - sub.to else sub.to;
        if (sub.from > to) return null;
        return .{ .from = sub.from, .to = to };
    }

    pub fn has(run: Run, index: u32) bool {
        return run.from <= index and index < run.to;
    }

    pub fn key(parent: u32, index: usize) Key {
        return .{ .parent = parent, .index = @intCast(index), .kind = .element };
    }
};

/// The length of an array whose length is known and fits an index.
pub fn count(ts: ty.Types, t: ty.Ty) ?u32 {
    const k = ts.get(t);
    if (k != .array) return null;
    const n = ts.get(k.array.len);
    if (n != .ct_int or n.ct_int.w1 | n.ct_int.w2 | n.ct_int.w3 != 0) return null;
    return n.ct_int.w0;
}

/// The step to one element of an array of known length.
pub fn element(ts: ty.Types, t: ty.Ty, index: usize) g.Projection {
    return .{ .constant_index = .{ .offset = @intCast(index), .min_len = count(ts, t).?, .from_end = false } };
}

/// The type of a run of elements: a shorter array, or the slice's own type.
pub fn part(ts: ty.Types, t: ty.Ty, sub: @FieldType(g.Projection, "subslice")) !ty.Ty {
    const k = ts.get(t);
    if (k == .slice) return t;
    if (k != .array) return error.InvalidSubslice;
    const n = count(ts, t) orelse return error.GapSymbolicArrayPart;
    const run = Run.bounds(n, sub) orelse return error.InvalidSubslice;
    var len = ts.get(k.array.len).ct_int;
    len.w0 = run.to - run.from;
    return ts.make(.{ .array = .{ .elem = k.array.elem, .len = try ts.make(.{ .ct_int = len }) } });
}

test "rust.flow a run of an array checks both ends before subtracting" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const ts: ty.Types = .{ .global = try arena.allocator().create(ty.Global) };
    try ts.global.init(arena.allocator());
    const array = try ts.make(.{ .array = .{ .elem = .bool, .len = try g.integerTerm(ts, .usize, 2) } });
    for ([_]g.Projection{
        .{ .subslice = .{ .from = 0, .to = 3, .from_end = true } },
        .{ .subslice = .{ .from = 2, .to = 1, .from_end = true } },
        .{ .subslice = .{ .from = 0, .to = 3, .from_end = false } },
        .{ .subslice = .{ .from = 2, .to = 1, .from_end = false } },
    }) |step| {
        try std.testing.expect(Run.of(ts, array, step) == null);
        try std.testing.expectError(error.InvalidSubslice, g.stepType(ts, array, step));
    }
}
