//! What a written type leaves out and an alias names twice: `type Two<T> = (T, T)` makes the lifetimes of
//! `Two<_>` and of `Two<&u8>` equal in both places. Such a lifetime is `re_bound` of a binder around the one
//! of the item's own lifetimes, so that the borrow checker gives each number one region.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const Table = @import("infer.zig").Table;
const T = ty.Term;

/// The arguments of an alias, with a variable for each lifetime left out in them.
pub fn named(table: *Table, args: T) !T {
    const Walk = struct {
        table: *Table,

        pub fn visit(w: @This(), t: T) anyerror!T {
            if (t == T.re_erased) return w.table.fresh(.region, .general);
            if (!w.table.ts.flags(t).has_hidden) return t;
            return fold.mapChildren(w.table.ts, t, w);
        }
    };
    return (Walk{ .table = table }).visit(args);
}

/// Whether a variable stands in `t` twice.
pub fn repeats(table: *Table, t: T) !bool {
    var walk: struct {
        table: *Table,
        seen: IdMap(T, void) = .empty,
        found: bool = false,

        pub fn visit(w: *@This(), v: T) anyerror!T {
            if (w.found or !w.table.ts.flags(v).has_infer) return v;
            if (w.table.ts.tag(v) == .infer) {
                w.found = (try w.seen.getOrPut(w.table.a, v)).found_existing;
                return v;
            }
            return fold.mapChildren(w.table.ts, v, w);
        }
    } = .{ .table = table };
    defer walk.seen.deinit(table.a);
    _ = try walk.visit(t);
    return walk.found;
}

/// `t` with its variables solved, and a number for each lifetime that they hide. One variable hides the same ones
/// wherever it stands in one type.
pub fn solved(table: *Table, t: T) !T {
    if (!table.ts.flags(t).has_infer) return t;
    var walk: Solved = .{ .table = table };
    defer walk.known.deinit(table.a);
    if (table.ts.tag(t) != .list) return walk.visit(t);
    const out = try table.a.dupe(ty.Arg, table.ts.items(t));
    defer table.a.free(out);
    for (out) |*arg| {
        walk.known.clearRetainingCapacity();
        arg.* = .of(arg.sort, try walk.visit(arg.term()));
    }
    return table.ts.list(out);
}

const Solved = struct {
    table: *Table,
    next: u32 = 0,
    depth: u32 = 0,
    /// Each variable's value outside of all binders.
    known: IdMap(T, T) = .empty,

    pub fn visit(w: *Solved, t: T) anyerror!T {
        const ts = w.table.ts;
        if (!ts.flags(t).has_infer) return t;
        if (w.depth == 128) return error.FoldOverflow;
        const kind = ts.tag(t);
        switch (kind) {
            .infer, .re_infer => {
                const slot = try w.known.getOrPut(w.table.a, t);
                if (!slot.found_existing) {
                    slot.value_ptr.* = if (kind == .re_infer)
                        try w.hole()
                    else
                        try (Hidden{ .w = w }).visit(try w.table.resolve(t));
                }
                return fold.shift(ts, slot.value_ptr.*, w.depth);
            },
            .ct_infer => return w.table.resolve(t),
            else => {},
        }
        const enters: u32 = @intFromBool(ty.Types.binds(kind));
        w.depth += enters;
        defer w.depth -= enters;
        return fold.mapChildren(ts, t, w);
    }

    fn hole(w: *Solved) !T {
        defer w.next += 1;
        return w.table.ts.make(.{ .re_bound = .{ .depth = 1, .index = w.next } });
    }
};

const Hidden = struct {
    w: *Solved,
    depth: u32 = 0,

    pub fn visit(h: *const Hidden, t: T) anyerror!T {
        const ts = h.w.table.ts;
        if (t == T.re_erased) return fold.shift(ts, try h.w.hole(), h.depth);
        if (!ts.flags(t).has_hidden) return t;
        if (h.depth == 128) return error.FoldOverflow;
        const inner: Hidden = .{ .w = h.w, .depth = h.depth + @intFromBool(ty.Types.binds(ts.tag(t))) };
        return fold.mapChildren(ts, t, &inner);
    }
};

/// How many numbers the binder around all of `t` has.
pub fn count(ts: ty.Types, t: T) !u32 {
    var walk: struct {
        ts: ty.Types,
        depth: u32 = 0,
        most: u32 = 0,

        pub fn visit(w: *@This(), v: T) anyerror!T {
            if (w.ts.flags(v).outer <= w.depth) return v;
            if (w.depth == 128) return error.FoldOverflow;
            const kind = w.ts.tag(v);
            if (kind == .re_bound) {
                w.most = @max(w.most, w.ts.field(v, .re_bound, .index) + 1);
                return v;
            }
            const enters: u32 = @intFromBool(ty.Types.binds(kind));
            w.depth += enters;
            defer w.depth -= enters;
            return fold.mapChildren(w.ts, v, w);
        }
    } = .{ .ts = ts };
    _ = try walk.visit(t);
    return walk.most;
}
