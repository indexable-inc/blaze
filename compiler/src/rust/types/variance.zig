//! Which way the parameters of a nominal type may be stretched, from its
//! fields. Mutually recursive types share one fixed point, starting at unused.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("ty.zig");
const solve = @import("solve/root.zig");
const T = ty.Term;

/// Bit 0: a longer argument may stand in. Bit 1: a shorter one may.
pub const Way = enum(u2) {
    unused,
    co,
    contra,
    exact,

    /// Behind an exact place both ways are fixed, also for what is not used there.
    pub fn of(outer: Way, inner: Way) Way {
        if (outer == .exact) return .exact;
        return switch (inner) {
            .unused => .unused,
            .co => outer,
            .contra => outer.flip(),
            .exact => if (outer == .unused) .unused else .exact,
        };
    }

    pub fn flip(w: Way) Way {
        return switch (w) {
            .co => .contra,
            .contra => .co,
            else => w,
        };
    }

    fn join(a: Way, b: Way) Way {
        return @fromBackingInt(@backingInt(a) | @backingInt(b));
    }
};

pub const Ways = struct {
    bits: u64,
    /// Every parameter from here on counts as exact.
    pub const known = 32;

    pub fn at(w: Ways, i: usize) Way {
        return if (i < known) @fromBackingInt(@as(u2, @truncate(w.bits >> @intCast(2 * i)))) else .exact;
    }
};

pub fn of(a: std.mem.Allocator, ts: ty.Types, q: anytype, cache: *solve.Cache, def: ids.Def) !Ways {
    if (cache.variance.get(def.raw())) |bits| {
        cache.met(q, .variance, solve.Variance.at(def.raw()));
        return .{ .bits = bits };
    }
    const making: solve.Making = .start(q, cache);
    defer making.end();
    var f: Fixpoint(@TypeOf(q)) = .{ .a = a, .ts = ts, .q = q, .cache = cache };
    defer f.open.deinit(a);
    try f.open.put(a, def, 0);
    while (f.changed) {
        f.changed = false;
        var i: usize = 0;
        // The walk appends the types it meets.
        while (i < f.open.count()) : (i += 1) {
            f.owner = i;
            const info = try q.adt(f.open.keys()[i]);
            if (info.flags.phantom_data) {
                f.mark(0, .co);
                continue;
            }
            for (info.variants) |v| for (v.fields) |field|
                try f.visit(try q.typeOf(field), if (info.flags.unsafe_cell) .exact else .co, 0);
        }
    }
    for (f.open.keys(), f.open.values()) |d, bits| {
        cache.variance.put(d.raw(), bits);
        cache.made(q, .variance, solve.Variance.at(d.raw()));
    }
    return .{ .bits = f.open.get(def).? };
}

fn Fixpoint(comptime Q: type) type {
    return struct {
        const S = @This();
        a: std.mem.Allocator,
        ts: ty.Types,
        q: Q,
        cache: *solve.Cache,
        open: std.AutoArrayHashMapUnmanaged(ids.Def, u64) = .empty,
        owner: usize = 0,
        changed: bool = true,

        fn mark(s: *S, i: u32, w: Way) void {
            if (i >= Ways.known) return;
            const slot = &s.open.values()[s.owner];
            const next = slot.* | @as(u64, @backingInt(w)) << @intCast(2 * i);
            s.changed = s.changed or next != slot.*;
            slot.* = next;
        }

        fn list(s: *S, l: ty.List, w: Way, depth: usize) !void {
            for (s.ts.items(l)) |arg| try s.visit(arg.term(), w, depth);
        }

        fn visit(s: *S, t: T, w: Way, above: usize) anyerror!void {
            const f = s.ts.flags(t);
            if (!f.has_param or w == .unused) return;
            if (above == ty.nesting_limit) return error.GapVarianceDepth;
            const depth = above + 1;
            switch (s.ts.get(t)) {
                inline .param, .re_param, .ct_param => |p| s.mark(p.index, w),
                .ref => |r| {
                    try s.visit(r.region, w, depth);
                    try s.visit(r.ty, if (r.mutability == .mut) .exact else w, depth);
                },
                .ptr => |p| try s.visit(p.ty, if (p.mutability == .mut) .exact else w, depth),
                inline .slice, .array => |x| try s.visit(x.elem, w, depth),
                .pattern => |x| try s.visit(x.ty, w, depth),
                .tuple => |x| try s.list(x.elems, w, depth),
                .adt => |x| {
                    const known = s.cache.variance.get(x.def.raw());
                    if (known != null) s.cache.met(s.q, .variance, solve.Variance.at(x.def.raw()));
                    const ways: Ways = .{ .bits = known orelse s.open.get(x.def) orelse blk: {
                        try s.open.put(s.a, x.def, 0);
                        s.changed = true;
                        break :blk 0;
                    } };
                    for (s.ts.items(x.args), 0..) |arg, i| try s.visit(arg.term(), w.of(ways.at(i)), depth);
                },
                .fn_ptr => |x| {
                    const tys = s.ts.items(s.ts.field(x.sig, .sig, .tys));
                    for (tys[0 .. tys.len - 1]) |arg| try s.visit(arg.term(), w.flip(), depth);
                    try s.visit(tys[tys.len - 1].term(), w, depth);
                },
                .dynamic => |x| {
                    try s.visit(x.region, w, depth);
                    try s.visit(x.preds, .exact, depth);
                },
                .list => try s.list(t, .exact, depth),
                inline .alias,
                .fn_def,
                .closure,
                .coroutine,
                .coroutine_closure,
                .exists_trait,
                .ct_unevaluated,
                => |x| try s.list(
                    x.args,
                    .exact,
                    depth,
                ),
                .exists_projection => |x| {
                    try s.list(x.args, .exact, depth);
                    try s.visit(x.term.term(), .exact, depth);
                },
                else => {},
            }
        }
    };
}
