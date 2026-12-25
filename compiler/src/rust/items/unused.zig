//! A parameter that a type never uses (E0392), and one that an alias drops (E0091).
const std = @import("std");
const query = @import("../types/query.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const variance = @import("../types/variance.zig");
const check = @import("check.zig");
const propagate = @import("coherence.zig").propagate;
const Def = @import("../ids.zig").Def;

pub fn data(q: anytype, d: Def) query.Error!void {
    const g = try q.generics(d);
    if (g.own.len == 0) return;
    const a = q.types.allocator();
    const used = try a.alloc(bool, g.count());
    defer a.free(used);
    @memset(used, false);
    const ways = variance.of(a, q.types, q, try q.memory(), d) catch |err| return propagate(q, d, err);
    for (used, 0..) |*u, i| u.* = i < variance.Ways.known and ways.at(i) != .unused;
    if (std.mem.findScalar(bool, used, false) == null) return;
    const named = try a.alloc(bool, used.len);
    defer a.free(named);
    @memset(named, false);
    var w: Mentions = .{ .ts = q.types, .used = named };
    defer w.seen.deinit(a);
    for ((try q.adt(d)).variants) |v| {
        for (v.fields) |f| {
            _ = w.visit(try q.typeOf(f)) catch |err| return propagate(q, d, err);
        }
    }
    // The variance stops before these.
    for (used, named, 0..) |*u, n, i| u.* = u.* or (n and i >= variance.Ways.known);
    // `struct W<I: Iterator<Item = T>, T>(I)`: the clause says what `T` is.
    var params: check.Parameters = .{ .ts = q.types, .found = used };
    defer params.seen.deinit(a);
    try check.constrainProjections(q, d, null, &params);
    var refused: query.Error!void = {};
    for (g.own, used[g.start..], named[g.start..]) |param, u, n| {
        if (!u and param.sort != .const_) {
            refused = q.fail(param.def, if (n) "parameter that only the type itself uses" else "E0392");
        }
    }
    return refused;
}

/// The language asks this of types only.
pub fn alias(q: anytype, d: Def) query.Error!void {
    const g = try q.generics(d);
    for (g.own) |param| {
        if (param.sort == .ty) break;
    } else return;
    const a = q.types.allocator();
    const used = try a.alloc(bool, g.count());
    defer a.free(used);
    @memset(used, false);
    var w: Mentions = .{ .ts = q.types, .used = used };
    defer w.seen.deinit(a);
    _ = w.visit(try q.typeOf(d)) catch |err| return propagate(q, d, err);
    var refused: query.Error!void = {};
    for (g.own, used[g.start..]) |param, u| {
        if (!u and param.sort == .ty) {
            refused = q.fail(param.def, "E0091");
        }
    }
    return refused;
}

/// Every parameter that a type names, wherever.
pub const Mentions = struct {
    ts: ty.Types,
    used: []bool,
    seen: @import("../map.zig").Map(ty.Term, void) = .empty,

    pub fn visit(w: *Mentions, t: ty.Term) fold.Error!ty.Term {
        if (!w.ts.flags(t).has_param) return t;
        if ((try w.seen.getOrPut(w.ts.allocator(), t)).found_existing) return t;
        switch (w.ts.get(t)) {
            inline .param, .re_param, .ct_param => |p| {
                if (p.index >= w.used.len) return error.MissingArgument;
                w.used[p.index] = true;
                return t;
            },
            else => return fold.mapChildren(w.ts, t, w),
        }
    }
};
