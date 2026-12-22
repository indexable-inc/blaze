//! Reveal return-position opaques only inside their defining body. Instantiating
//! an item at a call site must preserve its nominal alias.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const T = ty.Term;
const Alias = @FieldType(ty.Kind, "alias");

/// `written` still has its regions.
pub fn output(c: anytype, written: T, is_async: bool) anyerror!T {
    if (c.ts.flags(written).has_alias) {
        var names: Names(@TypeOf(c)) = .{ .c = c };
        _ = try names.visit(written);
    }
    const result = try fold.erase(c.ts, written);
    if (!is_async and !c.ts.flags(result).has_alias) return result;
    const inner = try revealed(c, result, is_async);
    if (c.hidden.items.len != 0) try promised(c, if (is_async) c.hidden.items[0].ty else inner);
    return inner;
}

fn revealed(c: anytype, result: T, is_async: bool) anyerror!T {
    var walk: Reveal(@TypeOf(c)) = .{ .c = c };
    defer walk.cache.deinit(c.a);
    if (!is_async) return walk.visit(result);

    const value = c.ts.get(result);
    if (value != .alias or value.alias.kind != .opaque_) return error.AsyncOutputAlias;
    const a = value.alias;
    const item = c.q.lang(.future_output) orelse return error.MissingFutureOutput;
    for (try c.q.itemBounds(a.def)) |bound| {
        const pred = c.ts.get(try fold.erase(c.ts, try fold.subst(c.ts, bound, a.args)));
        if (pred != .is_projection or pred.is_projection.def != item) continue;
        const p = pred.is_projection;
        const args = c.ts.items(p.args);
        if (p.regions != 0 or p.term.sort != .ty or args.len != 1 or args[0].term() != result)
            return error.AsyncOutputProjection;
        const inner = try walk.visit(p.term.term());
        try @import("coroutine.zig").function(c, a.def, inner);
        return inner;
    }
    return error.MissingAsyncProjection;
}

/// The trait may say that what its method returns is `Send`. Of an opaque type of this method only
/// the body knows that; `items/methods.zig` proves every other bound.
fn promised(c: anytype, value: T) !void {
    const query = @import("../../types/query.zig");
    const owner = c.b.owner;
    if (c.q.kind(owner) != .assoc_fn) return;
    const parent = c.q.parent(owner) orelse return;
    if (c.q.kind(parent) != .impl) return;
    const imp = try c.q.impl(parent);
    const tr = imp.trait orelse return;
    const decl = for ((try c.q.trait(tr.def)).items) |x| {
        if (c.q.kind(x) == .assoc_fn and c.q.name(x) == c.q.name(owner)) break x;
    } else return;
    for (c.q.children(decl)) |child| {
        if (c.q.kind(child) == .opaque_type) break;
    } else return;
    const own = c.ts.items(try c.q.identity(owner))[(try c.q.generics(owner)).start..];
    const args = try @import("../../types/solve/root.zig").concat(c.ts, c.ts.items(tr.args), own);
    const tys = c.ts.items(c.ts.get((try c.q.signature(decl)).sig).sig.tys);
    var values: struct {
        c: @TypeOf(c),
        decl: @TypeOf(decl),
        found: std.ArrayList(struct { T, T }) = .empty,
        pub fn visit(w: *@This(), t: T) anyerror!T {
            const ts = w.c.ts;
            if (!ts.flags(t).has_alias) return t;
            const k = ts.get(t);
            if (k != .alias or k.alias.kind != .opaque_ or query.definer(w.c.q, k.alias.def) != w.decl) return fold.mapChildren(ts, t, w);
            for (w.found.items) |x| if (x[0] == t) return x[1];
            const v = try w.c.fresh(.general);
            try w.found.append(w.c.a, .{ t, v });
            return v;
        }
    } = .{ .c = c, .decl = decl };
    const calls = @import("calls.zig");
    const wanted = try values.visit(try fold.erase(c.ts, try fold.subst(c.ts, tys[tys.len - 1].term(), args)));
    // Another shape is the signature's fault, which its own check reports.
    if (!try @import("../../types/relate.zig").eq(&c.table, try calls.normalized(c, wanted), try calls.normalized(c, value))) return;
    var i: usize = 0;
    while (i < values.found.items.len) : (i += 1) {
        const alias = c.ts.get(values.found.items[i][0]).alias;
        for (try c.q.itemBounds(alias.def)) |bound| {
            if (c.ts.get(bound) != .is_trait or !(try c.q.trait(c.ts.get(bound).is_trait.trait)).flags.auto) continue;
            const goal = try values.visit(try fold.eraseFree(c.ts, try fold.subst(c.ts, bound, alias.args)));
            try c.pending.append(c.a, .{ .at = c.b.value, .pred = goal });
        }
    }
}

/// A type as the body declares it, its constants and associated types computed.
pub fn declared(c: anytype, t: T) !T {
    if (!c.ts.flags(t).has_alias) return t;
    var walk: Reveal(@TypeOf(c)) = .{ .c = c, .reveal = false };
    defer walk.cache.deinit(c.a);
    return @import("calls.zig").normalized(c, try walk.visit(t));
}

/// Each argument of an alias that the body defines is another of the owner's own parameters.
/// Otherwise its value could not be said in the parameters of the alias.
fn Names(comptime C: type) type {
    return struct {
        c: C,

        pub fn visit(w: *@This(), t: T) anyerror!T {
            const c = w.c;
            if (!c.ts.flags(t).has_alias) return t;
            const k = c.ts.get(t);
            const query = @import("../../types/query.zig");
            if (k == .alias and k.alias.kind == .opaque_ and query.definer(c.q, k.alias.def) != c.b.owner and query.defines(c.q, c.b.owner, k.alias.def)) {
                const args = c.ts.items(k.alias.args);
                for (args, 0..) |arg, i| {
                    const own = switch (c.ts.get(arg.term())) {
                        .param, .ct_param, .re_param, .re_bound => for (args[0..i]) |before| {
                            if (before.term() == arg.term()) break false;
                        } else true,
                        else => false,
                    };
                    if (!own) return c.fault(c.b.value, .opaque_parameters, t, .err);
                }
            }
            return fold.mapChildren(c.ts, t, w);
        }
    };
}

/// The value of an alias may only have the parameters that the alias was named with.
pub fn closed(c: anytype) !void {
    for (c.hidden.items) |x| {
        const args = x.args orelse continue;
        var w: Closed(@TypeOf(c)) = .{ .c = c, .args = c.ts.items(args) };
        _ = try w.visit(x.ty);
        if (w.other) |t| return c.fault(c.b.value, .opaque_parameters, x.ty, t);
    }
}

fn Closed(comptime C: type) type {
    return struct {
        c: C,
        args: []const ty.Arg,
        other: ?T = null,

        pub fn visit(w: *@This(), t: T) anyerror!T {
            if (!w.c.ts.flags(t).has_param) return t;
            switch (w.c.ts.get(t)) {
                .param, .ct_param => {
                    for (w.args) |arg| if (arg.term() == t) return t;
                    w.other = t;
                    return t;
                },
                else => return fold.mapChildren(w.c.ts, t, w),
            }
        }
    };
}

fn Reveal(comptime C: type) type {
    return struct {
        const Self = @This();
        c: C,
        reveal: bool = true,
        cache: IdMap(T, T) = .empty,
        depth: u32 = 0,

        pub fn visit(w: *Self, t: T) anyerror!T {
            const c = w.c;
            if (!c.ts.flags(t).has_alias) return t;
            if (w.cache.get(t)) |known| return known;
            if (w.depth >= 256) return error.OpaqueReturnDepth;
            w.depth += 1;
            defer w.depth -= 1;
            const k = c.ts.get(t);
            if (k == .ct_unevaluated) return try @import("../../types/solve/constant.zig").value(c.q, t, c.ts) orelse t;
            if (w.reveal and k == .alias and k.alias.kind == .opaque_ and @import("../../types/query.zig").defines(c.q, c.b.owner, k.alias.def))
                return w.define(t, k.alias);
            const v = if (w.reveal and k == .alias and k.alias.kind == .free)
                try w.visit(try fold.erase(c.ts, try fold.subst(c.ts, try c.q.typeOf(k.alias.def), k.alias.args)))
            else
                try fold.mapChildren(c.ts, t, w);
            try w.cache.put(c.a, t, v);
            return v;
        }

        fn define(w: *Self, t: T, a: Alias) anyerror!T {
            const c = w.c;
            const hidden = try c.fresh(.general);
            // Every bound mentions its own subject. Install the replacement
            // first so all occurrences (including nested projections) agree.
            try w.cache.put(c.a, t, hidden);
            const query = @import("../../types/query.zig");
            const aliased = query.definer(c.q, a.def) != c.b.owner;
            try c.hidden.append(c.a, .{ .def = a.def, .ty = hidden, .args = if (aliased) try fold.erase(c.ts, a.args) else null });
            for (try c.q.itemBounds(a.def), 0..) |bound, i| {
                if (@import("../../types/outlives.zig").is(c.ts, bound)) {
                    try c.table.owed.append(c.table.a, .{ .at = c.b.value, .def = a.def, .need = .{ .predicate = @intCast(i) }, .args = a.args });
                    continue;
                }
                const p = try fold.eraseFree(c.ts, try fold.subst(c.ts, bound, a.args));
                const goal = try w.visit(p);
                try c.pending.append(c.a, .{ .at = c.b.value, .pred = goal });
            }
            return hidden;
        }
    };
}
