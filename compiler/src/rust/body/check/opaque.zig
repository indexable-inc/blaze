//! Reveal return-position opaques only inside their defining body. Instantiating
//! an item at a call site must preserve its nominal alias.
const IdMap = @import("../../map.zig").Map;
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const T = ty.Term;
const Alias = @FieldType(ty.Kind, "alias");
const Def = @import("../../ids.zig").Def;
const Kind = @import("../../types/query.zig").Coroutine.Kind;

/// `written` still has its regions. `hides`: the function makes a value of this kind, and its body runs in there.
pub fn output(c: anytype, written: T, hides: ?Kind) anyerror!T {
    if (c.ts.flags(written).has_alias) {
        var names: Names(@TypeOf(c)) = .{ .c = c };
        _ = try names.visit(written);
    }
    const result = try fold.erase(c.ts, written);
    if (hides == null and !c.ts.flags(result).has_alias) return result;
    var walk: Reveal(@TypeOf(c)) = .{ .c = c };
    defer walk.cache.deinit(c.a);
    const kind = hides orelse return walk.visit(result);

    const value = c.ts.get(result);
    if (value != .alias or value.alias.kind != .opaque_) return error.AsyncOutputAlias;
    const a = value.alias;
    if (comptime @hasField(@TypeOf(c.*), "leaving")) {
        if (c.leaving != null) {
            // The bounds of the future have the errors that are asked for.
            const inner = try walk.visit(try fold.erase(
                c.ts,
                try @import("../../items/signature.zig").outlined(c.q, c.b.owner),
            ));
            return @import("coroutine.zig").function(c, a.def, inner, kind);
        }
    }
    const inner = try walk.visit(switch (kind) {
        .future => try futureOutput(c, result),
        .gen => try bounded(c, result, try @import("../../items/bounds.zig").walkItem(c.q, a.def)),
        .async_gen, .plain => return error.GapCoroutineKind,
    });
    return @import("coroutine.zig").function(c, a.def, inner, kind);
}

/// Read the public output bound without revealing the concrete future.
pub fn futureOutput(c: anytype, result: T) anyerror!T {
    return bounded(c, result, c.q.lang(.future_output) orelse return error.MissingFutureOutput);
}

/// What the bounds of the opaque type `result` say that its associated type `item` is.
fn bounded(c: anytype, result: T, item: Def) anyerror!T {
    const a = c.ts.get(result).alias;
    for (try c.q.itemBounds(a.def)) |bound| {
        const pred = c.ts.get(try fold.substErase(c.ts, bound, a.args));
        if (pred != .is_projection or pred.is_projection.def != item) continue;
        const p = pred.is_projection;
        const args = c.ts.items(p.args);
        if (p.regions != 0 or p.term.sort != .ty or args.len != 1 or args[0].term() != result)
            return error.AsyncOutputProjection;
        return p.term.term();
    }
    return error.MissingAsyncProjection;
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
            if (k == .alias and
                k.alias.kind == .opaque_ and
                query.definer(c.q, k.alias.def) != c.b.owner and
                query.defines(c.q, c.b.owner, k.alias.def))
            {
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

/// The value of an alias may only have the parameters that the alias was named with, and has to
/// meet its bounds by what the alias says of them.
pub fn closed(c: anytype) !void {
    for (c.hidden.items) |x| {
        const args = x.args orelse continue;
        var w: Closed(@TypeOf(c)) = .{ .c = c, .args = c.ts.items(args) };
        _ = try w.visit(x.ty);
        if (w.other) |t| return c.fault(c.b.value, .opaque_parameters, x.ty, t);
        if (comptime !@hasField(@TypeOf(c.q.*), "db")) continue;
        const outlives = @import("../../types/outlives.zig");
        const of = @import("../../types/query.zig").definer(c.q, x.def) orelse return error.MissingOpaqueParent;
        var values: Values(@TypeOf(c)) = .{ .c = c, .own = x.def };
        var bounds: @import("std").ArrayList(T) = .empty;
        defer bounds.deinit(c.a);
        for (try c.q.itemBounds(x.def)) |p| {
            if (outlives.is(c.ts, p)) continue;
            var k = c.ts.get(try fold.substEraseFree(c.ts, p, args));
            switch (k) {
                inline .is_trait, .is_projection => |*b| {
                    const items = c.ts.items(b.args);
                    const rest = c.ts.items(try values.visit(b.args));
                    // Only here does the alias stand for its value: `impl PartialEq<L>` in L is about the name.
                    const subject = if (items[0].term() == try c.ts.make(.{ .alias = .{
                        .kind = .opaque_,
                        .def = x.def,
                        .args = args,
                    } })) x.ty else rest[0].term();
                    b.args = try @import("../../types/solve/root.zig").concat(c.ts, &.{.of(.ty, subject)}, rest[1..]);
                    if (comptime @hasField(@TypeOf(b.*), "term")) {
                        b.term = .of(b.term.sort, try values.visit(b.term.term()));
                    }
                },
                else => return error.InvalidBoundGoal,
            }
            try bounds.append(c.a, try c.ts.make(k));
        }
        const env = try fold.substErase(c.ts, try @import("calls.zig").clauses(c, of), args);
        try @import("../../items/wf.zig").given(c, env, x.ty, bounds.items);
    }
}

/// Every other opaque type that the body gives a value has it.
fn Values(comptime C: type) type {
    return struct {
        c: C,
        own: @import("../../ids.zig").Def,

        pub fn visit(w: *@This(), t: T) anyerror!T {
            const ts = w.c.ts;
            if (!ts.flags(t).has_alias) return t;
            const k = ts.get(t);
            if (k == .alias and k.alias.kind == .opaque_ and k.alias.def != w.own) {
                for (w.c.hidden.items) |x| {
                    if (x.def == k.alias.def and x.args != null and x.args.? == k.alias.args) return x.ty;
                }
            }
            return fold.mapChildren(ts, t, w);
        }
    };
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
            if (k == .alias and
                k.alias.kind == .projection and
                @import("../../types/query.zig").describes(c.q, k.alias.def))
            {
                return t;
            }
            if (w.reveal and
                k == .alias and
                k.alias.kind == .opaque_ and
                @import("../../types/query.zig").defines(c.q, c.b.owner, k.alias.def))
                return w.define(t, k.alias);
            const v = if (w.reveal and k == .alias and k.alias.kind == .free)
                try w.visit(try fold.substErase(c.ts, try c.q.typeOf(k.alias.def), k.alias.args))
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
            try c.hidden.append(c.a, .{
                .def = a.def,
                .ty = hidden,
                .args = if (aliased) try fold.erase(c.ts, a.args) else null,
            });
            for (try c.q.itemBounds(a.def), 0..) |bound, i| {
                if (@import("../../types/outlives.zig").is(c.ts, bound)) {
                    try c.table.owed.append(c.table.a, .{
                        .at = c.b.value,
                        .def = a.def,
                        .need = .{ .predicate = @intCast(i) },
                        .args = a.args,
                    });
                    continue;
                }
                const p = try fold.substEraseFree(c.ts, bound, a.args);
                const goal = try w.visit(p);
                try c.pending.append(c.a, .{ .at = c.b.value, .pred = goal });
            }
            return hidden;
        }
    };
}
