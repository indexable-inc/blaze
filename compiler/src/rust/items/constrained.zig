//! A lifetime that a binder introduces and its result names must be one that the inputs decide:
//! `for<'a> fn() -> &'a u8` lets the caller choose `'a` with nothing to choose it by. What the arguments
//! of an alias name decides nothing, since the alias may stand for a type without them.
const std = @import("std");
const query = @import("../types/query.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const IdMap = @import("../map.zig").Map;
const Def = @import("../ids.zig").Def;
const Term = ty.Term;

pub const Binder = enum { function, pointer, bound };

/// Refuses `d` if `output` names a lifetime of its binder that `inputs` do not decide.
pub fn check(q: anytype, d: Def, binder: Binder, inputs: []const ty.Arg, output: Term) query.Error!void {
    if (q.types.flags(output).outer == 0) return;
    walk(q, d, binder, inputs, output) catch |e| return switch (e) {
        error.Unconstrained => q.fail(d, if (binder == .bound) "E0582" else "E0581"),
        error.OutOfMemory => error.OutOfMemory,
        else => |other| q.failed(d, other),
    };
}

fn walk(q: anytype, d: Def, binder: Binder, inputs: []const ty.Arg, output: Term) anyerror!void {
    var decided: Named(@TypeOf(q)) = .{ .q = q, .skip = if (binder == .function) .opaques else .aliases };
    defer decided.deinit();
    for (inputs) |t| _ = try decided.visit(t.term());
    var named: Named(@TypeOf(q)) = .{ .q = q, .skip = .none, .own = if (binder == .function) d else .none };
    defer named.deinit();
    _ = try named.visit(output);
    for (named.found.keys()) |i| if (!decided.found.contains(i)) return error.Unconstrained;
}

/// The lifetimes that a term names of the binder just outside it.
fn Named(comptime Q: type) type {
    return struct {
        const Self = @This();
        q: Q,
        skip: enum { none, opaques, aliases },
        /// The function whose result this is. `async fn f<'a>() {}` captures `'a` and names it nowhere.
        own: Def = .none,
        depth: u32 = 0,
        found: std.AutoArrayHashMapUnmanaged(u32, void) = .empty,
        /// A shared subterm can occur under different numbers of binders.
        seen: IdMap(u64, void) = .empty,

        fn deinit(w: *Self) void {
            w.found.deinit(w.q.a);
            w.seen.deinit(w.q.a);
        }

        pub fn visit(w: *Self, t: Term) anyerror!Term {
            const ts = w.q.types;
            if (ts.flags(t).outer <= w.depth) return t;
            const k = ts.get(t);
            if (k == .re_bound) {
                if (k.re_bound.depth == w.depth) try w.found.put(w.q.a, k.re_bound.index, {});
                return t;
            }
            if ((try w.seen.getOrPut(w.q.a, @as(u64, w.depth) << 32 | @backingInt(t))).found_existing) return t;
            switch (k) {
                .alias => |a| switch (a.kind) {
                    // Its value says what it names.
                    .free => return w.visit(try fold.subst(ts, try w.q.typeOf(a.def), a.args)),
                    .opaque_ => if (w.skip != .none or (w.own != Def.none and query.definer(w.q, a.def) == w.own))
                        return t,
                    .projection, .inherent => if (w.skip == .aliases) return t,
                },
                .ct_unevaluated => if (w.skip == .aliases) return t,
                else => {},
            }
            const enters: u32 = switch (k) {
                .list, .prim => 0,
                inline else => |x| @intFromBool(@hasField(@TypeOf(x), "regions")),
            };
            w.depth += enters;
            defer w.depth -= enters;
            return fold.mapChildren(ts, t, w);
        }
    };
}
