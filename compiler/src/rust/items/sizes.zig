//! E0072: a type that holds itself without a pointer in between has no size.
const std = @import("std");
const query = @import("../types/query.zig");
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const propagate = @import("coherence.zig").propagate;
const Term = ty.Term;

pub fn check(q: anytype, d: Def) query.Error!void {
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    var w: Walk(@TypeOf(q)) = .{ .q = q, .a = arena.allocator(), .root = d };
    if (w.reaches(d) catch |err| return propagate(q, d, err)) return q.fail(d, "E0072");
}

fn Walk(comptime Q: type) type {
    return struct {
        const Self = @This();
        q: Q,
        a: std.mem.Allocator,
        root: Def,
        seen: std.AutoHashMapUnmanaged(Def, void) = .empty,
        holds: std.AutoHashMapUnmanaged(Def, []bool) = .empty,
        depth: u32 = 0,

        /// Whether a field of `d`, at any depth, is the root itself.
        fn reaches(w: *Self, d: Def) anyerror!bool {
            if ((try w.seen.getOrPut(w.a, d)).found_existing) return false;
            for ((try w.q.adt(d)).variants) |variant| for (variant.fields) |f|
                if (try w.part(try w.q.typeOf(f))) return true;
            return false;
        }
        fn part(w: *Self, t: Term) anyerror!bool {
            if (w.depth == ty.nesting_limit) return error.FoldOverflow;
            w.depth += 1;
            defer w.depth -= 1;
            switch (w.q.types.get(t)) {
                .adt => |x| {
                    if (x.def == w.root) return true;
                    const args = w.q.types.items(x.args);
                    if (args.len != 0) for (args, try w.held(x.def)) |arg, by_value|
                        if (by_value and arg.sort == .ty and try w.part(arg.term())) return true;
                    // A crate cannot name a type of a crate that depends on it.
                    return x.def.crate == w.root.crate and try w.reaches(x.def);
                },
                .array => |x| return w.part(x.elem),
                .pattern => |x| return w.part(x.ty),
                .via => |x| return w.part(x.ty),
                .tuple => |x| {
                    for (w.q.types.items(x.elems)) |e| if (try w.part(e.term())) return true;
                    return false;
                },
                else => return false,
            }
        }

        /// Which generic arguments a value of `d` holds by value. A type inside
        /// its own definition adds nothing: its own check refuses it.
        fn held(w: *Self, d: Def) anyerror![]const bool {
            const entry = try w.holds.getOrPut(w.a, d);
            if (entry.found_existing) return entry.value_ptr.*;
            const out = try w.a.alloc(bool, (try w.q.generics(d)).count());
            @memset(out, false);
            entry.value_ptr.* = out;
            for ((try w.q.adt(d)).variants) |variant| for (variant.fields) |f| try w.mark(out, try w.q.typeOf(f));
            return out;
        }
        fn mark(w: *Self, out: []bool, t: Term) anyerror!void {
            if (!w.q.types.flags(t).has_param) return;
            if (w.depth == ty.nesting_limit) return error.FoldOverflow;
            w.depth += 1;
            defer w.depth -= 1;
            switch (w.q.types.get(t)) {
                .param => |p| out[p.index] = true,
                .adt => |x| for (w.q.types.items(x.args), try w.held(x.def)) |arg, by_value| {
                    if (by_value and arg.sort == .ty) try w.mark(out, arg.term());
                },
                .array => |x| try w.mark(out, x.elem),
                .pattern => |x| try w.mark(out, x.ty),
                .via => |x| try w.mark(out, x.ty),
                .tuple => |x| for (w.q.types.items(x.elems)) |e| try w.mark(out, e.term()),
                else => {},
            }
        }
    };
}
