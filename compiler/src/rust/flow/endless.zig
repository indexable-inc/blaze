//! E0733: a coroutine that holds itself without a pointer in between has no size.
//!
//! Only a call whose result hides its type can lead a coroutine back to itself, and each checked body lists
//! those (`Kept.hides`). What is walked by value, in the types that the body gives, are the coroutines from which
//! that list leads to a circle: few are, and what a coroutine holds takes a graph of its body.
//! Trap: a crate's coroutine that runs a method of a trait for a type it was given is not followed at the first step.
const std = @import("std");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const query = @import("../types/query.zig");
const infer = @import("../types/infer.zig");
const solve = @import("../types/solve/root.zig");
const typed = @import("../body/typed.zig");
const Def = @import("../ids.zig").Def;
const A = std.mem.Allocator;
const T = ty.Term;

/// The first coroutine without a size that one of the body of `owner` holds, or that is one.
pub fn find(a: A, ts: ty.Types, q: anytype, cache: *solve.Cache, owner: Def, t: *const typed.Typed) !?Def {
    if (comptime @TypeOf(q) == @TypeOf(null)) return null;
    if (comptime !@hasDecl(std.meta.Child(@TypeOf(q)), "suspended")) return null;
    if (t.closures.len == 0) return null;
    var circles: Circles(@TypeOf(q)) = .{ .a = a, .q = q, .crate = owner.crate };
    if (!try circles.from(owner)) return null;
    var table = infer.Table.init(a, ts);
    table.erased = true;
    var facts: @import("build/facts.zig").Facts = .{};
    const env = if (t.args == ty.List.no_args) try @import("build/facts.zig").copyBounds(&facts, a, ts, q, owner) else ty.List.no_args;
    var w: Walk(@TypeOf(q)) = .{ .a = a, .ts = ts, .q = q, .table = &table, .cache = cache, .env = env };
    for (t.opaque_defs) |x| if (ts.tag(x.ty) == .coroutine) if (try w.holds(try fold.erase(ts, x.ty))) |d| return d;
    for (t.expr_ty) |x| if (ts.tag(x) == .coroutine) if (try w.holds(try fold.erase(ts, x))) |d| return d;
    for (t.closures) |x| if (x.task.len != 0) {
        const tys = ts.items(ts.get(x.signature.sig).sig.tys);
        const args = ts.get(tys[tys.len - 1].term()).coroutine.args;
        for (x.task) |made| if (try w.holds(try fold.erase(ts, try ts.make(.{ .coroutine = .{ .def = made.def, .args = args } })))) |d| return d;
    };
    return null;
}

/// Whether calls between the bodies of one crate lead back to one of them. An impl of the crate can be what any
/// call of its trait's method runs.
fn Circles(comptime Q: type) type {
    return struct {
        const S = @This();
        a: A,
        q: Q,
        crate: @FieldType(Def, "crate"),
        /// Whether the body is one that the walk is in. The others lead to no circle.
        inside: std.AutoHashMapUnmanaged(Def, bool) = .empty,
        depth: u32 = 0,

        fn from(s: *S, d: Def) anyerror!bool {
            const entry = try s.inside.getOrPut(s.a, d);
            if (entry.found_existing) return entry.value_ptr.*;
            entry.value_ptr.* = true;
            // The walk by value has a limit too, and says so.
            if (s.depth == 512) return true;
            s.depth += 1;
            defer s.depth -= 1;
            switch ((try @import("../body/stored.zig").checked(s.q, d)).*) {
                .body => |*kept| for (kept.hides) |x| if (try s.called(x)) return true,
                // It is refused where it stands.
                .fault, .refused => {},
            }
            try s.inside.put(s.a, d, false);
            return false;
        }
        fn called(s: *S, hidden: Def) anyerror!bool {
            const owner = query.definer(s.q, hidden) orelse return false;
            if (s.q.kind(owner) == .type_alias) {
                if (owner.crate == s.crate) for (s.q.opaqueOwners(owner)) |d| if (try s.from(d)) return true;
                return false;
            }
            const parent = s.q.parent(owner) orelse return s.own(owner);
            if (s.q.kind(parent) != .trait) return s.own(owner);
            var impls = s.q.implsOf(parent, .any);
            while (impls.next()) |i| if (i.crate == s.crate)
                if ((try s.q.impl(i)).provides(s.q, owner)) |d| if (try s.own(d)) return true;
            return s.own(owner);
        }
        fn own(s: *S, d: Def) anyerror!bool {
            if (d.crate != s.crate) return false;
            const node = s.q.node(d);
            return (node != .item_fn or node.item_fn.body != .none) and try s.from(d);
        }
    };
}

fn Walk(comptime Q: type) type {
    return struct {
        const S = @This();
        a: A,
        ts: ty.Types,
        q: Q,
        table: *infer.Table,
        cache: *solve.Cache,
        env: T,
        /// Whether the walk is in the type. The others are done.
        inside: std.AutoHashMapUnmanaged(T, bool) = .empty,
        depth: u32 = 0,

        /// The coroutine that `t`, an erased type, holds by value and that holds itself.
        fn holds(s: *S, t: T) anyerror!?Def {
            switch (s.ts.tag(t)) {
                .adt, .tuple, .array, .pattern, .via, .closure, .coroutine_closure, .coroutine, .alias => {},
                else => return null,
            }
            const entry = try s.inside.getOrPut(s.a, t);
            if (entry.found_existing) {
                if (!entry.value_ptr.*) return null;
                switch (s.ts.get(t)) {
                    .coroutine => |v| return v.def,
                    // The coroutine on the circle stands behind it.
                    .alias => {},
                    // E0072 says it of a data type.
                    else => return null,
                }
            }
            entry.value_ptr.* = true;
            // A generic one can hold itself for a larger argument each time.
            if (s.depth == 256) return error.GapCoroutineDepth;
            s.depth += 1;
            defer s.depth -= 1;
            const found = switch (s.ts.get(t)) {
                .adt => |v| found: {
                    for ((try s.q.adt(v.def)).variants) |variant| for (variant.fields) |f|
                        if (try s.holds(try s.given(try s.q.typeOf(f), v.args))) |d| break :found d;
                    break :found null;
                },
                .tuple => |v| try s.any(v.elems),
                .array => |v| try s.holds(v.elem),
                inline .pattern, .via => |v| try s.holds(v.ty),
                inline .closure, .coroutine_closure => |v| try s.any(try s.given((try s.q.callable(v.def)).captures, v.args)),
                .coroutine => |v| try s.any(try s.given(try s.q.held(v.def), v.args)),
                .alias => if (try s.value(t)) |known| try s.holds(known) else null,
                else => unreachable,
            };
            try s.inside.put(s.a, t, false);
            return found;
        }
        fn any(s: *S, list: T) anyerror!?Def {
            for (s.ts.items(list)) |x| if (x.sort == .ty) if (try s.holds(x.term())) |d| return d;
            return null;
        }
        fn given(s: *S, t: T, args: T) !T {
            return fold.erase(s.ts, try fold.subst(s.ts, t, args));
        }
        /// What an alias stands for, or null where only a caller knows.
        fn value(s: *S, t: T) !?T {
            const snap = s.table.snapshot();
            defer s.table.rollback(snap);
            var solver = solve.Solver(Q).init(s.q, s.table, s.cache, s.env);
            solver.ts = s.ts;
            // What stands behind an opaque type can rest on a projection in its arguments.
            var out = t;
            if ((try solver.normalize(&out)).status != .yes) return null;
            out = try fold.erase(s.ts, try s.table.resolve(out));
            if (s.ts.flags(out).has_infer) return null;
            const v = if (s.ts.tag(out) == .alias) s.ts.get(out).alias else return out;
            if (v.kind != .opaque_) return if (out == t) null else out;
            const owner = query.definer(s.q, v.def) orelse return error.GapOpaqueDefinition;
            const args = try query.front(s.q, s.ts, v.def, v.args);
            const of_trait = if (s.q.parent(owner)) |p| s.q.kind(p) == .trait else false;
            if (!of_trait) return try s.given(try s.q.revealed(v.def), args);
            const found = try @import("../types/hidden.zig").find(&solver, owner, v.def, args) orelse return null;
            const known = try fold.erase(s.ts, try s.table.resolve(found));
            return if (s.ts.flags(known).has_infer) null else known;
        }
    };
}
