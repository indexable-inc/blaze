//! What the end of a value can still look at. A destructor may use every
//! argument of its type, except one marked `#[may_dangle]`; the fields end
//! after it, so what they own counts too. A reference that is only dropped is
//! not looked at. Mutually recursive types share one fixed point.
const std = @import("std");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const solve = @import("../../types/solve/root.zig");
const hasAttribute = @import("../../items/data.zig").hasAttribute;
const query = @import("../../types/query.zig");
const IdMap = @import("../../map.zig").Map;
const growth = @import("growth.zig");
const Def = ids.Def;
const T = ty.Term;
const A = std.mem.Allocator;

/// Bit 0: a value of the argument ends. Bit 1: a destructor can use the argument.
const Use = enum(u2) { none, ends, used, both };
/// The bits of a type say so of its first arguments. Any other is used.
const counted = 31;
/// Set where the end of a type ends an alias of its arguments, such as the `B::Owned` of `Cow<'_, B>`.
/// The arguments say what that owns, and the bounds of an opaque type what it can look at.
const aliased: u64 = 1 << 63;
/// Set where the end of a type ends itself with a larger argument each time. See `growth.zig`.
const unbounded: u64 = 1 << 62;

/// The impl that ends a value of the nominal type itself.
pub fn destructor(q: anytype, def: Def) ?Def {
    if (!q.db.indexed) return null;
    var impls = q.implsOf(def.owner(), q.lang(.drop) orelse return null, .{ .def = def });
    return impls.next();
}

/// Whether the type has a body of its own that ends it: a `Drop`, or an `End` that is not the one every `Drop` gives.
pub fn ends(q: anytype, def: Def) !bool {
    if (destructor(q, def) != null) return true;
    if (!q.db.indexed) return false;
    var impls = q.implsOf(def.owner(), q.lang(.end) orelse return false, .{ .def = def });
    while (impls.next()) |i| {
        const self = q.types.get((try q.impl(i)).self);
        if (self == .adt and self.adt.def == def) return true;
    }
    return false;
}

/// A destructor receives a borrow. Only an explicit promise to consume
/// its fields transfers their teardown to it. DropWith keeps precedence.
pub fn consumesFields(q: anytype, def: Def) !bool {
    const d = destructor(q, def) orelse return false;
    const header = try q.impl(d);
    const self = q.types.get(header.self);
    if (self != .adt or self.adt.def != def or header.trait.?.polarity != .positive) return false;
    if (header.items.len != 1 or
        q.kind(header.items[0]) != .assoc_fn or
        !(try q.marks(header.items[0])).contains(.consumes))
    {
        return false;
    }
    // Drop can have other methods. Glue calls the one taking &mut Self.
    const sig = try q.signature(header.items[0]);
    if (!sig.has_self or sig.suspends()) return false;
    const terms = q.types.items(q.types.get(sig.sig).sig.tys);
    if (terms.len != 2 or terms[1].term() != ty.Ty.unit) return false;
    const receiver = q.types.get(terms[0].term());
    if (receiver != .ref or receiver.ref.mutability != .mut or receiver.ref.ty != header.self) return false;
    for (q.teardowns()) |tr| {
        var impls = q.implsOf(null, tr, .{ .def = def });
        if (impls.next() != null) return false;
    }
    return true;
}

/// The types and lifetimes in `t`, a type of `constrain.zig`, that its end looks at.
/// Reading an alias adds nodes and edges, so this comes before the loans spread.
pub fn local(c: anytype, t: T, list: *std.ArrayList(T)) !void {
    var w: Local(@TypeOf(c)) = .{ .c = c, .list = list };
    try w.ends(t, 0);
}

/// Whether the end of `t` ends ever larger types.
pub fn endless(a: A, ts: ty.Types, q: anytype, cache: *solve.Cache, t: T) !bool {
    var w: Endless(@TypeOf(q)) = .{ .a = a, .ts = ts, .q = q, .cache = cache };
    try w.ends(t, 0);
    return w.found;
}

fn Endless(comptime Q: type) type {
    return struct {
        const S = @This();
        a: A,
        ts: ty.Types,
        q: Q,
        cache: *solve.Cache,
        found: bool = false,

        fn bits(s: *S, v: anytype) !u64 {
            const got = try of(s.a, s.ts, s.q, s.cache, v.def);
            s.found = s.found or got & unbounded != 0;
            return got;
        }

        fn ends(s: *S, t: T, depth: usize) anyerror!void {
            if (!s.found) try walk(s, s.ts, t, depth);
        }

        fn both(s: *S, t: T, depth: usize) !void {
            try s.ends(t, depth);
        }

        fn param(_: *S, _: u32) void {}
        fn used(_: *S, _: T) !void {}
        fn alias(_: *S, _: T) !void {}
        fn fields(_: *S, _: T, _: usize) !void {}
    };
}

fn Local(comptime C: type) type {
    return struct {
        const S = @This();
        c: C,
        list: *std.ArrayList(T),
        /// The types whose fields were read for their aliases.
        read: IdMap(T, void) = .empty,

        fn alias(s: *S, t: T) !void {
            return s.used(t);
        }

        fn fields(s: *S, t: T, depth: usize) !void {
            if ((try s.read.getOrPut(s.c.a, t)).found_existing) return;
            const v = s.c.ts.get(t).adt;
            for ((try s.c.q.adt(v.def)).variants) |variant| for (variant.fields) |f|
                try s.ends(try s.c.land(try fold.subst(s.c.ts, try s.c.q.typeOf(f), v.args), .unknown), depth);
        }

        fn used(s: *S, t: T) !void {
            if (!try s.c.quiet(t)) try s.list.append(s.c.a, t);
        }

        fn param(_: *S, _: u32) void {}

        fn both(s: *S, t: T, _: usize) !void {
            try s.used(t);
        }

        fn bits(s: *S, v: anytype) !u64 {
            return of(s.c.a, s.c.ts, s.c.q, s.c.cache, v.def);
        }

        fn ends(s: *S, t: T, depth: usize) anyerror!void {
            if (try s.c.quiet(t)) return;
            switch (s.c.ts.get(t)) {
                inline .closure, .coroutine_closure => |v| {
                    // No capture owes anything, or all of them count.
                    const captures = try fold.subst(s.c.ts, (try s.c.q.callable(v.def)).captures, v.args);
                    const before = s.list.items.len;
                    for (s.c.ts.items(captures)) |arg| try s.ends(arg.term(), depth + 1);
                    if (s.list.items.len == before) return;
                    s.list.shrinkRetainingCapacity(before);
                    return s.used(t);
                },
                else => return walk(s, s.c.ts, t, depth),
            }
        }
    };
}

/// Two bits for each of the first arguments, `aliased` and `unbounded`.
fn of(a: A, ts: ty.Types, q: anytype, cache: *solve.Cache, def: Def) !u64 {
    if (cache.reach.get(def.raw())) |bits| {
        cache.met(q, .reach, solve.Variance.at(def.raw()));
        return bits;
    }
    const making: solve.Making = .start(q, cache);
    defer making.end();
    var f: Fixpoint(@TypeOf(q)) = .{ .a = a, .ts = ts, .q = q, .cache = cache };
    defer f.open.deinit(a);
    defer f.seen.deinit(a);
    defer f.edges.deinit(a);
    try f.open.put(a, def, 0);
    var judged = false;
    while (f.changed) {
        f.changed = false;
        f.edges.clear();
        var i: usize = 0;
        // The walk appends the types it meets.
        while (i < f.open.count()) : (i += 1) {
            f.owner = i;
            try f.declared(f.open.keys()[i]);
        }
        if (f.changed or judged) continue;
        // The last round saw every edge. Whatever holds such a type is one too, which takes more rounds.
        judged = true;
        const grown = try f.edges.endless(a);
        defer a.free(grown);
        for (grown) |at| {
            f.owner = at;
            f.set(unbounded);
        }
    }
    for (f.open.keys(), f.open.values()) |d, bits| {
        cache.reach.put(d.raw(), bits);
        cache.made(q, .reach, solve.Variance.at(d.raw()));
    }
    return f.open.get(def).?;
}

fn Fixpoint(comptime Q: type) type {
    return struct {
        const S = @This();
        a: A,
        ts: ty.Types,
        q: Q,
        cache: *solve.Cache,
        open: std.AutoArrayHashMapUnmanaged(Def, u64) = .empty,
        /// What `used` has walked for the current type.
        seen: IdMap(T, void) = .empty,
        edges: growth.Edges = .{},
        owner: usize = 0,
        changed: bool = true,

        fn mark(s: *S, i: u32, use: Use) void {
            if (i < counted) s.set(@as(u64, @backingInt(use)) << @intCast(2 * i));
        }

        fn alias(s: *S, t: T) !void {
            if (s.ts.flags(t).has_param) s.set(aliased);
        }

        fn fields(s: *S, t: T, _: usize) !void {
            try s.alias(t);
        }

        fn set(s: *S, more: u64) void {
            const slot = &s.open.values()[s.owner];
            const next = slot.* | more;
            s.changed = s.changed or next != slot.*;
            slot.* = next;
        }

        fn param(s: *S, i: u32) void {
            s.mark(i, .ends);
        }

        fn used(s: *S, t: T) !void {
            _ = try s.visit(t);
        }

        pub fn visit(s: *S, t: T) anyerror!T {
            if (!s.ts.flags(t).has_param or (try s.seen.getOrPut(s.a, t)).found_existing) return t;
            switch (s.ts.get(t)) {
                inline .param, .re_param, .ct_param => |p| s.mark(p.index, .used),
                // `impl Tr + 'a` lasts for all of `'a`, whatever it captures.
                .alias => |v| {
                    if (v.kind != .free) {
                        if (try s.lasts(t, v.def, try query.front(s.q, s.ts, v.def, v.args))) |region| {
                            _ = try s.visit(region);
                            return t;
                        }
                    }
                    _ = try fold.mapChildren(s.ts, t, s);
                },
                else => _ = try fold.mapChildren(s.ts, t, s),
            }
            return t;
        }

        /// The one lifetime that `alias` outlives by its own declaration.
        fn lasts(s: *S, t: T, def: Def, args: T) !?T {
            var one: ?T = null;
            var several = false;
            for (try s.q.itemBounds(def)) |bound| {
                if (s.ts.tag(bound) == .outlives_ty) {
                    const p = s.ts.get(try fold.subst(s.ts, bound, args)).outlives_ty;
                    if (p.ty != t) continue;
                    if (p.region == T.re_static) return p.region;
                    several = several or one != null and one.? != p.region;
                    one = p.region;
                }
            }
            return if (several) null else one;
        }

        fn bits(s: *S, v: anytype) !u64 {
            if (s.cache.reach.get(v.def.raw())) |known| {
                s.cache.met(s.q, .reach, solve.Variance.at(v.def.raw()));
                s.set(known & unbounded);
                return known;
            }
            const slot = try s.open.getOrPut(s.a, v.def);
            if (!slot.found_existing) {
                slot.value_ptr.* = 0;
                s.changed = true;
            }
            const known = slot.value_ptr.*;
            s.set(known & unbounded);
            for (s.ts.items(v.args), 0..) |arg, i| {
                var names: Names = .{
                    .s = s,
                    .of = arg.term(),
                    .to = .{ .def = @intCast(slot.index), .param = @intCast(i) },
                };
                _ = try names.visit(arg.term());
            }
            return known;
        }

        /// The parameters that an argument names. What an alias of them is can be smaller.
        const Names = struct {
            s: *S,
            of: T,
            to: growth.Node,

            pub fn visit(n: *Names, t: T) anyerror!T {
                const ts = n.s.ts;
                if (!ts.flags(t).has_param) return t;
                switch (ts.get(t)) {
                    inline .param, .re_param, .ct_param => |p| try n.s.edges.add(
                        n.s.a,
                        .{ .def = @intCast(n.s.owner), .param = p.index },
                        n.to,
                        t != n.of,
                    ),
                    .alias, .ct_unevaluated => {},
                    else => _ = try fold.mapChildren(ts, t, n),
                }
                return t;
            }
        };

        fn both(s: *S, t: T, depth: usize) !void {
            try s.used(t);
            try s.ends(t, depth);
        }

        fn ends(s: *S, t: T, depth: usize) anyerror!void {
            try walk(s, s.ts, t, depth);
        }

        fn declared(s: *S, def: Def) !void {
            s.seen.clearRetainingCapacity();
            const info = try s.q.adt(def);
            if (info.flags.manually_drop) return;
            if (info.flags.phantom_data or info.flags.owned_box) s.mark(0, .ends);
            if (info.flags.phantom_data) return;
            if (destructor(s.q, def)) |id| {
                const args = s.ts.get((try s.q.impl(id)).self).adt.args;
                const generics = try s.q.generics(id);
                for (s.ts.items(args), 0..) |arg, i| {
                    const index = switch (s.ts.get(arg.term())) {
                        inline .param, .re_param, .ct_param => |p| p.index,
                        else => null,
                    };
                    if (index) |n| if (hasAttribute(s.q, generics.at(n).def, .may_dangle)) continue;
                    s.mark(@intCast(i), .used);
                }
            }
            // The language ends no field of a union.
            if (info.kind == .union_) return;
            for (info.variants) |v| for (v.fields) |f| try s.ends(try s.q.typeOf(f), 0);
        }
    };
}

/// `w` says what to do with a parameter that ends, and with whatever is used.
fn walk(w: anytype, ts: ty.Types, t: T, above: usize) anyerror!void {
    if (above >= 128) return error.GapDestructorDepth;
    const depth = above + 1;
    switch (ts.get(t)) {
        .param => |p| w.param(p.index),
        .prim, .arbitrary_int, .foreign, .err, .ref, .ptr, .fn_def, .fn_ptr => {},
        inline .slice, .array => |v| try w.ends(v.elem, depth),
        .pattern => |v| try w.ends(v.ty, depth),
        .tuple => |v| for (ts.items(v.elems)) |arg| try w.ends(arg.term(), depth),
        .adt => |v| {
            const bits = try w.bits(v);
            for (ts.items(v.args), 0..) |arg, i| {
                const use: Use = if (i < counted)
                    @fromBackingInt(@as(u2, @truncate(bits >> @intCast(2 * i))))
                else
                    .used;
                switch (use) {
                    .none => {},
                    .ends => if (arg.sort == .ty) try w.ends(arg.term(), depth),
                    .used => try w.used(arg.term()),
                    .both => if (arg.sort == .ty) try w.both(arg.term(), depth) else try w.used(arg.term()),
                }
            }
            if (bits & aliased != 0) try w.fields(t, depth);
        },
        .alias => try w.alias(t),
        // Nothing says what these own.
        else => try w.used(t),
    }
}
