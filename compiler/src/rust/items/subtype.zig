//! One signature in the place of another, lifetimes included: which lifetime then has to outlive
//! which, and whether what is known proves it. Bodies ask the same of their own types in `flow`.
const std = @import("std");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const infer = @import("../types/infer.zig");
const variance = @import("../types/variance.zig");
const Cache = @import("../types/solve/root.zig").Cache;
const Way = variance.Way;
const T = ty.Term;
const array_hash_map = std.array_hash_map;

/// `long` can be a type parameter as well.
pub const Edge = struct { long: T, short: T };

/// `sig` with its bound lifetimes open: any at all if `rigid`, otherwise to be chosen.
pub fn open(table: *infer.Table, sig: T, count: u32, rigid: bool) !T {
    if (count == 0) return sig;
    var buf: [16]ty.Arg = undefined;
    const args = if (count <= buf.len) buf[0..count] else try table.a.alloc(ty.Arg, count);
    defer if (count > buf.len) table.a.free(args);
    const universe = if (rigid) try table.enter() else 0;
    for (args, 0..) |*arg, i| arg.* = .of(.region, if (rigid)
        try table.ts.make(.{ .re_placeholder = .{ .universe = universe, .index = @intCast(i) } })
    else
        try table.fresh(.region, .general));
    return fold.open(table.ts, sig, try table.ts.list(args));
}

pub fn Relation(comptime Q: type) type {
    return struct {
        const S = @This();
        table: *infer.Table,
        q: Q,
        cache: *Cache,
        edges: array_hash_map.Auto(Edge, void) = .empty,

        pub fn deinit(s: *S) void {
            s.edges.deinit(s.table.a);
        }

        /// Whether a function with the types `x` serves where one with the types `y` is called,
        /// once each of `edges` holds.
        pub fn function(s: *S, x: ty.List, y: ty.List, depth: usize) anyerror!bool {
            const given = s.table.ts.items(x);
            const wanted = s.table.ts.items(y);
            if (given.len != wanted.len) return false;
            for (given, wanted, 1..) |a, b, i| {
                if (!try s.relate(a.term(), b.term(), if (i == given.len) .co else .contra, depth)) return false;
            }
            return true;
        }

        pub fn same(s: *S, x: T, y: T) !bool {
            return s.relate(x, y, .exact, 0);
        }

        /// `subject`, a lifetime or a type parameter, outlives the lifetime `bound`.
        pub fn longer(s: *S, subject: T, bound: T) !void {
            const edge: Edge = .{ .long = s.table.shallow(subject), .short = s.table.shallow(bound) };
            if (edge.long != edge.short and edge.long != T.err and edge.short != T.err) {
                try s.edges.put(s.table.a, edge, {});
            }
        }

        fn lists(s: *S, x: ty.List, y: ty.List, depth: usize) !bool {
            const left = s.table.ts.items(x);
            const right = s.table.ts.items(y);
            if (left.len != right.len) return false;
            for (left, right) |a, b| {
                if (a.sort != b.sort or !try s.relate(a.term(), b.term(), .exact, depth)) return false;
            }
            return true;
        }

        fn pointer(s: *S, x: @FieldType(ty.Kind, "fn_ptr"), y: @FieldType(ty.Kind, "fn_ptr"), depth: usize) !bool {
            const ts = s.table.ts;
            const wanted = ts.get(try open(s.table, y.sig, y.regions, true)).sig;
            const given = ts.get(try open(s.table, x.sig, x.regions, false)).sig;
            return given.abi == wanted.abi and
                std.meta.eql(given.flags, wanted.flags) and
                try s.function(given.tys, wanted.tys, depth);
        }

        fn object(s: *S, x: @FieldType(ty.Kind, "dynamic"), y: @FieldType(ty.Kind, "dynamic"), depth: usize) !bool {
            const wanted = try open(s.table, y.preds, y.regions, true);
            return s.lists(try open(s.table, x.preds, x.regions, false), wanted, depth);
        }

        fn relate(s: *S, left: T, right: T, w: Way, above: usize) anyerror!bool {
            if (above == ty.nesting_limit) return error.RelationOverflow;
            const depth = above + 1;
            const ts = s.table.ts;
            const x = s.table.shallow(left);
            const y = s.table.shallow(right);
            if (x == y or w == .unused or x == T.err or y == T.err) return true;
            const p = ts.get(x);
            const k = ts.get(y);
            if (ty.isRegion(p) and ty.isRegion(k)) {
                if (@backingInt(w) & 1 != 0) try s.edges.put(s.table.a, .{ .long = x, .short = y }, {});
                if (@backingInt(w) & 2 != 0) try s.edges.put(s.table.a, .{ .long = y, .short = x }, {});
                return true;
            }
            if (p == .infer or k == .infer or p == .ct_infer or k == .ct_infer) {
                s.table.bind(x, y) catch |err| return if (infer.mismatch(err)) false else err;
                return true;
            }
            if (std.meta.activeTag(p) != std.meta.activeTag(k)) return false;
            switch (p) {
                .ref => |r| {
                    if (r.mutability != k.ref.mutability or !try s.relate(r.region, k.ref.region, w, depth)) {
                        return false;
                    }
                    return s.relate(r.ty, k.ref.ty, if (r.mutability == .mut) .exact else w, depth);
                },
                .ptr => |r| return r.mutability == k.ptr.mutability and
                    try s.relate(r.ty, k.ptr.ty, if (r.mutability == .mut) .exact else w, depth),
                .slice => |v| return s.relate(v.elem, k.slice.elem, w, depth),
                .array => |v| return try s.relate(v.elem, k.array.elem, w, depth) and
                    try s.relate(v.len, k.array.len, .exact, depth),
                .tuple => |v| {
                    const a = ts.items(v.elems);
                    const b = ts.items(k.tuple.elems);
                    if (a.len != b.len) return false;
                    for (a, b) |i, j| if (!try s.relate(i.term(), j.term(), w, depth)) return false;
                    return true;
                },
                .adt => |v| {
                    if (v.def != k.adt.def) return false;
                    const ways = try variance.of(s.table.a, ts, s.q, s.cache, v.def);
                    const a = ts.items(v.args);
                    const b = ts.items(k.adt.args);
                    if (a.len != b.len) return false;
                    for (a, b, 0..) |i, j, n| {
                        // An unused type is still another type; only its lifetimes are free.
                        const way = if (i.sort != .region and ways.at(n) == .unused) .exact else w.of(ways.at(n));
                        if (i.sort != j.sort or !try s.relate(i.term(), j.term(), way, depth)) return false;
                    }
                    return true;
                },
                .fn_ptr => |v| return (@backingInt(w) & 1 == 0 or try s.pointer(v, k.fn_ptr, depth)) and
                    (@backingInt(w) & 2 == 0 or try s.pointer(k.fn_ptr, v, depth)),
                .dynamic => |v| return try s.relate(v.region, k.dynamic.region, w, depth) and
                    (@backingInt(w) & 1 == 0 or try s.object(v, k.dynamic, depth)) and
                    (@backingInt(w) & 2 == 0 or try s.object(k.dynamic, v, depth)),
                .exists_trait => |v| return v.trait == k.exists_trait.trait and
                    try s.lists(v.args, k.exists_trait.args, depth),
                .exists_projection => |v| return v.def == k.exists_projection.def and
                    try s.lists(v.args, k.exists_projection.args, depth) and
                    v.term.sort == k.exists_projection.term.sort and
                    try s.relate(
                        v.term.term(),
                        k.exists_projection.term.term(),
                        .exact,
                        depth,
                    ),
                .alias => |v| return v.kind == k.alias.kind and
                    v.def == k.alias.def and
                    try s.lists(v.args, k.alias.args, depth),
                .ct_unevaluated => |v| return v.def == k.ct_unevaluated.def and
                    try s.lists(v.args, k.ct_unevaluated.args, depth) or
                    try @import("inline_const.zig").equivalent(s.q, x, y),
                inline .fn_def, .closure, .coroutine, .coroutine_closure => |v, tag| {
                    const other = @field(k, @tagName(tag));
                    return v.def == other.def and try s.lists(v.args, other.args, depth);
                },
                .pattern => |v| return v.kind == k.pattern.kind and try s.relate(v.ty, k.pattern.ty, w, depth) and
                    try s.relate(
                        v.start,
                        k.pattern.start,
                        .exact,
                        depth,
                    ) and try s.relate(v.end, k.pattern.end, .exact, depth) and
                    v.alternatives == k.pattern.alternatives,
                // Each is one interned term, and those two differ.
                .prim,
                .arbitrary_int,
                .foreign,
                .param,
                .placeholder,
                .exists_auto,
                .ct_param,
                .ct_int,
                .ct_tree,
                .ct_str,
                => return false,
                .infer, .ct_infer, .err => unreachable,
                .re_infer, .re_static, .re_erased, .re_param, .re_bound, .re_placeholder => return false,
                .list,
                .sig,
                .is_trait,
                .is_projection,
                .outlives_region,
                .outlives_ty,
                .const_has_type,
                .each_field,
                .const_holds,
                => return error.UnexpectedItemType,
            }
        }

        /// Null when some choice of the open lifetimes makes every edge hold, given `known`.
        /// Otherwise rustc's code: it tells a lifetime that was open from two that are fixed.
        pub fn refusal(s: *S, known: []const Edge) !?[]const u8 {
            const a = s.table.a;
            // A proof since then can have chosen some of them.
            var chosen: @TypeOf(s.edges) = .empty;
            for (s.edges.keys()) |e| {
                try chosen.put(a, .{ .long = s.table.shallow(e.long), .short = s.table.shallow(e.short) }, {});
            }
            s.edges.deinit(a);
            s.edges = chosen;
            // An open lifetime that has to outlive one of a binder further in is `'static`.
            var i: usize = 0;
            while (i < s.edges.count()) : (i += 1) {
                const from = s.edges.keys()[i].long;
                if (!s.free(from)) continue;
                var seen: array_hash_map.Auto(T, void) = .empty;
                defer seen.deinit(a);
                try s.reach(&seen, from);
                for (seen.keys()) |to| switch (s.table.ts.get(to)) {
                    .re_placeholder => |p| if (s.table.universeOf(from) < p.universe)
                        try s.edges.put(a, .{ .long = from, .short = .re_static }, {}),
                    else => {},
                };
            }
            for (0..s.edges.count()) |n| {
                const from = s.edges.keys()[n].long;
                if (s.free(from)) continue;
                var seen: array_hash_map.Auto(T, void) = .empty;
                defer seen.deinit(a);
                try s.reach(&seen, from);
                for (seen.keys()) |to| if (!s.free(to) and !try s.follows(known, from, to))
                    return if (s.table.ts.tag(from) == .param)
                        if (to == T.re_static) "E0310" else "E0309"
                    else if (s.edges.contains(.{ .long = from, .short = to }))
                        "E0478"
                    else
                        "E0803";
            }
            return null;
        }

        fn free(s: *S, r: T) bool {
            return s.table.ts.tag(r) == .re_infer;
        }

        fn reach(s: *S, seen: *array_hash_map.Auto(T, void), from: T) !void {
            try seen.put(s.table.a, from, {});
            var i: usize = 0;
            while (i < seen.count()) : (i += 1) {
                for (s.edges.keys()) |e| if (e.long == seen.keys()[i]) try seen.put(s.table.a, e.short, {});
            }
        }

        fn follows(s: *S, known: []const Edge, from: T, to: T) !bool {
            var seen: array_hash_map.Auto(T, void) = .empty;
            defer seen.deinit(s.table.a);
            try seen.put(s.table.a, from, {});
            var i: usize = 0;
            while (i < seen.count()) : (i += 1) {
                const at = seen.keys()[i];
                if (at == to or at == T.re_static) return true;
                for (known) |e| if (e.long == at) try seen.put(s.table.a, e.short, {});
            }
            return false;
        }
    };
}
