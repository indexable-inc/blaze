//! What a trait's method hides with `impl Trait` is what the method that `Self` selects returns there.
const std = @import("std");
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const query = @import("query.zig");
const Def = @import("../ids.zig").Def;
const T = ty.Ty;

/// The type behind the opaque type `def` of `method`, which a trait declares. Null where only its bounds are known.
pub fn find(s: anytype, method: Def, def: Def, args: T) anyerror!?T {
    const Solver = std.meta.Child(@TypeOf(s));
    const Context = struct {
        ts: ty.Types,
        q: @TypeOf(s.q),
        scratch: std.mem.Allocator,
        s: *Solver,

        /// Without arguments `t` is in the caller's own parameters.
        pub fn normalized(c: @This(), t: T, with: T) anyerror!T {
            var out = try c.s.asCompared(if (with == T.no_args) t else try fold.subst(c.ts, t, with));
            if ((try c.s.normalize(&out)).status != .yes) return error.AmbiguousImpl;
            return out;
        }
    };
    const own = try query.front(s.q, s.ts, method, args);
    const from = try s.provider(method, own) orelse return null;
    const context: Context = .{ .ts = s.ts, .q = s.q, .scratch = s.table.a, .s = s };
    if (from.def == method) return try context.normalized(try s.q.revealed(def), args);
    var walk: Walk(Context) = .{ .context = context, .method = method, .args = args };
    defer walk.found.deinit(context.scratch);
    const declared = try output(s.ts, (try s.q.signature(method)).sig);
    const returned = try output(s.ts, (try s.q.signature(from.def)).sig);
    try walk.pair(declared, try context.normalized(returned, from.args));
    return try walk.behind(def);
}

pub fn output(ts: ty.Types, sig: T) !T {
    const tys = ts.items(ts.field(try fold.forCode(ts, sig), .sig, .tys));
    return tys[tys.len - 1].term();
}

/// What the trait's method declares beside what the impl's method returns.
/// `Context` has the types, the queries, an allocator and `normalized`.
pub fn Walk(comptime Context: type) type {
    return struct {
        const S = @This();
        context: Context,
        method: Def,
        args: T,
        found: std.ArrayList(struct { def: Def, hidden: T, value: T }) = .empty,

        pub fn pair(s: *S, declared: T, value: T) anyerror!void {
            const ts = s.context.ts;
            if (!ts.flags(declared).has_alias) return;
            if (ts.tag(declared) == .alias) {
                const alias = ts.get(declared).alias;
                if (alias.kind == .opaque_ and query.definer(s.context.q, alias.def) == s.method)
                    try s.found.append(s.context.scratch, .{ .def = alias.def, .hidden = declared, .value = value });
                // A projection says nothing about a type inside it.
                return;
            }
            if (ts.tag(declared) != ts.tag(value)) return error.InvalidHiddenType;
            const a = try s.children(declared);
            const b = try s.children(value);
            if (a.len != b.len) return error.InvalidHiddenType;
            for (a, b) |x, y| try s.pair(x, y);
        }

        /// One that the output does not hold stands in a bound of one that it does: `impl Iterator<Item = impl Debug>`.
        pub fn behind(s: *S, def: Def) anyerror!T {
            const ts = s.context.ts;
            var i: usize = 0;
            while (true) : (i += 1) {
                if (i == s.found.items.len) return error.GapOpaqueDefinition;
                const x = s.found.items[i];
                if (x.def == def) return x.value;
                for (try s.context.q.itemBounds(x.def)) |raw| {
                    const bound = try fold.forCode(ts, raw);
                    if (ts.tag(bound) != .is_projection) continue;
                    const p = ts.get(bound).is_projection;
                    if (p.term.sort != .ty or !ts.flags(p.term.term()).has_alias) continue;
                    const named = try ts.make(.{ .alias = .{ .kind = .projection, .def = p.def, .args = p.args } });
                    // The hidden type itself would answer with this same bound. Its value is in the caller's
                    // parameters.
                    const known = try (Known{
                        .ts = ts,
                        .hidden = try fold.subst(ts, x.hidden, s.args),
                        .value = x.value,
                    }).visit(try fold.subst(ts, named, s.args));
                    try s.pair(p.term.term(), try s.context.normalized(known, .no_args));
                }
            }
        }

        fn children(s: *S, t: T) ![]const T {
            const List = struct {
                a: std.mem.Allocator,
                out: std.ArrayList(T) = .empty,

                pub fn visit(l: *@This(), x: T) anyerror!T {
                    try l.out.append(l.a, x);
                    return x;
                }
            };
            var list: List = .{ .a = s.context.scratch };
            _ = try fold.mapChildren(s.context.ts, t, &list);
            return list.out.items;
        }
    };
}

const Known = struct {
    ts: ty.Types,
    hidden: T,
    value: T,

    pub fn visit(k: Known, t: T) anyerror!T {
        if (t == k.hidden) return k.value;
        return if (k.ts.flags(t).has_alias) fold.mapChildren(k.ts, t, k) else t;
    }
};
