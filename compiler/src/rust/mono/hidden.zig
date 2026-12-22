//! What a trait's method hides with `impl Trait` is what the method that `Self` selects returns there.
const std = @import("std");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const query = @import("../types/query.zig");
const solving = @import("../types/mod.zig");
const Def = @import("../ids.zig").Def;
const T = ty.Ty;

/// The type behind the opaque type `def` of `method`, which a trait declares. `args` hold no parameter.
pub fn find(queue: anytype, method: Def, def: Def, args: T) anyerror!T {
    const ts = queue.ts;
    const key = try ts.make(.{ .alias = .{ .kind = .opaque_, .def = def, .args = args } });
    if (queue.hidden.get(key)) |known| return known;
    const own = try query.front(queue.q, ts, method, args);
    var infer = solving.infer.Table.init(queue.scratch, ts);
    defer infer.deinit();
    infer.erased = true;
    var solver = solving.solve.Solver(@TypeOf(queue.q)).init(queue.q, &infer, &queue.solve_cache, T.no_args);
    const selected = try @import("dispatch.zig").implementing(queue, &solver, method, own);
    const value = if (selected.def == method) value: {
        _ = try queue.checkedBody(method);
        break :value try queue.normalized(try @import("../body/stored.zig").hides(queue.q, method, def), args);
    } else value: {
        var walk: Walk(@TypeOf(queue)) = .{ .queue = queue, .method = method, .args = args };
        defer walk.found.deinit(queue.scratch);
        const declared = try output(ts, (try queue.q.signature(method)).sig);
        const returned = try output(ts, (try queue.q.signature(selected.def)).sig);
        try walk.pair(declared, try queue.normalized(returned, selected.args));
        break :value try walk.behind(def);
    };
    try queue.hidden.put(queue.a, key, value);
    return value;
}

fn output(ts: ty.Types, sig: T) !T {
    const tys = ts.items(ts.get(try fold.eraseAll(ts, sig)).sig.tys);
    return tys[tys.len - 1].term();
}

/// What the trait's method declares beside what the impl's method returns.
fn Walk(comptime Queue: type) type {
    return struct {
        const S = @This();
        queue: Queue,
        method: Def,
        args: T,
        found: std.ArrayList(struct { def: Def, hidden: T, value: T }) = .empty,

        fn pair(s: *S, declared: T, value: T) anyerror!void {
            const ts = s.queue.ts;
            if (!ts.flags(declared).has_alias) return;
            if (ts.tag(declared) == .alias) {
                const alias = ts.get(declared).alias;
                if (alias.kind == .opaque_ and query.definer(s.queue.q, alias.def) == s.method)
                    try s.found.append(s.queue.scratch, .{ .def = alias.def, .hidden = declared, .value = value });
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
        fn behind(s: *S, def: Def) anyerror!T {
            const ts = s.queue.ts;
            var i: usize = 0;
            while (true) : (i += 1) {
                if (i == s.found.items.len) return error.GapOpaqueDefinition;
                const x = s.found.items[i];
                if (x.def == def) return x.value;
                for (try s.queue.q.itemBounds(x.def)) |raw| {
                    const bound = try fold.eraseAll(ts, raw);
                    if (ts.tag(bound) != .is_projection) continue;
                    const p = ts.get(bound).is_projection;
                    if (p.term.sort != .ty or !ts.flags(p.term.term()).has_alias) continue;
                    const named = try ts.make(.{ .alias = .{ .kind = .projection, .def = p.def, .args = p.args } });
                    // The hidden type itself would answer with this same bound.
                    const known = try (Known{ .ts = ts, .hidden = x.hidden, .value = x.value }).visit(named);
                    try s.pair(p.term.term(), try s.queue.normalized(known, s.args));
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
            var list: List = .{ .a = s.queue.scratch };
            _ = try fold.mapChildren(s.queue.ts, t, &list);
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
