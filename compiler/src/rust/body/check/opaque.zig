//! Reveal return-position opaques only inside their defining body. Instantiating
//! an item at a call site must preserve its nominal alias.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const T = ty.Term;
const Alias = @FieldType(ty.Kind, "alias");

pub fn output(c: anytype, result: T, is_async: bool) anyerror!T {
    if (!is_async and !c.ts.flags(result).has_alias) return result;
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

/// A type as the body declares it, its constants and associated types computed.
pub fn declared(c: anytype, t: T) !T {
    if (!c.ts.flags(t).has_alias) return t;
    var walk: Reveal(@TypeOf(c)) = .{ .c = c, .reveal = false };
    defer walk.cache.deinit(c.a);
    const calls = @import("calls.zig");
    var value = try walk.visit(t);
    var s = @import("../../types/solve/root.zig").Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    const mark = c.table.owed.items.len;
    defer calls.place(c, mark, c.b.value);
    // What only a bound knows stays an alias.
    return switch ((try s.normalize(&value)).status) {
        .yes => fold.erase(c.ts, value),
        .no, .ambiguous => value,
        .overflow => error.ObligationOverflow,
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
            if (w.reveal and k == .alias and k.alias.kind == .opaque_ and c.q.parent(k.alias.def) == c.b.owner)
                return w.define(t, k.alias);
            const v = try fold.mapChildren(c.ts, t, w);
            try w.cache.put(c.a, t, v);
            return v;
        }

        fn define(w: *Self, t: T, a: Alias) anyerror!T {
            const c = w.c;
            const hidden = try c.fresh(.general);
            // Every bound mentions its own subject. Install the replacement
            // first so all occurrences (including nested projections) agree.
            try w.cache.put(c.a, t, hidden);
            try c.hidden.append(c.a, .{ .def = a.def, .ty = hidden });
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

test "rust.body opaque signatures stay nominal while hidden types must prove bounds" {
    const rust = @import("../../mod.zig");
    const Symbols = @import("../../symbols.zig").Symbols;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const fixture = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\#[lang="sized"] trait S {}
            \\trait M {}
            \\impl M for bool {}
            \\fn good() -> impl M { true }
            \\fn bad() -> impl M { 1i32 }
            \\#[lang="pin"] struct Holder<T>(T);
            \\#[lang="Context"] struct Task;
            \\enum Step { #[lang="Ready"] Done(bool), #[lang="Pending"] Wait }
            \\#[lang="into_future"] fn start(x:bool)->bool { x }
            \\#[lang="poll"] fn advance(x: Holder<&mut bool>, t:&mut Task)->Step { loop{} }
            \\fn suspended() { let f = async |x: bool| x.await; }
            \\enum Route { #[lang="Continue"] Value(u32), #[lang="Break"] Stop(u32) }
            \\#[lang="branch"] fn branch_out(x:u32)->Route {loop{}}
            \\#[lang="from_output"] fn done(x:u32)->u8 {loop{}}
            \\#[lang="from_residual"] fn residual(x:u32)->u8 {loop{}}
            \\fn routed(x:u32)->(u8,u8) { (try { x? },0) }
            ;
        }
    };
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "lib.rs", .read = fixture.read, .edition = .rust2024 });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    var checked: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .fn_ or q.langOf(d) != null) continue;
        const b = try @import("../lower/mod.zig").lower(a, &names, d, symbols);
        const result = try @import("mod.zig").check(a, ts, &q, &b, .rust2024);
        if (std.mem.eql(u8, q.text(q.name(d)), "routed")) {
            try t.expectEqual(0, result.faults.len);
            for (b.exprs) |node| if (node == .return_) return error.ResidualEscapedTryBlock;
            checked += 1;
            continue;
        }
        if (std.mem.eql(u8, q.text(q.name(d)), "suspended")) {
            try t.expectEqual(0, result.faults.len);
            try t.expectEqual(1, result.closures.len);
            const cl = result.closures[0];
            try t.expectEqual(T.bool, cl.return_ty);
            const run = ts.items(ts.get(cl.signature.sig).sig.tys);
            try t.expectEqual(cl.def, ts.get(run[1].term()).coroutine.def);
            checked += 1;
            continue;
        }
        const sig = ts.get((try q.signature(d)).sig).sig;
        const alias = ts.get(ts.items(sig.tys)[0].term()).alias;
        try t.expect(alias.kind == .opaque_);
        if (std.mem.eql(u8, q.text(q.name(d)), "bad")) {
            try t.expectEqual(1, result.faults.len);
            try t.expect(result.faults[0].code == .unsatisfied_bound);
            try t.expectEqual(0, result.opaque_defs.len);
        } else {
            try t.expectEqual(0, result.faults.len);
            try t.expectEqual(1, result.opaque_defs.len);
            try t.expectEqual(alias.def, result.opaque_defs[0].def);
            try t.expectEqual(T.bool, result.opaque_defs[0].ty);
        }
        checked += 1;
    }
    try t.expectEqual(4, checked);
}
