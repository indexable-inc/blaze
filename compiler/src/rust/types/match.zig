//! One-way matching of an impl header against a goal. It agrees with
//! relate.eq on fresh variables, but writes no term, variable or undo entry.
//! `unsure` means only unification can tell: the goal would learn something.
const std = @import("std");
const ty = @import("ty.zig");
const infer = @import("infer.zig");
const Table = infer.Table;
const Term = ty.Term;
const Arg = ty.Arg;

pub const Answer = enum(u2) {
    yes,
    unsure,
    no,

    fn also(a: Answer, b: Answer) Answer {
        return @fromBackingInt(@max(@backingInt(a), @backingInt(b)));
    }
};

/// `bound[i]` is parameter i of the pattern; the caller clears it to null.
pub fn header(table: *const Table, pattern: Term, goal: Term, bound: []?Arg) Answer {
    return visit(table, pattern, goal, bound, 0);
}

fn visit(table: *const Table, declared: Term, right: Term, bound: []?Arg, depth: u32) Answer {
    if (depth == 64) return .unsure;
    const p = if (table.erased and declared == Term.re_static) Term.re_erased else declared;
    const ts = table.ts;
    const g = table.shallow(right);
    const pf = ts.flags(p);
    const gf = ts.flags(g);
    if (!pf.has_param) {
        if (p == g) return .yes;
        if (!pf.has_alias and !pf.has_err and !gf.has_err and !gf.has_infer and !(table.erased and pf.has_region and p != Term.re_erased)) return .no;
    }
    // Unification accepts an error without learning from it: a parameter
    // that met only errors stays open.
    if (g == Term.err) return .yes;
    const pk = ts.get(p);
    const gk = ts.get(g);
    switch (pk) {
        inline .param, .re_param, .ct_param => |v, k| {
            const sort: ty.Sort = switch (k) {
                .param => .ty,
                .re_param => .region,
                else => .const_,
            };
            if (v.index >= bound.len) return .unsure;
            const slot = &bound[v.index];
            const old = slot.* orelse {
                // A region bound inside the goal cannot leave its binder.
                if (gf.outer != 0) return .no;
                slot.* = .of(sort, g);
                return .yes;
            };
            if (old.term() == g) return .yes;
            const of = ts.flags(old.term());
            return if (of.has_infer or of.has_err or gf.has_infer or gf.has_err) .unsure else .no;
        },
        .err => return .yes,
        // `[T; 4 - 1]`: only evaluation says which types it covers.
        .alias, .ct_unevaluated => return .unsure,
        else => {},
    }
    switch (gk) {
        .infer => |v| return if (infer.accepts(v.kind, pk)) .unsure else .no,
        .re_infer, .ct_infer => return .unsure,
        else => {},
    }
    // An instance's types lost their binders' lifetimes. The comparison knows whether this is one.
    if (table.erased and pk == .re_bound and g == Term.re_erased) return .unsure;
    if (std.meta.activeTag(pk) != std.meta.activeTag(gk)) return .no;
    var out: Answer = .yes;
    switch (pk) {
        .prim => return .no,
        .list => |args| {
            if (args.len != gk.list.len) return .no;
            for (args, gk.list) |u, v| {
                if (u.sort != v.sort) return .no;
                out = out.also(visit(table, u.term(), v.term(), bound, depth + 1));
                if (out == .no) return .no;
            }
        },
        inline else => |x, k| {
            const y = @field(gk, @tagName(k));
            const names = comptime std.meta.fieldNames(@TypeOf(x));
            // Plain words first: they cost nothing and refuse most often.
            inline for (names) |name| {
                const u = @field(x, name);
                if (@TypeOf(u) != Term and @TypeOf(u) != Arg and !std.meta.eql(u, @field(y, name))) return .no;
            }
            inline for (names) |name| {
                const u = @field(x, name);
                const v = @field(y, name);
                if (@TypeOf(u) == Term) {
                    out = out.also(visit(table, u, v, bound, depth + 1));
                } else if (@TypeOf(u) == Arg) {
                    if (u.sort != v.sort) return .no;
                    out = out.also(visit(table, u.term(), v.term(), bound, depth + 1));
                }
                if (out == .no) return .no;
            }
        },
    }
    return out;
}

/// Whether no arguments for the parameters of two impl headers, each with its
/// own, can make them equal. Reads terms only. Regions never decide it, and a
/// repeated parameter, projection or error leaves it to unification.
pub fn apart(ts: ty.Types, a: Term, b: Term) bool {
    return differ(ts, a, b, 0);
}

fn differ(ts: ty.Types, a: Term, b: Term, depth: u32) bool {
    if (a == b or depth == 64) return false;
    const x = ts.get(a);
    const y = ts.get(b);
    for ([_]ty.Kind{ x, y }) |k| switch (k) {
        .param, .ct_param, .infer, .ct_infer, .alias, .ct_unevaluated, .err => return false,
        .re_param, .re_infer, .re_static, .re_erased, .re_bound, .re_placeholder => return false,
        else => {},
    };
    if (std.meta.activeTag(x) != std.meta.activeTag(y)) return true;
    switch (x) {
        .prim => return true,
        .list => |args| {
            if (args.len != y.list.len) return true;
            for (args, y.list) |u, v| if (u.sort != v.sort or differ(ts, u.term(), v.term(), depth + 1)) return true;
        },
        inline else => |u, k| {
            const v = @field(y, @tagName(k));
            const names = comptime std.meta.fieldNames(@TypeOf(u));
            inline for (names) |name| {
                const f = @field(u, name);
                if (@TypeOf(f) != Term and @TypeOf(f) != Arg and !std.meta.eql(f, @field(v, name))) return true;
            }
            inline for (names) |name| {
                const f = @field(u, name);
                const g = @field(v, name);
                if (@TypeOf(f) == Term) {
                    if (differ(ts, f, g, depth + 1)) return true;
                } else if (@TypeOf(f) == Arg) {
                    if (f.sort != g.sort or differ(ts, f.term(), g.term(), depth + 1)) return true;
                }
            }
        },
    }
    return false;
}

/// Four 16-bit lanes: the heads of the first three arguments, and of the
/// first child of the first. A zero lane may be anything.
pub const Shape = packed struct(u64) {
    lanes: u64 = 0,
    const low: u64 = 0x0001_0001_0001_0001;

    pub fn of(table: *const Table, args: Term) Shape {
        const items = table.ts.items(args);
        var out: u64 = 0;
        for (items[0..@min(items.len, 3)], 0..) |arg, i| out |= @as(u64, head(table, arg.term())) << @intCast(16 * i);
        if (items.len != 0) if (child(table.ts, table.shallow(items[0].term()))) |t| {
            out |= @as(u64, head(table, t)) << 48;
        };
        return .{ .lanes = out };
    }

    /// Every used lane is odd, so its low bit says that it is used.
    pub inline fn excludes(a: Shape, b: Shape) bool {
        const both = a.lanes & b.lanes & low;
        return (a.lanes ^ b.lanes) & (both *% 0xffff) != 0;
    }

    fn head(table: *const Table, t: Term) u16 {
        const ts = table.ts;
        const k = ts.get(table.shallow(t));
        var h: u64 = @backingInt(std.meta.activeTag(k)) + 1;
        switch (k) {
            .param, .re_param, .ct_param, .infer, .re_infer, .ct_infer, .err, .alias, .ct_unevaluated => return 0,
            .prim => |p| h = mix(h, @backingInt(p)),
            .list => |l| h = mix(h, l.len),
            .tuple => |x| h = mix(h, ts.items(x.elems).len),
            inline else => |x| inline for (comptime std.meta.fieldNames(@TypeOf(x))) |name| {
                const v = @field(x, name);
                if (@TypeOf(v) != Term and @TypeOf(v) != Arg) h = mix(h, @as([1]u32, @bitCast(v))[0]);
            },
        }
        return @truncate((h >> 48) | 1);
    }

    fn mix(h: u64, v: u64) u64 {
        return ((h ^ v) *% 0x9e3779b97f4a7c15) ^ (h >> 29);
    }

    fn child(ts: ty.Types, t: Term) ?Term {
        return switch (ts.get(t)) {
            .adt => |x| for (ts.items(x.args)) |arg| {
                if (arg.sort == .ty) break arg.term();
            } else null,
            .ref => |x| x.ty,
            .ptr => |x| x.ty,
            .slice => |x| x.elem,
            .array => |x| x.elem,
            .tuple => |x| if (ts.items(x.elems).len != 0) ts.items(x.elems)[0].term() else null,
            else => null,
        };
    }
};

test "rust.types.match headers bind like unification and shapes never exclude a match" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const local = try t.allocator.create(ty.Types.Local);
    defer t.allocator.destroy(local);
    try local.init(t.allocator);
    defer local.deinit();
    const ts: ty.Types = .{ .global = global, .local = local };
    var table = Table.init(t.allocator, ts);
    defer table.deinit();
    const fold = @import("fold.zig");
    const relate = @import("relate.zig");
    var prng = std.Random.DefaultPrng.init(7);
    const r = prng.random();
    const Gen = struct {
        ts: ty.Types,
        r: std.Random,
        vars: []const Term,
        params: bool,
        fn make(g: @This(), depth: u32) anyerror!Term {
            const defs = [_]@import("../ids.zig").Def{ .fromRaw(5), .fromRaw(9) };
            return switch (g.r.uintLessThan(u8, if (depth == 0) 5 else 13)) {
                0 => .prim(.u8),
                1 => .prim(.f32),
                2, 3 => if (g.params) try g.ts.make(.{ .param = .{ .index = g.r.uintLessThan(u32, 3), .name = .empty } }) else if (g.vars.len != 0) g.vars[g.r.uintLessThan(usize, g.vars.len)] else .unit,
                4 => if (g.r.uintLessThan(u8, 12) == 0) .err else .prim(.str),
                5, 6 => try g.ts.make(.{ .ref = .{ .region = if (g.r.boolean()) .re_static else .re_erased, .ty = try g.make(depth - 1), .mutability = if (g.r.boolean()) .mut else .not } }),
                7 => try g.ts.make(.{ .slice = .{ .elem = try g.make(depth - 1) } }),
                8, 9 => try g.ts.make(.{ .tuple = .{ .elems = try g.ts.list(&.{ .of(.ty, try g.make(depth - 1)), .of(.ty, try g.make(depth - 1)) }) } }),
                10 => try g.ts.make(.{ .alias = .{ .kind = .projection, .def = defs[0], .args = try g.ts.list(&.{.of(.ty, try g.make(depth - 1))}) } }),
                else => try g.ts.make(.{ .adt = .{ .def = defs[g.r.uintLessThan(usize, 2)], .args = try g.ts.list(&.{.of(.ty, try g.make(depth - 1))}) } }),
            };
        }
    };
    const vars = [_]Term{ try table.fresh(.ty, .general), try table.fresh(.ty, .int), try table.fresh(.ty, .float) };
    var seen: [3]usize = @splat(0);
    var excluded: usize = 0;
    var separate: usize = 0;
    for (0..40_000) |i| {
        const pg: Gen = .{ .ts = ts, .r = r, .vars = &.{}, .params = true };
        const gg: Gen = .{ .ts = ts, .r = r, .vars = if (i % 2 == 0) &.{} else &vars, .params = false };
        const pattern = try ts.list(&.{ .of(.ty, try pg.make(2)), .of(.ty, try pg.make(1)) });
        // Half of the goals are instances, with a chance that one part differs.
        const goal = if (i % 3 == 0) try ts.list(&.{ .of(.ty, try gg.make(2)), .of(.ty, try gg.make(1)) }) else try fold.subst(ts, pattern, try ts.list(&.{ .of(.ty, try gg.make(1)), .of(.ty, try gg.make(1)), .of(.ty, try gg.make(0)) }));
        var bound: [3]?Arg = @splat(null);
        const answer = header(&table, pattern, goal, &bound);
        seen[@backingInt(answer)] += 1;
        const snap = table.snapshot();
        defer table.rollback(snap);
        var fresh: [3]Arg = undefined;
        for (&fresh) |*v| v.* = .of(.ty, try table.fresh(.ty, .general));
        const real = try relate.eq(&table, try fold.subst(ts, pattern, try ts.list(&fresh)), goal);
        if (Shape.of(&table, pattern).excludes(Shape.of(&table, goal))) {
            excluded += 1;
            try t.expect(!real);
        }
        const other = try ts.list(&.{ .of(.ty, try pg.make(2)), .of(.ty, try pg.make(1)) });
        if (apart(ts, pattern, other)) {
            separate += 1;
            var theirs: [3]Arg = undefined;
            for (&theirs) |*v| v.* = .of(.ty, try table.fresh(.ty, .general));
            const left = try fold.subst(ts, pattern, try ts.list(&theirs));
            for (&theirs) |*v| v.* = .of(.ty, try table.fresh(.ty, .general));
            try t.expect(!try relate.eq(&table, left, try fold.subst(ts, other, try ts.list(&theirs))));
        }
        switch (answer) {
            .unsure => {},
            .no => try t.expect(!real),
            .yes => {
                try t.expect(real);
                for (bound, fresh) |b, v| if (b) |x| try t.expectEqual(try table.resolve(x.term()), try table.resolve(v.term()));
            },
        }
    }
    for (seen) |n| try t.expect(n > 100);
    try t.expect(excluded > 1000);
    try t.expect(separate > 1000);
}
