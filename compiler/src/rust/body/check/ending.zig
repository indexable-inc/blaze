//! The signature precedes flow. Collect errors from bindings still owned on
//! some exit, including an old value replaced by assignment.
const std = @import("std");
const h = @import("../hir.zig");
const ty = @import("../../types/ty.zig");
const error_set = @import("../../items/error_set.zig");
const Visit = @import("../passes/mod.zig").Visit;
const T = ty.Term;
const E = h.Expr;

pub fn collect(c: anytype) !void {
    if (comptime @typeInfo(@TypeOf(c.q)) != .pointer) return;
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return;
    if (c.b.edition != .blaze2027 or c.q.lang(.end) == null or !c.q.db.indexed) return;
    const owner = c.b.owner;
    const kind = c.q.kind(owner);
    if (kind != .fn_ and kind != .assoc_fn and kind != .static) return;
    var solver = @import("../../types/solve/root.zig").Solver(@TypeOf(c.q)).init(
        c.q,
        &c.table,
        c.cache,
        try @import("calls.zig").environment(c),
    );
    var walk: Walk = .{};
    var parts: @import("../../types/ending.zig").Parts = .{};
    if (kind == .static) {
        const row = try parts.get(&solver, try c.table.resolve(c.output), 0);
        for (row.errors) |err| if (err != T.never) return c.fault(c.b.value, .fallible_static, err, c.output);
        return;
    }
    for (c.local_ty, c.b.locals, 0..) |raw, info, index| {
        const t = try c.table.resolve(raw);
        const errors = (try parts.get(&solver, t, 0)).errors;
        if (errors.len == 0 or (errors.len == 1 and errors[0] == T.never)) continue;
        if (info.kind == .self) {
            if (c.q.parent(owner)) |p| {
                if (c.q.kind(p) == .impl) {
                    if ((try c.q.impl(p)).trait) |tr| if (tr.def == c.q.lang(.end)) continue;
                }
            }
        }
        walk.local = @fromBackingInt(@as(u32, @intCast(index)));
        var input = info.kind == .self;
        if (info.kind == .param) {
            for (c.b.params) |p| {
                if (try walk.binds(c, p, 0)) {
                    input = true;
                    break;
                }
            }
        }
        try walk.owned(c, &solver, &parts, t, input, index);
    }
    for (c.b.stmts) |stmt| {
        const e = switch (stmt) {
            .item => continue,
            .expr => |x| x.value,
            .let => |x| if (c.b.pats[@backingInt(x.pat)] == .wild) x.init.unwrap() orelse continue else continue,
        };
        const i = @backingInt(e);
        if (c.resolution[i] == .local) continue;
        const row = try parts.get(&solver, try c.table.resolve(c.expr_ty[i]), 0);
        for (row.errors) |err| if (err != T.never) try include(c, &solver, err, c.b.expr_origins[i], .empty);
    }
}

fn include(c: anytype, solver: anytype, err: T, origin: h.Origin, name: @import("../../ids.zig").Symbol) !void {
    if (c.leaving) |l| {
        try l.found.append(c.a, .{ .at = c.b.value, .ty = err, .residual = false });
        return;
    }
    const output = try c.table.resolve(c.output);
    const ts = c.ts;
    const result = error_set.result(c.q);
    const k = ts.get(output);
    if (k == .adt and k.adt.def == result) {
        const written = ts.items(k.adt.args)[1].term();
        if (written == err) return;
        if (c.q.lang(.error_union)) |u| {
            if (try @import("../../types/unions.zig").injection(ts, u, written, err) != null) return;
        }
    } else if (c.q.lang(.from_residual)) |method| {
        if (result) |r| {
            if (c.q.parent(method)) |tr| {
                const residual = try ts.make(.{ .adt = .{
                    .def = r,
                    .args = try ts.list(&.{ .of(.ty, .never), .of(.ty, err) }),
                } });
                if (c.q.lang(.Try)) |branch| {
                    if (try solver.selectImpl(branch, try ts.list(&.{.of(.ty, output)})) != null and
                        try solver.selectImpl(tr, try ts.list(&.{ .of(.ty, output), .of(.ty, residual) })) != null)
                    {
                        return;
                    }
                }
            }
        }
    }
    return c.add(.{ .origin = origin, .code = .end_error, .name = name, .a = err, .b = output });
}

const Walk = struct {
    local: h.Local = undefined,
    path: [64]u32 = undefined,
    len: usize = 0,
    projected: bool = false,
    owed: bool = false,
    escapes: bool = false,
    loop_input: bool = false,
    stack: std.ArrayList(Visit) = .empty,

    /// Only split a row where the body names a part. Returning a field can
    /// discharge its error while a sibling with the same error stays live.
    fn owned(w: *Walk, c: anytype, solver: anytype, parts: anytype, t: T, input: bool, index: usize) anyerror!void {
        const row = try parts.get(solver, t, w.len);
        if (row.errors.len == 0 or (row.errors.len == 1 and row.errors[0] == T.never)) return;
        w.owed = false;
        w.projected = false;
        const live = try w.expr(c, c.b.value, input, 0);
        if (!live and !w.owed) return;
        const k = c.ts.get(t);
        if (w.projected and !row.direct and (k == .tuple or k == .adt)) {
            if (w.len == w.path.len) return error.GapAggregateDropDepth;
            w.len += 1;
            defer w.len -= 1;
            if (k == .tuple) {
                for (c.ts.items(k.tuple.elems), 0..) |arg, i| {
                    w.path[w.len - 1] = @intCast(i);
                    try w.owned(c, solver, parts, arg.term(), input, index);
                }
                return;
            }
            const adt = try c.q.adt(k.adt.def);
            if (adt.kind == .struct_) {
                for (adt.variants[0].fields, 0..) |field, i| {
                    w.path[w.len - 1] = @intCast(i);
                    const ft = try @import("../../types/ending.zig").held(solver, field, k.adt.args);
                    try w.owned(c, solver, parts, ft, input, index);
                }
                return;
            }
        }
        const info = c.b.locals[index];
        for (row.errors) |err| if (err != T.never) try include(c, solver, err, info.origin, info.name);
    }

    /// A move of an ancestor takes the whole tracked part with it.
    fn covers(w: *Walk, c: anytype, e: E) bool {
        var at = @backingInt(e);
        var reverse: [64]u32 = undefined;
        var n: usize = 0;
        while (c.b.exprs[at] == .field) {
            if (c.resolution[at] != .field or n == reverse.len) return false;
            reverse[n] = c.resolution[at].field;
            n += 1;
            at = @backingInt(c.b.exprs[at].field.value);
        }
        if (c.resolution[at] != .local or c.resolution[at].local != w.local) return false;
        for (0..@min(n, w.len)) |i| if (w.path[i] != reverse[n - 1 - i]) return false;
        if (n <= w.len) return true;
        w.projected = true;
        return false;
    }

    fn binds(w: *Walk, c: anytype, pat: h.Pat, depth: usize) error{BodyDepth}!bool {
        if (depth >= @import("../../nesting.zig").limit) return error.BodyDepth;
        const p = c.b.pats[@backingInt(pat)];
        if (p == .bind and p.bind.local == w.local) return true;
        var i: usize = 0;
        while (c.b.part(pat, i)) |child| : (i += 1) if (try w.binds(c, child, depth + 1)) return true;
        return false;
    }

    fn expr(w: *Walk, c: anytype, e: E, before: bool, depth: usize) anyerror!bool {
        if (depth >= @import("../../nesting.zig").limit) return error.BodyDepth;
        const i = @backingInt(e);
        const n = c.b.exprs[i];
        const d = depth + 1;
        if (n == .closure) return before;
        if ((c.resolution[i] == .local or n == .field) and w.covers(c, e))
            return before and c.adjust_at[i + 1] != 0;
        if (n == .borrow or n == .field or n == .index) return before;
        if (n == .loop) {
            const saved = w.escapes;
            const input = w.loop_input;
            defer {
                w.escapes = saved;
                w.loop_input = input;
            }
            w.escapes = false;
            w.loop_input = before;
            const next = try w.expr(c, n.loop.body, before, d);
            if (next and !before) w.owed = true;
            return w.escapes;
        }
        if (n == .continue_) {
            if (before and !w.loop_input) w.owed = true;
            return false;
        }
        if (n == .break_) {
            const live = if (n.break_.value.unwrap()) |value| try w.expr(c, value, before, d) else before;
            w.escapes = w.escapes or live;
            return false;
        }
        if (n == .assign) {
            const live = try w.expr(c, n.assign.rhs, before, d);
            if (!w.covers(c, n.assign.lhs)) return live;
            w.owed = w.owed or live;
            return true;
        }
        if (n == .block) {
            var live = before;
            for (c.b.list(n.block.stmts)) |s| switch (s) {
                .item => {},
                .expr => |x| live = try w.expr(c, x.value, live, d),
                .let => |x| if (x.init.unwrap()) |init| {
                    if (c.b.pats[@backingInt(x.pat)] != .wild or c.resolution[@backingInt(init)] != .local)
                        live = try w.expr(c, init, live, d);
                    if (try w.binds(c, x.pat, d)) live = true;
                },
            };
            if (n.block.tail.unwrap()) |tail| live = try w.expr(c, tail, live, d);
            return live;
        }
        if (n == .if_) {
            const live = try w.expr(c, n.if_.cond, before, d);
            const yes = try w.expr(c, n.if_.then, live, d);
            const no = if (n.if_.else_.unwrap()) |other| try w.expr(c, other, live, d) else live;
            return yes or no;
        }
        if (n == .match) {
            const live = try w.expr(c, n.match.value, before, d);
            var after = false;
            for (c.b.list(n.match.arms)) |arm| {
                const remains = try w.expr(c, arm.body, live or try w.binds(c, arm.pat, d), d);
                after = after or remains;
            }
            return after;
        }
        if (n == .binary and (n.binary.op == .and_ or n.binary.op == .or_)) {
            const left = try w.expr(c, n.binary.lhs, before, d);
            const right = try w.expr(c, n.binary.rhs, left, d);
            return left or right;
        }
        const start = w.stack.items.len;
        defer w.stack.shrinkRetainingCapacity(start);
        const visit: Visit = .{ .e = e, .grant = .{} };
        try visit.children(c.a, c.b, &w.stack, false);
        var live = before;
        const end = w.stack.items.len;
        for (start..end) |j| live = try w.expr(c, w.stack.items[j].e, live, d);
        if (n == .return_ or n == .become_) {
            w.owed = w.owed or live;
            return false;
        }
        return live;
    }
};
