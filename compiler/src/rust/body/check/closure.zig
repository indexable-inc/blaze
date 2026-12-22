//! Track upvar uses during inference. A closure's owned locals are marked
//! when their patterns are checked, before any use in the closure body.
const std = @import("std");
const h = @import("../hir.zig");
const t = @import("../typed.zig");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const T = ty.Term;
const E = h.Expr;
const pattern = @import("pattern.zig").pattern;
const reference = @import("ops.zig").reference;
const Step = std.meta.Child(@FieldType(t.Capture, "path"));
const Key = struct { local: h.Local, field: ?u32 };
const Use = struct { local: h.Local, expr: E, parent: ?E, outer: ?E };

pub const State = struct {
    closures: std.ArrayList(t.Closure) = .empty,
    index: std.AutoHashMapUnmanaged(ids.Def, usize) = .empty,
    scope: ?*Scope = null,

    pub fn get(s: *State, d: ids.Def) !*t.Closure {
        return &s.closures.items[s.index.get(d) orelse return error.UnknownClosure];
    }
};

pub const Scope = struct {
    locals: std.AutoHashMapUnmanaged(h.Local, void) = .empty,
    uses: std.ArrayList(Use) = .empty,

    pub fn use(s: *Scope, c: anytype, l: h.Local, e: E) !void {
        if (s.locals.contains(l)) return;
        const n = c.depth;
        try s.uses.append(c.a, .{ .local = l, .expr = e, .parent = if (n >= 2) c.stack[n - 2] else null, .outer = if (n >= 3) c.stack[n - 3] else null });
    }
};

fn access(c: anytype, parent: ?E, e: E) !bool {
    const p = parent orelse return false;
    return switch (c.b.exprs[@backingInt(p)]) {
        inline .assign, .assign_op => |x| x.lhs == e,
        .borrow => |x| x.mutability == .mut,
        .method => error.MethodCapture,
        .field, .index => error.NestedCaptureProjection,
        .unary => |x| if (x.op == .deref) error.DerefCapture else false,
        else => false,
    };
}

fn capture(c: anytype, s: *Scope, x: *const h.Closure, out: *t.Closure) anyerror!void {
    var seen: std.AutoHashMapUnmanaged(Key, usize) = .empty;
    var captures: std.ArrayList(t.Capture) = .empty;
    for (s.uses.items) |use| {
        var place = use.expr;
        var parent = use.parent;
        var field: ?u32 = null;
        const root = c.table.shallow(c.local_ty[@backingInt(use.local)]);
        if (parent) |p| {
            const i = @backingInt(p);
            if (c.b.exprs[i] == .field) {
                if (c.ts.tag(root) != .tuple) return error.RecordCapture;
                place = p;
                parent = use.outer;
                if (c.edition == .rust2021 or c.edition == .rust2024 or c.edition == .blaze) field = c.resolution[i].field;
            }
        }
        const write = try access(c, parent, place);
        if (write) out.kind = .fn_mut;
        const value = c.table.shallow(c.expr_ty[@backingInt(place)]);
        switch (c.ts.get(value)) {
            .prim => |p| if (p == .str) return error.UnsizedCapture,
            .infer => |v| if (v.kind == .general) return error.UnresolvedCapture,
            .ptr, .fn_ptr => {},
            else => return error.NonScalarCapture,
        }
        const entry = try seen.getOrPut(c.a, .{ .local = use.local, .field = field });
        const base = if (field == null) root else value;
        const mode: t.CaptureMode = if (x.by_move) .by_value else .{ .by_ref = if (write) .mutable else .shared };
        const captured = if (x.by_move) base else try reference(c.ts, base, if (write) .mut else .not);
        if (entry.found_existing) {
            if (write) {
                const old = &captures.items[entry.value_ptr.*];
                old.mode = mode;
                old.ty = captured;
            }
            continue;
        }
        entry.value_ptr.* = captures.items.len;
        const path: []const Step = if (field) |i| try c.a.dupe(Step, &.{.{ .field = .{ .index = i, .variant = 0 } }}) else &.{};
        try captures.append(c.a, .{ .local = use.local, .path = path, .mode = mode, .ty = captured });
    }
    out.captures = captures.items;
}

pub fn infer(c: anytype, e: E, x: *const h.Closure, hint: ?T) anyerror!T {
    if (x.kind != .closure) return error.CoroutineClosure;
    if (c.lambda.scope != null) return error.NestedClosure;
    var scope: Scope = .{};
    c.lambda.scope = &scope;
    defer c.lambda.scope = null;
    const expected: []const ty.Arg = if (hint) |v| switch (c.ts.get(c.table.shallow(v))) {
        .fn_ptr => |p| c.ts.items(c.ts.get(p.sig).sig.tys),
        .infer => &.{},
        else => return error.ClosureExpectation,
    } else &.{};
    if (expected.len != 0 and expected.len != x.params.len + 1) return c.fault(e, .mismatched_types, .err, hint.?);
    const args = try c.a.alloc(ty.Arg, x.params.len + 1);
    for (x.params, 0..) |p, i| {
        const v = if (p.ty.unwrap()) |node| try c.written(node, .{ .pat = p.pat }) else if (expected.len != 0) expected[i].term() else try c.fresh(.general);
        args[i] = .of(.ty, v);
        try pattern(c, p.pat, v, .move);
    }
    const saved = c.output;
    defer c.output = saved;
    c.output = if (x.ret.unwrap()) |node| try c.written(node, .{ .expr = e }) else if (expected.len != 0) expected[x.params.len].term() else try c.fresh(.general);
    _ = try c.expr(x.body, c.output);
    args[x.params.len] = .of(.ty, c.output);
    const sig = try c.ts.make(.{ .sig = .{ .tys = try c.ts.list(args), .flags = .{}, .abi = .empty } });
    var out: t.Closure = .{ .def = x.def, .kind = .fn_, .signature = .{ .regions = 0, .sig = sig }, .captures = &.{} };
    try capture(c, &scope, x, &out);
    try c.lambda.index.put(c.a, x.def, c.lambda.closures.items.len);
    try c.lambda.closures.append(c.a, out);
    const subst = try @import("../../types/fold.zig").erase(c.ts, try c.q.identity(c.b.owner));
    return c.ts.make(.{ .closure = .{ .def = x.def, .args = subst } });
}
