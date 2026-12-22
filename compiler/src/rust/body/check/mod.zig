//! Scratch and results share a body arena. Only the interners survive its reset.
const std = @import("std");
const ids = @import("../../ids.zig");
const types = @import("../../types/mod.zig");
const ty = @import("../../types/ty.zig");
const h = @import("../hir.zig");
const t = @import("../typed.zig");
const calls = @import("calls.zig");
const ops = @import("ops.zig");
const pattern = @import("pattern.zig").pattern;
const A = std.mem.Allocator;
const T = ty.Term;
const E = h.Expr;
fn fill(a: A, comptime V: type, n: usize, value: V) ![]V {
    const col = try a.alloc(V, n);
    @memset(col, value);
    return col;
}

pub fn check(a: A, ts: ty.Types, q: anytype, b: *const h.Body, edition: ids.Edition) !t.Typed {
    const n = b.exprs.len;
    const m = b.pats.len;
    var c: Context(@TypeOf(q)) = .{
        .a = a,
        .ts = ts,
        .q = q,
        .b = b,
        .edition = edition,
        .table = .init(a, ts),
        .expr_ty = try fill(a, T, n, .err),
        .pat_ty = try fill(a, T, m, .err),
        .local_ty = try fill(a, T, b.locals.len, .err),
        .ty_nodes = try fill(a, T, b.ty_nodes.len, .err),
        .resolution = try fill(a, t.Resolution, n, .builtin),
        .pat_resolution = try fill(a, t.Resolution, m, .builtin),
        .pat_mode = try fill(a, t.BindingMode, m, .move),
        .pat_derefs = try fill(a, []const T, m, &.{}),
        .adjust_at = try fill(a, u32, n + 1, 0),
    };
    c.run() catch |err| {
        if (err != error.Reported or c.failure == null) return err;
    };
    if (c.failure) |f| return rejected(a, f);
    const adjustments = try a.alloc(t.Adjust, c.changes.items.len);
    for (1..n + 1) |i| c.adjust_at[i] += c.adjust_at[i - 1];
    var k = c.changes.items.len;
    while (k > 0) {
        k -= 1;
        const change = c.changes.items[k];
        const j = @backingInt(change.expr) + 1;
        c.adjust_at[j] -= 1;
        adjustments[c.adjust_at[j]] = change.adjustment;
    }
    @memmove(c.adjust_at[0..n], c.adjust_at[1..]);
    c.adjust_at[n] = @intCast(adjustments.len);
    const result: t.Typed = .{
        .expr_ty = c.expr_ty,
        .pat_ty = c.pat_ty,
        .ty_nodes = c.ty_nodes,
        .local_ty = c.local_ty,
        .resolution = c.resolution,
        .pat_resolution = c.pat_resolution,
        .pat_mode = c.pat_mode,
        .pat_derefs = c.pat_derefs,
        .adjust_at = c.adjust_at,
        .adjusts = adjustments,
        .annotations = c.annotations.items,
        .closures = &.{},
        .faults = &.{},
    };
    if (try @import("../passes/mod.zig").run(a, ts, q, b, &result)) |f| return rejected(a, f);
    return result;
}

fn rejected(a: A, f: t.Fault) !t.Typed {
    var clean = f;
    if (clean.a.isLocal()) clean.a = .err;
    if (clean.b.isLocal()) clean.b = .err;
    return .{ .expr_ty = &.{}, .pat_ty = &.{}, .local_ty = &.{}, .ty_nodes = &.{}, .resolution = &.{}, .pat_resolution = &.{}, .pat_mode = &.{}, .pat_derefs = &.{}, .adjust_at = &.{0}, .adjusts = &.{}, .annotations = &.{}, .closures = &.{}, .faults = try a.dupe(t.Fault, &.{clean}) };
}

pub fn Context(comptime Q: type) type {
    return struct {
        const C = @This();
        a: A,
        ts: ty.Types,
        q: Q,
        b: *const h.Body,
        edition: ids.Edition,
        table: types.infer.Table,
        expr_ty: []T,
        pat_ty: []T,
        local_ty: []T,
        ty_nodes: []T,
        resolution: []t.Resolution,
        pat_resolution: []t.Resolution,
        pat_mode: []t.BindingMode,
        pat_derefs: [][]const T,
        adjust_at: []u32,
        changes: std.ArrayList(struct { expr: E, adjustment: t.Adjust }) = .empty,
        annotations: std.ArrayList(t.Typed.Annotation) = .empty,
        pending: std.ArrayList(calls.Goal) = .empty,
        defaults: std.ArrayList(T) = .empty,
        diverging: std.ArrayList(T) = .empty,
        loops: std.ArrayList(struct { label: E, ty: T, used: bool = false }) = .empty,
        failure: ?t.Fault = null,
        output: T = .err,
        depth: u32 = 0,

        pub fn fault(c: *C, e: E, code: t.Code, left: T, right: T) error{Reported} {
            c.failure = .{ .origin = c.b.expr_origins[@backingInt(e)], .code = code, .a = left, .b = right };
            return error.Reported;
        }
        pub fn fresh(c: *C, kind: ty.InferKind) !T {
            const v = try c.table.fresh(.ty, kind);
            if (kind != .general) try c.defaults.append(c.a, v);
            return v;
        }
        pub fn adjust(c: *C, e: E, kind: t.Kind, target: T) !void {
            try c.changes.append(c.a, .{ .expr = e, .adjustment = .{ .kind = kind, .target = target } });
            c.adjust_at[@backingInt(e) + 1] += 1;
        }
        fn finish(c: *C, v: T) !T {
            const value = try types.fold.erase(c.ts, try c.table.resolve(v));
            if (value.isLocal()) return c.fault(c.b.value, .type_annotations_needed, v, .err);
            if (value == ty.Term.err or c.ts.flags(value).has_err) return error.UnwrittenBodyType;
            return value;
        }
        fn run(c: *C) !void {
            const s = try c.q.signature(c.b.owner);
            if (s.is_async) return error.AsyncReturn;
            const args = c.ts.items(c.ts.get(try types.fold.erase(c.ts, s.sig)).sig.tys);
            if (args.len != c.b.params.len + 1) return error.BodySignatureArity;
            c.output = args[args.len - 1].term();
            for (c.b.params, 0..) |p, i| try pattern(c, p, args[i].term(), .move);
            _ = try c.expr(c.b.value, c.output);
            try calls.solve(c, false);
            for (c.defaults.items) |v| {
                const x = c.table.shallow(v);
                if (c.ts.get(x) == .infer) try c.table.bind(x, if (c.ts.get(x).infer.kind == .int) .i32 else .prim(.f64));
            }
            for (c.diverging.items) |v| {
                const x = c.table.shallow(v);
                if (c.ts.get(x) == .infer) try c.table.bind(x, if (c.edition == .rust2024 or c.edition == .blaze) .never else .unit);
            }
            try calls.solve(c, true);
            for ([_][]T{ c.expr_ty, c.pat_ty, c.local_ty, c.ty_nodes }) |col| for (col) |*v| {
                v.* = try c.finish(v.*);
            };
            for (c.changes.items) |*ch| ch.adjustment.target = try c.finish(ch.adjustment.target);
            for (c.pat_derefs) |ds| for (@constCast(ds)) |*v| {
                v.* = try c.finish(v.*);
            };
            for ([_][]t.Resolution{ c.resolution, c.pat_resolution }) |col| for (col) |*r| switch (r.*) {
                .item => |*i| i.args = try c.finish(i.args),
                .const_param => |*v| v.* = try c.finish(v.*),
                else => {},
            };
            for (c.annotations.items) |*ann| {
                ann.ty = try c.table.resolve(ann.ty);
                if (ann.ty.isLocal()) return error.UnresolvedAnnotation;
            }
            try ops.validate(c);
        }
        fn written(c: *C, id: h.TyNode, on: @FieldType(t.Typed.Annotation, "on")) !T {
            const i = @backingInt(id);
            if (!@hasDecl(@TypeOf(c.q.*), "written")) return error.BodyTypeSyntax;
            const raw = try c.q.written(c.b.ty_nodes[i]);
            try c.annotations.append(c.a, .{ .ty = raw, .on = on });
            c.ty_nodes[i] = try types.fold.erase(c.ts, raw);
            return c.ty_nodes[i];
        }
        pub fn expr(c: *C, e: E, expected: ?T) anyerror!T {
            if (c.depth >= 256) return error.BodyDepth;
            c.depth += 1;
            defer c.depth -= 1;
            const value = try c.infer(e, expected);
            c.expr_ty[@backingInt(e)] = value;
            if (expected) |to| return ops.coerce(c, e, value, to);
            return c.table.shallow(value);
        }
        fn infer(c: *C, e: E, expected: ?T) anyerror!T {
            const i = @backingInt(e);
            switch (c.b.exprs[i]) {
                .local => |l| {
                    c.resolution[i] = .{ .local = l };
                    const v = c.local_ty[@backingInt(l)];
                    if (v == ty.Term.err) return error.LocalBeforeBinding;
                    return v;
                },
                .path => |p| return calls.path(c, e, p),
                .call => |x| return calls.call(c, e, x, expected),
                .method => |x| return calls.method(c, e, x, expected),
                .cast => |x| {
                    _ = try c.expr(x.value, null);
                    return c.written(x.ty, .{ .expr = e });
                },
                .block => |x| {
                    if (x.labelled) return error.LabelledBlock;
                    var diverges = false;
                    for (c.b.list(x.stmts)) |stmt| switch (stmt) {
                        .let => |l| {
                            const hint = if (l.ty.unwrap()) |id| try c.written(id, .{ .pat = l.pat }) else null;
                            const value = if (l.init.unwrap()) |init| try c.expr(init, hint) else hint orelse try c.fresh(.general);
                            if (l.else_.unwrap()) |alt| _ = try c.expr(alt, .never);
                            try pattern(c, l.pat, value, .move);
                        },
                        .expr => |s| {
                            _ = try c.expr(s.value, if (s.semi) null else .unit);
                            diverges = diverges or c.expr_ty[@backingInt(s.value)] == ty.Term.never;
                        },
                        .item => return error.BlockItem,
                    };
                    if (x.tail.unwrap()) |tail| return c.expr(tail, expected);
                    return if (diverges) .never else .unit;
                },
                .if_ => |x| {
                    _ = try c.expr(x.cond, .bool);
                    if (x.else_.unwrap()) |other| {
                        const target = expected orelse try c.fresh(.general);
                        _ = try c.expr(x.then, target);
                        _ = try c.expr(other, target);
                        return target;
                    }
                    _ = try c.expr(x.then, .unit);
                    return .unit;
                },
                .let_ => |x| {
                    try pattern(c, x.pat, try c.expr(x.value, null), .move);
                    return .bool;
                },
                .match => |x| {
                    const v = try c.expr(x.value, null);
                    const target = expected orelse try c.fresh(.general);
                    for (c.b.list(x.arms)) |arm| {
                        try pattern(c, arm.pat, v, .move);
                        if (arm.guard.unwrap()) |guard| _ = try c.expr(guard, .bool);
                        _ = try c.expr(arm.body, target);
                    }
                    return if (x.arms.len == 0) .never else target;
                },
                .loop => |x| {
                    try c.loops.append(c.a, .{ .label = e, .ty = expected orelse try c.fresh(.general) });
                    _ = try c.expr(x.body, .unit);
                    const frame = c.loops.pop().?;
                    return if (frame.used) frame.ty else .never;
                },
                .break_ => |x| {
                    var j = c.loops.items.len;
                    while (j > 0) {
                        j -= 1;
                        if (c.loops.items[j].label != x.label) continue;
                        c.loops.items[j].used = true;
                        try c.exitValue(e, x.value, c.loops.items[j].ty);
                        return .never;
                    }
                    return error.UnknownLoop;
                },
                .continue_ => return .never,
                .return_ => |x| {
                    try c.exitValue(e, x, c.output);
                    return .never;
                },
                else => return ops.infer(c, e, expected),
            }
        }
        fn exitValue(c: *C, e: E, v: h.Opt(E), to: T) !void {
            if (v.unwrap()) |value| _ = try c.expr(value, to) else if (!try types.relate.eq(&c.table, to, .unit)) return c.fault(e, .mismatched_types, .unit, to);
        }
    };
}
