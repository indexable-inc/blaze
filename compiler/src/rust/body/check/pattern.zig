//! Pattern expectations flow from the scrutinee. An inherited shared
//! borrow stays shared through any number of mutable references.
const std = @import("std");
const h = @import("../hir.zig");
const typed = @import("../typed.zig");
const ty = @import("../../types/ty.zig");
const eq = @import("../../types/relate.zig").eq;
const T = ty.Term;
const Mode = typed.BindingMode;

fn report(c: anytype, p: h.Pat, code: typed.Code, found: T, expected: T) error{Reported} {
    c.failure = .{ .origin = c.b.pat_origins[@backingInt(p)], .code = code, .a = found, .b = expected };
    return error.Reported;
}

fn expect(c: anytype, p: h.Pat, found: T, expected: T) !void {
    if (!try eq(&c.table, found, expected)) return report(c, p, .mismatched_types, found, expected);
}

fn adjusts(b: *const h.Body, node: h.PatNode) bool {
    return switch (node) {
        .tuple, .tuple_struct, .slice, .struct_, .range => true,
        .value => |e| switch (b.exprs[@backingInt(e)]) {
            .lit => |l| switch (l) {
                .str, .byte_str, .c_str => false,
                .int, .float, .char, .byte, .bool => true,
            },
            .unary => true,
            else => false,
        },
        .wild, .bind, .guard, .rest, .ref, .deref, .box, .or_, .never, .err, .path => false,
    };
}

fn reference(c: anytype, t: T, m: ty.Mutability) !T {
    return c.ts.make(.{ .ref = .{ .ty = t, .region = .re_erased, .mutability = m } });
}

pub fn pattern(c: anytype, p: h.Pat, input: T, mode: Mode) anyerror!void {
    return visit(c, p, input, mode, 0);
}

fn visit(c: anytype, p: h.Pat, input: T, inherited: Mode, depth: u32) anyerror!void {
    if (depth >= 256) return error.PatternDepth;
    const index = @backingInt(p);
    const node = c.b.pats[index];
    var t = c.table.shallow(input);
    var mode = inherited;
    if (adjusts(c.b, node) and c.ts.tag(t) == .ref) {
        var chain: std.ArrayList(T) = .empty;
        while (c.ts.tag(t) == .ref) {
            if (chain.items.len >= 256) return error.PatternDerefDepth;
            try chain.append(c.a, t);
            const r = c.ts.get(t).ref;
            if (mode == .move or r.mutability == .not) mode = .{ .ref = r.mutability };
            t = c.table.shallow(r.ty);
        }
        c.pat_derefs[index] = chain.items;
    }
    c.pat_ty[index] = t;
    c.pat_resolution[index] = .builtin;
    c.pat_mode[index] = .move;
    const strict = c.edition == .rust2024 or c.edition == .blaze;
    switch (node) {
        .wild => {},
        .bind => |x| {
            if (x.mode.by_ref and x.mode.is_mut) return error.MutableReferenceBinding;
            if (strict and mode == .ref and (x.mode.by_ref or x.mode.is_mut)) return report(c, p, .other, t, .err);
            const binding: Mode = if (x.mode.by_ref) .{ .ref = if (x.mode.ref_mut) .mut else .not } else if (x.mode.is_mut) .move else mode;
            const bound = if (binding == .ref) try reference(c, t, binding.ref) else t;
            const local = &c.local_ty[@backingInt(x.local)];
            if (local.* != ty.Term.err) try expect(c, p, bound, local.*);
            local.* = bound;
            if (c.lambda.scope) |scope| try scope.locals.put(c.a, x.local, {});
            c.pat_resolution[index] = .{ .local = x.local };
            c.pat_mode[index] = binding;
            if (x.sub.unwrap()) |sub| try visit(c, sub, t, mode, depth + 1);
        },
        .ref => |r| {
            if (strict and mode == .ref) return report(c, p, .other, t, .err);
            const inner = try c.fresh(.general);
            try expect(c, p, t, try reference(c, inner, r.mutability));
            try visit(c, r.pat, inner, .move, depth + 1);
        },
        .tuple => |r| try tuple(c, p, t, mode, c.b.list(r), depth + 1),
        .or_ => |r| for (c.b.list(r)) |child| try visit(c, child, t, mode, depth + 1),
        .value => |e| _ = try c.expr(e, t),
        .range => |r| {
            if (r.start.unwrap()) |e| _ = try c.expr(e, t);
            if (r.end.unwrap()) |e| _ = try c.expr(e, t);
        },
        .guard => |g| {
            try visit(c, g.pat, t, mode, depth + 1);
            _ = try c.expr(g.cond, .bool);
        },
        .never => if (t != ty.Term.never) return error.UninhabitedPattern,
        .rest => return error.UnexpectedPatternRest,
        .path => return error.ConstantPattern,
        .deref => return error.DerefPattern,
        .box => return error.BoxPattern,
        .slice => return error.SlicePattern,
        .tuple_struct => return error.TupleConstructorPattern,
        .struct_ => return error.RecordPattern,
        .err => return error.InvalidPattern,
    }
}

fn tuple(c: anytype, p: h.Pat, t: T, mode: Mode, children: []const h.Pat, depth: u32) anyerror!void {
    var rest: ?usize = null;
    for (children, 0..) |child, i| {
        if (c.b.pats[@backingInt(child)] == .rest) {
            if (rest != null) return error.MultiplePatternRests;
            rest = i;
        }
    }
    const elems = if (c.ts.tag(t) == .tuple) c.ts.items(c.ts.get(t).tuple.elems) else blk: {
        if (rest != null) return error.UnknownTupleArity;
        const args = try c.a.alloc(ty.Arg, children.len);
        for (args) |*arg| arg.* = .of(.ty, try c.fresh(.general));
        const wanted = try c.ts.make(.{ .tuple = .{ .elems = try c.ts.list(args) } });
        try expect(c, p, t, wanted);
        break :blk args;
    };
    const required = children.len - @intFromBool(rest != null);
    if (elems.len < required or (rest == null and elems.len != required)) return report(c, p, .mismatched_types, t, .err);
    var next: usize = 0;
    for (children, 0..) |child, i| {
        if (rest == i) {
            const id = @backingInt(child);
            c.pat_ty[id] = .unit;
            c.pat_resolution[id] = .builtin;
            c.pat_mode[id] = .move;
            next += elems.len - required;
            continue;
        }
        try visit(c, child, elems[next].term(), mode, depth);
        next += 1;
    }
}
