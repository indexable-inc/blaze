//! Scalar constructors partitioned at pattern endpoints. Each cell is
//! consumed at most once, even when many ranges overlap.
const std = @import("std");
const hir = @import("../hir.zig");
const typed = @import("../typed.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const Def = @import("../../ids.zig").Def;
const unions = @import("../../ext/types/unions.zig");
const A = std.mem.Allocator;
const Error = A.Error || error{
    PatternDepth,
    PatternConstructor,
    PatternEndpoint,
    PatternDomain,
    InvalidPatternRange,
    PatternProduct,
};

pub const Span = struct {
    lo: i130,
    end: i130,
};
const Piece = struct {
    span: Span,
    arm: usize,
};

fn domain(ts: ty.Types, t: ty.Ty) ?Span {
    if (t == ty.Term.unit) return .{ .lo = 0, .end = 1 };
    if (ts.tag(t) != .prim) return null;
    const p = ts.get(t).prim;
    return switch (p) {
        .bool => .{ .lo = 0, .end = 2 },
        .char => .{ .lo = 0, .end = 0x110000 - 0x800 },
        .never => .{ .lo = 0, .end = 0 },
        .u8, .u16, .u32, .u64, .u128 => blk: {
            const width: u8 = @as(u8, 8) << @intCast(@backingInt(p) - @backingInt(ty.Prim.u8));
            break :blk .{ .lo = 0, .end = @as(i130, 1) << width };
        },
        .i8, .i16, .i32, .i64, .i128 => blk: {
            const width: u8 = @as(u8, 8) << @intCast(@backingInt(p) - @backingInt(ty.Prim.i8));
            const n = @as(i130, 1) << (width - 1);
            break :blk .{ .lo = -n, .end = n };
        },
        .usize, .isize, .str, .f16, .f32, .f64, .f128 => null,
    };
}

fn literal(b: *const hir.Body, e: hir.Expr) Error!i130 {
    const n = b.exprs[@backingInt(e)];
    if (n != .lit) return error.PatternEndpoint;
    return switch (n.lit) {
        .int => |x| x.value,
        .bool => |x| @intFromBool(x),
        .char => |x| if (x < 0xe000) x else x - 0x800,
        .byte => |x| x,
        .float, .str, .byte_str, .c_str => error.PatternEndpoint,
    };
}

fn endpoint(b: *const hir.Body, e: hir.Expr) Error!i130 {
    const n = b.exprs[@backingInt(e)];
    if (n == .unary and n.unary.op == .neg) return -try literal(b, n.unary.value);
    return literal(b, e);
}

pub fn irrefutable(b: *const hir.Body, p: hir.Pat, depth: u32) Error!bool {
    if (depth > 256) return error.PatternDepth;
    switch (b.pats[@backingInt(p)]) {
        .wild, .rest => return true,
        .bind => |x| return if (x.sub.unwrap()) |s| irrefutable(b, s, depth + 1) else true,
        .ref => |x| return irrefutable(b, x.pat, depth + 1),
        .tuple => |x| {
            for (b.list(x)) |child| if (!try irrefutable(b, child, depth + 1)) return false;
            return true;
        },
        .or_, .never, .value, .range, .path, .slice, .tuple_struct, .struct_ => return false,
        .deref, .box, .guard, .err => return error.PatternConstructor,
    }
}

pub const Matrix = struct {
    a: A,
    b: *const hir.Body,
    bounds: ?Span,
    pieces: std.ArrayList(Piece) = .empty,
    cuts: std.ArrayList(i130) = .empty,

    fn emit(m: *Matrix, arm: usize, span: Span) Error!void {
        const all = m.bounds orelse Span{ .lo = 0, .end = 1 };
        if (all.lo == all.end) return;
        if (span.lo < all.lo or span.end > all.end or span.lo >= span.end) return error.InvalidPatternRange;
        try m.pieces.append(m.a, .{ .arm = arm, .span = span });
        try m.cuts.appendSlice(m.a, &.{ span.lo, span.end });
    }

    fn add(m: *Matrix, p: hir.Pat, arm: usize, depth: u32) Error!void {
        if (depth > 256) return error.PatternDepth;
        const all = m.bounds orelse Span{ .lo = 0, .end = 1 };
        const span: Span = switch (m.b.pats[@backingInt(p)]) {
            .wild => all,
            .bind => |x| if (x.sub.unwrap()) |s| return m.add(s, arm, depth + 1) else all,
            .never => return,
            .or_ => |x| {
                for (m.b.list(x)) |child| try m.add(child, arm, depth + 1);
                return;
            },
            .value => |x| blk: {
                if (m.bounds == null) return error.PatternDomain;
                const v = try endpoint(m.b, x);
                break :blk .{ .lo = v, .end = v + 1 };
            },
            .range => |x| blk: {
                if (m.bounds == null) return error.PatternDomain;
                break :blk .{
                    .lo = if (x.start.unwrap()) |s| try endpoint(m.b, s) else all.lo,
                    .end = if (x.end.unwrap()) |e| try endpoint(m.b, e) + @as(i130, @intFromBool(x.closed)) else all.end,
                };
            },
            .tuple, .ref => if (try irrefutable(m.b, p, depth)) all else return error.PatternProduct,
            .rest, .deref, .box, .path, .slice, .tuple_struct, .struct_, .guard, .err => return error.PatternConstructor,
        };
        try m.emit(arm, span);
    }

    fn index(cuts: []const i130, v: i130) usize {
        var lo: usize = 0;
        var hi = cuts.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (cuts[mid] < v) lo = mid + 1 else hi = mid;
        }
        return lo;
    }

    fn next(links: []usize, start: usize) usize {
        var i = start;
        while (links[i] != i) {
            links[i] = links[links[i]];
            i = links[i];
        }
        return i;
    }

    fn solve(m: *Matrix, arms: []const hir.Arm, useful: []bool) Error!bool {
        @memset(useful, false);
        const all = m.bounds orelse Span{ .lo = 0, .end = 1 };
        try m.cuts.appendSlice(m.a, &.{ all.lo, all.end });
        std.mem.sortUnstable(i130, m.cuts.items, {}, std.sort.asc(i130));
        var n: usize = 0;
        for (m.cuts.items) |v| {
            if (n != 0 and m.cuts.items[n - 1] == v) continue;
            m.cuts.items[n] = v;
            n += 1;
        }
        const cuts = m.cuts.items[0..n];
        const links = try m.a.alloc(usize, n);
        defer m.a.free(links);
        for (links, 0..) |*v, i| v.* = i;
        for (m.pieces.items) |piece| {
            var i = next(links, index(cuts, piece.span.lo));
            if (cuts[i] >= piece.span.end) continue;
            useful[piece.arm] = true;
            if (arms[piece.arm].guard != .none) continue;
            while (cuts[i] < piece.span.end) {
                links[i] = next(links, i + 1);
                i = links[i];
            }
        }
        if (m.bounds == null and next(links, 0) == 0) return error.PatternDomain;
        return next(links, 0) == n - 1;
    }
};

/// A useless arm is a lint, not a type error.
pub fn analyze(a: A, ts: ty.Types, b: *const hir.Body, scrutinee: ty.Ty, arms: []const hir.Arm, useful: []bool) Error!bool {
    var m: Matrix = .{ .a = a, .b = b, .bounds = domain(ts, scrutinee) };
    defer m.pieces.deinit(a);
    defer m.cuts.deinit(a);
    for (arms, 0..) |arm, i| try m.add(arm.pat, i, 0);
    return m.solve(arms, useful);
}

fn binding(a: A, ts: ty.Types, b: *const hir.Body, t: *const typed.Typed, p: hir.Pat, q: anytype, valid: bool) !?typed.Fault {
    if (try irrefutable(b, p, 0)) return null;
    var useful: [1]bool = undefined;
    if (try coverage(a, ts, b, t, q, t.pat_ty[@backingInt(p)], &.{.{ .pat = p, .guard = .none, .body = b.value }}, &useful, valid)) return null;
    return .{ .code = .refutable, .origin = b.pat_origins[@backingInt(p)] };
}

pub fn run(a: A, ts: ty.Types, b: *const hir.Body, t: *const typed.Typed, q: anytype) !?typed.Fault {
    for (b.params) |p| if (try binding(a, ts, b, t, p, q, true)) |fault| return fault;
    for (b.stmts) |stmt| {
        if (stmt == .let and stmt.let.else_ == .none) {
            if (try binding(a, ts, b, t, stmt.let.pat, q, if (stmt.let.init.unwrap()) |e| try known(b, ts, t, q, e, 0) else true)) |fault| return fault;
        }
    }
    for (b.exprs, 0..) |node, i| {
        if (node == .closure) {
            for (node.closure.params) |param| if (try binding(a, ts, b, t, param.pat, q, true)) |fault| return fault;
        }
        if (node != .match) continue;
        const arms = b.list(node.match.arms);
        const useful = try a.alloc(bool, arms.len);
        defer a.free(useful);
        if (!try coverage(a, ts, b, t, q, t.expr_ty[@backingInt(node.match.value)], arms, useful, try known(b, ts, t, q, node.match.value, 0)))
            return .{ .code = .non_exhaustive, .origin = b.expr_origins[i] };
    }
    return null;
}

pub fn bounds(ts: ty.Types, b: *const hir.Body, q: anytype, value: ty.Ty) !?Span {
    var t = value;
    var borrowed = false;
    while (ts.tag(t) == .ref) {
        t = ts.get(t).ref.ty;
        borrowed = true;
    }
    if (domain(ts, t)) |s| {
        if (borrowed and s.end == 0) return .{ .lo = 0, .end = 1 };
        return s;
    }
    return switch (ts.get(t)) {
        .adt => |x| blk: {
            const adt = try q.adt(x.def);
            const hidden = adt.kind == .enum_ and adt.flags.non_exhaustive and x.def.crate != b.owner.crate;
            break :blk Span{ .lo = 0, .end = adt.variants.len + @as(usize, @intFromBool(hidden or (borrowed and adt.variants.len == 0))) };
        },
        .array, .tuple => Span{ .lo = 0, .end = 1 },
        .slice => Span{ .lo = 0, .end = 1 << 64 },
        else => null,
    };
}

pub fn flat(m: *Matrix, ts: ty.Types, t: *const typed.Typed, p: hir.Pat, i: usize, depth: u32) Error!void {
    if (depth > 256) return error.PatternDepth;
    const b = m.b;
    const index = @backingInt(p);
    if (unions.tested(b, ts, t, p) != null) return error.PatternProduct;
    switch (b.pats[index]) {
        .ref => |x| return flat(m, ts, t, x.pat, i, depth + 1),
        .bind => |x| if (x.sub.unwrap()) |s| return flat(m, ts, t, s, i, depth + 1),
        .or_ => |x| {
            for (b.list(x)) |s| try flat(m, ts, t, s, i, depth + 1);
            return;
        },
        .path, .tuple_struct, .struct_ => {
            switch (b.pats[index]) {
                .tuple_struct => |x| for (b.list(x.elems)) |s| {
                    if (!try irrefutable(b, s, depth + 1)) return error.PatternProduct;
                },
                .struct_ => |x| for (b.list(x.fields)) |f| {
                    if (!try irrefutable(b, f.pat, depth + 1)) return error.PatternProduct;
                },
                else => {},
            }
            const v: i130 = t.pat_resolution[index].variant;
            return m.emit(i, .{ .lo = v, .end = v + 1 });
        },
        .slice => |r| {
            var len: i130 = 0;
            var rest = false;
            for (b.list(r)) |s| {
                if (!try irrefutable(b, s, depth + 1)) return error.PatternProduct;
                const n = b.pats[@backingInt(s)];
                if (n == .rest or (n == .bind and n.bind.sub != .none and b.pats[@backingInt(n.bind.sub.unwrap().?)] == .rest)) rest = true else len += 1;
            }
            if (ts.tag(t.pat_ty[index]) == .array) return m.emit(i, .{ .lo = 0, .end = 1 });
            return m.emit(i, .{ .lo = len, .end = if (rest) m.bounds.?.end else len + 1 });
        },
        else => {},
    }
    try m.add(p, i, depth);
}

pub fn coverage(a: A, ts: ty.Types, b: *const hir.Body, t: *const typed.Typed, q: anytype, scrutinee: ty.Ty, arms: []const hir.Arm, useful: []bool, valid: bool) !bool {
    var m: Matrix = .{ .a = a, .b = b, .bounds = try bounds(ts, b, q, scrutinee) };
    defer m.pieces.deinit(a);
    defer m.cuts.deinit(a);
    for (arms, 0..) |arm, i| flat(&m, ts, t, arm.pat, i, 0) catch |err| {
        if (err != error.PatternProduct) return err;
        var z: @import("product.zig").Product = .{ .a = a, .ts = ts, .b = b, .t = t, .scratch = .{ .a = a, .b = b, .bounds = null } };
        if (try z.solve(q, arms, useful)) return true;
        if (valid and z.hollow) return error.EmptyVariantProduct;
        return false;
    };
    if (try m.solve(arms, useful)) return true;
    if (!valid) return false;
    switch (ts.get(scrutinee)) {
        .adt => |x| if (m.bounds != null) {
            const adt = try q.adt(x.def);
            if (adt.kind == .union_) return false;
            for (adt.variants, 0..) |v, i| {
                if (try hollow(ts, q, b.owner, adt.kind == .enum_, v, x.args, 0)) try m.emit(arms.len, .{ .lo = i, .end = @as(i130, i) + 1 });
            }
        },
        .tuple => if (try empty(ts, q, b.owner, scrutinee, 0)) return true,
        else => return false,
    }
    const all = try a.alloc(hir.Arm, arms.len + 1);
    defer a.free(all);
    @memcpy(all[0..arms.len], arms);
    all[arms.len] = .{ .pat = @fromBackingInt(0), .guard = .none, .body = b.value };
    const seen = try a.alloc(bool, all.len);
    defer a.free(seen);
    return m.solve(all, seen);
}

/// Whether the value at `e` must be valid, so that a variant with an empty payload cannot be there.
/// Behind a pointer, a reference, a static or a union it may be invalid as long as nothing reads it.
fn known(b: *const hir.Body, ts: ty.Types, t: *const typed.Typed, q: anytype, e: hir.Expr, depth: u32) !bool {
    if (depth > 256) return error.PatternDepth;
    const r = t.resolution[@backingInt(e)];
    const base = switch (b.exprs[@backingInt(e)]) {
        .unary => |x| return x.op != .deref,
        .path => return r != .item or q.kind(r.item.def) != .static,
        .field => |x| x.value,
        .index => |x| if (r == .builtin) x.value else return false,
        else => return true,
    };
    const i = @backingInt(base);
    var at = t.expr_ty[i];
    for (t.adjusts[t.adjust_at[i]..t.adjust_at[i + 1]]) |adj| {
        if (adj.kind == .deref) return false;
        at = adj.target;
    }
    if (ts.get(at) == .adt and (try q.adt(ts.get(at).adt.def)).kind == .union_) return false;
    return known(b, ts, t, q, base, depth + 1);
}

/// Whether some variant of the enum `t` is visibly empty.
pub fn hides(ts: ty.Types, q: anytype, owner: Def, t: ty.Ty) !bool {
    const x = ts.get(t).adt;
    const adt = try q.adt(x.def);
    if (adt.kind != .enum_) return false;
    for (adt.variants) |v| if (try hollow(ts, q, owner, true, v, x.args, 0)) return true;
    return false;
}

fn hollow(ts: ty.Types, q: anytype, owner: Def, open: bool, v: anytype, args: ty.List, depth: u32) anyerror!bool {
    if (comptime !@hasDecl(@TypeOf(q.*), "typeOf")) return false;
    for (v.fields) |f| {
        if (!open and !try @import("../visibility.zig").visible(q, f, owner)) continue;
        if (try empty(ts, q, owner, try fold.subst(ts, try q.typeOf(f), args), depth + 1)) return true;
    }
    return false;
}

/// Whether `owner` can see that `t` has no value. A deep or unresolved type counts as having one.
pub fn empty(ts: ty.Types, q: anytype, owner: Def, t: ty.Ty, depth: u32) anyerror!bool {
    if (depth > 32) return false;
    if (t == ty.Term.never) return true;
    switch (ts.get(t)) {
        .tuple => |x| {
            for (ts.items(x.elems)) |e| if (try empty(ts, q, owner, e.term(), depth + 1)) return true;
            return false;
        },
        .array => |x| return ts.tag(x.len) == .ct_int and ts.get(x.len).ct_int.w0 != 0 and try empty(ts, q, owner, x.elem, depth + 1),
        .adt => |x| {
            const adt = try q.adt(x.def);
            if (adt.kind == .union_ or (adt.flags.non_exhaustive and x.def.crate != owner.crate)) return false;
            for (adt.variants) |v| if (!try hollow(ts, q, owner, adt.kind == .enum_, v, x.args, depth)) return false;
            return true;
        },
        else => return false,
    }
}
