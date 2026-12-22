//! Scalar constructors partitioned at pattern endpoints. Each cell is
//! consumed at most once, even when many ranges overlap.
const std = @import("std");
const hir = @import("../hir.zig");
const typed = @import("../typed.zig");
const ty = @import("../../types/ty.zig");
const A = std.mem.Allocator;
const Error = A.Error || error{
    PatternDepth,
    PatternConstructor,
    PatternEndpoint,
    PatternDomain,
    InvalidPatternRange,
    PatternProduct,
};

const Span = struct {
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

fn irrefutable(b: *const hir.Body, p: hir.Pat, depth: u32) Error!bool {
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

const Matrix = struct {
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

fn binding(a: A, ts: ty.Types, b: *const hir.Body, t: *const typed.Typed, p: hir.Pat, q: anytype) !?typed.Fault {
    if (try irrefutable(b, p, 0)) return null;
    var useful: [1]bool = undefined;
    if (try coverage(a, ts, b, t, q, t.pat_ty[@backingInt(p)], &.{.{ .pat = p, .guard = .none, .body = b.value }}, &useful)) return null;
    return .{ .code = .refutable, .origin = b.pat_origins[@backingInt(p)] };
}

pub fn run(a: A, ts: ty.Types, b: *const hir.Body, t: *const typed.Typed, q: anytype) !?typed.Fault {
    for (b.params) |p| if (try binding(a, ts, b, t, p, q)) |fault| return fault;
    for (b.stmts) |stmt| {
        if (stmt == .let and stmt.let.else_ == .none) {
            if (try binding(a, ts, b, t, stmt.let.pat, q)) |fault| return fault;
        }
    }
    for (b.exprs, 0..) |node, i| {
        if (node == .closure) {
            for (node.closure.params) |param| if (try binding(a, ts, b, t, param.pat, q)) |fault| return fault;
        }
        if (node != .match) continue;
        const arms = b.list(node.match.arms);
        const useful = try a.alloc(bool, arms.len);
        defer a.free(useful);
        if (!try coverage(a, ts, b, t, q, t.expr_ty[@backingInt(node.match.value)], arms, useful))
            return .{ .code = .non_exhaustive, .origin = b.expr_origins[i] };
    }
    return null;
}

test "rust.body coverage partitions scalar endpoints and nested enum payloads" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const z: hir.Expr = @fromBackingInt(0);
    const mid: hir.Expr = @fromBackingInt(1);
    const last: hir.Expr = @fromBackingInt(2);
    const path: hir.Path = .{ .base = .{ .res = .{ .def = .none } }, .args = &.{}, .rest = &.{} };
    const b: hir.Body = .{
        .owner = .none,
        .exprs = &.{
            .{ .lit = .{ .byte = 0 } },
            .{ .lit = .{ .byte = 128 } },
            .{ .lit = .{ .byte = 255 } },
            .{ .lit = .{ .bool = true } },
            .{ .lit = .{ .bool = false } },
        },
        .pats = &.{
            .{ .range = .{ .start = .of(z), .end = .of(mid), .closed = false } },
            .{ .range = .{ .start = .of(mid), .end = .of(last), .closed = true } },
            .{ .value = mid },
            .wild,
            .{ .value = @fromBackingInt(3) },
            .{ .value = @fromBackingInt(4) },
            .{ .or_ = .{ .len = 2 } },
            .{ .tuple_struct = .{ .path = &path, .elems = .{ .len = 1 } } },
            .{ .tuple_struct = .{ .path = &path, .elems = .{ .start = 1, .len = 1 } } },
            .{ .path = &path },
        },
        .expr_origins = &.{},
        .pat_origins = &.{},
        .ty_nodes = &.{},
        .locals = &.{},
        .arms = &.{},
        .stmts = &.{},
        .field_inits = &.{},
        .field_pats = &.{},
        .extra = &.{ 4, 5 },
        .params = &.{},
        .value = z,
    };
    const Case = struct {
        ty_: ty.Ty,
        indices: [3]u32,
        guard_second: bool = false,
        exhaustive: bool,
        useful: [3]bool,
    };
    for ([_]Case{
        .{ .ty_ = .prim(.u8), .indices = .{ 0, 1, 2 }, .exhaustive = true, .useful = .{ true, true, false } },
        .{ .ty_ = .prim(.u8), .indices = .{ 0, 1, 2 }, .guard_second = true, .exhaustive = false, .useful = .{ true, true, true } },
        .{ .ty_ = .prim(.u8), .indices = .{ 2, 1, 3 }, .exhaustive = true, .useful = .{ true, true, true } },
        .{ .ty_ = .bool, .indices = .{ 4, 5, 3 }, .exhaustive = true, .useful = .{ true, true, false } },
        .{ .ty_ = .bool, .indices = .{ 6, 5, 4 }, .exhaustive = true, .useful = .{ true, false, false } },
        .{ .ty_ = .bool, .indices = .{ 5, 6, 5 }, .guard_second = true, .exhaustive = false, .useful = .{ true, true, false } },
    }) |case| {
        var arms: [3]hir.Arm = undefined;
        var useful: [3]bool = undefined;
        for (&arms, case.indices, 0..) |*arm, p, i| arm.* = .{
            .pat = @fromBackingInt(p),
            .body = z,
            .guard = if (i == 1 and case.guard_second) .of(z) else .none,
        };
        try t.expectEqual(case.exhaustive, try analyze(t.allocator, ts, &b, case.ty_, &arms, &useful));
        try t.expectEqualSlices(bool, &case.useful, &useful);
    }
    const Def = @import("../../ids.zig").Def;
    const Adt = @import("../../items/query.zig").Adt;
    var q = struct {
        fn adt(_: *@This(), _: Def) !*const Adt {
            return &.{ .kind = .enum_, .repr = .{}, .variants = &.{
                .{ .def = .none, .constructor = .none, .shape = .tuple, .fields = &.{.none}, .discriminant = .previous_plus_one },
                .{ .def = .none, .constructor = .none, .shape = .unit, .fields = &.{}, .discriminant = .previous_plus_one },
            } };
        }
        pub fn name(_: *@This(), _: Def) @import("../../ids.zig").Symbol {
            return .empty;
        }
    }{};
    const e = try ts.make(.{ .adt = .{ .def = .none, .args = .no_args } });
    const checked: typed.Typed = .{
        .pat_ty = &.{ .err, .err, .err, e, .bool, .bool, .bool, e, e, e },
        .pat_resolution = &.{ .builtin, .builtin, .builtin, .builtin, .builtin, .builtin, .builtin, .{ .variant = 0 }, .{ .variant = 0 }, .{ .variant = 1 } },
        .pat_mode = &.{},
        .pat_derefs = &.{},
        .expr_ty = &.{},
        .adjust_at = &.{},
        .adjusts = &.{},
        .resolution = &.{},
        .local_ty = &.{},
        .ty_nodes = &.{},
        .closures = &.{},
        .annotations = &.{},
        .faults = &.{},
    };
    var arms: [4]hir.Arm = undefined;
    for (&arms, [_]u32{ 7, 8, 9, 3 }) |*arm, i| arm.* = .{ .pat = @fromBackingInt(i), .body = z, .guard = .none };
    var useful: [4]bool = undefined;
    try t.expect(try coverage(t.allocator, ts, &b, &checked, &q, e, &arms, &useful));
    try t.expectEqualSlices(bool, &.{ true, true, true, false }, &useful);
    arms[1].guard = .of(z);
    try t.expect(!try coverage(t.allocator, ts, &b, &checked, &q, e, arms[0..3], useful[0..3]));
}

fn bounds(ts: ty.Types, b: *const hir.Body, q: anytype, value: ty.Ty) !?Span {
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

fn flat(m: *Matrix, ts: ty.Types, t: *const typed.Typed, p: hir.Pat, i: usize, depth: u32) Error!void {
    if (depth > 256) return error.PatternDepth;
    const b = m.b;
    const index = @backingInt(p);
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

fn coverage(a: A, ts: ty.Types, b: *const hir.Body, t: *const typed.Typed, q: anytype, scrutinee: ty.Ty, arms: []const hir.Arm, useful: []bool) !bool {
    var m: Matrix = .{ .a = a, .b = b, .bounds = try bounds(ts, b, q, scrutinee) };
    defer m.pieces.deinit(a);
    defer m.cuts.deinit(a);
    for (arms, 0..) |arm, i| flat(&m, ts, t, arm.pat, i, 0) catch |err| {
        if (err != error.PatternProduct) return err;
        var z: Product = .{ .a = a, .ts = ts, .b = b, .t = t, .scratch = .{ .a = a, .b = b, .bounds = null } };
        return z.solve(q, arms, useful);
    };
    return m.solve(arms, useful);
}

// For products, split only at endpoints observed in a projected field.
// The same projection in different arms must share a coordinate. Fields
// belonging to different variants can vary independently because each
// test of a field is conjoined with its variant test.
const Product = struct {
    a: A,
    ts: ty.Types,
    b: *const hir.Body,
    t: *const typed.Typed,
    fields: std.AutoHashMapUnmanaged(Key, u32) = .empty,
    cols: std.ArrayList(Column) = .empty,
    code: std.ArrayList(Op) = .empty,
    scratch: Matrix,

    const Key = struct { base: u32, variant: u32, field: u64 };
    const Column = struct { cuts: std.ArrayList(i130) = .empty, pos: usize = 0 };
    const Op = union(enum) { test_: struct { col: u32, span: Span }, yes, no, and_, or_ };

    fn project(z: *Product, base: u32, variant: u32, field: u64) !u32 {
        const entry = try z.fields.getOrPut(z.a, .{ .base = base, .variant = variant, .field = field });
        if (!entry.found_existing) {
            entry.value_ptr.* = @intCast(z.cols.items.len);
            try z.cols.append(z.a, .{});
        }
        return entry.value_ptr.*;
    }

    fn testField(z: *Product, col: u32, all: Span, s: Span) !void {
        if (all.lo == all.end) return error.EmptyPatternField;
        if (all.lo == s.lo and all.end == s.end) return z.code.append(z.a, .yes);
        const cuts = &z.cols.items[col].cuts;
        if (cuts.items.len == 0) try cuts.appendSlice(z.a, &.{ all.lo, all.end });
        try cuts.appendSlice(z.a, &.{ s.lo, s.end });
        try z.code.append(z.a, .{ .test_ = .{ .col = col, .span = s } });
    }

    fn children(z: *Product, q: anytype, col: u32, variant: u32, ps: []const hir.Pat, n: usize, fields: ?[]const @import("../../ids.zig").Def, depth: u32) anyerror!void {
        var i: usize = 0;
        for (ps) |p| {
            if (z.b.pats[@backingInt(p)] == .rest) {
                i += n + 1 - ps.len;
                continue;
            }
            const field: u64 = if (fields) |fs| blk: {
                if (comptime !@hasDecl(@TypeOf(q.*), "name")) return error.PatternFieldFacts;
                const name = q.name(fs[i]);
                break :blk if (name == .empty) (@as(u64, 1) << 32) + i else @backingInt(name);
            } else @intCast(i);
            try z.compile(q, p, try z.project(col, variant, field), depth + 1);
            try z.code.append(z.a, .and_);
            i += 1;
        }
    }

    fn compile(z: *Product, q: anytype, p: hir.Pat, col: u32, depth: u32) anyerror!void {
        if (depth > 256) return error.PatternDepth;
        const i = @backingInt(p);
        const n = z.b.pats[i];
        const t = z.t.pat_ty[i];
        switch (n) {
            .wild, .rest => return z.code.append(z.a, .yes),
            .never => return z.code.append(z.a, .no),
            .ref => |x| return z.compile(q, x.pat, col, depth + 1),
            .bind => |x| return if (x.sub.unwrap()) |s| z.compile(q, s, col, depth + 1) else z.code.append(z.a, .yes),
            .or_ => |r| {
                try z.code.append(z.a, .no);
                for (z.b.list(r)) |s| {
                    try z.compile(q, s, col, depth + 1);
                    try z.code.append(z.a, .or_);
                }
            },
            .tuple => |r| {
                try z.code.append(z.a, .yes);
                try z.children(q, col, 0, z.b.list(r), z.ts.items(z.ts.get(t).tuple.elems).len, null, depth);
            },
            .path, .tuple_struct, .struct_ => {
                const v = z.t.pat_resolution[i].variant;
                const all = (try bounds(z.ts, z.b, q, t)) orelse return error.PatternDomain;
                try z.testField(col, all, .{ .lo = v, .end = @as(i130, v) + 1 });
                if (n == .tuple_struct) {
                    const fields = (try q.adt(z.ts.get(t).adt.def)).variants[v].fields;
                    try z.children(q, col, v, z.b.list(n.tuple_struct.elems), fields.len, fields, depth);
                }
                if (n == .struct_) for (z.b.list(n.struct_.fields)) |f| {
                    try z.compile(q, f.pat, try z.project(col, v, @backingInt(f.name)), depth + 1);
                    try z.code.append(z.a, .and_);
                };
            },
            .slice, .value, .range => {
                const m = &z.scratch;
                m.bounds = try bounds(z.ts, z.b, q, t);
                m.pieces.clearRetainingCapacity();
                m.cuts.clearRetainingCapacity();
                try flat(m, z.ts, z.t, p, 0, depth);
                if (m.pieces.items.len != 1) return error.PatternDomain;
                try z.testField(col, m.bounds.?, m.pieces.items[0].span);
            },
            .deref, .box, .guard, .err => return error.PatternConstructor,
        }
    }

    fn matches(z: *Product, ops: []const Op) !bool {
        var stack: [258]bool = undefined;
        var n: usize = 0;
        for (ops) |op| {
            if (n >= stack.len) return error.PatternDepth;
            switch (op) {
                .test_ => |x| {
                    const c = z.cols.items[x.col];
                    const v = c.cuts.items[c.pos];
                    stack[n] = v >= x.span.lo and v < x.span.end;
                    n += 1;
                },
                .yes, .no => {
                    stack[n] = op == .yes;
                    n += 1;
                },
                .and_, .or_ => {
                    n -= 1;
                    stack[n - 1] = if (op == .and_) stack[n - 1] and stack[n] else stack[n - 1] or stack[n];
                },
            }
        }
        return stack[0];
    }

    fn solve(z: *Product, q: anytype, arms: []const hir.Arm, useful: []bool) !bool {
        defer z.fields.deinit(z.a);
        defer z.code.deinit(z.a);
        defer z.scratch.pieces.deinit(z.a);
        defer z.scratch.cuts.deinit(z.a);
        defer {
            for (z.cols.items) |*c| c.cuts.deinit(z.a);
            z.cols.deinit(z.a);
        }
        const ends = try z.a.alloc(usize, arms.len);
        defer z.a.free(ends);
        try z.cols.append(z.a, .{});
        for (arms, ends) |arm, *end| {
            try z.compile(q, arm.pat, 0, 0);
            end.* = z.code.items.len;
        }
        var cells: usize = 1;
        for (z.cols.items) |*c| {
            if (c.cuts.items.len == 0) continue;
            std.mem.sortUnstable(i130, c.cuts.items, {}, std.sort.asc(i130));
            var n: usize = 0;
            for (c.cuts.items) |v| {
                if (n != 0 and c.cuts.items[n - 1] == v) continue;
                c.cuts.items[n] = v;
                n += 1;
            }
            c.cuts.shrinkRetainingCapacity(n);
            cells *|= n - 1;
        }
        if (cells *| z.code.items.len > 2_000_000) return error.PatternProductLimit;
        @memset(useful, false);
        var complete = true;
        for (0..cells) |_| {
            var start: usize = 0;
            for (arms, ends, 0..) |arm, end, i| {
                const hit = try z.matches(z.code.items[start..end]);
                start = end;
                if (!hit) continue;
                useful[i] = true;
                if (arm.guard == .none) break;
            } else complete = false;
            for (z.cols.items) |*c| {
                c.pos += 1;
                if (c.pos + 1 < c.cuts.items.len) break;
                c.pos = 0;
            }
        }
        return complete;
    }
};
