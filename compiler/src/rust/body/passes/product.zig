const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const hir = @import("../hir.zig");
const typed = @import("../typed.zig");
const ty = @import("../../types/ty.zig");
const A = std.mem.Allocator;
const patterns = @import("patterns.zig");
const Span = patterns.Span;
const Matrix = patterns.Matrix;
const bounds = patterns.bounds;
const flat = patterns.flat;
const unions = @import("../../ext/types/unions.zig");

// For products, split only at endpoints observed in a projected field.
// The same projection in different arms must share a coordinate. Fields
// belonging to different variants can vary independently because each
// test of a field is conjoined with its variant test.
pub const Product = struct {
    a: A,
    ts: ty.Types,
    b: *const hir.Body,
    t: *const typed.Typed,
    fields: IdMap(Key, u32) = .empty,
    cols: std.ArrayList(Column) = .empty,
    code: std.ArrayList(Op) = .empty,
    scratch: Matrix,
    arm: usize = 0,
    scanning: bool = true,
    revisit: bool = false,
    expansions: u32 = 0,
    /// A tested enum has a variant that no value can have.
    hollow: bool = false,

    const Key = struct { base: u32, variant: u32, field: u64 };
    const Column = struct { prefix: usize = 0, cuts: std.ArrayList(i130) = .empty, pos: usize = 0 };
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

    fn compile(z: *Product, q: anytype, p: hir.Pat, at: u32, depth: u32) anyerror!void {
        if (depth > 256) return error.PatternDepth;
        var col = at;
        const held = unions.tested(z.b, z.ts, z.t, p);
        if (held) |m| {
            try z.testField(at, .{ .lo = 0, .end = m.count }, .{ .lo = m.index, .end = @as(i130, m.index) + 1 });
            col = try z.project(at, m.index, 0);
        }
        try z.constructor(q, p, col, depth);
        if (held != null) try z.code.append(z.a, .and_);
    }

    fn constructor(z: *Product, q: anytype, p: hir.Pat, col: u32, depth: u32) anyerror!void {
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
            .path, .tuple_struct, .struct_ => if (z.t.pat_resolution[i] != .variant) return z.scalar(q, p, col, t, depth) else {
                const v = z.t.pat_resolution[i].variant;
                const all = try bounds(z.ts, z.b, q, t);
                try z.testField(col, all, .{ .lo = v, .end = @as(i130, v) + 1 });
                if (z.scanning and !z.hollow and z.ts.tag(t) == .adt) z.hollow = try patterns.hides(z.ts, q, z.b.owner, t);
                if (n == .tuple_struct) {
                    const fields = (try q.adt(z.ts.get(t).adt.def)).variants[v].fields;
                    try z.children(q, col, v, z.b.list(n.tuple_struct.elems), fields.len, fields, depth);
                }
                if (n == .struct_) for (z.b.list(n.struct_.fields)) |f| {
                    try z.compile(q, f.pat, try z.project(col, v, @backingInt(f.name)), depth + 1);
                    try z.code.append(z.a, .and_);
                };
            },
            .slice => |r| try z.sequence(q, col, t, z.b.list(r), depth),
            .value, .range => try z.scalar(q, p, col, t, depth),
            .deref, .box, .guard, .err => return error.PatternConstructor,
        }
    }

    fn scalar(z: *Product, q: anytype, p: hir.Pat, col: u32, t: ty.Ty, depth: u32) !void {
        const m = &z.scratch;
        m.bounds = try bounds(z.ts, z.b, q, t);
        m.pieces.clearRetainingCapacity();
        m.cuts.clearRetainingCapacity();
        try flat(m, z.ts, z.t, p, z.arm, depth);
        if (m.pieces.items.len == 0) return z.code.append(z.a, .no);
        try z.testField(col, m.bounds, m.pieces.items[0].span);
    }

    fn sequence(z: *Product, q: anytype, col: u32, t: ty.Ty, ps: []const hir.Pat, depth: u32) anyerror!void {
        const rest = for (ps, 0..) |child, j| {
            const node = z.b.pats[@backingInt(child)];
            const inner = if (node == .bind) node.bind.sub.unwrap() orelse continue else child;
            if (z.b.pats[@backingInt(inner)] == .rest) break j;
        } else ps.len;
        const fixed = rest == ps.len;
        const minimum = ps.len - @intFromBool(!fixed);
        const array = z.ts.tag(t) == .array;
        const len = if (array) z.ts.get(z.ts.get(t).array.len).ct_int.w0 else minimum;
        const all = try bounds(z.ts, z.b, q, t);
        if (array) try z.code.append(z.a, .yes) else try z.testField(col, all, .{ .lo = minimum, .end = if (fixed) minimum + 1 else all.end });
        for (ps, 0..) |child, j| {
            if (j == rest or try patterns.irrefutable(z.b, child, depth + 1)) continue;
            if (array or j < rest) {
                const index = if (j < rest) j else len - (ps.len - j);
                if (index >= z.cols.items[col].prefix) {
                    z.cols.items[col].prefix = index + 1;
                    if (!z.scanning) z.revisit = true;
                }
                try z.compile(q, child, try z.project(col, 0, index), depth + 1);
            } else {
                if (z.scanning) {
                    z.revisit = true;
                    continue;
                }
                const back = ps.len - j;
                const prefix = z.cols.items[col].prefix;
                // Short slices can name one position from either end. Beyond
                // the last front test the suffix is an independent coordinate.
                var size = minimum;
                try z.code.append(z.a, .no);
                while (size - back < prefix) : (size += 1) {
                    if (z.expansions >= 4096) return error.PatternProductLimit;
                    z.expansions += 1;
                    try z.testField(col, all, .{ .lo = size, .end = size + 1 });
                    try z.compile(q, child, try z.project(col, 0, size - back), depth + 1);
                    try z.code.appendSlice(z.a, &.{ .and_, .or_ });
                }
                try z.testField(col, all, .{ .lo = size, .end = all.end });
                try z.compile(q, child, try z.project(col, 1, back), depth + 1);
                try z.code.appendSlice(z.a, &.{ .and_, .or_ });
            }
            try z.code.append(z.a, .and_);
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

    pub fn solve(z: *Product, q: anytype, arms: []const hir.Arm, useful: []bool) !bool {
        defer z.fields.deinit(z.a);
        defer z.code.deinit(z.a);
        defer z.scratch.deinit();
        defer {
            for (z.cols.items) |*c| c.cuts.deinit(z.a);
            z.cols.deinit(z.a);
        }
        const ends = try z.a.alloc(usize, arms.len);
        defer z.a.free(ends);
        try z.cols.append(z.a, .{});
        for (arms, ends, 0..) |arm, *end, i| {
            z.arm = i;
            try z.compile(q, arm.pat, 0, 0);
            end.* = z.code.items.len;
        }
        var rounds: usize = 0;
        while (z.revisit) : (rounds += 1) {
            if (rounds >= 256) return error.PatternDepth;
            z.revisit = false;
            z.scanning = false;
            z.code.clearRetainingCapacity();
            for (z.cols.items) |*c| c.cuts.clearRetainingCapacity();
            for (arms, ends, 0..) |arm, *end, i| {
                z.arm = i;
                try z.compile(q, arm.pat, 0, 0);
                end.* = z.code.items.len;
            }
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
        for (z.scratch.opaque_.items) |i| useful[i] = true;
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
            .{ .path = .{ .path = &path, .value = .none } },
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
        try t.expectEqual(case.exhaustive, try patterns.analyze(t.allocator, ts, &b, case.ty_, &arms, &useful));
        try t.expectEqualSlices(bool, &case.useful, &useful);
    }
    const Def = @import("../../ids.zig").Def;
    const Adt = @import("../../items/query.zig").Adt;
    var q = struct {
        pub fn adt(_: *@This(), _: Def) !*const Adt {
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
    try t.expect(try patterns.coverage(t.allocator, ts, &b, &checked, &q, e, &arms, &useful, true));
    try t.expectEqualSlices(bool, &.{ true, true, true, false }, &useful);
    arms[1].guard = .of(z);
    try t.expect(!try patterns.coverage(t.allocator, ts, &b, &checked, &q, e, arms[0..3], useful[0..3], true));
}
