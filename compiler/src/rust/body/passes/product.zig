const std = @import("std");
const nesting = @import("../../nesting.zig");
const IdMap = @import("../../map.zig").Map;
const hir = @import("../hir.zig");
const typed = @import("../typed.zig");
const ty = @import("../../types/ty.zig");
const A = std.mem.Allocator;
const patterns = @import("patterns.zig");
const numbers = @import("../../types/numbers.zig");
const Span = patterns.Span;
const Matrix = patterns.Matrix;
const bounds = patterns.bounds;
const flat = patterns.flat;
const unions = @import("../unions.zig");
const ids = @import("../../ids.zig");
const ArrayList = std.ArrayList;

// For products, split only at endpoints tested in a projected field.
// The same projection in different arms must share a coordinate. Fields
// belonging to different variants can vary independently because each
// test of a field is conjoined with its variant test.
pub const Product = struct {
    a: A,
    ts: ty.Types,
    b: *const hir.Body,
    t: *const typed.Typed,
    fields: IdMap(Key, u32) = .empty,
    cols: ArrayList(Column) = .empty,
    code: ArrayList(Op) = .empty,
    scratch: Matrix,
    /// The arms that each open part of the search still has to ask, one list after the other.
    live: ArrayList(u32) = .empty,
    /// The points where `search` can split its column.
    points: ArrayList(@FieldType(Span, "lo")) = .empty,
    arm: usize = 0,
    steps: usize = 0,
    scanning: bool = true,
    revisit: bool = false,
    expansions: u32 = 0,
    /// The variants that no value of a tested enum can have, one list after the other.
    gone: ArrayList(u32) = .empty,
    /// Of `matches`. Here, as a checked build fills a new one at each call.
    stack: [258]Verdict = undefined,

    const Key = struct { base: u32, variant: u32, field: u64 };
    /// `span` is what the search still has to cover.
    const Column = struct {
        prefix: usize = 0,
        span: Span = .{ .lo = 0, .end = 1 },
        /// The value here must be valid: no reference and no union is on the way to it.
        valid: bool = true,
        /// The part of `gone` about this column.
        gone: ?struct { start: u32, len: u32 } = null,
    };
    const Op = union(enum) { test_: struct { col: u32, span: Span }, yes, no, and_, or_ };

    fn project(z: *Product, base: u32, variant: u32, field: u64) !u32 {
        const entry = try z.fields.getOrPut(z.a, .{ .base = base, .variant = variant, .field = field });
        if (!entry.found_existing) {
            entry.value_ptr.* = @intCast(z.cols.items.len);
            try z.cols.append(z.a, .{ .valid = z.cols.items[base].valid });
        }
        return entry.value_ptr.*;
    }

    fn testField(z: *Product, col: u32, all: Span, s: Span) !void {
        if (all.lo == all.end) return error.EmptyPatternField;
        if (all.lo == s.lo and all.end == s.end) return z.code.append(z.a, .yes);
        z.cols.items[col].span = all;
        try z.code.append(z.a, .{ .test_ = .{ .col = col, .span = s } });
    }

    /// Tests the enum at `col` for one variant.
    fn testVariant(z: *Product, q: anytype, col: u32, t: ty.Ty, v: u32) !void {
        const c = &z.cols.items[col];
        if (c.valid and c.gone == null and z.ts.tag(t) == .adt) {
            const start: u32 = @intCast(z.gone.items.len);
            try patterns.hollows(z.a, z.ts, q, z.b.owner, t, &z.gone);
            c.gone = .{ .start = start, .len = @intCast(z.gone.items.len - start) };
        }
        try z.testField(col, try bounds(z.ts, z.b, q, t), .{ .lo = v, .end = @as(i130, v) + 1 });
    }

    /// Whether no value lies in what is left of `col`.
    fn vacant(z: *const Product, col: u32) bool {
        const c = z.cols.items[col];
        const gone = c.gone orelse return false;
        var left = c.span.end - c.span.lo;
        for (z.gone.items[gone.start..][0..gone.len]) |v| left -= @intFromBool(c.span.lo <= v and v < c.span.end);
        return left == 0;
    }

    fn children(
        z: *Product,
        q: anytype,
        col: u32,
        variant: u32,
        ps: []const hir.Pat,
        n: usize,
        fields: ?[]const ids.Def,
        depth: u32,
    ) anyerror!void {
        var i: usize = 0;
        for (ps) |p| {
            if (z.b.pats[@backingInt(p)] == .rest) {
                i += n + 1 - ps.len;
                continue;
            }
            try z.compile(q, p, try z.project(col, variant, try fieldKey(q, fields, i)), depth + 1);
            try z.code.append(z.a, .and_);
            i += 1;
        }
    }

    fn compile(z: *Product, q: anytype, p: hir.Pat, at: u32, depth: u32) anyerror!void {
        if (depth > nesting.limit) return error.PatternDepth;
        var col = at;
        const held = unions.tested(z.b, z.ts, z.t, p);
        // A pattern can pass references that it does not write.
        const i = @backingInt(p);
        if (i < z.t.pat_derefs.len and z.t.pat_derefs[i].len > @intFromBool(held != null)) {
            z.cols.items[at].valid = false;
        }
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
            .ref => |x| {
                z.cols.items[col].valid = false;
                return z.compile(q, x.pat, col, depth + 1);
            },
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
                try z.children(q, col, 0, z.b.list(r), z.ts.items(z.ts.field(t, .tuple, .elems)).len, null, depth);
            },
            .path, .tuple_struct, .struct_ => if (z.t.pat_resolution[i] != .variant)
                return z.scalar(q, p, col, t, depth)
            else {
                const v = z.t.pat_resolution[i].variant;
                try z.testVariant(q, col, t, v);
                if (n == .tuple_struct) {
                    const fields = (try q.adt(z.ts.field(t, .adt, .def))).variants[v].fields;
                    try z.children(q, col, v, z.b.list(n.tuple_struct.elems), fields.len, fields, depth);
                }
                if (n == .struct_) {
                    for (z.b.list(n.struct_.fields)) |f| {
                        const field = try z.project(col, v, @backingInt(f.name));
                        if ((try q.adt(z.ts.field(t, .adt, .def))).kind == .union_) z.cols.items[field].valid = false;
                        try z.compile(q, f.pat, field, depth + 1);
                        try z.code.append(z.a, .and_);
                    }
                }
            },
            .slice => |r| try z.sequence(q, col, t, z.b.list(r), depth),
            .value, .range => try z.scalar(q, p, col, t, depth),
            .deref, .box, .guard, .err => return error.PatternConstructor,
        }
    }

    fn scalar(z: *Product, q: anytype, p: hir.Pat, col: u32, t: ty.Ty, depth: u32) !void {
        const m = &z.scratch;
        if (patterns.parts(m, p)) |v| return z.tree(q, v, col, depth);
        m.bounds = try bounds(z.ts, z.b, q, t);
        m.int = numbers.integer(z.ts, patterns.peeled(z.ts, t));
        m.pieces.clearRetainingCapacity();
        m.cuts.clearRetainingCapacity();
        try flat(m, z.ts, z.t, p, z.arm, depth);
        if (m.pieces.items.len == 0) return z.code.append(z.a, .no);
        try z.testField(col, m.bounds, m.pieces.items[0].span);
    }

    /// Tests a value with the parts of a constant, as a pattern that spells it out would.
    fn tree(z: *Product, q: anytype, v: ty.Term, col: u32, depth: u32) anyerror!void {
        if (depth > nesting.limit) return error.PatternDepth;
        if (z.ts.tag(v) == .ct_int) {
            // As a literal of such a type, it covers nothing that can be listed.
            if (!patterns.listed(z.ts, z.ts.field(v, .ct_int, .ty))) return z.code.append(z.a, .no);
            const n = patterns.position(z.ts, v);
            return z.testField(col, try bounds(z.ts, z.b, q, z.ts.field(v, .ct_int, .ty)), .{ .lo = n, .end = n + 1 });
        }
        if (z.ts.tag(v) != .ct_tree) return error.GapConstantPatternPart;
        const t = z.ts.field(v, .ct_tree, .ty);
        // No list of strings covers the type.
        if (t == ty.Ty.prim(.str)) return z.code.append(z.a, .no);
        var parts = z.ts.items(z.ts.field(v, .ct_tree, .fields));
        var variant: u32 = 0;
        var fields: ?[]const ids.Def = null;
        switch (z.ts.get(t)) {
            .tuple, .array => {},
            .ref => {
                z.cols.items[col].valid = false;
                return z.tree(q, parts[0].term(), col, depth + 1);
            },
            .slice => {
                try z.testField(col, try bounds(z.ts, z.b, q, t), .{ .lo = parts.len, .end = parts.len + 1 });
                for (parts, 0..) |part, i| {
                    z.front(col, i);
                    try z.tree(q, part.term(), try z.project(col, 0, i), depth + 1);
                    try z.code.append(z.a, .and_);
                }
                return;
            },
            .adt => |x| {
                const adt = try q.adt(x.def);
                if (adt.kind == .enum_) {
                    variant = z.ts.field(parts[0].term(), .ct_int, .w0);
                    parts = parts[1..];
                }
                fields = adt.variants[variant].fields;
            },
            else => return error.GapConstantPatternPart,
        }
        try z.testVariant(q, col, t, variant);
        for (parts, 0..) |part, i| {
            try z.tree(q, part.term(), try z.project(col, variant, try fieldKey(q, fields, i)), depth + 1);
            try z.code.append(z.a, .and_);
        }
    }

    /// Record patterns name a field, tuple patterns count it.
    fn fieldKey(q: anytype, fields: ?[]const ids.Def, i: usize) !u64 {
        const fs = fields orelse return i;
        if (comptime !@hasDecl(@TypeOf(q.*), "name")) return error.PatternFieldFacts;
        const name = q.name(fs[i]);
        return if (name == .empty) (@as(u64, 1) << 32) + i else @backingInt(name);
    }

    /// Some arm tests this position from the front of a sequence.
    fn front(z: *Product, col: u32, index: usize) void {
        if (index < z.cols.items[col].prefix) return;
        z.cols.items[col].prefix = index + 1;
        if (!z.scanning) z.revisit = true;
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
        const len = if (array) z.ts.field(z.ts.field(t, .array, .len), .ct_int, .w0) else minimum;
        const all = try bounds(z.ts, z.b, q, t);
        if (array) {
            try z.code.append(z.a, .yes);
        } else {
            try z.testField(col, all, .{ .lo = minimum, .end = if (fixed) minimum + 1 else all.end });
        }
        for (ps, 0..) |child, j| {
            if (j == rest or try patterns.irrefutable(z.b, child, depth + 1)) continue;
            if (array or j < rest) {
                const index = if (j < rest) j else len - (ps.len - j);
                z.front(col, index);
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
                    if (z.expansions >= 4096) return error.GapPatternExpansion;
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

    /// Whether an arm matches everything, nothing or a part of the current spans. Any other number is
    /// the place in `code` of a test that decides which.
    const Verdict = enum(u32) { yes = std.math.maxInt(u32), no = std.math.maxInt(u32) - 1, _ };

    /// Of the arm at `code[from..end]`.
    fn matches(z: *Product, from: usize, end: usize) !Verdict {
        z.steps += end - from;
        if (z.steps > 4_000_000) return error.GapPatternSearch;
        const stack = &z.stack;
        var n: usize = 0;
        for (z.code.items[from..end], from..) |*op, at| {
            if (n >= stack.len) return error.PatternDepth;
            switch (op.*) {
                .test_ => |*x| {
                    const v = &z.cols.items[x.col].span;
                    stack[n] = if (v.end <= x.span.lo or x.span.end <= v.lo)
                        .no
                    else if (x.span.lo <= v.lo and v.end <= x.span.end)
                        .yes
                    else
                        @fromBackingInt(@as(u32, @intCast(at)));
                    n += 1;
                },
                .yes, .no => {
                    stack[n] = if (op.* == .yes) .yes else .no;
                    n += 1;
                },
                .and_, .or_ => {
                    n -= 1;
                    const strong: Verdict = if (op.* == .and_) .no else .yes;
                    const weak: Verdict = if (op.* == .and_) .yes else .no;
                    const lhs = stack[n - 1];
                    const rhs = stack[n];
                    if (lhs == strong) continue;
                    if (rhs == strong or lhs == weak) stack[n - 1] = rhs;
                },
            }
        }
        return stack[0];
    }

    /// Whether the arms from `first` on in `live` take every value in the current spans. Splits only where the
    /// first arm that can match is undecided, so arms that share no test cost their sum, not their product.
    /// Each part keeps only the arms that can match in it, or a table of 1,000 slices is read once for each cell.
    /// Many arms that test one column are halved at the middle of their endpoints: an arm is read once for each
    /// level, not once for each value before its own.
    fn search(z: *Product, arms: []const hir.Arm, ends: []const usize, useful: []bool, first: usize, depth: u32) !bool {
        if (depth > 1024) return error.GapPatternSearch;
        const kept = z.live.items.len;
        defer z.live.shrinkRetainingCapacity(kept);
        const noted = z.points.items.len;
        var split: ?@FieldType(Op, "test_") = null;
        for (first..kept) |k| {
            const i = z.live.items[k];
            switch (try z.matches(if (i == 0) 0 else ends[i - 1], ends[i])) {
                .no => continue,
                .yes => {
                    const last = arms[i].guard == .none;
                    if (split != null) try z.live.append(z.a, i) else {
                        useful[i] = true;
                        if (last) return true;
                    }
                    if (last) break;
                },
                _ => |test_| {
                    const x = z.code.items[@backingInt(test_)].test_;
                    if (split == null) split = x;
                    if (x.col == split.?.col) {
                        const own = z.cols.items[x.col].span;
                        for ([_]@FieldType(Span, "lo"){ x.span.lo, x.span.end }) |at| {
                            if (own.lo < at and at < own.end) try z.points.append(z.a, at);
                        }
                    }
                    try z.live.append(z.a, i);
                },
            }
        }
        const points = z.points.items[noted..];
        const middle: ?@FieldType(Span, "lo") = if (points.len <= 8) null else blk: {
            std.mem.sortUnstable(@FieldType(Span, "lo"), points, {}, std.sort.asc(@FieldType(Span, "lo")));
            break :blk points[points.len / 2];
        };
        z.points.shrinkRetainingCapacity(noted);
        const at = split orelse return false;
        const old = z.cols.items[at.col].span;
        defer z.cols.items[at.col].span = old;
        const lo = if (middle != null) old.lo else @max(old.lo, at.span.lo);
        const end = middle orelse @min(old.end, at.span.end);
        var complete = true;
        for ([_]Span{
            .{ .lo = lo, .end = end },
            .{ .lo = old.lo, .end = lo },
            .{ .lo = end, .end = old.end },
        }) |piece| {
            if (piece.lo == piece.end) continue;
            z.cols.items[at.col].span = piece;
            if (z.vacant(at.col)) continue;
            complete = try z.search(arms, ends, useful, kept, depth + 1) and complete;
        }
        return complete;
    }

    /// `valid`: the matched value is one that its type allows, not only a place that nothing has read.
    pub fn solve(z: *Product, q: anytype, arms: []const hir.Arm, useful: []bool, valid: bool) !bool {
        defer z.gone.deinit(z.a);
        defer z.fields.deinit(z.a);
        defer z.code.deinit(z.a);
        defer z.scratch.deinit();
        defer z.cols.deinit(z.a);
        const ends = try z.a.alloc(usize, arms.len);
        defer z.a.free(ends);
        try z.cols.append(z.a, .{ .valid = valid });
        for (arms, ends, 0..) |arm, *end, i| {
            z.arm = i;
            try z.compile(q, arm.pat, 0, 0);
            end.* = z.code.items.len;
        }
        var rounds: usize = 0;
        while (z.revisit) : (rounds += 1) {
            if (rounds >= nesting.limit) return error.PatternDepth;
            z.revisit = false;
            z.scanning = false;
            z.code.clearRetainingCapacity();
            for (arms, ends, 0..) |arm, *end, i| {
                z.arm = i;
                try z.compile(q, arm.pat, 0, 0);
                end.* = z.code.items.len;
            }
        }
        @memset(useful, false);
        for (z.scratch.opaque_.items) |i| useful[i] = true;
        defer z.live.deinit(z.a);
        defer z.points.deinit(z.a);
        for (0..arms.len) |i| try z.live.append(z.a, @intCast(i));
        return z.search(arms, ends, useful, 0, 0);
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
        .{
            .ty_ = .prim(.u8),
            .indices = .{ 0, 1, 2 },
            .guard_second = true,
            .exhaustive = false,
            .useful = .{ true, true, true },
        },
        .{ .ty_ = .prim(.u8), .indices = .{ 2, 1, 3 }, .exhaustive = true, .useful = .{ true, true, true } },
        .{ .ty_ = .bool, .indices = .{ 4, 5, 3 }, .exhaustive = true, .useful = .{ true, true, false } },
        .{ .ty_ = .bool, .indices = .{ 6, 5, 4 }, .exhaustive = true, .useful = .{ true, false, false } },
        .{
            .ty_ = .bool,
            .indices = .{ 5, 6, 5 },
            .guard_second = true,
            .exhaustive = false,
            .useful = .{ true, true, false },
        },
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
    const Def = ids.Def;
    const Adt = @import("../../types/query.zig").Adt;
    var q = struct {
        pub fn adt(_: *@This(), _: Def) !*const Adt {
            return &.{ .kind = .enum_, .repr = .{}, .variants = &.{
                .{
                    .def = .none,
                    .constructor = .none,
                    .shape = .tuple,
                    .fields = &.{.none},
                    .discriminant = .previous_plus_one,
                },
                .{
                    .def = .none,
                    .constructor = .none,
                    .shape = .unit,
                    .fields = &.{},
                    .discriminant = .previous_plus_one,
                },
            } };
        }

        pub fn name(_: *@This(), _: Def) ids.Symbol {
            return .empty;
        }
    }{};
    const e = try ts.make(.{ .adt = .{ .def = .none, .args = .no_args } });
    const checked: typed.Typed = .{
        .pat_ty = &.{ .err, .err, .err, e, .bool, .bool, .bool, e, e, e },
        .pat_resolution = &.{
            .builtin, .builtin, .builtin,          .builtin,          .builtin,
            .builtin, .builtin, .{ .variant = 0 }, .{ .variant = 0 }, .{ .variant = 1 },
        },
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
