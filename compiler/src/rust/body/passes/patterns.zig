//! Scalar constructors partitioned at pattern endpoints. Each cell is
//! consumed at most once, even when many ranges overlap.
const std = @import("std");
const nesting = @import("../../nesting.zig");
const hir = @import("../hir.zig");
const typed = @import("../typed.zig");
const ty = @import("../../types/ty.zig");
const IdMap = @import("../../map.zig").Map;
const fold = @import("../../types/fold.zig");
const Def = @import("../../ids.zig").Def;
const unions = @import("../unions.zig");
const numbers = @import("../../types/numbers.zig");
const integers = numbers.span;
const integer = numbers.integer;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const math = std.math;
const assert = std.debug.assert;
const Error = A.Error || error{
    PatternDepth,
    PatternConstructor,
    InvalidPatternRange,
    PatternProduct,
};

pub const Span = numbers.Span;
const Piece = struct {
    span: Span,
    arm: usize,
};

/// Zero to one stands for values that no pattern can list, as in `str`.
const whole: Span = .{ .lo = 0, .end = 1 };

/// `usize` and `isize` have one more cell at each open end: no bound a program writes is the last value.
fn domain(ts: ty.Types, t: ty.Ty) ?Span {
    if (t == ty.Term.unit) return whole;
    const k = ts.get(t);
    if (k != .prim) return if (integer(ts, t)) |n| integers(n.bits, n.signed) else null;
    return switch (k.prim) {
        .bool => .{ .lo = 0, .end = 2 },
        .char => .{ .lo = 0, .end = 0x110000 - 0x800 },
        .never => .{ .lo = 0, .end = 0 },
        .u8, .u16, .u32, .u64, .u128 => integers(numbers.width(k.prim), false),
        .i8, .i16, .i32, .i64, .i128 => integers(numbers.width(k.prim), true),
        .usize, .isize => |p| open: {
            const n = numbers.span(ts.word() * 8, p == .isize);
            break :open .{ .lo = if (p == .isize) n.lo - 1 else 0, .end = n.end + 1 };
        },
        .str, .f16, .f32, .f64, .f128 => null,
    };
}

pub fn listed(ts: ty.Types, t: ty.Ty) bool {
    return domain(ts, t) != null;
}

/// Values of the constants that patterns name. A constant counts as matching nothing until its value
/// is needed to show that a match is exhaustive, so most are never evaluated here.
pub const Constants = struct {
    values: IdMap(hir.Expr, ty.Term) = .empty,
    missing: ArrayList(hir.Expr) = .empty,

    fn deinit(x: *Constants, a: A) void {
        x.values.deinit(a);
        x.missing.deinit(a);
    }

    /// False if one depends on a parameter.
    fn evaluate(x: *Constants, a: A, ts: ty.Types, b: *const hir.Body, t: *const typed.Typed, q: anytype) !bool {
        for (x.missing.items) |e| {
            if (x.values.contains(e)) continue;
            const t_ = t.expr_ty[@backingInt(e)];
            var inner = t_;
            while (ts.tag(inner) == .ref) inner = ts.field(inner, .ref, .ty);
            // No list of these covers the type.
            if (ts.tag(inner) == .prim and domain(ts, inner) == null) continue;
            const v = try value(ts, b, t, q, e) orelse return false;
            try x.values.put(a, e, v);
        }
        x.missing.clearRetainingCapacity();
        return true;
    }

    /// Null when the value depends on a parameter.
    pub fn value(ts: ty.Types, b: *const hir.Body, t: *const typed.Typed, q: anytype, e: hir.Expr) !?ty.Term {
        const item = named(b, t, e) orelse return null;
        const constant = try unevaluated(ts, item);
        const constants = @import("../../types/solve/constant.zig");
        if (item.left and ts.flags(constant).has_param) {
            if (comptime !@hasDecl(@TypeOf(q.*), "typeOf") or !@hasField(@TypeOf(q.*), "db")) return null;
            const args = ts.get(constant).ct_unevaluated.args;
            const answer = try left(q, item.def, args, b.owner) orelse return null;
            const asked = @import("../../types/asked.zig");
            if (asked.Ask.constant(.left, item.def, args, answer)) |x| {
                var ask = x;
                ask.owner = b.owner;
                try asked.Asked.note(q.db, ask);
            }
            return constants.settle(q, item.def, answer);
        }
        return constants.value(q, constant, ts);
    }

    /// The value of a trait's constant that the impl for `args` leaves to the trait. `args` can name parameters of the
    /// body of `owner`. Null where nothing evaluates.
    pub fn left(q: anytype, d: Def, args: ty.Term, owner: Def) A.Error!?@import("../../types/query.zig").Answer {
        const above = q.db.above orelse return null;
        const scope = .{ .a = q.query_scratch orelse q.a, .q = q, .ts = q.types };
        const given = @import("../check/calls.zig").clauses(&scope, owner) catch |err|
            return if (err == error.OutOfMemory)
                error.OutOfMemory
            else
                .{ .fault = .{ .state = .of(err), .reason = try q.symbol(@errorName(err)) } };
        return try above.left(q, d, args, given);
    }

    fn open(ts: ty.Types, b: *const hir.Body, t: *const typed.Typed, q: anytype, e: hir.Expr) !bool {
        // Each instance has a value of its own for a block.
        if (b.exprs[@backingInt(e)] == .const_block) return false;
        const item = named(b, t, e) orelse return false;
        return ts.flags(try unevaluated(ts, item)).has_param and try value(ts, b, t, q, e) == null;
    }

    const Item = @FieldType(typed.Resolution, "item");

    /// The constant that `e` is, by name or as a block. Null for a literal.
    fn named(b: *const hir.Body, t: *const typed.Typed, e: hir.Expr) ?Item {
        return switch (b.exprs[@backingInt(e)]) {
            .const_block => |d| .{ .def = d, .args = t.args },
            .path => switch (t.resolution[@backingInt(e)]) {
                .item => |r| r,
                else => null,
            },
            else => null,
        };
    }

    /// Without its lifetimes, on which no value depends.
    fn unevaluated(ts: ty.Types, item: Item) !ty.Term {
        return fold.erase(ts, try ts.make(.{ .ct_unevaluated = .{ .def = item.def, .args = item.args } }));
    }
};

/// The constant that a pattern compares with. Null for a literal.
pub fn compared(b: *const hir.Body, t: *const typed.Typed, i: usize) ?hir.Expr {
    const e = switch (b.pats[i]) {
        .path => |x| if (t.pat_resolution[i] == .variant) return null else x.value.unwrap() orelse return null,
        .value => |x| x,
        else => return null,
    };
    return if (b.exprs[@backingInt(e)] == .path or b.exprs[@backingInt(e)] == .const_block) e else null;
}

pub fn textual(ts: ty.Types, t: ty.Ty) bool {
    return ts.tag(t) == .ref and ts.field(t, .ref, .ty) == ty.Ty.prim(.str);
}

/// Whether a value has a string in it, which only a call compares.
pub fn spells(ts: ty.Types, v: ty.Term, depth: u32) error{PatternDepth}!bool {
    if (depth > nesting.limit) return error.PatternDepth;
    if (ts.tag(v) != .ct_tree) return false;
    const x = ts.get(v).ct_tree;
    if (textual(ts, x.ty)) return true;
    for (ts.items(x.fields)) |f| if (try spells(ts, f.term(), depth + 1)) return true;
    return false;
}

/// Whether a value has a NaN in it, which `==` never finds.
fn unordered(ts: ty.Types, v: ty.Term, depth: u32) error{PatternDepth}!bool {
    if (depth > nesting.limit) return error.PatternDepth;
    switch (ts.get(v)) {
        .ct_tree => |x| for (ts.items(x.fields)) |f| {
            if (try unordered(ts, f.term(), depth + 1)) return true;
        },
        .ct_int => |n| {
            const k = ts.get(n.ty);
            const words: [4]u32 = .{ n.w0, n.w1, n.w2, n.w3 };
            const bits = std.mem.readInt(u128, std.mem.sliceAsBytes(&words)[0..16], .little);
            return k == .prim and switch (k.prim) {
                .f16 => math.isNan(@as(f16, @bitCast(@as(u16, @truncate(bits))))),
                .f32 => math.isNan(@as(f32, @bitCast(@as(u32, @truncate(bits))))),
                .f64 => math.isNan(@as(f64, @bitCast(@as(u64, @truncate(bits))))),
                .f128 => math.isNan(@as(f128, @bitCast(bits))),
                else => false,
            };
        },
        else => {},
    }
    return false;
}

/// Where a number stands in the span of its type.
pub fn position(ts: ty.Types, v: ty.Term) i130 {
    const n = ts.get(v).ct_int;
    const raw = @as(u128, n.w0) | @as(u128, n.w1) << 32 | @as(u128, n.w2) << 64 | @as(u128, n.w3) << 96;
    const k = ts.get(n.ty);
    if (k == .prim and k.prim == .char) return scalar(@intCast(raw));
    return (integer(ts, n.ty) orelse return raw).wrapped(raw, false);
}

fn scalar(x: u21) i130 {
    return if (x < 0xe000) x else x - 0x800;
}

pub fn irrefutable(b: *const hir.Body, p: hir.Pat, depth: u32) Error!bool {
    if (depth > nesting.limit) return error.PatternDepth;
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

const Range = @FieldType(hir.PatNode, "range");

/// The number behind a `-`, or `e` itself.
fn unsigned(b: *const hir.Body, e: hir.Expr) hir.Expr {
    const n = b.exprs[@backingInt(e)];
    return if (n == .unary and n.unary.op == .neg) n.unary.value else e;
}

/// The first number of a range that its type does not hold, if nothing is left of the range after it wraps. As in
/// rustc, such a number is wrong whatever the lint says.
fn emptied(
    a: A,
    ts: ty.Types,
    b: *const hir.Body,
    t: *const typed.Typed,
    q: anytype,
    x: Range,
    of: ty.Ty,
) !?hir.Expr {
    const kind = integer(ts, of) orelse return null;
    const wide = for ([_]hir.Opt(hir.Expr){ x.start, x.end }) |end| {
        const e = unsigned(b, end.unwrap() orelse continue);
        const n = b.exprs[@backingInt(e)];
        if (n == .lit and n.lit == .int and !kind.fits(n.lit.int.value, n.lit.int.negated)) break e;
    } else return null;
    var constants: Constants = .{};
    defer constants.deinit(a);
    // Not `domain`, which has a cell before the first `isize` that would fill `..isize::MIN`.
    const all = integers(kind.bits, kind.signed);
    var m: Matrix = .{ .a = a, .ts = ts, .b = b, .bounds = all, .constants = &constants };
    defer m.deinit();
    const span = try m.between(x) orelse known: {
        // Only an instance knows whether its range is empty, and nothing asks there: such an arm matches nothing.
        if (!try constants.evaluate(a, ts, b, t, q)) return null;
        // `evaluate` leaves no end of a range of integers unknown.
        break :known (try m.between(x)).?;
    };
    return if (span.lo < span.end) null else wide;
}

pub const Matrix = struct {
    a: A,
    ts: ty.Types,
    b: *const hir.Body,
    bounds: Span,
    constants: *Constants,
    /// Arms with a test that is not on a listed value, as of a string. They cover nothing.
    opaque_: ArrayList(usize) = .empty,
    pieces: ArrayList(Piece) = .empty,
    cuts: ArrayList(i130) = .empty,

    pub fn deinit(m: *Matrix) void {
        m.opaque_.deinit(m.a);
        m.pieces.deinit(m.a);
        m.cuts.deinit(m.a);
    }

    /// Null when the value is not one of the listed ones, or not yet known.
    fn endpoint(m: *Matrix, e: hir.Expr) A.Error!?i130 {
        const x = m.b.exprs[@backingInt(unsigned(m.b, e))];
        if (x != .lit) {
            if (m.constants.values.get(e)) |v| return position(m.ts, v);
            try m.constants.missing.append(m.a, e);
            return null;
        }
        return switch (x.lit) {
            .int => |l| m.bounds.wrap(numbers.written(l.value, l.negated)),
            .bool => |l| @intFromBool(l),
            .char => |l| scalar(l),
            .byte => |l| l,
            .float, .str, .byte_str, .c_str => null,
        };
    }

    /// Null as for `endpoint`. An empty one can end before it starts.
    fn between(m: *Matrix, x: Range) A.Error!?Span {
        const lo = if (x.start.unwrap()) |e| try m.endpoint(e) else m.bounds.lo;
        const end = if (x.end.unwrap()) |e| try m.endpoint(e) else m.bounds.end;
        assert(!x.closed or x.end != .none);
        const past = @intFromBool(x.closed);
        return .{ .lo = lo orelse return null, .end = (end orelse return null) + past };
    }

    fn emit(m: *Matrix, arm: usize, span: Span) Error!void {
        const all = m.bounds;
        if (all.lo == all.end) return;
        if (span.lo < all.lo or span.end > all.end or span.lo >= span.end) return error.InvalidPatternRange;
        try m.pieces.append(m.a, .{ .arm = arm, .span = span });
        try m.cuts.appendSlice(m.a, &.{ span.lo, span.end });
    }

    fn add(m: *Matrix, p: hir.Pat, arm: usize, depth: u32) Error!void {
        if (depth > nesting.limit) return error.PatternDepth;
        const all = m.bounds;
        const span: Span = switch (m.b.pats[@backingInt(p)]) {
            .wild => all,
            .bind => |x| if (x.sub.unwrap()) |s| return m.add(s, arm, depth + 1) else all,
            .never => return,
            .or_ => |x| {
                for (m.b.list(x)) |child| try m.add(child, arm, depth + 1);
                return;
            },
            .value => |x| blk: {
                const v = try m.endpoint(x) orelse return m.opaque_.append(m.a, arm);
                break :blk .{ .lo = v, .end = v + 1 };
            },
            .range => |x| try m.between(x) orelse return m.opaque_.append(m.a, arm),
            .path => |x| blk: {
                const v = try m.endpoint(x.value.unwrap() orelse return error.PatternConstructor) orelse
                    return m.opaque_.append(m.a, arm);
                break :blk .{ .lo = v, .end = v + 1 };
            },
            .tuple, .ref => if (try irrefutable(m.b, p, depth)) all else return error.PatternProduct,
            .rest, .deref, .box, .slice, .tuple_struct, .struct_, .guard, .err => return error.PatternConstructor,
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
        for (m.opaque_.items) |i| useful[i] = true;
        const all = m.bounds;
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
        return next(links, 0) == n - 1;
    }
};

/// A useless arm is a lint, not a type error.
pub fn analyze(
    a: A,
    ts: ty.Types,
    b: *const hir.Body,
    scrutinee: ty.Ty,
    arms: []const hir.Arm,
    useful: []bool,
) Error!bool {
    var constants: Constants = .{};
    defer constants.deinit(a);
    var m: Matrix = .{
        .a = a,
        .ts = ts,
        .b = b,
        .bounds = domain(ts, scrutinee) orelse whole,
        .constants = &constants,
    };
    defer m.deinit();
    for (arms, 0..) |arm, i| try m.add(arm.pat, i, 0);
    return m.solve(arms, useful);
}

fn binding(
    a: A,
    ts: ty.Types,
    b: *const hir.Body,
    t: *const typed.Typed,
    p: hir.Pat,
    q: anytype,
    valid: bool,
) !?typed.Fault {
    if (try irrefutable(b, p, 0)) return null;
    var useful: [1]bool = undefined;
    if (try coverage(
        a,
        ts,
        b,
        t,
        q,
        t.pat_ty[@backingInt(p)],
        &.{.{ .pat = p, .guard = .none, .body = b.value }},
        &useful,
        valid,
    )) {
        return null;
    }
    return .{ .code = .refutable, .origin = b.pat_origins[@backingInt(p)] };
}

/// What is wrong with a constant or an end of a range that a pattern names, by itself.
fn operands(a: A, ts: ty.Types, b: *const hir.Body, t: *const typed.Typed, q: anytype) !?typed.Fault {
    for (b.pats, 0..) |node, i| {
        const ends: [2]hir.Opt(hir.Expr) = switch (node) {
            .path => .{ .of(compared(b, t, i) orelse continue), .none },
            .range => |x| .{ x.start, x.end },
            // The type of a C string has no parts that a pattern can name.
            .value => |e| if (b.exprs[@backingInt(e)] == .lit and b.exprs[@backingInt(e)].lit == .c_str)
                return .{ .code = .other, .origin = b.pat_origins[i] }
            else
                continue,
            else => continue,
        };
        for (ends) |end| {
            if (end.unwrap()) |e| {
                const origin = b.expr_origins[@backingInt(e)];
                if (try Constants.open(ts, b, t, q, e)) {
                    return .{ .code = .open_constant, .origin = origin, .a = t.pat_ty[i] };
                }
                if (b.exprs[@backingInt(e)] != .path or
                    textual(ts, t.pat_ty[i]) or
                    (ts.tag(t.pat_ty[i]) == .prim and domain(ts, t.pat_ty[i]) != null))
                {
                    continue;
                }
                const v = try Constants.value(ts, b, t, q, e) orelse continue;
                if (try unordered(ts, v, 0)) return .{ .code = .other, .origin = origin };
            }
        }
        if (node == .range) {
            if (try emptied(a, ts, b, t, q, node.range, t.pat_ty[i])) |e| {
                return .{
                    .code = .integer_out_of_range,
                    .origin = b.expr_origins[@backingInt(e)],
                    .a = t.pat_ty[i],
                };
            }
        }
    }
    return null;
}

pub fn run(a: A, ts: ty.Types, b: *const hir.Body, t: *const typed.Typed, q: anytype) !?typed.Fault {
    if (try operands(a, ts, b, t, q)) |fault| return fault;
    for (b.params) |p| if (try binding(a, ts, b, t, p, q, true)) |fault| return fault;
    for (b.stmts) |stmt| {
        if (stmt == .let and stmt.let.else_ == .none) {
            if (try binding(
                a,
                ts,
                b,
                t,
                stmt.let.pat,
                q,
                if (stmt.let.init.unwrap()) |e| try known(b, ts, t, q, e, 0) else true,
            )) |fault| {
                return fault;
            }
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
        if (!try coverage(
            a,
            ts,
            b,
            t,
            q,
            t.expr_ty[@backingInt(node.match.value)],
            arms,
            useful,
            try known(b, ts, t, q, node.match.value, 0),
        ))
            return if (node.match.source == .for_)
                .{ .code = .refutable, .origin = b.pat_origins[@backingInt(arms[0].pat)] }
            else
                .{ .code = .non_exhaustive, .origin = b.expr_origins[i] };
    }
    return null;
}

pub fn bounds(ts: ty.Types, b: *const hir.Body, q: anytype, value: ty.Ty) !Span {
    var t = value;
    var borrowed = false;
    while (ts.tag(t) == .ref) {
        t = ts.field(t, .ref, .ty);
        borrowed = true;
    }
    if (domain(ts, t)) |s| {
        if (borrowed and s.end == 0) return whole;
        return s;
    }
    return switch (ts.get(t)) {
        .adt => |x| blk: {
            const adt = try q.adt(x.def);
            const hidden = adt.kind == .enum_ and adt.flags.non_exhaustive and x.def.crate != b.owner.crate;
            break :blk Span{
                .lo = 0,
                .end = adt.variants.len + @as(usize, @intFromBool(hidden or (borrowed and adt.variants.len == 0))),
            };
        },
        .slice => Span{ .lo = 0, .end = 1 << 64 },
        else => whole,
    };
}

/// The constant that a pattern compares with, when its value has parts.
pub fn parts(m: *const Matrix, p: hir.Pat) ?ty.Term {
    const e = switch (m.b.pats[@backingInt(p)]) {
        .path => |x| x.value.unwrap() orelse return null,
        .value => |x| x,
        else => return null,
    };
    const v = m.constants.values.get(e) orelse return null;
    return if (m.ts.tag(v) == .ct_tree) v else null;
}

pub fn flat(m: *Matrix, ts: ty.Types, t: *const typed.Typed, p: hir.Pat, i: usize, depth: u32) Error!void {
    if (depth > nesting.limit) return error.PatternDepth;
    const b = m.b;
    const index = @backingInt(p);
    if (parts(m, p) != null or unions.tested(b, ts, t, p) != null) return error.PatternProduct;
    switch (b.pats[index]) {
        .ref => |x| return flat(m, ts, t, x.pat, i, depth + 1),
        .bind => |x| if (x.sub.unwrap()) |s| return flat(m, ts, t, s, i, depth + 1),
        .or_ => |x| {
            for (b.list(x)) |s| try flat(m, ts, t, s, i, depth + 1);
            return;
        },
        .value => |e| {
            const n = b.exprs[@backingInt(e)];
            // The only byte string that is every value of its length.
            if (n == .lit and n.lit == .byte_str and n.lit.byte_str == .empty) return m.emit(i, .{ .lo = 0, .end = 1 });
        },
        .path, .tuple_struct, .struct_ => if (t.pat_resolution[index] == .variant) {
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
                if (n == .rest or
                    (n == .bind and n.bind.sub != .none and b.pats[@backingInt(n.bind.sub.unwrap().?)] == .rest))
                {
                    rest = true;
                } else {
                    len += 1;
                }
            }
            if (ts.tag(t.pat_ty[index]) == .array) return m.emit(i, .{ .lo = 0, .end = 1 });
            return m.emit(i, .{ .lo = len, .end = if (rest) m.bounds.end else len + 1 });
        },
        else => {},
    }
    try m.add(p, i, depth);
}

pub fn coverage(
    a: A,
    ts: ty.Types,
    b: *const hir.Body,
    t: *const typed.Typed,
    q: anytype,
    scrutinee: ty.Ty,
    arms: []const hir.Arm,
    useful: []bool,
    valid: bool,
) !bool {
    var constants: Constants = .{};
    defer constants.deinit(a);
    if (try cover(a, ts, b, t, q, scrutinee, arms, useful, valid, &constants)) return true;
    if (constants.missing.items.len == 0) return false;
    if (!try constants.evaluate(a, ts, b, t, q)) return error.GapOpenConstantPattern;
    return cover(a, ts, b, t, q, scrutinee, arms, useful, valid, &constants);
}

fn cover(
    a: A,
    ts: ty.Types,
    b: *const hir.Body,
    t: *const typed.Typed,
    q: anytype,
    scrutinee: ty.Ty,
    arms: []const hir.Arm,
    useful: []bool,
    valid: bool,
    constants: *Constants,
) !bool {
    var m: Matrix = .{ .a = a, .ts = ts, .b = b, .bounds = try bounds(ts, b, q, scrutinee), .constants = constants };
    defer m.deinit();
    for (arms, 0..) |arm, i| flat(&m, ts, t, arm.pat, i, 0) catch |err| {
        if (err != error.PatternProduct) return err;
        var z: @import("product.zig").Product = .{
            .a = a,
            .ts = ts,
            .b = b,
            .t = t,
            .scratch = .{ .a = a, .ts = ts, .b = b, .bounds = whole, .constants = constants },
        };
        return try z.solve(q, arms, useful, valid) or valid and try empty(ts, q, b.owner, scrutinee, 0);
    };
    if (try m.solve(arms, useful)) return true;
    if (!valid) return false;
    switch (ts.get(scrutinee)) {
        .adt => |x| {
            const adt = try q.adt(x.def);
            if (adt.kind == .union_) return false;
            for (adt.variants, 0..) |v, i| {
                if (try hollow(ts, q, b.owner, adt.kind == .enum_, v, x.args, 0)) {
                    try m.emit(arms.len, .{ .lo = i, .end = @as(i130, i) + 1 });
                }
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
    if (depth > nesting.limit) return error.PatternDepth;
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
    if (ts.get(at) == .adt and (try q.adt(ts.field(at, .adt, .def))).kind == .union_) return false;
    return known(b, ts, t, q, base, depth + 1);
}

/// Adds the variants of the enum `t` that are visibly empty.
pub fn hollows(a: A, ts: ty.Types, q: anytype, owner: Def, t: ty.Ty, out: *ArrayList(u32)) !void {
    const x = ts.get(t).adt;
    const adt = try q.adt(x.def);
    if (adt.kind != .enum_) return;
    for (adt.variants, 0..) |v, i| if (try hollow(ts, q, owner, true, v, x.args, 0)) try out.append(a, @intCast(i));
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
        .array => |x| return ts.tag(x.len) == .ct_int and
            ts.field(x.len, .ct_int, .w0) != 0 and
            try empty(ts, q, owner, x.elem, depth + 1),
        .adt => |x| {
            const adt = try q.adt(x.def);
            if (adt.kind == .union_ or (adt.flags.non_exhaustive and x.def.crate != owner.crate)) return false;
            for (adt.variants) |v| if (!try hollow(ts, q, owner, adt.kind == .enum_, v, x.args, depth)) return false;
            return true;
        },
        else => return false,
    }
}
