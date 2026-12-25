const std = @import("std");
const ty = @import("../types/ty.zig");
const graph = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig");
const Context = lower.Context;
const Builder = ssa.SsaBuilder;
const V = ssa.ValueId;
const wide = lower.wide;
const binary = lower.binary;
const places = @import("places.zig");
const floats = @import("floats.zig");
const values = @import("values.zig");
const fmt = std.fmt;
const heap = std.heap;
const testing = std.testing;
pub const Pair = struct { lo: V, hi: V };

pub fn constant(b: *Builder, x: u128) !Pair {
    return .{ .lo = try b.constU64(@truncate(x)), .hi = try b.constU64(@intCast(x >> 64)) };
}

pub fn minus(b: *Builder, x: Pair, y: Pair) !Pair {
    const borrow = try b.cmp(.cmp_ult, x.lo, y.lo);
    return .{ .lo = try b.sub(x.lo, y.lo), .hi = try b.sub(try b.sub(x.hi, y.hi), borrow) };
}

pub fn choose(b: *Builder, cond: V, x: Pair, y: Pair) !Pair {
    return .{ .lo = try b.select(.u64, cond, x.lo, y.lo), .hi = try b.select(.u64, cond, x.hi, y.hi) };
}

pub fn negate(b: *Builder, x: Pair) !Pair {
    const z = try b.constU64(0);
    return minus(b, .{ .lo = z, .hi = z }, x);
}

pub fn compare(b: *Builder, op: graph.BinaryOp, x: Pair, y: Pair, signed: bool) !V {
    switch (op) {
        .eq, .ne => {
            const diff = try b.bitOr(try b.bitXor(x.hi, y.hi), try b.bitXor(x.lo, y.lo));
            return b.cmp(if (op == .eq) .cmp_eq else .cmp_ne, diff, try b.constU64(0));
        },
        .lt, .le, .gt, .ge => {
            const same = try b.cmp(.cmp_eq, x.hi, y.hi);
            const low = try binary(b, .{ .bits = 64 }, op, x.lo, y.lo);
            const high = try binary(b, .{ .bits = 64, .signed = signed }, op, x.hi, y.hi);
            return b.select(.i1, same, low, high);
        },
        .cmp => return error.GapThreeWayComparison,
        else => return error.InvalidWideComparison,
    }
}

fn shiftIn(b: *Builder, p: Pair, bit: V) !Pair {
    return .{
        .lo = try b.bitOr(try b.add(p.lo, p.lo), bit),
        .hi = try b.bitOr(try b.add(p.hi, p.hi), try b.lsr(p.lo, try b.constU64(63))),
    };
}

// The shifted remainder is bounded by the dividend prefix, so no
// 129th bit is needed. The quotient replaces consumed dividend bits.
fn divide(c: *Context, x: Pair, y: Pair, signed: bool, rem: bool) !Pair {
    const b = c.b;
    const z = try b.constU64(0);
    const sx = if (signed) try b.cmp(.cmp_lt, x.hi, z) else z;
    const sy = if (signed) try b.cmp(.cmp_lt, y.hi, z) else z;
    const dividend = if (signed) try choose(b, sx, try negate(b, x), x) else x;
    const divisor = if (signed) try choose(b, sy, try negate(b, y), y) else y;
    const word = try b.createBlock();
    const head = try b.createBlock();
    const exit = try b.createBlock();
    const base: u32 = @intCast(c.body.locals.len * lower.stride);
    if (base > std.math.maxInt(u32) - 4) return error.TooManyLocals;
    const init = [_]V{ dividend.lo, dividend.hi, z, z, try b.constU64(128) };
    for (init, 0..) |v, i| try b.writeVar(base + @as(u32, @intCast(i)), b.current_block, v);
    // Widening a word for intermediate arithmetic need not cost 128
    // rounds when both magnitudes still fit. Leave zero on the old path.
    const fits = try b.cmp(.cmp_eq, try b.bitOr(dividend.hi, divisor.hi), z);
    const nonzero = try b.cmp(.cmp_ne, divisor.lo, z);
    try b.branch(try b.binop(.bit_and, .i1, fits, nonzero), word, head);
    b.switchToBlock(word);
    const output = if (rem) base + 2 else base;
    const low = if (rem) try b.urem(dividend.lo, divisor.lo) else try b.udiv(dividend.lo, divisor.lo);
    try b.writeVar(output, word, low);
    try b.writeVar(output + 1, word, z);
    try b.jump(exit);
    b.switchToBlock(head);
    const q = Pair{ .lo = try b.readVar(base, head), .hi = try b.readVar(base + 1, head) };
    const r = Pair{ .lo = try b.readVar(base + 2, head), .hi = try b.readVar(base + 3, head) };
    const count = try b.readVar(base + 4, head);
    const trial = try shiftIn(b, r, try b.lsr(q.hi, try b.constU64(63)));
    const take = try compare(b, .ge, trial, divisor, false);
    const next_r = try choose(b, take, try minus(b, trial, divisor), trial);
    const next_q = try shiftIn(b, q, take);
    const left = try b.sub(count, try b.constU64(1));
    const next = [_]V{ next_q.lo, next_q.hi, next_r.lo, next_r.hi, left };
    for (next, 0..) |v, i| try b.writeVar(base + @as(u32, @intCast(i)), head, v);
    try b.branch(try b.cmp(.cmp_ne, left, z), head, exit);
    b.switchToBlock(exit);
    const result = Pair{ .lo = try b.readVar(output, exit), .hi = try b.readVar(output + 1, exit) };
    if (!signed) return result;
    return choose(b, if (rem) sx else try b.bitXor(sx, sy), try negate(b, result), result);
}

/// The canonical pair of the low `t.bits` bits.
fn narrow(b: *Builder, t: lower.Integer, v: Pair) !Pair {
    if (t.bits == 128) return v;
    const top: lower.Integer = .{ .bits = t.bits - 64, .signed = t.signed };
    return .{
        .lo = v.lo,
        .hi = if (t.signed) try top.extend(b, v.hi) else try b.bitAnd(v.hi, try b.constU64(top.mask())),
    };
}

/// From 128 bits to the nearest value of a narrower integer.
pub fn clamp(b: *Builder, t: lower.Integer, v: Pair) !Pair {
    if (t.bits == 128) return v;
    const ones = try b.constU64(std.math.maxInt(u64));
    const high = (@as(u64, 1) << @intCast(t.bits - 64 - @as(u8, @intFromBool(t.signed)))) - 1;
    const max: Pair = .{ .lo = ones, .hi = try b.constU64(high) };
    const capped = try choose(b, try compare(b, .gt, v, max, t.signed), max, v);
    if (!t.signed) return capped;
    const min: Pair = .{ .lo = try b.constU64(0), .hi = try b.constU64(~high) };
    return choose(b, try compare(b, .lt, v, min, true), min, capped);
}

pub fn value(c: *Context, r: graph.Rvalue, dest: ty.Ty) !Pair {
    const t: lower.Integer = if (lower.wideInteger(c.ts, dest)) try .any(c.ts, dest) else .{ .bits = 128 };
    const v = try whole(c, r, t);
    return if (r == .use) v else narrow(c.b, t, v);
}

fn whole(c: *Context, r: graph.Rvalue, t: lower.Integer) !Pair {
    const b = c.b;
    const signed = t.signed;
    switch (r) {
        .use => |x| return c.pair(x),
        .discriminant => |src| return @import("enums.zig").discriminant(c, src),
        .unary => |x| {
            const v = try c.pair(x.value);
            switch (x.op) {
                .neg => return negate(b, v),
                .not => {
                    const ones = try b.constU64(std.math.maxInt(u64));
                    return .{ .lo = try b.bitXor(v.lo, ones), .hi = try b.bitXor(v.hi, ones) };
                },
                .ptr_metadata => return error.InvalidWideOperation,
            }
        },
        .cast => |x| {
            if (x.kind == .float_to_int) {
                const from = try c.operandType(x.value);
                if (floats.kind(from) == null) return error.InvalidFloatType;
                return (try floats.toInt(c, try c.operand(x.value), x.ty)).pair;
            }
            if (x.kind == .expose_address) {
                try places.thinWith(c.ts, try c.operandType(x.value), c.records);
                return .{ .lo = try floats.bits(b, try c.operand(x.value), .u64), .hi = try b.constU64(0) };
            }
            if (x.kind != .int_to_int) return error.GapCast;
            if (wide(c.ts, try c.operandType(x.value))) return c.pair(x.value);
            const from = try c.integer(x.value);
            const lo = try from.extend(b, try c.operand(x.value));
            return .{ .lo = lo, .hi = if (from.signed) try b.asr(lo, try b.constU64(63)) else try b.constU64(0) };
        },
        inline .binary, .unchecked => |x| {
            const l = try c.pair(x.lhs);
            if (x.op == .shl or x.op == .shr) {
                return shiftPair(b, l, try t.amount(b, try c.shiftBy(t, x.rhs)), x.op == .shr, signed);
            }
            const y = try c.pair(x.rhs);
            switch (x.op) {
                .add => return plus(b, l, y),
                .sub => return minus(b, l, y),
                .mul => return product(b, l, y),
                .bit_and, .bit_or, .bit_xor => return .{
                    .lo = try binary(b, .{ .bits = 64 }, x.op, l.lo, y.lo),
                    .hi = try binary(b, .{ .bits = 64 }, x.op, l.hi, y.hi),
                },
                .div, .rem => return divide(c, l, y, signed, x.op == .rem),
                .shl, .shr, .lt, .le, .gt, .ge, .eq, .ne, .cmp, .offset => return error.InvalidWideOperation,
            }
        },
        else => return error.GapWideRvalue,
    }
}

// Shifting a limb by 64 wraps to zero bits on both targets. Select the
// cross-limb contribution explicitly at multiples of 64.
pub fn shiftPair(b: *Builder, x: Pair, amount: V, right: bool, signed: bool) !Pair {
    const zero = try b.constU64(0);
    const n = try b.bitAnd(amount, try b.constU64(63));
    const over = try b.cmp(.cmp_ne, try b.bitAnd(amount, try b.constU64(64)), zero);
    const reverse = try b.bitAnd(try b.sub(zero, n), try b.constU64(63));
    const src = if (right) x.hi else x.lo;
    const cross = try b.select(
        .u64,
        try b.cmp(.cmp_eq, n, zero),
        zero,
        if (right) try b.shl(src, reverse) else try b.lsr(src, reverse),
    );
    if (right) {
        const hi = if (signed) try b.asr(x.hi, n) else try b.lsr(x.hi, n);
        const fill = if (signed) try b.asr(x.hi, try b.constU64(63)) else zero;
        return .{
            .lo = try b.select(.u64, over, hi, try b.bitOr(try b.lsr(x.lo, n), cross)),
            .hi = try b.select(.u64, over, fill, hi),
        };
    }
    const lo = try b.shl(x.lo, n);
    return .{
        .lo = try b.select(.u64, over, zero, lo),
        .hi = try b.select(.u64, over, lo, try b.bitOr(try b.shl(x.hi, n), cross)),
    };
}

fn product(b: *Builder, x: Pair, y: Pair) !Pair {
    const cross = try b.add(try b.mul(x.hi, y.lo), try b.mul(x.lo, y.hi));
    return .{ .lo = try b.mul(x.lo, y.lo), .hi = try b.add(try b.umulh(x.lo, y.lo), cross) };
}

fn productOverflow(b: *Builder, x: Pair, y: Pair, v: Pair, signed: bool) !V {
    const z = try b.constU64(0);
    const sx = if (signed) try b.cmp(.cmp_lt, x.hi, z) else z;
    const sy = if (signed) try b.cmp(.cmp_lt, y.hi, z) else z;
    const a = if (signed) try choose(b, sx, try negate(b, x), x) else x;
    const d = if (signed) try choose(b, sy, try negate(b, y), y) else y;
    // Unsigned terms never cancel. Any nonzero term above bit 127,
    // or a carry out of the middle column, makes the magnitude too large.
    const both = try b.bitAnd(try b.cmp(.cmp_ne, a.hi, z), try b.cmp(.cmp_ne, d.hi, z));
    const high = try b.bitOr(try b.umulh(a.lo, d.hi), try b.umulh(a.hi, d.lo));
    const middle = try b.umulh(a.lo, d.lo);
    const partial = try b.add(middle, try b.mul(a.lo, d.hi));
    const negative = if (signed) try b.bitXor(sx, sy) else z;
    const magnitude = if (signed) try choose(b, negative, try negate(b, v), v) else v;
    const carry = try b.bitOr(try b.cmp(.cmp_ult, partial, middle), try b.cmp(.cmp_ult, magnitude.hi, partial));
    const overflow = try b.bitOr(try b.bitOr(carry, both), try b.cmp(.cmp_ne, high, z));
    if (!signed) return overflow;
    const sign = try b.constU64(1 << 63);
    const min = try b.bitAnd(try b.cmp(.cmp_eq, magnitude.hi, sign), try b.cmp(.cmp_eq, magnitude.lo, z));
    const allowed = try b.bitAnd(negative, min);
    return b.bitOr(overflow, try b.bitAnd(try b.cmp(.cmp_ule, sign, magnitude.hi), try b.cmp(.cmp_eq, allowed, z)));
}

pub fn checked(c: *Context, dest: places.Slot, x: @FieldType(graph.Rvalue, "checked"), t: lower.Integer) !void {
    const b = c.b;
    const signed = t.signed;
    const a = try c.pair(x.lhs);
    const shift = x.op == .shl or x.op == .shr;
    const y = if (shift and !wide(c.ts, try c.operandType(x.rhs)))
        Pair{ .lo = try c.shiftBy(t, x.rhs), .hi = try b.constU64(0) }
    else
        try c.pair(x.rhs);
    const amount = if (shift) try t.amount(b, try c.shiftBy(t, x.rhs)) else y.lo;
    const raw = switch (x.op) {
        .add => try plus(b, a, y),
        .sub => try minus(b, a, y),
        .mul => try product(b, a, y),
        .shl, .shr => try shiftPair(b, a, amount, x.op == .shr, signed),
        else => return error.InvalidCheckedOperation,
    };
    const v = try narrow(b, t, raw);
    const left = if (t.bits == 128) try b.constU64(0) else try compare(b, .ne, raw, v, false);
    const overflow = switch (x.op) {
        .add, .sub => blk: {
            // A sum of fewer than 128 bits is exact, and a borrow sets every spare bit.
            if (t.bits < 128) break :blk left;
            if (!signed) {
                break :blk if (x.op == .add) try compare(b, .lt, v, a, false) else try compare(b, .lt, a, y, false);
            }
            const diff = try b.bitAnd(try b.bitXor(a.hi, v.hi), try b.bitXor(y.hi, if (x.op == .add) v.hi else a.hi));
            break :blk try b.cmp(.cmp_lt, diff, try b.constU64(0));
        },
        .mul => try b.bitOr(left, try productOverflow(b, a, y, raw, signed)),
        .shl, .shr => try b.bitOr(
            try b.cmp(.cmp_ne, y.hi, try b.constU64(0)),
            try b.cmp(.cmp_ule, try b.constU64(t.bits), y.lo),
        ),
        else => return error.InvalidCheckedOperation,
    };
    try flagged(c, dest, v, overflow);
}

/// Writes `(u128, bool)`, which lives in memory.
pub fn flagged(c: *Context, dest: places.Slot, v: Pair, flag: V) !void {
    const rec = try @import("records.zig").lookup(c.records, dest.t);
    const base = try dest.address(c);
    try values.store(c, rec.fields[0], base, rec.info.offsets[0], .{ .pair = v });
    try values.store(c, rec.fields[1], base, rec.info.offsets[1], .{ .word = flag });
}

pub fn plus(b: *Builder, x: Pair, y: Pair) !Pair {
    const lo = try b.add(x.lo, y.lo);
    const carry = try b.cmp(.cmp_ult, lo, x.lo);
    return .{ .lo = lo, .hi = try b.add(try b.add(x.hi, y.hi), carry) };
}

test "rust.code wide division, remainder, unary, comparisons and switches" {
    const native = @import("native_test.zig");
    const a = testing.allocator;
    const global = try a.create(ty.Global);
    defer a.destroy(global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const alloc = arena.allocator();
    for ([_][]const u8{ "i", "u" }) |sign| {
        for ([_][]const u8{ "eq", "ne", "lt", "le", "gt", "ge", "div", "rem", "neg", "not" }, 0..) |op, i| {
            errdefer std.debug.print("wide {s} {s}\n", .{ sign, op });
            const prefix = try fmt.allocPrint(
                alloc,
                "2 {s} {s}64 {s}64 {s}128 {s}128; 3 cast 1; 4 cast 2; 3 mul 3 3;",
                .{ if (i < 6) "bool" else "u64", sign, sign, sign, sign },
            );
            const body = try native.parse(
                alloc,
                if (i < 6)
                    try fmt.allocPrint(alloc, "{s} 0 {s} 3 4; ret", .{ prefix, op })
                else
                    try fmt.allocPrint(alloc, "{s} 3 {s} 3{s}; 3 shr 3 2; 0 cast 3; ret", .{
                        prefix,
                        op,
                        if (i < 8) " 4" else "",
                    }),
            );
            try native.runCases(ts, &body, i == 6 or i == 7);
        }
    }
    const sw = try native.parse(
        alloc,
        "2 u64 u64 u64 u128; 3 cast 1; 3 mul 3 3; switch 3 1 0 2 18446744073709551616 2; 0 copy 1; ret; 0 copy 2; ret",
    );
    try native.runCases(ts, &sw, false);
}

test "rust.code full width division preserves both result limbs" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    const a = testing.allocator;
    const global = try a.create(ty.Global);
    defer a.destroy(global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const alloc = arena.allocator();
    var scratch = heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    var random = std.Random.DefaultPrng.init(459678);
    const rng = random.random();
    for ([_][]const u8{ "i128", "u128" }) |kind| {
        for ([_][]const u8{ "div", "rem" }) |op| {
            const body = try native.parse(
                alloc,
                try fmt.allocPrint(alloc, "2 {s} {s} {s}; 0 {s} 1 2; ret", .{ kind, kind, kind, op }),
            );
            var module: ssa.Module = .{};
            const id = try module.addFunction(alloc, try lower.lower(alloc, ts, &body));
            var code = try calling.publish(alloc, &module);
            defer code.deinit();
            const run = try code.getFn(*const fn (u64, u64, u64, u64) callconv(.c) u128, id);
            // Both sides of the word-sized magnitude cutoff, including
            // negative operands and wide divisors with a zero low word.
            const high: u128 = 1 << 64;
            const edges = [_]u128{ 1, 3, high - 1, high, high + 1, 0 -% @as(u128, 3), 1 -% high, 0 -% high };
            const pairs = edges.len * edges.len;
            for (0..4096 + pairs) |i| {
                defer _ = scratch.reset(.retain_capacity);
                const x = if (i < 128)
                    @as(u128, 1) << @intCast(i)
                else if (i < 4096)
                    rng.int(u128)
                else
                    edges[(i - 4096) / edges.len];
                const y = if (i < 128)
                    x
                else if (i < 4096)
                    @max(1, rng.int(u128) >> rng.int(u7))
                else
                    edges[(i - 4096) % edges.len];
                const expected = try lower.eval(scratch.allocator(), ts, &body, &.{ x, y });
                try testing.expectEqual(
                    expected,
                    run(@truncate(x), @truncate(x >> 64), @truncate(y), @truncate(y >> 64)),
                );
            }
        }
    }
}

test "rust.code checked wide values and flags survive field projection" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const alloc = arena.allocator();
    const global = try alloc.create(ty.Global);
    try global.init(alloc);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var scratch = heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    var random = std.Random.DefaultPrng.init(3128);
    const rng = random.random();
    for ([_]ty.Prim{ .i128, .u128 }) |kind| {
        const int = ty.Ty.prim(kind);
        const tuple = try ts.make(.{ .tuple = .{ .elems = try ts.list(&.{ .of(.ty, int), .of(.ty, .bool) }) } });
        var body = try native.parse(alloc, "2 bool u128 u128 u128; 3 add 1 2; 0 copy 3; ret");
        const locals = try alloc.dupe(graph.LocalInfo, body.locals);
        body.locals = locals;
        locals[1].ty = int;
        locals[2].ty = int;
        locals[3].ty = tuple;
        var records: @import("records.zig").Table = .{};
        try records.put(alloc, tuple, .{
            .fields = &.{ int, .bool },
            .info = &.{ .size = 32, .alignment = 16, .offsets = &.{ 0, 16 } },
            .c = false,
        });
        const statements = try alloc.dupe(graph.Statement, body.statements);
        body.statements = statements;
        statements[1].assign.value.use.copy.path.len = 1;
        for ([_]graph.BinaryOp{ .add, .sub, .mul, .shl, .shr }) |op| {
            statements[0].assign.value = .{ .checked = .{
                .op = op,
                .lhs = .{ .copy = .of(@fromBackingInt(1)) },
                .rhs = .{ .copy = .of(@fromBackingInt(2)) },
            } };
            for (0..2) |index| {
                locals[0].ty = if (index == 1) .bool else int;
                body.projections = &.{.{ .field = .{ .index = @intCast(index), .ty = locals[0].ty } }};
                var module: ssa.Module = .{};
                const id = try module.addFunction(
                    alloc,
                    try lower.lowerWith(alloc, ts, &body, .{ .records = &records }),
                );
                var code = try calling.publish(alloc, &module);
                defer code.deinit();
                const run = try code.getFn(*const fn (u64, u64, u64, u64) callconv(.c) u128, id);
                const flag = try code.getFn(*const fn (u64, u64, u64, u64) callconv(.c) u64, id);
                const sign = @as(u128, 1) << 127;
                const edges = [_]u128{ 0, 1, 2, 64, 127, 128, sign - 1, sign, sign + 1, ~@as(u128, 0) };
                for (0..2148) |i| {
                    defer _ = scratch.reset(.retain_capacity);
                    const x = if (i < 100) edges[i / 10] else rng.int(u128) >> rng.int(u7);
                    const y = if (i < 100) edges[i % 10] else rng.int(u128) >> rng.int(u7);
                    errdefer std.debug.print("{s} {s} {x} {x} field {d}\n", .{
                        @tagName(kind),
                        @tagName(op),
                        x,
                        y,
                        index,
                    });
                    const expected = try lower.evaluator.program(
                        scratch.allocator(),
                        ts,
                        &body,
                        &.{ x, y },
                        &.{},
                        1_000_000,
                        .{ .table = &records },
                    );
                    const args = .{
                        @as(u64, @truncate(x)),       @as(u64, @truncate(x >> 64)), @as(u64, @truncate(y)),
                        @as(u64, @truncate(y >> 64)),
                    };
                    try testing.expectEqual(
                        expected,
                        if (index == 0) @call(.auto, run, args) else @as(u128, @call(.auto, flag, args)),
                    );
                }
            }
        }
    }
}
