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
pub const Pair = struct { lo: V, hi: V };

fn minus(b: *Builder, x: Pair, y: Pair) !Pair {
    const borrow = try b.cmp(.cmp_ult, x.lo, y.lo);
    return .{ .lo = try b.sub(x.lo, y.lo), .hi = try b.sub(try b.sub(x.hi, y.hi), borrow) };
}
fn choose(b: *Builder, cond: V, x: Pair, y: Pair) !Pair {
    return .{ .lo = try b.select(.u64, cond, x.lo, y.lo), .hi = try b.select(.u64, cond, x.hi, y.hi) };
}
fn negate(b: *Builder, x: Pair) !Pair {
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
    return .{ .lo = try b.bitOr(try b.add(p.lo, p.lo), bit), .hi = try b.bitOr(try b.add(p.hi, p.hi), try b.lsr(p.lo, try b.constU64(63))) };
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
    const head = try b.createBlock();
    const exit = try b.createBlock();
    const base: u32 = @intCast(c.body.locals.len * 2);
    if (base > std.math.maxInt(u32) - 4) return error.TooManyLocals;
    const init = [_]V{ dividend.lo, dividend.hi, z, z, try b.constU64(128) };
    for (init, 0..) |v, i| try b.writeVar(base + @as(u32, @intCast(i)), b.current_block, v);
    try b.jump(head);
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
    const result = if (rem) next_r else next_q;
    if (!signed) return result;
    return choose(b, if (rem) sx else try b.bitXor(sx, sy), try negate(b, result), result);
}
pub fn value(c: *Context, r: graph.Rvalue, signed: bool) !Pair {
    const b = c.b;
    switch (r) {
        .use => |x| return c.pair(x),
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
            if (x.kind != .int_to_int) return error.GapCast;
            if (wide(try c.operandType(x.value))) return c.pair(x.value);
            const from = try c.integer(x.value);
            const lo = try from.extend(b, try c.operand(x.value));
            return .{ .lo = lo, .hi = if (from.signed) try b.asr(lo, try b.constU64(63)) else try b.constU64(0) };
        },
        inline .binary, .unchecked => |x| {
            const l = try c.pair(x.lhs);
            if (x.op == .shl or x.op == .shr) {
                const amount = if (wide(try c.operandType(x.rhs))) (try c.pair(x.rhs)).lo else try c.operand(x.rhs);
                return shiftPair(b, l, amount, x.op == .shr, signed);
            }
            const y = try c.pair(x.rhs);
            switch (x.op) {
                .add, .sub => {
                    const add = x.op == .add;
                    const lo = if (add) try b.add(l.lo, y.lo) else try b.sub(l.lo, y.lo);
                    const carry = try b.cmp(.cmp_ult, if (add) lo else l.lo, if (add) l.lo else y.lo);
                    const hi = if (add) try b.add(try b.add(l.hi, y.hi), carry) else try b.sub(try b.sub(l.hi, y.hi), carry);
                    return .{ .lo = lo, .hi = hi };
                },
                .mul => {
                    const cross = try b.add(try b.mul(l.hi, y.lo), try b.mul(l.lo, y.hi));
                    return .{ .lo = try b.mul(l.lo, y.lo), .hi = try b.add(try b.umulh(l.lo, y.lo), cross) };
                },
                .bit_and, .bit_or, .bit_xor => return .{ .lo = try binary(b, .{ .bits = 64 }, x.op, l.lo, y.lo), .hi = try binary(b, .{ .bits = 64 }, x.op, l.hi, y.hi) },
                .div, .rem => return divide(c, l, y, signed, x.op == .rem),
                .shl, .shr, .lt, .le, .gt, .ge, .eq, .ne, .cmp, .offset => return error.InvalidWideOperation,
            }
        },
        else => return error.GapWideRvalue,
    }
}
// Shifting a limb by 64 wraps to zero bits on both targets. Select the
// cross-limb contribution explicitly at multiples of 64.
fn shiftPair(b: *Builder, x: Pair, amount: V, right: bool, signed: bool) !Pair {
    const zero = try b.constU64(0);
    const n = try b.bitAnd(amount, try b.constU64(63));
    const over = try b.cmp(.cmp_ne, try b.bitAnd(amount, try b.constU64(64)), zero);
    const reverse = try b.bitAnd(try b.sub(zero, n), try b.constU64(63));
    const src = if (right) x.hi else x.lo;
    const cross = try b.select(.u64, try b.cmp(.cmp_eq, n, zero), zero, if (right) try b.shl(src, reverse) else try b.lsr(src, reverse));
    if (right) {
        const hi = if (signed) try b.asr(x.hi, n) else try b.lsr(x.hi, n);
        const fill = if (signed) try b.asr(x.hi, try b.constU64(63)) else zero;
        return .{ .lo = try b.select(.u64, over, hi, try b.bitOr(try b.lsr(x.lo, n), cross)), .hi = try b.select(.u64, over, fill, hi) };
    }
    const lo = try b.shl(x.lo, n);
    return .{ .lo = try b.select(.u64, over, zero, lo), .hi = try b.select(.u64, over, lo, try b.bitOr(try b.shl(x.hi, n), cross)) };
}

test "rust.code wide division, remainder, unary, comparisons and switches" {
    const native = @import("native_test.zig");
    const a = std.testing.allocator;
    const global = try a.create(ty.Global);
    defer a.destroy(global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const alloc = arena.allocator();
    for ([_][]const u8{ "i", "u" }) |sign| {
        for ([_][]const u8{ "eq", "ne", "lt", "le", "gt", "ge", "div", "rem", "neg", "not" }, 0..) |op, i| {
            errdefer std.debug.print("wide {s} {s}\n", .{ sign, op });
            const prefix = try std.fmt.allocPrint(alloc, "2 {s} {s}64 {s}64 {s}128 {s}128; 3 cast 1; 4 cast 2; 3 mul 3 3;", .{ if (i < 6) "bool" else "u64", sign, sign, sign, sign });
            const body = try native.parse(alloc, if (i < 6) try std.fmt.allocPrint(alloc, "{s} 0 {s} 3 4; ret", .{ prefix, op }) else try std.fmt.allocPrint(alloc, "{s} 3 {s} 3{s}; 3 shr 3 2; 0 cast 3; ret", .{ prefix, op, if (i < 8) " 4" else "" }));
            try native.runCases(ts, &body, i == 6 or i == 7);
        }
    }
    const sw = try native.parse(alloc, "2 u64 u64 u64 u128; 3 cast 1; 3 mul 3 3; switch 3 1 0 2 18446744073709551616 2; 0 copy 1; ret; 0 copy 2; ret");
    try native.runCases(ts, &sw, false);
}

test "rust.code full width division preserves both result limbs" {
    const native = @import("native_test.zig");
    const a = std.testing.allocator;
    const global = try a.create(ty.Global);
    defer a.destroy(global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const alloc = arena.allocator();
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    var random = std.Random.DefaultPrng.init(459678);
    const rng = random.random();
    for ([_][]const u8{ "i128", "u128" }) |kind| {
        for ([_][]const u8{ "div", "rem" }) |op| {
            const body = try native.parse(alloc, try std.fmt.allocPrint(alloc, "2 {s} {s} {s}; 0 {s} 1 2; ret", .{ kind, kind, kind, op }));
            var module: ssa.Module = .{};
            const id = try module.addFunction(alloc, try lower.lower(alloc, ts, &body));
            var code = try native.publish(alloc, &module);
            defer code.deinit();
            const run = try code.getFn(*const fn (u64, u64, u64, u64) callconv(.c) u128, id);
            for (0..4096) |i| {
                defer _ = scratch.reset(.retain_capacity);
                const x = if (i < 128) @as(u128, 1) << @intCast(i) else rng.int(u128);
                const y = if (i < 128) x else @max(1, rng.int(u128) >> rng.int(u7));
                const expected = try lower.eval(scratch.allocator(), ts, &body, &.{ x, y });
                try std.testing.expectEqual(expected, run(@truncate(x), @truncate(x >> 64), @truncate(y), @truncate(y >> 64)));
            }
        }
    }
}
