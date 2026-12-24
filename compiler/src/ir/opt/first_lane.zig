//! The number of the first byte that a mask has, by the bits of a word instead of a minimum over numbers.
//!
//! A library finds the first lane of a mask with operations that every vector has: it puts the number of each lane
//! where the mask has ones and 255 everywhere else, and takes the least. That needs the numbers in a register, and the
//! answer has to come out of the vector before anyone can ask whether there was a lane at all. Four bits of each lane
//! fit in one word (`shrn`). It is zero where no lane was found, and the zeros below its lowest one count the lanes
//! before the first, four for each.
//!
//! So `min(~mask | 0..15)` becomes `word == 0 ? 255 : trailing(word) / 4`. The test of the answer against 255 then is
//! a test of the word, and `flow` drops the choice where the answer is used behind that test.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const bit_count = @import("bit_count.zig");
const vector_rules = @import("vector_rules.zig");
const Facts = @import("rules.zig").Facts;
const Bits = @import("../../fast/bitset.zig").Bitset;
const Plan = @import("rewrite.zig");
const Place = @import("memory_ssa.zig").Place;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const NONE = ssa.NONE;

const numbers = numbers: {
    var all: [16]u8 = undefined;
    for (&all, 0..) |*lane, i| lane.* = i;
    break :numbers all;
};

pub fn run(a: A, f: *F, module: *const ssa.Module, scratch: A) !bool {
    const ops = f.insts.items(.op);
    const least = ssa.VectorOp.min.encode();
    for (ops, f.insts.items(.aux)) |op, aux| {
        if (op == .v128 and aux == least) break;
    } else return false;

    var constants: Bits = try .init(scratch, ops.len);
    defer constants.deinit(scratch);
    var none: Bits = try .init(scratch, 0);
    defer none.deinit(scratch);
    const values = try scratch.alloc(u64, ops.len);
    defer scratch.free(values);
    for (ops, values, 0..) |op, *v, i| if (op == .const_u64) {
        constants.set(i);
        v.* = f.constValueAt(i);
    };
    const known: Facts = .{
        .ops = ops,
        .tys = f.insts.items(.ty),
        .lhs = f.insts.items(.lhs),
        .rhs = f.insts.items(.rhs),
        .aux = f.insts.items(.aux),
        .is_const = constants,
        .is_bool = none,
        .values = values,
    };
    var plan: Plan = .{ .a = scratch, .base = ops.len };
    defer plan.deinit();
    for (ops, 0..) |op, i| {
        if (op != .v128 or known.aux[i] != least) continue;
        const found = vector_rules.outside(&known, known.lhs[i]) orelse continue;
        if (!counts(f, module, found.other)) continue;
        const four = try plan.emit(ssa.Inst.makeConst(.u64, 4));
        const word = try plan.emit(.{ .op = .v128, .ty = .u64, .lhs = found.mask, .rhs = four, .aux = ssa.VectorOp.shrn.encode() });
        const nowhere = try plan.emit(.{ .op = .cmp_eq, .ty = .i1, .lhs = word, .rhs = try plan.emit(ssa.Inst.makeConst(.u64, 0)) });
        const lane = try plan.immediate(.lsr, try bit_count.trailing(&plan, word), 2);
        const all = try plan.emit(ssa.Inst.makeConst(.u64, 255));
        _ = try plan.emit(.{ .op = .select, .ty = .u64, .lhs = nowhere, .rhs = all, .aux = lane });
        try plan.stage(@intCast(i), .replace);
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

/// Whether `v` holds the number of each byte.
fn counts(f: *const F, module: *const ssa.Module, v: Id) bool {
    if (v >= f.insts.len) return false;
    const x = f.insts.get(v);
    if (x.op != .load128) return false;
    const from: Place = .of(f, x.lhs, true);
    if (!from.known) return false;
    const data = module.constant(f.insts.get(from.from));
    const at = from.at +% x.rhs;
    if (at > data.bytes.len or data.bytes.len - at < numbers.len) return false;
    return std.mem.eql(u8, data.bytes[@intCast(at)..][0..numbers.len], &numbers);
}

const testing = std.testing;

/// `min(~(bytes == 7) | text)` for the two words of `bytes`, and what the library makes of it: the lane, or 16.
fn example(a: A, text: u32, swapped: bool, whole: bool) !F {
    var b = try ssa.SsaBuilder.init(a, "first", &.{ .u64, .u64 }, .u64);
    b.switchToBlock(try b.createBlock());
    const x = try b.v128(.vwords, try b.param(0), try b.param(1));
    const seven = try b.constU64(7);
    const mask = try b.v128(.veq_u8x16, x, try b.v128(.splat, seven, NONE));
    const ones = try b.constU64(std.math.maxInt(u64));
    const outside = try b.v128(.vxor128, mask, try b.v128(.vsplat64, ones, NONE));
    const lanes = try b.load128(.u8x16, try b.strPtr(text, 16), 0);
    const each = if (swapped) try b.v128(.vor128, lanes, outside) else try b.v128(.vor128, outside, lanes);
    var least = try b.v128(.min, each, NONE);
    if (whole) {
        const all = try b.constU64(255);
        const byte = try b.binop(.bit_and, .u64, least, all);
        const top = try b.constU64(56);
        const lane = try b.binop(.asr, .u64, try b.binop(.shl, .u64, least, top), top);
        const some = try b.select(.u64, try b.cmp(.cmp_eq, byte, all), try b.constU64(0), lane);
        least = try b.select(.u64, try b.cmp(.cmp_ne, byte, all), some, try b.constU64(16));
    }
    try b.ret(least);
    return b.finish();
}

fn checkExample(a: A, m: *const ssa.Module, f: *const F, nowhere: u64) !void {
    try ssa.validateFunc(a, f, null);
    // No lane, then each lane alone and with all behind it.
    for (0..33) |n| {
        var bytes: [16]u8 = undefined;
        for (&bytes, 0..) |*byte, i| byte.* = if (n != 0 and (i == (n - 1) / 2 or n % 2 == 0 and i > (n - 1) / 2)) 7 else 8;
        const words: [2]u64 = @bitCast(bytes);
        var machine: ssa.Interp = .init(a, m, .{});
        const got = try machine.run(f, &.{ .{ .word = words[0] }, .{ .word = words[1] } });
        try testing.expectEqual(if (n == 0) nowhere else (n - 1) / 2, try got.bits());
    }
}

test "the least number of a lane of a mask is a count of zeros" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    const right = try m.addRodata(a, &numbers);
    const wrong = try m.addRodata(a, &([_]u8{1} ++ numbers[1..].*));
    for ([_]bool{ false, true }) |swapped| {
        var f = try example(a, right, swapped, false);
        try checkExample(a, &m, &f, 255);
        try testing.expect(try run(a, &f, &m, a));
        try checkExample(a, &m, &f, 255);
        var other = try example(a, wrong, swapped, false);
        try testing.expect(!try run(a, &other, &m, a));
    }
}

test "the lane or the number of lanes is one count without a choice" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var f = try example(a, try m.addRodata(a, &numbers), false, true);
    try checkExample(a, &m, &f, 16);
    var scratch: ssa.jobs.Scratch = undefined;
    scratch.init(a);
    defer scratch.deinit();
    _ = try @import("pipeline.zig").optimize(.release, a, &f, &scratch, &.{}, .{ .module = &m }, null);
    try checkExample(a, &m, &f, 16);
    for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
        try testing.expect(op != .select and op != .load128);
        try testing.expect(op != .v128 or aux != ssa.VectorOp.min.encode());
    }
}
