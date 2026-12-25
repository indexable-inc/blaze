//! What a mask of bytes says, by the bits of a word: four for each byte, all zero or all ones.
//!
//! The first byte that a mask has is the least of its numbers.
//! A library finds the first lane of a mask with operations that every vector has: it puts the number of each lane
//! where the mask has ones and 255 everywhere else, and takes the least. That needs the numbers in a register, and the
//! answer has to come out of the vector before anyone can ask whether there was a lane at all. Four bits of each lane
//! fit in one word (`shrn`). It is zero where no lane was found, and the zeros below its lowest one count the lanes
//! before the first, four for each.
//!
//! So `min(~mask | 0..15)` becomes `word == 0 ? 255 : trailing(word) / 4`. The test of the answer against 255 then is
//! a test of the word, and `flow` drops the choice where the answer is used behind that test.
//!
//! A library that asks for that word itself writes it as a shift of each two bytes and the even bytes of that, which
//! is `shrn` too. It keeps one bit of the four, so that counting the bits counts the lanes. Whether there is a lane,
//! and how many zeros are below the first, the word says as well with all four.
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
const math = std.math;

const numbers = numbers: {
    var all: [16]u8 = undefined;
    for (&all, 0..) |*lane, i| lane.* = i;
    break :numbers all;
};

pub fn run(a: A, f: *F, module: *const ssa.Module, scratch: A) !bool {
    const ops = f.insts.items(.op);
    const least = ssa.VectorOp.min.encode();
    const low = ssa.VectorOp.vword0.encode();
    for (ops, f.insts.items(.aux)) |op, aux| {
        if (op == .v128 and (aux == least or aux == low)) break;
    } else return false;

    var constants: Bits = try .init(scratch, ops.len);
    defer constants.deinit(scratch);
    var none: Bits = try .init(scratch, 0);
    defer none.deinit(scratch);
    const values = try scratch.alloc(u64, ops.len);
    defer scratch.free(values);
    for (ops, values, 0..) |op, *v, i| {
        if (op == .const_u64) {
            constants.set(i);
            v.* = f.constValueAt(i);
        }
    }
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
        if (op == .cmp_eq or op == .cmp_ne) {
            const lanes = word: {
                for ([_]Id{ known.lhs[i], known.rhs[i] }, [_]Id{ known.rhs[i], known.lhs[i] }) |v, zero| {
                    if (is(&known, zero, 0)) break :word nibbles(&known, v) orelse continue;
                }
                continue;
            };
            _ = try plan.emit(.{
                .op = op,
                .ty = .i1,
                .lhs = lanes,
                .rhs = try plan.emit(ssa.Inst.makeConst(.u64, 0)),
            });
            try plan.stage(@intCast(i), .replace);
            continue;
        }
        if (op == .bit_and) {
            const lanes = below(&known, @intCast(i)) orelse continue;
            const not = try plan.immediate(.bit_xor, lanes, math.maxInt(u64));
            _ = try plan.binary(.bit_and, not, try plan.immediate(.sub, lanes, 1));
            try plan.stage(@intCast(i), .replace);
            continue;
        }
        if (op != .v128) continue;
        if (known.aux[i] == low) {
            const from = halves(&known, @intCast(i)) orelse continue;
            const by = try plan.emit(ssa.Inst.makeConst(.u64, from.by));
            _ = try plan.emit(.{
                .op = .v128,
                .ty = .u64,
                .lhs = from.of,
                .rhs = by,
                .aux = ssa.VectorOp.shrn.encode(),
            });
            try plan.stage(@intCast(i), .replace);
            continue;
        }
        if (known.aux[i] != least) continue;
        const found = vector_rules.outside(&known, known.lhs[i]) orelse continue;
        if (!counts(f, module, found.other)) continue;
        const four = try plan.emit(ssa.Inst.makeConst(.u64, 4));
        const word = try plan.emit(.{
            .op = .v128,
            .ty = .u64,
            .lhs = found.mask,
            .rhs = four,
            .aux = ssa.VectorOp.shrn.encode(),
        });
        const nowhere = try plan.emit(.{
            .op = .cmp_eq,
            .ty = .i1,
            .lhs = word,
            .rhs = try plan.emit(ssa.Inst.makeConst(.u64, 0)),
        });
        const lane = try plan.immediate(.lsr, try bit_count.trailing(&plan, word), 2);
        const all = try plan.emit(ssa.Inst.makeConst(.u64, 255));
        _ = try plan.emit(.{ .op = .select, .ty = .u64, .lhs = nowhere, .rhs = all, .aux = lane });
        try plan.stage(@intCast(i), .replace);
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

fn is(k: *const Facts, id: Id, value: u64) bool {
    return id < k.ops.len and k.is_const.get(id) and k.values[id] == value;
}

fn vectorOf(k: *const Facts, id: Id) ?ssa.VectorOp {
    return if (id < k.ops.len and k.ops[id] == .v128) ssa.VectorOp.decode(k.aux[id]) else null;
}

/// `id` as `shrn`, if it is the first word of the even bytes of `of` with each two bytes shifted.
fn halves(k: *const Facts, id: Id) ?struct { of: Id, by: u8 } {
    if (vectorOf(k, id) != .vword0) return null;
    const bytes = k.lhs[id];
    if (vectorOf(k, bytes) != .veven_u8x16) return null;
    const down = k.lhs[bytes];
    if (vectorOf(k, down) != .vshri) return null;
    const turn = ssa.VectorOp.turn(k.aux[down]) orelse return null;
    return if (turn.width == 16 and turn.by <= 8) .{ .of = k.lhs[down], .by = turn.by } else null;
}

/// The word with four bits for each byte of a mask, of which `id` keeps one.
fn nibbles(k: *const Facts, id: Id) ?Id {
    if (id >= k.ops.len or k.ops[id] != .bit_and) return null;
    const one = 0x1111_1111_1111_1111;
    const word = if (is(k, k.rhs[id], one)) k.lhs[id] else if (is(k, k.lhs[id], one)) k.rhs[id] else return null;
    const found: Id, const by: u64 = if (halves(k, word)) |h| .{ h.of, h.by } else from: {
        if (vectorOf(k, word) != .shrn or !k.is_const.get(k.rhs[word])) return null;
        break :from .{ k.lhs[word], k.values[k.rhs[word]] };
    };
    return if (by == 4 and vector_rules.isMask(k, found)) word else null;
}

/// The same where `id` is `~v & (v - 1)` for a `v` of `nibbles`: ones for the zeros below the lowest one.
fn below(k: *const Facts, id: Id) ?Id {
    for ([_]Id{ k.lhs[id], k.rhs[id] }, [_]Id{ k.rhs[id], k.lhs[id] }) |not, less| {
        if (not >= k.ops.len or less >= k.ops.len or k.ops[not] != .bit_xor) continue;
        const v = if (is(k, k.rhs[not], math.maxInt(u64)))
            k.lhs[not]
        else if (is(k, k.lhs[not], math.maxInt(u64)))
            k.rhs[not]
        else
            continue;
        const one_less = switch (k.ops[less]) {
            .sub => k.lhs[less] == v and is(k, k.rhs[less], 1),
            .add => k.lhs[less] == v and is(k, k.rhs[less], math.maxInt(u64)) or
                k.rhs[less] == v and is(k, k.lhs[less], math.maxInt(u64)),
            else => false,
        };
        if (one_less) return nibbles(k, v) orelse continue;
    }
    return null;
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
    const ones = try b.constU64(math.maxInt(u64));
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
        for (&bytes, 0..) |*byte, i| {
            byte.* = if (n != 0 and (i == (n - 1) / 2 or n % 2 == 0 and i > (n - 1) / 2)) 7 else 8;
        }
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

test "a mask that a library packs into a word is one operation, and asked for its first lane it keeps its four bits" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Writer = struct {
        b: *ssa.SsaBuilder,

        pub fn binary(w: @This(), op: ssa.Op, x: Id, y: Id) !Id {
            return w.b.binop(op, .u64, x, y);
        }

        pub fn immediate(w: @This(), op: ssa.Op, x: Id, value: u64) !Id {
            return w.binary(op, x, try w.b.constU64(value));
        }
    };
    const Shape = struct { by: u8 = 4, bit: u64 = 0x1111_1111_1111_1111, smear: bool = true, compared: bool = true };
    // A shift of three brings bits of two lanes together, and without a mask a lane may be anything.
    for ([_]Shape{
        .{},                               .{ .smear = false },
        .{ .compared = false },            .{ .by = 3 },
        .{ .bit = 0x3333_3333_3333_3333 }, .{ .smear = false, .compared = false },
    }, 0..) |shape, kind| {
        var m: ssa.Module = .{};
        for (0..2) |_| {
            var b = try ssa.SsaBuilder.init(a, "pack", &.{ .u64, .u64 }, .u64);
            b.switchToBlock(try b.createBlock());
            const x = try b.v128(.vwords, try b.param(0), try b.param(1));
            var v = x;
            if (shape.compared) v = try b.v128(.veq_u8x16, x, try b.v128(.splat, try b.constU64(7), NONE));
            if (shape.smear) v = try b.turned(.vsari, v, .{ .width = 8, .by = 7 });
            const down = try b.turned(.vshri, v, .{ .width = 16, .by = shape.by });
            const word = try b.binop(
                .bit_and,
                .u64,
                try b.v128(.vword0, try b.v128(.veven_u8x16, down, down), NONE),
                try b.constU64(shape.bit),
            );
            const count = try bit_count.trailing(Writer{ .b = &b }, word);
            const none = try b.cmp(.cmp_eq, word, try b.constU64(0));
            try b.ret(try b.select(.u64, none, try b.constU64(99), try b.lsr(count, try b.constU64(2))));
            _ = try m.addFunction(a, try b.finish());
        }
        const f = &m.functions.items[1];
        try testing.expect(try run(a, f, &m, a));
        try ssa.validateFunc(a, f, null);
        var kept = false;
        for (0..f.insts.len) |i| {
            const x = f.insts.get(i);
            try testing.expect(x.op != .v128 or ssa.VectorOp.decode(x.aux) != .vword0);
            if (x.op == .cmp_eq) kept = f.insts.items(.op)[x.lhs] == .bit_and;
        }
        try testing.expectEqual(kind > 2, kept);
        // Every mask there is.
        for (0..1 << 16) |bits| {
            var bytes: [16]u8 = undefined;
            for (&bytes, 0..) |*byte, i| {
                byte.* = if (bits >> @intCast(i) & 1 != 0) (if (shape.compared) 7 else 0x91) else 0x16;
            }
            const words: [2]u64 = @bitCast(bytes);
            const args = [_]ssa.Interp.Value{ .{ .word = words[0] }, .{ .word = words[1] } };
            var machine: ssa.Interp = .init(a, &m, .{});
            const want = try machine.call(0, &args);
            const got = try machine.call(1, &args);
            try testing.expectEqual(want.word, got.word);
        }
    }
}
