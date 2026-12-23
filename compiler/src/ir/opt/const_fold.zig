const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Op = ssa.Op;
const Inst = ssa.Inst;
const ValueId = ssa.ValueId;
const NONE = ssa.NONE;

pub const max_hoisted = 128;

pub fn getSmallConst(
    alloc: Allocator,
    base: usize,
    hoisted: *std.ArrayListUnmanaged(Inst),
    cache: *[64]ValueId,
    ic: Bitset,
    cv: []u64,
    k: u6,
) !ValueId {
    if (cache[k] != NONE) return cache[k];
    if (hoisted.items.len >= max_hoisted) return NONE;
    const id: ValueId = @intCast(base + hoisted.items.len);
    try hoisted.append(alloc, Inst.makeConst(.u64, k));
    ic.set(id);
    cv[id] = k;
    cache[k] = id;
    return id;
}

pub fn foldBinop(op: Op, a: u64, b: u64) ?u64 {
    return switch (op) {
        inline .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => |o| word(o, a, b),
        inline .udiv, .urem => |o| if (b != 0) word(o, a, b) else null,
        .sdiv => if (b == 0 or (a == 1 << 63 and b == std.math.maxInt(u64))) null else word(.sdiv, a, b),
        .fadd => @bitCast(@as(f64, @bitCast(a)) + @as(f64, @bitCast(b))),
        .fsub => @bitCast(@as(f64, @bitCast(a)) - @as(f64, @bitCast(b))),
        .fmul => @bitCast(@as(f64, @bitCast(a)) * @as(f64, @bitCast(b))),
        .fdiv => @bitCast(@as(f64, @bitCast(a)) / @as(f64, @bitCast(b))),
        .fcmp_eq => @intFromBool(@as(f64, @bitCast(a)) == @as(f64, @bitCast(b))),
        .fcmp_ne => @intFromBool(@as(f64, @bitCast(a)) != @as(f64, @bitCast(b))),
        .fcmp_lt => @intFromBool(@as(f64, @bitCast(a)) < @as(f64, @bitCast(b))),
        .fcmp_le => @intFromBool(@as(f64, @bitCast(a)) <= @as(f64, @bitCast(b))),
        else => null,
    };
}

fn word(comptime op: Op, a: u64, b: u64) u64 {
    return @import("rules.zig").value(u64, 1, op, .{a}, .{b})[0];
}
