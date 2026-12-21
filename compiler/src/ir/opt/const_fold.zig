const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const l1 = @import("../../l1_frontier.zig");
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
    ic: l1.DenseBitset,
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
        .add => a +% b,
        .sub => a -% b,
        .mul => a *% b,
        .umulh => @intCast((@as(u128, a) * @as(u128, b)) >> 64),
        .adds_c => @addWithOverflow(a, b)[1],
        .subs_b => @subWithOverflow(a, b)[1],
        .udiv => if (b != 0) a / b else null,
        .sdiv => blk: {
            const sa: i64 = @bitCast(a);
            const sb: i64 = @bitCast(b);
            if (sb == 0 or (sa == std.math.minInt(i64) and sb == -1)) break :blk null;
            break :blk @bitCast(@divTrunc(sa, sb));
        },
        .urem => if (b != 0) a % b else null,
        .bit_and => a & b,
        .bit_or => a | b,
        .bit_xor => a ^ b,
        .shl => a << @truncate(b),
        .lsr => a >> @truncate(b),
        .asr => blk: {
            const sa: i64 = @bitCast(a);
            break :blk @bitCast(sa >> @truncate(b));
        },
        .cmp_eq => @intFromBool(a == b),
        .cmp_ne => @intFromBool(a != b),
        .cmp_lt => @intFromBool(@as(i64, @bitCast(a)) < @as(i64, @bitCast(b))),
        .cmp_le => @intFromBool(@as(i64, @bitCast(a)) <= @as(i64, @bitCast(b))),
        .cmp_ult => @intFromBool(a < b),
        .cmp_ule => @intFromBool(a <= b),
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
