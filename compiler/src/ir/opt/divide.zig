//! Cheaper code for a division whose operands are known to be small enough.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const facts = @import("facts.zig");
const Plan = @import("rewrite.zig");
const F = ssa.Function;
const Id = ssa.ValueId;
const full = std.math.maxInt(u64);

/// Stages what takes the place of `id`, if there is something. The facts are those of the place of `id`.
/// Until the `last` round a division stays one, because a division cancels against a product and a multiplication by a
/// strange constant does not.
pub fn rewrite(plan: *Plan, f: *const F, s: *const facts.Store, id: Id, last: bool) !bool {
    const x = f.insts.get(id);
    if (x.op == .select) return floored(plan, f, s, id, x);
    if ((x.op != .udiv and x.op != .urem) or x.ty != .u64) return false;
    const by = s.of(x.rhs).single() orelse return false;
    if (by <= 1) return false;
    if (x.op == .urem) return last and try remainder(plan, s, id, x.lhs, by);
    if (try cancelled(plan, f, s, id, x.lhs, by)) return true;
    return last and try multiplied(plan, s, id, x.lhs, by);
}

/// `x * a / by` is `x * (a / by)` if the product does not wrap.
fn cancelled(plan: *Plan, f: *const F, s: *const facts.Store, id: Id, product: Id, by: u64) !bool {
    if (product >= f.insts.len) return false;
    const m = f.insts.get(product);
    if (m.op != .mul or m.ty != .u64) return false;
    for ([_][2]Id{ .{ m.lhs, m.rhs }, .{ m.rhs, m.lhs } }) |pair| {
        const a = s.of(pair[1]).single() orelse continue;
        if (a == 0 or a % by != 0 or @as(u128, s.of(pair[0]).umax) * a > full) continue;
        _ = try plan.immediate(.mul, pair[0], a / by);
        try plan.stage(id, .replace);
        return true;
    }
    return false;
}

fn multiplied(plan: *Plan, s: *const facts.Store, id: Id, x: Id, by: u64) !bool {
    const most = s.of(x).umax;
    var from = x;
    const magic = Magic.of(most, by) orelse even: {
        // Halving both as often as the divisor is even leaves smaller numbers.
        const twos: u6 = @intCast(@ctz(by));
        if (twos == 0) return false;
        const found = Magic.of(most >> twos, by >> twos) orelse return false;
        from = try plan.immediate(.lsr, x, twos);
        break :even found;
    };
    const product = try plan.immediate(.mul, from, magic.mul);
    _ = try plan.immediate(.lsr, product, magic.shift);
    try plan.stage(id, .replace);
    return true;
}

/// What the quotient leaves. It is the same quotient as that of a division beside it.
fn remainder(plan: *Plan, s: *const facts.Store, id: Id, x: Id, by: u64) !bool {
    const magic = Magic.of(s.of(x).umax, by) orelse return false;
    const quotient = try plan.immediate(.lsr, try plan.immediate(.mul, x, magic.mul), magic.shift);
    const product = try plan.immediate(.mul, quotient, by);
    _ = try plan.emit(.{ .op = .sub, .ty = .u64, .lhs = x, .rhs = product });
    try plan.stage(id, .replace);
    return true;
}

/// `x * mul >> shift == x / by` for every `x <= most`.
const Magic = struct {
    mul: u64,
    shift: u6,

    fn of(most: u64, by: u64) ?Magic {
        if (by <= 1 or std.math.isPowerOfTwo(by) or most == 0 or most > std.math.maxInt(u32)) return null;
        for (1..64) |n| {
            const shift: u6 = @intCast(n);
            const power = @as(u64, 1) << shift;
            const mul = std.math.divCeil(u64, power, by) catch unreachable;
            if (mul > std.math.maxInt(u32)) return null;
            // The quotient is too large by `over / power` of one for each unit of `x`.
            const over = @as(u128, mul) * by - power;
            if (over * most < power and @as(u128, mul) * most <= full) return .{ .mul = mul, .shift = shift };
        }
        return null;
    }
};

/// The quotient that rounds down and the remainder that is never negative, for a dividend with a sign. With enough
/// multiples of the divisor added first, both come from one unsigned division and no comparison.
fn floored(plan: *Plan, f: *const F, s: *const facts.Store, id: Id, x: ssa.Inst) !bool {
    const c = made(f, x.lhs, .cmp_lt) orelse return false;
    if (x.ty != .u64 or s.of(c.rhs).single() != 0) return false;
    const rest = made(f, c.lhs, .sub) orelse return false;
    const product = made(f, rest.rhs, .mul) orelse return false;
    const quotient, const by = if (s.of(product.rhs).single()) |by| .{ product.lhs, by } else .{ product.rhs, s.of(product.lhs).single() orelse return false };
    const q = made(f, quotient, .sdiv) orelse return false;
    if (by <= 1 or by > std.math.maxInt(i64) or q.lhs != rest.lhs or s.of(q.rhs).single() != by) return false;
    const r = s.of(rest.lhs);
    // A dividend without a negative value has a simpler rule.
    if (r.smin >= 0 or r.smin == std.math.minInt(i64)) return false;
    const multiples = (@as(u64, @intCast(-r.smin)) - 1) / by + 1;
    const added = std.math.mul(u64, multiples, by) catch return false;
    if (@as(i128, r.smax) + added > full) return false;
    const taken = f.insts.get(x.rhs);
    const rounds = x.aux == quotient and steps(s, taken, .sub, quotient, 1);
    if (!rounds and !(x.aux == c.lhs and steps(s, taken, .add, c.lhs, by))) return false;
    const up = try plan.immediate(.add, rest.lhs, added);
    const whole = try plan.immediate(.udiv, up, by);
    if (rounds) {
        _ = try plan.immediate(.sub, whole, multiples);
    } else {
        const back = try plan.immediate(.mul, whole, by);
        _ = try plan.emit(.{ .op = .sub, .ty = .u64, .lhs = up, .rhs = back });
    }
    try plan.stage(id, .replace);
    return true;
}

fn steps(s: *const facts.Store, x: ssa.Inst, op: ssa.Op, from: Id, by: u64) bool {
    if (x.op != op or x.ty != .u64) return false;
    return x.lhs == from and s.of(x.rhs).single() == by or op == .add and x.rhs == from and s.of(x.lhs).single() == by;
}

fn made(f: *const F, id: Id, op: ssa.Op) ?ssa.Inst {
    if (id >= f.insts.len or f.insts.items(.op)[id] != op) return null;
    const x = f.insts.get(id);
    return if (x.ty == .u64 or x.ty == .i1) x else null;
}

test "divide by a multiplication is exact for every dividend it is used for" {
    for ([_]u64{ 3, 5, 6, 7, 9, 10, 11, 12, 13, 24, 60, 100, 255, 1000, 1461, 65535 }) |by| {
        for ([_]u64{ 1, by - 1, by, 63, 255, 1000, 4095, 65535 }) |most| {
            const m = Magic.of(most, by) orelse continue;
            for (0..most + 1) |x| try std.testing.expectEqual(x / by, (x * m.mul) >> m.shift);
        }
    }
    // The last word below a multiple is the first one that a bad multiplier gets wrong.
    for ([_][2]u64{ .{ 146_099, 1461 }, .{ 86_399, 3600 }, .{ 56_250_168, 675 }, .{ std.math.maxInt(u32), 7 } }) |case| {
        const most, const by = case;
        const m = Magic.of(most, by) orelse continue;
        var x = by - 1;
        while (x <= most) : (x += by) {
            try std.testing.expectEqual(x / by, (x * m.mul) >> m.shift);
            if (x < most) try std.testing.expectEqual(x / by + 1, ((x + 1) * m.mul) >> m.shift);
        }
        try std.testing.expectEqual(most / by, (most * m.mul) >> m.shift);
    }
}

test "a quotient and the remainder beside it are one multiplication" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "digit", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.bitAnd(try b.param(0), try b.constU64(0xffff));
    const ten = try b.constU64(10);
    try b.ret(try b.add(try b.shl(try b.udiv(x, ten), try b.constU64(8)), try b.urem(x, ten)));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try @import("pipeline.zig").optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try t.expectEqual(null, std.mem.findScalar(ssa.Op, ops, .umulh));
    try t.expectEqual(2, std.mem.countScalar(ssa.Op, ops, .mul));
    for ([_]u64{ 0, 9, 10, 99, 65535, 65536 + 57 }) |v| {
        const word = v & 0xffff;
        const module: ssa.Module = .{};
        var i = ssa.Interp.init(a, &module, .{});
        const got = try i.run(&f, &.{.{ .word = v }});
        try t.expectEqual((word / 10 << 8) + word % 10, try got.bits());
    }
}
