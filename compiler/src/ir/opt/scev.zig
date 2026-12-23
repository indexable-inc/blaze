//! Affine SSA recurrences. Keep proofs local to a single-entry loop spine.
//! No dominator or use tables on functions without a candidate.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const F = ssa.Function;
const A = std.mem.Allocator;

pub const Recurrence = struct {
    init: u32,
    next: u32,
    pre: u32,
    stride: i128,
};

fn literal(f: *const F, id: u32) ?u64 {
    const x = f.insts.get(id);
    return if (x.op == .const_u64) x.constVal() else null;
}

pub fn recurrence(f: *const F, phi: u32, header: u32, latch: u32) ?Recurrence {
    const p = f.insts.get(phi);
    if (p.op != .phi or p.aux != header or p.rhs != 2 or p.ty != .u64) return null;
    const args = f.phiArgsOf(phi);
    const index: usize = @intFromBool(args[0].block != latch);
    const edge = args[index];
    const init = args[1 - index];
    if (edge.block != latch or init.block == latch) return null;
    const x = f.insts.get(edge.value);
    if (x.ty != .u64 or (x.op != .add and x.op != .sub)) return null;
    const rhs = if (x.lhs == phi) x.rhs else if (x.op == .add and x.rhs == phi) x.lhs else return null;
    const bits = literal(f, rhs) orelse return null;
    if (bits == 0) return null;
    const step: i64 = @bitCast(if (x.op == .sub) 0 -% bits else bits);
    return .{ .init = init.value, .next = edge.value, .pre = init.block, .stride = step };
}

pub const Loop = struct {
    iv: u32,
    init: u32,
    next: u32,
    stride: i128,
    predicate: ssa.Op,
    bound: u32,
    pre: u32,
    latch: u32,
    body: u32,
    exit: u32,

    /// Exact for constant, non-wrapping domains. null includes loops whose
    /// sentinel is skipped or whose final update would cross a type limit.
    pub fn trips(self: Loop, f: *const F) ?u64 {
        return tripCount(self.predicate, literal(f, self.init) orelse return null, literal(f, self.bound) orelse return null, self.stride);
    }
};

fn tripCount(op: ssa.Op, start: u64, bound: u64, step: i128) ?u64 {
    const signed = op == .cmp_lt or op == .cmp_le;
    const a: i128 = if (signed) @as(i64, @bitCast(start)) else start;
    const b: i128 = if (signed) @as(i64, @bitCast(bound)) else bound;
    const distance = b - a;
    if (op == .cmp_ne) {
        if (@rem(distance, step) != 0) return null;
        const n = @divTrunc(distance, step);
        return if (n < 0) null else @intCast(n);
    }
    const span = distance + @as(i128, @intFromBool(op == .cmp_le or op == .cmp_ule));
    if (span <= 0) return 0;
    if (step <= 0) return null;
    const count = @divTrunc(span + step - 1, step);
    const max: i128 = if (signed) std.math.maxInt(i64) else std.math.maxInt(u64);
    if (a + count * step > max) return null;
    return @intCast(count);
}

fn term(f: *const F, b: u32) ssa.Inst {
    return f.insts.get(f.blocks.items[b].inst_end - 1);
}

/// Structural match only. The caller proves the single entry and any
/// required invariance of the right hand side.
pub fn analyze(f: *const F, header: u32) ?Loop {
    if (f.blocks.items[header].preds_len != 2) return null;
    const branch = term(f, header);
    if (branch.op != .branch or branch.rhs == branch.aux) return null;
    const guard = f.insts.get(branch.lhs);
    switch (guard.op) {
        .cmp_ult, .cmp_ule, .cmp_lt, .cmp_le, .cmp_ne => {},
        else => return null,
    }
    const preds = f.predsOf(header);
    for (preds) |latch| {
        const r = recurrence(f, guard.lhs, header, latch) orelse continue;
        const back = term(f, latch);
        if (back.op != .jump or back.aux != header) continue;
        return .{ .iv = guard.lhs, .init = r.init, .next = r.next, .stride = r.stride, .predicate = guard.op, .bound = guard.rhs, .pre = r.pre, .latch = latch, .body = branch.rhs, .exit = branch.aux };
    }
    return null;
}

// Same-iteration unsigned comparisons are implications even on modular
// recurrences. A sentinel or signed guard additionally needs a range proof.
fn proves(f: *const F, loop: Loop, len: u32) bool {
    var inclusive = false;
    switch (loop.predicate) {
        .cmp_ult => {},
        .cmp_ule => inclusive = true,
        .cmp_lt, .cmp_le, .cmp_ne => {
            if (loop.stride <= 0 or loop.trips(f) == null) return false;
            if (loop.predicate != .cmp_ne and (literal(f, loop.init) orelse return false) > std.math.maxInt(i64)) return false;
            inclusive = loop.predicate == .cmp_le;
        },
        else => return false,
    }
    if (within(f, loop.bound, len, inclusive)) return true;
    // A masked prefix (e.g. len & !15) cannot exceed either unsigned operand.
    const bound = f.insts.get(loop.bound);
    return bound.op == .bit_and and bound.ty == .u64 and
        (within(f, bound.lhs, len, inclusive) or within(f, bound.rhs, len, inclusive));
}

fn within(f: *const F, bound: u32, len: u32, inclusive: bool) bool {
    if (!inclusive and bound == len) return true;
    const n = literal(f, bound) orelse return false;
    const limit = literal(f, len) orelse return false;
    return if (inclusive) n < limit else n <= limit;
}

const Scale = struct {
    header: u32,
    loop: Loop,
    id: u32,
    base: u64,
    delta: u64,
};

fn scaled(f: *const F, h: u32, loop: Loop, block: u32) ?Scale {
    const init = literal(f, loop.init) orelse return null;
    if (loop.trips(f)) |n| if (n < 4) return null;
    const b = f.blocks.items[block];
    for (b.inst_start + 1..b.inst_end - 1) |i| {
        if (f.insts.items(.op)[i] != .mul) continue;
        const x = f.insts.get(i);
        if (x.ty != .u64) continue;
        const other = if (x.lhs == loop.iv) x.rhs else if (x.rhs == loop.iv) x.lhs else continue;
        const k = literal(f, other) orelse continue;
        // Keep address-mode scales and shifts. Only replace costly multiplies.
        if (@popCount(k) <= 1) continue;
        const stride: u64 = @bitCast(@as(i64, @intCast(loop.stride)));
        return .{ .header = h, .loop = loop, .id = @intCast(i), .base = init *% k, .delta = stride *% k };
    }
    return null;
}

/// k*(i+s) = k*i + k*s in Z/2^64. Insert the scaled offset phi
/// before the header's original phis. Virtual IDs are resolved once.
fn materialize(a: A, f: *F, scratch: A, plan: Scale) !void {
    const end: u32 = @intCast(f.insts.len);
    const map = try scratch.alloc(u32, end + 3);
    defer scratch.free(map);
    try f.phi_incomings.ensureUnusedCapacity(a, 2);
    var out: std.MultiArrayList(ssa.Inst) = .{};
    try out.setCapacity(a, end + 3);
    for (f.blocks.items, 0..) |*b, block| {
        const start = b.inst_start;
        b.inst_start = @intCast(out.len);
        for (start..b.inst_end) |i| {
            if (block == plan.header and i == start + 1) {
                map[plan.id] = @intCast(out.len);
                out.appendAssumeCapacity(.{ .op = .phi, .ty = .u64, .lhs = @intCast(f.phi_incomings.items.len), .rhs = 2, .aux = plan.header });
            }
            if (i == b.inst_end - 1) {
                if (block == plan.loop.pre) {
                    map[end] = @intCast(out.len);
                    out.appendAssumeCapacity(ssa.Inst.makeConst(.u64, plan.base));
                    map[end + 1] = @intCast(out.len);
                    out.appendAssumeCapacity(ssa.Inst.makeConst(.u64, plan.delta));
                }
                if (block == plan.loop.latch) {
                    map[end + 2] = @intCast(out.len);
                    out.appendAssumeCapacity(.{ .op = .add, .ty = .u64, .lhs = plan.id, .rhs = end + 1 });
                }
            }
            if (i == plan.id) continue;
            map[i] = @intCast(out.len);
            out.appendAssumeCapacity(f.insts.get(i));
        }
        b.inst_end = @intCast(out.len);
    }
    f.phi_incomings.appendAssumeCapacity(.{ .block = plan.loop.pre, .value = end });
    f.phi_incomings.appendAssumeCapacity(.{ .block = plan.loop.latch, .value = end + 2 });
    f.insts.deinit(a);
    f.insts = out;
    @import("remap.zig").values(f, map);
}

pub fn run(a: A, f: *F, scratch: A) !bool {
    if (f.blocks.items.len < 4 or f.phi_incomings.items.len < 2) return false;
    var folded = false;
    var scale: ?Scale = null;
    for (1..f.blocks.items.len) |idx| {
        const h: u32 = @intCast(idx);
        const loop = analyze(f, h) orelse continue;
        // Require the body edge to dominate the entire checked prefix.
        // Stop at joins rather than making assumptions about side entries.
        var prev = h;
        var block = loop.body;
        while (block != 0 and block != h) {
            const preds = f.predsOf(block);
            if (preds.len != 1 or preds[0] != prev) break;
            if (block == loop.latch) {
                // Bound code growth and copying to one expansion per function.
                if (scale == null and loop.pre == 0) scale = scaled(f, h, loop, block);
                break;
            }
            prev = block;
            const branch = term(f, block);
            if (branch.op == .jump) {
                block = branch.aux;
                continue;
            }
            if (branch.op != .branch or branch.aux == branch.rhs) break;
            const test_op = f.insts.get(branch.lhs);
            const pass = test_op.op == .cmp_ult and test_op.lhs == loop.iv;
            const fail = test_op.op == .cmp_ule and test_op.rhs == loop.iv;
            // i < bound implies i < MAX, so the unit increment cannot wrap.
            const carry = loop.predicate == .cmp_ult and loop.stride == 1 and
                test_op.op == .cmp_ult and test_op.lhs == loop.next and test_op.rhs == loop.iv;
            if (!carry and (!(pass or fail) or !proves(f, loop, if (pass) test_op.rhs else test_op.lhs))) break;
            // Equal targets trigger CFG rebuilding even when the failure
            // block is still reachable through another check.
            const id = f.blocks.items[block].inst_end - 1;
            block = if (pass) branch.rhs else branch.aux;
            f.insts.items(.rhs)[id] = block;
            f.insts.items(.aux)[id] = block;
            folded = true;
        }
    }
    if (scale) |plan| try materialize(a, f, scratch, plan);
    if (folded) _ = try @import("cfg.zig").simplifyCfgWithScratch(a, f, scratch);
    return folded or scale != null;
}

test "SCEV exact trip counts reject wrap and skipped sentinels" {
    const expect = std.testing.expectEqual;
    try expect(@as(?u64, 4), tripCount(.cmp_ult, 1, 11, 3));
    try expect(@as(?u64, 5), tripCount(.cmp_ule, 1, 13, 3));
    try expect(@as(?u64, 2), tripCount(.cmp_ne, 35, 3, -16));
    try expect(@as(?u64, null), tripCount(.cmp_ne, 35, 4, -16));
    try expect(@as(?u64, null), tripCount(.cmp_ult, 0, std.math.maxInt(u64), 2));
    try expect(@as(?u64, null), tripCount(.cmp_le, 0, std.math.maxInt(i64), 1));
    try expect(@as(?u64, 0), tripCount(.cmp_lt, 9, 2, 4));
}

test "SCEV eliminates only implied checks and recurs a scaled offset" {
    const a = std.testing.allocator;
    for ([_]u64{ 8, 9, 10 }) |len| {
        var b = try ssa.SsaBuilder.init(a, "scale", &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        const failed = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const initial = try b.constU64(1);
        const limit = try b.constU64(9);
        const length = try b.constU64(len);
        try b.writeVar(0, entry, initial);
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        try b.branch(try b.cmp(.cmp_ult, i, limit), body, exit);
        b.switchToBlock(body);
        try b.branch(try b.cmp(.cmp_ule, length, i), failed, latch);
        b.switchToBlock(latch);
        try b.store64(ptr, try b.mul(i, try b.constU64(19)), 0);
        try b.writeVar(0, latch, try b.add(i, try b.constU64(1)));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(i);
        b.switchToBlock(failed);
        try b.ret(initial);
        var f = try b.finish();
        defer f.deinit(a);
        const execute = @import("autovec.zig").executeLoop;
        var before: [64]u64 = @splat(0);
        const expected = try execute(&f, 0, 0, &before);
        const loop = analyze(&f, header) orelse return error.ExpectedLoop;
        try std.testing.expectEqual(@as(?u64, 8), loop.trips(&f));
        try std.testing.expectEqual(len >= 9, try run(a, &f, a));
        var after: [64]u64 = @splat(0);
        try std.testing.expectEqual(expected, try execute(&f, 0, 0, &after));
        try std.testing.expectEqualSlices(u64, &before, &after);
        try @import("validate.zig").validateFunc(a, &f, null);
        try std.testing.expectEqual(@as(usize, if (len >= 9) 5 else 6), f.blocks.items.len);
        const ops = f.insts.items(.op);
        try std.testing.expectEqual(len < 9, std.mem.findScalar(ssa.Op, ops, .mul) != null);
    }
}

test "SCEV checked increment can wrap for an inclusive bound or a larger step" {
    const a = std.testing.allocator;
    const cfg = @import("cfg.zig");
    for ([_]ssa.Op{ .cmp_ult, .cmp_ule }) |guard| {
        for ([_]u64{ 1, 2 }) |stride| {
            var b = try ssa.SsaBuilder.init(a, "checked", &.{}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const header = try b.createBlock();
            const condition = try b.createBlock();
            const body = try b.createBlock();
            const latch = try b.createBlock();
            const exit = try b.createBlock();
            const failed = try b.createBlock();
            b.switchToBlock(entry);
            const max = try b.constU64(std.math.maxInt(u64));
            try b.writeVar(0, entry, try b.constU64(std.math.maxInt(u64) - 1));
            try b.jump(header);
            b.switchToBlock(header);
            const i = try b.readVar(0, header);
            try b.jump(condition);
            b.switchToBlock(condition);
            try b.branch(try b.cmp(guard, i, max), body, exit);
            b.switchToBlock(body);
            const next = try b.add(i, try b.constU64(stride));
            try b.branch(try b.cmp(.cmp_ult, next, i), failed, latch);
            b.switchToBlock(latch);
            try b.writeVar(0, latch, next);
            try b.jump(header);
            b.switchToBlock(exit);
            try b.ret(i);
            b.switchToBlock(failed);
            try b.ret(try b.constU64(0));
            var f = try b.finish();
            defer f.deinit(a);
            const safe = guard == .cmp_ult and stride == 1;
            const validate = @import("validate.zig").validateFunc;
            try cfg.joinAdjacent(a, &f);
            try validate(a, &f, null);
            try std.testing.expectEqual(safe, try run(a, &f, a));
            try cfg.joinAdjacent(a, &f);
            try validate(a, &f, null);
            var data: [64]u64 = @splat(0);
            try std.testing.expectEqual(@as(u64, if (safe) std.math.maxInt(u64) else 0), try @import("autovec.zig").executeLoop(&f, 0, 0, &data));
        }
    }
}

test "SCEV masked prefix removes only implied array checks" {
    const a = std.testing.allocator;
    const Case = enum { dynamic, reversed, fixed, inclusive, short, bit_or };
    for (std.enums.values(Case)) |case| {
        var b = try ssa.SsaBuilder.init(a, "prefix", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const check = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        const fail = try b.createBlock();
        b.switchToBlock(entry);
        const base = try b.param(0);
        const n = try b.param(2);
        const mask = try b.constU64(15);
        const bound = switch (case) {
            .reversed => try b.bitAnd(mask, n),
            .bit_or => try b.bitOr(n, mask),
            else => try b.bitAnd(n, mask),
        };
        const len = switch (case) {
            .dynamic, .reversed, .inclusive => n,
            .fixed, .bit_or => try b.constU64(15),
            .short => try b.constU64(14),
        };
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        try b.branch(try b.cmp(if (case == .inclusive) .cmp_ule else .cmp_ult, i, bound), check, exit);
        b.switchToBlock(check);
        try b.branch(try b.cmp(.cmp_ule, len, i), fail, latch);
        b.switchToBlock(latch);
        try b.store8(try b.gep(base, i, 1), mask, 0);
        try b.writeVar(0, latch, try b.add(i, try b.constU64(1)));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(i);
        b.switchToBlock(fail);
        try b.ret(try b.constU64(std.math.maxInt(u64)));
        var before = try b.finish();
        defer before.deinit(a);
        var after = try @import("../verify_packet.zig").cloneFunction(a, &before);
        defer after.deinit(a);
        const safe = case == .dynamic or case == .reversed or case == .fixed;
        try std.testing.expectEqual(safe, try run(a, &after, a));
        try @import("validate.zig").validateFunc(a, &after, null);
        try std.testing.expectEqual(2, std.mem.countScalar(ssa.Op, before.insts.items(.op), .branch));
        try std.testing.expectEqual(@as(usize, if (safe) 1 else 2), std.mem.countScalar(ssa.Op, after.insts.items(.op), .branch));
        const execute = @import("autovec.zig").executeLoop;
        for ([_]usize{ 0, 1, 14, 15, 16, 17, 31, std.math.maxInt(usize) }) |size| {
            var old: [64]u64 = @splat(0);
            var new = old;
            try std.testing.expectEqual(try execute(&before, size, 0, &old), try execute(&after, size, 0, &new));
            try std.testing.expectEqualSlices(u64, &old, &new);
        }
    }
}
