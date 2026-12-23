//! Affine SSA recurrences. Use natural-loop dominance for same-iteration proofs.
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

/// Structural match only. The caller proves the single entry and any
/// required invariance of the right hand side.
pub fn analyze(f: *const F, header: u32) ?Loop {
    if (f.blocks.items[header].preds_len != 2) return null;
    const branch = f.terminator(header);
    if (branch.op != .branch or branch.rhs == branch.aux) return null;
    const guard = f.insts.get(branch.lhs);
    switch (guard.op) {
        .cmp_ult, .cmp_ule, .cmp_lt, .cmp_le, .cmp_ne => {},
        else => return null,
    }
    const preds = f.predsOf(header);
    for (preds) |latch| {
        const r = recurrence(f, guard.lhs, header, latch) orelse continue;
        const back = f.terminator(latch);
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

fn inBounds(f: *const F, loop: Loop, index: u32, len: u32) bool {
    if (index == loop.iv) return proves(f, loop, len);
    const x = f.insts.get(index);
    if (loop.predicate != .cmp_ult or x.op != .add or x.ty != .u64) return false;
    const other = if (x.lhs == loop.iv) x.rhs else if (x.rhs == loop.iv) x.lhs else return false;
    const offset = literal(f, other) orelse return false;
    const start = literal(f, loop.init) orelse return false;
    // The last executed index can fall short of the bound by a whole
    // stride. Compare before truncating so a wrapped address never wins.
    if (loop.stride > 0) if (loop.trips(f)) |n| {
        if (n == 0) return true;
        const last = start + @as(i128, n - 1) * loop.stride;
        if (literal(f, len)) |limit| return last + offset < limit;
    };
    const bound = f.insts.get(loop.bound);
    if (bound.op != .bit_and or bound.ty != .u64 or !proves(f, loop, len)) return false;
    const mask = literal(f, bound.lhs) orelse literal(f, bound.rhs) orelse return false;
    // Every i has the same residue modulo the common alignment of the
    // stride and masked end, even after wrapping. A lane before the next
    // aligned boundary cannot reach the end or overflow.
    const stride: u64 = @bitCast(@as(i64, @intCast(loop.stride)));
    const bits = mask | stride;
    const alignment = bits & (0 -% bits);
    return offset < alignment - (start & (alignment - 1));
}

fn checkedTarget(f: *const F, loop: Loop, branch: ssa.Inst) ?u32 {
    const root = @import("root");
    if (@hasDecl(root, "keep_bounds") and root.keep_bounds) return null;
    if (branch.op != .branch or branch.aux == branch.rhs) return null;
    const test_op = f.insts.get(branch.lhs);
    // Exact unsigned trips include the final update in the no-wrap proof.
    if (test_op.op == .cmp_ult and test_op.lhs == loop.next and test_op.rhs == loop.iv and loop.stride > 0) {
        if (loop.predicate == .cmp_ult and loop.stride == 1) return branch.aux;
        if ((loop.predicate == .cmp_ult or loop.predicate == .cmp_ule or loop.predicate == .cmp_ne) and loop.trips(f) != null) return branch.aux;
    }
    if (test_op.op == .cmp_ult and inBounds(f, loop, test_op.lhs, test_op.rhs)) return branch.rhs;
    if (test_op.op == .cmp_ule and inBounds(f, loop, test_op.rhs, test_op.lhs)) return branch.aux;
    return null;
}

const Scale = struct {
    header: u32,
    block: u32,
    loop: Loop,
    id: u32,
    k: u64,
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
        return .{ .header = h, .block = block, .loop = loop, .id = @intCast(i), .k = k, .base = init *% k, .delta = stride *% k };
    }
    return null;
}

/// If `id` is `mul(add(iv, off), k)` with constant `off >= 1`, returns `off`.
fn shiftedMulOffset(f: *const F, iv: u32, k: u64, id: usize) ?u64 {
    if (f.insts.items(.op)[id] != .mul) return null;
    const x = f.insts.get(id);
    if (x.ty != .u64) return null;
    const arg = if (literal(f, x.rhs) == k) x.lhs else if (literal(f, x.lhs) == k) x.rhs else return null;
    if (arg >= f.insts.len or f.insts.items(.op)[arg] != .add) return null;
    const a = f.insts.get(arg);
    if (a.ty != .u64) return null;
    const off_id = if (a.lhs == iv) a.rhs else if (a.rhs == iv) a.lhs else return null;
    const off = literal(f, off_id) orelse return null;
    return if (off != 0) off else null;
}

/// k*(i+s) = k*i + k*s in Z/2^64. Insert the scaled offset phi
/// before the header's original phis, and also strength-reduce unrolled lane
/// multiplies `k*(i+j)` in the same block into `add`s off the recurrence.
fn materialize(a: A, f: *F, scratch: A, plan: Scale) !void {
    var edits: @import("rewrite.zig") = .{ .a = scratch, .base = f.insts.len };
    defer edits.deinit();
    const blocks = f.blocks.items;
    const binfo = blocks[plan.block];
    var has_shifted = false;
    for (binfo.inst_start + 1..binfo.inst_end - 1) |i| {
        if (i != plan.id and shiftedMulOffset(f, plan.loop.iv, plan.k, i) != null) {
            has_shifted = true;
            break;
        }
    }
    const initial = try edits.emit(ssa.Inst.makeConst(.u64, plan.base));
    const delta = try edits.emit(ssa.Inst.makeConst(.u64, plan.delta));
    const step_k = if (has_shifted) try edits.emit(ssa.Inst.makeConst(.u64, plan.k)) else ssa.NONE;
    try edits.stage(blocks[plan.loop.pre].inst_end - 1, .insert);
    const phi = try edits.emit(.{ .op = .phi, .ty = .u64, .lhs = @intCast(f.phi_incomings.items.len), .rhs = 2, .aux = plan.header });
    try edits.stage(blocks[plan.header].inst_start + 1, .insert);
    if (has_shifted) {
        var prev_off: u64 = 0;
        var prev_val: u32 = phi;
        for (binfo.inst_start + 1..binfo.inst_end - 1) |i| {
            if (i == plan.id) continue;
            const off = shiftedMulOffset(f, plan.loop.iv, plan.k, i) orelse continue;
            const val = if (off == prev_off + 1)
                try edits.binary(.add, prev_val, step_k)
            else
                try edits.immediate(.add, phi, off *% plan.k);
            try edits.stage(@intCast(i), .replace);
            prev_off = off;
            prev_val = val;
        }
    }
    const next = try edits.binary(.add, phi, delta);
    try edits.stage(blocks[plan.loop.latch].inst_end - 1, .insert);
    edits.move = .{ .old = plan.id, .to = phi };
    try f.phi_incomings.ensureUnusedCapacity(a, 2);
    const prepared = try edits.prepare(a, f);
    defer prepared.deinit();
    f.phi_incomings.appendAssumeCapacity(.{ .block = plan.loop.pre, .value = initial });
    f.phi_incomings.appendAssumeCapacity(.{ .block = plan.loop.latch, .value = next });
    _ = prepared.apply();
}

pub fn run(a: A, f: *F, scratch: A) !bool {
    if (f.blocks.items.len < 4 or f.phi_incomings.items.len < 2) return false;
    // Do not allocate dominance tables for acyclic functions or simple
    // counted kernels without a check or multiply.
    for (1..f.blocks.items.len) |idx| {
        const loop = analyze(f, @intCast(idx)) orelse continue;
        if (loop.body != loop.latch or scaled(f, @intCast(idx), loop, loop.latch) != null) break;
    } else return false;

    var folded = false;
    var scale: ?Scale = null;
    {
        var d = try @import("dom.zig").computeDominators(scratch, f);
        defer d.deinit(scratch);
        const tree = try @import("loop_tree.zig").build(scratch, f, &d);
        defer scratch.free(tree);
        // Each non-header is visited once. Keep one expansion per function
        // and let the inner loops claim it before their parents.
        var idx = d.rpo_order.len;
        while (idx > 1) {
            idx -= 1;
            const h = d.rpo_order[idx];
            if (!tree[h].header) continue;
            const loop = analyze(f, h) orelse continue;
            if (tree[loop.latch].parent != h or d.idom[loop.pre] == ssa.NONE or d.dominates(h, loop.pre)) continue;
            // A join may follow the body entry, but entry through a second
            // edge would not imply the header's true predicate.
            const preds = f.predsOf(loop.body);
            if (preds.len != 1 or preds[0] != h or !d.dominates(loop.body, loop.latch)) continue;
            var candidate: ?Scale = null;
            var early_exit = false;
            var block = tree[h].first;
            while (block != ssa.NONE) : (block = tree[block].next) {
                if (tree[block].header or !d.dominates(loop.body, block)) continue;
                if (scale == null and candidate == null and d.dominates(block, loop.latch))
                    candidate = scaled(f, h, loop, block);
                const branch = f.terminator(block);
                if (branch.op != .branch) continue;
                const target = checkedTarget(f, loop, branch) orelse {
                    if (tree[branch.rhs].parent != h and f.terminator(branch.rhs).op != .trap) early_exit = true;
                    if (tree[branch.aux].parent != h and f.terminator(branch.aux).op != .trap) early_exit = true;
                    continue;
                };
                // Equal targets trigger CFG rebuilding even when the failure
                // block is still reachable through another check.
                const id = f.blocks.items[block].inst_end - 1;
                f.insts.items(.rhs)[id] = target;
                f.insts.items(.aux)[id] = target;
                folded = true;
            }
            if (!early_exit and candidate != null) scale = candidate;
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
    for ([_]u64{ 8, 9, 10, 11 }) |len| {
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
        const index = if (len < 10) i else try b.add(i, try b.constU64(2));
        try b.branch(try b.cmp(.cmp_ule, length, index), failed, latch);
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
        const safe = len == 9 or len == 11;
        try std.testing.expectEqual(safe, try run(a, &f, a));
        var after: [64]u64 = @splat(0);
        try std.testing.expectEqual(expected, try execute(&f, 0, 0, &after));
        try std.testing.expectEqualSlices(u64, &before, &after);
        try @import("validate.zig").validateFunc(a, &f, null);
        try std.testing.expectEqual(@as(usize, if (safe) 5 else 6), f.blocks.items.len);
        const ops = f.insts.items(.op);
        try std.testing.expectEqual(!safe, std.mem.findScalar(ssa.Op, ops, .mul) != null);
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

test "SCEV nested loop eliminates the check after a diamond and recurs a non-latch product" {
    const a = std.testing.allocator;
    for ([_]u64{ 4, 5 }) |len| {
        var b = try ssa.SsaBuilder.init(a, "rows", &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const outer = try b.createBlock();
        const pre = try b.createBlock();
        const inner = try b.createBlock();
        const fork = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        const checked = try b.createBlock();
        const latch = try b.createBlock();
        const row = try b.createBlock();
        const exit = try b.createBlock();
        const fail = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const rows = try b.constU64(2);
        const cols = try b.constU64(5);
        const length = try b.constU64(len);
        const pitch = try b.constU64(19);
        try b.writeVar(0, entry, zero);
        try b.jump(outer);
        b.switchToBlock(outer);
        const j = try b.readVar(0, outer);
        try b.branch(try b.cmp(.cmp_ult, j, rows), pre, exit);
        b.switchToBlock(pre);
        try b.writeVar(1, pre, zero);
        try b.jump(inner);
        b.switchToBlock(inner);
        const i = try b.readVar(1, inner);
        try b.branch(try b.cmp(.cmp_ult, i, cols), fork, row);
        b.switchToBlock(fork);
        try b.branch(try b.cmp(.cmp_ult, i, j), left, right);
        b.switchToBlock(left);
        try b.store64(ptr, i, 8);
        try b.jump(join);
        b.switchToBlock(right);
        try b.store64(ptr, j, 8);
        try b.jump(join);
        b.switchToBlock(join);
        try b.branch(try b.cmp(.cmp_ult, i, length), checked, fail);
        b.switchToBlock(checked);
        try b.store64(ptr, try b.mul(i, pitch), 0);
        try b.jump(latch);
        b.switchToBlock(latch);
        try b.writeVar(1, latch, try b.add(i, one));
        try b.jump(inner);
        b.switchToBlock(row);
        try b.writeVar(0, row, try b.add(j, one));
        try b.jump(outer);
        b.switchToBlock(exit);
        try b.ret(j);
        b.switchToBlock(fail);
        try b.ret(pitch);
        var f = try b.finish();
        defer f.deinit(a);
        {
            var d = try @import("dom.zig").computeDominators(a, &f);
            defer d.deinit(a);
            const tree = try @import("loop_tree.zig").build(a, &f, &d);
            defer a.free(tree);
            try std.testing.expectEqual(outer, tree[inner].parent);
            try std.testing.expectEqual(inner, tree[join].parent);
            try std.testing.expectEqual(ssa.NONE, tree[fail].parent);
        }
        const execute = @import("autovec.zig").executeLoop;
        var before: [64]u64 = @splat(0);
        var after = before;
        const result = try execute(&f, 0, 0, &before);
        try std.testing.expectEqual(len == 5, try run(a, &f, a));
        try @import("validate.zig").validateFunc(a, &f, null);
        try std.testing.expectEqual(result, try execute(&f, 0, 0, &after));
        try std.testing.expectEqualSlices(u64, &before, &after);
        try std.testing.expectEqual(@as(u64, if (len == 5) 76 else 57), after[0]);
        const ops = f.insts.items(.op);
        try std.testing.expectEqual(@as(usize, if (len == 5) 3 else 4), std.mem.countScalar(ssa.Op, ops, .branch));
        try std.testing.expectEqual(len == 4, std.mem.findScalar(ssa.Op, ops, .mul) != null);
    }
}

test "SCEV masked lane respects both stride and starting residue" {
    const a = std.testing.allocator;
    const Case = struct { start: u64 = 0, step: u64 = 16, lane: u64, safe: bool };
    for ([_]Case{
        .{ .lane = 15, .safe = true },
        .{ .lane = 16, .safe = false },
        .{ .start = 3, .lane = 12, .safe = true },
        .{ .start = 3, .lane = 13, .safe = false },
        .{ .step = 24, .lane = 7, .safe = true },
        .{ .step = 24, .lane = 8, .safe = false },
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "lane", &.{ .ptr, .u64, .u64 }, .u64);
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
        const bound = try b.bitAnd(n, try b.constU64(~@as(u64, 15)));
        try b.writeVar(0, entry, try b.constU64(case.start));
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        try b.branch(try b.cmp(.cmp_ult, i, bound), check, exit);
        b.switchToBlock(check);
        const index = try b.add(try b.constU64(case.lane), i);
        try b.branch(try b.cmp(.cmp_ult, index, n), latch, fail);
        b.switchToBlock(latch);
        try b.store8(try b.gep(base, index, 1), index, 0);
        try b.writeVar(0, latch, try b.add(i, try b.constU64(case.step)));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(i);
        b.switchToBlock(fail);
        try b.ret(try b.constU64(std.math.maxInt(u64)));
        var before = try b.finish();
        defer before.deinit(a);
        var after = try @import("../verify_packet.zig").cloneFunction(a, &before);
        defer after.deinit(a);
        try std.testing.expectEqual(case.safe, try run(a, &after, a));
        try @import("validate.zig").validateFunc(a, &after, null);
        const execute = @import("autovec.zig").executeLoop;
        for (0..66) |size| {
            var old: [64]u64 = @splat(0);
            var new = old;
            try std.testing.expectEqual(try execute(&before, size, 0, &old), try execute(&after, size, 0, &new));
            try std.testing.expectEqualSlices(u64, &old, &new);
        }
    }
}
