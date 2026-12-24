const std = @import("std");
const ssa = @import("../../ssa/mod.zig");
const opt = @import("../../opt.zig");
const Module = ssa.Module;
const Op = ssa.Op;
const NONE = ssa.NONE;
const BlockId = ssa.BlockId;

test "dominator intervals separate siblings and exclude unreachable blocks" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "diamond", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    const dead = try b.createBlock();
    b.switchToBlock(entry);
    const cond = try b.param(0);
    try b.branch(cond, left, right);
    b.switchToBlock(left);
    try b.jump(join);
    b.switchToBlock(right);
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(cond);
    b.switchToBlock(dead);
    try b.ret(try b.constU64(0));
    var f = try b.finish();
    defer f.deinit(a);
    var dom = try ssa.computeDominators(a, &f);
    defer dom.deinit(a);
    try std.testing.expect(dom.dominates(entry, join));
    try std.testing.expect(!dom.dominates(left, right));
    try std.testing.expect(!dom.dominates(right, join));
    try std.testing.expect(!dom.dominates(entry, dead));
    try std.testing.expect(dom.dominates(dead, dead));
    try std.testing.expectEqual(NONE, dom.tin[dead]);
    try std.testing.expectEqual(NONE, dom.tout[dead]);
}

test "hot RPO preserves phi edges before panic, exit and unreachable blocks" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    const panic_id = try m.addFunction(a, .{ .name = "cold_path", .attrs = .{ .cold = true } });
    var b = try ssa.SsaBuilder.init(a, "layout", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const dead = try b.createBlock();
    const fail = try b.createBlock();
    const exit = try b.createBlock();
    const check = try b.createBlock();
    const split = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const cond = try b.param(0);
    try b.branch(cond, fail, check);
    b.switchToBlock(dead);
    try b.ret(try b.constU64(99));
    b.switchToBlock(fail);
    try b.ret(try b.call(panic_id, .u64, &.{}));
    b.switchToBlock(exit);
    _ = try b.syscall(1, &.{cond});
    try b.ret(cond);
    b.switchToBlock(check);
    try b.branch(cond, exit, split);
    b.switchToBlock(split);
    try b.branch(cond, left, right);
    for ([_]BlockId{ left, right }, 0..) |arm, i| {
        b.switchToBlock(arm);
        try b.writeVar(0, arm, try b.constU64(40 + i));
        try b.jump(join);
    }
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    var f = try b.finish();
    defer f.deinit(a);
    const facts = try @import("../effects.zig").infer(a, &m);
    defer a.free(facts);
    m.functions.items[0].attrs.cold = false;
    try std.testing.expect(try @import("../dce_layout.zig").orderHotColdBlocks(a, &f, facts));
    try ssa.validateFunc(a, &f, &m);
    for (0..9) |i| try std.testing.expectEqual(i == 6 or i == 7, f.isColdBlock(@intCast(i), facts));
    try std.testing.expectEqual(99, f.insts.get(f.blocks.items[8].inst_start + 1).constVal());
    const phi = f.blocks.items[5].inst_start + 1;
    try std.testing.expectEqual(Op.phi, f.insts.items(.op)[phi]);
    const args = f.phiArgsOf(phi);
    try std.testing.expectEqual(2, args.len);
    for (args, f.predsOf(5), 0..) |arg, pred, i| {
        try std.testing.expectEqual(pred, arg.block);
        try std.testing.expectEqual(40 + i, f.insts.get(arg.value).constVal());
        try std.testing.expectEqual(5, f.insts.items(.aux)[f.blocks.items[pred].inst_end - 1]);
    }
}

test "boolean comparisons collapse around unsigned nonzero and inverted order" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |invert| {
        var b = try ssa.SsaBuilder.init(a, "bool", &.{ .u64, .u64 }, .i1);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const inner = if (invert) try b.cmp(.cmp_lt, x, y) else try b.cmp(.cmp_ult, zero, x);
        const identity = try b.cmp(.cmp_ne, zero, inner);
        try b.ret(try b.cmp(if (invert) .cmp_ne else .cmp_eq, one, identity));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try opt.optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const result = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try std.testing.expectEqual(if (invert) Op.cmp_le else Op.cmp_ne, result.op);
        try std.testing.expectEqual(Op.param, f.insts.items(.op)[result.lhs]);
        try std.testing.expectEqual(@intFromBool(invert), f.insts.items(.aux)[result.lhs]);
        if (invert) {
            try std.testing.expectEqual(Op.param, f.insts.items(.op)[result.rhs]);
            try std.testing.expectEqual(0, f.insts.items(.aux)[result.rhs]);
        } else {
            try std.testing.expectEqual(Op.const_u64, f.insts.items(.op)[result.rhs]);
            try std.testing.expectEqual(0, f.insts.get(result.rhs).constVal());
        }
    }
}

test "CFG folds nonzero branch and threads a chain of empty jumps" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "thread", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const dead = try b.createBlock();
    const first = try b.createBlock();
    const second = try b.createBlock();
    const live = try b.createBlock();
    b.switchToBlock(entry);
    try b.branch(try b.constU64(2), first, dead);
    b.switchToBlock(dead);
    try b.ret(try b.constU64(10));
    b.switchToBlock(first);
    try b.jump(second);
    b.switchToBlock(second);
    try b.jump(live);
    b.switchToBlock(live);
    try b.ret(try b.constU64(20));
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try @import("../cfg.zig").simplify(a, &f, a, null));
    try ssa.validateFunc(a, &f, null);
    try std.testing.expectEqual(1, f.blocks.items.len);
    try std.testing.expectEqual(20, f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]).constVal());
    try std.testing.expect(!try @import("../cfg.zig").simplify(a, &f, a, null));
}

test "LICM moves a header load and dependent arithmetic only in a read-only loop" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |writes| {
        var b = try ssa.SsaBuilder.init(a, "invariant", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const x = try b.param(1);
        try b.jump(header);
        b.switchToBlock(header);
        const sum = try b.add(try b.udiv(try b.load64(ptr, 0), x), x);
        try b.branch(sum, latch, exit);
        b.switchToBlock(latch);
        if (writes) try b.store64(ptr, sum, 0);
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(sum);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("../licm.zig").runLicm(a, &f);
        try ssa.validateFunc(a, &f, null);
        const blk = f.blocks.items[if (writes) header else entry];
        const ops = f.insts.items(.op)[blk.inst_start..blk.inst_end];
        try std.testing.expect(std.mem.findScalar(Op, ops, .load64) != null);
        try std.testing.expect(std.mem.findScalar(Op, ops, .udiv) != null);
        try std.testing.expect(std.mem.findScalar(Op, ops, .add) != null);
    }
}

test "CFG drops a dead incoming value when a branch becomes a jump" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "pruned_phi", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    try b.branch(try b.constU64(0), left, right);
    for ([_]BlockId{ left, right }, 0..) |arm, i| {
        b.switchToBlock(arm);
        try b.writeVar(0, arm, try b.constU64(40 + i));
        try b.jump(join);
    }
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try @import("../cfg.zig").simplify(a, &f, a, null));
    try ssa.validateFunc(a, &f, null);
    try std.testing.expectEqual(0, f.phi_incomings.items.len);
    try std.testing.expect(std.mem.findScalar(Op, f.insts.items(.op), .phi) == null);
    _ = try opt.optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    try std.testing.expectEqual(41, f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]).constVal());
}

test "a shift of every lane by one number, and a vector that is nothing but zeros, have the type of what they became" {
    const a = std.testing.allocator;
    const V = ssa.VectorOp;
    for ([_]struct { V, u64, V }{
        .{ .vshl_u16x8, 0x0003_0003_0003_0003, .vshli },
        .{ .vshr_u32x4, 0x0000_0005_0000_0005, .vshri },
        .{ .vshr_i16x8, 0x0007_0007_0007_0007, .vsari },
        .{ .vshr_i64x2, 9, .vsari },
        // Twice, so that no bit is left.
        .{ .vshl_u16x8, 0x0008_0008_0008_0008, .vxor128 },
    }) |case| {
        errdefer std.debug.print("{t}\n", .{case[0]});
        var b = try ssa.SsaBuilder.init(a, "lanes", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const y = try b.v128(.vsplat64, try b.constU64(case[1]), ssa.NONE);
        var x = try b.load128(.u8x16, p, 0);
        if (case[2] == .vxor128) x = try b.v128(case[0], x, y);
        try b.store128(p, try b.v128(case[0], x, y), 16);
        try b.ret(try b.constU64(0));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try opt.optimizeFunc(a, &f);
        // It refuses a vector whose type is not that of its operation.
        try ssa.validateFunc(a, &f, null);
        var found = false;
        for (f.insts.items(.op), f.insts.items(.aux), f.insts.items(.ty)) |op, aux, ty| if (op == .v128 and V.decode(aux) == case[2]) {
            found = true;
            try std.testing.expectEqual(case[2].valueType(), ty);
        };
        try std.testing.expect(found);
    }
}

test "release bit identities preserve word boundaries after GVN and compaction" {
    const a = std.testing.allocator;
    const Case = enum { masks, shift, discard, rotate, sign, positive, quotient, remainder, signed };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case: {s}\n", .{@tagName(case)});
        var b = try ssa.SsaBuilder.init(a, "word", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const result = switch (case) {
            .masks => try b.bitAnd(try b.bitAnd(x, try b.constU64(0xff0f)), try b.constU64(0x0fff)),
            .shift, .discard => try b.shl(try b.shl(x, try b.constU64(31)), try b.constU64(if (case == .shift) 32 else 33)),
            .rotate => blk: {
                const k = try b.constU64(13);
                const r = try b.constU64(51);
                const rot = try b.bitOr(try b.shl(x, k), try b.lsr(x, r));
                break :blk try b.bitOr(try b.lsr(rot, k), try b.shl(rot, r));
            },
            .sign, .positive => try b.cmp(if (case == .sign) .cmp_ne else .cmp_eq, try b.bitAnd(x, try b.constU64(1 << 63)), try b.constU64(0)),
            .quotient => try b.udiv(x, try b.add(try b.constU64(3), try b.constU64(4))),
            .remainder => try b.binop(.urem, .u64, x, try b.constU64(100)),
            .signed => try b.sdiv(x, try b.constU64(0 -% @as(u64, 7))),
        };
        try b.ret(result);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try opt.optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try std.testing.expect(std.mem.countScalar(Op, ops, .bit_and) <= @as(usize, @intFromBool(case == .masks)));
        try std.testing.expect(std.mem.countScalar(Op, ops, .shl) <= @as(usize, @intFromBool(case == .shift)));
        for ([_]Op{ .sdiv, .udiv, .urem, .bit_or }) |op| try std.testing.expect(std.mem.findScalar(Op, ops, op) == null);
        for ([_]u64{ 0, 1, 6, 7, 8, 99, 100, 101, 0x123456789abcdef0, 1 << 63, std.math.maxInt(u64) - 1, std.math.maxInt(u64) }) |word| {
            const expected: u64 = switch (case) {
                .masks => word & 0xf0f,
                .shift => word << 63,
                .discard => 0,
                .rotate => word,
                .sign => word >> 63,
                .positive => 1 - (word >> 63),
                .quotient => word / 7,
                .remainder => word % 100,
                .signed => @bitCast(@divTrunc(@as(i64, @bitCast(word)), -7)),
            };
            var values: [64]u64 = undefined;
            for (ops, 0..) |op, i| {
                const inst = f.insts.get(i);
                values[i] = switch (op) {
                    .block => continue,
                    .param => word,
                    .const_u64 => inst.constVal(),
                    .ret => {
                        try std.testing.expectEqual(expected, values[inst.lhs]);
                        break;
                    },
                    else => ssa.meaning.binary(op, values[inst.lhs], values[inst.rhs]) orelse return error.UnexpectedInstruction,
                };
            }
        }
    }
}

test "release converts min max and wrapping abs diamonds to a select" {
    const a = std.testing.allocator;
    const Diamond = enum { min, max, wrapping_abs };
    for (std.enums.values(Diamond)) |mode| {
        errdefer std.debug.print("diamond: {s}\n", .{@tagName(mode)});
        var b = try ssa.SsaBuilder.init(a, "choose", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = if (mode == .wrapping_abs) try b.constU64(0) else try b.param(1);
        try b.branch(try b.cmp(.cmp_lt, x, y), yes, no);
        b.switchToBlock(yes);
        try b.writeVar(0, yes, switch (mode) {
            .min => x,
            .max => y,
            .wrapping_abs => try b.sub(y, x),
        });
        try b.jump(join);
        b.switchToBlock(no);
        try b.writeVar(0, no, if (mode == .min) y else x);
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try opt.optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try std.testing.expectEqual(0, std.mem.countScalar(Op, ops, .branch));
        try std.testing.expectEqual(1, std.mem.countScalar(Op, ops, .select));
        const select = f.insts.get(f.insts.items(.lhs)[ops.len - 1]);
        const cmp = f.insts.get(select.lhs);
        if (mode == .wrapping_abs) {
            const neg = f.insts.get(select.rhs);
            try std.testing.expectEqual(Op.sub, neg.op);
            try std.testing.expectEqual(cmp.lhs, neg.rhs);
            try std.testing.expectEqual(cmp.rhs, neg.lhs);
        } else try std.testing.expectEqual(if (mode == .min) cmp.lhs else cmp.rhs, select.rhs);
        try std.testing.expectEqual(if (mode == .min) cmp.rhs else cmp.lhs, select.aux);
    }
}

test "loop egraph extracts shifts, xor cancellation and fused masks before GVN" {
    const a = std.testing.allocator;
    const Case = enum { scale, cancel, mask };
    for ([_]Case{ .scale, .cancel, .mask }) |case| {
        errdefer std.debug.print("case: {s}\n", .{@tagName(case)});
        var b = try ssa.SsaBuilder.init(a, "small", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const y = try b.param(1);
        try b.jump(head);
        b.switchToBlock(head);
        const x = try b.load64(ptr, 0);
        const partial = switch (case) {
            .scale => try b.add(try b.mul(x, try b.constU64(2)), x),
            .cancel => try b.bitXor(x, y),
            .mask => try b.bitAnd(x, try b.constU64(0xff33)),
        };
        try b.jump(latch);
        b.switchToBlock(latch);
        const result = switch (case) {
            .scale => try b.add(partial, x),
            .cancel => try b.bitXor(partial, y),
            .mask => try b.bitAnd(partial, try b.constU64(0x33ff)),
        };
        try b.store64(ptr, result, 0);
        try b.branch(y, head, exit);
        b.switchToBlock(exit);
        try b.ret(result);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try opt.optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        const ret = std.mem.findScalar(Op, ops, .ret) orelse return error.MissingReturn;
        const root = f.insts.get(f.insts.items(.lhs)[ret]);
        try std.testing.expectEqual(switch (case) {
            .scale => Op.shl,
            .cancel => Op.load64,
            .mask => Op.bit_and,
        }, root.op);
        if (case != .cancel) {
            try std.testing.expectEqual(Op.load64, ops[root.lhs]);
            try std.testing.expectEqual(Op.const_u64, ops[root.rhs]);
            try std.testing.expectEqual(@as(u64, if (case == .scale) 2 else 0x3333), f.constValueAt(root.rhs));
        }
    }
}

test "loop egraph bounds hot self loops at 64 instructions" {
    const a = std.testing.allocator;
    var slab: ssa.jobs.Scratch = undefined;
    slab.init(a);
    defer slab.deinit();
    const Loop = struct { cold: bool = false, size: usize, expect_edits: bool };
    for ([_]Loop{
        .{ .size = 64, .expect_edits = true },
        .{ .size = 65, .expect_edits = false },
        .{ .cold = true, .size = 64, .expect_edits = false },
    }) |loop| {
        const size = loop.size;
        errdefer std.debug.print("loop cold={}, size={d}\n", .{ loop.cold, size });
        var b = try ssa.SsaBuilder.init(a, "loop", &.{ .u64, .u64 }, .u64);
        b.attrs.cold = loop.cold;
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        try b.jump(head);
        b.switchToBlock(head);
        var v = x;
        for (0..size - 2) |_| v = try b.bitXor(v, y);
        try b.branch(y, head, exit);
        b.switchToBlock(exit);
        try b.ret(v);
        var f = try b.finish();
        defer f.deinit(a);
        const blk = f.blocks.items[head];
        try std.testing.expectEqual(size, blk.inst_end - blk.inst_start);
        slab.reset();
        const start = std.Io.Clock.Timestamp.now(std.testing.io, .boot);
        const edits = try @import("../loop_egraph.zig").run(slab.allocator(), &f, &.{});
        const ns = start.durationTo(.now(std.testing.io, .boot)).raw.toNanoseconds();
        if (loop.expect_edits) std.debug.print("loop egraph 64 instructions {d} ns\n", .{ns});
        try std.testing.expectEqual(loop.expect_edits, edits != 0);
        try std.testing.expect(!slab.spilled);
    }
}

test "loop egraph skips outer loops and preserves an intermediate used after exit" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "nested", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const outer = try b.createBlock();
    const inner = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    try b.jump(outer);
    b.switchToBlock(outer);
    const outside = try b.bitXor(try b.bitXor(x, y), y);
    try b.jump(inner);
    b.switchToBlock(inner);
    const inside = try b.bitXor(y, try b.bitXor(y, outside));
    const shared = try b.bitAnd(inside, try b.constU64(0xff33));
    const masked = try b.bitAnd(shared, try b.constU64(0x33ff));
    try b.branch(masked, inner, latch);
    b.switchToBlock(latch);
    try b.branch(y, outer, exit);
    b.switchToBlock(exit);
    try b.ret(shared);
    var f = try b.finish();
    defer f.deinit(a);
    var slab = std.heap.ArenaAllocator.init(a);
    defer slab.deinit();
    try std.testing.expectEqual(1, try @import("../loop_egraph.zig").run(slab.allocator(), &f, &.{}));
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    // finish() renumbers builder values when it emits block markers.
    const lhs = f.insts.items(.lhs);
    const saved = lhs[f.blocks.items[exit].inst_end - 1];
    const result = lhs[f.blocks.items[inner].inst_end - 1];
    const alias = lhs[saved];
    const original = f.blocks.items[outer].inst_end - 2;
    try std.testing.expectEqual(Op.bit_xor, ops[original]);
    try std.testing.expectEqual(Op.copy, ops[alias]);
    try std.testing.expectEqual(original, lhs[alias]);
    try std.testing.expectEqual(Op.bit_and, ops[saved]);
    try std.testing.expectEqual(saved, lhs[result]);
}

/// caller: a call of function 1, direct or through a pointer that is one of two functions.
fn unwinding(a: std.mem.Allocator, callee_calls: bool, guess: bool) !Module {
    var m: Module = .{};
    errdefer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const x = try b.param(0);
    const result = if (guess)
        try b.callIndirect(try b.select(.ptr, x, try b.fnPtr(1), try b.fnPtr(2)), .u64, &.{x})
    else
        try b.call(1, .u64, &.{x});
    const normal = try b.createBlock();
    const pad = try b.createBlock();
    try b.unwind(normal, pad);
    try b.sealBlock(normal);
    try b.sealBlock(pad);
    b.switchToBlock(normal);
    try b.ret(result);
    b.switchToBlock(pad);
    _ = try b.caught(.cleanup);
    try b.ret(x);
    _ = try m.addFunction(a, try b.finish());
    for (1..3) |id| {
        var callee = try ssa.SsaBuilder.init(a, "callee", &.{.u64}, .u64);
        defer callee.deinit();
        callee.switchToBlock(try callee.createBlock());
        try callee.sealBlock(0);
        const p = try callee.param(0);
        try callee.ret(if (id == 1 and callee_calls) try callee.call(1, .u64, &.{p}) else try callee.add(p, p));
        _ = try m.addFunction(a, try callee.finish());
    }
    return m;
}

test "a landing pad goes with the callee's last call, and no guess splits its call" {
    const a = std.testing.allocator;
    for ([_][2]bool{ .{ false, false }, .{ true, false }, .{ true, true } }) |row| {
        errdefer std.debug.print("callee calls {}, through a pointer {}\n", .{ row[0], row[1] });
        var m = try unwinding(a, row[0], row[1]);
        defer m.deinit(a);
        try ssa.validateModule(a, &m);
        if (row[1]) try std.testing.expectEqual(0, try @import("../devirt.zig").run(a, &m, 0));
        if (!row[1]) _ = try @import("../inliner.zig").inlineSmallFunctions(a, &m, 64);
        try ssa.validateModule(a, &m);
        const ops = m.functions.items[0].insts.items(.op);
        const pads = std.mem.countScalar(Op, ops, .caught);
        try std.testing.expectEqual(pads, std.mem.countScalar(Op, ops, .unwind));
        try std.testing.expectEqual(@intFromBool(row[0]), pads);
    }
}

test "a landing pad is entered by one unwinding call and nothing else" {
    const a = std.testing.allocator;
    const Bad = enum { nothing, no_call, pad_is_normal, no_caught, result_in_pad };
    for (std.enums.values(Bad)) |bad| {
        errdefer std.debug.print("{t}\n", .{bad});
        var m = try unwinding(a, true, false);
        defer m.deinit(a);
        const insts = m.functions.items[0].insts;
        const ops = insts.items(.op);
        const call: u32 = @intCast(std.mem.findScalar(Op, ops, .call).?);
        const caught = std.mem.findScalar(Op, ops, .caught).?;
        switch (bad) {
            .nothing => {},
            .no_call => ops[call] = .const_u64,
            .pad_is_normal => insts.items(.aux)[call + 1] = insts.items(.rhs)[call + 1],
            .no_caught => ops[caught] = .nop,
            .result_in_pad => insts.items(.lhs)[caught + 1] = call,
        }
        const checked = ssa.validateFunc(a, &m.functions.items[0], null);
        switch (bad) {
            .nothing => try checked,
            .no_call => try std.testing.expectError(error.UnwindWithoutCall, checked),
            .pad_is_normal, .no_caught => try std.testing.expectError(error.InvalidLandingPad, checked),
            .result_in_pad => try std.testing.expectError(error.ResultOfUnwoundCall, checked),
        }
    }
}

test "LICM preserves instruction storage and call arguments across dependent hoists" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "hoist", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.jump(header);
    b.switchToBlock(header);
    const twice = try b.add(x, x);
    try b.branch(twice, latch, exit);
    b.switchToBlock(latch);
    const product = try b.mul(twice, x);
    _ = try b.call(0, .u64, &.{ product, twice });
    try b.jump(header);
    b.switchToBlock(exit);
    try b.ret(twice);
    var f = try b.finish();
    defer f.deinit(a);
    const storage = f.insts.items(.op).ptr;
    try std.testing.expect(try @import("../licm.zig").runLicm(a, &f));
    try std.testing.expect(storage == f.insts.items(.op).ptr);
    try ssa.validateFunc(a, &f, null);
    const args = f.call_args.items;
    try std.testing.expectEqual(2, args.len);
    try std.testing.expect(args[0] < f.blocks.items[entry].inst_end);
    try std.testing.expectEqual(ssa.Op.mul, f.insts.get(args[0]).op);
    try std.testing.expectEqual(ssa.Op.add, f.insts.get(args[1]).op);
    try std.testing.expectEqual(args[1], f.insts.get(args[0]).lhs);
    try std.testing.expectEqual(args[1], f.insts.get(f.blocks.items[exit].inst_end - 1).lhs);
    try std.testing.expect(!try @import("../licm.zig").runLicm(a, &f));
}

test "hot layout keeps a shared return ahead of a cold call and its cleanup loop" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    const slow = try m.addFunction(a, .{ .name = "slow", .attrs = .{ .cold = true } });
    var b = try ssa.SsaBuilder.init(a, "recover", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const recovery = try b.createBlock();
    const cleanup = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.writeVar(0, entry, x);
    try b.branch(x, join, recovery);
    b.switchToBlock(recovery);
    const y = try b.call(slow, .u64, &.{});
    try b.jump(cleanup);
    b.switchToBlock(cleanup);
    try b.writeVar(0, cleanup, y);
    try b.branch(y, cleanup, join);
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    var f = try b.finish();
    defer f.deinit(a);
    const facts = try @import("../effects.zig").infer(a, &m);
    defer a.free(facts);
    m.functions.items[0].attrs.cold = false;
    try std.testing.expect(try @import("../dce_layout.zig").orderHotColdBlocks(a, &f, facts));
    try ssa.validateFunc(a, &f, &m);
    try std.testing.expectEqual(@as(BlockId, 1), f.terminator(0).rhs);
    try std.testing.expectEqual(Op.ret, f.terminator(1).op);
    try std.testing.expect(f.isColdBlock(2, facts));
    try std.testing.expectEqual(@as(BlockId, 1), f.terminator(3).aux);
    try std.testing.expect(!try @import("../dce_layout.zig").orderHotColdBlocks(a, &f, facts));
}

test "hot layout puts the path into a trap after normal return" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "guard", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const fail = try b.createBlock();
    const stop = try b.createBlock();
    const ok = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.branch(x, ok, fail);
    b.switchToBlock(fail);
    try b.jump(stop);
    b.switchToBlock(stop);
    try b.trap();
    b.switchToBlock(ok);
    try b.ret(x);
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try @import("../dce_layout.zig").orderHotColdBlocks(a, &f, &.{}));
    try ssa.validateFunc(a, &f, null);
    try std.testing.expectEqual(Op.ret, f.terminator(1).op);
    const guard = f.terminator(f.terminator(0).aux);
    try std.testing.expectEqual(Op.jump, guard.op);
    try std.testing.expectEqual(Op.trap, f.terminator(guard.aux).op);
}

test "smulh is a pure commutative word operation and folds signed extremes" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "signed_high", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const left = try b.smulh(x, y);
    const right = try b.smulh(y, x);
    _ = try b.smulh(x, x);
    try b.ret(try b.sub(left, right));
    var f = try b.finish();
    defer f.deinit(a);
    try t.expectEqual(0, f.call_args.items.len);
    try t.expectEqual(3, std.mem.countScalar(Op, f.insts.items(.op), .smulh));
    try ssa.validateFunc(a, &f, null);
    _ = try opt.optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(0, std.mem.countScalar(Op, f.insts.items(.op), .smulh));
    const fold = ssa.meaning.binary;
    const edges = [_]i64{ std.math.minInt(i64), -7, -1, 0, 1, 7, std.math.maxInt(i64) };
    for (edges) |l| for (edges) |r| {
        const high: i64 = @intCast((@as(i128, l) * r) >> 64);
        try t.expectEqual(@as(u64, @bitCast(high)), fold(.smulh, @bitCast(l), @bitCast(r)).?);
    };
}

test "ir.effects an unused result cannot separate a call from its unwind terminator" {
    const a = std.testing.allocator;
    var m = try unwinding(a, false, false);
    defer m.deinit(a);
    const caller = &m.functions.items[0];
    const ops = caller.insts.items(.op);
    caller.insts.items(.lhs)[std.mem.findScalar(Op, ops, .ret).?] = @intCast(std.mem.findScalar(Op, ops, .param).?);
    try ssa.validateModule(a, &m);
    _ = try opt.optimizeModuleWithOptions(a, &m, .{ .level = .dev });
    try ssa.validateModule(a, &m);
    const call = std.mem.findScalar(Op, caller.insts.items(.op), .call) orelse return error.MissingCall;
    try std.testing.expect(caller.unwinds(call));
}

test "hot layout keeps loop body contiguous after header before post-loop exit and is idempotent" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "loop_layout", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const exit = try b.createBlock();
    const body = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(exit);
    try b.ret(i);
    b.switchToBlock(body);
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(try @import("../dce_layout.zig").orderHotColdBlocks(a, &f, &.{}));
    try ssa.validateFunc(a, &f, null);
    // Block 1 is header, block 2 must be the loop body (jumping back to 1), block 3 is exit (.ret).
    try t.expectEqual(Op.branch, f.terminator(1).op);
    try t.expectEqual(@as(BlockId, 2), f.terminator(1).rhs);
    try t.expectEqual(Op.jump, f.terminator(2).op);
    try t.expectEqual(@as(BlockId, 1), f.terminator(2).aux);
    try t.expectEqual(Op.ret, f.terminator(3).op);
    try t.expect(!try @import("../dce_layout.zig").orderHotColdBlocks(a, &f, &.{}));
}

test "a branch that says a proof removes the same check after it, then itself" {
    const a = std.testing.allocator;
    for ([_]enum { proved, tested, silent }{ .proved, .tested, .silent }, [_]usize{ 0, 1, 1 }) |kind, left| {
        var m: Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "proof", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const said = try b.createBlock();
        const inside = try b.createBlock();
        const away = try b.createBlock();
        const outside = try b.createBlock();
        b.switchToBlock(entry);
        const i = try b.param(0);
        const n = try b.param(1);
        if (kind == .silent) try b.jump(said) else try b.branch(try b.cmp(.cmp_ult, i, n), said, away);
        b.switchToBlock(said);
        try b.branch(try b.cmp(.cmp_ult, i, n), inside, outside);
        b.switchToBlock(inside);
        try b.ret(try b.sub(n, i));
        b.switchToBlock(away);
        if (kind == .proved) try b.never() else try b.trap();
        b.switchToBlock(outside);
        try b.trap();
        _ = try m.addFunction(a, try b.finish());
        _ = try opt.optimizeModule(a, &m);
        try ssa.validateModule(a, &m);
        const ops = m.functions.items[0].insts.items(.op);
        try std.testing.expectEqual(left, std.mem.countScalar(Op, ops, .branch));
        try std.testing.expectEqual(left, std.mem.countScalar(Op, ops, .trap));
    }
}
