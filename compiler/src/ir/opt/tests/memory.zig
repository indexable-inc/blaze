const std = @import("std");
const ssa = @import("../../ssa/mod.zig");
const opt = @import("../../opt.zig");
const Module = ssa.Module;
const Op = ssa.Op;
const NONE = ssa.NONE;

test "typed vector GVN shares lane arithmetic and retains ordered memory operations" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "packets", &.{ .ptr, .ptr }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    const q = try b.param(1);
    const x = try b.load128(.u8x16, p, 0);
    const y = try b.load128(.u8x16, q, 0);
    try std.testing.expectError(error.InvalidNeonOperands, b.v128(.vadd_u32x4, x, p));
    inline for (.{ ssa.VectorOp.vadd_u8x16, ssa.VectorOp.vadd_u8x16, ssa.VectorOp.vxor128 }, .{ p, q, p }) |op, dest| {
        try b.store128(dest, try b.v128(op, x, y), 0);
    }
    try b.ret(try b.load64(p, 0));
    _ = try module.addFunction(a, try b.finish());
    try ssa.validateModule(a, &module);
    _ = try opt.optimizeModule(a, &module);
    try ssa.validateModule(a, &module);
    const f = &module.functions.items[0];
    const ops = f.insts.items(.op);
    try std.testing.expectEqual(2, std.mem.countScalar(Op, ops, .v128));
    try std.testing.expectEqual(2, std.mem.countScalar(Op, ops, .load128));
    try std.testing.expectEqual(3, std.mem.countScalar(Op, ops, .store128));
    const i = std.mem.findScalar(Op, ops, .v128).?;
    f.insts.items(.ty)[i] = .u32x4;
    try std.testing.expectError(error.TypeMismatch, ssa.validateModule(a, &module));
}

test "parallel optimization eliminates forwarded slots but respects overlap and truncation" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    for (0..12) |i| {
        var b = try ssa.SsaBuilder.init(a, "slot", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const input = try b.param(0);
        const slot = try b.stackAlloc(16, 8);
        try b.store64(slot, input, 0);
        // A byte at offset 8 is disjoint. At offset 7 it kills the wide store.
        try b.store8(slot, input, if (i % 3 == 1) 7 else 8);
        try b.ret(if (i % 3 == 2) try b.load8(slot, 8) else try b.load64(slot, 0));
        _ = try module.addFunction(a, try b.finish());
    }
    try ssa.validateModule(a, &module);
    _ = try opt.optimizeModule(a, &module);
    try ssa.validateModule(a, &module);
    for (module.functions.items, 0..) |*func, i| {
        const ops = func.insts.items(.op);
        const result = func.insts.items(.lhs)[ops.len - 1];
        if (i % 3 == 0) {
            try std.testing.expectEqual(Op.param, ops[result]);
            try std.testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
        } else if (i % 3 == 1) {
            try std.testing.expectEqual(Op.bit_or, ops[result]);
            try std.testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
            try std.testing.expect(std.mem.findScalar(Op, ops, .load64) == null);
        } else {
            try std.testing.expect(ops[result] != .param);
        }
    }
}

test "packed local stores forward little-endian values until an overlapping write" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |overlap| {
        var b = try ssa.SsaBuilder.init(a, "pack", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const input = try b.param(0);
        const slot = try b.stackAlloc(16, 8);
        for (0..8) |k| try b.store8(slot, try b.constU64(k + 1), @intCast(k));
        try b.store8(slot, input, if (overlap) 7 else 8);
        try b.ret(try b.load64(slot, 0));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try opt.optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        const result = f.insts.get(f.insts.items(.lhs)[ops.len - 1]);
        if (overlap) {
            try std.testing.expectEqual(Op.bit_or, result.op);
            try std.testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
            try std.testing.expect(std.mem.findScalar(Op, ops, .load64) == null);
        } else {
            try std.testing.expectEqual(Op.const_u64, result.op);
            try std.testing.expectEqual(@as(u64, 0x0807060504030201), result.constVal());
        }
    }
}

test "large release prepass forwards packed four-byte prefix beyond 128 stores" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "large", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const slot = try b.stackAlloc(8 * 16385, 8);
    for (0..7) |k| try b.store8(slot, try b.constU64(k + 1), @intCast(k));
    for (1..16385) |k| try b.store64(slot, try b.constU64(k), @intCast(k * 8));
    try b.ret(try b.load32(slot, 0));
    var f = try b.finish();
    defer f.deinit(a);
    const stats = try opt.optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    try std.testing.expect(stats.dce_removed > 32768);
    try std.testing.expectEqualSlices(Op, &.{ .block, .const_u64, .ret }, f.insts.items(.op));
    try std.testing.expectEqual(0x04030201, f.insts.get(1).constVal());
}

test "one dev pass removes a folded stack copy but preserves a gep passed to a call" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "stack_copy", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const input = try b.param(0);
    const index = try b.constU64(1);
    const local_ptr = try b.gep(try b.stackAlloc(16, 8), index, 8);
    try b.store64(local_ptr, input, 0);
    const escaped = try b.gep(try b.stackAlloc(16, 8), index, 8);
    try b.store64(escaped, try b.load64(local_ptr, 0), 0);
    try b.ret(try b.call(0, .u64, &.{escaped}));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try opt.optimizeFuncDev(a, &f);
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try std.testing.expectEqualSlices(Op, &.{ .block, .param, .const_u64, .stack_alloc, .gep, .store64, .call, .ret }, ops);
    const store = f.insts.get(5);
    try std.testing.expectEqual(3, store.lhs);
    try std.testing.expectEqual(1, store.rhs);
    try std.testing.expectEqual(8, store.aux);
    try std.testing.expectEqual(4, f.call_args.items[0]);
}

test "SROA extracts a high byte and packs dynamic byte stores without stack traffic" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |pack| {
        var b = try ssa.SsaBuilder.init(a, "subword", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const slot = try b.stackAlloc(8, 8);
        if (pack) {
            for (0..8) |k| try b.store8(slot, x, @intCast(k));
            try b.ret(try b.load64(slot, 0));
        } else {
            try b.store64(slot, x, 0);
            try b.ret(try b.load8(slot, 5));
        }
        var f = try b.finish();
        defer f.deinit(a);
        _ = try opt.optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try std.testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
        try std.testing.expect(std.mem.findScalar(Op, ops, .bit_and) != null);
        if (pack) {
            try std.testing.expect(std.mem.findScalar(Op, ops, .bit_or) != null);
            try std.testing.expect(std.mem.findScalar(Op, ops, .shl) != null);
        } else {
            const shift = std.mem.findScalar(Op, ops, .lsr) orelse return error.MissingShift;
            try std.testing.expectEqual(40, f.insts.get(f.insts.items(.rhs)[shift]).constVal());
        }
    }
}

test "mem2reg merges entry and backedge stores in a loop phi" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "counter", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const limit = try b.param(0);
    const slot = try b.stackAlloc(8, 8);
    try b.store64(slot, try b.constU64(0), 0);
    try b.jump(header);
    b.switchToBlock(header);
    const count = try b.load64(slot, 0);
    try b.branch(try b.cmp(.cmp_ult, count, limit), body, exit);
    b.switchToBlock(body);
    try b.store64(slot, try b.add(count, try b.constU64(1)), 0);
    try b.jump(header);
    b.switchToBlock(exit);
    try b.ret(count);
    var f = try b.finish();
    defer f.deinit(a);
    _ = try opt.optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try std.testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
    const phi = std.mem.findScalar(Op, ops, .phi) orelse return error.MissingPhi;
    try std.testing.expectEqual(2, f.phiArgsOf(phi).len);
    try std.testing.expectEqual(phi, f.insts.items(.lhs)[std.mem.findScalar(Op, ops, .ret).?]);
}

test "mem2reg merges independent fields and invalidates both sides of a straddling store" {
    const a = std.testing.allocator;
    for ([_]?u32{ null, 0, 7 }, [_]usize{ 2, 1, 0 }) |partial, promoted| {
        var b = try ssa.SsaBuilder.init(a, "pair", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const swap = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const pair = try b.stackAlloc(16, 8);
        try b.store64(pair, x, 0);
        try b.store64(pair, y, 8);
        try b.branch(try b.cmp(.cmp_ult, x, y), swap, join);
        b.switchToBlock(swap);
        try b.store64(pair, y, 0);
        try b.store64(pair, x, 8);
        if (partial) |off| try b.store16(pair, x, off);
        try b.jump(join);
        b.switchToBlock(join);
        const first = try b.load64(pair, 0);
        const second = try b.load64(pair, 8);
        try b.ret(try b.sub(first, second));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("../mem2reg.zig").alone(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try std.testing.expectEqual(promoted, std.mem.countScalar(Op, ops, .phi));
        try std.testing.expectEqual(2 - promoted, std.mem.countScalar(Op, ops, .load64));
        const sub = f.insts.get(std.mem.findScalar(Op, ops, .sub).?);
        for ([_]ssa.ValueId{ sub.lhs, sub.rhs }, 0..) |id, field| {
            if (field < 2 - promoted) {
                try std.testing.expectEqual(Op.load64, ops[id]);
                continue;
            }
            try std.testing.expectEqual(Op.copy, ops[id]);
            const phi = f.insts.items(.lhs)[id];
            try std.testing.expectEqual(Op.phi, ops[phi]);
            for (f.phiArgsOf(phi)) |inc| {
                const param = f.insts.get(inc.value);
                try std.testing.expectEqual(Op.param, param.op);
                try std.testing.expectEqual(if (inc.block == entry) field else 1 - field, param.aux);
            }
        }
    }
}

test "single dominating narrow store forwards only the truncated bits across a block" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "narrow", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const slot = try b.stackAlloc(8, 8);
    try b.store8(slot, x, 3);
    try b.jump(exit);
    b.switchToBlock(exit);
    try b.ret(try b.load8(slot, 3));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try opt.optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    try std.testing.expect(std.mem.findScalar(Op, f.insts.items(.op), .stack_alloc) == null);
    const mask = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
    try std.testing.expectEqual(Op.bit_and, mask.op);
    try std.testing.expectEqual(255, f.insts.get(mask.rhs).constVal());
}

test "SROA packs byte equality masks across source slot reuse" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "byte_eq", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const src = try b.stackAlloc(16, 8);
    const dst = try b.stackAlloc(8, 8);
    const yes = try b.constU64(255);
    const no = try b.constU64(0);
    try b.store64(src, x, 3);
    var bytes: [8]ssa.ValueId = undefined;
    for (&bytes, 0..) |*v, k| v.* = try b.load8(src, @intCast(k + 3));
    try b.store64(src, y, 3);
    for (bytes, 0..) |v, k| {
        const other = try b.load8(src, @intCast(k + 3));
        const eq = if (k % 2 == 0) try b.cmp(.cmp_eq, v, other) else try b.cmp(.cmp_eq, other, v);
        try b.store8(dst, try b.select(.u64, eq, yes, no), @intCast(k));
    }
    try b.ret(try b.load64(dst, 0));
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try @import("../sroa.zig").runSroa(a, &f));
    _ = try opt.optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    for ([_]Op{ .select, .cmp_eq, .stack_alloc }) |op| try std.testing.expect(std.mem.findScalar(Op, ops, op) == null);
    try std.testing.expect(std.mem.findScalar(Op, ops, .sub) != null);
}

fn appendPackByte(b: *ssa.SsaBuilder, prev: ssa.ValueId, byte: ssa.ValueId, k: usize) !ssa.ValueId {
    if (k == 0) return byte;
    const shifted = try b.shl(byte, try b.constU64(k * 8));
    return if (k % 2 == 0) b.bitOr(prev, shifted) else b.bitOr(shifted, prev);
}

test "SROA reduces a pure SSA byteEqMask64 pack" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "ssa_byte_eq", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const mask = try b.constU64(255);
    const zero = try b.constU64(0);
    var result = zero;
    for (0..8) |k| {
        const shift = try b.constU64(k * 8);
        const lhs = try b.bitAnd(if (k == 0) x else try b.lsr(x, shift), mask);
        const rhs = try b.bitAnd(if (k == 0) y else try b.lsr(y, shift), mask);
        const byte = try b.select(.u64, try b.cmp(.cmp_eq, lhs, rhs), mask, zero);
        result = try appendPackByte(&b, result, if (k % 2 == 0) byte else try b.bitAnd(mask, byte), k);
    }
    try b.ret(result);
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try @import("../sroa.zig").runSroa(a, &f));
    try ssa.validateFunc(a, &f, null);
    const root = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
    try std.testing.expectEqual(Op.bit_or, root.op);
    try std.testing.expectEqual(Op.sub, f.insts.get(root.lhs).op);
}

test "SROA narrows shifted halfwords with one final left shift" {
    try checkShrn4Pack(.stack);
}

test "SROA reduces a pure SSA shrn4 pack with masked lanes" {
    try checkShrn4Pack(.ssa);
}

fn checkShrn4Pack(comptime form: enum { stack, ssa }) !void {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "shrn4", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const words = [_]ssa.ValueId{ try b.param(0), try b.param(1) };
    const dst: ?ssa.ValueId = if (form == .stack) try b.stackAlloc(8, 8) else null;
    const mask = try b.constU64(255);
    const eight = try b.constU64(8);
    const four = try b.constU64(4);
    var result = mask;
    for (0..8) |k| {
        const word = words[k / 4];
        const shift = (k % 4) * 16;
        const lo = try b.bitAnd(mask, if (shift == 0) word else try b.lsr(word, try b.constU64(shift)));
        const high = try b.lsr(word, try b.constU64(shift + 8));
        const hi = try b.shl(if (shift == 48) high else try b.bitAnd(high, mask), eight);
        const pair = if (k % 2 == 0) try b.bitOr(lo, hi) else try b.bitOr(hi, lo);
        const shifted = try b.lsr(pair, four);
        if (dst) |slot| {
            try b.store8(slot, shifted, @intCast(k));
        } else {
            const byte = if (k % 2 == 0) try b.bitAnd(mask, shifted) else try b.bitAnd(shifted, mask);
            result = try appendPackByte(&b, result, byte, k);
        }
    }
    try b.ret(if (dst) |slot| try b.load64(slot, 0) else result);
    var f = try b.finish();
    defer f.deinit(a);
    try std.testing.expect(try @import("../sroa.zig").runSroa(a, &f));
    try ssa.validateFunc(a, &f, null);
    _ = try opt.optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try std.testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
    try std.testing.expectEqual(1, std.mem.countScalar(Op, ops, .shl));
    const shift = std.mem.findScalar(Op, ops, .shl) orelse return error.MissingShift;
    try std.testing.expectEqual(32, f.constValueAt(f.insts.items(.rhs)[shift]));
}

test "byte search and sum reject loop-carried stores" {
    const a = std.testing.allocator;
    const Scan = enum { sum, search, bounded_search };
    for (std.enums.values(Scan)) |scan| {
        const bounded = scan == .bounded_search;
        const search = scan != .sum;
        for ([_]bool{ false, true }) |write| {
            errdefer std.debug.print("scan: {s}, write: {}\n", .{ @tagName(scan), write });
            var b = try ssa.SsaBuilder.init(a, "scan", &.{ .ptr, .u64 }, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const header = try b.createBlock();
            const body = try b.createBlock();
            const exit = try b.createBlock();
            b.switchToBlock(entry);
            const ptr = if (bounded) try b.stackAlloc(32, 16) else try b.param(0);
            const len = if (bounded) try b.constU64(32) else try b.param(1);
            const zero = try b.constU64(0);
            const one = try b.constU64(1);
            const needle = if (search) try b.constU64('z') else NONE;
            try b.writeVar(0, entry, zero);
            if (!search) try b.writeVar(1, entry, zero);
            try b.jump(header);
            b.switchToBlock(header);
            const index = try b.readVar(0, header);
            const sum = if (search) NONE else try b.readVar(1, header);
            try b.branch(try b.cmp(.cmp_ult, index, len), body, exit);
            b.switchToBlock(body);
            const addr = try b.gep(ptr, index, 1);
            const byte = try b.load8(addr, 0);
            if (write) try b.store8(addr, byte, 1);
            const step = if (search) try b.createBlock() else body;
            if (search) {
                const hit = try b.createBlock();
                try b.branch(try b.cmp(.cmp_eq, byte, needle), hit, step);
                b.switchToBlock(hit);
                try b.ret(index);
                b.switchToBlock(step);
            } else try b.writeVar(1, body, try b.add(sum, byte));
            try b.writeVar(0, step, try b.add(index, one));
            try b.jump(header);
            b.switchToBlock(exit);
            try b.ret(if (search) len else sum);
            var f = try b.finish();
            defer f.deinit(a);
            try ssa.validateFunc(a, &f, null);
            if (bounded) {
                _ = try opt.optimizeFunc(a, &f);
                try ssa.validateFunc(a, &f, null);
                try std.testing.expectEqual(!write, std.mem.findScalar(Op, f.insts.items(.op), .memchr) != null);
                continue;
            }
            const reductions = @import("../reductions.zig");
            const changed = if (search) blk: {
                try std.testing.expect(!@import("../autovec.zig").run(&f));
                break :blk @import("../autovec.zig").runPageSafe(&f);
            } else if (try reductions.lower(a, &f)) |result| blk: {
                f.deinit(a);
                f = result;
                break :blk true;
            } else false;
            try std.testing.expectEqual(!write, changed);
            try ssa.validateFunc(a, &f, null);
            const ops = f.insts.items(.op);
            try std.testing.expectEqual(write, std.mem.findScalar(Op, ops, .store8) != null);
            if (!write) {
                if (search) {
                    try std.testing.expect(std.mem.findScalar(Op, ops, .memchr) != null);
                } else {
                    const site = std.mem.findScalar(Op, ops, .vector) orelse return error.MissingReduction;
                    try std.testing.expect(ssa.VectorOp.decode(f.insts.items(.aux)[site]) == .vsum_u8x16);
                }
            }
        }
    }
}

test "rust.code halfword forwarding truncates and keeps overlapping accesses" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |overlap| {
        var b = try ssa.SsaBuilder.init(a, "halfword", &.{.u64}, .u64);
        defer b.deinit();
        b.attrs = .{ .cold = true, .inlining = .never };
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const slot = try b.stackAlloc(8, 8);
        try b.store16(slot, try b.constU64(0xfeed1234), 1);
        try b.store16(slot, x, if (overlap) 2 else 3);
        try b.ret(try b.load16(slot, 1));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try opt.optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        try std.testing.expect(f.attrs.cold and f.attrs.inlining == .never);
        const result = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        if (overlap) {
            try std.testing.expectEqual(Op.bit_or, result.op);
            try std.testing.expect(std.mem.findScalar(Op, f.insts.items(.op), .stack_alloc) == null);
        } else {
            try std.testing.expectEqual(Op.const_u64, result.op);
            try std.testing.expectEqual(@as(u64, 0x1234), result.constVal());
        }
    }
}

test "rust.code floating arithmetic preserves lane type through optimization" {
    const a = std.testing.allocator;
    for ([_]ssa.IrType{ .f32, .f64 }) |ty| {
        var b = try ssa.SsaBuilder.init(a, "arithmetic", &.{ ty, ty }, ty);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.fneg(try b.fadd(try b.param(0), try b.param(1))));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try opt.optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const result = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try std.testing.expectEqual(ty, result.ty);
        try std.testing.expectEqual(ty, f.insts.items(.ty)[result.lhs]);
    }
}

test "private stack fields survive unrelated calls but escaped fields reload" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |escape| {
        var b = try ssa.SsaBuilder.init(a, "field", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const input = try b.param(0);
        const slot = try b.stackAlloc(24, 8);
        const field = try b.gep(slot, try b.constU64(1), 8);
        try b.store64(field, input, 8);
        _ = try b.call(0, .u64, if (escape) &.{field} else &.{});
        try b.ret(try b.load64(slot, 16));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try opt.optimizeFuncDev(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try std.testing.expect(std.mem.findScalar(ssa.Op, ops, .call) != null);
        try std.testing.expectEqual(escape, std.mem.findScalar(ssa.Op, ops, .stack_alloc) != null);
        const result = f.insts.items(.lhs)[ops.len - 1];
        try std.testing.expectEqual(if (escape) ssa.Op.load64 else ssa.Op.param, ops[result]);
    }
}

test "MemorySSA follows a common unaligned definition through a diamond and keeps conflicting writers" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |overlap| {
        var b = try ssa.SsaBuilder.init(a, "versions", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const arm = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const slot = try b.stackAlloc(16, 8);
        try b.store32(slot, x, 6);
        try b.store32(slot, y, 6);
        try b.branch(try b.cmp(.cmp_ult, x, y), arm, join);
        b.switchToBlock(arm);
        try b.store8(slot, x, if (overlap) 9 else 10);
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.load32(slot, 6));
        var f = try b.finish();
        defer f.deinit(a);
        // Not `slot_words.zig`, which takes the word that stays here.
        try std.testing.expect(try @import("../sroa.zig").forwardSlots(a, &f, a, null));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        for ([_]Op{ .store32, .store8, .load32 }) |op| {
            try std.testing.expectEqual(@as(usize, @intFromBool(overlap)), std.mem.countScalar(Op, ops, op));
        }
        if (!overlap) {
            const mask = f.insts.get(f.insts.items(.lhs)[ops.len - 1]);
            try std.testing.expectEqual(Op.bit_and, mask.op);
            try std.testing.expectEqual(0xffffffff, f.constValueAt(mask.rhs));
            try std.testing.expectEqual(1, f.insts.items(.aux)[mask.lhs]);
        }
    }
}

test "MemorySSA retains a backedge write and disables deletion after search exhaustion" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "backedge", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const slot = try b.stackAlloc(8, 8);
    try b.store16(slot, x, 1);
    try b.jump(head);
    b.switchToBlock(head);
    const y = try b.load16(slot, 1);
    try b.branch(try b.cmp(.cmp_ult, x, y), body, exit);
    b.switchToBlock(body);
    try b.store16(slot, try b.add(y, x), 1);
    try b.jump(head);
    b.switchToBlock(exit);
    try b.ret(y);
    var f = try b.finish();
    defer f.deinit(a);
    const ops = f.insts.items(.op);
    var local = try @import("../../../fast/bitset.zig").Bitset.init(a, ops.len);
    defer local.deinit(a);
    local.set(std.mem.findScalar(Op, ops, .stack_alloc).?);
    var memory = try @import("../memory_ssa.zig").init(a, &f, local);
    defer memory.deinit();
    const load = f.insts.get(std.mem.findScalar(Op, ops, .load16).?);
    // The write before the loop and the one in it both reach the top.
    try std.testing.expectEqual(NONE, memory.read(load, head)[0]);
    memory.fuel = 1;
    try std.testing.expectEqual(NONE, memory.read(load, head)[0]);
    try std.testing.expectEqual(0, memory.fuel);
    try std.testing.expect(!memory.discard());
}

test "MemorySSA extracts an interior halfword across a call only for an unescaped address" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |escape| {
        var b = try ssa.SsaBuilder.init(a, "slice", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const slot = try b.stackAlloc(16, 8);
        try b.store64(slot, x, 4);
        _ = try b.call(0, .u64, if (escape) &.{slot} else &.{});
        try b.jump(exit);
        b.switchToBlock(exit);
        try b.ret(try b.load16(slot, 7));
        var f = try b.finish();
        defer f.deinit(a);
        try std.testing.expectEqual(!escape, try @import("../sroa.zig").runSroa(a, &f));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try std.testing.expectEqual(escape, std.mem.findScalar(Op, ops, .store64) != null);
        if (escape) continue;
        const mask = f.insts.get(f.insts.items(.lhs)[ops.len - 1]);
        try std.testing.expectEqual(Op.bit_and, mask.op);
        try std.testing.expectEqual(65535, f.constValueAt(mask.rhs));
        const shift = f.insts.get(mask.lhs);
        try std.testing.expectEqual(Op.lsr, shift.op);
        try std.testing.expectEqual(24, f.constValueAt(shift.rhs));
    }
}

test "MemorySSA forwards a private argument across a disjoint write but never erases caller stores" {
    const a = std.testing.allocator;
    const Case = enum { disjoint, may_alias, volatile_read, fence, call, escaped, derived, repeated, overflow };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("argument case {s}\n", .{@tagName(case)});
        var b = try ssa.SsaBuilder.init(a, "arguments", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const q = try b.param(1);
        const x = try b.param(2);
        const offset: u32 = if (case == .overflow) std.math.maxInt(u32) - 1 else 6;
        try b.store32(p, x, offset);
        try b.store32(q, x, 6);
        switch (case) {
            .disjoint, .may_alias, .overflow => {},
            .volatile_read => _ = try b.atomicLoad(.u64, q),
            .fence => try b.atomicFence(),
            .call => _ = try b.call(0, .u64, &.{}),
            .escaped => try b.store64(q, p, 0),
            .derived => try b.store8(try b.gep(p, x, 1), x, 0),
            .repeated => try b.store8(try b.param(0), x, 6),
        }
        try b.jump(exit);
        b.switchToBlock(exit);
        try b.ret(try b.load32(p, offset));
        var f = try b.finish();
        defer f.deinit(a);
        if (case != .may_alias) f.param_noalias_mask = 1;
        try std.testing.expectEqual(case == .disjoint, try @import("../sroa.zig").runSroa(a, &f));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try std.testing.expectEqual(2, std.mem.countScalar(Op, ops, .store32));
        try std.testing.expectEqual(case != .disjoint, std.mem.findScalar(Op, ops, .load32) != null);
        if (case == .disjoint) {
            const mask = f.insts.get(f.insts.items(.lhs)[ops.len - 1]);
            try std.testing.expectEqual(Op.bit_and, mask.op);
            try std.testing.expectEqual(0xffffffff, f.constValueAt(mask.rhs));
        }
    }
}

test "mem2reg merges exclusive argument writes at a join and leaves the writes visible" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |initialized| {
        var b = try ssa.SsaBuilder.init(a, "argument_join", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const change = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const x = try b.param(1);
        const y = try b.param(2);
        if (initialized) try b.store64(p, x, 8);
        try b.branch(try b.cmp(.cmp_ult, x, y), change, exit);
        b.switchToBlock(change);
        try b.store64(p, y, 8);
        try b.jump(exit);
        b.switchToBlock(exit);
        try b.ret(try b.load64(p, 8));
        var f = try b.finish();
        defer f.deinit(a);
        f.param_noalias_mask = 1;
        try std.testing.expectEqual(initialized, try @import("../sroa.zig").runSroa(a, &f));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try std.testing.expectEqual(@as(usize, if (initialized) 2 else 1), std.mem.countScalar(Op, ops, .store64));
        try std.testing.expectEqual(initialized, std.mem.findScalar(Op, ops, .phi) != null);
        try std.testing.expectEqual(!initialized, std.mem.findScalar(Op, ops, .load64) != null);
    }
}

test "ir.effects share equal calls but distinguish the last argument and memory reads" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |reads| {
        var m: Module = .{};
        defer m.deinit(a);
        var leaf = try ssa.SsaBuilder.init(a, "leaf", &.{ .u64, .u64, .u64 }, .u64);
        defer leaf.deinit();
        leaf.attrs.inlining = .never;
        leaf.switchToBlock(try leaf.createBlock());
        const p = try leaf.param(0);
        const q = try leaf.param(1);
        const r = try leaf.param(2);
        try leaf.ret(try leaf.add(try leaf.add(if (reads) try leaf.load64(p, 0) else p, q), r));
        const id = try m.addFunction(a, try leaf.finish());
        var b = try ssa.SsaBuilder.init(a, "caller", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const first = try b.call(id, .u64, &.{ x, y, x });
        const other = try b.call(id, .u64, &.{ x, y, y });
        const again = try b.call(id, .u64, &.{ x, y, x });
        try b.ret(try b.add(try b.add(first, other), again));
        _ = try m.addFunction(a, try b.finish());
        _ = try opt.optimizeModuleWithOptions(a, &m, .{ .level = .release });
        try ssa.validateModule(a, &m);
        var count: usize = 0;
        for (m.functions.items[1].insts.items(.op)) |op| count += @intFromBool(op == .call);
        try std.testing.expectEqual(@as(usize, 2) + @intFromBool(reads), count);
    }
}

test "ir.effects dead calls through wrappers keep traps, reads, writes, cycles and indirect calls" {
    const t = std.testing;
    const a = t.allocator;
    const Case = enum { pure, load, store, divide, trap, atomic, indirect, recursive, loop };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var m: Module = .{};
        defer m.deinit(a);
        // Caller first forces postorder. The argument can trap even when the call disappears.
        for (0..3) |i| {
            var b = try ssa.SsaBuilder.init(a, "chain", &.{.u64}, .u64);
            defer b.deinit();
            b.attrs = .{ .inlining = .never, .pure = true, .readonly = true, .nounwind = true, .removable = true };
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            if (i == 0) {
                const v = try b.udiv(try b.constU64(10), x);
                _ = try b.call(1, .u64, &.{v});
                try b.ret(x);
            } else if (i == 1) {
                try b.ret(try b.call(2, .u64, &.{x}));
            } else switch (case) {
                .pure => try b.ret(try b.add(x, x)),
                .load => try b.ret(try b.load64(x, 0)),
                .store => {
                    try b.store64(x, x, 0);
                    try b.ret(x);
                },
                .divide => try b.ret(try b.udiv(try b.constU64(1), x)),
                .trap => try b.trap(),
                .atomic => try b.ret(try b.atomicLoad(.u64, x)),
                .indirect => try b.ret(try b.callIndirect(x, .u64, &.{x})),
                .recursive => try b.ret(try b.call(1, .u64, &.{x})),
                .loop => {
                    const body = try b.createBlock();
                    try b.jump(body);
                    b.switchToBlock(body);
                    try b.jump(body);
                },
            }
            _ = try m.addFunction(a, try b.finish());
        }
        try ssa.validateModule(a, &m);
        const facts = try @import("../effects.zig").infer(a, &m);
        defer a.free(facts);
        const wrapper = facts[1];
        try t.expectEqual(case == .pure, wrapper.removable);
        if (case == .pure) try t.expect(wrapper.readonly and wrapper.pure and wrapper.nounwind);
        if (case == .load) try t.expect(wrapper.readonly and !wrapper.pure);
        if (case == .store) try t.expect(!wrapper.readonly and wrapper.nounwind);
        if (case == .indirect or case == .recursive) try t.expect(!wrapper.nounwind);
        _ = try opt.optimizeModuleWithOptions(a, &m, .{ .level = .dev });
        try ssa.validateModule(a, &m);
        const ops = m.functions.items[0].insts.items(.op);
        try t.expectEqual(case != .pure, std.mem.findScalar(Op, ops, .call) != null);
        try t.expect(std.mem.findScalar(Op, ops, .udiv) != null);
        try t.expect(std.mem.findScalar(Op, m.functions.items[1].insts.items(.op), .call) != null);
    }
}

test "private record groups loop reads and preserves an observed address" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |escape| {
        var b = try ssa.SsaBuilder.init(a, "row", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const body = try b.createBlock();
        const exit = try b.createBlock();
        const input = try b.param(0);
        const slot = try b.stackAlloc(192, 8);
        try b.store64(slot, input, 184);
        try b.store64(slot, input, 0);
        try b.jump(body);
        b.switchToBlock(body);
        const sum = try b.add(try b.load64(slot, 0), try b.load64(slot, 184));
        try b.branch(input, body, exit);
        b.switchToBlock(exit);
        try b.ret(if (escape) slot else sum);
        var f = try b.finish();
        defer f.deinit(a);
        try std.testing.expectEqual(!escape, try @import("../private_layout.zig").run(a, &f, a));
        for (f.insts.items(.op), 0..) |op, i| {
            const x = f.insts.get(i);
            if (op != .load64 and op != .store64) continue;
            const off = if (op == .load64) x.rhs else x.aux;
            if (off != 0) try std.testing.expectEqual(@as(u32, if (escape) 184 else 8), off);
        }
    }
}

test "sparse private rows become columns on the stack and heap" {
    const a = std.testing.allocator;
    const funcs = [_]ssa.Function{ .{ .name = "get", .heap = .allocate }, .{ .name = "put", .heap = .release }, .{ .name = "observe" } };
    // `outside` and `inside` have a part of the distance in the address, around the sum with the row and in the row.
    const Case = enum { sparse, outside, inside, past, escape, dense, overlap, observer, wrong_size, derived_free, narrow, wide };
    for ([_]bool{ false, true }) |heap| {
        for (std.enums.values(Case)) |case| {
            const large = case == .narrow or case == .wide;
            if (!heap and (case == .wrong_size or case == .derived_free or large)) continue;
            const transpose = case == .sparse or case == .outside or case == .inside or large;
            const moved: u32 = if (case == .outside or case == .inside or case == .past) 16 else 0;
            var b = try ssa.SsaBuilder.init(a, "table", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const body = try b.createBlock();
            const exit = try b.createBlock();
            const input = try b.param(0);
            const size = try b.constU64(if (large) 4096 else 512);
            const alignment = try b.constU64(8);
            const slot = if (heap) try b.call(0, .u64, &.{ size, alignment }) else try b.stackAlloc(512, 8);
            const value = if (large) try b.bitAnd(input, try b.constU64(255)) else input;
            try b.store64(slot, if (case == .wide) try b.constU64(256) else value, 88);
            try b.writeVar(0, 0, try b.constU64(0));
            try b.jump(body);
            b.switchToBlock(body);
            const index = try b.readVar(0, body);
            const distance = try b.mul(index, try b.constU64(32));
            const row = switch (case) {
                .outside, .past => try b.add(try b.add(slot, distance), try b.constU64(16)),
                .inside => try b.add(slot, try b.add(distance, try b.constU64(16))),
                else => try b.add(slot, distance),
            };
            try b.store64(row, value, 24 - moved);
            if (case == .past) try b.store64(row, value, 16);
            if (case == .overlap) try b.store64(row, input, 20);
            var sum = try b.load64(row, 24 - moved);
            if (case == .dense) {
                sum = try b.add(sum, try b.load64(row, 0));
                sum = try b.add(sum, try b.load64(row, 8));
            }
            const next = try b.add(index, try b.constU64(1));
            try b.writeVar(0, body, next);
            try b.branch(try b.cmp(.cmp_ult, next, try b.constU64(16)), body, exit);
            try b.sealBlock(body);
            b.switchToBlock(exit);
            if (case == .observer) _ = try b.call(2, .void, &.{row});
            if (heap) _ = try b.call(1, .void, &.{ if (case == .derived_free) row else slot, if (case == .wrong_size) alignment else size, alignment });
            try b.ret(if (case == .escape) row else sum);
            var f = try b.finish();
            defer f.deinit(a);
            f.attrs.cold = true;
            try std.testing.expect(!(if (heap) try @import("../private_layout.zig").heap(a, &f, a, &funcs) else try @import("../private_layout.zig").run(a, &f, a)));
            f.attrs.cold = false;
            if (heap) {
                const first_call = std.mem.findScalar(Op, f.insts.items(.op), .call).?;
                const report = try @import("../private_layout.zig").explain(a, &f, &funcs, @intCast(first_call));
                try std.testing.expectEqual(transpose, report.columns);
                if (large) try std.testing.expectEqual(@as(u32, if (case == .narrow) 1 else 8), report.cell_bytes);
                if (case == .sparse) try std.testing.expectEqual(1, report.reads.alone[3]);
                if (case == .dense) try std.testing.expectEqual(1, report.reads.together[0][3]);
                if (case == .observer) {
                    const pin = report.pin.?;
                    try std.testing.expect(pin.reason == .call);
                    try std.testing.expectEqual(2, f.insts.get(pin.instruction).aux);
                    try std.testing.expect(pin.remedy().len > 0);
                }
            }
            try std.testing.expectEqual(transpose, if (heap) try @import("../private_layout.zig").heap(a, &f, a, &funcs) else try @import("../private_layout.zig").run(a, &f, a));
            if (!transpose) continue;
            if (case == .narrow) {
                const ops = f.insts.items(.op);
                const store = std.mem.findScalar(Op, ops, .store8).?;
                try std.testing.expectEqual(2, f.insts.get(store).aux);
                try std.testing.expect(std.mem.findScalar(Op, ops, .load8) != null);
                try std.testing.expect(std.mem.findScalar(Op, ops, .store64) == null);
                continue;
            }
            const ops = f.insts.items(.op);
            const load = f.insts.get(std.mem.findScalar(Op, ops, .load64).?);
            const base = f.insts.get(load.lhs);
            const shift = f.insts.get(base.rhs);
            try std.testing.expectEqual(Op.lsr, shift.op);
            try std.testing.expectEqual(2, f.insts.get(shift.rhs).constVal());
            try std.testing.expectEqual(0, load.rhs);
            const first = std.mem.findScalar(Op, ops, .store64).?;
            try std.testing.expectEqual(16, f.insts.get(first).aux);
            const second = std.mem.findScalarPos(Op, ops, first + 1, .store64).?;
            try std.testing.expectEqual(0, f.insts.get(second).aux);
        }
    }
}

test "line order follows arguments across a jump and distinguishes disjoint stores" {
    const t = std.testing;
    const a = t.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var lines: ssa.SsaBuilder.Lines = .{};
    defer lines.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const next = try b.createBlock();
    const x = try b.param(0);
    const p = try b.stackAlloc(16, 8);
    const start = b.boundary();
    try b.store64(p, x, 0);
    try lines.mark(&b, start, 10);
    try b.store64(p, x, 8);
    try lines.mark(&b, lines.original.items.len, 11);
    const read = try b.load64(p, 0);
    try lines.mark(&b, lines.original.items.len, 12);
    try b.jump(next);
    b.switchToBlock(next);
    const call_start = b.boundary();
    const result = try b.call(1, .u64, &.{read});
    try lines.mark(&b, call_start, 13);
    try b.ret(result);
    _ = try m.addFunction(a, try b.finishLocated(&lines));
    const map = lines.dense.items;
    try t.expect(try @import("../effects.zig").whyOrdered(a, &m, 0, map, 9, 12) == .missing_line);
    try t.expect(try @import("../effects.zig").whyOrdered(a, &m, 0, map, 10, 11) == .independent);
    const unknown = try @import("../effects.zig").whyOrdered(a, &m, 0, map, 11, 13);
    defer a.free(unknown.ordered);
    try t.expectEqual(.call, unknown.ordered[0].reason);

    var leaf = try ssa.SsaBuilder.init(a, "twice", &.{.u64}, .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    const v = try leaf.param(0);
    try leaf.ret(try leaf.add(v, v));
    _ = try m.addFunction(a, try leaf.finish());
    try ssa.validateModule(a, &m);
    try t.expect(try @import("../effects.zig").whyOrdered(a, &m, 0, map, 11, 13) == .independent);
    const path = (try @import("../effects.zig").whyOrdered(a, &m, 0, map, 13, 10)).ordered;
    defer a.free(path);
    try t.expectEqual(2, path.len);
    try t.expectEqual(.overlap, path[0].reason);
    try t.expectEqual(.value, path[1].reason);
    try t.expectEqual(path[0].after, path[1].before);
}

test "ir.effects share a returned quotient but preserve the first possible trap" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |same| {
        var m: Module = .{};
        defer m.deinit(a);
        var caller = try ssa.SsaBuilder.init(a, "caller", &.{ .u64, .u64 }, .u64);
        defer caller.deinit();
        caller.switchToBlock(try caller.createBlock());
        const x = try caller.param(0);
        const y = try caller.param(1);
        _ = try caller.call(1, .u64, &.{ x, y });
        _ = try caller.call(1, .u64, &.{ x, if (same) y else x });
        try caller.ret(x);
        _ = try m.addFunction(a, try caller.finish());
        var leaf = try ssa.SsaBuilder.init(a, "quotient", &.{ .u64, .u64 }, .u64);
        defer leaf.deinit();
        leaf.attrs.inlining = .never;
        leaf.switchToBlock(try leaf.createBlock());
        const n = try leaf.param(0);
        try leaf.ret(try leaf.udiv(n, try leaf.param(1)));
        _ = try m.addFunction(a, try leaf.finish());
        try ssa.validateModule(a, &m);
        _ = try opt.optimizeModule(a, &m);
        try ssa.validateModule(a, &m);
        var count: u32 = 0;
        for (m.functions.items[0].insts.items(.op)) |op| {
            if (op == .call) count += 1;
        }
        try t.expectEqual(@as(u32, if (same) 1 else 2), count);
    }
}
