//! Optimised loops against the unoptimised ones, evaluated and as machine code.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const autovec = @import("../ir/opt/autovec.zig");

test "autovec four-way reductions, ordered overlapping map and every tail" {
    const a = std.testing.allocator;
    const Case = enum { fp, sum, product, union_bits, intersection, parity, dot, mac, quotient, min, max, map, map16, overlap16, map32, bytes, inplace, overlap, stride, index, multiply, independent, scan, scan_after, saxpy, fill };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("autovec case {s}\n", .{@tagName(case)});
        const byte = case == .bytes or case == .inplace or case == .overlap or case == .stride or case == .index or case == .multiply;
        const lengths: usize = if (byte) 49 else 32;
        const independent = case == .independent or case == .map16 or case == .map32 or (byte and case != .overlap and case != .inplace);
        const writes = byte or case == .overlap16 or independent or case == .map or case == .fill or case == .saxpy;
        var b = try ssa.SsaBuilder.init(a, "kernel", &.{ .ptr, .ptr, .u64 }, if (case == .fp) .f64 else .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const src = try b.param(0);
        const dst = try b.param(1);
        const n = try b.param(2);
        const one = try b.constU64(1);
        const factor = if (case == .saxpy) try b.constTyped(.f64, @bitCast(@as(f64, 1.25))) else ssa.NONE;
        try b.writeVar(0, entry, try b.constU64(0));
        if (!writes) try b.writeVar(1, entry, try b.constTyped(if (case == .fp) .f64 else .u64, 71));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = if (!writes) try b.readVar(1, head) else ssa.NONE;
        try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
        b.switchToBlock(body);
        const item = if (case == .fill or case == .mac or case == .quotient)
            ssa.NONE
        else if (byte)
            try b.load8(try b.gep(src, i, if (case == .stride) 2 else 1), 0)
        else if (case == .map16 or case == .overlap16)
            try b.load16(try b.gep(src, i, 2), 0)
        else if (case == .map32)
            try b.load32(try b.gep(src, i, 4), 0)
        else
            try b.load64(try b.gep(src, i, 8), 0);
        if (byte) {
            const target = try b.gep(if (case == .inplace) src else dst, i, 1);
            const value = if (case == .multiply) try b.mul(item, item) else if (case == .index) i else blk: {
                const sum = try b.add(item, try b.constU64(0x1ef));
                const masked = try b.bitXor(sum, n);
                break :blk try b.bitOr(try b.sub(n, masked), try b.constU64(0x120));
            };
            try b.store8(target, value, 0);
        } else if (case == .map16 or case == .overlap16) {
            const bias = try b.constU64(0x1abcd);
            try b.store16(try b.gep(dst, i, 2), try b.sub(n, try b.add(bias, try b.mul(item, item))), 0);
        } else if (case == .map32) {
            try b.store32(try b.gep(dst, i, 4), try b.sub(n, try b.add(one, try b.mul(item, item))), 0);
        } else if (writes) {
            const target = try b.gep(dst, i, 8);
            const value = if (case == .fill) one else if (case == .saxpy)
                try b.fadd(try b.fmul(factor, try b.reinterpret(item, .f64)), try b.reinterpret(try b.load64(target, 0), .f64))
            else
                try b.sub(n, try b.add(item, one));
            try b.store64(target, value, 0);
        } else {
            const next = switch (case) {
                .fp => try b.fadd(acc, try b.reinterpret(item, .f64)),
                .sum, .scan, .scan_after => try b.add(acc, item),
                .product => try b.mul(acc, item),
                .union_bits => try b.bitOr(item, acc),
                .intersection => try b.bitAnd(acc, item),
                .parity => try b.bitXor(item, acc),
                .mac => try b.add(acc, try b.mul(try b.bitAnd(i, try b.constU64(65535)), try b.bitXor(i, try b.constU64(123)))),
                .quotient => try b.add(acc, try b.udiv(i, try b.constU64(10))),
                .dot => try b.add(acc, try b.mul(item, try b.load64(try b.gep(dst, i, 8), 0))),
                .min => try b.select(.u64, try b.cmp(.cmp_ult, item, acc), item, acc),
                .max => try b.select(.u64, try b.cmp(.cmp_ult, item, acc), acc, item),
                .map, .map16, .overlap16, .map32, .bytes, .inplace, .overlap, .stride, .index, .multiply, .independent, .saxpy, .fill => unreachable,
            };
            if (case == .scan or case == .scan_after) try b.store64(try b.gep(dst, i, 8), if (case == .scan) acc else next, 0);
            try b.writeVar(1, body, next);
        }
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(head);
        b.switchToBlock(done);
        try b.ret(if (writes) i else acc);
        var f = try b.finish();
        defer f.deinit(a);
        var original = try @import("../ir/verify_packet.zig").cloneFunction(a, &f);
        defer original.deinit(a);
        if (independent) f.param_noalias_mask = 2;
        if (case == .quotient) {
            try std.testing.expect(try autovec.unroll(a, &f, a));
            try std.testing.expectEqual(1, f.blocks.items.len);
            try @import("../ir/opt/validate.zig").validateFunc(a, &f, null);
            var data: [64]u64 = @splat(0);
            for (0..51) |len| try std.testing.expectEqual(try autovec.executeLoop(&original, len, 32, &data), try autovec.executeLoop(&f, len, 32, &data));
            continue;
        }
        _ = try @import("../ir/opt/driver.zig").optimizeFunc(a, &f);
        if (independent) try std.testing.expectEqual(2, f.param_noalias_mask);
        try std.testing.expectEqual(7, f.blocks.items.len);
        try std.testing.expect(!try autovec.unroll(a, &f, a));
        try @import("../ir/opt/validate.zig").validateFunc(a, &f, null);
        const header = f.blocks.items[1];
        const vector = if (byte) case == .bytes or case == .inplace else independent or case == .sum or case == .product or case == .union_bits or case == .intersection or case == .parity or case == .dot or case == .fill;
        try std.testing.expectEqual(vector, std.mem.findScalar(ssa.Op, f.insts.items(.op), .vector) != null);
        const builtin = @import("builtin");
        if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin() and (vector or byte or case == .mac)) {
            var module = ssa.Module{};
            defer module.deinit(a);
            _ = try module.addFunction(a, try @import("../ir/verify_packet.zig").cloneFunction(a, &f));
            var image = try @import("../codegen/aarch64.zig").compileModule(a, &module, .native, .native());
            defer image.deinit(a);
            for (0..lengths) |len| {
                var data: [64]u64 = undefined;
                for (&data, 0..) |*v, j| v.* = 0xfedcba9876543210 *% j | 1;
                var reference = data;
                const expected = try autovec.executeLoop(&original, len, 32, &reference);
                const size = @sizeOf(@TypeOf(data));
                var storage: [size + 2]u8 align(16) = @splat(0x55);
                const input = storage[@intFromBool(byte)..][0..size];
                @memcpy(input, std.mem.asBytes(&data));
                const actual = try @import("../codegen/tier0_aarch64.zig").runJitRaw(image.words.items, @intFromPtr(input), @intFromPtr(input) + size / 2, len);
                try std.testing.expectEqual(expected, actual);
                try std.testing.expectEqualSlices(u8, std.mem.asBytes(&reference), input);
                if (byte) try std.testing.expect(storage[0] == 0x55 and storage[size + 1] == 0x55);
            }
        }
        const expected: usize = if (writes or vector) 1 else if (case == .scan or case == .scan_after or case == .fp or case == .mac) 2 else 5;
        try std.testing.expectEqual(expected, std.mem.countScalar(ssa.Op, f.insts.items(.op)[header.inst_start..header.inst_end], .phi));
        for ([_]usize{ 1, 32 }) |offset| {
            if (independent and offset < 32) continue;
            for (0..lengths) |len| {
                var x: [64]u64 = undefined;
                for (&x, 0..) |*v, j| v.* = if (j % 5 == 1) ~@as(u64, j) else (3 * j + 17) % 41;
                if (case == .fp or case == .saxpy) {
                    const pattern = [_]f64{ 1e20, 1, -1e20, 3 };
                    for (&x, 0..) |*v, j| v.* = @bitCast(pattern[j % 4]);
                }
                var y = x;
                try std.testing.expectEqual(try autovec.executeLoop(&original, len, offset, &x), try autovec.executeLoop(&f, len, offset, &y));
                try std.testing.expectEqualSlices(u64, &x, &y);
            }
        }
    }
}

test "periodic reductions preserve tails, overflow and non-coprime strides" {
    const a = std.testing.allocator;
    const builtin = @import("builtin");
    for ([_]u64{ 1, 6, 17 }) |stride| {
        var b = try ssa.SsaBuilder.init(a, "cyclic", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const ptr = try b.stackAlloc(64, 8);
        var table: [8]u64 = undefined;
        for (&table, 0..) |*v, j| {
            v.* = 0xdeadbeeffffffff1 *% (j + 1);
            try b.store64(ptr, try b.constU64(v.*), @intCast(8 * j));
        }
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(17));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const k = try b.bitAnd(try b.mul(i, try b.constU64(stride)), try b.constU64(7));
        const x = try b.load64(try b.gep(ptr, k, 8), 0);
        try b.writeVar(1, body, try b.add(acc, if (stride == 1) try b.mul(x, x) else x));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        var module = ssa.Module{};
        defer module.deinit(a);
        _ = try module.addFunction(a, try b.finish());
        const f = &module.functions.items[0];
        try std.testing.expect(try @import("../ir/opt/periodic.zig").run(a, f, a));
        try @import("../ir/opt/validate.zig").validateFunc(a, f, null);
        if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
            var image = try @import("../codegen/aarch64.zig").compileModule(a, &module, .native, .native());
            defer image.deinit(a);
            var expected: u64 = 17;
            for (0..35) |count| {
                const got = try @import("../codegen/tier0_aarch64.zig").runJitRaw(image.words.items, count, 0, 0);
                try std.testing.expectEqual(expected, got);
                const value = table[(count * stride) & 7];
                expected +%= if (stride == 1) value *% value else value;
            }
        }
    }
}
