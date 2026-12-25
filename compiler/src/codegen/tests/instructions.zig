const fixture = @import("fixture.zig");
const std = @import("std");
const testing = std.testing;
const ssa = @import("../../ir/ssa/mod.zig");
const opt = @import("../../ir/opt.zig");
const aarch64 = @import("../aarch64.zig");
const jit = @import("../jit.zig");
const SsaBuilder = ssa.SsaBuilder;
const Module = ssa.Module;
const mem = std.mem;

test "SWAR byteEqMask64 and shrn4 preserve independent little-endian lanes" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    {
        var b = try SsaBuilder.init(a, "byte_eq", &.{ .u64, .u64 }, .u64);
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
        const id = try mod.addFunction(a, try b.finish());
        const f = &mod.functions.items[id];
        _ = try opt.optimizeFunc(a, f);
        const ops = f.insts.items(.op);
        for ([_]ssa.Op{ .stack_alloc, .store8, .load8, .select }) |op|
            try testing.expect(mem.findScalar(ssa.Op, ops, op) == null);
        try testing.expect(mem.findScalar(ssa.Op, ops, .sub) != null);
    }
    {
        var b = try SsaBuilder.init(a, "shrn4", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const words = [_]ssa.ValueId{ try b.param(0), try b.param(1) };
        const dst = try b.stackAlloc(8, 8);
        const mask = try b.constU64(255);
        const eight = try b.constU64(8);
        const four = try b.constU64(4);
        for (0..8) |k| {
            const word = words[k / 4];
            const shift = (k % 4) * 16;
            const lo = try b.bitAnd(mask, if (shift == 0) word else try b.lsr(word, try b.constU64(shift)));
            const high = try b.lsr(word, try b.constU64(shift + 8));
            const hi = try b.shl(if (shift == 48) high else try b.bitAnd(high, mask), eight);
            const pair = if (k % 2 == 0) try b.bitOr(lo, hi) else try b.bitOr(hi, lo);
            try b.store8(dst, try b.lsr(pair, four), @intCast(k));
        }
        try b.ret(try b.load64(dst, 0));
        const id = try mod.addFunction(a, try b.finish());
        const f = &mod.functions.items[id];
        _ = try opt.optimizeFunc(a, f);
        const ops = f.insts.items(.op);
        for ([_]ssa.Op{ .stack_alloc, .store8, .load8, .select }) |op|
            try testing.expect(mem.findScalar(ssa.Op, ops, op) == null);
        try testing.expectEqual(1, mem.countScalar(ssa.Op, ops, .shl));
    }
    try ssa.validateModule(a, &mod);
    var compiled = try aarch64.compileModule(a, &mod, .native, .native());
    defer compiled.deinit(a);
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(a, &compiled);
    defer arena.deinit();
    const edges = [_]u8{ 0, 1, 0x7f, 0x80, 0xfe, 0xff };
    for (0..edges.len) |rotation| {
        var input: [16]u8 align(8) = undefined;
        for (&input, 0..) |*byte, i| byte.* = edges[(rotation + i) % edges.len];
        var expected: [8]u8 = undefined;
        for (&expected, 0..) |*byte, i| byte.* = (input[2 * i] >> 4) | (input[2 * i + 1] << 4);
        try testing.expectEqual(
            @as(u64, @bitCast(expected)),
            try arena.call2(1, @bitCast(input[0..8].*), @bitCast(input[8..16].*)),
        );
        for (edges) |target| {
            for (&expected, 0..) |*byte, i| byte.* = if (input[i] == target) 255 else 0;
            try testing.expectEqual(
                @as(u64, @bitCast(expected)),
                try arena.call2(0, @bitCast(input[0..8].*), @as(u64, target) * 0x0101010101010101),
            );
        }
    }
}

const fusionEdges = [_]u64{ 0, 1, 0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, std.math.maxInt(u64) };

test "MAP_JIT native signed and unsigned compare branches and CBZ fall through on true" {
    const a = testing.allocator;
    const enc = aarch64.enc;
    for ([_]ssa.Op{ .cmp_lt, .cmp_ult, .cmp_ne }) |op| {
        var mod: Module = .{};
        defer mod.deinit(a);
        var b = try fixture.builder("branch_edges", &.{ .u64, .u64 });
        defer b.deinit();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        const x = try b.param(0);
        const y = try b.param(1);
        try b.branch(try b.cmp(op, x, if (op == .cmp_ne) try b.constU64(0) else y), yes, no);
        for ([_]ssa.BlockId{ yes, no }, [_]u64{ 17, 29 }) |block, result| {
            b.switchToBlock(block);
            try b.sealBlock(block);
            try b.ret(try b.constU64(result));
        }
        const id = try mod.addFunction(a, try b.finish());
        var compiled = try aarch64.compileModule(a, &mod, .native, .native());
        defer compiled.deinit(a);
        const words = compiled.words.items;
        var branches: usize = 0;
        for (words, 0..) |w, i| {
            try testing.expect(w & 0xfc00_0000 != 0x1400_0000);
            if (op == .cmp_ne) {
                try testing.expect(w & 0xff00_001f != 0xf100_001f);
                if (w & 0xff00_0000 != enc.cbz(0, 0)) continue;
            } else {
                if (w & 0xff00_001f != enc.bCond(if (op == .cmp_lt) .ge else .cs, 0)) continue;
                try testing.expect(i > 0 and words[i - 1] & 0xffe0_fc1f == enc.cmpReg(0, 0));
            }
            branches += 1;
        }
        try testing.expectEqual(@as(usize, 1), branches);
        try fixture.requireArmJit();
        var arena = try jit.JitArena.load(a, &compiled);
        defer arena.deinit();
        for (fusionEdges) |l| {
            for (fusionEdges) |r| {
                const take = if (op == .cmp_lt)
                    @as(i64, @bitCast(l)) < @as(i64, @bitCast(r))
                else if (op == .cmp_ult)
                    l < r
                else
                    l != 0;
                try testing.expectEqual(@as(u64, if (take) 17 else 29), try arena.call2(id, l, r));
            }
        }
    }
}

test "MAP_JIT native CMP feeds CSEL and CSETM directly and STR uses XZR" {
    const a = testing.allocator;
    const enc = aarch64.enc;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try fixture.builder("select_edges", &.{ .ptr, .u64, .u64 });
    defer b.deinit();
    const p = try b.param(0);
    const x = try b.param(1);
    const y = try b.param(2);
    const zero = try b.constU64(0);
    const ones = try b.constU64(std.math.maxInt(u64));
    try b.store64(p, zero, 0);
    try b.store64(p, try b.select(.u64, try b.cmp(.cmp_lt, x, y), x, y), 8);
    try b.ret(try b.select(.u64, try b.cmp(.cmp_ult, x, y), ones, zero));
    const id = try mod.addFunction(a, try b.finish());
    var compiled = try aarch64.compileModule(a, &mod, .native, .native());
    defer compiled.deinit(a);
    const words = compiled.words.items;
    var seen: u3 = 0;
    for (words, 0..) |w, i| {
        if (w & 0xffff_fc1f == enc.str64Imm(31, 0, 0)) seen |= 1;
        if (i == 0 or words[i - 1] & 0xffe0_fc1f != enc.cmpReg(0, 0)) continue;
        if (w & 0xffe0_fc00 == enc.csel(0, 0, 0, .lt)) seen |= 2;
        if (w & 0xffff_ffe0 == enc.csetm(0, .cc)) seen |= 4;
    }
    try testing.expectEqual(@as(u3, 7), seen);
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(a, &compiled);
    defer arena.deinit();
    for (fusionEdges) |l| {
        for (fusionEdges) |r| {
            var out = [_]u64{ 42, 42 };
            const mask = try arena.call3(id, @intFromPtr(&out), l, r);
            try testing.expectEqual(@as(u64, if (l < r) std.math.maxInt(u64) else 0), mask);
            try testing.expectEqual(@as(u64, 0), out[0]);
            try testing.expectEqual(if (@as(i64, @bitCast(l)) < @as(i64, @bitCast(r))) l else r, out[1]);
        }
    }
}

test "MAP_JIT native scaled register addresses a field of a stack table" {
    const a = testing.allocator;
    const enc = aarch64.enc;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try fixture.builder("table", &.{ .u64, .u64 });
    defer b.deinit();
    const read = try b.param(0);
    const write = try b.param(1);
    const base = try b.stackAlloc(64, 8);
    try b.store64(base, try b.constU64(41), 48);
    try b.store64(base, try b.constU64(42), 56);
    try b.store64(try b.gep(base, write, 8), try b.constU64(71), 48);
    try b.ret(try b.load64(try b.gep(base, read, 8), 48));
    const id = try mod.addFunction(a, try b.finish());
    var compiled = try aarch64.compileModule(a, &mod, .native, .native());
    defer compiled.deinit(a);
    var seen: u2 = 0;
    for (compiled.words.items) |w| {
        if (w & 0xffe0_fc00 == enc.ldrRegShift(0, 0, 0, true)) seen |= 1;
        if (w & 0xffe0_fc00 == enc.strRegShift(0, 0, 0, true)) seen |= 2;
    }
    try testing.expectEqual(@as(u2, 3), seen);
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(a, &compiled);
    defer arena.deinit();
    for (0..2) |r| {
        for (0..2) |w| {
            try testing.expectEqual(@as(u64, if (r == w) 71 else 41 + r), try arena.call2(id, r, w));
        }
    }
}

test "MAP_JIT native scaled register and unaligned immediate addressing exchange words" {
    const a = testing.allocator;
    const enc = aarch64.enc;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try fixture.builder("exchange", &.{ .ptr, .u64 });
    defer b.deinit();
    const base = try b.param(0);
    const index = try b.param(1);
    const old = try b.load64(try b.gep(base, index, 8), 0);
    const replacement = try b.load64(base, 3);
    try b.store64(try b.gep(base, index, 8), replacement, 0);
    try b.store64(base, old, 3);
    try b.ret(old);
    const id = try mod.addFunction(a, try b.finish());
    var compiled = try aarch64.compileModule(a, &mod, .native, .native());
    defer compiled.deinit(a);
    var seen: u4 = 0;
    for (compiled.words.items) |w| {
        if (w & 0xffe0_fc00 == enc.ldrRegShift(0, 0, 0, true)) seen |= 1;
        if (w & 0xffe0_fc00 == enc.strRegShift(0, 0, 0, true)) seen |= 2;
        if (w & 0xffff_fc00 == enc.ldur(0, 0, 3)) seen |= 4;
        if (w & 0xffff_fc00 == enc.stur(0, 0, 3)) seen |= 8;
    }
    try testing.expectEqual(@as(u4, 15), seen);
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(a, &compiled);
    defer arena.deinit();
    for (2..6) |i| {
        var bytes: [48]u8 align(8) = undefined;
        for (&bytes, 0..) |*v, j| v.* = @intCast(j);
        var expected = bytes;
        const offset = i * 8;
        @memcpy(expected[3..11], bytes[offset..][0..8]);
        @memcpy(expected[offset..][0..8], bytes[3..11]);
        try testing.expectEqual(
            mem.readInt(u64, bytes[offset..][0..8], .little),
            try arena.call2(id, @intFromPtr(&bytes), i),
        );
        try testing.expectEqualSlices(u8, &expected, &bytes);
    }
}

test "MAP_JIT native a word far inside an object is read and written" {
    const a = testing.allocator;
    // The last one of four million words, which `vec.last()` reads. An instruction adds at most 24 bits.
    const far = 32_000_000 - 8;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try fixture.builder("exchange", &.{ .ptr, .u64 });
    defer b.deinit();
    const old = try b.load64(try b.param(0), far);
    try b.store64(try b.param(0), try b.param(1), far);
    try b.store8(try b.param(0), try b.param(1), far - 1);
    try b.ret(old);
    const id = try mod.addFunction(a, try b.finish());
    var compiled = try aarch64.compileModule(a, &mod, .native, .native());
    defer compiled.deinit(a);
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(a, &compiled);
    defer arena.deinit();
    const words = try std.heap.page_allocator.alloc(u64, far / 8 + 1);
    defer std.heap.page_allocator.free(words);
    words[words.len - 2] = 0;
    words[words.len - 1] = 7;
    try testing.expectEqual(7, try arena.call2(id, @intFromPtr(words.ptr), 9));
    try testing.expectEqual(9, words[words.len - 1]);
    try testing.expectEqual(9 << 56, words[words.len - 2]);
}

test "MAP_JIT native a sum is the address of the one access that reads it, scaled when the scale is its width" {
    const a = testing.allocator;
    const enc = aarch64.enc;
    const Case = struct { shift: u6, width: u8, folds: bool = true, offset: u32 = 0 };
    for ([_]Case{
        .{ .shift = 0, .width = 1 },
        .{ .shift = 0, .width = 8 },
        .{ .shift = 1, .width = 2 },
        .{ .shift = 2, .width = 4 },
        .{ .shift = 3, .width = 8 },
        // No access has such a scale, and none has an offset besides.
        .{ .shift = 2, .width = 8, .folds = false },
        .{ .shift = 0, .width = 1, .folds = false, .offset = 1 },
    }) |case| {
        errdefer std.debug.print("{d} bytes by {d}\n", .{ case.width, case.shift });
        var mod: Module = .{};
        defer mod.deinit(a);
        var b = try fixture.builder("exchange", &.{ .ptr, .u64 });
        defer b.deinit();
        const base = try b.param(0);
        const index = try b.param(1);
        const from = try b.add(base, if (case.shift == 0) index else try b.shl(index, try b.constU64(case.shift)));
        const old = switch (case.width) {
            1 => try b.load8(from, case.offset),
            2 => try b.load16(from, case.offset),
            4 => try b.load32(from, case.offset),
            else => try b.load64(from, case.offset),
        };
        const next = try b.add(old, index);
        const to = try b.add(base, if (case.shift == 0) index else try b.shl(index, try b.constU64(case.shift)));
        switch (case.width) {
            1 => try b.store8(to, next, case.offset),
            2 => try b.store16(to, next, case.offset),
            4 => try b.store32(to, next, case.offset),
            else => try b.store64(to, next, case.offset),
        }
        try b.ret(old);
        const id = try mod.addFunction(a, try b.finish());
        var compiled = try aarch64.compileModule(a, &mod, .native, .native());
        defer compiled.deinit(a);
        var sums: usize = 0;
        // Sums of two registers, one of them perhaps shifted. The one of the value stays.
        for (compiled.words.items) |w| sums += @intFromBool(w & 0xff20_0000 == enc.addReg(0, 0, 0));
        try testing.expectEqual(@as(usize, if (case.folds) 1 else 3), sums);
        try fixture.requireArmJit();
        var arena = try jit.JitArena.load(a, &compiled);
        defer arena.deinit();
        for (0..4) |k| {
            var bytes: [48]u8 align(8) = undefined;
            for (&bytes, 0..) |*v, j| v.* = @intCast(0xf0 - j);
            var expected = bytes;
            const place = expected[(k << case.shift) + case.offset ..][0..case.width];
            const before = mem.readVarInt(u64, place, .little);
            const after = mem.toBytes(before +% k);
            @memcpy(place, after[0..case.width]);
            try testing.expectEqual(before, try arena.call2(id, @intFromPtr(&bytes), k));
            try testing.expectEqualSlices(u8, &expected, &bytes);
        }
    }
}

test "backend NEON byte intrinsics match scalar lanes, wrapping reductions and narrowing" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    const operations = [_]ssa.Neon{
        .rev16,
        .pmax,
        .load,
        .splat,
        .eq,
        .and_,
        .or_,
        .xor,
        .tbl,
        .max,
        .min,
        .sum,
        .shrn,
    };
    inline for (operations) |op| {
        var b = try fixture.builder(@tagName(op), &.{ .ptr, .ptr, .ptr, .u64 });
        defer b.deinit();
        const x = try b.param(0);
        const y = try b.param(1);
        const out = try b.param(2);
        const byte = try b.param(3);
        const rhs = switch (op) {
            .eq, .and_, .or_, .xor, .tbl, .pmax => y,
            .shrn => try b.constU64(4),
            else => ssa.NONE,
        };
        const dest = switch (op) {
            .max, .min, .sum, .shrn => ssa.NONE,
            else => out,
        };
        const value = try b.neon(op, if (op == .splat) byte else x, rhs, dest);
        try b.ret(if (dest == ssa.NONE) value else try b.constU64(0));
        _ = try mod.addFunction(a, try b.finish());
    }
    var arena = try fixture.load(&mod);
    defer arena.deinit();
    const Fn = *const fn ([*]const u8, [*]const u8, [*]u8, u64) callconv(.c) u64;
    var storage: [17]u8 = undefined;
    const x = storage[1..];
    const y = [_]u8{ 0, 15, 16, 255, 128, 1, 2, 7, 4, 9, 5, 6, 13, 12, 11, 10 };
    inline for (operations, 0..) |op, id| {
        const run = try arena.getFn(Fn, id);
        for (0..256) |seed| {
            const byte: u8 = @intCast(seed);
            for (x, 0..) |*lane, i| lane.* = byte +% @as(u8, @intCast(i * 13));
            var out: [16]u8 = undefined;
            const actual = run(x, &y, &out, seed | 0x100);
            switch (op) {
                .max => try testing.expectEqual(@as(u64, mem.max(u8, x)), actual),
                .min => try testing.expectEqual(@as(u64, mem.min(u8, x)), actual),
                .sum => {
                    var sum: u8 = 0;
                    for (x) |v| sum +%= v;
                    try testing.expectEqual(@as(u64, sum), actual);
                },
                .shrn => {
                    var expected: [8]u8 = undefined;
                    for (&expected, 0..) |*lane, i| lane.* = (x[i * 2] >> 4) | (x[i * 2 + 1] << 4);
                    try testing.expectEqual(mem.readInt(u64, &expected, .little), actual);
                },
                else => for (x, y, out, 0..) |l, r, got, lane| {
                    const want: u8 = switch (op) {
                        .load => l,
                        .splat => byte,
                        .eq => if (l == r) 255 else 0,
                        .and_ => l & r,
                        .or_ => l | r,
                        .xor => l ^ r,
                        .tbl => if (r < 16) x[r] else 0,
                        .rev16 => x[lane ^ 1],
                        .pmax => blk: {
                            const src = if (lane < 8) x else &y;
                            const pair = (lane % 8) * 2;
                            break :blk @max(src[pair], src[pair + 1]);
                        },
                        else => unreachable,
                    };
                    try testing.expectEqual(want, got);
                },
            }
        }
    }
}

test "backend NEON packedpair scan returns the first matching 64-byte group" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try fixture.builder("packedpair", &.{ .ptr, .u64 });
    defer b.deinit();
    const body = try b.createBlock();
    const advance = try b.createBlock();
    const hit = try b.createBlock();
    const miss = try b.createBlock();
    const base = try b.param(0);
    const len = try b.param(1);
    const none = ssa.NONE;
    const first = try b.neon(.splat, try b.constU64('x'), none, try b.stackAlloc(16, 16));
    const second = try b.neon(.splat, try b.constU64('y'), none, try b.stackAlloc(16, 16));
    var slots: [23]ssa.ValueId = undefined;
    for (&slots) |*slot| slot.* = try b.stackAlloc(16, 16);
    try b.writeVar(0, 0, try b.constU64(0));
    try b.jump(body);
    b.switchToBlock(body);
    const offset = try b.readVar(0, body);
    const ptr = try b.gep(base, offset, 1);
    var any: ssa.ValueId = none;
    for (0..4) |i| {
        const s = slots[i * 5 ..][0..5];
        const left = try b.neon(.load, try b.gep(ptr, try b.constU64(i * 16), 1), none, s[0]);
        const right = try b.neon(.load, try b.gep(ptr, try b.constU64(i * 16 + 1), 1), none, s[1]);
        const l = try b.neon(.eq, left, first, s[2]);
        const r = try b.neon(.eq, right, second, s[3]);
        const pair = try b.neon(.and_, l, r, s[4]);
        any = if (i == 0) pair else try b.neon(.or_, any, pair, slots[19 + i]);
    }
    const found = try b.neon(.max, any, none, none);
    try b.branch(try b.cmp(.cmp_ne, found, try b.constU64(0)), hit, advance);
    b.switchToBlock(advance);
    try b.sealBlock(advance);
    const next = try b.add(offset, try b.constU64(64));
    try b.writeVar(0, advance, next);
    try b.branch(try b.cmp(.cmp_ult, next, len), body, miss);
    try b.sealBlock(body);
    b.switchToBlock(hit);
    try b.sealBlock(hit);
    try b.ret(offset);
    b.switchToBlock(miss);
    try b.sealBlock(miss);
    try b.ret(len);
    _ = try mod.addFunction(a, try b.finish());
    var arena = try fixture.load(&mod);
    defer arena.deinit();
    const scan = try arena.getFn(*const fn ([*]const u8, usize) callconv(.c) usize, 0);
    // The second load needs one readable byte after the final candidate.
    const len_bytes = 256 * 1024;
    const buf = try a.alloc(u8, len_bytes + 1);
    defer a.free(buf);
    @memset(buf, 'a');
    for (0..128) |i| {
        buf[i] = 'x';
        try testing.expectEqual(@as(usize, 128), scan(buf.ptr, 128));
        buf[i + 1] = 'y';
        try testing.expectEqual(i / 64 * 64, scan(buf.ptr, 128));
        @memset(buf[i..][0..2], 'a');
    }
    const rounds = 512;
    const start = std.Io.Clock.awake.now(testing.io);
    for (0..rounds) |_| try testing.expectEqual(@as(usize, len_bytes), scan(buf.ptr, len_bytes));
    const ns = start.durationTo(std.Io.Clock.awake.now(testing.io)).nanoseconds;
    const rate = @as(f64, @floatFromInt(len_bytes * rounds)) / @as(f64, @floatFromInt(ns));
    std.debug.print("NEON packedpair, 256 KiB miss: {d:.2} GB/s\n", .{rate});
}
