const std = @import("std");
const ssa = @import("../../../ir/ssa/mod.zig");
const Module = ssa.Module;
const aarch64 = @import("../../aarch64.zig");
const compileModule = aarch64.compileModule;
const enc = aarch64.enc;
const SP = aarch64.SP;
const ph = @import("../peephole.zig");
const proof = @import("../peephole_check.zig");
const checks = @import("peephole_check.zig");
const jit = @import("../../tier0_aarch64.zig");
const builtin = @import("builtin");

const optimized = checks.optimized;
const refused = checks.refused;
const returned = checks.returned;
const heap = std.heap;
const testing = std.testing;

fn expectStream(before: []const u32, after: []const u32) !void {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const made = try optimized(arena.allocator(), before, .{});
    try testing.expectEqualSlices(u32, after, made.words);
    try proof.prove(testing.allocator, made.in);
}

test "a carry that only a branch reads is the condition of the branch" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    for ([_]bool{ false, true }) |sum| {
        for ([_]bool{ false, true }) |once| {
            for ([_]bool{ false, true }) |nonzero| {
                const skip = if (nonzero) enc.cbnz(9, 3) else enc.cbz(9, 3);
                const old = [_]u32{
                    if (sum) enc.addsReg(1, 1, 2) else enc.addsImm(1, 1, 7, false),
                    enc.adcReg(9, 31, 31),
                    skip,
                    enc.addImm(1, 1, 1, false),
                    if (once) enc.NOP else enc.addReg(1, 1, 9),
                    enc.movReg(0, 1),
                    enc.RET,
                };
                const made = try optimized(arena.allocator(), &old, .{ .last_use = &.{1} });
                try testing.expectEqual(old.len - 1, made.words.len);
                try testing.expectEqual(enc.bCond(if (nonzero) .cs else .cc, 3), made.words[1]);
                // Another reader makes the claim about the last use false, and the check sees it.
                if (!once) {
                    try testing.expect(try refused(made.in));
                    continue;
                }
                try proof.prove(testing.allocator, made.in);
                made.words[1] ^= 1;
                try testing.expect(try refused(made.in));
            }
        }
    }
}

test "a branch over a jump tests the opposite condition once" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    for ([_]u32{ enc.cbz(1, 2), enc.cbnz(1, 2), enc.bCond(.lt, 2), enc.bCond(.ge, 2) }) |cond| {
        const old = [_]u32{ enc.cmpImm(1, 3), cond, enc.b(3), enc.movReg(0, 2), enc.RET, enc.movReg(0, 3), enc.RET };
        const made = try optimized(arena.allocator(), &old, .{});
        try testing.expectEqual(old.len - 1, made.words.len);
        try proof.prove(testing.allocator, made.in);
        made.words[1] ^= if (cond >> 24 == 0x54) @as(u32, 1) else 1 << 24;
        try testing.expect(try refused(made.in));
    }
}

test "a bit branch over a jump keeps its bit and branches the other way" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const mask = enc.encodeLogicalImm64(@as(u64, 1) << 31).?;
    const old = [_]u32{
        enc.andImm(9, 1, mask), enc.cbnz(9, 2),   enc.b(3), enc.movReg(0, 2),
        enc.RET,                enc.movReg(0, 3), enc.RET,
    };
    const made = try optimized(arena.allocator(), &old, .{ .last_use = &.{0} });
    try testing.expectEqual(old.len - 2, made.words.len);
    try testing.expectEqual(@as(u32, 0x3600_0000 | 31 << 19 | 3 << 5 | 1), made.words[0]);
    try proof.prove(testing.allocator, made.in);
    made.words[0] ^= 1 << 24;
    try testing.expect(try refused(made.in));
}

test "a branch over a jump relocates a loop back edge" {
    try expectStream(
        &.{ enc.movReg(0, 2), enc.cbz(1, 2), enc.b(-2), enc.RET },
        &.{ enc.movReg(0, 2), enc.cbnz(1, -1), enc.RET },
    );
}

test "a bit branch over a jump must reach the destination" {
    const a = testing.allocator;
    const words = try a.alloc(u32, 8194);
    defer a.free(words);
    @memset(words, enc.RET);
    words[0] = 0x3600_0000 | 2 << 5 | 1;
    words[1] = enc.b(8192);
    try testing.expectEqual(words.len, try ph.optimize(a, words, .strict, .{}));
    words[1] = enc.b(8191);
    try testing.expectEqual(words.len - 1, try ph.optimize(a, words, .strict, .{}));
    try testing.expectEqual(@as(u32, 0x3700_0000 | 8191 << 5 | 1), words[0]);
}

test "a branch over a jump keeps a second entry to that jump" {
    const old = [_]u32{ enc.cbz(2, 2), enc.cbnz(1, 2), enc.b(3), enc.movReg(0, 2), enc.RET, enc.movReg(0, 3), enc.RET };
    var words = old;
    const n = try ph.optimize(testing.allocator, &words, .strict, .{});
    try testing.expectEqualSlices(u32, &old, words[0..n]);
}

test "a bit that only a branch reads is asked by the branch" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    for ([_]u6{ 0, 5, 31, 32, 63 }) |k| {
        for ([_]bool{ false, true }) |nonzero| {
            for ([_]u5{ 9, 1 }) |t| {
                for ([_]bool{ false, true }) |once| {
                    const mask = enc.encodeLogicalImm64(@as(u64, 1) << k).?;
                    const old = [_]u32{
                        enc.andImm(t, 1, mask),
                        if (nonzero) enc.cbnz(t, 3) else enc.cbz(t, 3),
                        enc.addImm(2, 2, 1, false),
                        if (once) enc.addImm(2, 2, 4, false) else enc.addReg(2, 2, t),
                        enc.movReg(0, 2),
                        enc.RET,
                    };
                    const made = try optimized(arena.allocator(), &old, .{ .last_use = &.{0} });
                    try testing.expectEqual(old.len - 1, made.words.len);
                    // From the manual: b5 0110110 b40 imm14 Rt, and the next bit says which way.
                    const want = @as(u32, k >> 5) << 31 |
                        0x3600_0000 |
                        @as(u32, @intFromBool(nonzero)) << 24 |
                        @as(u32, k & 31) << 19 |
                        3 << 5 |
                        1;
                    try testing.expectEqual(want, made.words[0]);
                    if (!once) {
                        try testing.expect(try refused(made.in));
                        continue;
                    }
                    try proof.prove(testing.allocator, made.in);
                    for (0..32) |bit| {
                        made.words[0] = want ^ @as(u32, 1) << @intCast(bit);
                        try testing.expect(try refused(made.in));
                    }
                }
            }
        }
    }
    // A target that is too far for the field, and a mask of two bits.
    var far: [8300]u32 = @splat(enc.NOP);
    far[0] = enc.andImm(9, 1, enc.encodeLogicalImm64(4).?);
    far[1] = enc.cbz(9, 8200);
    far[8299] = enc.RET;
    try testing.expectEqual(far.len, try ph.optimize(testing.allocator, &far, .strict, .{ .last_use = &.{0} }));
    var two = [_]u32{ enc.andImm(9, 1, enc.encodeLogicalImm64(6).?), enc.cbz(9, 2), enc.movReg(0, 2), enc.RET };
    try testing.expectEqual(two.len, try ph.optimize(testing.allocator, &two, .strict, .{ .last_use = &.{0} }));
}

test "a sum with nothing is compared with what it was made of" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    for (0..2) |k| {
        const old = [_]u32{ enc.movz(16, 0, 0), enc.addReg(9, 16, 2), enc.cmpReg(9, 2), enc.cset(0, .cc), enc.RET };
        const made = try optimized(arena.allocator(), &old, .{});
        try testing.expectEqualSlices(
            u32,
            &.{ enc.movz(16, 0, 0), enc.addsReg(9, 16, 2), enc.cset(0, .cs), enc.RET },
            made.words,
        );
        try proof.prove(testing.allocator, made.in);
        made.words[2] = enc.cset(0, if (k == 0) .cc else .eq);
        try testing.expect(try refused(made.in));
    }
}

test "a sum is compared with its last constant, after another one was added" {
    // What the check says of a word below a constant, for all bytes.
    for (0..256) |x| {
        for (1..256) |k| {
            const rest = @as(u8, @intCast(x)) -% @as(u8, @intCast(k));
            try testing.expectEqual(x < k, @addWithOverflow(rest, @as(u8, @intCast(k)))[1] == 1);
        }
    }
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    for ([_]u12{ 2, 8, 300 }) |first| {
        for (0..4) |fault| {
            const old = [_]u32{
                enc.addImm(9, 11, first, false), enc.addImm(10, 9, 8, false), enc.cmpImm(10, 8),
                enc.csel(0, 3, 10, .cc),         enc.RET,
            };
            const made = try optimized(arena.allocator(), &old, .{});
            try testing.expectEqualSlices(
                u32,
                &.{ old[0], enc.addsImm(10, 9, 8, false), enc.csel(0, 3, 10, .cs), enc.RET },
                made.words,
            );
            try proof.prove(testing.allocator, made.in);
            // The other way around, another condition, and the carry of another sum with the same result.
            switch (fault) {
                0 => made.words[2] = enc.csel(0, 3, 10, .cc),
                1 => made.words[2] = enc.csel(0, 3, 10, .eq),
                2 => made.words[1] = enc.addsImm(10, 11, first + 8, false),
                3 => made.words[1] = enc.addsImm(10, 9, 9, false),
                else => unreachable,
            }
            try testing.expect(try refused(made.in));
        }
    }
}

test "a sum is compared with a part that is a sum itself" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    for (0..2) |k| {
        const old = [_]u32{
            enc.addImm(2, 11, 5, false), enc.movz(16, 255, 0), enc.addReg(9, 16, 2),
            enc.cmpReg(9, 2),            enc.cset(0, .cc),     enc.RET,
        };
        const made = try optimized(arena.allocator(), &old, .{});
        try testing.expectEqualSlices(
            u32,
            &.{ old[0], old[1], enc.addsReg(9, 16, 2), enc.cset(0, .cs), enc.RET },
            made.words,
        );
        try proof.prove(testing.allocator, made.in);
        // Asked of another sum, or the other way around, it is wrong.
        if (k == 0) made.words[3] = enc.cset(0, .cc) else made.words[2] = enc.addsReg(9, 16, 11);
        try testing.expect(try refused(made.in));
    }
}

test "a sum with two constants is compared with the last" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    for (0..3) |k| {
        const old = [_]u32{
            enc.addImm(2, 11, 5, false), enc.addImm(9, 2, 8, false), enc.cmpImm(9, 8),
            enc.cset(0, .cc),            enc.RET,
        };
        const made = try optimized(arena.allocator(), &old, .{});
        try testing.expectEqualSlices(
            u32,
            &.{ old[0], enc.addsImm(9, 2, 8, false), enc.cset(0, .cs), enc.RET },
            made.words,
        );
        try proof.prove(testing.allocator, made.in);
        // Asked the other way around, of the first sum, or of both constants at once, it is wrong.
        switch (k) {
            0 => made.words[2] = enc.cset(0, .cc),
            1 => made.words[1] = enc.addsImm(9, 11, 8, false),
            else => made.words[1] = enc.addsImm(9, 11, 13, false),
        }
        try testing.expect(try refused(made.in));
    }
}

test "peephole integer, shift and explicitly contracted FP words" {
    const cases = [_]struct { name: []const u8, first: u32, second: u32, fused: u32 }{
        .{ .name = "multiply add", .first = enc.mulReg(0, 1, 2), .second = enc.addReg(0, 3, 0), .fused = 0x9b02_0c20 },
        .{
            .name = "multiply subtract",
            .first = enc.mulReg(0, 1, 2),
            .second = enc.subReg(0, 3, 0),
            .fused = 0x9b02_8c20,
        },
        .{ .name = "shift add", .first = enc.lslImm(0, 2, 5), .second = enc.addReg(0, 1, 0), .fused = 0x8b02_1420 },
        .{
            .name = "shift subtract",
            .first = enc.lslImm(0, 2, 63),
            .second = enc.subReg(0, 1, 0),
            .fused = 0xcb02_fc20,
        },
    };
    // The words are from LLVM's assembler. One of another width, or with the narrow value read again, stays.
    const byte, const half, const word = .{
        enc.sbfx(0, 9, .{ .first = 0, .last = 7 }),
        enc.sbfx(0, 9, .{ .first = 0, .last = 15 }),
        enc.sbfx(0, 9, .{ .first = 0, .last = 31 }),
    };
    try expectStream(&.{ enc.ldrbImm(9, 1, 3), byte, enc.RET }, &.{ 0x3980_0c20, enc.RET });
    try expectStream(&.{ 0x785f_e029, half, enc.RET }, &.{ 0x789f_e020, enc.RET });
    try expectStream(&.{ enc.ldrWRegShift(9, 1, 2, true), word, enc.RET }, &.{ 0xb8a2_7820, enc.RET });
    for ([_][3]u32{
        .{ enc.ldrbImm(9, 1, 3), half, enc.RET },
        .{ enc.ldr64Imm(9, 1, 3), word, enc.RET },
        .{ enc.ldrbImm(9, 1, 3), byte, enc.strbImm(9, 1, 4) },
    }) |stays| try expectStream(&(stays ++ .{enc.RET}), &(stays ++ .{enc.RET}));
    for (cases) |case| {
        errdefer std.debug.print("peephole {s}\n", .{case.name});
        try expectStream(&.{ case.first, case.second, enc.RET }, &.{ case.fused, enc.RET });
    }
    for ([_]u32{ enc.faddD(0, 3, 0), enc.fsubD(0, 3, 0) }, [_]u32{ 0x1f42_0c20, 0x1f42_8c20 }) |op, fused| {
        var words = [_]u32{ enc.fmulD(0, 1, 2), op, enc.RET };
        try expectStream(&words, &words);
        const n = try ph.optimize(testing.allocator, &words, .contract, .{});
        try testing.expectEqualSlices(u32, &.{ fused, enc.RET }, words[0..n]);
    }
}

test "peephole shares a vector reload until another entry or a clobber" {
    const load = enc.ldrQ(0, SP, 6);
    const a = enc.eor16B(19, 19, 0);
    const b = enc.orr16B(17, 17, 0);
    const c = enc.eor16B(18, 18, 0);
    try expectStream(&.{ load, a, load, b, load, c, enc.RET }, &.{ load, a, b, c, enc.RET });
    for ([_]u32{
        enc.eor16B(0, 2, 3),           enc.fmovGprToD(0, 9), enc.strQ(7, SP, 6),
        enc.addImm(SP, SP, 16, false),
    }) |change| {
        const keep = [_]u32{ load, change, load, a, enc.RET };
        try expectStream(&keep, &keep);
    }
    for ([_]i19{ 2, 3 }) |target| {
        const keep = [_]u32{ enc.cbz(2, target), load, a, load, b, enc.RET };
        try expectStream(&keep, &keep);
    }
}

test "peephole load/store pairs, identities and stack forwarding" {
    try expectStream(&.{ enc.ldr64Imm(0, 2, 63), enc.ldr64Imm(1, 2, 64), enc.RET }, &.{ 0xa95f_8440, enc.RET });
    try expectStream(&.{ enc.str64Imm(0, 2, 0), enc.str64Imm(1, 2, 1), enc.RET }, &.{ 0xa900_0440, enc.RET });
    try expectStream(&.{ enc.ldur(0, 2, -16), enc.ldur(1, 2, -8), enc.RET }, &.{ 0xa97f_0440, enc.RET });
    try expectStream(&.{ enc.stur(0, 2, -16), enc.stur(1, 2, -8), enc.RET }, &.{ 0xa93f_0440, enc.RET });
    // The upper one first, and halves.
    try expectStream(&.{ enc.ldr64Imm(0, 2, 1), enc.ldr64Imm(1, 2, 0), enc.RET }, &.{ 0xa940_0041, enc.RET });
    try expectStream(&.{ enc.ldr64Imm(0, 2, 1), enc.ldr64Imm(2, 2, 0), enc.RET }, &.{ 0xa940_0042, enc.RET });
    try expectStream(&.{ enc.str64Imm(0, 2, 1), enc.str64Imm(1, 2, 0), enc.RET }, &.{ 0xa900_0041, enc.RET });
    try expectStream(&.{ enc.ldr32Imm(0, 2, 2), enc.ldr32Imm(1, 2, 3), enc.RET }, &.{ 0x2941_0440, enc.RET });
    try expectStream(&.{ enc.ldr32Imm(0, 2, 1), enc.ldr32Imm(1, 2, 0), enc.RET }, &.{ 0x2940_0041, enc.RET });
    try expectStream(&.{ enc.ldurW(0, 2, -4), enc.ldr32Imm(1, 2, 0), enc.RET }, &.{ 0x297f_8440, enc.RET });
    try expectStream(&.{ enc.str32Imm(0, 2, 1), enc.str32Imm(31, 2, 0), enc.RET }, &.{ 0x2900_005f, enc.RET });
    try expectStream(&.{ enc.movReg(1, 1), enc.addImm(2, 2, 0, false), enc.RET }, &.{enc.RET});
    const store = enc.str64Imm(1, SP, 1);
    try expectStream(&.{ store, enc.ldr64Imm(1, SP, 1), enc.RET }, &.{ store, enc.RET });
    try expectStream(&.{ store, enc.ldr64Imm(0, SP, 1), enc.RET }, &.{ store, 0xaa01_03e0, enc.RET });
}

test "peephole remaps both directions and selects the taken arm" {
    try expectStream(&.{ enc.cmpImm(0, 0), enc.bCond(.eq, 2), enc.RET, enc.RET }, &.{ 0xb400_0040, enc.RET, enc.RET });
    try expectStream(&.{ enc.cmpImm(0, 0), enc.bCond(.ne, 2), enc.RET, enc.RET }, &.{ 0xb500_0040, enc.RET, enc.RET });
    try expectStream(
        &.{ enc.cmpImm(0, 7), enc.bCond(.eq, 3), enc.movReg(0, 1), enc.b(2), enc.movReg(0, 2), enc.RET },
        &.{ enc.cmpImm(0, 7), 0x9a81_0040, enc.RET },
    );
    try expectStream(
        &.{ enc.cmpImm(0, 7), enc.bCond(.eq, 3), enc.movz(0, 0, 0), enc.b(2), enc.movz(0, 1, 0), enc.RET },
        &.{ enc.cmpImm(0, 7), 0x9a9f_17e0, enc.RET },
    );
    try expectStream(
        &.{ enc.cbz(0, 4), enc.subImm(0, 0, 1, false), enc.movReg(1, 1), enc.b(-3), enc.RET },
        &.{ enc.cbz(0, 3), enc.subImm(0, 0, 1, false), enc.b(-2), enc.RET },
    );
}

test "peephole rejects live temporaries, second entries, live flags and invalid memory pairs" {
    const mul = enc.mulReg(3, 1, 2);
    const add = enc.addReg(0, 0, 3);
    for ([_][]const u32{
        &.{ mul, add, enc.addReg(0, 0, 3), enc.RET },
        &.{ mul, enc.addReg(3, 3, 3), enc.RET },
        &.{ enc.mulReg(31, 1, 2), enc.addReg(0, 0, 31), enc.RET },
        &.{ enc.cbz(0, 2), mul, enc.addReg(3, 0, 3), enc.RET },
        &.{ enc.cmpImm(0, 0), enc.bCond(.eq, 2), enc.RET, enc.cset(0, .eq), enc.RET },
        &.{ enc.cbz(0, 4), enc.bCond(.eq, 3), enc.movReg(0, 1), enc.b(2), enc.movReg(0, 2), enc.RET },
        &.{ enc.ldr64Imm(1, 1, 0), enc.ldr64Imm(0, 1, 1), enc.RET },
        &.{ enc.ldr64Imm(0, 1, 0), enc.ldr64Imm(0, 1, 1), enc.RET },
        &.{ enc.str64Imm(0, 1, 64), enc.str64Imm(2, 1, 65), enc.RET },
        &.{ enc.str64Imm(0, 1, 0), enc.ldr64Imm(0, 1, 0), enc.RET },
        &.{ enc.ldr64Imm(1, 1, 1), enc.ldr64Imm(0, 1, 0), enc.RET },
        &.{ enc.ldr32Imm(0, 1, 1), enc.ldr64Imm(2, 1, 1), enc.RET },
        &.{ enc.ldurW(0, 1, 2), enc.ldurW(2, 1, 6), enc.RET },
        &.{ enc.str32Imm(0, SP, 1), enc.ldr32Imm(2, SP, 1), enc.RET },
    }) |words| try expectStream(words, words);
}

test "peephole brings neighbours in memory together over arithmetic that does not touch them" {
    const sum = enc.addReg(4, 5, 6);
    const load = enc.ldr64Imm(1, 2, 0);
    const store = enc.str32Imm(1, SP, 5);
    try expectStream(
        &.{ load, sum, enc.cmpImm(4, 0), enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ enc.ldp64(1, 3, 2, 0), sum, enc.cmpImm(4, 0), enc.RET },
    );
    // The stored value is made on the way.
    try expectStream(
        &.{ store, enc.mulReg(3, 4, 5), store + 0x400 + 2, enc.RET },
        &.{ enc.mulReg(3, 4, 5), enc.stp32(1, 3, SP, 5), enc.RET },
    );
    // Vectors, one of them with the number of the address.
    try expectStream(
        &.{ enc.ldrQ(2, 2, 1), enc.orr16B(16, 2, 17), enc.addReg(3, 5, 6), enc.ldrQ(3, 2, 0), enc.RET },
        &.{ enc.ldpQ(3, 2, 2, 0), enc.orr16B(16, 2, 17), enc.addReg(3, 5, 6), enc.RET },
    );
    // Three in a row are one pair and one more.
    try expectStream(
        &.{ store, sum, store + 0x400, sum, store + 0x800, enc.RET },
        &.{ sum, enc.stp32(1, 1, SP, 5), sum, store + 0x800, enc.RET },
    );
    for ([_][]const u32{
        &.{ load, enc.addReg(2, 5, 6), enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ load, enc.addReg(4, 3, 6), enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ load, enc.addReg(3, 5, 6), enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ load, enc.maddReg(4, 5, 6, 3), enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ load, enc.movk(3, 7, 1), enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ load, enc.str64Imm(5, 6, 0), enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ load, sum, sum, sum, sum, sum, sum, sum, enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ load, enc.ldr64Imm(4, 3, 0), enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ load, enc.ldr64Imm(2, 5, 0), enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ load, enc.ldar(.double, 4, 5), enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ load, enc.NOP, enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ enc.ldrQ(1, 2, 0), enc.orr16B(16, 3, 17), enc.ldrQ(3, 2, 1), enc.RET },
        &.{ enc.ldrQ(1, 2, 0), enc.orr16B(3, 16, 17), enc.ldrQ(3, 2, 1), enc.RET },
        &.{ enc.ldrQ(1, 2, 0), enc.fmaddD(16, 17, 18, 3), enc.ldrQ(3, 2, 1), enc.RET },
        &.{ enc.ldrQ(1, 2, 0), enc.fmovDToGpr(2, 16), enc.ldrQ(3, 2, 1), enc.RET },
        &.{ enc.strQ(1, 2, 0), enc.orr16B(1, 16, 17), enc.strQ(3, 2, 1), enc.RET },
        &.{ load, enc.ldr64Imm(4, 5, 0), enc.NOP, enc.ldr64Imm(3, 2, 1), enc.RET },
        &.{ load, sum, enc.ldr64Imm(3, 2, 2), enc.RET },
        &.{ enc.cbz(5, 2), load, sum, enc.ldr64Imm(3, 2, 1), enc.cbz(5, -2), enc.RET },
        &.{ store, enc.addReg(1, 5, 6), store + 0x400, enc.RET },
        &.{ store, enc.addImm(SP, SP, 16, false), store + 0x400, enc.RET },
        &.{ store, enc.ldr64Imm(5, 6, 0), store + 0x400, enc.RET },
    }) |words| try expectStream(words, words);
}

test "peephole copy between accesses respects register hazards and alternate entries" {
    const load = enc.ldr64Imm(1, 2, 0);
    const next = enc.ldr64Imm(3, 2, 1);
    const store = enc.str64Imm(1, 2, 0);
    const last = enc.str64Imm(3, 2, 1);
    const copy = enc.movReg(0, 1);
    for ([_][]const u32{
        &.{ load, enc.movReg(2, 0), next, enc.RET },
        &.{ load, enc.movReg(0, 3), next, enc.RET },
        &.{ load, enc.movReg(3, 0), next, enc.RET },
        &.{ store, enc.movReg(2, 0), last, enc.RET },
        &.{ enc.cbz(0, 2), load, copy, next, enc.RET },
        &.{ enc.cbz(0, 3), store, copy, last, enc.RET },
        &.{ store, enc.str64Imm(0, 2, 4), last, enc.RET },
    }) |words| try expectStream(words, words);
    try expectStream(
        &.{ store, enc.movReg(1, 3), last, enc.RET },
        &.{ enc.stp64(1, 3, 2, 0), enc.movReg(1, 3), enc.RET },
    );
}

test "peephole Apple Silicon pairs across a copy without losing its value" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const before = [_]u32{
        enc.subImm(SP, SP, 16, false),
        enc.str64Imm(1, SP, 0),
        enc.movReg(3, 2),
        enc.str64Imm(3, SP, 1),
        enc.ldr64Imm(4, SP, 0),
        enc.movReg(0, 4),
        enc.ldr64Imm(5, SP, 1),
        enc.addReg(0, 0, 3),
        enc.addReg(0, 0, 5),
        enc.addImm(SP, SP, 16, false),
        enc.RET,
    };
    var after = before;
    const n = try ph.optimize(testing.allocator, &after, .strict, .{});
    try testing.expectEqual(before.len - 2, n);
    for ([_]u64{ 0, 1, 0xffff_ffff, 0xfedc_ba98_7654_3210 }) |x| {
        const y: u64 = 0x8123_4567_89ab_cdef;
        const expected = x +% y +% y;
        try testing.expectEqual(expected, try jit.runJitRaw(&before, 0, x, y));
        try testing.expectEqual(expected, try jit.runJitRaw(after[0..n], 0, x, y));
    }
}

test "peephole Apple Silicon executes both arms and a compacted back edge bit identically" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const before = [_]u32{
        enc.subImm(SP, SP, 16, false),
        enc.str64Imm(1, SP, 0),
        enc.str64Imm(2, SP, 1),
        enc.ldr64Imm(4, SP, 0),
        enc.ldr64Imm(5, SP, 1),
        enc.cmpImm(0, 7),
        enc.bCond(.eq, 3),
        enc.movReg(3, 4),
        enc.b(2),
        enc.movReg(3, 5),
        enc.cbz(0, 7),
        enc.mulReg(6, 4, 5),
        enc.addReg(6, 3, 6),
        enc.lslImm(3, 6, 3),
        enc.subReg(3, 4, 3),
        enc.subImm(0, 0, 1, false),
        enc.b(-6),
        enc.movReg(0, 3),
        enc.addImm(SP, SP, 16, false),
        enc.RET,
    };
    var after = before;
    const n = try ph.optimize(testing.allocator, &after, .strict, .{});
    try testing.expectEqual(before.len - 7, n);
    for ([_]u64{ 0, 1, 7, 31 }) |count| {
        const x = 0xfedc_ba98_7654_3210;
        const y = 0x0123_4567_89ab_cdef;
        var expected: u64 = if (count == 7) @as(u64, y) else x;
        for (0..count) |_| expected = x -% ((expected +% (@as(u64, x) *% y)) << 3);
        try testing.expectEqual(expected, try jit.runJitRaw(&before, count, x, y));
        try testing.expectEqual(expected, try jit.runJitRaw(after[0..n], count, x, y));
    }
}

test "peephole transfers double bits directly only when the integer temporary dies" {
    const load = enc.ldr64Imm(9, 0, 1);
    const into = enc.fmovGprToD(3, 9);
    const out = enc.fmovDToGpr(9, 3);
    const store = enc.str64Imm(9, 0, 2);
    const before = [_]u32{ load, into, out, store, enc.RET };
    const after = [_]u32{ enc.ldrD(3, 0, 1), enc.strD(3, 0, 2), enc.RET };
    try expectStream(&before, &after);
    const square = enc.fmulD(4, 3, 3);
    const overwrite = enc.ldr64Imm(9, 1, 2);
    try expectStream(&.{ load, into, square, overwrite, enc.RET }, &.{ after[0], square, overwrite, enc.RET });
    for ([_]u32{ enc.ldrD(9, 31, 1), enc.strD(9, 31, 1) }) |memory| {
        try expectStream(&.{ load, into, memory, overwrite, enc.RET }, &.{ after[0], memory, overwrite, enc.RET });
        const live = [_]u32{ load, into, memory, enc.movReg(0, 9), enc.RET };
        try expectStream(&live, &live);
    }
    for ([_][]const u32{
        &.{ load, into, enc.ldrD(4, 9, 0), overwrite, enc.RET },
        &.{ load, into, enc.strD(4, 9, 0), overwrite, enc.RET },
        &.{ load, into, enc.movReg(0, 9), enc.RET },
        &.{ load, into, square, enc.fmovGprToD(5, 9), overwrite, enc.RET },
        &.{ enc.ldr64Imm(1, 0, 1), enc.fmovGprToD(3, 1), enc.RET },
        &.{ out, store, enc.movReg(0, 9), enc.RET },
        &.{ out, enc.str64Imm(9, 9, 2), enc.RET },
        &.{ load, enc.precision(into, true), enc.RET },
        &.{ enc.cbz(0, 2), load, into, enc.RET },
        &.{ enc.cbz(0, 2), out, store, enc.RET },
        &.{ enc.ldr64Imm(31, 0, 1), enc.fmovGprToD(3, 31), enc.RET },
    }) |words| try expectStream(words, words);
    if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
        for ([_]u64{ 0, 1, 1 << 63, 0x7ff8_0000_0000_0042, 0xffff_ffff_ffff_ffff }) |bits| {
            var data = [_]u64{ 0, bits, ~bits };
            _ = try jit.runJitRaw(&after, @intFromPtr(&data), 0, 0);
            try testing.expectEqual(bits, data[2]);
        }
    }
}

test "peephole strict FP preserves separate rounding on Apple Silicon" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    var words = [_]u32{
        enc.fmovGprToD(0, 0), enc.fmovGprToD(1, 1), enc.fmovGprToD(2, 2),
        enc.fmulD(0, 0, 1),   enc.faddD(0, 2, 0),   enc.fmovDToGpr(0, 0),
        enc.RET,
    };
    const x: u64 = @bitCast(@as(f64, 1.0 + 0x1p-27));
    const y: u64 = @bitCast(@as(f64, 1.0 - 0x1p-27));
    const z: u64 = @bitCast(@as(f64, -1.0));
    const strict = try ph.optimize(testing.allocator, &words, .strict, .{});
    try testing.expectEqual(0, try jit.runJitRaw(words[0..strict], x, y, z));
    const contracted = try ph.optimize(testing.allocator, &words, .contract, .{});
    try testing.expectEqual(@as(u64, @bitCast(@as(f64, -0x1p-54))), try jit.runJitRaw(words[0..contracted], x, y, z));
}

test "peephole native module calls a compacted multiply-accumulate leaf" {
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{ .u64, .u64, .u64 }, .u64);
    defer caller.deinit();
    caller.switchToBlock(try caller.createBlock());
    const args = [_]ssa.ValueId{ try caller.param(0), try caller.param(1), try caller.param(2) };
    const value = try caller.call(1, .u64, &args);
    try caller.ret(try caller.add(value, value));
    _ = try module.addFunction(a, try caller.finish());

    var leaf = try ssa.SsaBuilder.init(a, "mac", &.{ .u64, .u64, .u64 }, .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    const x = try leaf.param(0);
    const y = try leaf.param(1);
    const z = try leaf.param(2);
    try leaf.ret(try leaf.add(z, try leaf.mul(x, y)));
    _ = try module.addFunction(a, try leaf.finish());

    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
    const target = image.fn_byte_offsets.items[1] / 4;
    for (image.words.items[0..target], 0..) |word, pc| {
        if (word >> 26 == 0x25) {
            try testing.expectEqual(enc.bl(@intCast(target - pc)), word);
            break;
        }
    } else return error.MissingCall;
    for (image.words.items[target..]) |word| {
        if (word & 0xffe0_8000 == 0x9b00_0000 and (word >> 10) & 31 != 31) break;
    } else return error.MissingMultiplyAccumulate;
    if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
        try testing.expectEqual(94, try jit.runJitRaw(image.words.items, 6, 7, 5));
    }
}

test "peephole preserves every module relocation and reserved word" {
    const t = @import("../types.zig");
    var calls = [_]t.CallPatch{.{ .word_idx = 1, .callee = 8 }};
    var functions = [_]t.FnAddrPatch{.{ .word_idx = 3, .target_fn = 9, .rd = 0 }};
    var rodata = [_]t.RodataPatch{.{ .word_idx = 5, .rodata_offset = 24, .rd = 1 }};
    var globals = [_]t.GlobalPatch{.{ .word_idx = 7, .target = .{ .global = 16 }, .rd = 2 }};
    var externs = [_]t.ExternPatch{.{ .word_idx = 9, .sym_id = 7, .rd = 3 }};
    var words: [12]u32 = @splat(enc.NOP);
    words[0] = enc.movReg(0, 0);
    words[2] = enc.movReg(1, 1);
    words[11] = enc.RET;
    const n = try ph.optimize(testing.allocator, &words, .strict, .{
        .calls = &calls,
        .functions = &functions,
        .rodata = &rodata,
        .globals = &globals,
        .externs = &externs,
    });
    try testing.expectEqual(10, n);
    for (words[0..9]) |w| try testing.expectEqual(enc.NOP, w);
    try testing.expectEqual(enc.RET, words[9]);
    try testing.expectEqualSlices(
        u32,
        &.{ 0, 1, 3, 5, 7 },
        &.{ calls[0].word_idx, functions[0].word_idx, rodata[0].word_idx, globals[0].word_idx, externs[0].word_idx },
    );
}

test "peephole selects shifted arms only with dead flags and a single entry" {
    const arms = [_]u32{
        0x9240012a,                   enc.cbz(10, 5),    enc.addRegLsl(11, 9, 9, 1),
        enc.addImm(10, 11, 1, false), enc.movReg(0, 10), enc.b(3),
        enc.lsrImm(10, 9, 1),         enc.movReg(0, 10),
    };
    const tail = [_]u32{enc.RET};
    try expectStream(
        &(arms ++ tail),
        &.{
            0xf240013f,                 arms[2] & ~@as(u32, 31), enc.csel(11, 11, 0, .eq),
            enc.addImm(0, 0, 1, false), arms[6],                 enc.csel(0, 10, 0, .eq),
            enc.RET,
        },
    );
    const live = arms ++ [_]u32{ enc.csel(0, 0, 9, .eq), enc.RET };
    try expectStream(&live, &live);
    const entry = [_]u32{enc.cbz(3, 7)} ++ arms ++ tail;
    try expectStream(&entry, &entry);
    var alias = arms ++ tail;
    alias[4] = enc.movReg(9, 10);
    alias[7] = alias[4];
    try expectStream(&alias, &alias);
}

test "native SSA signed overflow returns the V flag or uses it directly with private intermediates" {
    const t = testing;
    const a = t.allocator;
    const Check = enum { branch, select, shared, value, inverse, twice };
    for ([_]bool{ false, true }) |sub| {
        for (std.enums.values(Check)) |check| {
            const boolean = check == .value or check == .inverse;
            var module: Module = .{};
            defer module.deinit(a);
            var b = try ssa.SsaBuilder.init(a, "checked", &.{ .u64, .u64 }, if (boolean) .i1 else .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const y = try b.param(1);
            const fallback = try b.constU64(42);
            const sign = try b.constU64(1 << 63);
            const value = if (sub) try b.sub(x, y) else try b.add(x, y);
            const changed = try b.bitXor(x, value);
            const bits = try b.bitAnd(changed, try b.bitXor(y, if (sub) x else value));
            if (boolean) {
                try b.ret(if (check == .value) try b.cmp(.cmp_ule, sign, bits) else try b.cmp(.cmp_ult, bits, sign));
            } else if (check == .twice) {
                const over = try b.cmp(.cmp_ule, sign, bits);
                const first = try b.select(.u64, over, fallback, x);
                try b.ret(try b.select(.u64, over, first, value));
            } else if (check == .select) {
                try b.ret(try b.select(.u64, try b.cmp(.cmp_ult, bits, sign), value, fallback));
            } else {
                const ov = try b.createBlock();
                const ok = try b.createBlock();
                try b.branch(try b.cmp(.cmp_ule, sign, bits), ov, ok);
                b.switchToBlock(ov);
                try b.ret(if (check == .shared) changed else fallback);
                b.switchToBlock(ok);
                try b.ret(value);
            }
            _ = try module.addFunction(a, try b.finish());

            var image = try compileModule(a, &module, .native, .{});
            defer image.deinit(a);
            const words = image.words.items[0..image.code_words];
            const arithmetic = if (sub) enc.subsReg(0, 0, 0) else enc.addsReg(0, 0, 0);
            const fused = for (words[1..], 0..) |w, i| {
                if (words[i] & 0xffe0_fc00 != arithmetic) continue;
                if (boolean or check == .twice) {
                    break w & 0xffff_ffe0 == enc.cset(0, if (check == .inverse) .vc else .vs);
                }
                if (check == .select or w & 0xff00_001e == 0x5400_0006) break true;
            } else false;
            try t.expectEqual(check != .shared, fused);
            if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
                const cases = [_]i64{ std.math.minInt(i64), -1, 0, 1, std.math.maxInt(i64) };
                for (cases) |left| {
                    for (cases) |right| {
                        const answer = if (sub) @subWithOverflow(left, right) else @addWithOverflow(left, right);
                        const on_overflow = if (check == .shared) left ^ answer[0] else 42;
                        const expected: i64 = if (boolean)
                            @intFromBool((answer[1] != 0) == (check == .value))
                        else if (answer[1] != 0)
                            on_overflow
                        else
                            answer[0];
                        try t.expectEqual(
                            @as(u64, @bitCast(expected)),
                            try jit.runJitRaw(image.words.items, @bitCast(left), @bitCast(right), 0),
                        );
                    }
                }
            }
        }
    }
}

test "native SSA compiles unsigned add overflow to ADDS+B.CS and 32-bit arithmetic to W ALU" {
    const t = testing;
    const a = t.allocator;
    // 1. Unsigned add overflow branch -> ADDS + B.CS (no separate CMP).
    {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "checked_add", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const ov = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const sum = try b.add(x, y);
        try b.branch(try b.cmp(.cmp_ult, sum, x), ov, ok);
        b.switchToBlock(ov);
        try b.trap();
        b.switchToBlock(ok);
        try b.ret(sum);
        _ = try module.addFunction(a, try b.finish());

        var image = try compileModule(a, &module, .native, .{});
        defer image.deinit(a);
        const words = image.words.items[0..image.code_words];
        var saw_adds = false;
        var saw_cmp = false;
        for (words) |w| {
            if (w & 0xffe0_fc00 == enc.addsReg(0, 0, 0)) saw_adds = true;
            if (w & 0xffe0_fc1f == enc.cmpReg(0, 0)) saw_cmp = true;
        }
        try t.expect(saw_adds);
        try t.expect(!saw_cmp);
    }
    // 2. 32-bit masked multiply-add and add -> single MADD W / ADD W without AND #0xffffffff.
    {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "alu32", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const z = try b.param(2);
        const mask = try b.constU64(0xffff_ffff);
        const m = try b.bitAnd(try b.add(try b.mul(x, y), z), mask);
        const r = try b.bitAnd(try b.add(m, try b.constU64(7)), mask);
        try b.ret(r);
        _ = try module.addFunction(a, try b.finish());

        var image = try compileModule(a, &module, .native, .{});
        defer image.deinit(a);
        const words = image.words.items[0..image.code_words];
        var saw_madd_w = false;
        var saw_add_w_imm = false;
        var saw_and32 = false;
        for (words) |w| {
            if (w & 0xffe0_8000 == 0x1b00_0000 and (w >> 10) & 31 != 31) saw_madd_w = true;
            if (w & 0xff80_0000 == 0x1100_0000) saw_add_w_imm = true;
            if (w & 0xffff_fc00 == 0x9240_7c00) saw_and32 = true;
        }
        try t.expect(saw_madd_w);
        try t.expect(saw_add_w_imm);
        try t.expect(!saw_and32);
    }
    // 3. Shared comparison feeding two selects across flag-preserving ALU drops cset + cmp #0.
    {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "dual_csel", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const q = try b.param(0);
        const rem = try b.param(1);
        const neg = try b.cmp(.cmp_lt, rem, try b.constU64(0));
        const q1 = try b.sub(q, try b.constU64(1));
        const r1 = try b.add(rem, try b.constU64(86400));
        const out_q = try b.select(.u64, neg, q1, q);
        const out_r = try b.select(.u64, neg, r1, rem);
        try b.ret(try b.add(out_q, out_r));
        _ = try module.addFunction(a, try b.finish());

        var image = try compileModule(a, &module, .native, .{});
        defer image.deinit(a);
        const words = image.words.items[0..image.code_words];
        var csets: usize = 0;
        var csels: usize = 0;
        for (words) |w| {
            if (w & 0xffff_0fe0 == 0x9a9f_07e0) csets += 1;
            if (w & 0xffe0_0c00 == 0x9a80_0000) csels += 1;
        }
        try t.expectEqual(@as(usize, 0), csets);
        try t.expectEqual(@as(usize, 2), csels);
    }
}

test "a sum and a difference that saturate take the flags of their own instruction" {
    const t = testing;
    const a = t.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    inline for (.{ .add, .sub }) |op| {
        var b = try ssa.SsaBuilder.init(a, "saturate", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const v = if (op == .add) try b.add(x, y) else try b.sub(x, y);
        const wrapped = if (op == .add) try b.cmp(.cmp_ult, v, x) else try b.cmp(.cmp_ult, x, y);
        // As the front end writes them.
        try b.ret(if (op == .add)
            try b.bitOr(v, try b.sub(try b.constU64(0), wrapped))
        else
            try b.bitAnd(v, try b.sub(wrapped, try b.constU64(1))));
        _ = try module.addFunction(a, try b.finish());
    }
    _ = try @import("../../../ir/opt.zig").optimizeModule(a, &module);
    var image = try compileModule(a, &module, .native, .{});
    defer image.deinit(a);
    var csets: usize = 0;
    var inverses: usize = 0;
    var selects: usize = 0;
    var sums: usize = 0;
    for (image.words.items[0..image.code_words]) |w| {
        if (w & 0xffff_0fe0 == 0x9a9f_07e0) csets += 1;
        if (w & 0xffff_0c00 == 0xda9f_0000) inverses += 1;
        if (w & 0xffe0_0c00 == 0x9a80_0000) selects += 1;
        if (w & 0xffe0_fc00 == enc.addsReg(0, 0, 0)) sums += 1;
    }
    try t.expectEqual([4]usize{ 0, 1, 1, 1 }, .{ csets, inverses, selects, sums });
}
