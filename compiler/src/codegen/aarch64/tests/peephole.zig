const std = @import("std");
const ssa = @import("../../../ir/ssa/mod.zig");
const Module = ssa.Module;
const aarch64 = @import("../../aarch64.zig");
const compileModule = aarch64.compileModule;
const enc = aarch64.enc;
const SP = aarch64.SP;
const ph = @import("../peephole.zig");
const jit = @import("../../../tier0/tier0_aarch64.zig");
const builtin = @import("builtin");

fn expectStream(before: []const u32, after: []const u32) !void {
    const a = std.testing.allocator;
    const copy = try a.dupe(u32, before);
    defer a.free(copy);
    const n = try ph.optimize(a, copy, .strict, .{});
    try std.testing.expectEqualSlices(u32, after, copy[0..n]);
}

test "peephole integer, shift and explicitly contracted FP words" {
    const cases = [_]struct { name: []const u8, first: u32, second: u32, fused: u32 }{
        .{ .name = "multiply add", .first = enc.mulReg(0, 1, 2), .second = enc.addReg(0, 3, 0), .fused = 0x9b02_0c20 },
        .{ .name = "multiply subtract", .first = enc.mulReg(0, 1, 2), .second = enc.subReg(0, 3, 0), .fused = 0x9b02_8c20 },
        .{ .name = "shift add", .first = enc.lslImm(0, 2, 5), .second = enc.addReg(0, 1, 0), .fused = 0x8b02_1420 },
        .{ .name = "shift subtract", .first = enc.lslImm(0, 2, 63), .second = enc.subReg(0, 1, 0), .fused = 0xcb02_fc20 },
    };
    for (cases) |case| {
        errdefer std.debug.print("peephole {s}\n", .{case.name});
        try expectStream(&.{ case.first, case.second, enc.RET }, &.{ case.fused, enc.RET });
    }
    for ([_]u32{ enc.faddD(0, 3, 0), enc.fsubD(0, 3, 0) }, [_]u32{ 0x1f42_0c20, 0x1f42_8c20 }) |op, fused| {
        var words = [_]u32{ enc.fmulD(0, 1, 2), op, enc.RET };
        try expectStream(&words, &words);
        const n = try ph.optimize(std.testing.allocator, &words, .contract, .{});
        try std.testing.expectEqualSlices(u32, &.{ fused, enc.RET }, words[0..n]);
    }
}

test "peephole load/store pairs, identities and stack forwarding" {
    try expectStream(&.{ enc.ldr64Imm(0, 2, 63), enc.ldr64Imm(1, 2, 64), enc.RET }, &.{ 0xa95f_8440, enc.RET });
    try expectStream(&.{ enc.str64Imm(0, 2, 0), enc.str64Imm(1, 2, 1), enc.RET }, &.{ 0xa900_0440, enc.RET });
    try expectStream(&.{ enc.ldur(0, 2, -16), enc.ldur(1, 2, -8), enc.RET }, &.{ 0xa97f_0440, enc.RET });
    try expectStream(&.{ enc.stur(0, 2, -16), enc.stur(1, 2, -8), enc.RET }, &.{ 0xa93f_0440, enc.RET });
    try expectStream(&.{ enc.movReg(1, 1), enc.addImm(2, 2, 0, false), enc.RET }, &.{enc.RET});
    const store = enc.str64Imm(1, SP, 1);
    try expectStream(&.{ store, enc.ldr64Imm(1, SP, 1), enc.RET }, &.{ store, enc.RET });
    try expectStream(&.{ store, enc.ldr64Imm(0, SP, 1), enc.RET }, &.{ store, 0xaa01_03e0, enc.RET });
}

test "peephole remaps both directions and selects the taken arm" {
    try expectStream(&.{ enc.cmpImm(0, 0), enc.bCond(.eq, 2), enc.RET, enc.RET }, &.{ 0xb400_0040, enc.RET, enc.RET });
    try expectStream(&.{ enc.cmpImm(0, 0), enc.bCond(.ne, 2), enc.RET, enc.RET }, &.{ 0xb500_0040, enc.RET, enc.RET });
    try expectStream(&.{ enc.cmpImm(0, 7), enc.bCond(.eq, 3), enc.movReg(0, 1), enc.b(2), enc.movReg(0, 2), enc.RET }, &.{ enc.cmpImm(0, 7), 0x9a81_0040, enc.RET });
    try expectStream(&.{ enc.cmpImm(0, 7), enc.bCond(.eq, 3), enc.movz(0, 0, 0), enc.b(2), enc.movz(0, 1, 0), enc.RET }, &.{ enc.cmpImm(0, 7), 0x9a9f_17e0, enc.RET });
    try expectStream(&.{ enc.cbz(0, 4), enc.subImm(0, 0, 1, false), enc.movReg(1, 1), enc.b(-3), enc.RET }, &.{ enc.cbz(0, 3), enc.subImm(0, 0, 1, false), enc.b(-2), enc.RET });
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
    }) |words| try expectStream(words, words);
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
    const n = try ph.optimize(std.testing.allocator, &after, .strict, .{});
    try std.testing.expectEqual(before.len - 7, n);
    for ([_]u64{ 0, 1, 7, 31 }) |count| {
        const x = 0xfedc_ba98_7654_3210;
        const y = 0x0123_4567_89ab_cdef;
        var expected: u64 = if (count == 7) @as(u64, y) else x;
        for (0..count) |_| expected = x -% ((expected +% (@as(u64, x) *% y)) << 3);
        try std.testing.expectEqual(expected, try jit.runJitRaw(&before, count, x, y));
        try std.testing.expectEqual(expected, try jit.runJitRaw(after[0..n], count, x, y));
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
    const strict = try ph.optimize(std.testing.allocator, &words, .strict, .{});
    try std.testing.expectEqual(0, try jit.runJitRaw(words[0..strict], x, y, z));
    const contracted = try ph.optimize(std.testing.allocator, &words, .contract, .{});
    try std.testing.expectEqual(@as(u64, @bitCast(@as(f64, -0x1p-54))), try jit.runJitRaw(words[0..contracted], x, y, z));
}

test "peephole native module calls a compacted multiply-accumulate leaf" {
    const a = std.testing.allocator;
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
            try std.testing.expectEqual(enc.bl(@intCast(target - pc)), word);
            break;
        }
    } else return error.MissingCall;
    for (image.words.items[target..]) |word| {
        if (word & 0xffe0_8000 == 0x9b00_0000 and (word >> 10) & 31 != 31) break;
    } else return error.MissingMultiplyAccumulate;
    if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
        try std.testing.expectEqual(94, try jit.runJitRaw(image.words.items, 6, 7, 5));
    }
}

test "peephole preserves every module relocation and reserved word" {
    const t = @import("../types.zig");
    var calls = [_]t.CallPatch{.{ .word_idx = 1, .callee = 8 }};
    var functions = [_]t.FnAddrPatch{.{ .word_idx = 3, .target_fn = 9, .rd = 0 }};
    var rodata = [_]t.RodataPatch{.{ .word_idx = 5, .rodata_offset = 24, .rd = 1 }};
    var globals = [_]t.GlobalPatch{.{ .word_idx = 7, .offset = 16, .rd = 2 }};
    var externs = [_]t.ExternPatch{.{ .word_idx = 11, .sym_id = 7, .rd = 3 }};
    var words: [16]u32 = @splat(enc.NOP);
    words[0] = enc.movReg(0, 0);
    words[2] = enc.movReg(1, 1);
    words[15] = enc.RET;
    const n = try ph.optimize(std.testing.allocator, &words, .strict, .{
        .calls = &calls,
        .functions = &functions,
        .rodata = &rodata,
        .globals = &globals,
        .externs = &externs,
    });
    try std.testing.expectEqual(14, n);
    for (words[0..13]) |w| try std.testing.expectEqual(enc.NOP, w);
    try std.testing.expectEqual(enc.RET, words[13]);
    try std.testing.expectEqualSlices(u32, &.{ 0, 1, 3, 5, 9 }, &.{ calls[0].word_idx, functions[0].word_idx, rodata[0].word_idx, globals[0].word_idx, externs[0].word_idx });
}

test "peephole selects shifted arms only with dead flags and a single entry" {
    const arms = [_]u32{ 0x9240012a, enc.cbz(10, 5), enc.addRegLsl(11, 9, 9, 1), enc.addImm(10, 11, 1, false), enc.movReg(0, 10), enc.b(3), enc.lsrImm(10, 9, 1), enc.movReg(0, 10) };
    const tail = [_]u32{enc.RET};
    try expectStream(&(arms ++ tail), &.{ 0xf240013f, arms[2] & ~@as(u32, 31), enc.csel(11, 11, 0, .eq), enc.addImm(0, 0, 1, false), arms[6], enc.csel(0, 10, 0, .eq), enc.RET });
    const live = arms ++ [_]u32{ enc.csel(0, 0, 9, .eq), enc.RET };
    try expectStream(&live, &live);
    const entry = [_]u32{enc.cbz(3, 7)} ++ arms ++ tail;
    try expectStream(&entry, &entry);
    var alias = arms ++ tail;
    alias[4] = enc.movReg(9, 10);
    alias[7] = alias[4];
    try expectStream(&alias, &alias);
}
