const std = @import("std");
const ssa = @import("../../ir/ssa.zig");
const Module = ssa.Module;
const aarch64 = @import("../aarch64.zig");
const compileModule = aarch64.compileModule;
const enc = aarch64.enc;
const SP = aarch64.SP;

test "native parallel emission preserves function order and fuses carry and immediate masks" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    for (0..12) |i| {
        var b = try ssa.SsaBuilder.init(a, "carry", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const z = try b.param(2);
        const lo = try b.add(x, y);
        const carry = try b.addsC(x, y);
        const hi = try b.add(z, carry);
        const sum = try b.add(lo, hi);
        const mask = try b.constU64((@as(u64, 1) << @intCast(i + 1)) - 1);
        try b.ret(try b.bitAnd(sum, mask));
        _ = try module.addFunction(a, try b.finish());
    }
    var first = try compileModule(a, &module, .native);
    defer first.deinit(a);
    var second = try compileModule(a, &module, .native);
    defer second.deinit(a);
    try std.testing.expectEqualSlices(u32, first.words.items, second.words.items);
    const offsets = first.fn_byte_offsets.items;
    for (offsets, 0..) |start, i| {
        const end = if (i + 1 < offsets.len) offsets[i + 1] / 4 else first.code_words;
        var adc_count: usize = 0;
        var mask_count: usize = 0;
        for (first.words.items[start / 4 .. end]) |word| {
            if (word & 0xffe0_fc00 == 0x9a00_0000) adc_count += 1;
            if (word >> 10 == (0x9240_0000 >> 10) + i) mask_count += 1;
        }
        try std.testing.expectEqual(@as(usize, 1), adc_count);
        try std.testing.expectEqual(@as(usize, 1), mask_count);
    }
}

test "native frameless leaves extract across two registers in either shift order" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    for ([_]bool{ false, true }) |reverse| {
        var b = try ssa.SsaBuilder.init(a, "extract", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const hi = try b.param(0);
        const lo = try b.param(1);
        const first = if (reverse) try b.lsr(lo, try b.constU64(51)) else try b.shl(hi, try b.constU64(13));
        const second = if (reverse) try b.shl(hi, try b.constU64(13)) else try b.lsr(lo, try b.constU64(51));
        try b.ret(try b.bitOr(second, first));
        _ = try module.addFunction(a, try b.finish());
    }
    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    for (out.fn_byte_offsets.items, out.fn_frame_sizes.items) |offset, frame| {
        try std.testing.expectEqual(@as(u32, 0), frame);
        // Two entry moves, then EXTR Xd, X9, X10, #51.
        try std.testing.expectEqual(@as(u32, 0x93ca_cd20), out.words.items[offset / 4 + 2] & 0xffff_ffe0);
    }
}

test "native frames beyond 64 KiB preserve both SP immediate chunks and SFI limits" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "wide_frame", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const ptr = try b.stackAlloc(65552, 16);
    try b.store64(ptr, try b.constU64(42), 65536);
    try b.ret(try b.load64(ptr, 65536));
    _ = try module.addFunction(a, try b.finish());

    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    try std.testing.expectEqual(@as(u32, 65552), out.fn_frame_sizes.items[0]);
    const words = out.words.items;
    try std.testing.expectEqualSlices(u32, &.{ enc.subImm(SP, SP, 16, true), enc.subImm(SP, SP, 16, false) }, words[0..2]);
    try std.testing.expect(std.mem.indexOf(u32, words, &.{ enc.addImm(SP, SP, 16, true), enc.addImm(SP, SP, 16, false) }) != null);
    try std.testing.expectError(error.FrameTooLarge, compileModule(a, &module, .sc_sfi_guard4g));
}

test "native conditional branches use full-range block edges even without phi moves" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "branch", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const yes = try b.createBlock();
    const no = try b.createBlock();
    try b.branch(try b.param(0), yes, no);
    b.switchToBlock(yes);
    try b.ret(try b.constU64(1));
    b.switchToBlock(no);
    try b.ret(try b.constU64(0));
    _ = try module.addFunction(a, try b.finish());
    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    const words = out.words.items;
    for (words, 0..) |word, i| {
        if (word & ~@as(u32, 31) != enc.cbz(0, 2)) continue;
        try std.testing.expectEqual(enc.b(2), words[i + 1]);
        try std.testing.expectEqual(enc.b(0), words[i + 2] & 0xfc00_0000);
        return;
    }
    return error.MissingLocalBranch;
}
