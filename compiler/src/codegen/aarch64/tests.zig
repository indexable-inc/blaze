const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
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

test "small native branch falls through to true block" {
    try checkBranch(.small);
}

test "large native branch retains two full-range edges" {
    try checkBranch(.large);
}

test "native compare branches directly on inverted condition for true fallthrough" {
    try checkBranch(.compare);
}

fn checkBranch(case: enum { small, large, compare }) !void {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "branch", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const yes = try b.createBlock();
    const no = try b.createBlock();
    const x = try b.param(0);
    const cond = if (case == .compare) try b.cmp(.cmp_lt, x, try b.constU64(7)) else x;
    try b.branch(cond, yes, no);
    b.switchToBlock(yes);
    var result = try b.constU64(1);
    if (case == .large) {
        // finish strips unused constants. Keep the padding live through the return.
        for (0..16384) |_| result = try b.add(result, x);
    }
    try b.ret(result);
    b.switchToBlock(no);
    try b.ret(try b.constU64(0));
    _ = try module.addFunction(a, try b.finish());
    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    const words = out.words.items[0..out.code_words];
    for (words, 0..) |word, i| {
        if (case == .compare) {
            if (word & 0xffff_fc1f != enc.cmpImm(0, 7)) continue;
            try std.testing.expectEqual(enc.bCond(.ge, 3), words[i + 1]);
        } else if (case == .small) {
            if (word & 0xffff_ffe0 != enc.cbz(0, 3)) continue;
            try std.testing.expect(words[i + 1] & 0xfc00_0000 != enc.b(0));
        } else {
            if (word & 0xffff_ffe0 != enc.cbz(0, 2)) continue;
            try std.testing.expectEqual(enc.b(2), words[i + 1]);
            try std.testing.expectEqual(enc.b(0), words[i + 2] & 0xfc00_0000);
        }
        return;
    }
    return error.MissingLocalBranch;
}

test "logical immediates cover all 5334 distinct DecodeBitMasks values" {
    const all: u64 = std.math.maxInt(u64);
    for ([_]u64{ 0, all, 0x1234_5678, 0x8000_0000_0000_0005 }) |invalid|
        try std.testing.expect(enc.encodeLogicalImm64(invalid) == null);
    var size: usize = 2;
    while (size <= 64) : (size *= 2) {
        const repeat = all / (all >> @intCast(64 - size));
        for (1..size) |width| {
            const run = (@as(u64, 1) << @intCast(width)) - 1;
            for (0..size) |rotation| {
                const value = std.math.rotr(u64, run * repeat, rotation);
                const imm = enc.encodeLogicalImm64(value) orelse return error.MissingLogicalImmediate;
                // Highest set bit of N:NOT(imms) determines element size.
                const selector = (@as(u7, imm.n) << 6) | ~imm.imms;
                const decoded_size = @as(usize, 64) >> @clz(selector);
                try std.testing.expectEqual(size, decoded_size);
                try std.testing.expectEqual(width - 1, imm.imms & (size - 1));
                try std.testing.expectEqual(rotation, imm.immr & (size - 1));
            }
        }
    }
}

fn expectWord(words: []const u32, mask: u32, expected: u32) !void {
    for (words) |word| if (word & mask == expected) return;
    return error.MissingInstruction;
}

test "native select materializes a compare mask with CSETM" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "mask", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const ones = try b.constU64(std.math.maxInt(u64));
    const zero = try b.constU64(0);
    const cond = try b.cmp(.cmp_eq, x, y);
    try b.ret(try b.select(.u64, cond, ones, zero));
    _ = try module.addFunction(a, try b.finish());
    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    try expectWord(out.words.items, 0xffff_ffe0, 0xda9f_13e0);
}

test "native unaligned, indexed and zero memory operations" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "memory", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const base = try b.param(0);
    const idx = try b.param(1);
    const val = try b.load64(try b.gep(base, idx, 8), 0);
    try b.store64(base, val, 3);
    try b.store64(base, try b.constU64(0), 16);
    try b.ret(try b.load64(base, 5));
    _ = try module.addFunction(a, try b.finish());
    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    const words = out.words.items;
    try expectWord(words, 0xffe0_fc00, 0xf860_7800);
    try expectWord(words, 0xffff_fc00, 0xf800_3000);
    try expectWord(words, 0xffff_fc1f, 0xf900_081f);
    try expectWord(words, 0xffff_fc00, 0xf840_5000);
}

test "native UBFX and shifted ORR absorb single-use shifts" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "shifts", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const mask = try b.constU64(31);
    const field = try b.bitAnd(try b.lsr(x, try b.constU64(7)), mask);
    try b.ret(try b.bitOr(field, try b.shl(y, try b.constU64(9))));
    _ = try module.addFunction(a, try b.finish());
    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    try expectWord(out.words.items, 0xffff_fc00, 0xd347_2c00);
    try expectWord(out.words.items, 0xffe0_fc00, 0xaa00_2400);
}

test "native complements and same-source shifted operands take one instruction" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    const cases = enum { complement, sub_right, sub_left, or_right, or_left };
    for ([_]cases{ .complement, .sub_right, .sub_left, .or_right, .or_left }) |op| {
        var b = try ssa.SsaBuilder.init(a, "unary", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        try b.ret(switch (op) {
            .complement => try b.bitXor(x, try b.constU64(std.math.maxInt(u64))),
            .sub_right => try b.sub(x, try b.lsr(x, try b.constU64(7))),
            .sub_left => try b.sub(x, try b.shl(x, try b.constU64(7))),
            .or_right => try b.bitOr(x, try b.lsr(x, try b.constU64(8))),
            .or_left => try b.bitOr(x, try b.shl(x, try b.constU64(8))),
        });
        _ = try module.addFunction(a, try b.finish());
    }
    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    const expected = [_]u32{
        0xaa29_03e0,
        enc.subRegShift(0, 9, 9, true, 7),
        enc.subRegShift(0, 9, 9, false, 7),
        enc.orrRegShift(0, 9, 9, true, 8),
        enc.orrRegShift(0, 9, 9, false, 8),
    };
    for (out.fn_byte_offsets.items, expected) |offset, word| {
        // Entry copies X0 to X9. Only the destination depends on allocation.
        try std.testing.expectEqual(word, out.words.items[offset / 4 + 1] & 0xffff_ffe0);
    }
}

const regalloc = @import("regalloc.zig");

fn expectNativeAllocation(scratch: std.mem.Allocator, func: *const ssa.Function, forward: bool) !regalloc.Allocation {
    try std.testing.expectEqual(forward, (try regalloc.tryForward(scratch, func, &.{})) != null);
    const expected = try regalloc.referenceAllocate(scratch, func, .native, &.{});
    const actual = try regalloc.allocate(scratch, func, .native, &.{});
    try std.testing.expectEqualDeep(expected.locs, actual.locs);
    try std.testing.expectEqualSlices(u32, expected.iv_end, actual.iv_end);
    try std.testing.expectEqualSlices(u32, expected.use_count, actual.use_count);
    try std.testing.expectEqualSlices(u32, expected.single_user, actual.single_user);
    try std.testing.expectEqualSlices(u5, expected.saved_callee[0..expected.saved_callee_len], actual.saved_callee[0..actual.saved_callee_len]);
    inline for (.{ "has_calls", "outgoing_bytes", "locals_base", "spills_base", "frame_size", "lr_save_bytes" }) |field| {
        try std.testing.expectEqual(@field(expected, field), @field(actual, field));
    }
    return actual;
}

test "native regalloc matches general scan at last use and under spill pressure" {
    for ([_]usize{ 1, 13, 26 }) |width| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "pressure", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const k = try b.constU64(7);
        var live: [26]ssa.ValueId = undefined;
        for (live[0..width]) |*v| v.* = try b.add(x, y);
        var sum = try b.mul(live[0], k);
        for (live[1..width]) |v| sum = try b.add(sum, v);
        try b.ret(sum);
        const func = try b.finish();
        const alloc = try expectNativeAllocation(a, &func, width < 26);
        const ops = func.insts.items(.op);
        const param = std.mem.findScalar(ssa.Op, ops, .param).?;
        try std.testing.expect(alloc.locs[std.mem.findScalar(ssa.Op, ops, .const_u64).?].tag == .remat);
        if (width == 1) {
            try std.testing.expect(alloc.locs[std.mem.findScalar(ssa.Op, ops, .add).?].val != alloc.locs[param].val);
            try std.testing.expectEqual(alloc.locs[param].val, alloc.locs[std.mem.findScalar(ssa.Op, ops, .mul).?].val);
        }
        if (width == 26) try std.testing.expect(alloc.frame_size > alloc.spills_base);
    }
}

test "native regalloc matches general scan for cross-block uses and phi edges" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "diamond", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const merge = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    try b.branch(try b.cmp(.cmp_ult, x, y), left, right);
    b.switchToBlock(left);
    try b.writeVar(0, left, try b.add(x, y));
    try b.jump(merge);
    b.switchToBlock(right);
    try b.writeVar(0, right, try b.sub(x, y));
    try b.jump(merge);
    b.switchToBlock(merge);
    try b.sealBlock(merge);
    try b.ret(try b.readVar(0, merge));
    const func = try b.finish();
    try std.testing.expect(std.mem.findScalar(ssa.Op, func.insts.items(.op), .phi) != null);
    _ = try expectNativeAllocation(a, &func, true);
}

test "native regalloc preserves call-crossing values and stack offsets" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "frame", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const p = try b.stackAlloc(24, 16);
    try b.store64(p, x, 8);
    const y = try b.call(0, .u64, &.{p});
    try b.ret(try b.add(x, y));
    const func = try b.finish();
    const alloc = try expectNativeAllocation(a, &func, true);
    const ops = func.insts.items(.op);
    const param = std.mem.findScalar(ssa.Op, ops, .param).?;
    try std.testing.expectEqual(19, alloc.locs[param].val);
    try std.testing.expectEqual(32, alloc.locs[std.mem.findScalar(ssa.Op, ops, .stack_alloc).?].val);
    const masks = [_]u32{1 << 9};
    const partial = try regalloc.allocate(a, &func, .native, &masks);
    try std.testing.expectEqual(10, partial.locs[param].val);
    try std.testing.expectEqualDeep((try regalloc.referenceAllocate(a, &func, .native, &masks)).locs, partial.locs);
}

test "native regalloc rejects a self edge even for a small function" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "loop", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.jump(loop);
    b.switchToBlock(loop);
    try b.branch(x, loop, exit);
    b.switchToBlock(exit);
    try b.ret(x);
    const func = try b.finish();
    _ = try expectNativeAllocation(a, &func, false);
}

test "native regalloc orders equal starts by value id in a shuffled DAG" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "shuffled", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const exit = try b.createBlock();
    const body = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.jump(body);
    b.switchToBlock(body);
    const first = try b.add(x, x);
    const second = try b.sub(first, x);
    try b.jump(exit);
    b.switchToBlock(exit);
    try b.ret(try b.add(second, first));
    const func = try b.finish();
    const alloc = try regalloc.referenceAllocate(a, &func, .native, &.{});
    const sum = func.blocks.items[exit].inst_end - 2;
    const lhs = func.insts.items(.lhs)[sum];
    const rhs = func.insts.items(.rhs)[sum];
    try std.testing.expect(sum < rhs and rhs < lhs);
    try std.testing.expectEqual(func.blocks.items[body].inst_end - 1, alloc.iv_end[rhs]);
    try std.testing.expectEqual(alloc.iv_end[rhs], alloc.iv_end[lhs]);
    try std.testing.expect(alloc.locs[rhs].tag == .reg and alloc.locs[lhs].tag == .reg);
    try std.testing.expect(alloc.locs[rhs].val < alloc.locs[lhs].val);
}

const ph = @import("peephole.zig");
const jit = @import("../../tier0/tier0_aarch64.zig");
const builtin = @import("builtin");

fn expectStream(before: []const u32, after: []const u32) !void {
    const a = std.testing.allocator;
    const copy = try a.dupe(u32, before);
    defer a.free(copy);
    const n = try ph.optimize(a, copy, .strict, .{});
    try std.testing.expectEqualSlices(u32, after, copy[0..n]);
}

test "peephole integer, shift and explicitly contracted FP words" {
    try expectStream(&.{ enc.mulReg(0, 1, 2), enc.addReg(0, 3, 0), enc.RET }, &.{ 0x9b02_0c20, enc.RET });
    try expectStream(&.{ enc.mulReg(0, 1, 2), enc.subReg(0, 3, 0), enc.RET }, &.{ 0x9b02_8c20, enc.RET });
    try expectStream(&.{ enc.lslImm(0, 2, 5), enc.addReg(0, 1, 0), enc.RET }, &.{ 0x8b02_1420, enc.RET });
    try expectStream(&.{ enc.lslImm(0, 2, 63), enc.subReg(0, 1, 0), enc.RET }, &.{ 0xcb02_fc20, enc.RET });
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

    var image = try compileModule(a, &module, .native);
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
    const t = @import("types.zig");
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

test "native NEON integer product high cross terms, iota, store and horizontal reduction" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "mul2d", &.{ .ptr, .u64, .ptr }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const src = try b.param(0);
    const base = try b.param(1);
    const out = try b.param(2);
    const none = ssa.NONE;
    const x = try b.vector(.vload128, src, none, try b.stackAlloc(16, 16));
    const y = try b.vector(.viota64, base, none, try b.stackAlloc(16, 16));
    const prod = try b.vector(.vmul_u64x2, x, y, x);
    const sum = try b.vector(.vadd_u64x2, prod, y, prod);
    _ = try b.vector(.vstore128, sum, out, none);
    const high = try b.smulh(base, try b.constU64(3));
    try b.ret(try b.add(try b.vector(.vsum_u64x2, sum, none, none), high));
    _ = try module.addFunction(a, try b.finish());
    var image = try compileModule(a, &module, .native);
    defer image.deinit(a);
    const inputs = [_]u64{ 0xdeadcafe12345678, 0xfede1122fedc9810 };
    for ([_]u64{ 0, 1, 0x8123456712345678, 0xffffffffffffffff }) |start| {
        var actual: [2]u64 = undefined;
        const result = try jit.runJitRaw(image.words.items, @intFromPtr(&inputs), start, @intFromPtr(&actual));
        const high_word: i64 = @intCast((@as(i128, @as(i64, @bitCast(start))) * 3) >> 64);
        var expected: u64 = @bitCast(high_word);
        for (inputs, actual, 0..) |v, lane, i| {
            const value = (v +% 1) *% (start +% i);
            try std.testing.expectEqual(value, lane);
            expected +%= value;
        }
        try std.testing.expectEqual(expected, result);
    }
}

test "native NEON packed multiply accumulate and add" {
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return error.SkipZigTest;
    const a = std.testing.allocator;
    const none = ssa.NONE;
    inline for (.{ u32, f64 }) |T| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "mla", &.{ .ptr, .ptr, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const rhs = try b.param(1);
        const out = try b.param(2);
        const acc = try b.vector(.vload128, src, none, try b.stackAlloc(16, 16));
        _ = try b.vector(if (T == u32) .vmla_u32x4 else .vmla_f64x2, src, rhs, acc);
        _ = try b.vector(if (T == u32) .vadd_u32x4 else .vadd_f64x2, acc, rhs, acc);
        _ = try b.vector(.vstore128, acc, out, none);
        try b.ret(try b.constU64(0));
        _ = try module.addFunction(a, try b.finish());
        var image = try compileModule(a, &module, .native);
        defer image.deinit(a);
        const x: [16 / @sizeOf(T)]T = @splat(3);
        const y: [16 / @sizeOf(T)]T = @splat(5);
        var result: [16 / @sizeOf(T)]T = undefined;
        _ = try jit.runJitRaw(image.words.items, @intFromPtr(&x), @intFromPtr(&y), @intFromPtr(&result));
        for (result) |v| try std.testing.expectEqual(@as(T, 23), v);
    }
}

fn stackTraffic(words: []const u32) struct { loads: usize, stores: usize } {
    var loads: usize = 0;
    var stores: usize = 0;
    for (words) |word| {
        // Load/store major opcode, Rn = SP. Includes pair saves and restores.
        if (word & 0x0a00_03e0 != 0x0800_03e0) continue;
        if (word & (1 << 22) != 0) loads += 1 else stores += 1;
    }
    return .{ .loads = loads, .stores = stores };
}

test "native IPRA keeps loop values across BL without spills and excludes a written x9" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |writes_x9| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "accumulate", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const bias = try b.param(0);
        try b.writeVar(0, entry, try b.param(1));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(loop);
        b.switchToBlock(loop);
        const count = try b.readVar(0, loop);
        const sum = try b.readVar(1, loop);
        const term = try b.call(1, .u64, if (writes_x9) &.{count} else &.{});
        const total = try b.add(sum, try b.add(bias, term));
        const next = try b.sub(count, try b.constU64(1));
        try b.writeVar(0, loop, next);
        try b.writeVar(1, loop, total);
        try b.branch(next, loop, exit);
        b.switchToBlock(exit);
        try b.ret(total);
        _ = try module.addFunction(a, try b.finish());

        var leaf = try ssa.SsaBuilder.init(a, "term", if (writes_x9) &.{.u64} else &.{}, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.ret(if (writes_x9) try leaf.param(0) else try leaf.constU64(3));
        _ = try module.addFunction(a, try leaf.finish());

        var image = try compileModule(a, &module, .native);
        defer image.deinit(a);
        var full = try @import("module.zig").compileFullAbi(a, &module, .native);
        defer full.deinit(a);
        const target = image.fn_byte_offsets.items[1] / 4;
        const words = image.words.items[0..target];
        const baseline = full.words.items[0 .. full.fn_byte_offsets.items[1] / 4];
        const mask = @import("../../store/fn_summary.zig").computeArm64ClobberMask(image.words.items[target..]);
        try std.testing.expectEqual(@as(u32, if (writes_x9) 0x201 else 1), mask);
        if (!writes_x9) {
            // Exercise a two-register leaf independently of the SSA emitter's
            // preference for x9 as its first temporary.
            const helper = [_]u32{ enc.movz(1, 3, 0), enc.movReg(0, 1), enc.RET };
            const helper_mask = @import("../../store/fn_summary.zig").computeArm64ClobberMask(&helper);
            try std.testing.expectEqual(3, helper_mask);
            const types = @import("types.zig");
            var arena = std.heap.ArenaAllocator.init(a);
            defer arena.deinit();
            const tmp = arena.allocator();
            var code: std.ArrayListUnmanaged(u32) = .empty;
            var calls: std.ArrayListUnmanaged(types.CallPatch) = .empty;
            var addresses: std.ArrayListUnmanaged(types.FnAddrPatch) = .empty;
            var rodata: std.ArrayListUnmanaged(types.RodataPatch) = .empty;
            var globals: std.ArrayListUnmanaged(types.GlobalPatch) = .empty;
            var externs: std.ArrayListUnmanaged(types.ExternPatch) = .empty;
            const frame = try @import("function.zig").compileFunction(tmp, tmp, tmp, &module.functions.items[0], .native, &.{ 0, helper_mask }, &code, &calls, &addresses, &rodata, &globals, &externs);
            try std.testing.expectEqual(16, frame);
            try std.testing.expectEqual(1, calls.items.len);
            const pc = calls.items[0].word_idx;
            code.items[pc] = enc.bl(@intCast(code.items.len - pc));
            try std.testing.expectEqualSlices(u32, words, code.items);
            try code.appendSlice(tmp, &helper);
            if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
                try std.testing.expectEqual(40960, try jit.runJitRaw(code.items, 7, 4096, 0));
            }
        }
        const bias_reg: u5 = if (writes_x9) 10 else 9;
        try std.testing.expect(std.mem.findScalar(u32, words, enc.movReg(bias_reg, 0)) != null);
        for (words, 0..) |word, pc| {
            if (word == enc.bl(@intCast(target - pc))) break;
        } else return error.MissingCall;
        // Only the FP/LR pair may touch the stack.
        try std.testing.expectEqual(16, image.fn_frame_sizes.items[0]);
        const traffic = stackTraffic(words);
        const conservative = stackTraffic(baseline);
        try std.testing.expectEqual(1, traffic.loads);
        try std.testing.expectEqual(1, traffic.stores);
        try std.testing.expect(traffic.loads < conservative.loads and traffic.stores < conservative.stores);
        try std.testing.expect(words.len < baseline.len);
        if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
            const n: u64 = 4096;
            const expected: u64 = if (writes_x9) n * 7 + n * (n + 1) / 2 else n * 10;
            try std.testing.expectEqual(expected, try jit.runJitRaw(image.words.items, 7, n, 0));
            try std.testing.expectEqual(expected, try jit.runJitRaw(full.words.items, 7, n, 0));
        }
    }
}

test "native IPRA mutual recursion preserves full ABI on both edges" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    for ([_]ssa.FnId{ 1, 0 }) |other| {
        var b = try ssa.SsaBuilder.init(a, "triangular", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const step = try b.createBlock();
        const base = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        try b.branch(n, step, base);
        b.switchToBlock(step);
        const prev = try b.call(other, .u64, &.{try b.sub(n, try b.constU64(1))});
        try b.ret(try b.add(n, prev));
        b.switchToBlock(base);
        try b.ret(n);
        _ = try module.addFunction(a, try b.finish());
    }
    var image = try compileModule(a, &module, .native);
    defer image.deinit(a);
    var full = try @import("module.zig").compileFullAbi(a, &module, .native);
    defer full.deinit(a);
    try std.testing.expectEqualSlices(u32, full.words.items, image.words.items);
    for (image.fn_frame_sizes.items) |size| try std.testing.expectEqual(32, size);
    if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
        try std.testing.expectEqual(528, try jit.runJitRaw(image.words.items, 32, 0, 0));
    }
}

test "native IPRA propagates x10 through a forward call chain" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    defer caller.deinit();
    caller.switchToBlock(try caller.createBlock());
    const live = try caller.param(0);
    try caller.ret(try caller.add(live, try caller.call(1, .u64, &.{})));
    _ = try module.addFunction(a, try caller.finish());

    var middle = try ssa.SsaBuilder.init(a, "middle", &.{}, .u64);
    defer middle.deinit();
    middle.switchToBlock(try middle.createBlock());
    try middle.ret(try middle.call(2, .u64, &.{ try middle.constU64(2), try middle.constU64(3) }));
    _ = try module.addFunction(a, try middle.finish());

    var leaf = try ssa.SsaBuilder.init(a, "leaf", &.{ .u64, .u64 }, .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.ret(try leaf.add(try leaf.param(0), try leaf.param(1)));
    _ = try module.addFunction(a, try leaf.finish());
    var image = try compileModule(a, &module, .native);
    defer image.deinit(a);
    const words = image.words.items[0 .. image.fn_byte_offsets.items[1] / 4];
    // x9 is local to middle, x10 and x11 are written only by leaf.
    try std.testing.expect(std.mem.findScalar(u32, words, enc.movReg(12, 0)) != null);
    try std.testing.expectEqual(16, image.fn_frame_sizes.items[0]);
    if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
        try std.testing.expectEqual(42, try jit.runJitRaw(image.words.items, 37, 0, 0));
    }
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

const Scalar = enum {
    cnt,
    ctz,
    abs,
    smin,
    smax,
    umin,
    umax,

    fn build(op: Scalar, b: *ssa.SsaBuilder) !ssa.ValueId {
        const x = try b.param(0);
        switch (op) {
            .cnt, .ctz => {
                // The portable countLimb lowering in sema/lower/methods/integer.zig.
                const mask = try b.constU64(std.math.maxInt(u64));
                var v = try b.bitAnd(x, mask);
                if (op == .ctz) v = try b.bitAnd(try b.bitXor(v, mask), try b.sub(v, try b.constU64(1)));
                v = try b.sub(v, try b.bitAnd(try b.lsr(v, try b.constU64(1)), try b.constU64(0x5555_5555_5555_5555)));
                const pairs = try b.constU64(0x3333_3333_3333_3333);
                v = try b.add(try b.bitAnd(v, pairs), try b.bitAnd(try b.lsr(v, try b.constU64(2)), pairs));
                v = try b.bitAnd(try b.add(v, try b.lsr(v, try b.constU64(4))), try b.constU64(0x0f0f_0f0f_0f0f_0f0f));
                return b.lsr(try b.mul(v, try b.constU64(0x0101_0101_0101_0101)), try b.constU64(56));
            },
            .abs => {
                const zero = try b.constU64(0);
                const neg = try b.sub(zero, x);
                return b.select(.u64, try b.cmp(.cmp_lt, x, zero), neg, x);
            },
            .smin, .smax, .umin, .umax => {
                const y = try b.param(1);
                const less = try b.cmp(if (op == .smin or op == .smax) .cmp_lt else .cmp_ult, x, y);
                const min = op == .smin or op == .umin;
                return b.select(.u64, less, if (min) x else y, if (min) y else x);
            },
        }
    }

    fn expected(op: Scalar, x: u64, y: u64) u64 {
        const sx: i64 = @bitCast(x);
        const sy: i64 = @bitCast(y);
        return switch (op) {
            .cnt => @popCount(x),
            .ctz => @ctz(x),
            .abs => @abs(sx),
            .smin => @bitCast(@min(sx, sy)),
            .smax => @bitCast(@max(sx, sy)),
            .umin => @min(x, y),
            .umax => @max(x, y),
        };
    }
};

test "CSSC Apple Silicon scalar lowering beats portable code and matches edge cases" {
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos or !enc.hasCssc()) return error.SkipZigTest;
    const a = std.testing.allocator;
    const cases = [_]u64{ 0, 1, 1 << 63, std.math.maxInt(i64), std.math.maxInt(u64), @bitCast(@as(i64, -42)) };
    for ([_]Scalar{ .cnt, .ctz, .abs, .smin, .smax, .umin, .umax }, [_]u32{ enc.cnt(0, 0), enc.ctz(0, 0), enc.abs(0, 0), enc.smin(0, 0, 0), enc.smax(0, 0, 0), enc.umin(0, 0, 0), enc.umax(0, 0, 0) }) |op, opcode| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, @tagName(op), &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try op.build(&b));
        _ = try module.addFunction(a, try b.finish());
        var native = try compileModule(a, &module, .native);
        defer native.deinit(a);
        var portable = blk: {
            enc.testDisableExtensions = true;
            defer enc.testDisableExtensions = false;
            break :blk try compileModule(a, &module, .native);
        };
        defer portable.deinit(a);
        const mask: u32 = if (op == .cnt or op == .ctz or op == .abs) 0xffff_fc00 else 0xffe0_fc00;
        for (native.words.items[0..native.code_words]) |word| {
            if (word & mask == opcode) break;
        } else return error.MissingScalarInstruction;
        try std.testing.expect(native.code_words < portable.code_words);
        for (cases, 0..) |x, i| {
            const y = cases[cases.len - i - 1];
            const expected = op.expected(x, y);
            try std.testing.expectEqual(expected, try jit.runJitRaw(portable.words.items, x, y, 0));
            try std.testing.expectEqual(expected, try jit.runJitRaw(native.words.items, x, y, 0));
        }
    }
}

test "HBC native bounds guard hints only the cold exit edge" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "guard", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const hot = try b.createBlock();
    const cold = try b.createBlock();
    const x = try b.param(0);
    try b.branch(try b.cmp(.cmp_ult, x, try b.constU64(7)), hot, cold);
    b.switchToBlock(hot);
    try b.ret(x);
    b.switchToBlock(cold);
    try b.ret(try b.syscall(1, &.{x}));
    _ = try module.addFunction(a, try b.finish());
    var out = try compileModule(a, &module, .native);
    defer out.deinit(a);
    for (out.words.items[0..out.code_words]) |word| {
        if (word & 0xff00_000f != enc.bCond(.cs, 0)) continue;
        return std.testing.expectEqual(enc.hasHbc(), word & 16 != 0);
    }
    return error.MissingLocalBranch;
}

test "HBC Apple Silicon executes both arms of BC.cond" {
    try std.testing.expectEqual(@as(u32, 0x5400_0072), enc.bcCond(.cs, 3));
    try std.testing.expectEqual(@as(u32, 0x54ff_fff1), enc.bcCond(.ne, -1));
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos or !enc.hasHbc()) return error.SkipZigTest;
    const words = [_]u32{ enc.cmpImm(0, 7), enc.bcCond(.cs, 3), enc.movReg(0, 1), enc.RET, enc.movReg(0, 2), enc.RET };
    try std.testing.expectEqual(11, try jit.runJitRaw(&words, 6, 11, 22));
    try std.testing.expectEqual(22, try jit.runJitRaw(&words, 7, 11, 22));
}

test "CSSC signed and unsigned immediate limits and W forms" {
    try std.testing.expectEqual(@as(u32, 0x5ac01c41), enc.cntW(1, 2));
    try std.testing.expectEqual(@as(u32, 0x5ac01841), enc.ctzW(1, 2));
    try std.testing.expectEqual(@as(u32, 0x5ac02041), enc.absW(1, 2));
    try std.testing.expectEqual(@as(u32, 0x11ca0041), enc.sminImmW(1, 2, -128));
    try std.testing.expectEqual(@as(u32, 0x11cffc41), enc.uminImmW(1, 2, 255));
    if (!enc.hasCssc()) return;
    for ([_]u32{ enc.sminImm(0, 0, -128), enc.smaxImm(0, 0, 127), enc.uminImm(0, 0, 255), enc.umaxImm(0, 0, 255) }, [_]u64{ 0, 0, 256, 1 }, [_]u64{ @bitCast(@as(i64, -128)), 127, 255, 255 }) |word, x, want| {
        try std.testing.expectEqual(want, try jit.runJitRaw(&.{ word, enc.RET }, x, 0, 0));
    }
}

test "native byte fill preserves bounds, stride and final induction value" {
    const native_jit = @import("../jit.zig");
    const a = std.testing.allocator;
    for ([_]u32{ 1, 2 }) |stride| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "fill", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const base = try b.param(0);
        try b.writeVar(0, entry, try b.param(1));
        const end = try b.param(2);
        const one = try b.constU64(1);
        const byte = try b.constU64(0x1ab);
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        try b.branch(try b.cmp(.cmp_ult, i, end), body, exit);
        b.switchToBlock(body);
        const addr = try b.gep(base, i, stride);
        try b.writeVar(0, body, try b.add(i, one));
        try b.store8(addr, byte, 0);
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(i);
        _ = try module.addFunction(a, try b.finish());
        _ = try @import("../../ir/opt.zig").optimizeFunc(a, &module.functions.items[0]);
        var image = try compileModule(a, &module, .native);
        defer image.deinit(a);
        try std.testing.expectEqual(stride == 1, std.mem.findScalar(u32, image.words.items, enc.cmpImm(@import("types.zig").SCR1, 8)) != null);
        if (!native_jit.Lazy.supported_host) continue;
        var arena = try native_jit.JitArena.load(a, &image);
        defer arena.deinit();
        for (0..9) |start| for (0..49) |limit| {
            var bytes: [100]u8 = @splat(0x55);
            var expected = bytes;
            for (start..@max(start, limit)) |j| expected[j * stride] = 0xab;
            try std.testing.expectEqual(@max(start, limit), try arena.call3(0, @intFromPtr(&bytes), start, limit));
            try std.testing.expectEqualSlices(u8, &expected, &bytes);
        };
    }
}
