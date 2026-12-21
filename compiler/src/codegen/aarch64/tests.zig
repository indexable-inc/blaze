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
    const masks = [_]regalloc.Clobbers{.{ .gpr = 1 << 9, .fpr = 0 }};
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
