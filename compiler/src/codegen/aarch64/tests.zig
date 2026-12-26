const native_jit = @import("../jit.zig");
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const Module = ssa.Module;
const aarch64 = @import("../aarch64.zig");
const compileModule = aarch64.compileModule;
const enc = aarch64.enc;
const SP = aarch64.SP;
const math = std.math;
const mem = std.mem;
const testing = std.testing;

comptime {
    _ = @import("tests/allocation.zig");
    _ = @import("tests/peephole.zig");
    _ = @import("tests/peephole_check.zig");
    _ = @import("tests/extensions.zig");
    _ = @import("tests/joined.zig");
    _ = @import("tests/operands.zig");
}

test "arm64 double spills move directly between the stack and scalar registers" {
    const t = testing;
    const types = @import("types.zig");
    const f: ssa.Function = .{ .name = "ratio" };
    const last: comptime_int = math.maxInt(u12);
    const Case = struct { mode: aarch64.CodegenMode, single: bool = false, far: bool = false };
    const cases = [_]Case{
        .{ .mode = .native },
        .{ .mode = .linux },
        .{ .mode = .native, .far = true },
        .{ .mode = .native, .single = true },
        .{ .mode = .sfi_aarch64_v1 },
    };
    var code: std.ArrayList(u32) = .empty;
    defer code.deinit(t.allocator);
    for (cases) |c| {
        code.clearRetainingCapacity();
        const slots = [_]types.Loc{
            .{ .tag = .spill, .val = 0 },
            .{ .tag = .spill, .val = if (c.far) 8 * (last + 1) else 8 * last },
            .{ .tag = .spill, .val = 16 },
        };
        try @import("arithmetic.zig").emitFloat(t.allocator, &code, &f, c.mode, &slots, 2, .{
            .op = .fp,
            .lhs = @fromBackingInt(0),
            .rhs = @fromBackingInt(1),
            .fp = .{ .op = .div, .bank = if (c.single) .s else .d },
        }, .zero);
        if (c.far or c.single or c.mode.isSfi()) {
            const transfer = enc.precision(enc.fmovGprToD(1, types.SCR1), c.single);
            try t.expect(mem.findScalar(u32, code.items, transfer) != null);
        } else {
            try t.expectEqualSlices(u32, &.{
                enc.ldrD(0, SP, 0),
                enc.ldrD(1, SP, last),
                enc.fdivD(0, 0, 1),
                enc.strD(0, SP, 2),
            }, code.items);
        }
    }
}

test "native parallel emission preserves function order and fuses carry and immediate masks" {
    const a = testing.allocator;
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
    var first = try compileModule(a, &module, .native, .native());
    defer first.deinit(a);
    var second = try compileModule(a, &module, .native, .native());
    defer second.deinit(a);
    try testing.expectEqualSlices(u32, first.words.items, second.words.items);
    const offsets = first.fn_byte_offsets.items;
    for (offsets, 0..) |start, i| {
        const end = if (i + 1 < offsets.len) offsets[i + 1] / 4 else first.code_words;
        var adc_count: usize = 0;
        var mask_count: usize = 0;
        for (first.words.items[start / 4 .. end]) |word| {
            if (word & 0xffe0_fc00 == 0x9a00_0000) adc_count += 1;
            if (word >> 10 == (0x9240_0000 >> 10) + i) mask_count += 1;
        }
        try testing.expectEqual(@as(usize, 1), adc_count);
        try testing.expectEqual(@as(usize, 1), mask_count);
    }
}

test "native frameless leaves extract across two registers in either shift order" {
    const a = testing.allocator;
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
    var out = try compileModule(a, &module, .native, .native());
    defer out.deinit(a);
    for (out.fn_byte_offsets.items, out.fn_frame_sizes.items) |offset, frame| {
        try testing.expectEqual(@as(u32, 0), frame);
        // The parameters are still where the caller left them: EXTR X0, X0, X1, #51. Then RET.
        try testing.expectEqualSlices(u32, &.{ 0x93c1_cc00, 0xd65f_03c0 }, out.words.items[offset / 4 ..][0..2]);
    }
}

test "native frames beyond 64 KiB preserve both SP immediate chunks and SFI limits" {
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "wide_frame", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const ptr = try b.stackAlloc(65552, 16);
    try b.store64(ptr, try b.constU64(42), 65536);
    try b.ret(try b.load64(ptr, 65536));
    _ = try module.addFunction(a, try b.finish());

    var out = try compileModule(a, &module, .native, .native());
    defer out.deinit(a);
    try testing.expectEqual(@as(u32, 65552), out.fn_frame_sizes.items[0]);
    const words = out.words.items;
    try testing.expectEqualSlices(u32, &.{ enc.subImm(SP, SP, 16, true), enc.subImm(SP, SP, 16, false) }, words[0..2]);
    try testing.expect(mem.indexOf(
        u32,
        words,
        &.{ enc.addImm(SP, SP, 16, true), enc.addImm(SP, SP, 16, false) },
    ) != null);
    try testing.expectError(error.FrameTooLarge, compileModule(a, &module, .sc_sfi_guard4g, .native()));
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
    const a = testing.allocator;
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
    var out = try compileModule(a, &module, .native, .native());
    defer out.deinit(a);
    const words = out.words.items[0..out.code_words];
    for (words, 0..) |word, i| {
        if (case == .compare) {
            if (word & 0xffff_fc1f != enc.cmpImm(0, 7)) continue;
            try testing.expectEqual(enc.bCond(.ge, 3), words[i + 1]);
        } else if (case == .small) {
            if (word & 0xffff_ffe0 != enc.cbz(0, 3)) continue;
            try testing.expect(words[i + 1] & 0xfc00_0000 != enc.b(0));
        } else {
            if (word & 0xffff_ffe0 != enc.cbz(0, 2)) continue;
            try testing.expectEqual(enc.b(2), words[i + 1]);
            try testing.expectEqual(enc.b(0), words[i + 2] & 0xfc00_0000);
        }
        return;
    }
    return error.MissingLocalBranch;
}

test "logical immediates cover all 5334 distinct DecodeBitMasks values" {
    const all: u64 = math.maxInt(u64);
    for ([_]u64{ 0, all, 0x1234_5678, 0x8000_0000_0000_0005 }) |invalid|
        try testing.expect(enc.encodeLogicalImm64(invalid) == null);
    var size: usize = 2;
    while (size <= 64) : (size *= 2) {
        const repeat = all / (all >> @intCast(64 - size));
        for (1..size) |width| {
            const run = (@as(u64, 1) << @intCast(width)) - 1;
            for (0..size) |rotation| {
                const value = math.rotr(u64, run * repeat, rotation);
                const imm = enc.encodeLogicalImm64(value) orelse return error.MissingLogicalImmediate;
                // Highest set bit of N:NOT(imms) determines element size.
                const selector = (@as(u7, imm.n) << 6) | ~imm.imms;
                const decoded_size = @as(usize, 64) >> @clz(selector);
                try testing.expectEqual(size, decoded_size);
                try testing.expectEqual(width - 1, imm.imms & (size - 1));
                try testing.expectEqual(rotation, imm.immr & (size - 1));
            }
        }
    }
}

fn expectWord(words: []const u32, mask: u32, expected: u32) !void {
    for (words) |word| if (word & mask == expected) return;
    return error.MissingInstruction;
}

test "native select materializes a compare mask with CSETM" {
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "mask", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const ones = try b.constU64(math.maxInt(u64));
    const zero = try b.constU64(0);
    const cond = try b.cmp(.cmp_eq, x, y);
    try b.ret(try b.select(.u64, cond, ones, zero));
    _ = try module.addFunction(a, try b.finish());
    var out = try compileModule(a, &module, .native, .native());
    defer out.deinit(a);
    try expectWord(out.words.items, 0xffff_ffe0, 0xda9f_13e0);
}

test "native unaligned, indexed and zero memory operations" {
    const a = testing.allocator;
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
    var out = try compileModule(a, &module, .native, .native());
    defer out.deinit(a);
    const words = out.words.items;
    try expectWord(words, 0xffe0_fc00, 0xf860_7800);
    try expectWord(words, 0xffff_fc00, 0xf800_3000);
    try expectWord(words, 0xffff_fc1f, 0xf900_081f);
    try expectWord(words, 0xffff_fc00, 0xf840_5000);
}

test "native UBFX and shifted ORR absorb single-use shifts" {
    const a = testing.allocator;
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
    var out = try compileModule(a, &module, .native, .native());
    defer out.deinit(a);
    try expectWord(out.words.items, 0xffff_fc00, 0xd347_2c00);
    try expectWord(out.words.items, 0xffe0_fc00, 0xaa00_2400);
}

test "native complements and same-source shifted operands take one instruction" {
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    const cases = enum { complement, sub_right, sub_left, or_right, or_left };
    for ([_]cases{ .complement, .sub_right, .sub_left, .or_right, .or_left }) |op| {
        var b = try ssa.SsaBuilder.init(a, "unary", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        try b.ret(switch (op) {
            .complement => try b.bitXor(x, try b.constU64(math.maxInt(u64))),
            .sub_right => try b.sub(x, try b.lsr(x, try b.constU64(7))),
            .sub_left => try b.sub(x, try b.shl(x, try b.constU64(7))),
            .or_right => try b.bitOr(x, try b.lsr(x, try b.constU64(8))),
            .or_left => try b.bitOr(x, try b.shl(x, try b.constU64(8))),
        });
        _ = try module.addFunction(a, try b.finish());
    }
    var out = try compileModule(a, &module, .native, .native());
    defer out.deinit(a);
    const expected = [_]u32{
        0xaa20_03e0,
        enc.subRegShift(0, 0, 0, .lsr, 7),
        enc.subRegShift(0, 0, 0, .lsl, 7),
        enc.orrRegShift(0, 0, 0, .lsr, 8),
        enc.orrRegShift(0, 0, 0, .lsl, 8),
    };
    for (out.fn_byte_offsets.items, expected) |offset, word| {
        // The parameter arrives and the result leaves in X0, so nothing moves.
        try testing.expectEqualSlices(u32, &.{ word, 0xd65f_03c0 }, out.words.items[offset / 4 ..][0..2]);
    }
}

test "native byte fill preserves bounds, stride and final induction value" {
    const a = testing.allocator;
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
        // Bytes next to each other are written sixteen at a time, others not.
        try testing.expectEqual(
            stride == 1,
            mem.findScalar(ssa.Op, module.functions.items[0].insts.items(.op), .store128) != null,
        );
        var image = try compileModule(a, &module, .native, .native());
        defer image.deinit(a);
        if (!native_jit.Lazy.supported_host) continue;
        var arena = try native_jit.JitArena.load(a, &image);
        defer arena.deinit();
        for (0..9) |start| {
            for (0..49) |limit| {
                var bytes: [100]u8 = @splat(0x55);
                var expected = bytes;
                for (start..@max(start, limit)) |j| expected[j * stride] = 0xab;
                try testing.expectEqual(@max(start, limit), try arena.call3(0, @intFromPtr(&bytes), start, limit));
                try testing.expectEqualSlices(u8, &expected, &bytes);
            }
        }
    }
}

test "native MFunc schedules a bit field across an add only with a live source" {
    const mir = @import("../mfunc.zig");
    const selection = @import("selection.zig");
    const regalloc = @import("regalloc.zig");
    const t = testing;
    for ([_]bool{ false, true }) |live| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "field", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const mask = try b.constU64(31);
        const shifted = try b.lsr(x, try b.constU64(7));
        const gap = try b.add(x, y);
        const field = try b.bitAnd(shifted, mask);
        try b.ret(try b.add(try b.add(gap, field), if (live) x else y));
        const f = try b.finish();
        const alloc = try regalloc.allocate(a, &f, .native, null);
        const ops = f.insts.items(.op);
        const shift: u32 = @intCast(mem.findScalar(ssa.Op, ops, .lsr).?);
        const use: u32 = @intCast(mem.findScalar(ssa.Op, ops, .bit_and).?);
        const source = f.insts.items(.lhs)[shift];
        const body = f.blocks.items[0];
        var m = try mir.MFunc.init(t.allocator, f.blocks.items);
        defer m.deinit(t.allocator);
        if (!live) alloc.locs[shift + 1] = alloc.locs[source];
        selection.block(&m, &f, alloc, &.{}, &.{}, body.inst_start + 1, body.inst_end);
        try t.expectEqual(mir.Op.add, m.op(shift + 1));
        if (live) {
            try t.expectEqual(mir.Op.folded, m.op(shift));
            const inst = m.get(use);
            try t.expectEqual(mir.Op.ubfx, inst.op);
            try t.expectEqual(source, inst.rhs.id());
            try t.expectEqual(7, inst.shift.amount);
            try t.expectEqual(11, inst.field_end);
        } else {
            try t.expectEqual(mir.Op.expand, m.op(shift));
            try t.expectEqual(mir.Op.expand, m.op(use));
        }
        m.begin(0, 1);
        try t.expectEqual(mir.Op.expand, m.get(0).op);
    }
}

test "unsigned wrap comparisons become ADDS ADCS ADC even for overlapping output" {
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "limbs", &.{ .ptr, .ptr }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const src = try b.param(0);
    const dst = try b.param(1);
    var v: [6]ssa.ValueId = undefined;
    for (&v, 0..) |*id, k| id.* = try b.load64(src, @intCast(k * 8));
    const lo = try b.add(v[0], v[3]);
    const c = try b.cmp(.cmp_ult, lo, v[3]);
    const p = try b.add(v[1], v[4]);
    const a1 = try b.cmp(.cmp_ult, p, v[1]);
    const mid = try b.add(p, c);
    const a2 = try b.cmp(.cmp_ult, mid, p);
    const carry = try b.bitOr(a1, a2);
    const hi = try b.add(try b.add(v[2], v[5]), carry);
    try b.store64(dst, lo, 0);
    try b.store64(dst, mid, 8);
    try b.ret(hi);
    _ = try module.addFunction(a, try b.finish());
    var image = try compileModule(a, &module, .native, .{});
    defer image.deinit(a);
    var counts = [_]u32{ 0, 0, 0 };
    for (image.words.items[0..image.code_words]) |word| {
        for ([_]u32{ enc.addsReg(0, 0, 0), enc.adcsReg(0, 0, 0), enc.adcReg(0, 0, 0) }, 0..) |op, k| {
            if (word & 0xffe0_fc00 == op) counts[k] += 1;
        }
    }
    try testing.expectEqualSlices(u32, &.{ 1, 1, 1 }, &counts);
    const builtin = @import("builtin");
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return;
    var arena = try native_jit.JitArena.load(a, &image);
    defer arena.deinit();
    const run = try arena.getFn(*const fn ([*]u64, [*]u64) callconv(.c) u64, 0);
    var seed: u64 = 17;
    for (0..512) |k| {
        var words: [6]u64 = undefined;
        for (&words, 0..) |*w, bit| {
            seed = seed *% 6364136223846793005 +% 1;
            w.* = if (k < 64) 0 -% @as(u64, @intCast((k >> @intCast(bit)) & 1)) else seed;
        }
        var expected: [3]u64 = undefined;
        var wide: u128 = 0;
        for (&expected, 0..) |*w, j| {
            wide = @as(u128, words[j]) + words[j + 3] + (wide >> 64);
            w.* = @truncate(wide);
        }
        const off = k % 5;
        const got = run(&words, words[off..].ptr);
        try testing.expectEqualSlices(u64, expected[0..2], words[off..][0..2]);
        try testing.expectEqual(expected[2], got);
    }
}

test "DSE split overwrite emits the same words as writing fresh storage" {
    const a = testing.allocator;
    var reference: std.ArrayList(u32) = .empty;
    defer reference.deinit(a);
    for ([_]bool{ false, true }) |fill| {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "fresh", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const x = try b.param(1);
        if (fill) try b.store64(p, try b.constU64(0), 0);
        try b.store32(p, x, 0);
        try b.store32(p, x, 4);
        try b.ret(x);
        const id = try module.addFunction(a, try b.finish());
        const f = &module.functions.items[id];
        const changed = @import("../../ir/opt.zig").testing.forwardStores(f, .{ .words = &.{}, .bit_len = 0 }, &.{});
        try testing.expectEqual(fill, changed);
        var out = try compileModule(a, &module, .native, .native());
        defer out.deinit(a);
        if (fill) {
            try testing.expectEqualSlices(u32, reference.items, out.words.items);
        } else {
            try reference.appendSlice(a, out.words.items);
        }
    }
}

test "native become undoes the frame and jumps to its callee, direct or through x17" {
    const a = testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    // 0 and 2 give their arguments swapped to 1, which subtracts. 2 calls through a pointer.
    for (0..3) |k| {
        var b = try ssa.SsaBuilder.init(a, "f", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        switch (k) {
            0 => try b.tailRet(try b.call(1, .u64, &.{ y, x })),
            1 => try b.ret(try b.sub(x, y)),
            else => try b.tailRet(try b.callIndirect(try b.fnPtr(1), .u64, &.{ y, x })),
        }
        _ = try module.addFunction(a, try b.finish());
    }
    var out = try compileModule(a, &module, .native, .native());
    defer out.deinit(a);
    const offsets = out.fn_byte_offsets.items;
    const target = offsets[1] / 4;
    for ([_]usize{ 0, 2 }) |k| {
        const start = offsets[k] / 4;
        const end = if (k + 1 < offsets.len) offsets[k + 1] / 4 else out.code_words;
        var jumps: usize = 0;
        for (out.words.items[start..end], start..) |w, pc| {
            // Neither a call that comes back nor a return.
            try testing.expect(w >> 26 != 0b100101 and w & 0xfffffc1f != 0xd63f0000 and w != enc.RET);
            if (w == enc.b(@intCast(@as(i64, target) - @as(i64, @intCast(pc)))) or w == enc.br(17)) jumps += 1;
        }
        try testing.expectEqual(1, jumps);
    }
    if (@import("builtin").cpu.arch == .aarch64 and @import("builtin").os.tag.isDarwin()) {
        try testing.expectEqual(5, try @import("../tier0_aarch64.zig").runJitRaw(out.words.items, 3, 8, 0));
    }
}
