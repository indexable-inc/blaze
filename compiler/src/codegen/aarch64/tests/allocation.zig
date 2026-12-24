const std = @import("std");
const ssa = @import("../../../ir/ssa/mod.zig");
const Module = ssa.Module;
const aarch64 = @import("../../aarch64.zig");
const compileModule = aarch64.compileModule;
const enc = aarch64.enc;
const jit = @import("../../tier0_aarch64.zig");
const builtin = @import("builtin");

const regalloc = @import("../regalloc.zig");

fn expectNativeAllocation(scratch: std.mem.Allocator, func: *const ssa.Function, path: enum { forward, general }) !regalloc.Allocation {
    try std.testing.expectEqual(path == .forward, (try regalloc.tryForward(scratch, func, &.{})) != null);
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
        errdefer std.debug.print("register pressure width {d}\n", .{width});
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
        const alloc = try expectNativeAllocation(a, &func, if (width < 26) .forward else .general);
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
    _ = try expectNativeAllocation(a, &func, .forward);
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
    const alloc = try expectNativeAllocation(a, &func, .forward);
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
    _ = try expectNativeAllocation(a, &func, .general);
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
        // The sum in between is neither an argument nor a result, so it goes to the first free register.
        try leaf.ret(if (writes_x9) try leaf.sub(try leaf.add(try leaf.param(0), try leaf.constU64(1)), try leaf.constU64(1)) else try leaf.constU64(3));
        _ = try module.addFunction(a, try leaf.finish());

        var image = try compileModule(a, &module, .native, .native());
        defer image.deinit(a);
        var full = try @import("../module.zig").compileFullAbi(a, &module, .native, .native());
        defer full.deinit(a);
        const target = image.fn_byte_offsets.items[1] / 4;
        const words = image.words.items[0..target];
        const baseline = full.words.items[0 .. full.fn_byte_offsets.items[1] / 4];
        const mask = @import("../../fn_summary.zig").computeArm64ClobberMask(image.words.items[target..]);
        try std.testing.expectEqual(@as(u32, if (writes_x9) 0x201 else 1), mask);
        if (!writes_x9) {
            // Exercise a two-register leaf independently of the SSA emitter's
            // preference for x9 as its first temporary.
            const helper = [_]u32{ enc.movz(1, 3, 0), enc.movReg(0, 1), enc.RET };
            const helper_mask = @import("../../fn_summary.zig").computeArm64ClobberMask(&helper);
            try std.testing.expectEqual(3, helper_mask);
            const types = @import("../types.zig");
            var arena = std.heap.ArenaAllocator.init(a);
            defer arena.deinit();
            const tmp = arena.allocator();
            var code: std.ArrayListUnmanaged(u32) = .empty;
            var calls: std.ArrayListUnmanaged(types.CallPatch) = .empty;
            var addresses: std.ArrayListUnmanaged(types.FnAddrPatch) = .empty;
            var rodata: std.ArrayListUnmanaged(types.RodataPatch) = .empty;
            var globals: std.ArrayListUnmanaged(types.GlobalPatch) = .empty;
            var externs: std.ArrayListUnmanaged(types.ExternPatch) = .empty;
            var unwind: types.Unwind = .{};
            const frame = try @import("../function.zig").compileFunction(tmp, tmp, tmp, &module.functions.items[0], .native, .native(), &.{ 0, helper_mask }, &code, &calls, &addresses, &rodata, &globals, &externs, &unwind, null);
            try std.testing.expectEqual(16, frame);
            try std.testing.expectEqual(1, calls.items.len);
            const pc = calls.items[0].word_idx;
            code.items[pc] = enc.bl(@intCast(code.items.len - pc));
            const kept = stackTraffic(code.items);
            try std.testing.expectEqual(1, kept.loads);
            try std.testing.expectEqual(1, kept.stores);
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
    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
    var full = try @import("../module.zig").compileFullAbi(a, &module, .native, .native());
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
    const x = try leaf.param(0);
    const y = try leaf.param(1);
    // Both parameters are read again after the sum and the difference, which so need registers of their own.
    const both = try leaf.mul(try leaf.add(x, y), try leaf.sub(y, x));
    try leaf.ret(try leaf.add(both, try leaf.mul(x, y)));
    _ = try module.addFunction(a, try leaf.finish());
    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
    const starts = image.fn_byte_offsets.items;
    // The caller keeps its value across the call in the first free register that nothing below it writes.
    var written: u32 = 0;
    const below = @import("../regalloc_decode.zig").Decoder{ .words = image.words.items[starts[1] / 4 .. image.code_words] };
    for (0..below.words.len) |at| if (below.decode(@intCast(at))) |step| {
        if (step.rd < 32) written |= @as(u32, 1) << @intCast(step.rd);
    };
    var home: u5 = 9;
    while (written >> home & 1 == 1) home += 1;
    try std.testing.expect(home > 10);
    try std.testing.expect(std.mem.findScalar(u32, image.words.items[0 .. starts[1] / 4], enc.movReg(home, 0)) != null);
    try std.testing.expectEqual(16, image.fn_frame_sizes.items[0]);
    if (builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin()) {
        try std.testing.expectEqual(37 + 11, try jit.runJitRaw(image.words.items, 37, 0, 0));
    }
}

test "native IPRA keeps the result of a call to a function that never returns" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "never", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.trap();
        _ = try module.addFunction(a, try b.finish());
    }
    {
        var b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const r = try b.call(0, .u64, &.{});
        try b.ret(try b.add(r, try b.mul(x, r)));
        _ = try module.addFunction(a, try b.finish());
    }
    // The allocation check judges every function that a test compiles.
    var code = try compileModule(a, &module, .native, .native());
    code.deinit(a);
}

test "native regalloc hoists non-immediate loop constants into GP registers and keeps immediates remat" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "hoist", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    const seed = try b.param(1);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const step = try b.constU64(0x4000000);
    const mix = try b.constU64(0xa282_ead8_f0f0_f0f1);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, seed);
    try b.jump(loop);
    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const acc = try b.readVar(1, loop);
    const acc1 = try b.add(acc, step);
    const acc2 = try b.bitXor(acc1, mix);
    const next = try b.sub(i, one);
    try b.writeVar(0, loop, next);
    try b.writeVar(1, loop, acc2);
    try b.branch(try b.cmp(.cmp_ne, next, zero), loop, exit);
    b.switchToBlock(exit);
    try b.ret(acc2);
    const func = try b.finish();
    _ = try module.addFunction(a, func);
    const f = &module.functions.items[0];

    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const alloc = try regalloc.allocate(arena.allocator(), f, .native, &.{});
    var seen_hoisted: usize = 0;
    for (f.insts.items(.op), alloc.locs, 0..) |op, loc, idx| {
        if (op != .const_u64) continue;
        const val = f.constValueAt(@intCast(idx));
        if (val == 0 or val == 1) {
            try std.testing.expectEqual(.remat, loc.tag);
        } else {
            try std.testing.expectEqual(.reg, loc.tag);
            seen_hoisted += 1;
        }
    }
    try std.testing.expectEqual(@as(usize, 2), seen_hoisted);

    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
    const words = image.words.items[0..image.code_words];
    // Find the loop's backward branch; no MOVK may appear inside the loop body.
    var back_pc: usize = 0;
    var target_pc: usize = 0;
    for (words, 0..) |w, pc| {
        const delta: i32 = if (w >> 26 == 0b000101)
            (@as(i32, @bitCast(w)) << 6) >> 6
        else if (w & 0x7e00_0000 == 0x3400_0000 or w >> 24 == 0x54)
            (@as(i32, @bitCast(w)) << 8) >> 13
        else
            continue;
        if (delta < 0) {
            back_pc = pc;
            target_pc = @intCast(@as(i64, @intCast(pc)) + delta);
            break;
        }
    }
    try std.testing.expect(back_pc > target_pc);
    for (words[target_pc..back_pc]) |w| {
        try std.testing.expect(w & 0xff80_0000 != 0xf280_0000);
    }
}

test "native regalloc evicts hoisted loop constants back to remat under pressure and never spills them" {
    const a = std.testing.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    const params: [26]ssa.IrType = @splat(.u64);
    var b = try ssa.SsaBuilder.init(a, "evict_const", &params, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    var vals: [26]ssa.ValueId = undefined;
    for (&vals, 0..) |*v, idx| v.* = try b.param(@intCast(idx));
    const c1 = try b.constU64(0x1234_5678_9abc_def1);
    const c2 = try b.constU64(0xfedc_ba98_7654_3211);
    const c3 = try b.constU64(0x3fff_ffff_d300_0001);
    try b.writeVar(0, entry, vals[0]);
    try b.writeVar(1, entry, vals[1]);
    try b.jump(loop);
    b.switchToBlock(loop);
    const cnt = try b.readVar(0, loop);
    var acc = try b.readVar(1, loop);
    for (vals[2..]) |v| acc = try b.add(acc, v);
    acc = try b.bitXor(acc, c1);
    acc = try b.add(acc, c2);
    acc = try b.bitXor(acc, c3);
    const next = try b.sub(cnt, try b.constU64(1));
    try b.writeVar(0, loop, next);
    try b.writeVar(1, loop, acc);
    try b.branch(next, loop, exit);
    b.switchToBlock(exit);
    try b.ret(acc);
    const func = try b.finish();
    _ = try module.addFunction(a, func);
    const f = &module.functions.items[0];

    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const alloc = try regalloc.allocate(arena.allocator(), f, .native, &.{});
    for (f.insts.items(.op), alloc.locs) |op, loc| {
        if (op == .const_u64) try std.testing.expect(loc.tag != .spill);
    }
    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
}

test "native regalloc keeps multi-word constants hoisted over 1-word constants and coalesces single-block backedges" {
    const t = std.testing;
    const a = t.allocator;
    // 1. Multi-word constant materialization cost wins register eviction over 1-word constant.
    {
        var module: Module = .{};
        defer module.deinit(a);
        const params: [21]ssa.IrType = @splat(.u64);
        var b = try ssa.SsaBuilder.init(a, "const_cost", &params, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        var vals: [21]ssa.ValueId = undefined;
        for (&vals, 0..) |*v, idx| v.* = try b.param(@intCast(idx));
        const cheap = try b.constU64(60);
        const cheap2 = try b.constU64(100);
        const magic = try b.constU64(0x44b8_2fa0_9b5a_52cc);
        try b.writeVar(0, entry, vals[0]);
        try b.writeVar(1, entry, vals[1]);
        try b.jump(head);
        b.switchToBlock(head);
        const cnt = try b.readVar(0, head);
        var acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, cnt, vals[2]), body, exit);
        b.switchToBlock(body);
        for (vals[3..]) |v| acc = try b.add(acc, v);
        acc = try b.mul(acc, cheap);
        acc = try b.mul(acc, cheap2);
        acc = try b.umulh(acc, magic);
        try b.writeVar(0, body, try b.add(cnt, try b.constU64(1)));
        try b.writeVar(1, body, acc);
        try b.jump(head);
        b.switchToBlock(exit);
        try b.sealBlock(head);
        try b.ret(try b.readVar(1, exit));
        _ = try module.addFunction(a, try b.finish());
        const f = &module.functions.items[0];
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const alloc = try regalloc.allocate(arena.allocator(), f, .native, &.{});
        try t.expectEqual(.reg, alloc.locs[magic].tag);
        try t.expect(alloc.locs[cheap].tag == .remat or alloc.locs[cheap2].tag == .remat);
        var image = try compileModule(a, &module, .native, .native());
        defer image.deinit(a);
    }
    // 2. Single-block backedge phi coalescing keeps acc update in the phi's register even when read at exit.
    {
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "backedge_coalesce", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const next_acc = try b.add(acc, i);
        const next_i = try b.add(i, try b.constU64(1));
        try b.writeVar(1, body, next_acc);
        try b.writeVar(0, body, next_i);
        try b.jump(head);
        b.switchToBlock(exit);
        try b.sealBlock(head);
        try b.ret(try b.readVar(1, exit));
        _ = try module.addFunction(a, try b.finish());
        const f = &module.functions.items[0];
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const alloc = try regalloc.allocate(arena.allocator(), f, .native, &.{});
        const hblk = f.blocks.items[1];
        var pid = hblk.inst_start + 1;
        var checked: usize = 0;
        while (pid < hblk.inst_end and f.insts.items(.op)[pid] == .phi) : (pid += 1) {
            for (f.phiArgsOf(pid)) |inc| {
                if (inc.block == 2) {
                    try t.expectEqual(.reg, alloc.locs[pid].tag);
                    try t.expectEqual(alloc.locs[pid], alloc.locs[inc.value]);
                    checked += 1;
                }
            }
        }
        try t.expectEqual(@as(usize, 2), checked);
        var image = try compileModule(a, &module, .native, .native());
        defer image.deinit(a);
    }
}

test "a counter and its next value share a register unless one is alive where the other is made" {
    const t = std.testing;
    const a = t.allocator;
    const Case = enum { two_ways_out, old_value_behind_the_loop, old_value_in_the_turn, two_ways_back };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("{t}\n", .{case});
        var module: Module = .{};
        defer module.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "count", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const on = try b.createBlock();
        const again = try b.createBlock();
        const hit = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const x = try b.param(2);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
        b.switchToBlock(body);
        const byte = try b.load8(try b.gep(p, i, 1), 0);
        try b.branch(try b.cmp(.cmp_eq, byte, x), hit, on);
        b.switchToBlock(on);
        const next = try b.add(i, try b.constU64(1));
        // The byte behind is the next one to look at if it is even, and else the one after it.
        const old = if (case == .old_value_in_the_turn) try b.load8(try b.gep(p, i, 1), 0) else byte;
        try b.writeVar(0, on, next);
        const far = try b.add(next, try b.constU64(1));
        if (case == .two_ways_back) {
            try b.branch(try b.cmp(.cmp_eq, try b.bitAnd(byte, try b.constU64(1)), try b.constU64(0)), head, again);
        } else if (case == .old_value_behind_the_loop) {
            try b.branch(try b.cmp(.cmp_eq, old, try b.constU64(7)), hit, again);
        } else try b.branch(try b.cmp(.cmp_eq, old, try b.constU64(7)), done, again);
        b.switchToBlock(again);
        try b.writeVar(0, again, if (case == .two_ways_back) far else next);
        try b.jump(head);
        b.switchToBlock(hit);
        try b.ret(try b.add(i, try b.constU64(100)));
        b.switchToBlock(done);
        try b.ret(try b.readVar(0, done));
        _ = try module.addFunction(a, try b.finish());
        const f = &module.functions.items[0];
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const alloc = try regalloc.allocate(arena.allocator(), f, .native, &.{});
        const phi = f.blocks.items[head].inst_start + 1;
        var shared: usize = 0;
        for (f.phiArgsOf(phi)) |inc| shared += @intFromBool(inc.block != entry and std.meta.eql(alloc.locs[phi], alloc.locs[inc.value]));
        try t.expectEqual(@as(usize, if (case == .two_ways_out or case == .two_ways_back) 1 else 0), shared);
        // The check of the allocation reads this code.
        var image = try compileModule(a, &module, .native, .native());
        defer image.deinit(a);
        if (builtin.cpu.arch != .aarch64 or builtin.os.tag == .windows or !@import("../../executable_memory.zig").live) continue;
        const code = try jit.loadJitBytes(std.mem.sliceAsBytes(image.words.items));
        defer @import("../../../fast/os_fast.zig").unmapPages(code);
        const bytes = [_]u8{ 2, 4, 5, 6, 3, 9, 8, 7, 2, 1 };
        for (0..bytes.len + 1) |size| for ([_]u64{ 1, 2, 3, 8, 77 }) |want| {
            var at: usize = 0;
            const expected: u64 = while (at < size) {
                if (bytes[at] == want) break at + 100;
                const seven = bytes[at] == 7;
                if (case == .old_value_behind_the_loop and seven) break at + 100;
                at += 1;
                if (case == .two_ways_back) at += bytes[at - 1] & 1 else if (seven) break at;
            } else at;
            const run: *const fn ([*]const u8, u64, u64) callconv(.c) u64 = @ptrCast(code.ptr);
            try t.expectEqual(expected, run(&bytes, size, want));
        };
    }
}

test "vectors that have registers cost a leaf function no frame and leave its words where they are" {
    const t = std.testing;
    const a = t.allocator;
    var module: Module = .{};
    defer module.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "sum", &.{ .ptr, .ptr, .ptr, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    var params: [6]ssa.ValueId = undefined;
    for (&params, 0..) |*v, i| v.* = try b.param(@intCast(i));
    try b.writeVar(0, entry, params[0]);
    try b.writeVar(1, entry, try b.load128(.u64x2, params[2], 0));
    try b.jump(head);
    b.switchToBlock(head);
    const p = try b.readVar(0, head);
    const sum = try b.v128(.vadd_u64x2, try b.readVar(1, head), try b.load128(.u64x2, p, 0));
    const next = try b.gep(p, try b.constU64(2), 8);
    try b.writeVar(0, head, next);
    try b.writeVar(1, head, sum);
    try b.branch(try b.cmp(.cmp_ult, next, params[1]), head, done);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.store128(params[2], sum, 0);
    try b.ret(try b.add(params[3], try b.mul(params[4], params[5])));
    _ = try module.addFunction(a, try b.finish());
    var image = try compileModule(a, &module, .native, .native());
    defer image.deinit(a);
    try t.expectEqual(@as(u32, 0), image.fn_frame_sizes.items[0]);
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag == .windows or !@import("../../executable_memory.zig").live) return;
    const code = try jit.loadJitBytes(std.mem.sliceAsBytes(image.words.items));
    defer @import("../../../fast/os_fast.zig").unmapPages(code);
    const input = [_]u64{ 1, 10, 2, 20, 3, 30, 4, 40 };
    var total = [_]u64{ 100, 1000 };
    const run: *const fn ([*]const u64, [*]const u64, *[2]u64, u64, u64, u64) callconv(.c) u64 = @ptrCast(code.ptr);
    try t.expectEqual(@as(u64, 7 + 5 * 3), run(&input, input[input.len..].ptr, &total, 7, 5, 3));
    try t.expectEqual([2]u64{ 110, 1100 }, total);
}

test "tail cycle changes arity, swaps possibly overlapping pointers and emits no calls" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    const types = [_]ssa.IrType{ .u64, .ptr, .ptr, .u64 };
    for (0..2) |id| {
        var b = try ssa.SsaBuilder.init(a, "state", types[0 .. 3 + id], .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const step = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const p = try b.param(1);
        const q = try b.param(2);
        const delta = if (id == 0) try b.constU64(1) else try b.param(3);
        try b.branch(n, step, done);
        b.switchToBlock(step);
        const sum = try b.add(try b.load64(p, 0), delta);
        try b.store64(q, sum, 0);
        const args = [_]ssa.ValueId{ try b.sub(n, try b.constU64(1)), q, p, sum };
        const join = try b.createBlock();
        try b.writeVar(0, step, try b.call(@intCast(1 - id), .u64, args[0 .. 4 - id]));
        try b.jump(join);
        b.switchToBlock(done);
        try b.writeVar(0, done, try b.load64(p, 0));
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));
        _ = try m.addFunction(a, try b.finish());
    }
    var old = try compileModule(a, &m, .native, .native());
    defer old.deinit(a);
    const opt = @import("../../../ir/opt.zig");
    _ = try opt.optimizeModule(a, &m);
    try ssa.validateModule(a, &m);
    var new = try compileModule(a, &m, .native, .native());
    defer new.deinit(a);
    for (new.words.items) |word| try std.testing.expect(word & 0xfc00_0000 != 0x9400_0000);
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return;
    var seed: u64 = 1;
    for (0..40) |i| {
        seed = seed *% 6364136223846793005 +% 1;
        const n: u64 = if (i < 4) @intCast(i) else seed >> 56;
        for (0..2) |offset| {
            var x = [_]u64{ seed, ~seed };
            var y = x;
            const expected = try jit.runJitRaw(old.words.items, n, @intFromPtr(&x[0]), @intFromPtr(&x[offset]));
            try std.testing.expectEqual(expected, try jit.runJitRaw(new.words.items, n, @intFromPtr(&y[0]), @intFromPtr(&y[offset])));
            try std.testing.expectEqualSlices(u64, &x, &y);
        }
    }
}

test "dispatch on an incoming selector branches separately in both handlers" {
    const a = std.testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "handlers", &.{ .ptr, .ptr, .ptr }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const counter = try b.param(0);
    const src = try b.param(1);
    const dst = try b.param(2);
    try b.writeVar(0, entry, try b.load64(src, 0));
    try b.jump(head);
    b.switchToBlock(head);
    try b.branch(try b.readVar(0, head), left, right);
    for ([_]ssa.BlockId{ left, right }, 1..) |arm, delta| {
        const more = try b.createBlock();
        b.switchToBlock(arm);
        const n = try b.load64(counter, 0);
        try b.branch(n, more, done);
        b.switchToBlock(more);
        try b.store64(counter, try b.sub(n, try b.constU64(1)), 0);
        try b.store64(dst, try b.add(try b.load64(src, 0), try b.constU64(delta)), 0);
        try b.writeVar(0, more, try b.load64(src, 0));
        try b.jump(head);
    }
    b.switchToBlock(done);
    try b.ret(try b.load64(dst, 0));
    _ = try m.addFunction(a, try b.finish());
    var old = try compileModule(a, &m, .native, .native());
    defer old.deinit(a);
    try std.testing.expect(try @import("../../../ir/opt.zig").testing.distributeDispatch(a, &m.functions.items[0]));
    try ssa.validateModule(a, &m);
    var new = try compileModule(a, &m, .native, .native());
    defer new.deinit(a);
    var sites: usize = 0;
    for (new.words.items) |word| {
        if (word & 0x7e00_0000 == 0x3400_0000 or word & 0xff00_0000 == 0x5400_0000) sites += 1;
    }
    try std.testing.expect(sites >= 5);
    if (builtin.cpu.arch != .aarch64 or !builtin.os.tag.isDarwin()) return;
    var seed: u64 = 1;
    for (0..32) |i| {
        seed = seed *% 6364136223846793005 +% 1;
        for (1..3) |offset| {
            var x = [_]u64{ if (i < 3) i else seed >> 56, if (i < 3) 0 else seed, ~seed };
            var y = x;
            const expected = try jit.runJitRaw(old.words.items, @intFromPtr(&x[0]), @intFromPtr(&x[1]), @intFromPtr(&x[offset]));
            try std.testing.expectEqual(expected, try jit.runJitRaw(new.words.items, @intFromPtr(&y[0]), @intFromPtr(&y[1]), @intFromPtr(&y[offset])));
            try std.testing.expectEqualSlices(u64, &x, &y);
        }
    }
}
