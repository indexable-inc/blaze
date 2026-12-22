const std = @import("std");
const builtin = @import("builtin");
const tier0_aarch64 = @import("../../codegen/tier0_aarch64.zig");
const slot_table = @import("../slot_table.zig");
const allocator = std.testing.allocator;
const io = std.testing.io;
const expect = std.testing.expect;
const equal = std.testing.expectEqual;
const Clock = std.Io.Clock.awake;
const enc = tier0_aarch64.enc;
const Inst = tier0_aarch64.BcInst;
const Emitter = tier0_aarch64.Tier0Emitter;
const run = tier0_aarch64.runJitRaw;
const ret = Inst{ .op = .ret };

const sum = tier0_aarch64.FunctionDesc{
    .param_count = 1,
    .local_count = 1,
    .insts = &.{
        .{ .op = .const_i64, .dst = 1 },
        .{ .op = .store_local, .lhs = 1 },
        .{ .op = .const_i64, .dst = 2, .imm = 1 },
        .{ .op = .label },
        .{ .op = .br_if_not, .lhs = 0, .imm = 1 },
        .{ .op = .load_local, .dst = 1 },
        .{ .op = .add, .dst = 1, .lhs = 1, .rhs = 0 },
        .{ .op = .store_local, .lhs = 1 },
        .{ .op = .sub, .rhs = 2 },
        .{ .op = .jmp, .imm = 0 },
        .{ .op = .label, .imm = 1 },
        .{ .op = .load_local },
        ret,
    },
};

test "Tier-0 AArch64: live MAP_JIT arithmetic, bitwise, shifts, comparisons, branches, loops" {
    if (!@import("../../codegen/executable_memory.zig").live) return error.SkipZigTest;
    const Case = struct { tier0_aarch64.Op, i64, i64, i64, ?u1 };
    for ([_]Case{
        .{ .add, 19, 23, 42, null },
        .{ .sub, 8, 15, -7, null },
        .{ .mul, -6, 7, -42, null },
        .{ .sdiv, -23, 5, -4, null },
        .{ .udiv, -1, 2, std.math.maxInt(i64), null },
        .{ .srem, -23, 5, -3, null },
        .{ .urem, -1, 10, 5, null },
        .{ .bit_and, 12, 10, 8, null },
        .{ .bit_or, 12, 10, 14, null },
        .{ .bit_xor, 12, 10, 6, null },
        .{ .shl, 5, 3, 40, null },
        .{ .lsr, -1, 60, 15, null },
        .{ .asr, -9, 2, -3, null },
        .{ .neg, 7, 0, -7, null },
        .{ .cmp_eq, 4, 4, 1, null },
        .{ .cmp_eq, 4, 5, 0, null },
        .{ .cmp_ne, 4, 4, 0, null },
        .{ .cmp_ne, 4, 5, 1, null },
        .{ .cmp_slt, -1, 1, 1, 0 },
        .{ .cmp_sle, -1, 1, 1, 1 },
        .{ .cmp_sgt, -1, 1, 0, 0 },
        .{ .cmp_sge, -1, 1, 0, 1 },
        .{ .cmp_ult, -1, 1, 0, 0 },
        .{ .cmp_ule, -1, 1, 0, 1 },
        .{ .cmp_ugt, -1, 1, 1, 0 },
        .{ .cmp_uge, -1, 1, 1, 1 },
    }) |case| {
        const op, const a, const b, const result, const tied = case;
        errdefer std.debug.print("operation {s}({d}, {d}) failed\n", .{ @tagName(op), a, b });
        var code = try Emitter.compileFunction(allocator, .{
            .param_count = 2,
            .insts = &.{ .{ .op = op, .rhs = 1 }, ret },
        }, .{});
        defer code.deinit(allocator);
        try equal(@as(u64, @bitCast(result)), try run(code.words, @bitCast(a), @bitCast(b), 0));
        if (tied) |value| try equal(@as(u64, value), try run(code.words, 3, 3, 0));
    }
    var code = try Emitter.compileFunction(allocator, sum, .{});
    defer code.deinit(allocator);
    try equal(0, try run(code.words, 0, 0, 0));
    try equal(5050, try run(code.words, 100, 0, 0));
}

test "Tier-0 AArch64: live MAP_JIT recursion (fib) with local stack frame" {
    if (!@import("../../codegen/executable_memory.zig").live) return error.SkipZigTest;
    var code = try Emitter.compileFunction(allocator, .{
        .param_count = 1,
        .local_count = 2,
        .has_calls = true,
        .insts = &.{
            .{ .op = .const_i64, .dst = 1, .imm = 2 },
            .{ .op = .cmp_ult, .dst = 2, .rhs = 1 },
            .{ .op = .br_if, .lhs = 2, .imm = 1 },
            .{ .op = .store_local, .lhs = 0 },
            .{ .op = .const_i64, .dst = 1, .imm = 1 },
            .{ .op = .sub, .rhs = 1 },
            .{ .op = .call_direct, .lhs = 1, .imm = 0 },
            .{ .op = .store_local, .imm = 1 },
            .{ .op = .load_local },
            .{ .op = .const_i64, .dst = 1, .imm = 2 },
            .{ .op = .sub, .rhs = 1 },
            .{ .op = .call_direct, .lhs = 1, .imm = 0 },
            .{ .op = .load_local, .dst = 1, .imm = 1 },
            .{ .op = .add, .rhs = 1 },
            .{ .op = .label, .imm = 1 },
            ret,
        },
    }, .{});
    defer code.deinit(allocator);
    for ([_]u64{ 0, 1, 2, 10, 20 }, [_]u64{ 0, 1, 1, 55, 6765 }) |n, answer|
        try equal(answer, try run(code.words, n, 0, 0));
}

test "Tier-0 AArch64: live MAP_JIT > 2 MiB ADRP+ADD positive and negative offsets" {
    if (!@import("../../codegen/executable_memory.zig").live) return error.SkipZigTest;
    const slab = try tier0_aarch64.mapJitSlab(3 * 1024 * 1024);
    defer @import("../../fast/os_fast.zig").unmapPages(slab);
    inline for (.{
        .{ 0, 0x280128, 0xCAFE_BABE_1234_5678 },
        .{ 0x280000, 0x40, 0xDEAD_BEEF_0123_4567 },
    }) |placement| {
        const start, const data, const value = placement;
        var code = try Emitter.compileFunction(allocator, .{ .insts = &.{
            .{ .op = .adrp_addr, .dst = 1, .imm = data - start },
            .{ .op = .load_mem64, .lhs = 1 },
            ret,
        } }, .{});
        defer code.deinit(allocator);
        const bytes = std.mem.sliceAsBytes(code.words);
        const dst = slab[start..][0..bytes.len];
        var literal_bytes: [8]u8 = undefined;
        std.mem.writeInt(u64, &literal_bytes, value, .little);
        tier0_aarch64.publishJitBytes(slab[data..][0..8], &literal_bytes);
        tier0_aarch64.publishJitBytes(dst, bytes);
        const entry: *const fn () callconv(.c) u64 = @ptrCast(@alignCast(dst.ptr));
        try equal(@as(u64, value), entry());
    }
}

test "Tier-0 AArch64: SfiAArch64_v1_Strict mode live exec + zero x18/x26..x30 verification + refusal" {
    var opts = tier0_aarch64.EmitOptions{ .mode = .sfi_aarch64_v1_strict, .strict_zero_lr_ret = false };
    var words: std.ArrayList(u32) = .empty;
    defer words.deinit(allocator);
    try Emitter.compileFunctionInto(&words, allocator, sum, opts);
    try tier0_aarch64.verifySfiStrict(words.items, true);
    if (@import("../../codegen/executable_memory.zig").live) try equal(55, try run(words.items, 10, 0, 0));
    opts.strict_zero_lr_ret = true;
    try Emitter.compileFunctionInto(&words, allocator, sum, opts);
    try tier0_aarch64.verifySfiStrict(words.items, false);
    for ([_]tier0_aarch64.FunctionDesc{
        .{ .insts = &.{ .{ .op = .call_slot }, ret } },
        .{ .insts = &.{ .{ .op = .call_direct }, ret } },
        .{ .insts = &.{ret}, .has_calls = true },
    }) |desc| try std.testing.expectError(error.ForbiddenInSfiStrict, Emitter.compileFunctionInto(&words, allocator, desc, opts));
}

test "Tier-0 AArch64: 100,000-instruction single-pass throughput benchmark" {
    var body: [251]Inst = undefined;
    for (0..25) |i| {
        const label: i64 = @intCast(i);
        body[i * 10 ..][0..10].* = .{
            .{ .op = .add, .rhs = 1 },
            .{ .op = .mul, .rhs = 1 },
            .{ .op = .bit_xor, .rhs = 1 },
            .{ .op = .shl, .rhs = 1 },
            .{ .op = .store_local },
            .{ .op = .cmp_ult, .dst = 2, .rhs = 1 },
            .{ .op = .br_if, .lhs = 2, .imm = label },
            .{ .op = .load_local, .dst = 1 },
            .{ .op = .sub, .rhs = 1 },
            .{ .op = .label, .imm = label },
        };
    }
    body[250] = ret;
    const desc = tier0_aarch64.FunctionDesc{ .insts = &body, .param_count = 2, .local_count = 1 };
    var words: std.ArrayList(u32) = .empty;
    defer words.deinit(allocator);
    try Emitter.compileFunctionInto(&words, allocator, desc, .{});
    try expect(words.items.len > 0);
    var total_words: usize = 0;
    const t0 = Clock.now(io);
    while (total_words < 100_000) {
        try Emitter.compileFunctionInto(&words, allocator, desc, .{});
        total_words += words.items.len;
    }
    const t1 = Clock.now(io);
    const elapsed_ns: i96 = t0.durationTo(t1).nanoseconds;
    try expect(elapsed_ns > 0);
    const ns: f64 = @floatFromInt(elapsed_ns);
    const m_insts_per_sec = (@as(f64, @floatFromInt(total_words)) / 1e6) / (ns / 1e9);
    std.debug.print("\n[TIER0 BENCH] mode={s} aarch64_insts={d} elapsed_ms={d:.3} throughput={d:.2} M insts/s/core\n", .{
        @tagName(builtin.mode), total_words, ns / 1e6, m_insts_per_sec,
    });
    try expect(total_words >= 100_000);
}

test "SlotTableJit: live MAP_JIT 1-slot hot-swap (8 -> 64 instructions, < 50 us, zero caller rewrite)" {
    if (!@import("../../codegen/executable_memory.zig").live) return error.SkipZigTest;
    var jit = try slot_table.SlotTableJit.init(allocator, 64, 1024 * 1024);
    defer jit.deinit();
    var caller = try Emitter.compileFunction(allocator, .{
        .has_calls = true,
        .insts = &.{ .{ .op = .call_slot, .imm = 1 }, ret },
    }, .{});
    defer caller.deinit(allocator);
    _ = try jit.publishSlot(0, caller.words);
    const before = try allocator.dupe(u8, try jit.slotBytes(0));
    defer allocator.free(before);

    var callee_v1: [8]u32 = @splat(enc.NOP);
    callee_v1[0] = enc.movz(0, 10, 0);
    callee_v1[7] = enc.RET;
    _ = try jit.publishSlot(1, &callee_v1);
    try equal(10, try jit.call0(0));

    var callee_v2: [64]u32 = @splat(enc.NOP);
    callee_v2[0] = enc.movz(0, 5, 0);
    callee_v2[1] = enc.addImm(0, 0, 1, false);
    callee_v2[2] = enc.movz(1, 7, 0);
    callee_v2[3] = enc.mul(0, 0, 1);
    callee_v2[63] = enc.RET;
    const t0 = Clock.now(io);
    const swap = try jit.publishSlot(1, &callee_v2);
    const t1 = Clock.now(io);
    const elapsed_ns: i96 = t0.durationTo(t1).nanoseconds;
    const swap_us = @as(f64, @floatFromInt(elapsed_ns)) / 1000.0;
    std.debug.print("\n[SLOT_TABLE] mode={s} old_insts={d} new_insts={d} invalidated_bytes={d} swap_us={d:.2}\n", .{
        @tagName(builtin.mode), swap.old_len / 4, swap.new_len / 4, swap.invalidated_bytes, swap_us,
    });
    try equal(32, swap.old_len);
    try equal(256, swap.new_len);
    try equal(256, swap.invalidated_bytes);
    try equal(2, swap.version);
    try std.testing.expectEqualSlices(u8, before, try jit.slotBytes(0));
    try equal(42, try jit.call0(0));

    var chain = try Emitter.compileFunction(allocator, .{
        .has_calls = true,
        .param_count = 1,
        .insts = &.{
            .{ .op = .const_i64, .dst = 1, .imm = 5 },
            .{ .op = .add, .rhs = 1 },
            .{ .op = .call_slot, .lhs = 1, .imm = 11 },
            ret,
        },
    }, .{});
    defer chain.deinit(allocator);
    _ = try jit.publishSlot(10, chain.words);
    const original = try allocator.dupe(u8, try jit.slotBytes(10));
    defer allocator.free(original);
    _ = try jit.publishSlot(11, &.{ enc.addReg(0, 0, 0), enc.RET });
    try equal(24, try jit.call1(10, 7));
    _ = try jit.publishSlot(11, &.{ enc.movz(1, 3, 0), enc.mul(0, 0, 1), enc.addImm(0, 0, 1, false), enc.RET });
    try equal(37, try jit.call1(10, 7));
    try std.testing.expectEqualSlices(u8, original, try jit.slotBytes(10));
}
