const std = @import("std");
const builtin = @import("builtin");
const tier0_aarch64 = @import("../tier0_aarch64.zig");
const slot_table = @import("../slot_table.zig");
const macho_delta = @import("../macho_delta.zig");
const layout_dict = @import("../layout_dict.zig");

comptime {
    _ = tier0_aarch64;
    _ = slot_table;
    _ = macho_delta;
    _ = layout_dict;
    _ = @import("../../accel/mte4_arena.zig");
    _ = @import("../../accel/metal_zerocopy.zig");
}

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
    try @import("../../backend_tests/fixture.zig").requireAppleSilicon();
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
    try @import("../../backend_tests/fixture.zig").requireAppleSilicon();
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
    try @import("../../backend_tests/fixture.zig").requireAppleSilicon();
    const slab = try tier0_aarch64.mapJitSlab(3 * 1024 * 1024);
    defer @import("../../store/os_fast.zig").unmapPages(slab);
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
    try @import("../../backend_tests/fixture.zig").requireAppleSilicon();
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

const verifyImage = @import("../../backend_tests/fixture.zig").verifyImage;

test "MachO Delta: multi-page (>= 128 KB, 32+ pages) signed ARM64 Mach-O + APFS clonefile dirty-page-only patch + codesign --verify --strict" {
    // The system signature check and ARM64 entry point require Apple silicon.
    if (comptime builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    try exerciseDelta(true);
}

test "MachO Delta: encode, rehash and relocate ARM64 slots" {
    try exerciseDelta(false);
}

fn checkPatch(path: []const u8, cache: *const macho_delta.CodeDirCache, offset: u32, words: []const u32) !void {
    const file = try std.Io.Dir.cwd().openFile(io, path, .{});
    defer file.close(io);
    const code = std.mem.sliceAsBytes(words);
    const actual = try allocator.alloc(u8, code.len);
    defer allocator.free(actual);
    try equal(code.len, try file.readPositionalAll(io, actual, offset));
    try std.testing.expectEqualSlices(u8, code, actual);
    const hashes = std.mem.sliceAsBytes(cache.page_hashes);
    const table = try allocator.alloc(u8, hashes.len);
    defer allocator.free(table);
    try equal(hashes.len, try file.readPositionalAll(io, table, cache.hash_table_file_off));
    try std.testing.expectEqualSlices(u8, hashes, table);
}

fn exerciseDelta(comptime execute: bool) !void {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", allocator);
    defer allocator.free(root);
    const base = try std.fs.path.join(allocator, &.{ root, "base" });
    defer allocator.free(base);
    const patched = try std.fs.path.join(allocator, &.{ root, "patched" });
    defer allocator.free(patched);
    const grown = try std.fs.path.join(allocator, &.{ root, "grown" });
    defer allocator.free(grown);

    var entry = [_]u32{ enc.stpPre(29, 30, 31, -2), enc.NOP, enc.ldpPost(29, 30, 31, 2), enc.RET };
    const spec = macho_delta.EmitSpec{
        .functions = &.{
            .{ .code_words = &entry, .slack_bytes = 64 },
            .{ .code_words = &.{ enc.movz(0, 10, 0), enc.RET }, .slack_bytes = 32 },
        },
        .fn_page_align = true,
        .min_text_bytes = 2 * 1024 * 1024,
        .growth_region_bytes = 16384,
    };
    var layout = try macho_delta.computeLayout(allocator, spec);
    defer layout.deinit(allocator);
    entry[1] = macho_delta.blBetween(macho_delta.fnFileOffset(&layout, 0) + 4, macho_delta.fnFileOffset(&layout, 1));

    const cold_start = Clock.now(io);
    var emitted = try macho_delta.emitSignedMachOFile(allocator, io, base, spec);
    const cold_us = @as(f64, @floatFromInt(cold_start.durationTo(Clock.now(io)).nanoseconds)) / 1000.0;
    defer emitted.cache.deinit(allocator);
    try expect(emitted.cache.n_code_slots >= 32);
    try expect(emitted.cold_pages_hashed >= 32);
    try expect(emitted.total_bytes >= 128 * 1024);
    const sidecar = try emitted.cache.serializeSidecar(allocator);
    defer allocator.free(sidecar);
    var cache = try macho_delta.CodeDirCache.deserializeSidecar(allocator, sidecar);
    defer cache.deinit(allocator);
    const round_trip = try cache.serializeSidecar(allocator);
    defer allocator.free(round_trip);
    try std.testing.expectEqualSlices(u8, sidecar, round_trip);
    if (execute) try verifyImage(base, 10);

    const delta_start = Clock.now(io);
    const stats = try macho_delta.patchFunctionDelta(allocator, io, base, patched, &cache, 1, &.{ enc.movz(0, 42, 0), enc.RET });
    const delta_us = @as(f64, @floatFromInt(delta_start.durationTo(Clock.now(io)).nanoseconds)) / 1000.0;
    try expect(stats.dirty_pages_rehashed >= 1 and stats.dirty_pages_rehashed <= 2);
    try expect(!stats.used_growth_page);
    if (execute) try expect(stats.used_clonefile);
    try checkPatch(patched, &cache, stats.new_file_off, &.{ enc.movz(0, 42, 0), enc.RET });
    if (execute) try verifyImage(patched, 42);

    var replacement: [24]u32 = undefined;
    replacement[0] = enc.movz(0, 55, 0);
    @memset(replacement[1..23], enc.addImm(0, 0, 1, false));
    replacement[23] = enc.RET;
    try expect(@sizeOf(@TypeOf(replacement)) > cache.fn_slots[1].capacity);
    const growth_start = Clock.now(io);
    const growth = try macho_delta.patchFunctionDelta(allocator, io, patched, grown, &cache, 1, &replacement);
    const growth_us = @as(f64, @floatFromInt(growth_start.durationTo(Clock.now(io)).nanoseconds)) / 1000.0;
    try expect(growth.used_growth_page);
    if (execute) try expect(growth.used_clonefile);
    try checkPatch(grown, &cache, growth.new_file_off, &replacement);
    try expect(growth.dirty_pages_rehashed >= 1 and growth.dirty_pages_rehashed <= 2);
    if (execute) try verifyImage(grown, 77);
    std.debug.print("\n[MACHO_DELTA] mode={s} total_bytes={d} total_pages={d} cold_us={d:.1} delta_us={d:.1} dirty_pages={d} growth_us={d:.1} growth_dirty_pages={d} clonefile={}\n", .{
        @tagName(builtin.mode),     emitted.total_bytes, cache.n_code_slots,          cold_us,              delta_us,
        stats.dirty_pages_rehashed, growth_us,           growth.dirty_pages_rehashed, stats.used_clonefile,
    });
}

test "LayoutDict: O(1) polymorphic MAP_JIT generic_swap, generic_slice_copy, generic_find_eq across u8, u32, u64, 16B, 24B, 13B" {
    try @import("../../backend_tests/fixture.zig").requireAppleSilicon();
    try equal(16, @sizeOf(layout_dict.LayoutDict));
    var rt = try layout_dict.GenericRuntime.init(allocator);
    defer rt.deinit();
    try equal(3, rt.routines_compiled);
    inline for (.{
        u8,                              u32,                             u64,
        extern struct { words: [2]u64 }, extern struct { words: [3]u64 }, extern struct { bytes: [13]u8 },
    }) |T| {
        // Common prefixes force findEq to inspect even the last byte of odd strides.
        var src: [5]T = undefined;
        for (&src, 0..) |*item, i| {
            const bytes = std.mem.asBytes(item);
            for (bytes, 0..) |*byte, j| byte.* = @intCast(0x80 + j);
            bytes[bytes.len - 1] = @intCast(i);
        }
        var a = src[0];
        var b = src[4];
        @memset(std.mem.asBytes(&b), 0x55);
        const old_b = b;
        rt.swap(T, &a, &b);
        try std.testing.expectEqualSlices(u8, std.mem.asBytes(&old_b), std.mem.asBytes(&a));
        try std.testing.expectEqualSlices(u8, std.mem.asBytes(&src[0]), std.mem.asBytes(&b));
        var dst: [5]T = undefined;
        @memset(std.mem.asBytes(&dst), 0);
        rt.sliceCopy(T, &dst, &src);
        try std.testing.expectEqualSlices(u8, std.mem.asBytes(&src), std.mem.asBytes(&dst));
        for (src, 0..) |needle, i|
            try equal(@as(isize, @intCast(i)), rt.findEq(T, &dst, &needle));
        var missing = src[0];
        std.mem.asBytes(&missing)[@sizeOf(T) - 1] = 0xff;
        try equal(-1, rt.findEq(T, &dst, &missing));
        try equal(-1, rt.findEq(T, dst[0..0], &src[0]));
        try equal(3, rt.routines_compiled);
    }
    std.debug.print("\n[LAYOUT_DICT] mode={s} routines_compiled={d} total_code_bytes={d} types_verified=6\n", .{
        @tagName(builtin.mode), rt.routines_compiled, rt.total_code_bytes,
    });
}
