const std = @import("std");
const builtin = @import("builtin");
const tier0_aarch64 = @import("tier0_aarch64.zig");
const slot_table = @import("slot_table.zig");
const macho_delta = @import("macho_delta.zig");
const layout_dict = @import("layout_dict.zig");

comptime {
    _ = tier0_aarch64;
    _ = slot_table;
    _ = macho_delta;
    _ = layout_dict;
    _ = @import("../accel/mte4_arena.zig");
    _ = @import("../accel/metal_zerocopy.zig");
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
    const Case = struct { tier0_aarch64.Op, i64, i64, i64 };
    for ([_]Case{
        .{ .add, 19, 23, 42 },
        .{ .sub, 8, 15, -7 },
        .{ .mul, -6, 7, -42 },
        .{ .sdiv, -23, 5, -4 },
        .{ .udiv, -1, 2, std.math.maxInt(i64) },
        .{ .srem, -23, 5, -3 },
        .{ .urem, -1, 10, 5 },
        .{ .bit_and, 12, 10, 8 },
        .{ .bit_or, 12, 10, 14 },
        .{ .bit_xor, 12, 10, 6 },
        .{ .shl, 5, 3, 40 },
        .{ .lsr, -1, 60, 15 },
        .{ .asr, -9, 2, -3 },
        .{ .neg, 7, 0, -7 },
        .{ .cmp_eq, 4, 4, 1 },
        .{ .cmp_eq, 4, 5, 0 },
        .{ .cmp_ne, 4, 4, 0 },
        .{ .cmp_ne, 4, 5, 1 },
        .{ .cmp_slt, -1, 1, 1 },
        .{ .cmp_sle, -1, 1, 1 },
        .{ .cmp_sgt, -1, 1, 0 },
        .{ .cmp_sge, -1, 1, 0 },
        .{ .cmp_ult, -1, 1, 0 },
        .{ .cmp_ule, -1, 1, 0 },
        .{ .cmp_ugt, -1, 1, 1 },
        .{ .cmp_uge, -1, 1, 1 },
    }) |case| {
        const op, const a, const b, const result = case;
        var code = try Emitter.compileFunction(allocator, .{
            .param_count = 2,
            .insts = &.{ .{ .op = op, .rhs = 1 }, ret },
        }, .{});
        defer code.deinit(allocator);
        try equal(@as(u64, @bitCast(result)), try run(code.words, @bitCast(a), @bitCast(b), 0));
        switch (op) {
            .cmp_sle, .cmp_sge, .cmp_ule, .cmp_uge => try equal(1, try run(code.words, 3, 3, 0)),
            .cmp_slt, .cmp_sgt, .cmp_ult, .cmp_ugt => try equal(0, try run(code.words, 3, 3, 0)),
            else => {},
        }
    }
    var code = try Emitter.compileFunction(allocator, sum, .{});
    defer code.deinit(allocator);
    try equal(0, try run(code.words, 0, 0, 0));
    try equal(5050, try run(code.words, 100, 0, 0));
}

test "Tier-0 AArch64: live MAP_JIT recursion (fib) with local stack frame" {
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
    const slab = try tier0_aarch64.mapJitSlab(3 * 1024 * 1024);
    defer std.posix.munmap(slab);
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
    try equal(55, try run(words.items, 10, 0, 0));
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
    if (builtin.mode == .fast) try expect(m_insts_per_sec >= 40.0);
}

test "SlotTableJit: live MAP_JIT 1-slot hot-swap (8 -> 64 instructions, < 50 us, zero caller rewrite)" {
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
    try expect(swap_us < 50.0);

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

fn checkExit(argv: []const []const u8, expected: u8) !void {
    const res = try std.process.run(allocator, io, .{ .argv = argv });
    defer allocator.free(res.stdout);
    defer allocator.free(res.stderr);
    errdefer std.debug.print("{s}\n{s}\n", .{ argv[0], res.stderr });
    try equal(std.process.Child.Term{ .exited = expected }, res.term);
}

fn verifyImage(path: []const u8, expected: u8) !void {
    try checkExit(&.{ "/usr/bin/codesign", "--verify", "--strict", path }, 0);
    try checkExit(&.{path}, expected);
}

test "MachO Delta: multi-page (>= 128 KB, 32+ pages) signed ARM64 Mach-O + APFS clonefile dirty-page-only patch + codesign --verify --strict" {
    var nonce: u64 = undefined;
    io.random(std.mem.asBytes(&nonce));
    var buffers: [3][96]u8 = undefined;
    const prefix = "/tmp/blaze_delta_test_{x}_";
    const base = try std.fmt.bufPrint(&buffers[0], prefix ++ "base", .{nonce});
    const patched = try std.fmt.bufPrint(&buffers[1], prefix ++ "patched", .{nonce});
    const grown = try std.fmt.bufPrint(&buffers[2], prefix ++ "grown", .{nonce});
    defer std.Io.Dir.deleteFileAbsolute(io, base) catch {};
    defer std.Io.Dir.deleteFileAbsolute(io, patched) catch {};
    defer std.Io.Dir.deleteFileAbsolute(io, grown) catch {};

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
    var emitted = try macho_delta.emitSignedMachOFile(allocator, base, spec);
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
    try verifyImage(base, 10);

    const delta_start = Clock.now(io);
    const stats = try macho_delta.patchFunctionDelta(allocator, base, patched, &cache, 1, &.{ enc.movz(0, 42, 0), enc.RET });
    const delta_us = @as(f64, @floatFromInt(delta_start.durationTo(Clock.now(io)).nanoseconds)) / 1000.0;
    try expect(stats.dirty_pages_rehashed >= 1 and stats.dirty_pages_rehashed <= 2);
    try expect(stats.used_clonefile and !stats.used_growth_page);
    try verifyImage(patched, 42);

    var replacement: [24]u32 = undefined;
    replacement[0] = enc.movz(0, 55, 0);
    @memset(replacement[1..23], enc.addImm(0, 0, 1, false));
    replacement[23] = enc.RET;
    try expect(@sizeOf(@TypeOf(replacement)) > cache.fn_slots[1].capacity);
    const growth_start = Clock.now(io);
    const growth = try macho_delta.patchFunctionDelta(allocator, patched, grown, &cache, 1, &replacement);
    const growth_us = @as(f64, @floatFromInt(growth_start.durationTo(Clock.now(io)).nanoseconds)) / 1000.0;
    try expect(growth.used_clonefile and growth.used_growth_page);
    try expect(growth.dirty_pages_rehashed >= 1 and growth.dirty_pages_rehashed <= 2);
    try verifyImage(grown, 77);
    std.debug.print("\n[MACHO_DELTA] mode={s} total_bytes={d} total_pages={d} cold_us={d:.1} delta_us={d:.1} dirty_pages={d} growth_us={d:.1} growth_dirty_pages={d} clonefile={}\n", .{
        @tagName(builtin.mode),     emitted.total_bytes, cache.n_code_slots,          cold_us,              delta_us,
        stats.dirty_pages_rehashed, growth_us,           growth.dirty_pages_rehashed, stats.used_clonefile,
    });
}

test "LayoutDict: O(1) polymorphic MAP_JIT generic_swap, generic_slice_copy, generic_find_eq across u8, u32, u64, 16B, 24B, 13B" {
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

test "lazy native run promotes indirect recursive calls once and leaves untaken branch cold" {
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.SkipZigTest;
    const ssa = @import("../ir/ssa/mod.zig");
    const jit = @import("../codegen/jit.zig");
    const aarch64 = @import("../codegen/aarch64.zig");
    var module: ssa.Module = .{};
    defer module.deinit(allocator);

    const triangular = module.functions.items.len;
    {
        var b = try ssa.SsaBuilder.init(allocator, "triangular", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const n = try b.param(0);
        const recurse = try b.createBlock();
        const base = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ne, n, try b.constU64(0)), recurse, base);
        try b.sealBlock(base);
        b.switchToBlock(base);
        try b.ret(n);
        try b.sealBlock(recurse);
        b.switchToBlock(recurse);
        const prev = try b.sub(n, try b.constU64(1));
        try b.ret(try b.add(n, try b.call(@intCast(triangular), .u64, &.{prev})));
        _ = try module.addFunction(allocator, try b.finish());
    }
    const cold = blk: {
        var b = try ssa.SsaBuilder.init(allocator, "cold", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        try b.ret(try b.constU64(99));
        break :blk try module.addFunction(allocator, try b.finish());
    };
    const entry = blk: {
        var b = try ssa.SsaBuilder.init(allocator, "entry", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const empty = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const input = try b.param(0);
        try b.writeVar(0, 0, input);
        try b.writeVar(1, 0, zero);
        try b.branch(try b.cmp(.cmp_ne, input, zero), head, empty);
        try b.sealBlock(empty);
        b.switchToBlock(empty);
        try b.ret(try b.call(cold, .u64, &.{input}));
        b.switchToBlock(head);
        const n = try b.readVar(0, head);
        const total = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ne, n, zero), body, done);
        try b.sealBlock(body);
        b.switchToBlock(body);
        const term = try b.callIndirect(try b.fnPtr(@intCast(triangular)), .u64, &.{n});
        try b.writeVar(0, body, try b.sub(n, one));
        try b.writeVar(1, body, try b.add(total, term));
        try b.jump(head);
        try b.sealBlock(head);
        try b.sealBlock(done);
        b.switchToBlock(done);
        try b.ret(total);
        break :blk try module.addFunction(allocator, try b.finish());
    };

    var eager = try aarch64.compileModule(allocator, &module, .native);
    defer eager.deinit(allocator);
    var reference = try jit.JitArena.loadNamed(allocator, &eager, &module);
    defer reference.deinit();
    var lazy: jit.Lazy = undefined;
    var image = try lazy.prepare(allocator, &module);
    defer image.deinit(allocator);
    defer lazy.deinit();
    var arena = try lazy.load(allocator, &image);
    defer arena.deinit();
    try lazy.promote(entry);
    try equal(@as(usize, 1), lazy.count);
    for ([_]u64{ 5, 7, 1 }) |input| {
        const expected = try reference.call1(entry, input);
        try equal(input * (input + 1) * (input + 2) / 6, expected);
        try equal(expected, try arena.call1(entry, input));
        try equal(@as(usize, 2), lazy.count);
    }
    try equal(@as(u64, 99), try arena.call1(entry, 0));
    try equal(@as(usize, 3), lazy.count);
}

test "lazy native run CLI executes loop, indirect calls and recursion" {
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.SkipZigTest;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data =
        \\fn inc(x: i64) -> i64 { x + 1 }
        \\fn apply(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }
        \\fn fact(x: i64) -> i64 { if x < 2 { 1 } else { x * fact(x - 1) } }
        \\fn cold(x: i64) -> i64 { x + 17 }
        \\fn main() -> i64 {
        \\    let mut x = 0i64;
        \\    while x < 5 { x = apply(inc, x); }
        \\    if x > 5 { return cold(x); }
        \\    fact(x)
        \\}
    });
    const path = try tmp.dir.realPathFileAlloc(io, "main.rs", allocator);
    defer allocator.free(path);
    const res = try std.process.run(allocator, io, .{
        .argv = &.{ "zig-out/bin/blaze", "run", "--no-cache", "--stats", path },
        .timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(5) } },
    });
    defer allocator.free(res.stdout);
    defer allocator.free(res.stderr);
    errdefer std.debug.print("{s}{s}", .{ res.stdout, res.stderr });
    try expect(res.term == .exited and res.term.exited == 120);
    try expect(std.mem.indexOf(u8, res.stderr, "result=120 ") != null);
}

const X86 = @import("../codegen/jit.zig").X86;

test "x86_64 JIT trampoline loads the full target into rax and jumps" {
    var code: [12]u8 = undefined;
    try X86.trampoline(&code, 0xfedc_ba98_7654_3210);
    try std.testing.expectEqualSlices(u8, &.{ 0x48, 0xb8, 0x10, 0x32, 0x54, 0x76, 0x98, 0xba, 0xdc, 0xfe, 0xff, 0xe0 }, &code);
}

test "x86_64 JIT call and jump use signed rel32 from the next instruction" {
    const next = 0x1_0000_0000;
    for ([_]u8{ 0xe8, 0xe9 }) |opcode| {
        var code = [_]u8{ opcode, 0, 0, 0, 0 };
        try X86.patchBranch(&code, next - 5, next + 0x7fff_ffff);
        try std.testing.expectEqualSlices(u8, &.{ opcode, 0xff, 0xff, 0xff, 0x7f }, &code);
        try X86.patchBranch(&code, next - 5, next - 0x8000_0000);
        try std.testing.expectEqualSlices(u8, &.{ opcode, 0, 0, 0, 0x80 }, &code);
        const before = code;
        try std.testing.expectError(error.OutOfRange, X86.patchBranch(&code, next - 5, next + 0x8000_0000));
        try std.testing.expectError(error.OutOfRange, X86.patchBranch(&code, next - 5, next - 0x8000_0001));
        try std.testing.expectEqualSlices(u8, &before, &code);
    }
}

test "x86_64 JIT address patches preserve movabs and RIP-relative lea registers" {
    var absolute = [_]u8{ 0x49, 0xbb, 0, 0, 0, 0, 0, 0, 0, 0 };
    try X86.patchAddress(&absolute, 0x1000, 0x0123_4567_89ab_cdef);
    try std.testing.expectEqualSlices(u8, &.{ 0x49, 0xbb, 0xef, 0xcd, 0xab, 0x89, 0x67, 0x45, 0x23, 0x01 }, &absolute);

    var relative = [_]u8{ 0x4c, 0x8d, 0x15, 0, 0, 0, 0 };
    try X86.patchAddress(&relative, 0x1000, 0xfff);
    try std.testing.expectEqualSlices(u8, &.{ 0x4c, 0x8d, 0x15, 0xf8, 0xff, 0xff, 0xff }, &relative);
    try std.testing.expectError(error.OutOfRange, X86.patchAddress(&relative, 0x1000, 0x8000_1007));
}

test "x86_64 JIT publishes a relocated entry and calls it" {
    if (builtin.cpu.arch != .x86_64) return error.SkipZigTest;
    const jit = @import("../codegen/jit.zig");
    var image: @import("../codegen/x86_64.zig").CompiledModule = .{ .code_len = 18 };
    defer image.deinit(allocator);
    try image.fn_byte_offsets.append(allocator, 0);
    try image.bytes.appendNTimes(allocator, 0, 12);
    try image.bytes.appendSlice(allocator, &.{ 0xb8, 42, 0, 0, 0, 0xc3 });
    var arena = try jit.JitArena.loadX86(allocator, &image, &.{.{ .offset = 0, .kind = .trampoline, .target = .{ .image = 12 } }});
    defer arena.deinit();
    try equal(42, try arena.call0(0));
}

test "lazy native run lowers only taken functions from source through recursive and indirect calls" {
    const jit = @import("../codegen/jit.zig");
    if (!jit.Lazy.supported_host) return error.SkipZigTest;
    const lower = @import("../sema/lower.zig");
    const Demand = @import("demand.zig").Demand;
    const gpa = std.heap.smp_allocator;
    var source = std.Io.Writer.Allocating.init(gpa);
    defer source.deinit();
    const cold = 128;
    for (0..cold) |i| try source.writer.print("fn cold{d}() -> i64 {{ {d} }}\n", .{ i, i });
    try source.writer.writeAll(
        \\fn inc(x: i64) -> i64 { x + 1 }
        \\fn apply(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }
        \\fn fact(x: i64) -> i64 { if x < 2 { 1 } else { x * fact(x - 1) } }
        \\fn middle(x: i64) -> i64 { fact(x) }
        \\fn outer(x: i64) -> i64 { middle(x) }
        \\fn main() -> i64 {
        \\    let mut x = 0i64;
        \\    while x < 5 { x = apply(inc, x); }
        \\    if x > 5 {
    );
    for (0..cold) |i| try source.writer.print("x = x + cold{d}();\n", .{i});
    try source.writer.writeAll("} outer(x) }");

    var ws = try lower.workspace.Workspace.loadFromSourceWithOptions(gpa, io, "lazy", source.written(), .{});
    defer ws.deinit(gpa);
    var res = try lower.resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try lower.typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    const opts = lower.LowerOptions{ .emit_macho_entry = false };
    var eager = try lower.lowerWorkspace(gpa, &ws, &res, &tc, opts);
    defer eager.deinit(gpa);
    var native = try @import("../codegen/aarch64.zig").compileModule(gpa, &eager.module, .native);
    defer native.deinit(gpa);
    var reference = try jit.JitArena.loadNamed(gpa, &native, &eager.module);
    defer reference.deinit();
    const expected = try reference.call0(eager.main_fn.?);
    try equal(@as(u64, 120), expected);

    var state: Demand = .{ .ws = &ws, .res = res, .tc = &tc, .opts = opts };
    defer state.deinit(gpa);
    var out = try state.start(gpa);
    defer out.deinit(gpa);
    var lazy: jit.Lazy = undefined;
    var image = try lazy.prepare(gpa, &out.module);
    defer image.deinit(gpa);
    defer lazy.deinit();
    state.attach(&lazy, &out);
    var arena = try lazy.load(gpa, &image);
    defer arena.deinit();
    const main = out.main_fn.?;
    try lazy.promote(main);
    try equal(1, state.lowered_fn_count);
    try expect(out.work_queue.items.len >= cold + 1);
    for (0..2) |_| {
        try equal(expected, try arena.call0(main));
        try equal(6, state.lowered_fn_count);
        try equal(6, lazy.count);
        try equal(eager.work_queue.items.len, out.work_queue.items.len);
        var unlowered: usize = 0;
        for (out.work_queue.items) |id| {
            if (out.module.functions.items[id].blocks.items.len == 0) unlowered += 1;
        }
        try equal(cold, unlowered);
    }
}

const runtime = @import("../codegen/futamura_runtime.zig");

noinline fn genericMap(values: []i64, mul: i64, add: i64) void {
    for (values) |*v| v.* = v.* *% mul +% add;
}

test "futamura first match, vector tails and wrapping affine parity" {
    var engine: runtime.RuntimeSpecializer = .{};
    defer engine.deinit();
    var buf: [160]u8 = undefined;
    for ([_][]const u8{ "", "x", "xx", "aba", "a\x00\xffa", "abcdefgh", "aaaaaaaaaaaaaaab", "0123456789abcdef", "0123456789abcdefg", "a long literal with repeated a long literal" }) |needle| {
        const search = try engine.specializeLiteralSearch(needle);
        try expect(engine.emitted_bytes < 256);
        for (0..65) |offset| {
            @memset(&buf, 'a');
            const end = offset + needle.len;
            @memcpy(buf[offset..end], needle);
            @memcpy(buf[end..][0..needle.len], needle);
            for ([_]usize{ offset, end -| 1, end, buf.len }) |n|
                try equal(std.mem.find(u8, buf[0..n], needle), search.find(buf[0..n]));
        }
    }
    for ([_]i64{ 0, 1, -1, 8, -37, std.math.minInt(i64), 0x123456789abcdef }) |mul| {
        for ([_]i64{ 0, -13, std.math.maxInt(i64) }) |add| {
            const map = try engine.specializeAffineLoop(mul, add);
            for (0..34) |len| {
                var actual: [34]i64 = undefined;
                for (&actual, 0..) |*v, i| v.* = @as(i64, @intCast(i)) *% 0x73219876abcdef01;
                var expected = actual;
                genericMap(expected[0..len], mul, add);
                map.apply(actual[0..len]);
                try std.testing.expectEqualSlices(i64, &expected, &actual);
            }
        }
    }
}

fn reportStencil(name: []const u8, engine: *const runtime.RuntimeSpecializer, bytes: usize, generic: f64, specialized: f64) void {
    const size: f64 = @floatFromInt(bytes);
    std.debug.print("futamura {s} {s} specialization_us={d} emitted_bytes={d} generic={d:.2} GB/s futamura_specialized={d:.2} GB/s speedup={d:.2}x\n", .{ name, @tagName(builtin.mode), engine.specialization_us, engine.emitted_bytes, size / generic, size / specialized, generic / specialized });
}

test "futamura live literal and affine throughput" {
    if (!runtime.native) return error.SkipZigTest;
    var engine: runtime.RuntimeSpecializer = .{};
    defer engine.deinit();
    const corpus = try allocator.alloc(u8, 16 * 1024 * 1024);
    defer allocator.free(corpus);
    const line = "let item = list[index];         ";
    @memcpy(corpus[0..line.len], line);
    var filled: usize = line.len;
    while (filled < corpus.len) : (filled *= 2) @memcpy(corpus[filled..][0..filled], corpus[0..filled]);
    var needle = "literal".*;
    std.mem.doNotOptimizeAway(&needle);
    @memcpy(corpus[corpus.len - needle.len ..], &needle);
    const search = try engine.specializeLiteralSearch(&needle);
    try expect(engine.emitted_bytes > 0 and engine.emitted_bytes < 256);
    var a: f64 = 0;
    var b: f64 = 0;
    const rounds = if (builtin.mode == .debug) 2 else 8;
    for (0..rounds) |_| {
        std.mem.doNotOptimizeAway(corpus.ptr);
        const start = Clock.now(io);
        const expected = std.mem.find(u8, corpus, &needle);
        const mid = Clock.now(io);
        const actual = search.find(corpus);
        const end = Clock.now(io);
        try equal(@as(?usize, corpus.len - needle.len), expected);
        try equal(expected, actual);
        a += @floatFromInt(start.durationTo(mid).nanoseconds);
        b += @floatFromInt(mid.durationTo(end).nanoseconds);
    }
    reportStencil("literal", &engine, corpus.len * rounds, a, b);

    var values: [4096]i64 = undefined;
    for (&values, 0..) |*v, i| v.* = @intCast(i);
    var reference = values;
    var config = [_]i64{ 8, -17 };
    std.mem.doNotOptimizeAway(&config);
    const map = try engine.specializeAffineLoop(config[0], config[1]);
    const repeats = 256;
    const start = Clock.now(io);
    for (0..repeats) |_| genericMap(&reference, config[0], config[1]);
    const mid = Clock.now(io);
    for (0..repeats) |_| map.apply(&values);
    const end = Clock.now(io);
    try std.testing.expectEqualSlices(i64, &reference, &values);
    reportStencil("affine", &engine, @sizeOf(@TypeOf(values)) * repeats, @floatFromInt(start.durationTo(mid).nanoseconds), @floatFromInt(mid.durationTo(end).nanoseconds));
}

const ane = @import("../codegen/ane/mod.zig");
const ir_ssa = @import("../ir/ssa/mod.zig");

test "neural backend Rust CLI elementwise package" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(io, .{ .sub_path = "kernel.rs", .data = "pub fn kernel(x: f32, y: f32) -> f32 { x * y + x }" });
    const path = try tmp.dir.realPathFileAlloc(io, "kernel.rs", a);
    const dest = try std.fmt.allocPrint(a, "{s}.mlpackage", .{path});
    var w: std.Io.Writer.Allocating = .init(a);
    const cmd = @import("../cli/gpu_cmd.zig");
    try equal(@as(u8, 0), try cmd.command(a, io, &.{ "emit", "--target=ane", path, dest }, &w.writer));
    for ([_][]const u8{ "program(1.3)", "func main<ios16>", "mul(", "add(" }) |s| try expect(std.mem.indexOf(u8, w.written(), s) != null);
    if (builtin.os.tag == .macos) {
        var result: std.Io.Writer.Allocating = .init(a);
        const output = try std.fmt.allocPrint(a, "{s}.run.mlpackage", .{path});
        try equal(@as(u8, 0), try cmd.command(a, io, &.{ "run", "--target=ane", path, output, "3", "4" }, &result.writer));
        try std.testing.expectEqualStrings("15\n", result.written());
    }
}

test "neural backend SSA matrix multiply and elementwise CPU parity" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ir_ssa.SsaBuilder.init(a, "kernel", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const block = try b.createBlock();
    b.switchToBlock(block);
    try b.sealBlock(block);
    const x = try b.param(0);
    const y = try b.param(1);
    const m = try b.call(7, .u64, &.{ x, y });
    try b.ret(try b.fadd(m, try b.constU64(@bitCast(@as(f64, 1)))));
    var f = try b.finish();
    defer f.deinit(a);
    const bindings = [_]ane.mil.Binding{.{ .callee = 7, .op = .matmul }};
    const left = ane.mil.Tensor{ .shape = .{ 2, 3 }, .dtype = .fp16 };
    const right = ane.mil.Tensor{ .shape = .{ 3, 2 }, .dtype = .fp16 };
    try std.testing.expectError(error.InvalidShape, ane.mil.lower(a, &f, &.{ left, left }, &bindings));
    const nodes = try ane.mil.lower(a, &f, &.{ left, right }, &bindings);
    const text = try ane.mil.emit(a, nodes);
    try expect(std.mem.indexOf(u8, text, "tensor<fp16, [2, 2]> v2 = matmul(") != null);
    const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(io, ".", a), "matrix.mlpackage" });
    try ane.package(a, io, path, nodes, text);
    const l = [_]f32{ 1, 2, 3, 4, 5, 6 };
    const r = [_]f32{ 2, 1, 0, 3, 4, 2 };
    const result = ane.predict(a, io, path, nodes, &.{ &l, &r }) catch |err| {
        if (err == error.CoreMLUnavailable) return error.SkipZigTest;
        return err;
    };
    try equal(@as(usize, 4), result.len);
    for (result, 0..) |v, i| {
        var cpu: f32 = 1;
        for (0..3) |k| cpu += l[i / 2 * 3 + k] * r[k * 2 + i % 2];
        try equal(@as(u32, @bitCast(cpu)), @as(u32, @bitCast(v)));
    }
}

test "neural backend poly dedup measures emitted AArch64 bytes and redirects calls" {
    const poly = @import("../ir/opt/poly_dedup.zig");
    const arm = @import("../codegen/aarch64.zig");
    var module: ir_ssa.Module = .{};
    defer module.deinit(allocator);
    for ([_][]const u8{ "Vec<u32>::len", "Vec<i32>::len", "Vec<usize>::len", "different", "main" }, 0..) |name, i| {
        var b = try ir_ssa.SsaBuilder.init(allocator, name, &.{.u64}, .u64);
        defer b.deinit();
        const block = try b.createBlock();
        b.switchToBlock(block);
        try b.sealBlock(block);
        const x = try b.param(0);
        try b.ret(if (i == 4) try b.call(2, .u64, &.{x}) else if (i == 3) try b.sub(x, try b.constU64(1)) else try b.add(x, try b.constU64(1)));
        _ = try module.addFunction(allocator, try b.finish());
    }
    var before = try arm.compileModule(allocator, &module, .native);
    defer before.deinit(allocator);
    var sizes: [5]usize = undefined;
    const offsets = before.fn_byte_offsets.items;
    for (&sizes, 0..) |*s, i| s.* = (if (i + 1 < sizes.len) offsets[i + 1] else before.code_words * 4) - offsets[i];
    const report = try poly.deduplicateModule(allocator, &module, .{ .code_sizes = &sizes });
    defer report.deinit(allocator);
    try std.testing.expectEqualSlices(u32, &.{ 0, 0, 0, 1, 2 }, report.aliases);
    try equal(@as(usize, 2), report.folded);
    try equal(@as(usize, 3), module.functions.items.len);
    try expect(sizes[0] > 0);
    try equal(2 * (sizes[0] + sizes[1] + sizes[2]), 3 * report.code_bytes_saved.?);
    const caller = &module.functions.items[2];
    const call = std.mem.indexOfScalar(ir_ssa.Op, caller.insts.items(.op), .call) orelse return error.MissingCall;
    try equal(@as(u32, 0), caller.insts.items(.aux)[call]);
    var after = try arm.compileModule(allocator, &module, .native);
    defer after.deinit(allocator);
    try equal(report.code_bytes_saved.?, (before.code_words - after.code_words) * 4);
}

test "neural backend Rust matrix binding and reduction" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(io, .{ .sub_path = "matrix.rs", .data =
        \\pub fn dot(x: f32, y: f32) -> f32 { x * y }
        \\pub fn sum(x: f32) -> f32 { x }
        \\pub fn kernel(x: f32, y: f32) -> f32 { sum(dot(x, y)) }
    });
    const path = try tmp.dir.realPathFileAlloc(io, "matrix.rs", a);
    const dest = try std.fmt.allocPrint(a, "{s}.mlpackage", .{path});
    var w: std.Io.Writer.Allocating = .init(a);
    const cmd = @import("../cli/gpu_cmd.zig");
    const flags = [_][]const u8{ "--target=ane", path, "--shapes=2x3,3x2", "--fp16", "--bind=matmul:dot", "--bind=reduce_sum:sum" };
    try equal(@as(u8, 0), try cmd.command(a, io, &([_][]const u8{"emit"} ++ flags), &w.writer));
    try expect(std.mem.indexOf(u8, w.written(), "reduce_sum(") != null);
    try expect(std.mem.indexOf(u8, w.written(), "matmul(") != null);
    if (builtin.os.tag == .macos) {
        var result: std.Io.Writer.Allocating = .init(a);
        try equal(@as(u8, 0), try cmd.command(a, io, &([_][]const u8{"run"} ++ flags ++ [_][]const u8{ dest, "1,2,3,4,5,6", "2,1,0,3,4,2" }), &result.writer));
        try std.testing.expectEqualStrings("90\n", result.written());
    }
}

test "neural backend shape broadcasting, relu, maximum, division and cast" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(io, .{ .sub_path = "ops.rs", .data =
        \\pub fn positive(x: f32) -> f32 { x }
        \\pub fn half(x: f32) -> f32 { x }
        \\pub fn largest(x: f32, y: f32) -> f32 { x }
        \\pub fn kernel(x: f32, y: f32) -> f32 { half(largest(positive(x - y), y) / 2.0f32) }
    });
    const path = try tmp.dir.realPathFileAlloc(io, "ops.rs", a);
    const dest = try std.fmt.allocPrint(a, "{s}.mlpackage", .{path});
    var w: std.Io.Writer.Allocating = .init(a);
    const cmd = @import("../cli/gpu_cmd.zig");
    const flags = [_][]const u8{ "--target=ane", path, "--shapes=1x3,1x1", "--bind=relu:positive", "--bind=maximum:largest", "--bind=fp16:half" };
    try equal(@as(u8, 0), try cmd.command(a, io, &([_][]const u8{"emit"} ++ flags), &w.writer));
    for ([_][]const u8{ "relu(", "maximum(", "real_div(", "sub(", "cast(" }) |s| try expect(std.mem.indexOf(u8, w.written(), s) != null);
    if (builtin.os.tag == .macos) {
        var result: std.Io.Writer.Allocating = .init(a);
        try equal(@as(u8, 0), try cmd.command(a, io, &([_][]const u8{"run"} ++ flags ++ [_][]const u8{ dest, "-6,0,6", "-2" }), &result.writer));
        try std.testing.expectEqualStrings("0,1,4\n", result.written());
    }
}

test "neural backend poly dedup pins observable function identities" {
    const poly = @import("../ir/opt/poly_dedup.zig");
    var m: ir_ssa.Module = .{};
    defer m.deinit(allocator);
    for ([_][]const u8{ "A", "B", "C", "D", "E", "address" }, 0..) |name, i| {
        var b = try ir_ssa.SsaBuilder.init(allocator, name, &.{}, if (i == 5) .ptr else .u64);
        defer b.deinit();
        const block = try b.createBlock();
        b.switchToBlock(block);
        try b.sealBlock(block);
        try b.ret(if (i == 5) try b.fnPtr(3) else try b.constU64(42));
        _ = try m.addFunction(allocator, try b.finish());
    }
    try std.testing.expectError(error.InvalidFunctionReference, poly.deduplicateModule(allocator, &m, .{ .roots = &.{6} }));
    const folded = try poly.deduplicateModule(allocator, &m, .{ .roots = &.{4} });
    defer folded.deinit(allocator);
    try std.testing.expectEqualSlices(u32, &.{ 0, 0, 0, 1, 2, 3 }, folded.aliases);
    const addr = &m.functions.items[3];
    const idx = std.mem.indexOfScalar(ir_ssa.Op, addr.insts.items(.op), .fn_ptr) orelse return error.MissingAddress;
    try equal(@as(u32, 1), addr.insts.items(.aux)[idx]);
}

const LazyEngine = @import("demand.zig").LazyJitEngine;
const lazy_main = 499;
const lazy_result = 12_345_678 + 1 + 2 + 3 + 4;

/// main -> 400 -> 300 -> 200 -> 100 -> 0. The leaf folds x0..x7 as
/// decimal digits so a register permutation changes the answer too.
fn lazyModule(a: std.mem.Allocator) !ir_ssa.Module {
    var module: ir_ssa.Module = .{};
    errdefer module.deinit(a);
    const params: [8]ir_ssa.IrType = @splat(.u64);
    for (0..lazy_main + 1) |id| {
        const main = id == lazy_main;
        var b = try ir_ssa.SsaBuilder.init(a, if (main) "main" else "digits", if (main) &.{} else &params, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        var args: [8]ir_ssa.ValueId = undefined;
        for (&args, 0..) |*arg, i| arg.* = if (main) try b.constU64(i + 1) else try b.param(@intCast(i));
        if (main) {
            try b.ret(try b.call(400, .u64, &args));
        } else if (id != 0 and id % 100 == 0) {
            const result = try b.call(@intCast(id - 100), .u64, &args);
            try b.ret(try b.add(result, try b.constU64(id / 100)));
        } else {
            const ten = try b.constU64(10);
            var value = args[0];
            for (args[1..]) |arg| value = try b.add(try b.mul(value, ten), arg);
            try b.ret(value);
        }
        _ = try module.addFunction(a, try b.finish());
    }
    return module;
}

test "lazy slot preserves eight arguments and patches only five callees out of 499" {
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.SkipZigTest;
    var module = try lazyModule(allocator);
    defer module.deinit(allocator);
    var engine: LazyEngine = undefined;
    try engine.init(allocator, &module, lazy_main);
    defer engine.deinit();
    try equal(1, engine.backend.count);
    var addresses: [500]usize = undefined;
    @memcpy(&addresses, engine.table.slots[0..500]);
    try equal(lazy_result, try engine.call(0));
    try equal(6, engine.backend.count);
    for (addresses, engine.table.slots[0..500], 0..) |before, after, i| {
        try expect(before != 0);
        try equal(i % 100 == 0, before != after);
    }
    @memcpy(&addresses, engine.table.slots[0..500]);
    try equal(lazy_result, try engine.call(0));
    try equal(6, engine.backend.count);
    try std.testing.expectEqualSlices(usize, &addresses, engine.table.slots[0..500]);
}

test "lazy slot cold SSA to exit vs eager compile and execute 500 functions" {
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag != .macos) return error.SkipZigTest;
    const a = std.heap.smp_allocator;
    var module = try lazyModule(a);
    defer module.deinit(a);
    var engine: LazyEngine = undefined;
    const start = Clock.now(io);
    try engine.init(a, &module, lazy_main);
    defer engine.deinit();
    const result = try engine.call(0);
    const middle = Clock.now(io);
    var eager = try @import("../codegen/aarch64.zig").compileModule(a, &engine.module, .native);
    defer eager.deinit(a);
    var arena = try @import("../codegen/jit.zig").JitArena.loadNamed(a, &eager, &engine.module);
    defer arena.deinit();
    const reference = try arena.call0(lazy_main);
    const end = Clock.now(io);
    try equal(lazy_result, reference);
    try equal(reference, result);
    try equal(6, engine.backend.count);
    const lazy_ns: f64 = @floatFromInt(start.durationTo(middle).nanoseconds);
    const eager_ns: f64 = @floatFromInt(middle.durationTo(end).nanoseconds);
    std.debug.print("\n[lazy slot] mode={s} lazy_compiled=6/500 lazy_ms={d:.3} eager_ms={d:.3} speedup={d:.2}x\n", .{ @tagName(builtin.mode), lazy_ns / 1e6, eager_ns / 1e6, eager_ns / lazy_ns });
    if (builtin.mode == .fast) {
        try expect(lazy_ns < 5e6);
        try expect(eager_ns >= lazy_ns * 5);
    }
}

test "lazy slot reuses 40 of 5000 functions and resolves a sparse chain through slot 4999" {
    if (!@import("../codegen/jit.zig").Lazy.supported_host) return error.SkipZigTest;
    const a = std.heap.smp_allocator;
    var module: ir_ssa.Module = .{};
    defer module.deinit(a);
    for (0..5000) |id| {
        var b = try ir_ssa.SsaBuilder.init(a, "add", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const delta: u64 = switch (id) {
            100 => 1,
            4999 => 0x1234_5678_9abc_def0,
            2500 => 3,
            else => id + 1,
        };
        const sum_arg = try b.add(try b.param(0), try b.constU64(delta));
        const next: ?ir_ssa.FnId = switch (id) {
            0...38 => @intCast(id + 1),
            100 => 4999,
            4999 => 2500,
            else => null,
        };
        try b.ret(if (next) |callee| try b.call(callee, .u64, &.{sum_arg}) else sum_arg);
        _ = try module.addFunction(a, try b.finish());
    }
    var engine: LazyEngine = undefined;
    try engine.init(a, &module, 0);
    defer engine.deinit();
    try equal(5000, engine.table.slots.len);
    for (0..2) |_| {
        try equal(920, try engine.call(100));
        try equal(40, engine.backend.count);
    }
    try equal(0x1234_5678_9abc_def6, try engine.table.call1(100, 2));
    try equal(43, engine.backend.count);
}
