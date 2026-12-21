const std = @import("std");
const builtin = @import("builtin");
const pgo = @import("pgo_devirt.zig");
const Engine = pgo.DevirtEngine;
const Obj = pgo.DynTraitObj;
const expect = std.testing.expect;
const equal = std.testing.expectEqual;
const allocator = std.testing.allocator;

extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;

fn mix(acc: u64, state: u64, iters: u64) u64 {
    var result = acc;
    for (0..iters) |_| result = (result ^ state) *% 17;
    return result;
}

fn entry(engine: *Engine, id: u32) usize {
    return @atomicLoad(usize, &engine.slot_table[id], .acquire);
}

test "Tier-0 counts first-target hits and retains a balanced polymorphic site" {
    const engine = try Engine.init(allocator, 2, .{ .hot_threshold = 100 });
    defer engine.deinit();
    const add = pgo.DynVTable{ .call = try engine.emitJitCallee(.add_const) };
    const xor = pgo.DynVTable{ .call = try engine.emitJitCallee(.xor_mul) };
    const a = Obj{ .state = 3, .vtable = &add };
    const b = Obj{ .state = 7, .vtable = &xor };
    const before = entry(engine, 1);
    const slot = &engine.profiles[1];
    try equal(11, try engine.call(1, &b, 11, 0));
    try equal(0, slot.observed_callee_ptr);
    try equal(161, try engine.call(1, &a, 11, 50));
    try expect(!try engine.tryPromote(1, .direct_bl));
    try equal(mix(11, 7, 50), try engine.call(1, &b, 11, 50));
    try equal(1, slot.callsite_id);
    try equal(@intFromPtr(add.call), slot.observed_callee_ptr);
    try equal(100, slot.total_hits);
    try equal(50, slot.mono_hits);
    try equal(500, slot.monoRatioPermille());
    try expect(!try engine.tryPromote(1, .inlined));
    try equal(before, entry(engine, 1));
    try equal(0, slot.tier);
    try equal(0, engine.profiles[0].total_hits);

    var boundary = slot.*;
    boundary.total_hits = 4_000_000_000;
    boundary.mono_hits = 3_800_000_000;
    try equal(950, boundary.monoRatioPermille());
    try expect(boundary.isMonomorphicHot(100));
    boundary.mono_hits -= 1;
    try expect(!boundary.isMonomorphicHot(100));
}

// Decode signed imm26 in instruction units relative to the BL itself.
fn checkCalls(addr: usize, expected: ?usize) !void {
    const words: [*]const u32 = @ptrFromInt(addr);
    var calls: usize = 0;
    var indirect: usize = 0;
    for (words[0..64], 0..) |word, i| {
        if (word == 0xd65f03c0) {
            try equal(1, indirect);
            return equal(@as(usize, @intFromBool(expected != null)), calls);
        }
        if (word & 0xfffffc1f == 0xd63f0000) {
            try equal(0xd63f0200, word);
            indirect += 1;
        }
        if (word & 0xfc000000 == 0x94000000) {
            const offset: i26 = @truncate(@as(i32, @bitCast(word)));
            const pc: isize = @intCast(addr + 4 * i);
            try equal(expected orelse return error.UnexpectedCall, @as(usize, @intCast(pc + @as(isize, offset) * 4)));
            calls += 1;
        }
    }
    return error.MissingReturn;
}

test "96 percent mono publishes direct BL and inlined loops" {
    const engine = try Engine.init(allocator, 2, .{ .hot_threshold = 100 });
    defer engine.deinit();
    const xor = pgo.DynVTable{ .call = try engine.emitJitCallee(.xor_mul) };
    const add = pgo.DynVTable{ .call = try engine.emitJitCallee(.add_const) };
    const a = Obj{ .state = 0x123456789abcdef0, .vtable = &xor };
    const b = Obj{ .state = 7, .vtable = &add };
    inline for (.{ .direct_bl, .inlined }, 0..) |mode, id| {
        const before = entry(engine, id);
        try equal(mix(3, a.state, 96), try engine.call(id, &a, 3, 96));
        try equal(31, try engine.call(id, &b, 3, 4));
        try equal(960, engine.profiles[id].monoRatioPermille());
        try expect(try engine.tryPromote(id, mode));
        const after = entry(engine, id);
        try expect(before != after);
        try equal(id + 1, engine.profiles[id].tier);
        try expect(engine.swap_ns[id] < 1000);
        try checkCalls(after, if (id == 0) @intFromPtr(xor.call) else null);
        try equal(3, try engine.call(id, &a, 3, 0));
        try equal(mix(3, a.state, 257), try engine.call(id, &a, 3, 257));
        try equal(0, engine.profiles[id].deopt_count);
    }
}

test "guard misses dispatch the alternate target per iteration and retain the fast path" {
    const engine = try Engine.init(allocator, 2, .{ .hot_threshold = 100 });
    defer engine.deinit();
    const add = pgo.DynVTable{ .call = try engine.emitJitCallee(.add_const) };
    const xor = pgo.DynVTable{ .call = try engine.emitJitCallee(.xor_mul) };
    const a = Obj{ .state = 5, .vtable = &add };
    const b = Obj{ .state = 91, .vtable = &xor };
    inline for (.{ .direct_bl, .inlined }, 0..) |mode, id| {
        try equal(501, try engine.call(id, &a, 1, 100));
        try expect(try engine.tryPromote(id, mode));
        const promoted = entry(engine, id);
        try equal(mix(13, 91, 37), try engine.call(id, &b, 13, 37));
        try equal(37, engine.profiles[id].deopt_count);
        const other = Obj{ .state = 9, .vtable = &add };
        try equal(40, try engine.call(id, &other, 4, 4));
        try equal(501, try engine.call(id, &a, 1, 100));
        try equal(37, engine.profiles[id].deopt_count);
        try equal(promoted, entry(engine, id));
    }
}

test "live dispatch throughput across all three tiers" {
    const engine = try Engine.init(allocator, 3, .{ .hot_threshold = 100 });
    defer engine.deinit();
    const add = pgo.DynVTable{ .call = try engine.emitJitCallee(.add_const) };
    const obj = Obj{ .state = 19, .vtable = &add };
    for (0..3) |id| try equal(1901, try engine.call(@intCast(id), &obj, 1, 100));
    try expect(try engine.tryPromote(1, .direct_bl));
    try expect(try engine.tryPromote(2, .inlined));
    const n = 1_000_000;
    var best: [3]u64 = @splat(std.math.maxInt(u64));
    for (0..6) |round| {
        for (0..3) |i| {
            const id: u32 = @intCast((round + i) % 3);
            const start = clock_gettime_nsec_np(.UPTIME_RAW);
            const result = try engine.call(id, &obj, 1, n);
            const elapsed = clock_gettime_nsec_np(.UPTIME_RAW) - start;
            try equal(1 + n * 19, result);
            best[id] = @min(best[id], elapsed);
        }
    }
    std.debug.print("[PGO_DEVIRT] n={d} best_ns tier0_blr={d} tier1_bl={d} tier1_inline={d} swap_ns={d}/{d}\n", .{
        n, best[0], best[1], best[2], engine.swap_ns[1], engine.swap_ns[2],
    });
    if (builtin.mode == .fast) {
        try expect(best[1] < best[0]);
        try expect(best[2] < best[0]);
    }
}

fn subtract(acc: u64, state: u64) callconv(.c) u64 {
    return acc -% state;
}

test "opaque C target retains guarded call semantics when inlining is requested" {
    const engine = try Engine.init(allocator, 1, .{ .hot_threshold = 2 });
    defer engine.deinit();
    const opaque_table = pgo.DynVTable{ .call = &subtract };
    const obj = Obj{ .state = 3, .vtable = &opaque_table };
    try equal(4, try engine.call(0, &obj, 10, 2));
    try expect(try engine.tryPromote(0, .inlined));
    try equal(1, engine.profiles[0].tier);
    try equal(1, try engine.call(0, &obj, 10, 3));
    try equal(0, engine.profiles[0].deopt_count);
    try expect(!try engine.tryPromote(0, .direct_bl));
}
