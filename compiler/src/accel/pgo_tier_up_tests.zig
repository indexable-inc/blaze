const std = @import("std");
const builtin = @import("builtin");
const pgo = @import("pgo_tier_up.zig");
comptime {
    _ = @import("pgo_devirt_tests.zig");
}
const Engine = pgo.AdaptiveJitEngine;
const Spec = pgo.FnSpec;
const expect = std.testing.expect;
const equal = std.testing.expectEqual;
const allocator = std.testing.allocator;

const now = @import("platform.zig").now;

fn micros(ns: u64) f64 {
    return @as(f64, @floatFromInt(ns)) / 1_000;
}

fn promoted(engine: *Engine, id: u32) !void {
    try expect(engine.waitForTier1(id, 5_000_000_000));
    try equal(pgo.SlotTier.tier1, engine.slotTier(id));
}

test "ARM64 arithmetic and slot dispatch encodings" {
    const enc = pgo.Encoding;
    try equal(@as(u32, 0x9BC2_7C05), enc.umulh);
    try equal(@as(u32, 0xAB03_0084), enc.adds);
    try equal(@as(u32, 0xBA1F_00A5), enc.adcs);
    try equal(@as(u32, 0xB82E_01ED), enc.ldadd);
    try equal(@as(u32, 0xC8DF_FD50), enc.ldar);
}

test "cold dispatch compiles only the requested slot of 512" {
    if (!pgo.supported) return error.SkipZigTest;
    const specs: [512]Spec = @splat(.{ .chain_step = .{ .add_const = 7 } });
    const engine = try Engine.init(allocator, &specs, .{});
    defer engine.deinit();
    try equal(0, engine.stats().tier0_compilations);
    try equal(49, try engine.call(511, 42, 0));
    const ns = engine.slotMetrics(511).tier0_compile_ns;
    std.debug.print("cold Tier-0 {d:.3} µs\n", .{micros(ns)});
    if (builtin.mode == .fast) try expect(ns < 20_000);
    try equal(1, engine.stats().tier0_compilations);
    try equal(0, engine.stats().tier1_promotions);
    for (0..511) |id| try equal(pgo.SlotTier.uncompiled, engine.slotTier(@intCast(id)));
}

test "invocation 64 publishes exactly one optimized entry" {
    if (!pgo.supported) return error.SkipZigTest;
    const specs = [_]Spec{.{ .chain_step = .{ .add_const = 0xffff_ffff_ffff_ffff } }};
    const engine = try Engine.init(allocator, &specs, .{ .call_threshold = 64 });
    defer engine.deinit();
    for (0..64) |i| {
        try equal(pgo.evalReference(&specs, 0, i, 0), try engine.call(0, i, 0));
        if (i < 63) try equal(pgo.SlotTier.tier0, engine.slotTier(0));
    }
    try promoted(engine, 0);
    try equal(64, engine.slotMetrics(0).hot_counter);
    try equal(1, engine.stats().tier1_promotions);
    try equal(41, try engine.call(0, 42, 0));
    try expect(engine.slotMetrics(0).hot_swap_ns < 1_000);
}

test "long baseline chain forwards the count without growing the stack" {
    if (!pgo.supported) return error.SkipZigTest;
    const specs = try allocator.alloc(Spec, 12_000);
    defer allocator.free(specs);
    for (specs[0 .. specs.len - 1], 1..) |*spec, next| {
        spec.* = .{ .chain_step = .{ .add_const = 1, .next_slot = @intCast(next) } };
    }
    specs[specs.len - 1] = .{ .hash_loop = .{} };
    const engine = try Engine.init(allocator, specs, .{ .enable_background_tier1 = false });
    defer engine.deinit();
    try equal(pgo.evalReference(specs, 0, 42, 3), try engine.call(0, 42, 3));
    try equal(specs.len, engine.stats().tier0_compilations);
}

test "backedges cannot skip the call threshold" {
    if (!pgo.supported) return error.SkipZigTest;
    const specs = [_]Spec{.{ .hash_loop = .{} }};
    const engine = try Engine.init(allocator, &specs, .{ .call_threshold = 3, .loop_threshold = 0 });
    defer engine.deinit();
    try equal(pgo.evalReference(&specs, 0, 42, 3), try engine.call(0, 42, 3));
    try equal(42, try engine.call(0, 42, 0));
    try promoted(engine, 0);
    try equal(1, engine.stats().tier1_enqueued);
}

test "both tiers agree with reference across carry and unroll boundaries" {
    if (!pgo.supported) return error.SkipZigTest;
    const specs = [_]Spec{
        .{ .field_mul_u128_loop = .{} },
        .{ .hash_loop = .{} },
        .{ .field_mul_u128_loop = .{ .mult = std.math.maxInt(u64), .addend = std.math.maxInt(u64) } },
        .{ .hash_loop = .{ .add_const = std.math.maxInt(u64), .salt1 = 0x1234_5678_9abc_def0, .salt2 = 0xffff_ffff_0000_0001 } },
    };
    const counts = [_]u64{ 0, 1, 2, 3, 4, 5, 7, 15, 16, 17, 63, 64, 65, 1001 };
    const seeds = [_]u64{ 0, 1, 0xffff_ffff, 0x8000_0000_0000_0000, 0xffff_ffff_ffff_ffff, 0xdead_beef_cafe_babe };
    for ([_]bool{ false, true }) |optimize| {
        const engine = try Engine.init(allocator, &specs, .{
            .call_threshold = 1,
            .enable_background_tier1 = optimize,
        });
        defer engine.deinit();
        for (0..specs.len) |index| {
            const id: u32 = @intCast(index);
            try equal(0, try engine.call(id, 0, 0));
            if (optimize) try promoted(engine, id);
            for (seeds) |seed| {
                for (counts) |count| {
                    try equal(pgo.evalReference(&specs, id, seed, count), try engine.call(id, seed, count));
                }
            }
            try equal(if (optimize) pgo.SlotTier.tier1 else pgo.SlotTier.tier0, engine.slotTier(id));
        }
    }
}

fn benchmark(specs: []const Spec) !void {
    const seed = 0xdead_beef_cafe_babe;
    const count = 1_000_000;
    const engine = try Engine.init(allocator, specs, .{ .call_threshold = 0, .loop_threshold = 1_000 });
    defer engine.deinit();
    // Compile separately so the baseline interval measures execution.
    try equal(seed, try engine.call(0, seed, 0));
    try equal(pgo.SlotTier.tier0, engine.slotTier(0));
    const start = now();
    const baseline = try engine.call(0, seed, count);
    const slow = now() - start;
    try promoted(engine, 0);
    const restart = now();
    const optimized = try engine.call(0, seed, count);
    const fast = now() - restart;
    const m = engine.slotMetrics(0);
    std.debug.print("{s} cold Tier-0 {d:.3} µs, slot flip {d:.3} µs, Tier-0 {d:.3} ms, Tier-1 {d:.3} ms, speedup {d:.2}x\n", .{
        @tagName(specs[0]),  micros(m.tier0_compile_ns), micros(m.hot_swap_ns),
        micros(slow) / 1000, micros(fast) / 1000,        micros(slow) / micros(@max(fast, 1)),
    });
    try equal(pgo.evalReference(specs, 0, seed, count), baseline);
    try equal(baseline, optimized);
    try equal(1, engine.stats().tier1_promotions);
    if (builtin.mode == .fast) try expect(m.tier0_compile_ns < 20_000);
    try expect(m.hot_swap_ns < 1_000);
    try expect(slow >= fast * 3);
}

test "million field multiplies promote on backedge" {
    if (!pgo.supported) return error.SkipZigTest;
    try benchmark(&.{.{ .field_mul_u128_loop = .{} }});
}

test "million hash rounds promote on backedge" {
    if (!pgo.supported) return error.SkipZigTest;
    try benchmark(&.{.{ .hash_loop = .{} }});
}

test "million indirect chain calls reduce to a multiply-add" {
    if (!pgo.supported) return error.SkipZigTest;
    try benchmark(&.{
        .{ .call_loop = .{ .callee_slot = 1 } },
        .{ .chain_step = .{ .add_const = 13, .next_slot = 2 } },
        .{ .chain_step = .{ .add_const = 0xffff_ffff_ffff_fffb } },
    });
}

const Stress = struct {
    engine: *Engine,
    specs: []const Spec,
    start: std.atomic.Value(bool) = .init(false),
    failures: std.atomic.Value(u32) = .init(0),

    fn run(self: *Stress, lane: usize) void {
        while (!self.start.load(.acquire)) std.atomic.spinLoopHint();
        for (0..4096) |i| {
            const id: u32 = @intCast(i % self.specs.len);
            const seed = (i +% lane) *% 0x9e37_79b9_7f4a_7c15;
            const count = (i + lane) % 71;
            const actual = self.engine.call(id, seed, count) catch {
                _ = self.failures.fetchAdd(1, .monotonic);
                return;
            };
            if (actual != pgo.evalReference(self.specs, id, seed, count))
                _ = self.failures.fetchAdd(1, .monotonic);
        }
    }
};

test "six callers race cold resolution and live publication across sixteen slots" {
    if (!pgo.supported) return error.SkipZigTest;
    var specs: [16]Spec = undefined;
    for (&specs, 0..) |*spec, i| spec.* = switch (i % 4) {
        0 => .{ .field_mul_u128_loop = .{} },
        1 => .{ .hash_loop = .{} },
        2 => .{ .chain_step = .{ .add_const = 23 } },
        else => .{ .call_loop = .{ .callee_slot = @intCast(i - 1) } },
    };
    const engine = try Engine.init(allocator, &specs, .{ .call_threshold = 64, .loop_threshold = 128 });
    defer engine.deinit();
    var stress = Stress{ .engine = engine, .specs = &specs };
    var threads: [6]std.Thread = undefined;
    {
        var started: usize = 0;
        defer {
            stress.start.store(true, .release);
            for (threads[0..started]) |thread| thread.join();
        }
        for (&threads, 0..) |*thread, lane| {
            thread.* = try std.Thread.spawn(.{}, Stress.run, .{ &stress, lane });
            started += 1;
        }
    }
    try equal(0, stress.failures.load(.acquire));
    for (0..specs.len) |id| try promoted(engine, @intCast(id));
    const stats = engine.stats();
    try equal(16, stats.tier0_compilations);
    try equal(16, stats.tier1_enqueued);
    try equal(16, stats.tier1_promotions);
}

test "initialization releases partial allocations and rejects invalid edges" {
    if (!pgo.supported) return error.SkipZigTest;
    const Case = struct {
        fn run(a: std.mem.Allocator) !void {
            const engine = try Engine.init(a, &.{.{ .hash_loop = .{} }}, .{});
            defer engine.deinit();
        }
    };
    try std.testing.checkAllAllocationFailures(allocator, Case.run, .{});
    try std.testing.expectError(error.InvalidTarget, Engine.init(allocator, &.{.{ .call_loop = .{ .callee_slot = 1 } }}, .{}));
    try std.testing.expectError(error.ChainCycle, Engine.init(allocator, &.{.{ .chain_step = .{ .next_slot = 0 } }}, .{}));
}
