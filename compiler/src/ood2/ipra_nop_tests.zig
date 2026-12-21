const std = @import("std");
const fast = @import("builtin").mode == .fast;
const p = @import("zero_abi_ipra.zig");
const g = @import("nop_patch_guards.zig");
const expect = std.testing.expect;
const eq = std.testing.expectEqual;
const fails = std.testing.expectError;
const print = std.debug.print;

extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;
fn now() u64 {
    return clock_gettime_nsec_np(.UPTIME_RAW);
}
fn ratio(a: u64, b: u64) f64 {
    return @as(f64, @floatFromInt(a)) / @as(f64, @floatFromInt(b));
}
fn bit(r: u5) u32 {
    return @as(u32, 1) << r;
}

test "shared descendant, exact masks, live conflicts and cycles" {
    const graph = p.CallGraph{ .functions = &.{
        .{ .calls = &.{ 1, 2 }, .local = 1, .live = 1 },
        .{ .calls = &.{3}, .local = 2, .live = 2 },
        .{ .calls = &.{3}, .local = 4, .live = 4 },
        .{ .local = 8 },
    } };
    const plan = try p.computeIpraPlan(graph);
    for (graph.functions, 0..) |desc, i| {
        const node = plan.nodes[i];
        try eq(20, node.arena);
        try eq(desc.calls.len != 0, node.link != null);
        const allocated = bit(node.scratch) | if (node.link) |r| bit(r) else @as(u32, 0);
        try eq(1 + @as(u32, @intFromBool(node.link != null)), @popCount(allocated));
        var mask = allocated | desc.local;
        for (desc.calls) |child| {
            const clobber = plan.nodes[child].clobber;
            try eq(0, (desc.live | allocated) & clobber);
            mask |= clobber;
        }
        try eq(mask, node.clobber);
        try eq(0, mask & bit(20));
    }
    try fails(error.CyclicCallGraph, p.computeIpraPlan(.{ .functions = &.{ .{ .calls = &.{1} }, .{ .calls = &.{0} } } }));
    try fails(error.LiveConflict, p.computeIpraPlan(.{ .functions = &.{ .{ .calls = &.{1}, .live = 1 }, .{ .calls = &.{2} }, .{ .local = 1 } } }));
}

const arena = p.ArenaState{ .f = .{ 3, 11, 17, 29, 37, 41, 53, 67 } };
test "register returns agree with indirect returns and wrapping reference" {
    var jit = try p.Jit.init();
    defer jit.deinit();
    for ([_]p.ArenaState{ arena, .{ .f = .{ 0, ~@as(u64, 0), 2, 0, 5, 6, 7, 8 } } }) |a| {
        for ([_]u64{ 0, 1, 0xabcdef0192837465, std.math.maxInt(u64) }) |seed| {
            inline for (.{ .standard, .ipra }) |abi| {
                try std.testing.expectEqualDeep(p.refEvalOctet(&a, seed), jit.octet(abi, &a, seed));
                for ([_]u64{ 0, 1, 2, 17, 1023 }) |n|
                    try std.testing.expectEqualDeep(p.refEvalQuad(&a, seed, n), jit.quad(abi, &a, seed, n));
            }
        }
    }
}

test "IPRA loop cost" {
    var jit = try p.Jit.init();
    defer jit.deinit();
    const a = jit.stats(.standard);
    const b = jit.stats(.ipra);
    try expect(a.callee_stack_ops > 0);
    // Two subtrees, each with eight root transfers and ten callee pairs,
    // plus one scalar counter spill after both calls.
    try eq(20, a.callee_stack_ops);
    try eq(37, a.stack_ops);
    try eq(36 * 16 + 8, a.stack_bytes);
    try eq(0, b.stack_ops);
    try eq(0, b.stack_bytes);
    try eq(81, a.insts_per_call);
    try eq(36, b.insts_per_call);
    try eq(0, b.callee_stack_ops);
    try expect(a.instructions > b.instructions and a.insts_per_call > b.insts_per_call);
    try expect(a.stack_ops > b.stack_ops and a.stack_bytes > b.stack_bytes);
    const n = if (fast) 10_000_000 else 200_000;
    var times: [2]u64 = undefined;
    var results: [2]p.Quad = undefined;
    inline for (.{ .standard, .ipra }, 0..) |abi, i| {
        _ = jit.quad(abi, &arena, 5, 4096);
        const start = now();
        results[i] = jit.quad(abi, &arena, 5, n);
        times[i] = now() - start;
    }
    try std.testing.expectEqualDeep(results[0], results[1]);
    print("[IPRA_BENCH] calls={d} AAPCS64/IPRA ns={d}/{d} speedup={d:.3}x static={d}/{d} insts/call={d}/{d} stack_ops/call={d}/{d} stack_bytes/call={d}/{d}\n", .{ n, times[0], times[1], ratio(times[0], times[1]), a.instructions, b.instructions, a.insts_per_call, b.insts_per_call, a.stack_ops, b.stack_ops, a.stack_bytes, b.stack_bytes });
    if (fast) try expect(times[1] < times[0]);
}

fn check(r: g.Result, n: u64, d: u64) !void {
    try eq(d, r.deopts);
    try eq(n * 3 + d * 4, r.value);
}
fn word(pc: usize) u32 {
    return @atomicLoad(u32, @as(*const u32, @ptrFromInt(pc)), .acquire);
}
test "branch displacement boundaries and independent live sites" {
    try eq(0x16000000, try g.encodeB(1 << 27, 0));
    try eq(0x15ffffff, try g.encodeB(0, (1 << 27) - 4));
    try fails(error.OutOfRange, g.encodeB(0, 1 << 27));
    try fails(error.OutOfRange, g.encodeB((1 << 27) + 4, 0));
    try fails(error.Unaligned, g.encodeB(0, 2));
    var guards = try g.Guards.init();
    defer guards.deinit();
    try fails(error.InvalidSite, guards.tripGuard(999));
    try fails(error.InvalidSite, guards.armGuard(999));
    for ([_]u64{ 0, 1, 31, 4096 }) |n| {
        try check(guards.branch(n, true), n, n);
        try check(guards.branch(n, false), n, 0);
        try check(guards.indirect(n), n, 0);
        try check(guards.nopMulti4(n), n, 0);
        try check(guards.branchMulti4(n, &.{ 0, 0, 0, 0 }), n, 0);
        try check(guards.branchMulti4(n, &.{ 0, 0, 1, 0 }), n, n);
        for (0..2) |i| {
            const s = &guards.table.sites[i];
            const count = s.trip_count;
            try eq(0xd503201f, word(s.patch_pc));
            try check(guards.nop(i, n), n, 0);
            _ = try guards.tripGuard(i);
            try expect(!s.armed);
            try eq(count + 1, s.trip_count);
            try eq(try g.encodeB(s.patch_pc, s.slow_deopt_pc), word(s.patch_pc));
            try check(guards.nop(i, n), n, n);
            try check(guards.nop(1 - i, n), n, 0);
            _ = try guards.armGuard(i);
            try expect(s.armed);
            try eq(0xd503201f, word(s.patch_pc));
            try check(guards.nop(i, n), n, 0);
        }
    }
}

test "warm patch latency" {
    var guards = try g.Guards.init();
    defer guards.deinit();
    var t: [501]u64 = undefined;
    var a: [501]u64 = undefined;
    for (0..533) |i| {
        t[i % 501] = try guards.tripGuard(0);
        a[i % 501] = try guards.armGuard(0);
    }
    const batch_pairs = 1000;
    const batch_start = now();
    for (0..batch_pairs) |_| {
        _ = try guards.tripGuard(0);
        _ = try guards.armGuard(0);
    }
    const mean_ns = ratio(now() - batch_start, batch_pairs * 2);
    for ([_][]u64{ &t, &a }) |s| {
        std.mem.sort(u64, s, {}, std.sort.asc(u64));
        try expect(s[250] > 0);
    }
    print("[NOP_PATCH_LATENCY] mean={d:.1}ns median/min ns trip={d}/{d} arm={d}/{d}\n", .{ mean_ns, t[250], t[0], a[250], a[0] });
}
const Worker = struct {
    guards: *g.Guards,
    stop: std.atomic.Value(bool) = .init(false),
    seen: std.atomic.Value(u32) = .init(0),
    fn run(self: *Worker) void {
        const n = 8192;
        while (!self.stop.load(.acquire)) {
            const r = self.guards.nop(0, n);
            if (r.deopts > n or r.value != 3 * n + 4 * r.deopts) {
                self.seen.store(4, .release);
                return;
            }
            if (r.deopts == 0 or r.deopts == n) self.seen.store(if (r.deopts == 0) 1 else 2, .release);
        }
    }
    fn observe(self: *Worker, target: u32) !void {
        const start = now();
        while (true) {
            const v = self.seen.load(.acquire);
            if (v == target) return;
            if (v == 4) return error.InconsistentResult;
            if (now() - start > 1_000_000_000) return error.TransitionMissing;
            std.atomic.spinLoopHint();
        }
    }
};
test "RX worker checks mixed iterations and both transitions" {
    var guards = try g.Guards.init();
    defer guards.deinit();
    var w = Worker{ .guards = &guards };
    const thread = try std.Thread.spawn(.{}, Worker.run, .{&w});
    defer {
        w.stop.store(true, .release);
        thread.join();
    }
    try w.observe(1);
    for (0..4098) |i| {
        _ = try guards.tripGuard(0);
        if (i == 0 or i == 4097) try w.observe(2);
        _ = try guards.armGuard(0);
        if (i == 0 or i == 4097) try w.observe(1);
    }
}
test "live dispatch loop costs" {
    var guards = try g.Guards.init();
    defer guards.deinit();
    const n = if (fast) 50_000_000 else 1_000_000;
    const zeros: [4]u64 = .{ 0, 0, 0, 0 };
    var times: [5]u64 = undefined;
    inline for (0..5) |i| {
        const start = now();
        const r = switch (i) {
            0 => guards.nop(0, n),
            1 => guards.branch(n, false),
            2 => guards.indirect(n),
            3 => guards.nopMulti4(n),
            4 => guards.branchMulti4(n, &zeros),
            else => unreachable,
        };
        times[i] = now() - start;
        try check(r, n, 0);
    }
    print("[NOP_GUARD_BENCH] iterations={d} 1g(NOP/CMP+B.NE/BLR) ns={d}/{d}/{d} ns/iter={d:.4}/{d:.4}/{d:.4} | 4g(NOP/CMP+B.NE) ns={d}/{d} ns/iter={d:.4}/{d:.4} speedup={d:.3}x\n", .{
        n,
        times[0],
        times[1],
        times[2],
        ratio(times[0], n),
        ratio(times[1], n),
        ratio(times[2], n),
        times[3],
        times[4],
        ratio(times[3], n),
        ratio(times[4], n),
        ratio(times[4], times[3]),
    });
    if (fast) {
        try expect(times[0] < times[2]);
        try expect(times[3] < times[4]);
    }
}
