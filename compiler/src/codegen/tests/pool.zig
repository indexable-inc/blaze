const std = @import("std");
const testing = std.testing;
const posix = std.posix;

test "SfiTestPool live Apple Silicon batches reset memory and recover from traps and fuel exhaustion" {
    if (!@import("../sfi/in_daemon_sfi.zig").supported) return error.SkipZigTest;
    const runner = @import("../sfi/sfi_test_runner.zig");
    const Builder = @import("../../accel/inproc_sfi_exec.zig").SfiBuilder;
    var pool = try runner.SfiTestPool.init(testing.allocator);
    defer pool.deinit();

    // Each guest requires a clean last byte, stores its marker, checks the
    // write by reading it back and deliberately leaves the page dirty.
    const exit = 0xd61f0300; // br x24
    const load = 0x38644b40; // ldrb w0, [x26, w4, uxtw]
    var storage: [256][9]u32 = undefined;
    var tests: [storage.len]runner.TestEntry = undefined;
    for (&tests, &storage, 0..) |*entry, *words, i| {
        var builder = Builder{ .storage = words };
        try builder.movz(4, 65535);
        try builder.emit(load);
        try builder.storeByte(65535, @intCast(i % 255 + 1));
        try builder.emit(load | 1); // ldrb w1, [x26, w4, uxtw]
        try builder.emit(0x4a050021); // eor w1, w1, w5
        try builder.emit(0x2a010000); // orr w0, w0, w1
        try builder.emit(exit);
        entry.* = builder.words();
    }
    // A synchronous fork/exec runner would charge reaped child work here.
    const before = posix.getrusage(posix.rusage.CHILDREN);
    const clean = try pool.runBatch(&tests, 0);
    defer clean.deinit();
    try testing.expectEqualDeep(before, posix.getrusage(posix.rusage.CHILDREN));
    try testing.expectEqual(tests.len, clean.outcomes.len);
    for (clean.outcomes) |outcome| try testing.expectEqual(.passed, outcome);
    const ns: f64 = @floatFromInt(clean.total_ns);
    std.debug.print("SfiTestPool {d} guests total_ms={d:.6} us/test={d:.6} (fork+exec reference ~1600 us/test)\n", .{
        tests.len,
        ns / 1e6,
        ns / (1e3 * @as(f64, @floatFromInt(tests.len))),
    });

    // Replace only the exit, so even the interrupted guest dirties memory.
    storage[127][8] = 0xd4200000; // brk #0
    const crash = try pool.runBatch(&tests, 0);
    defer crash.deinit();
    try testing.expectEqual(tests.len, crash.outcomes.len);
    for (crash.outcomes, 0..) |outcome, i| {
        try testing.expectEqual(@as(@TypeOf(outcome), if (i == 127) .trapped else .passed), outcome);
    }

    const guard = [_]u32{ 0xd2a00024, load, exit }; // x4 = 65536
    const fail = [_]u32{ 0xd2800020, exit }; // x0 = 1
    const spin = [_]u32{0x14000000}; // b .
    const conditional = [_]u32{ 0xb4000000, exit }; // cbz x0, .
    try testing.expectError(error.ReservedGate, pool.runBatch(&.{&.{0xd63f0320}}, 10));
    const mixed = try pool.runBatch(&.{ &guard, tests[0], &fail, &spin, tests[1], &conditional }, 10);
    defer mixed.deinit();
    try testing.expectEqualSlices(
        runner.Outcome,
        &.{ .trapped, .passed, .failed, .fuel_exhausted, .passed, .fuel_exhausted },
        mixed.outcomes,
    );

    // Three iterations take two back edges. The final fallthrough is free.
    const count = [_]u32{ 0xd2800060, 0xf1000400, 0x54ffffe1, exit }; // mov x0, #3; subs x0, x0, #1; b.ne -1
    const compare = [_]u32{ 0xd2800060, 0xd1000400, 0xb5ffffe0, exit }; // sub; cbnz x0, -1
    // The backward B must preserve Z from SUBS for the following B.EQ.
    const flags = [_]u32{ 0xd2800020, 0xf1000400, 0x14000002, 0x54000040, 0x17ffffff, exit };
    const empty = try pool.runBatch(&.{ &flags, &conditional, &fail, tests[0] }, 0);
    defer empty.deinit();
    try testing.expectEqualSlices(
        runner.Outcome,
        &.{ .fuel_exhausted, .fuel_exhausted, .failed, .passed },
        empty.outcomes,
    );
    const short = try pool.runBatch(&.{ &count, &compare, &flags, &spin }, 1);
    defer short.deinit();
    try testing.expectEqualSlices(
        runner.Outcome,
        &.{ .fuel_exhausted, .fuel_exhausted, .passed, .fuel_exhausted },
        short.outcomes,
    );
    const exact = try pool.runBatch(&.{ &count, &compare, &flags, &spin }, 2);
    defer exact.deinit();
    try testing.expectEqualSlices(runner.Outcome, &.{ .passed, .passed, .passed, .fuel_exhausted }, exact.outcomes);
}
