//! zig run -O ReleaseFast src/rust/host/bench.zig
const std = @import("std");
const bridge = @import("bridge.zig");

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const n = 100000;
    const trees = try a.alloc(bridge.Tree, n);
    const storage = try a.alloc(bridge.Tree, n);
    const buf = try a.alloc(u8, n * 24);
    for (trees, 0..) |*slot, i| {
        slot.* = .{ .ident = .{
            .symbol = "value",
            .prefix = .normal,
            .span = @fromBackingInt(@as(u32, @intCast(i + 1))),
        } };
    }
    const frame = try bridge.encode(buf, trees);
    _ = try bridge.decode(frame, storage);
    const clock = std.Io.Clock.awake;
    const start = clock.now(init.io);
    const rounds = 100;
    for (0..rounds) |_| {
        const result = try bridge.decode(try bridge.encode(buf, trees), storage);
        std.mem.doNotOptimizeAway(result.ptr);
    }
    const ns = start.durationTo(clock.now(init.io)).nanoseconds;
    std.debug.print("{d} bytes {d} ns/round {d} MB/s per core\n", .{
        frame.len,                                @divTrunc(ns, rounds),
        @divTrunc(frame.len * rounds * 1000, ns),
    });
}
