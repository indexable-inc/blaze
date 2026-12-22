//! Spread one crate's items over the cores. Each lane owns its memory and its
//! query stack; lanes meet only in the database, which any lane may ask.
const std = @import("std");
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const WorkerCtx = @import("../fast/work_pool.zig").WorkerCtx;

pub const Team = struct {
    /// Null inside a job of the pool, which cannot dispatch again.
    pool: ?*WorkPool = null,

    // Large enough that neighbours share warm lines, small enough that one
    // expensive body does not hold back a long tail behind it.
    const batch = 16;

    pub fn size(self: Team) u32 {
        return if (self.pool) |p| @intCast(p.threadCount()) else 1;
    }

    /// Calls `func(ctx, lane, i)` once for each `i`. Lane numbers are below `size`.
    pub fn each(self: Team, count: usize, ctx: anytype, comptime func: fn (@TypeOf(ctx), usize, usize) void) void {
        const p = self.pool orelse {
            for (0..count) |i| func(ctx, 0, i);
            return;
        };
        const Shared = struct { next: std.atomic.Value(usize) = .init(0), count: usize, ctx: @TypeOf(ctx) };
        var shared: Shared = .{ .count = count, .ctx = ctx };
        p.parallelFor(p.threadCount(), &shared, struct {
            fn run(s: *Shared, lane: usize, _: *WorkerCtx) void {
                while (true) {
                    const start = s.next.fetchAdd(batch, .monotonic);
                    if (start >= s.count) return;
                    for (start..@min(s.count, start + batch)) |i| func(s.ctx, lane, i);
                }
            }
        }.run);
    }
};

test "rust.session a team visits each item once" {
    const t = std.testing;
    const pool = try WorkPool.initWithArena(t.allocator, t.io, 4, 0);
    defer pool.deinit();
    var seen: [1000]std.atomic.Value(u8) = @splat(.init(0));
    const visit = struct {
        fn visit(s: []std.atomic.Value(u8), lane: usize, i: usize) void {
            std.debug.assert(lane < 4);
            _ = s[i].fetchAdd(1, .monotonic);
        }
    }.visit;
    for ([_]Team{ .{}, .{ .pool = pool } }) |team| team.each(seen.len, @as([]std.atomic.Value(u8), &seen), visit);
    for (&seen) |*s| try t.expectEqual(2, s.load(.monotonic));
}
