//! What the store lacks of the programs that a score asks for: the outputs of build scripts, and the programs that run
//! macros. Without them a crate fails for a cause that is not the compiler's, so a score does not start.
const std = @import("std");
const graph = @import("../rust/package/mod.zig");
const session = @import("../rust/session.zig");
const names = @import("names.zig");
const pool = @import("../fast/work_pool.zig");
const Replay = @import("../project/replay.zig").Replay;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const path = std.fs.path;

pub const Count = struct {
    programs: usize = 0,
    lacking: usize = 0,
    /// Roots that ask for a program that is lacking.
    roots: usize = 0,
    /// Roots for which the store has an output that is not what its script wrote. Each counts as one that is lacking.
    broken: usize = 0,

    /// A few scripts are refused for good, and their crates say so.
    pub fn enough(c: Count) bool {
        return (c.lacking + c.broken) * 100 <= c.programs;
    }

    pub fn print(c: Count, w: *Io.Writer) !void {
        try w.print("{d} of the {d} programs of build scripts and macros that these crates ask for have no output here, and {d} crates wait for one\n", .{ c.lacking, c.programs, c.roots });
        if (c.broken != 0) try w.print("{d} more crates ask for an output that was changed after its script ran, or could not be read\n", .{c.broken});
    }
};

const Id = [32]u8;

const Lane = struct {
    keep: std.heap.ArenaAllocator,
    scratch: std.heap.ArenaAllocator,
    registry: graph.Cache,
    replay: Replay,
    /// The programs asked for, and whether they are lacking.
    seen: std.AutoHashMapUnmanaged(Id, bool) = .empty,
    roots: usize = 0,
    broken: usize = 0,
    failed: ?anyerror = null,

    fn root(l: *Lane, dir: S, target: S) !void {
        _ = l.scratch.reset(.{ .retain_with_limit = 64 << 20 });
        const a = l.scratch.allocator();
        // The names rung reports what cannot be planned.
        const units = graph.plan(a, &l.registry, dir, .{ .use_lock = false, .target = target }) catch |err| return if (err == error.OutOfMemory) err else {};
        const main = session.mainUnits(a, units, dir) catch |err| return if (err == error.NoTargets) {} else err;
        var plan = try session.Plan.init(a, units, main);
        const uses = l.replay.outputs(a, &plan) catch |err| {
            if (err == error.OutOfMemory) return err;
            l.broken += 1;
            return;
        };
        var waits = false;
        for (uses.programs) |p| {
            const lacks = p.by == null or p.without_output;
            try l.seen.put(l.keep.allocator(), p.id, lacks);
            waits = waits or lacks;
        }
        l.roots += @intFromBool(waits);
    }
};

const Batch = struct {
    lanes: []Lane,
    roots: []const names.Package,
    target: S,

    fn one(b: *const Batch, i: usize, worker: *pool.WorkerCtx) void {
        const l = &b.lanes[worker.worker_id];
        if (l.failed == null) l.root(b.roots[i].root, b.target) catch |err| {
            l.failed = err;
        };
    }
};

/// Null when nothing ran with the keys of this source.
pub fn count(gpa: A, io: Io, corpus: S, roots: []const names.Package, target: S, jobs: u32) !?Count {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const lease = try pool.acquirePool(io, jobs);
    defer lease.release();
    const lanes = try a.alloc(Lane, lease.pool.threadCount());
    var open: usize = 0;
    defer for (lanes[0..open]) |*l| {
        l.replay.close();
        l.scratch.deinit();
        l.keep.deinit();
    };
    for (lanes) |*l| {
        l.* = .{ .keep = .init(gpa), .scratch = .init(gpa), .registry = undefined, .replay = undefined };
        errdefer l.keep.deinit();
        const keep = l.keep.allocator();
        l.registry = .{ .a = keep, .io = io, .src_dir = roots[0].base, .index_dir = try path.join(keep, &.{ corpus, "index" }) };
        l.replay = try Replay.open(keep, io, corpus, null) orelse {
            l.keep.deinit();
            return null;
        };
        open += 1;
    }
    var batch: Batch = .{ .lanes = lanes, .roots = roots, .target = target };
    lease.pool.parallelForSteal(roots.len, &batch, Batch.one);
    var all: std.AutoHashMapUnmanaged(Id, void) = .empty;
    var result: Count = .{};
    for (lanes) |*l| {
        if (l.failed) |err| return err;
        result.roots += l.roots;
        result.broken += l.broken;
        var it = l.seen.iterator();
        while (it.next()) |e| if (!(try all.getOrPut(a, e.key_ptr.*)).found_existing) {
            result.programs += 1;
            result.lacking += @intFromBool(e.value_ptr.*);
        };
    }
    return result;
}

test "rust.session a score starts only when a hundredth of its programs at most is lacking" {
    const t = std.testing;
    for ([_]struct { usize, usize, usize, bool }{ .{ 0, 0, 0, true }, .{ 1628, 16, 0, true }, .{ 1628, 17, 0, false }, .{ 99, 1, 0, false }, .{ 1628, 0, 17, false } }) |c|
        try t.expectEqual(c[3], (Count{ .programs = c[0], .lacking = c[1], .broken = c[2] }).enough());
}
