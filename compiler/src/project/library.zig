//! The pinned standard library, which every package and every one-file program is built on.
const std = @import("std");
const session = @import("../rust/session.zig");
const files = @import("files.zig");
const graph = @import("../rust/package/mod.zig");
const Replay = @import("scripts.zig").Replay;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const now = @import("../accel/platform.zig").now;
const Meter = @import("../fast/meter.zig").Meter;
const A = std.mem.Allocator;
const S = []const u8;

/// What the library in `dir` is built from. Its missing script outputs are reported, not refused.
pub fn plan(a: A, io: std.Io, dir: S, o: graph.Options) !session.Session.Plan {
    const previous = files.enter(.{ .io = io, .roots = &.{dir} });
    defer _ = files.enter(previous);
    var p = try session.Session.sysroot(a, io, dir, o, files.Reader.read);
    p.scoring = true;
    return p;
}

pub const Library = struct {
    front: session.Session,
    plan: session.Session.Plan,
    /// Set by `index`.
    db: ?*session.Database = null,
    graph_ns: u64,
    graph_instructions: u64,
    /// Of all crates together.
    names_instructions: u64,

    /// Every crate of the library in `dir` with its names. `home` holds outputs of its build scripts.
    pub fn open(a: A, backing: A, io: std.Io, dir: S, o: graph.Options, home: ?S, pool: ?*WorkPool) !Library {
        const start = now();
        const meter = Meter.start(.thread);
        var units = try plan(a, io, dir, o);
        var roots: []const S = &.{dir};
        var replay = if (home) |h| try Replay.open(a, io, h) else null;
        defer if (replay) |*r| r.close();
        if (replay) |*r| {
            try r.outputs(a, &units, .library);
            roots = try a.dupe(S, &.{ dir, r.store.home });
        }
        const planned = now() - start;
        const instructions = meter.spent();
        var l = try build(a, backing, io, units, roots, pool);
        l.graph_ns = planned;
        l.graph_instructions = instructions;
        return l;
    }

    /// The library that `units` describes. The outputs of its scripts are below `roots`, as its sources are.
    pub fn build(a: A, backing: A, io: std.Io, given: session.Session.Plan, roots: []const S, pool: ?*WorkPool) !Library {
        var units = given;
        var front = try session.Session.init(a, &.{});
        front.lane = .init(backing);
        errdefer front.lane.deinit();
        const built = try files.build(&units, &front, .{ .io = io, .roots = roots }, pool);
        return .{ .front = front, .plan = units, .graph_ns = 0, .graph_instructions = 0, .names_instructions = built };
    }

    /// Finds the impls of the library. A few that it cannot place do not stop the programs on top.
    pub fn index(l: *Library, a: A, backing: A, lanes: u32) !session.Database.Worker {
        const db = try a.create(session.Database);
        db.* = try l.front.queries(lanes);
        l.db = db;
        var q = db.worker(a, 0);
        q.query_scratch = backing;
        q.buildIndex() catch |err| switch (err) {
            error.Reported, error.Cycle => if (!db.indexed) return error.IncompleteLibraryIndex,
            else => return err,
        };
        @import("../rust/body/mod.zig").stored.release(&q);
        return q;
    }

    pub fn load(a: A, backing: A, io: std.Io, o: graph.Options, pool: ?*WorkPool) !Library {
        var l = try open(a, backing, io, try session.pinned(a), o, try files.corpus(a), pool);
        _ = try l.index(a, backing, if (pool) |p| @intCast(p.threadCount()) else 1);
        return l;
    }

    /// A session that sees the library and nothing that another program added.
    pub fn program(l: *const Library, a: A) !session.Session {
        var front = try session.Session.init(a, l.front.crates.items);
        front.base = l.db;
        return front;
    }
};
