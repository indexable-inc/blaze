//! The pinned standard library, which every package and every one-file program is built on.
const std = @import("std");
const session = @import("../rust/session.zig");
const files = @import("files.zig");
const graph = @import("../rust/package/mod.zig");
const Replay = @import("replay.zig").Replay;
const Uses = @import("replay.zig").Uses;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const now = @import("../accel/platform.zig").now;
const Meter = @import("../fast/meter.zig").Meter;
const library_image = @import("library_image.zig");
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
    /// Null when the library came from an image.
    plan: ?session.Session.Plan,
    image: ?library_image.Image = null,
    /// Where `keep` writes.
    place: ?library_image.Place = null,
    /// The outputs of scripts that it was read with.
    uses: Uses = .{},
    /// Why there is an image, and it was not used.
    refused: ?anyerror = null,
    /// The error in an answer that kept the image from being written, because no source names it.
    strange: ?anyerror = null,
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
        var uses: Uses = .{};
        var replay = if (home) |h| try Replay.open(a, io, h) else null;
        defer if (replay) |*r| r.close();
        if (replay) |*r| {
            uses = try r.outputs(a, &units);
            roots = try a.dupe(S, &.{ dir, r.store.home });
        }
        const planned = now() - start;
        const instructions = meter.spent();
        var l = try build(a, backing, io, units, roots, pool);
        l.uses = uses;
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

    /// The library with all that earlier builds of this machine found out about it.
    pub fn load(a: A, backing: A, io: std.Io, o: graph.Options, pool: ?*WorkPool) !Library {
        const dir = try session.pinned(a);
        // An image is not mapped on Windows yet, so there none is written either.
        if (@import("builtin").os.tag == .windows) {
            var l = try open(a, backing, io, dir, o, try files.corpus(a), pool);
            _ = try l.index(a, backing, if (pool) |p| @intCast(p.threadCount()) else 1);
            return l;
        }
        const home = std.mem.span(@import("../fast/os_fast.zig").getenv("HOME") orelse return error.MissingHome);
        var refused: ?anyerror = null;
        const scripts = try @import("replay.zig").identity(a, io, try files.corpus(a));
        const place: library_image.Place = try .of(a, io, home, dir, o, scripts);
        const image = place.load(a, backing) catch |err| none: {
            refused = err;
            break :none null;
        };
        if (image) |x| {
            if (try x.root.uses.current(a, io, try files.corpus(a))) return mapped(a, backing, place, x);
            x.close();
        }
        var l = try open(a, backing, io, dir, o, try files.corpus(a), pool);
        l.refused = refused;
        // With the address taken there is a good image, which another library of this process uses.
        if (refused == null or refused.? != error.ImageAddressTaken) l.place = place;
        _ = try l.index(a, backing, if (pool) |p| @intCast(p.threadCount()) else 1);
        return l;
    }

    pub fn mapped(a: A, backing: A, place: library_image.Place, x: library_image.Image) !Library {
        const root = x.root;
        var crates: std.ArrayList(*const @import("../rust/names/crate.zig").Crate) = .empty;
        try crates.appendSlice(a, root.crates);
        const front: session.Session = .{ .a = a, .symbols = root.db.symbols, .libraries = &.{}, .crates = crates, .global = root.global, .lane = .init(backing) };
        return .{ .front = front, .plan = null, .image = x, .uses = root.uses, .place = place, .db = root.db, .graph_ns = 0, .graph_instructions = 0, .names_instructions = 0 };
    }

    /// Bytes to reserve for a first image. Only those that it fills cost anything, and growing copies all of them again.
    const usual: usize = if (@import("builtin").is_test) 0 else 640 << 20;

    /// Writes what this build found out for the next one. Returns the size of a new image.
    pub fn keep(l: *Library, backing: A) !?usize {
        const place = l.place orelse return null;
        if (l.image != null and l.db.?.memo.bodies.load(.monotonic) == 0) return null;
        return try place.save(&l.strange, backing, .{ .global = l.front.global.?, .db = l.db.?, .crates = l.front.crates.items, .uses = l.uses }, if (l.image) |x| x.memory.len else usual);
    }

    /// One image is open at a time. A process that ends anyway saves itself the time that this takes.
    pub fn close(l: *Library) void {
        if (l.image) |x| x.close();
        l.* = undefined;
    }

    /// A session that sees the library and nothing that another program added. `backing` takes back what is freed, as
    /// an arena does not: the tables for one crate are often larger than the crate.
    pub fn program(l: *const Library, a: A, backing: A) !session.Session {
        var front = try session.Session.init(a, l.front.crates.items);
        front.lane = .init(backing);
        front.base = l.db;
        return front;
    }
};
