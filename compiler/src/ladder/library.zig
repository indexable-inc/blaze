//! The pinned library as the base of one-file programs, for the run rung.
const std = @import("std");
const mono = @import("../rust/mono/mod.zig");
const programs = @import("../rust/mono/programs.zig");
const session = @import("../rust/session.zig");
const names = @import("names.zig");
const graph = @import("../rust/package/mod.zig");
const work = @import("../fast/work_pool.zig");
const A = std.mem.Allocator;
const S = []const u8;

pub const Library = struct {
    front: session.Session,
    db: *session.Database,

    pub fn load(a: A, io: std.Io) !Library {
        const dir = try session.pinned(a);
        const previous = names.enter(.{ .io = io, .base = dir });
        defer _ = names.enter(previous);
        var plan = try session.Session.sysroot(a, io, dir, names.Reader.read);
        plan.scoring = true;
        var front = try session.Session.init(a, &.{});
        while (try plan.next(&front, names.Reader.read)) |_| {}
        const db = try a.create(session.Database);
        db.* = try front.queries(1);
        var q = db.worker(a, 0);
        q.buildIndex() catch |err| switch (err) {
            error.Reported, error.Cycle => if (!db.indexed) return error.IncompleteLibraryIndex,
            else => return err,
        };
        return .{ .front = front, .db = db };
    }

    /// Each program sees only the library, never an earlier program.
    pub fn compile(l: *const Library, a: A, source: S, workers: ?*work.WorkPool, out: *mono.Product) !void {
        var front = try session.Session.init(a, l.front.crates.items);
        front.base = l.db;
        try mono.onTop(a, &front, source, workers, out, .rust2024, &.{});
    }

    /// The same with one published crate, which also comes back for the oracle.
    pub fn compileWith(l: *const Library, a: A, io: std.Io, p: programs.Packaged, source: S, workers: ?*work.WorkPool, out: *mono.Product) !graph.Unit {
        const home = try @import("graph.zig").defaultHome(a);
        const src = try std.fs.path.join(a, &.{ home, "src" });
        const dir = try std.fs.path.join(a, &.{ src, p.package });
        var cache: graph.Cache = .{ .a = a, .io = io, .src_dir = src, .index_dir = try std.fs.path.join(a, &.{ home, "index" }) };
        const units = try graph.plan(a, &cache, dir, .{ .use_lock = true });
        const root = try session.libraryUnit(units, dir);
        const unit = units[root];
        // rustc would run a build script or a macro unconfined.
        if (unit.build_script != null or unit.dependencies.len != 0) return error.GapPackagedDependencies;
        var front = try session.Session.init(a, l.front.crates.items);
        front.base = l.db;
        const previous = names.enter(.{ .io = io, .base = dir });
        defer _ = names.enter(previous);
        var plan = try session.Session.Plan.init(a, units, root);
        const c = try plan.next(&front, names.Reader.read) orelse return error.InvalidBuildOrder;
        try mono.onTop(a, &front, source, workers, out, .rust2024, &.{.{ .name = p.extern_name, .crate = c }});
        return unit;
    }
};

pub fn text(a: A, name: S) !?S {
    for (programs.all) |p| if (std.mem.eql(u8, p.name, name)) return try std.mem.concat(a, u8, &.{ programs.head, p.body, "\n" });
    return null;
}
