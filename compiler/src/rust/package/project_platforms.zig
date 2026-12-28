//! What `blaze lock` pins: the outside crates of the project on every supported machine for every supported target, as
//! a whole, with the default features, with tests, and with tests and all features. So the lock of one machine serves
//! all.
//!
//! Each pair of host and target is resolved as its own build does it. The hosts by themselves are not enough. A crate
//! that only Windows uses can have a build script, whose crates differ by host: a build for Windows on Linux then
//! needs a crate that no build of a machine for itself does.
//!
//! Then each of these builds of the whole project has an answer among the pins. It finds it, as it chooses among the
//! pins alone (`project_lock.preferences`): a version that is pinned for another platform, and needs what no build here
//! does, is a dead end for it like any other. A package by itself needs less, so nearly always it finds its answer
//! there too. It can miss it where one version fits two requests, as the resolver then does not try a second version
//! beside the first: what comes first in the package alone can be another version than in the project.
const std = @import("std");
const m = @import("model.zig");
const graph = @import("mod.zig");
const project = @import("project.zig");
const project_lock = @import("project_lock.zig");
const cfg = @import("cfg.zig");
const failure = @import("failure.zig");
const Lock = @import("lock.zig").Lock;
const A = std.mem.Allocator;
const Io = std.Io;
const S = m.S;
const assert = std.debug.assert;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const ArrayList = std.ArrayList;
const StringArrayHashMapUnmanaged = std.StringArrayHashMapUnmanaged;

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

/// Pins what the project around `dir` uses anywhere. Nothing is written if this machine cannot build it for itself, or
/// if another try can end better (`failure.mayPass`). A build for another machine or target that has no answer is left
/// out, and `c.note` says which and why.
pub fn updateLock(a: A, c: *graph.Cache, dir: S) !void {
    var run: Run = try .of(a, c, dir);
    try run.write(c);
}

/// Like `updateLock` with what is here, and once more with `online` if what this machine lacks can help.
/// `here` has the note and the clash of both.
pub fn updateLockFrom(a: A, here: *graph.Cache, online: *graph.Cache, dir: S) !void {
    const first: anyerror!Run = Run.of(a, here, dir);
    const better = if (first) |run| run.old else |err| failure.conflict(err) or failure.unfetched(err);
    if (!better) return (try first).write(here);
    updateLock(a, online, dir) catch |err| {
        if (err == error.OutOfMemory or err == error.Canceled) return err;
        const run = first catch {
            if (online.clash.len != 0 and !eq(online.clash, here.clash)) {
                here.clash = try mem.join(a, "\n", &.{ here.clash, online.clash });
            }
            return err;
        };
        // This machine has its answer, so it gets its lock.
        try run.write(here);
        const why = if (online.clash.len == 0) "" else try mem.concat(a, u8, &.{ ": ", online.clash });
        const row = "note: could not look for newer versions: {t}{s}";
        mem.sort(S, run.unknown.items, {}, struct {
            fn less(_: void, x: S, y: S) bool {
                return mem.lessThan(u8, x, y);
            }
        }.less);
        for (run.unknown.items) |line| try note(a, here, line);
        try note(a, here, try fmt.allocPrint(a, row, .{ err, why }));
        return;
    };
    here.note = online.note;
    here.clash = "";
}

fn note(a: A, c: *graph.Cache, line: S) !void {
    if (line.len == 0) return;
    c.note = if (c.note.len == 0) line else try mem.join(a, "\n", &.{ c.note, line });
}

const Kind = struct { name: S, testing: bool, all_features: bool };
const kinds = [_]Kind{
    .{ .name = "default features", .testing = false, .all_features = false },
    .{ .name = "tests", .testing = true, .all_features = false },
    .{ .name = "tests with all features", .testing = true, .all_features = true },
};

/// One build that the lock serves, by its place in the lists.
pub const Build = struct {
    target: usize,
    host: usize,
    kind: usize,

    pub const count = cfg.platforms.len * m.machines.len * kinds.len;

    pub fn at(i: usize) Build {
        const pair = i / kinds.len;
        return .{ .target = pair / m.machines.len, .host = pair % m.machines.len, .kind = i % kinds.len };
    }

    pub fn options(b: Build) m.Options {
        return .{
            .host = m.machines[b.host],
            .target = cfg.platforms[b.target].triple,
            .testing = kinds[b.kind].testing,
            .all_features = kinds[b.kind].all_features,
        };
    }

    /// Whether this machine makes it for itself.
    fn own(b: Build) bool {
        return eq(m.machines[b.host], m.machine) and eq(cfg.platforms[b.target].triple, m.machine);
    }
};

/// Names by what they have in common, both in the order in which they came.
const Groups = struct {
    a: A,
    of: StringArrayHashMapUnmanaged(ArrayList(S)) = .empty,

    fn add(g: *Groups, common: S, name: S) !void {
        const slot = try g.of.getOrPutValue(g.a, common, .empty);
        try slot.value_ptr.append(g.a, name);
    }
};

fn list(a: A, names: []const S, all: usize, every: S) !S {
    assert(names.len != 0);
    assert(names.len <= all);
    return if (names.len == all) every else mem.join(a, ", ", names);
}

/// The builds that have no answer, by the reason.
const Gaps = struct {
    of: StringArrayHashMapUnmanaged(std.AutoArrayHashMapUnmanaged(Build, void)) = .empty,

    fn has(g: Gaps, build: Build) bool {
        return for (g.of.values()) |builds| {
            if (builds.contains(build)) break true;
        } else false;
    }

    fn add(g: *Gaps, a: A, why: S, build: Build) !void {
        const slot = try g.of.getOrPutValue(a, why, .empty);
        try slot.value_ptr.put(a, build, {});
    }

    /// Each reason, then a line for the targets that it stops on the same machines and in the same kinds of build.
    fn text(g: Gaps, a: A) !S {
        var out: Io.Writer.Allocating = .init(a);
        const w = &out.writer;
        w.writeAll("note: blaze.lock leaves out the builds without an answer:") catch return error.OutOfMemory;
        for (g.of.keys(), g.of.values()) |why, builds| {
            var lines = mem.splitScalar(u8, why, '\n');
            while (lines.next()) |line| w.print("\n  {s}", .{line}) catch return error.OutOfMemory;
            var targets: Groups = .{ .a = a };
            for (cfg.platforms, 0..) |platform, target| {
                var hosts: Groups = .{ .a = a };
                for (m.machines, 0..) |machine, host| {
                    var failed: ArrayList(S) = .empty;
                    for (kinds, 0..) |kind, i| {
                        if (builds.contains(.{ .target = target, .host = host, .kind = i })) {
                            try failed.append(a, kind.name);
                        }
                    }
                    if (failed.items.len == 0) continue;
                    try hosts.add(try list(a, failed.items, kinds.len, "every build"), machine);
                }
                for (hosts.of.keys(), hosts.of.values()) |failed, on| {
                    const where = try list(a, on.items, m.machines.len, "every machine");
                    try targets.add(try fmt.allocPrint(a, "on {s}: {s}", .{ where, failed }), platform.triple);
                }
            }
            for (targets.of.keys(), targets.of.values()) |where, names| {
                const which = try list(a, names.items, cfg.platforms.len, "every target");
                w.print("\n    {s} {s}", .{ which, where }) catch return error.OutOfMemory;
            }
        }
        return out.written();
    }
};

const Run = struct {
    /// Holds what outlives one resolve.
    a: A,
    shared: *graph.Shared,
    l: project.Location,
    /// By their three fields.
    pins: StringArrayHashMapUnmanaged(project_lock.Pin) = .empty,
    gaps: Gaps = .{},
    /// The registry can know better: a build is left out that newer versions could have an answer for, or the index
    /// here lacks a version that is pinned.
    old: bool = false,
    /// Notes about those versions.
    unknown: ArrayList(S) = .empty,
    /// Written by the compiler, about a package whose own project has the lock.
    generated: bool = false,

    fn of(a: A, c: *graph.Cache, dir: S) !Run {
        const near = try project.locate(a, c, dir) orelse return error.ExpectedProject;
        // The project has one lock, also when the command runs in one of its packages.
        const l: project.Location = .{ .root = near.root, .dir = near.root };
        const shared = try a.create(graph.Shared);
        shared.* = .{ .cache = c, .scans = .{ .a = a } };
        var r: Run = .{ .a = a, .shared = shared, .l = l };
        try r.every(try graph.readLock(a, c.io, l.root));
        if (r.generated) return r;
        const saved = try project_lock.preferences(a, c.io, l.root);
        var pins = saved.registry.keyIterator();
        while (pins.next()) |pin| {
            const records = c.headers.get(pin.name) orelse continue;
            if (Lock.unknown(pin.version, records) == null) continue;
            r.old = true;
            const row = "note: this machine does not know {s} {s}, which blaze.lock had";
            try r.unknown.append(a, try fmt.allocPrint(a, row, .{ pin.name, pin.version }));
        }
        // Ends because each round has only pins of the round before, and goes on only with fewer.
        while (true) {
            const before = r.pins;
            var lock: Lock = .{ .only = true };
            for (before.values()) |pin| try project_lock.allow(a, &lock, pin.name, pin.version);
            r.pins = .empty;
            try r.every(lock);
            assert(r.pins.count() <= before.count());
            if (r.pins.count() == before.count()) return r;
        }
    }

    fn write(r: *const Run, c: *graph.Cache) !void {
        if (r.generated) return;
        try project_lock.write(r.a, c.io, r.l.root, r.pins.values());
        if (r.gaps.of.count() == 0) return;
        try note(r.a, c, try r.gaps.text(r.a));
    }

    /// Adds the pins of each build as `lock` has it choose.
    fn every(r: *Run, lock: Lock) !void {
        // Its errors come first, before anything is fetched for another platform.
        for ([_]bool{ true, false }) |own| {
            for (0..Build.count) |i| {
                const build: Build = .at(i);
                if (build.own() != own or r.gaps.has(build)) continue;
                try r.resolve(build, lock);
                if (r.generated) return;
            }
        }
    }

    fn resolve(r: *Run, build: Build, lock: Lock) !void {
        const c = r.shared.cache;
        var scratch: heap.ArenaAllocator = .init(heap.page_allocator);
        defer scratch.deinit();
        var cache: graph.Cache = .forPlatform(scratch.allocator(), r.shared);
        c.clash = "";
        const found = project.resolve(scratch.allocator(), &cache, r.l, build.options(), lock);
        if (build.own()) c.note = try r.a.dupe(u8, cache.note);
        const built = found catch |err| {
            const about = if (cache.clash.len != 0) cache.clash else c.clash;
            if (build.own()) {
                c.clash = try r.a.dupe(u8, about);
                return err;
            }
            const why = try fmt.allocPrint(r.a, "{t}{s}{s}", .{ err, if (about.len == 0) "" else ": ", about });
            if (failure.mayPass(err)) {
                const opts = build.options();
                const where = "{s}\n  {s} on {s}: {s}";
                c.clash = try fmt.allocPrint(r.a, where, .{ why, opts.target, opts.host, kinds[build.kind].name });
                return err;
            }
            c.clash = "";
            // Nothing has a newer version where every crate is of the project itself.
            r.old = r.old or (failure.conflict(err) and c.headers.count() != 0);
            return r.gaps.add(r.a, why, build);
        };
        r.generated = project.generated(built.project) != null;
        for (built.outside) |pin| {
            const slot = try r.pins.getOrPut(r.a, try mem.join(r.a, " ", &.{ pin.name, pin.version, pin.dir }));
            if (!slot.found_existing) slot.value_ptr.* = .{
                .name = try r.a.dupe(u8, pin.name),
                .version = try r.a.dupe(u8, pin.version),
                .dir = try r.a.dupe(u8, pin.dir),
            };
        }
    }
};
