//! zig build host-scripts && zig-out/bin/blaze-ladder-dev --scripts DIR [--all] [--top=25]
//! Compiles the build scripts that the pinned sysroot and the first 300 roots
//! of DIR/top5000.tsv need (every root with --all), and runs each one confined.
//! Every later rung reads the stored outputs from DIR/host. Work already
//! stored is not repeated. Run the installed program, not a build step: a long
//! run must not hold one of the Mac's build slots. A refused script keeps "gap: build outputs".
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const graph = @import("../rust/package/mod.zig");
const session = @import("../rust/session.zig");
const names = @import("names.zig");
const Unit = graph.Unit;
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;
const path = std.fs.path;

/// Reads outputs of earlier runs. It never compiles or executes.
pub const Replay = struct {
    store: host.images.Store,
    cache: host.Cache,

    pub fn open(a: A, io: Io, home: S) !?Replay {
        const store = try host.images.Store.open(a, io, try path.join(a, &.{ home, "host" })) orelse return null;
        return .{ .store = store, .cache = try store.cached(a, true) };
    }

    pub fn close(self: *Replay) void {
        self.cache.store.?.close(self.store.io);
    }

    pub fn outputs(self: *Replay, a: A, plan: *session.Session.Plan, from: enum { library, corpus }) !void {
        var store = self.store;
        if (from == .corpus) store.library = try store.published(a);
        const Supply = struct {
            a: A,
            store: host.images.Store,

            pub fn image(s: @This(), units: []const Unit, index: usize, id: [32]u8) !?host.Image {
                if (!try names.hasFile(s.store.io, try s.store.program(s.a, id))) return null;
                return try s.store.image(s.a, units, index, id);
            }

            pub fn refused(_: @This(), _: usize, err: anyerror) !void {
                if (err != error.MissingHostTranscript) return err;
            }
        };
        plan.scripts = try self.cache.collect(a, self.store.compiler, plan.units, plan.needed, Supply{ .a = a, .store = store });
    }
};

const Refusal = struct { script: S, err: anyerror, detail: S, plans: usize = 0 };

const Live = struct {
    a: A,
    keep: A,
    io: Io,
    w: *Io.Writer,
    builder: host.images.Builder,
    cache: *host.Cache,
    refusals: std.AutoArrayHashMapUnmanaged([32]u8, Refusal) = .empty,
    ran: std.AutoHashMapUnmanaged([32]u8, void) = .empty,
    units: []const Unit = &.{},
    id: [32]u8 = undefined,
    out_dir: ?S = null,

    pub fn image(l: *Live, units: []const Unit, index: usize, id: [32]u8) !?host.Image {
        if (l.refusals.getPtr(id)) |r| {
            r.plans += 1;
            return null;
        }
        l.units = units;
        l.id = id;
        l.out_dir = null;
        const result = try l.builder.image(l.a, units, index, id);
        l.out_dir = result.runtime.out_dir;
        try l.ran.put(l.keep, id, {});
        return result;
    }

    pub fn refused(l: *Live, index: usize, err: anyerror) !void {
        _ = l.ran.remove(l.id);
        const detail = if (l.out_dir != null) l.cache.runner.diagnostic else l.builder.diagnostic;
        const package = l.units[index].package;
        const r = Refusal{ .script = try std.fmt.allocPrint(l.keep, "{s}-{s}", .{ package.name, package.version }), .err = err, .plans = 1, .detail = try l.keep.dupe(u8, detail[0..@min(detail.len, 300)]) };
        try l.refusals.put(l.keep, l.id, r);
        try l.w.print("refused {s}: {t}: {s}\n", .{ r.script, err, std.mem.trim(u8, r.detail, " \r\n") });
        try l.w.flush();
        // These two name a directory that another run filled.
        if (err == error.ExpectedFreshOutput or err == error.ChangedHostOutput) return;
        if (l.out_dir) |dir| try l.builder.discard(dir);
    }
};

pub fn run(gpa: A, io: Io, home: S, limit: usize, top: usize, w: *Io.Writer) !u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const keep = arena.allocator();
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const dir = try Io.Dir.cwd().realPathFileAlloc(io, home, keep);
    const store_dir = try path.join(keep, &.{ dir, "host" });
    try Io.Dir.cwd().createDirPath(io, store_dir);
    const guard = try Io.Dir.cwd().createFile(io, try path.join(keep, &.{ store_dir, "lock" }), .{ .truncate = false, .lock = .exclusive });
    defer guard.close(io);
    const user = std.mem.span(@import("../store/os_fast.zig").getenv("HOME") orelse return error.MissingHome);
    const bin = try std.process.executableDirPathAlloc(io, keep);
    const builder = try host.images.Builder.install(keep, io, store_dir, try path.join(keep, &.{ user, ".blaze", "bin", "blaze" }), try path.join(keep, &.{ bin, "blaze-host-worker" }), try path.join(keep, &.{ bin, "blaze-rustc" }));
    var cache = try builder.store.cached(keep, false);
    // The library and the unpacked crates never change under a finished path.
    cache.immutable = true;
    defer cache.store.?.close(io);
    var live = Live{ .a = scratch.allocator(), .keep = keep, .io = io, .w = w, .builder = builder, .cache = &cache };
    var failed: usize = 0;
    const base = try session.pinned(keep);
    {
        const plan = try names.sysrootPlan(scratch.allocator(), io, base);
        const outputs = try cache.collect(scratch.allocator(), builder.store.compiler, plan.units, plan.needed, &live);
        live.builder.publish(keep, base, plan.units, plan.needed, outputs) catch |err| switch (err) {
            error.MissingBuildScriptOutput, error.LibraryScriptWroteFiles => try w.print("no library for compile probes: {t}: {s}\n", .{ err, live.builder.diagnostic }),
            else => return err,
        };
    }
    var packages: std.ArrayList(names.Package) = .empty;
    if (!try names.ranked(keep, io, dir, limit, &packages)) return error.ExpectedOneCorpus;
    var registry: graph.Cache = .{ .a = keep, .io = io, .src_dir = packages.items[0].base, .index_dir = try path.join(keep, &.{ dir, "index" }) };
    for (packages.items) |pkg| {
        _ = scratch.reset(.{ .retain_with_limit = 64 << 20 });
        const a = scratch.allocator();
        // The names rung reports what the graph rung could not plan.
        const units = graph.plan(a, &registry, pkg.root, .{ .use_lock = false }) catch |err| {
            if (err == error.OutOfMemory) return err;
            failed += 1;
            continue;
        };
        const plan = try session.Session.Plan.init(a, units, session.libraryUnit(units, pkg.root) catch |err| switch (err) {
            error.MissingLibraryTarget => {
                failed += 1;
                continue;
            },
        });
        _ = try cache.collect(a, builder.store.compiler, plan.units, plan.needed, &live);
    }
    try w.print("build scripts: {d} have outputs, {d} refused; {d} started now; {d} of {d} roots not planned\n", .{ live.ran.count(), live.refusals.count(), cache.executions, failed, packages.items.len });
    const Order = struct {
        fn before(_: void, x: Refusal, y: Refusal) bool {
            return x.plans > y.plans;
        }
    };
    const list = try keep.dupe(Refusal, live.refusals.values());
    std.mem.sort(Refusal, list, {}, Order.before);
    for (list[0..@min(top, list.len)]) |r| {
        try w.print("  {d} plans  {s}: {t}", .{ r.plans, r.script, r.err });
        if (r.detail.len != 0) try w.print(": {s}", .{std.mem.trim(u8, r.detail, " \r\n")});
        try w.writeByte('\n');
    }
    return @intFromBool(list.len != 0);
}
