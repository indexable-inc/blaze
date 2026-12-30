//! zig build host-scripts && zig-out/bin/blaze-ladder --scripts DIR [--all] [--jobs=4] [--no-macros | --only-macros]
//! [--top=25] --ready in place of --scripts only says whether the store has what a score of those roots asks for, and
//! whether a script would now get another answer from `rustc` than when it ran. Runs, confined, the build scripts that
//! the pinned sysroot and the first 300 roots of DIR/top5000.tsv need (every root with --all, some with --ranks=A-B),
//! for the system that --target names. This compiler compiles a script that has no program yet, and refuses it by the
//! causes if it cannot. So it does with the programs that run macro crates, which later rungs start; --no-macros leaves
//! out those that do not exist yet and that no script calls. --only-macros makes them, and runs only the scripts that
//! they need. --systems=LEDGER also runs them, or looks at them, for the other systems that the crates of that score
//! are for. Every later rung reads the stored outputs from DIR/host. Work already stored is not repeated. The scripts
//! of all roots are collected first, and run in `--jobs` processes, those that most roots wait for first: a script that
//! crashes the compiler is refused, and the others go on. Run the installed program, not a build step: a long run must
//! not hold one of the Mac's build slots. A refused script keeps "gap: build outputs".
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const graph = @import("../rust/package/mod.zig");
const session = @import("../rust/session.zig");
const names = @import("names.zig");
const united = @import("together.zig");
const ledger = @import("ledger.zig");
const system = @import("system.zig");
const queued = @import("script_queue.zig");
const Queue = queued.Queue;
const outputs = @import("outputs.zig");
const Ranks = @import("score.zig").Ranks;
const Spent = queued.Spent;
const platform = @import("../accel/platform.zig");
const host_program = @import("../project/host_program.zig");
const pool = @import("../fast/work_pool.zig");
const Prober = @import("../project/prober.zig").Prober;
const scripts = @import("../project/scripts.zig");
const Live = scripts.Live;
const Refusal = scripts.Refusal;
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;
const path = std.fs.path;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const heap = std.heap;
const json = std.json;

/// Threads of one compile by this compiler.
const threads = 4;
/// Processes that compile and run scripts at once, without `--jobs`.
pub const usual_lanes = 4;

/// What the parent tells a lane first, and what a lane answers to each task.
const Setup = struct {
    together: ?S,
    home: S,
    tools: S,
    macro_files: ?host.images.Store.MacroFiles,
    earlier: ?[32]u8,
    by: S,
    macros: bool,
};
const Task = struct { root: S, unit: usize, options: graph.Options };
const Done = struct {
    good: bool,
    ran: []const S,
    checking: []const S,
    refused: []const Refusal,
    compiled: usize,
    executions: usize,
    spent: Spent,
};

fn task(l: *Live, a: A, registry: *graph.Cache, t: Task) !Done {
    try l.prepare(t.options.target);
    l.met.clearRetainingCapacity();
    l.ran.clearRetainingCapacity();
    const before: [2]usize = .{ l.compiled, l.cache.executions };
    l.compiling = @splat(0);
    const start = platform.now();
    const own = platform.processor(.own).?;
    const children = platform.processor(.children).?;
    const running = l.cache.running;
    const units = try graph.plan(a, registry, t.root, t.options);
    if (t.unit >= units.len) return error.InvalidScriptTask;
    const targets = try a.alloc(bool, units.len);
    @memset(targets, false);
    targets[t.unit] = true;
    const found = try l.replay(a, units, targets, targets);
    var ran: [2]ArrayList(S) = @splat(.empty);
    for (l.ran.keys(), l.ran.values()) |id, r| {
        try ran[@intFromBool(r.checking)].append(a, try fmt.allocPrint(a, "{x}", .{&id}));
    }
    const good = switch (units[t.unit].target.kind) {
        .build => found.outputs[t.unit] != null,
        else => found.macros[t.unit] != null and
            try l.at(units[t.unit]).store.macrosOf(a, found.macros[t.unit].?) != null,
    };
    var spent: Spent = .{
        .compiling = l.compiling,
        .running = .{ l.cache.running - running, platform.processor(.children).? - children },
    };
    // A script that asks for a probe has it compiled while it runs.
    spent.other = .{
        @as(u64, @intCast(platform.now() - start)) -| (spent.compiling[0] + spent.running[0]),
        platform.processor(.own).? - own - spent.compiling[1],
    };
    return .{
        .spent = spent,
        .good = good,
        .ran = ran[0].items,
        .checking = ran[1].items,
        .refused = l.met.items,
        .compiled = l.compiled - before[0],
        .executions = l.cache.executions - before[1],
    };
}

/// Seconds of the clock for one compile. The longest of 5,000 crates took 255, on a Mac with other work, and ran macros
/// that have limits of their own.
const longest = 900;

/// A thread cannot be stopped from outside, so the lane ends. The parent refuses the task by name and starts another.
fn watch(l: *const Live) void {
    while (true) {
        Io.sleep(l.io, .fromSeconds(1), .awake) catch return;
        if (overdue(l.since.load(.acquire), @intCast(platform.now()))) std.process.exit(queued.too_long);
    }
}

fn overdue(since: u64, now: u64) bool {
    return since != 0 and now -| since > longest * std.time.ns_per_s;
}

test "rust.session only a compile that takes too long ends its lane" {
    const s = std.time.ns_per_s;
    for ([_]struct { u64, u64, bool }{
        .{ 0, longest * s * 2, false }, .{ s, longest * s, false }, .{ s, (longest + 2) * s, true },
        .{ 2 * s, s, false },
    }) |case| {
        try std.testing.expectEqual(case[2], overdue(case[0], case[1]));
    }
}

/// One process of a run. It reads a `Setup` and then tasks, a line each, and answers each task with a line.
pub fn lane(gpa: A, io: Io, w: *Io.Writer) !u8 {
    var arena = heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const keep = arena.allocator();
    var scratch = heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const buffer = try keep.alloc(u8, 1 << 20);
    var in = Io.File.stdin().readerStreaming(io, buffer);
    const setup = try json.parseFromSliceLeaky(
        Setup,
        keep,
        try in.interface.takeDelimiter('\n') orelse return error.MissingScriptSetup,
        .{ .allocate = .alloc_always },
    );
    const store = host.images.Store{
        .io = io,
        .home = setup.home,
        .tools = setup.tools,
        .macro_files = setup.macro_files,
        .native = try host_program.Compiler.digest(keep),
        .earlier = setup.earlier,
    };
    var log_buffer: [1024]u8 = undefined;
    var log = Io.File.stderr().writerStreaming(io, &log_buffer);
    var by: [32]u8 = undefined;
    _ = try fmt.hexToBytes(&by, setup.by);
    var live: Live = undefined;
    const lease = try pool.acquirePool(io, threads);
    defer lease.release();
    var cache: host.Cache = undefined;
    const prober = Prober{ .io = io, .source = try session.pinned(keep), .context = &live, .library = Live.probed };
    cache = try store.cached(keep, false);
    try live.open(
        keep,
        io,
        try .open(keep, store),
        null,
        &cache,
        &prober,
        by,
        &log.interface,
        setup.macros,
        lease.pool,
    );
    defer cache.store.?.close(io);
    (try std.Thread.spawn(.{}, watch, .{&live})).detach();
    try live.libraryScripts();
    const together: ?united.Together = if (setup.together) |file| try united.load(keep, io, file) else null;
    var registry: ?graph.Cache = null;
    while (try in.interface.takeDelimiter('\n')) |line| {
        _ = scratch.reset(.{ .retain_with_limit = 64 << 20 });
        const a = scratch.allocator();
        const t = try json.parseFromSliceLeaky(Task, a, line, .{ .allocate = .alloc_always });
        if (registry == null) {
            const src = try keep.dupe(u8, path.dirname(t.root).?);
            registry = .{
                .until = graph.corpus_date,
                .a = keep,
                .io = io,
                .src_dir = src,
                .index_dir = try path.join(keep, &.{ path.dirname(src).?, "index" }),
                .together = if (together) |*all| &all.features else null,
            };
        }
        const done = try task(&live, a, &registry.?, t);
        try w.print("{f}\n", .{json.fmt(done, .{})});
        try w.flush();
    }
    return 0;
}

/// Whether the store has what the roots at `ranks` ask for. Exit 1 when a score would not start.
pub fn finished(
    a: A,
    io: Io,
    home: S,
    ranks: Ranks,
    target: S,
    together: ?S,
    systems: ?S,
    jobs: u32,
    w: *Io.Writer,
) !u8 {
    var packages: ArrayList(names.Package) = .empty;
    if (!try names.ranked(a, io, home, ranks.last, &packages)) return error.ExpectedOneCorpus;
    if (packages.items.len < ranks.first) return error.EmptyCorpus;
    const chosen = packages.items[ranks.first - 1 ..];
    const all: ?united.Together = if (together) |file| try united.load(a, io, file) else null;
    const features = if (all) |*x| &x.features else null;
    var registry: graph.Cache = .{
        .until = graph.corpus_date,
        .a = a,
        .io = io,
        .src_dir = chosen[0].base,
        .index_dir = try path.join(a, &.{ home, "index" }),
        .together = features,
    };
    const more = if (systems) |file|
        try elsewhere(a, io, &registry, try ledger.load(a, io, file), chosen, target)
    else
        &.{};
    const asks = try std.mem.concat(a, outputs.Ask, &.{ try outputs.here(a, chosen, target), more });
    const found = try outputs.count(a, io, home, chosen[0].base, asks, features, jobs) orelse {
        try w.writeAll("no build script ran with the keys of this source\n");
        return 1;
    };
    try found.print(w);
    return @intFromBool(!found.enough() or found.changed.len != 0);
}

pub const Programs = enum { all, scripts, macros };

/// Adds the scripts of one root. `cache` and `registry` serve them all.
fn enqueue(
    queue: *Queue,
    a: A,
    cache: *host.Cache,
    registry: *graph.Cache,
    root: S,
    options: graph.Options,
    programs: Programs,
) !void {
    // The names rung reports what the graph rung could not plan.
    const units = graph.plan(a, registry, root, options) catch |err| {
        if (err == error.OutOfMemory) return err;
        queue.unplanned += 1;
        return;
    };
    const plan = try session.Plan.init(a, units, session.mainUnits(a, units, root) catch |err| switch (err) {
        error.OutOfMemory => return err,
        error.NoTargets => {
            queue.unplanned += 1;
            return;
        },
    });
    if (programs == .macros) {
        for (plan.needed, plan.units) |*needed, unit| {
            if (unit.target.kind != .proc_macro) needed.* = false;
        }
    }
    try queue.add(a, cache, root, options, plan.units, plan.needed, programs != .scripts);
}

/// The plans that a score makes besides those for this system: by what the last one, `table`, found against a crate,
/// for other systems and with the features of its documentation.
fn elsewhere(
    a: A,
    io: Io,
    registry: *graph.Cache,
    table: ledger.Table,
    chosen: []const names.Package,
    target: S,
) ![]const outputs.Ask {
    var list: ArrayList(outputs.Ask) = .empty;
    for (chosen) |pkg| {
        const root = table.getPtrConst(.corpus).getPtr(path.basename(pkg.root)) orelse continue;
        // The next score tries those again, and they can bring other crates.
        const docs = if (root.class == .tried_features)
            try names.documented(a, registry, pkg.root, try registry.readPublished(pkg.root), .{
                .use_lock = false,
                .host = graph.machine,
                .target = graph.machine,
            })
        else
            null;
        if (docs) |options| try list.append(a, .{ .root = pkg.root, .options = options });
        const manifest = try Io.Dir.cwd().readFileAlloc(
            io,
            try path.join(a, &.{ pkg.root, "Cargo.toml" }),
            a,
            .limited(16 << 20),
        );
        for (if (root.system.len != 0) &.{root.system} else try system.others(a, manifest, root, target)) |found| {
            try list.append(a, .{
                .root = pkg.root,
                .options = .{ .use_lock = false, .host = graph.machine, .target = found },
            });
            if (docs) |options| {
                var there = options;
                there.target = found;
                try list.append(a, .{ .root = pkg.root, .options = there });
            }
        }
    }
    return list.items;
}

pub fn run(
    gpa: A,
    io: Io,
    home: S,
    ranks: Ranks,
    programs: Programs,
    top: usize,
    target: S,
    together: ?S,
    systems: ?S,
    lanes: u32,
    w: *Io.Writer,
) !u8 {
    var arena = heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const keep = arena.allocator();
    var scratch = heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const dir = try Io.Dir.cwd().realPathFileAlloc(io, home, keep);
    const compiles_macros = programs != .scripts;
    const store_dir = try path.join(keep, &.{ dir, "host" });
    try Io.Dir.cwd().createDirPath(io, store_dir);
    const lock = try path.join(keep, &.{ store_dir, "lock" });
    const guard = Io.Dir.cwd().createFile(io, lock, .{
        .truncate = false,
        .lock = .exclusive,
        .lock_nonblocking = true,
    }) catch |err| switch (err) {
        error.WouldBlock => blk: {
            try w.writeAll("waiting for another --scripts run\n");
            try w.flush();
            break :blk try Io.Dir.cwd().createFile(io, lock, .{ .truncate = false, .lock = .exclusive });
        },
        else => return err,
    };
    defer guard.close(io);
    const user = @import("../fast/os_fast.zig").home() orelse return error.MissingHome;
    var builder = try host.images.Builder.install(
        keep,
        io,
        store_dir,
        try scripts.tools(keep, io, user, null, w) orelse return error.MissingScriptTools,
    );
    builder.store.native = try host_program.Compiler.digest(keep);
    // What this very program cannot compile over its library stays refused.
    var h = std.crypto.hash.Blake3.init(.{});
    h.update(&try @import("../rust/host/cache.zig").fileHash(
        io,
        Io.Dir.cwd(),
        try std.process.executablePathAlloc(io, keep),
    ));
    h.update(try session.pinned(keep));
    var by: [32]u8 = undefined;
    h.final(&by);
    const all: ?united.Together = if (together) |file| try united.load(keep, io, file) else null;
    const features = if (all) |*x| &x.features else null;
    const setup: Setup = .{
        .together = together,
        .home = builder.store.home,
        .tools = builder.store.tools,
        .macro_files = builder.store.macro_files,
        .earlier = builder.store.earlier,
        .by = try fmt.allocPrint(keep, "{x}", .{&by}),
        .macros = compiles_macros,
    };
    // Where the sources really lie.
    var src: S = undefined;
    var queue = Queue{
        .a = keep,
        .io = io,
        .w = w,
        .store = builder.store,
        .roots = if (ranks.first == 1) ranks.last else 0,
        .abroad = !std.mem.eql(u8, target, graph.machine),
    };
    {
        var live: Live = undefined;
        const lease = try pool.acquirePool(io, threads);
        defer lease.release();
        var cache: host.Cache = undefined;
        const prober = Prober{ .io = io, .source = try session.pinned(keep), .context = &live, .library = Live.probed };
        cache = try builder.store.cached(keep, false);
        try live.open(
            keep,
            io,
            try .open(keep, builder.store),
            null,
            &cache,
            &prober,
            by,
            w,
            compiles_macros,
            lease.pool,
        );
        defer cache.store.?.close(io);
        defer live.of_library.deinit();
        try live.libraryScripts();
        try live.prepare(target);
        for (live.ran.keys(), live.ran.values()) |id, r| {
            try queue.ran.put(keep, try fmt.allocPrint(keep, "{x}", .{&id}), r.checking);
        }
        for (live.met.items) |r| try w.print("refused {s}: {s}: {s}\n", .{ r.script, r.err, r.detail });
        var packages: ArrayList(names.Package) = .empty;
        if (!try names.ranked(keep, io, dir, ranks.last, &packages)) return error.ExpectedOneCorpus;
        if (packages.items.len < ranks.first) return error.EmptyCorpus;
        const chosen = packages.items[ranks.first - 1 ..];
        src = chosen[0].base;
        var registry: graph.Cache = .{
            .until = graph.corpus_date,
            .a = keep,
            .io = io,
            .src_dir = src,
            .index_dir = try path.join(keep, &.{ dir, "index" }),
            .together = features,
        };
        for (chosen) |pkg| {
            _ = scratch.reset(.{ .retain_with_limit = 64 << 20 });
            try enqueue(
                &queue,
                scratch.allocator(),
                &cache,
                &registry,
                pkg.root,
                .{ .use_lock = false, .host = graph.machine, .target = target },
                programs,
            );
        }
        if (systems) |ledger_file| {
            const on_here = queue.plans.items.len;
            var met: std.StringArrayHashMapUnmanaged(void) = .empty;
            for (try elsewhere(keep, io, &registry, try ledger.load(keep, io, ledger_file), chosen, target)) |ask| {
                _ = scratch.reset(.{ .retain_with_limit = 64 << 20 });
                if (!(try met.getOrPut(keep, ask.options.target)).found_existing) try live.prepare(ask.options.target);
                try enqueue(&queue, scratch.allocator(), &cache, &registry, ask.root, ask.options, programs);
            }
            for (live.ran.keys(), live.ran.values()) |id, r| {
                try queue.ran.put(keep, try fmt.allocPrint(keep, "{x}", .{&id}), r.checking);
            }
            try w.print("{d} more plans for {d} other systems\n", .{ queue.plans.items.len - on_here, met.count() });
        }
    }
    const said = try fmt.allocPrint(keep, "{f}\n", .{json.fmt(setup, .{})});
    try queue.run(lanes, said);
    // The score plans such a root again, and asks for these.
    const before = queue.plans.items.len;
    try otherwise(&queue, keep, &scratch, src, try path.join(keep, &.{ dir, "index" }), features, programs);
    if (queue.plans.items.len != before) {
        try w.print(
            "{d} plans with other features, for roots with a refused script\n",
            .{queue.plans.items.len - before},
        );
        try queue.run(lanes, said);
    }
    return queue.finished(top);
}

/// Adds a second plan for each root of which a script was refused, if other features can help it.
fn otherwise(
    queue: *Queue,
    keep: A,
    scratch: *heap.ArenaAllocator,
    src: S,
    index: S,
    together: ?*const graph.Together,
    programs: Programs,
) !void {
    var registry: graph.Cache = .{
        .until = graph.corpus_date,
        .a = keep,
        .io = queue.io,
        .src_dir = src,
        .index_dir = index,
        .together = together,
    };
    var cache = try queue.store.cached(keep, false);
    defer cache.store.?.close(queue.io);
    for (0..queue.plans.items.len) |i| {
        const plan: u32 = @intCast(i);
        if (queue.whole(plan)) continue;
        _ = scratch.reset(.{ .retain_with_limit = 64 << 20 });
        const a = scratch.allocator();
        const first = queue.plans.items[i];
        const units = try graph.plan(a, &registry, first.root, first.options);
        var stops: ArrayList(names.Stop) = .empty;
        for (units, 0..) |unit, k| {
            if (unit.build_script != null and
                queue.refuses(plan, try fmt.allocPrint(a, "{s}-{s}", .{ unit.package.name, unit.package.version })))
            {
                try stops.append(a, .{ .unit = k, .script = true });
            }
        }
        if (stops.items.len == 0) continue;
        const wanted = try names.featuresFor(
            a,
            &registry,
            units,
            try session.mainUnits(a, units, first.root),
            stops.items,
            first.options,
        );
        const options = try names.otherwise(a, &registry, first.root, wanted, first.options) orelse continue;
        const last = queue.plans.items.len;
        const unplanned = queue.unplanned;
        try enqueue(queue, a, &cache, &registry, first.root, options, programs);
        // The first plan of the root counts.
        queue.unplanned = unplanned;
        if (queue.plans.items.len == last) continue;
        queue.plans.items[last].second = true;
        queue.plans.items[i].otherwise = @intCast(last);
    }
}
