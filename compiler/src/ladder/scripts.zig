//! zig build host-scripts && zig-out/bin/blaze-ladder --scripts DIR [--all] [--no-macros | --only-macros] [--top=25]
//! --ready in place of --scripts only says whether that was done with the keys of this source.
//! Runs, confined, the build scripts that the pinned sysroot and the first 300
//! roots of DIR/top5000.tsv need (every root with --all). This compiler compiles
//! a script that has no program yet, and refuses it by the causes if it cannot.
//! So it does with the programs that run macro crates, which later rungs start;
//! --no-macros leaves out those that do not exist yet and that no script calls. --only-macros makes them, and runs only the
//! scripts that they need.
//! Every later rung reads the stored outputs from DIR/host. Work already
//! stored is not repeated. The scripts of all roots are collected first, and
//! run in `lanes` processes, those that most roots wait for first: a script that
//! crashes the compiler is refused, and the others go on. Run the installed program, not a build step: a long
//! run must not hold one of the Mac's build slots. A refused script keeps "gap: build outputs".
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const graph = @import("../rust/package/mod.zig");
const session = @import("../rust/session.zig");
const names = @import("names.zig");
const Queue = @import("script_queue.zig").Queue;
const host_program = @import("../project/host_program.zig");
const library = @import("../project/library.zig");
const pool = @import("../fast/work_pool.zig");
const Prober = @import("../project/prober.zig").Prober;
const now = @import("../accel/platform.zig").now;
const Spent = @import("script_queue.zig").Spent;
const Unit = graph.Unit;
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;
const path = std.fs.path;

const Refusal = struct { id: S, script: S, err: S, detail: S };

/// Threads of one compile by this compiler, and processes that compile and run scripts at once.
const threads = 4;
const lanes = 4;

/// What the parent tells a lane first, and what a lane answers to each task.
const Setup = struct { home: S, tools: S, library: ?S, earlier: ?[32]u8, by: S, macros: bool };
const Task = struct { root: S, unit: usize };
const Done = struct { good: bool, ran: []const S, refused: []const Refusal, compiled: usize, executions: usize, spent: Spent = .{} };

const Live = struct {
    a: A,
    keep: A,
    io: Io,
    w: *Io.Writer,
    builder: host.images.Builder,
    cache: *host.Cache,
    refusals: std.AutoArrayHashMapUnmanaged([32]u8, Refusal) = .empty,
    ran: std.AutoArrayHashMapUnmanaged([32]u8, void) = .empty,
    /// The refusals that the task at hand met.
    met: std.ArrayList(Refusal) = .empty,
    /// Held while this process makes or runs the script at hand, whose key another task can have too.
    held: ?Io.File = null,
    units: []const Unit = &.{},
    id: [32]u8 = undefined,
    out_dir: ?S = null,
    /// False leaves out macro crates that have no program yet and that no script calls.
    compiles_macros: bool,
    compiled: usize = 0,
    spent: Spent = .{},
    /// The pinned library's directory.
    base: S,
    workers: ?*pool.WorkPool,
    library: ?*const library.Library = null,
    of_library: std.heap.ArenaAllocator = .init(std.heap.smp_allocator),
    /// Of the library's own scripts. None while those run.
    outputs: []const ?host.Output = &.{},
    /// Whether `outputs` are there, so that a source can be checked.
    probes: bool = false,

    fn open(l: *Live, keep: A, io: Io, store: host.images.Store, cache: *host.Cache, prober: *const Prober, by: S, w: *Io.Writer, compiles_macros: bool, workers: ?*pool.WorkPool) !void {
        cache.* = try store.cached(keep, false);
        // The library and the unpacked crates never change under a finished path.
        cache.immutable = true;
        l.* = .{ .a = keep, .keep = keep, .io = io, .w = w, .builder = .{ .store = store }, .cache = cache, .base = try session.pinned(keep), .compiles_macros = compiles_macros, .workers = workers };
        cache.runner.probes = .{ .io = io, .dir = try Io.Dir.cwd().openDir(io, try path.join(keep, &.{ store.home, "probes" }), .{}), .compiler = prober.compiler(), .by = undefined };
        _ = try std.fmt.hexToBytes(&cache.runner.probes.?.by, by);
    }

    fn known(l: *Live, id: [32]u8) !bool {
        try l.met.append(l.keep, l.refusals.get(id) orelse return false);
        return true;
    }

    fn lock(l: *Live, id: [32]u8) !Io.File {
        const file = try path.join(l.a, &.{ l.builder.store.home, "locks", &std.fmt.bytesToHex(id, .lower) });
        return Io.Dir.cwd().createFile(l.io, file, .{ .truncate = false, .lock = .exclusive });
    }

    fn release(l: *Live) void {
        if (l.held) |file| file.close(l.io);
        l.held = null;
    }

    fn probed(context: *anyopaque) !?*const library.Library {
        const l: *Live = @ptrCast(@alignCast(context));
        if (!l.probes) return null;
        if (l.library == null) try l.load(l.outputs);
        return l.library;
    }

    pub fn image(l: *Live, units: []const Unit, index: usize, keys: []const [32]u8, outputs: []const ?host.Output) !?host.Image {
        const id = keys[index];
        if (try l.known(id)) return null;
        l.release();
        l.held = try l.lock(id);
        l.units = units;
        l.id = id;
        l.out_dir = null;
        const result = try l.builder.image(l.a, units, index, id) orelse made: {
            const crates = try l.a.alloc(?[32]u8, index + 1);
            for (crates, units[0 .. index + 1], keys[0 .. index + 1]) |*to, unit, key| to.* = if (unit.target.kind == .proc_macro) key else null;
            try l.compile(units, index, id, crates, outputs, try l.script(units[index]));
            break :made try l.builder.image(l.a, units, index, id) orelse return error.MissingHostProgram;
        };
        l.out_dir = result.runtime.out_dir;
        try l.ran.put(l.keep, id, {});
        return result;
    }

    /// Compiles unit `index` as program `id`: a script, or the program that runs the macros of a
    /// macro crate. What this compiler cannot build is refused by its causes. `crates` are the keys of the macro crates.
    fn compile(l: *Live, units: []const Unit, index: usize, id: [32]u8, crates: []const ?[32]u8, outputs: []const ?host.Output, name: S) !void {
        const store = l.builder.store;
        const plan = try session.Session.Plan.init(l.a, units, &.{index});
        const needed_crates = try l.a.alloc(?[32]u8, index + 1);
        for (needed_crates, plan.needed, crates[0 .. index + 1], 0..) |*to, needed, key, i| {
            to.* = if (needed) key else null;
            // A macro crate that has no program is a named gap of the crate that calls it.
            if (i != index and to.* != null and (units[index].target.kind != .proc_macro or l.compiles_macros)) try l.macros(units, i, crates, outputs);
        }
        var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        if (l.library == null) try l.load(l.outputs);
        const start = now();
        const start_cpu = Spent.processor(std.posix.rusage.SELF);
        defer {
            l.spent.compiling += @intCast(now() - start);
            l.spent.compiling_cpu += Spent.processor(std.posix.rusage.SELF) - start_cpu;
        }
        const stored = try host.expander.Macros.stored(a, store, l.cache.store.?, needed_crates);
        const dir = path.dirname(try store.program(a, id, .older)).?;
        try Io.Dir.cwd().createDirPath(l.io, dir);
        const to = try path.join(a, &.{ dir, "new" });
        const compiler: host_program.Compiler = .{ .io = l.io, .library = l.library.?, .code = store.home, .stored = store.home, .workers = l.workers };
        if (try compiler.compile(a, units, index, outputs, &stored, to)) |text| {
            var line = Io.Writer.Allocating.init(l.a);
            for (try host_program.causes(a, text), 0..) |cause, i| try line.writer.print("{s}{f}", .{ if (i == 0) "" else "; ", cause });
            l.builder.diagnostic = line.written();
            return error.HostProgramDoesNotCompile;
        }
        try l.builder.adopt(a, id, store.native.?, to);
        l.compiled += 1;
        try l.w.print("  {s} in {d:.1} s\n", .{ name, @as(f64, @floatFromInt(now() - start)) / 1e9 });
        try l.w.flush();
    }

    /// Makes the program that runs the macros of unit `index`, unless this run refused it before.
    fn macros(l: *Live, units: []const Unit, index: usize, crates: []const ?[32]u8, outputs: []const ?host.Output) anyerror!void {
        const store = l.builder.store;
        const id = host.images.macroProgram(crates[index].?);
        const guard = try l.lock(id);
        defer guard.close(l.io);
        if (try store.ours(l.a, id, store.native.?) != null) return;
        if (try l.known(id)) return;
        const unit = units[index];
        const name = try std.fmt.allocPrint(l.keep, "the macros of {s}-{s}", .{ unit.package.name, unit.package.version });
        l.builder.diagnostic = "";
        l.compile(units, index, id, crates, outputs, name) catch |err| return l.stopped(id, name, err);
    }

    fn stopped(l: *Live, id: [32]u8, name: S, err: anyerror) !void {
        if (err == error.OutOfMemory) return err;
        try l.refuse(id, name, err, l.builder.diagnostic);
    }

    /// The library for the scripts to come, with the outputs of its own scripts once those ran.
    fn load(l: *Live, outputs: []const ?host.Output) !void {
        // Not `keep`: a probe can ask for the library while the script runs.
        const a = l.of_library.allocator();
        var plan = try library.plan(a, l.io, l.base, .{});
        plan.scripts = outputs;
        const lib = try a.create(library.Library);
        lib.* = try .build(a, std.heap.smp_allocator, l.io, plan, &.{ l.base, l.builder.store.home }, l.workers);
        _ = try lib.index(a, std.heap.smp_allocator, if (l.workers) |p| @intCast(p.threadCount()) else 1);
        l.library = lib;
    }

    fn script(l: *Live, unit: Unit) !S {
        return std.fmt.allocPrint(l.keep, "{s}-{s}", .{ unit.package.name, unit.package.version });
    }

    /// Runs the scripts that `targets` need and makes the programs of the macro crates among them.
    fn replay(l: *Live, a: A, units: []const Unit, targets: []const bool) !host.Cache.Collected {
        l.a = a;
        defer l.release();
        const found = try l.cache.collect(a, units, targets, l);
        l.release();
        for (found.macros, targets, 0..) |key, target, i| if (target and key != null) try l.macros(units, i, found.macros, found.outputs);
        return found;
    }

    fn task(l: *Live, a: A, registry: *graph.Cache, t: Task) !Done {
        l.met.clearRetainingCapacity();
        l.ran.clearRetainingCapacity();
        const before: [2]usize = .{ l.compiled, l.cache.executions };
        l.spent = .{};
        const start = now();
        const cpu: [2]u64 = .{ Spent.processor(std.posix.rusage.SELF), Spent.processor(std.posix.rusage.CHILDREN) };
        const running = l.cache.running;
        const units = try graph.plan(a, registry, t.root, .{ .use_lock = false });
        if (t.unit >= units.len) return error.InvalidScriptTask;
        const targets = try a.alloc(bool, units.len);
        @memset(targets, false);
        targets[t.unit] = true;
        const found = try l.replay(a, units, targets);
        const ran = try a.alloc(S, l.ran.count());
        for (ran, l.ran.keys()) |*to, id| to.* = try std.fmt.allocPrint(a, "{x}", .{&id});
        const good = switch (units[t.unit].target.kind) {
            .build => found.outputs[t.unit] != null,
            else => found.macros[t.unit] != null and try l.builder.store.macrosOf(a, found.macros[t.unit].?) != null,
        };
        const s = &l.spent;
        s.running = l.cache.running - running;
        s.running_cpu = Spent.processor(std.posix.rusage.CHILDREN) - cpu[1];
        // A script that asks for a probe has it compiled while it runs.
        s.other = @as(u64, @intCast(now() - start)) -| (s.compiling + s.running);
        s.other_cpu = Spent.processor(std.posix.rusage.SELF) - cpu[0] -| s.compiling_cpu;
        return .{ .spent = s.*, .good = good, .ran = ran, .refused = l.met.items, .compiled = l.compiled - before[0], .executions = l.cache.executions - before[1] };
    }

    fn refuse(l: *Live, id: [32]u8, name: S, err: anyerror, detail: S) !void {
        const r: Refusal = .{ .id = try std.fmt.allocPrint(l.keep, "{x}", .{&id}), .script = name, .err = @errorName(err), .detail = try gist(l.keep, detail) };
        try l.refusals.put(l.keep, id, r);
        try l.met.append(l.keep, r);
    }

    /// The end of what a script said, where its reason is.
    fn gist(a: A, said: S) !S {
        var kept: [3]S = @splat("");
        var lines = std.mem.tokenizeAny(u8, said, "\r\n");
        while (lines.next()) |line| {
            if (std.mem.startsWith(u8, line, "note: run with ")) continue;
            kept = .{ kept[1], kept[2], line[0..@min(line.len, 400)] };
        }
        return std.mem.trim(u8, try std.mem.join(a, " | ", &kept), " |");
    }

    pub fn refused(l: *Live, index: usize, err: anyerror) !void {
        _ = l.ran.swapRemove(l.id);
        const detail = if (l.out_dir != null) l.cache.runner.diagnostic else l.builder.diagnostic;
        try l.refuse(l.id, try l.script(l.units[index]), err, detail);
        // The recorded files stay as evidence.
        if (err == error.ChangedHostOutput) return;
        if (l.out_dir) |dir| try l.builder.discard(dir);
    }

    /// Runs the library's own scripts. Later ones compile against, and probe, the library that their package will see.
    fn libraryScripts(l: *Live) !void {
        const plan = try library.plan(l.keep, l.io, l.base, .{});
        l.outputs = (try l.replay(l.keep, plan.units, plan.needed)).outputs;
        l.probes = true;
        l.library = null;
        _ = l.of_library.reset(.free_all);
    }
};

/// One process of a run. It reads a `Setup` and then tasks, a line each, and answers each task with a line.
pub fn lane(gpa: A, io: Io, w: *Io.Writer) !u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const keep = arena.allocator();
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const buffer = try keep.alloc(u8, 1 << 20);
    var in = Io.File.stdin().readerStreaming(io, buffer);
    const setup = try std.json.parseFromSliceLeaky(Setup, keep, try in.interface.takeDelimiter('\n') orelse return error.MissingScriptSetup, .{ .allocate = .alloc_always });
    const store = host.images.Store{ .io = io, .home = setup.home, .tools = setup.tools, .library = setup.library, .native = try host_program.Compiler.digest(keep), .earlier = setup.earlier };
    var log_buffer: [1024]u8 = undefined;
    var log = Io.File.stderr().writerStreaming(io, &log_buffer);
    var live: Live = undefined;
    const lease = try pool.acquirePool(io, threads);
    defer lease.release();
    var cache: host.Cache = undefined;
    const prober = Prober{ .io = io, .source = try session.pinned(keep), .context = &live, .library = Live.probed };
    try live.open(keep, io, store, &cache, &prober, setup.by, &log.interface, setup.macros, lease.pool);
    defer cache.store.?.close(io);
    try live.libraryScripts();
    var registry: ?graph.Cache = null;
    while (try in.interface.takeDelimiter('\n')) |line| {
        _ = scratch.reset(.{ .retain_with_limit = 64 << 20 });
        const a = scratch.allocator();
        const t = try std.json.parseFromSliceLeaky(Task, a, line, .{ .allocate = .alloc_always });
        if (registry == null) {
            const src = try keep.dupe(u8, path.dirname(t.root).?);
            registry = .{ .a = keep, .io = io, .src_dir = src, .index_dir = try path.join(keep, &.{ path.dirname(src).?, "index" }) };
        }
        const done = try live.task(a, &registry.?, t);
        try w.print("{f}\n", .{std.json.fmt(done, .{})});
        try w.flush();
    }
    return 0;
}

/// Whether a finished run of this source's keys covered the first `limit` roots. Exit 1 when it did not.
pub fn finished(a: A, io: Io, home: S, limit: usize, w: *Io.Writer) !u8 {
    const store = try host.images.Store.open(a, io, try path.join(a, &.{ home, "host" })) orelse {
        try w.writeAll("no build script ran with the keys of this source\n");
        return 1;
    };
    try w.print("{d} build scripts have outputs, for the first {d} of {d} crates\n", .{ store.count, store.roots, limit });
    return @intFromBool(store.roots < limit);
}

pub const Programs = enum { all, scripts, macros };

pub fn run(gpa: A, io: Io, home: S, limit: usize, programs: Programs, top: usize, w: *Io.Writer) !u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const keep = arena.allocator();
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const dir = try Io.Dir.cwd().realPathFileAlloc(io, home, keep);
    const compiles_macros = programs != .scripts;
    const store_dir = try path.join(keep, &.{ dir, "host" });
    try Io.Dir.cwd().createDirPath(io, store_dir);
    const lock = try path.join(keep, &.{ store_dir, "lock" });
    const guard = Io.Dir.cwd().createFile(io, lock, .{ .truncate = false, .lock = .exclusive, .lock_nonblocking = true }) catch |err| switch (err) {
        error.WouldBlock => blk: {
            try w.writeAll("waiting for another --scripts run\n");
            try w.flush();
            break :blk try Io.Dir.cwd().createFile(io, lock, .{ .truncate = false, .lock = .exclusive });
        },
        else => return err,
    };
    defer guard.close(io);
    const user = std.mem.span(@import("../fast/os_fast.zig").getenv("HOME") orelse return error.MissingHome);
    const bin = try std.process.executableDirPathAlloc(io, keep);
    var builder = try host.images.Builder.install(keep, io, store_dir, .{
        .worker = try path.join(keep, &.{ bin, "blaze-host-worker" }),
        .library = try path.join(keep, &.{ bin, "libblaze-macro-host.dylib" }),
        .shim = try path.join(keep, &.{ bin, "blaze-host-tool" }),
        .parents = try path.join(keep, &.{ bin, "libblaze-host-parents.dylib" }),
        .zig = try path.join(keep, &.{ user, ".local", "zig" }),
    });
    builder.store.native = try host_program.Compiler.digest(keep);
    try Io.Dir.cwd().createDirPath(io, try path.join(keep, &.{ store_dir, "locks" }));
    // The answers of a probe belong to the front end that is in this very program, and to its library.
    var h = std.crypto.hash.Blake3.init(.{});
    h.update(&try @import("../rust/host/cache.zig").fileHash(io, Io.Dir.cwd(), try std.process.executablePathAlloc(io, keep)));
    h.update(try session.pinned(keep));
    var by: [32]u8 = undefined;
    h.final(&by);
    const setup: Setup = .{ .home = builder.store.home, .tools = builder.store.tools, .library = builder.store.library, .earlier = builder.store.earlier, .by = try std.fmt.allocPrint(keep, "{x}", .{&by}), .macros = compiles_macros };
    var queue = Queue{ .a = keep, .io = io, .w = w, .store = builder.store, .roots = limit };
    {
        var live: Live = undefined;
        const lease = try pool.acquirePool(io, threads);
        defer lease.release();
        var cache: host.Cache = undefined;
        const prober = Prober{ .io = io, .source = try session.pinned(keep), .context = &live, .library = Live.probed };
        try live.open(keep, io, builder.store, &cache, &prober, setup.by, w, compiles_macros, lease.pool);
        defer cache.store.?.close(io);
        defer live.of_library.deinit();
        try live.libraryScripts();
        for (live.ran.keys()) |id| try queue.ran.put(keep, try std.fmt.allocPrint(keep, "{x}", .{&id}), {});
        for (live.met.items) |r| try w.print("refused {s}: {s}: {s}\n", .{ r.script, r.err, r.detail });
        var packages: std.ArrayList(names.Package) = .empty;
        if (!try names.ranked(keep, io, dir, limit, &packages)) return error.ExpectedOneCorpus;
        var registry: graph.Cache = .{ .a = keep, .io = io, .src_dir = packages.items[0].base, .index_dir = try path.join(keep, &.{ dir, "index" }) };
        for (packages.items) |pkg| {
            _ = scratch.reset(.{ .retain_with_limit = 64 << 20 });
            const a = scratch.allocator();
            // The names rung reports what the graph rung could not plan.
            const units = graph.plan(a, &registry, pkg.root, .{ .use_lock = false }) catch |err| {
                if (err == error.OutOfMemory) return err;
                queue.unplanned += 1;
                continue;
            };
            const plan = try session.Session.Plan.init(a, units, session.mainUnits(a, units, pkg.root) catch |err| switch (err) {
                error.OutOfMemory => return err,
                error.NoTargets => {
                    queue.unplanned += 1;
                    continue;
                },
            });
            if (programs == .macros) for (plan.needed, plan.units) |*needed, unit| {
                if (unit.target.kind != .proc_macro) needed.* = false;
            };
            try queue.add(a, &cache, pkg.root, plan.units, plan.needed, compiles_macros);
        }
    }
    return queue.run(lanes, try std.fmt.allocPrint(keep, "{f}\n", .{std.json.fmt(setup, .{})}), top);
}
