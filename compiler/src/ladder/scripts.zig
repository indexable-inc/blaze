//! zig build host-scripts && zig-out/bin/blaze-ladder-dev --scripts DIR [--all] [--no-macros] [--top=25]
//! --ready in place of --scripts only says whether that was done with the keys of this source.
//! Runs, confined, the build scripts that the pinned sysroot and the first 300
//! roots of DIR/top5000.tsv need (every root with --all). This compiler compiles
//! a script that has no program yet, and refuses it by the causes if it cannot.
//! The older compiler compiles the programs that run macro crates, which later
//! rungs start; --no-macros leaves out those that do not exist yet.
//! Every later rung reads the stored outputs from DIR/host. Work already
//! stored is not repeated. Run the installed program, not a build step: a long
//! run must not hold one of the Mac's build slots. A refused script keeps "gap: build outputs".
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const graph = @import("../rust/package/mod.zig");
const session = @import("../rust/session.zig");
const names = @import("names.zig");
const files = @import("../project/files.zig");
const host_program = @import("../project/host_program.zig");
const library = @import("../project/library.zig");
const pool = @import("../fast/work_pool.zig");
const now = @import("../accel/platform.zig").now;
const Unit = graph.Unit;
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;
const path = std.fs.path;

/// `plans` counts packages; `last` is the latest one counted.
const Refusal = struct { script: S, err: anyerror, detail: S, plans: usize = 0, last: ?usize = null };
const Wanted = struct { script: S, plans: usize = 1, last: usize, ns: u64 = 0, detail: ?S = null };

/// Compiles in flight. All commit to one store: two took 4 s a script, and six
/// took 19 s and failed commits.
const width = 2;
/// Threads of one compile by this compiler.
const threads = 4;

const Live = struct {
    a: A,
    keep: A,
    io: Io,
    w: *Io.Writer,
    builder: host.images.Builder,
    cache: *host.Cache,
    roots: usize,
    refusals: std.AutoArrayHashMapUnmanaged([32]u8, Refusal) = .empty,
    /// Scripts of this wave that no run compiled yet, each once.
    wanted: std.AutoArrayHashMapUnmanaged([32]u8, Wanted) = .empty,
    ran: std.AutoHashMapUnmanaged([32]u8, void) = .empty,
    units: []const Unit = &.{},
    id: [32]u8 = undefined,
    out_dir: ?S = null,
    package: usize = 0,
    waits: bool = false,
    /// False leaves out macro crates that have no program yet.
    compiles_macros: bool,
    compiled: usize = 0,
    /// How many outputs readers can use.
    committed: usize = 0,
    /// The pinned library's directory.
    base: S,
    workers: ?*pool.WorkPool,
    library: ?*const library.Library = null,
    /// Of the library's own scripts. None while those run.
    outputs: []const ?host.Output = &.{},

    fn known(l: *Live, id: [32]u8) ?*Refusal {
        const r = l.refusals.getPtr(id) orelse return null;
        r.plans += @intFromBool(r.last != l.package);
        r.last = l.package;
        return r;
    }

    /// True when `id` was wanted before. Otherwise the caller prepares it.
    fn want(l: *Live, id: [32]u8, name: S) !bool {
        const entry = try l.wanted.getOrPut(l.keep, id);
        if (entry.found_existing) {
            entry.value_ptr.plans += @intFromBool(entry.value_ptr.last != l.package);
            entry.value_ptr.last = l.package;
        } else entry.value_ptr.* = .{ .script = name, .last = l.package };
        return entry.found_existing;
    }

    pub fn image(l: *Live, units: []const Unit, index: usize, keys: []const [32]u8, outputs: []const ?host.Output) !?host.Image {
        const id = keys[index];
        if (l.known(id) != null) return null;
        l.units = units;
        l.id = id;
        l.out_dir = null;
        const result = try l.builder.image(l.a, units, index, id) orelse made: {
            // The macros a script calls run before it compiles.
            var ready = true;
            for (units[index].dependencies) |dep| {
                if (units[dep.unit].target.kind != .proc_macro) continue;
                if (l.known(host.images.macroProgram(keys[dep.unit]))) |r| {
                    l.builder.diagnostic = r.detail;
                    return error.MacroCrateRefused;
                }
                if (!try l.macros(units, dep.unit, keys[dep.unit], outputs)) ready = false;
            }
            if (!ready) {
                l.waits = true;
                return null;
            }
            try l.native(units, index, keys, outputs);
            break :made try l.builder.image(l.a, units, index, id) orelse return error.MissingHostProgram;
        };
        l.out_dir = result.runtime.out_dir;
        try l.ran.put(l.keep, id, {});
        return result;
    }

    /// Compiles script `index` with this compiler. What it cannot build is refused by its causes.
    fn native(l: *Live, units: []const Unit, index: usize, keys: []const [32]u8, outputs: []const ?host.Output) !void {
        const store = l.builder.store;
        var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        if (l.library == null) try l.load(l.outputs);
        const start = now();
        const plan = try session.Session.Plan.init(a, units, index);
        const macro_keys = try a.alloc(?[32]u8, index + 1);
        for (macro_keys, plan.needed, units[0 .. index + 1], keys) |*to, needed, unit, key| to.* = if (needed and unit.target.kind == .proc_macro) key else null;
        const stored = try host.expander.Macros.stored(a, store, l.cache.store.?, macro_keys);
        const dir = std.fs.path.dirname(try store.program(a, keys[index], .older)).?;
        try Io.Dir.cwd().createDirPath(l.io, dir);
        const to = try path.join(a, &.{ dir, "new" });
        const compiler: host_program.Compiler = .{ .io = l.io, .library = l.library.?, .code = store.home, .stored = store.home, .workers = l.workers };
        const why = try compiler.compile(a, units, index, outputs, &stored, to);
        const seconds = @as(f64, @floatFromInt(now() - start)) / 1e9;
        if (why) |text| {
            var line = Io.Writer.Allocating.init(l.a);
            for (try host_program.causes(a, text), 0..) |cause, i| try line.writer.print("{s}{f}", .{ if (i == 0) "" else "; ", cause });
            l.builder.diagnostic = line.written();
            return error.BuildScriptDoesNotCompile;
        }
        try l.builder.adopt(a, keys[index], store.native.?, to);
        l.compiled += 1;
        try l.w.print("  {s} in {d:.1} s\n", .{ try l.script(units[index]), seconds });
        try l.w.flush();
    }

    /// The library for the scripts to come, with the outputs of its own scripts once those ran.
    fn load(l: *Live, outputs: []const ?host.Output) !void {
        var plan = try library.plan(l.keep, l.io, l.base, .{});
        plan.scripts = outputs;
        const lib = try l.keep.create(library.Library);
        lib.* = try .build(l.keep, std.heap.smp_allocator, l.io, plan, &.{ l.base, l.builder.store.home }, l.workers);
        _ = try lib.index(l.keep, std.heap.smp_allocator, if (l.workers) |p| @intCast(p.threadCount()) else 1);
        l.library = lib;
    }

    /// True when the program that runs the macros of unit `index` exists.
    fn macros(l: *Live, units: []const Unit, index: usize, key: [32]u8, outputs: []const ?host.Output) !bool {
        const id = host.images.macroProgram(key);
        if (try files.hasFile(l.io, try l.builder.store.program(l.a, id, .older))) return true;
        const name = try std.fmt.allocPrint(l.keep, "the macros of {s}-{s}", .{ units[index].package.name, units[index].package.version });
        if (!l.compiles_macros) {
            l.builder.diagnostic = name;
            return error.MacroProgramLeftOut;
        }
        if (try l.want(id, name)) return false;
        errdefer _ = l.wanted.swapRemove(id);
        l.builder.diagnostic = "";
        try l.builder.prepareMacros(l.a, units, index, id, outputs);
        return false;
    }

    fn script(l: *Live, unit: Unit) !S {
        return std.fmt.allocPrint(l.keep, "{s}-{s}", .{ unit.package.name, unit.package.version });
    }

    /// Runs what is compiled and collects what is not. True when a script waits.
    fn replay(l: *Live, a: A, package: usize, plan: *const session.Session.Plan) !struct { outputs: []const ?host.Output, waits: bool } {
        l.a = a;
        l.package = package;
        l.waits = false;
        const found = try l.cache.collect(a, l.builder.store.compiler, plan.units, plan.needed, l);
        for (found.macros, plan.needed, 0..) |key, needed, i| {
            // A script's own macros were wanted with it.
            if (!needed) continue;
            const id = host.images.macroProgram(key orelse continue);
            if (l.known(id) != null) continue;
            const ready = l.macros(plan.units, i, key.?, found.outputs) catch |err| {
                if (err == error.OutOfMemory) return err;
                if (err == error.MacroProgramLeftOut) continue;
                const name = try std.fmt.allocPrint(l.keep, "the macros of {s}-{s}", .{ plan.units[i].package.name, plan.units[i].package.version });
                try l.refuse(id, .{ .script = name, .err = err, .plans = 1, .last = package, .detail = l.builder.diagnostic });
                continue;
            };
            if (!ready) l.waits = true;
        }
        return .{ .outputs = found.outputs, .waits = l.waits };
    }

    /// Compiles everything wanted, first what most packages wait for.
    fn compile(l: *Live) !void {
        const Order = struct {
            values: []const Wanted,
            pub fn lessThan(o: @This(), x: usize, y: usize) bool {
                return o.values[x].plans > o.values[y].plans;
            }
        };
        l.wanted.sort(Order{ .values = l.wanted.values() });
        var crew: Crew = .{ .io = l.io, .builder = &l.builder, .ids = l.wanted.keys(), .work = l.wanted.values(), .w = l.w };
        const start = now();
        try l.w.print("compiling {d} programs, {d} at a time\n", .{ crew.ids.len, @min(width, crew.ids.len) });
        try l.w.flush();
        var group: Io.Group = .init;
        for (0..@min(width, crew.ids.len)) |_| group.async(l.io, Crew.run, .{&crew});
        try group.await(l.io);
        if (crew.failed) |err| return err;
        var ns: u64 = 0;
        for (crew.ids, crew.work) |id, work| {
            ns += work.ns;
            const detail = work.detail orelse continue;
            try l.refuse(id, .{ .script = work.script, .err = error.BuildScriptDoesNotCompile, .detail = detail });
        }
        l.compiled += crew.ids.len;
        try l.w.print("compiled {d} programs in {d:.1} s, {d:.1} s one after another\n", .{ crew.ids.len, @as(f64, @floatFromInt(now() - start)) / 1e9, @as(f64, @floatFromInt(ns)) / 1e9 });
        try l.w.flush();
        l.wanted.clearRetainingCapacity();
    }

    /// Readers move to these outputs. They stay with a store that has more until this run is over.
    fn commit(l: *Live, over: bool) !void {
        l.committed = l.ran.count();
        var store = l.builder.store;
        store.count = l.ran.count();
        // Until the run is over some roots still wait.
        store.roots = if (over) l.roots else 0;
        const before = try host.images.Store.open(l.keep, l.io, store.home);
        if (before) |b| if (b.count > store.count) {
            if (over) try l.w.print("readers keep the {d} outputs of tools {s}: this run has {d}. Run it with the roots of the larger run (--all).\n", .{ b.count, b.tools[0..8], store.count });
            return;
        };
        try store.commit(l.keep);
    }

    fn refuse(l: *Live, id: [32]u8, refusal: Refusal) !void {
        var r = refusal;
        r.detail = try l.keep.dupe(u8, r.detail[0..@min(r.detail.len, 600)]);
        try l.refusals.put(l.keep, id, r);
        try l.w.print("refused {s}: {t}: {s}\n", .{ r.script, r.err, std.mem.trim(u8, r.detail, " \r\n") });
        try l.w.flush();
    }

    pub fn refused(l: *Live, index: usize, err: anyerror) !void {
        _ = l.ran.remove(l.id);
        const detail = if (l.out_dir != null) l.cache.runner.diagnostic else l.builder.diagnostic;
        try l.refuse(l.id, .{ .script = try l.script(l.units[index]), .err = err, .plans = 1, .last = l.package, .detail = detail });
        // These two name a directory that another run filled.
        if (err == error.ExpectedFreshOutput or err == error.ChangedHostOutput) return;
        if (l.out_dir) |dir| try l.builder.discard(dir);
    }
};

/// Workers that take the next script until none is left.
const Crew = struct {
    io: Io,
    builder: *const host.images.Builder,
    ids: []const [32]u8,
    work: []Wanted,
    w: *Io.Writer,
    done: usize = 0,
    next: std.atomic.Value(usize) = .init(0),
    lock: Io.Mutex = .init,
    arena: std.heap.ArenaAllocator = .init(std.heap.page_allocator),
    failed: ?anyerror = null,

    fn run(c: *Crew) Io.Cancelable!void {
        var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer scratch.deinit();
        while (true) {
            const i = c.next.fetchAdd(1, .monotonic);
            if (i >= c.ids.len) return;
            _ = scratch.reset(.retain_capacity);
            const start = now();
            const answer = c.builder.compile(scratch.allocator(), c.ids[i]);
            c.work[i].ns = now() - start;
            try c.lock.lock(c.io);
            defer c.lock.unlock(c.io);
            c.keep(i, answer) catch |err| {
                if (c.failed == null) c.failed = err;
                c.next.store(c.ids.len, .monotonic);
            };
        }
    }

    fn keep(c: *Crew, i: usize, answer: anyerror!?S) !void {
        if (try answer) |text| c.work[i].detail = try c.arena.allocator().dupe(u8, text);
        c.done += 1;
        try c.w.print("  {d}/{d} {s} in {d:.1} s{s}{s}\n", .{ c.done, c.ids.len, c.work[i].script, @as(f64, @floatFromInt(c.work[i].ns)) / 1e9, if (c.work[i].detail == null) "" else ": does not compile: ", std.mem.trim(u8, c.work[i].detail orelse "", " \r\n") });
        try c.w.flush();
    }
};

/// Whether a finished run of this source's keys covered the first `limit` roots. Exit 1 when it did not.
pub fn finished(a: A, io: Io, home: S, limit: usize, w: *Io.Writer) !u8 {
    const store = try host.images.Store.open(a, io, try path.join(a, &.{ home, "host" })) orelse {
        try w.writeAll("no build script ran with the keys of this source\n");
        return 1;
    };
    try w.print("{d} build scripts have outputs, for the first {d} of {d} crates\n", .{ store.count, store.roots, limit });
    return @intFromBool(store.roots < limit);
}

pub fn run(gpa: A, io: Io, home: S, limit: usize, compiles_macros: bool, top: usize, w: *Io.Writer) !u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const keep = arena.allocator();
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const dir = try Io.Dir.cwd().realPathFileAlloc(io, home, keep);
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
    var builder = try host.images.Builder.install(keep, io, store_dir, try path.join(keep, &.{ user, ".blaze", "bin", "blaze" }), try path.join(keep, &.{ bin, "blaze-host-worker" }), try path.join(keep, &.{ bin, "blaze-rustc" }), try path.join(keep, &.{ bin, "libblaze-macro-host.dylib" }));
    builder.store.native = try host_program.Compiler.digest(keep);
    var cache = try builder.store.cached(keep, false);
    // The library and the unpacked crates never change under a finished path.
    cache.immutable = true;
    defer cache.store.?.close(io);
    const base = try session.pinned(keep);
    const lease = try pool.acquirePool(io, threads);
    defer lease.release();
    var live = Live{ .a = scratch.allocator(), .keep = keep, .io = io, .w = w, .builder = builder, .cache = &cache, .base = base, .compiles_macros = compiles_macros, .workers = lease.pool, .roots = limit };
    var failed: usize = 0;
    {
        const plan = try library.plan(keep, io, base, .{});
        const outputs = while (true) {
            const round = try live.replay(keep, std.math.maxInt(usize), &plan);
            if (!round.waits) break round.outputs;
            try live.compile();
        };
        live.builder.publish(keep, base, plan.units, plan.needed, outputs) catch |err| switch (err) {
            error.MissingBuildScriptOutput, error.LibraryScriptWroteFiles => try w.print("no library for compile probes: {t}: {s}\n", .{ err, live.builder.diagnostic }),
            else => return err,
        };
        // A script compiles against the library that its package will see.
        live.outputs = outputs;
        live.library = null;
    }
    var packages: std.ArrayList(names.Package) = .empty;
    if (!try names.ranked(keep, io, dir, limit, &packages)) return error.ExpectedOneCorpus;
    var registry: graph.Cache = .{ .a = keep, .io = io, .src_dir = packages.items[0].base, .index_dir = try path.join(keep, &.{ dir, "index" }) };
    // A script whose dependencies need the outputs of other scripts has no
    // identity before those ran, so it joins a later wave.
    var waiting = try std.ArrayList(usize).initCapacity(keep, packages.items.len);
    for (0..packages.items.len) |i| waiting.appendAssumeCapacity(i);
    while (waiting.items.len != 0) {
        var left: usize = 0;
        for (waiting.items) |i| {
            const pkg = packages.items[i];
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
            const waits = (try live.replay(a, i, &plan)).waits;
            // Other checkouts read what is done, and a long run may be stopped.
            if (live.ran.count() >= live.committed + 25) try live.commit(false);
            if (!waits) continue;
            waiting.items[left] = i;
            left += 1;
        }
        waiting.items.len = left;
        try live.commit(left == 0);
        if (left != 0) try live.compile();
    }
    try w.print("build scripts: {d} have outputs, {d} refused; {d} compiled and {d} started now; {d} of {d} roots not planned\n", .{ live.ran.count(), live.refusals.count(), live.compiled, cache.executions, failed, packages.items.len });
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
