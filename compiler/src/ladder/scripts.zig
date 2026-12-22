//! zig build host-scripts && zig-out/bin/blaze-ladder --scripts DIR [--all] [--no-macros] [--top=25]
//! --ready in place of --scripts only says whether that was done with the keys of this source.
//! Runs, confined, the build scripts that the pinned sysroot and the first 300
//! roots of DIR/top5000.tsv need (every root with --all). This compiler compiles
//! a script that has no program yet, and refuses it by the causes if it cannot.
//! So it does with the programs that run macro crates, which later rungs start;
//! --no-macros leaves out those that do not exist yet.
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
    ran: std.AutoHashMapUnmanaged([32]u8, void) = .empty,
    units: []const Unit = &.{},
    id: [32]u8 = undefined,
    out_dir: ?S = null,
    package: usize = 0,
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

    pub fn image(l: *Live, units: []const Unit, index: usize, keys: []const [32]u8, outputs: []const ?host.Output) !?host.Image {
        const id = keys[index];
        if (l.known(id) != null) return null;
        l.units = units;
        l.id = id;
        l.out_dir = null;
        const result = try l.builder.image(l.a, units, index, id) orelse made: {
            const crates = try l.a.alloc(?[32]u8, index + 1);
            for (crates, units[0 .. index + 1], keys[0 .. index + 1]) |*to, unit, key| to.* = if (unit.target.kind == .proc_macro) key else null;
            try l.compile(units, index, id, crates, outputs, try l.script(units[index]), null);
            break :made try l.builder.image(l.a, units, index, id) orelse return error.MissingHostProgram;
        };
        l.out_dir = result.runtime.out_dir;
        try l.ran.put(l.keep, id, {});
        return result;
    }

    /// Compiles unit `index` as program `id`: a script, or with `list` the program that runs those macros of a macro
    /// crate. What this compiler cannot build is refused by its causes. `crates` are the keys of the macro crates.
    fn compile(l: *Live, units: []const Unit, index: usize, id: [32]u8, crates: []const ?[32]u8, outputs: []const ?host.Output, name: S, list: ?[]const host.macros.Macro) !void {
        const store = l.builder.store;
        const plan = try session.Session.Plan.init(l.a, units, index);
        const needed_crates = try l.a.alloc(?[32]u8, index + 1);
        for (needed_crates, plan.needed, crates[0 .. index + 1], 0..) |*to, needed, key, i| {
            to.* = if (needed) key else null;
            // A macro crate that has no program is a named gap of the crate that calls it.
            if (i != index and to.* != null) try l.macros(units, i, crates, outputs);
        }
        var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        if (l.library == null) try l.load(l.outputs);
        const start = now();
        const stored = try host.expander.Macros.stored(a, store, l.cache.store.?, needed_crates);
        const dir = path.dirname(try store.program(a, id, .older)).?;
        try Io.Dir.cwd().createDirPath(l.io, dir);
        const all = if (list) |m| try host.macros.programUnits(a, l.io, units, index, m, dir) else units;
        const to = try path.join(a, &.{ dir, "new" });
        const compiler: host_program.Compiler = .{ .io = l.io, .library = l.library.?, .code = store.home, .stored = store.home, .workers = l.workers };
        if (try compiler.compile(a, all, if (list == null) index else all.len - 1, outputs, &stored, to)) |text| {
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
        if (try files.hasFile(l.io, try store.program(l.a, id, .{ .native = store.native.? }))) return;
        if (!l.compiles_macros or l.known(id) != null) return;
        const unit = units[index];
        const name = try std.fmt.allocPrint(l.keep, "the macros of {s}-{s}", .{ unit.package.name, unit.package.version });
        l.builder.diagnostic = "";
        const list = host.images.Builder.defines(l.a, l.io, units, index, outputs) catch |err| return l.stopped(id, name, err);
        l.compile(units, index, id, crates, outputs, name, list) catch |err| return l.stopped(id, name, err);
    }

    fn stopped(l: *Live, id: [32]u8, name: S, err: anyerror) !void {
        if (err == error.OutOfMemory) return err;
        try l.refuse(id, .{ .script = name, .err = err, .plans = 1, .last = l.package, .detail = l.builder.diagnostic });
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

    fn script(l: *Live, unit: Unit) !S {
        return std.fmt.allocPrint(l.keep, "{s}-{s}", .{ unit.package.name, unit.package.version });
    }

    /// Runs the scripts of a plan and makes the programs of its macro crates.
    fn replay(l: *Live, a: A, package: usize, plan: *const session.Session.Plan) ![]const ?host.Output {
        l.a = a;
        l.package = package;
        const found = try l.cache.collect(a, l.builder.store.compiler, plan.units, plan.needed, l);
        for (found.macros, plan.needed, 0..) |key, needed, i| if (needed and key != null) try l.macros(plan.units, i, found.macros, found.outputs);
        return found.outputs;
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
    var builder = try host.images.Builder.install(keep, io, store_dir, try path.join(keep, &.{ user, ".blaze", "bin", "blaze" }), try path.join(keep, &.{ bin, "blaze-host-worker" }), try path.join(keep, &.{ bin, "blaze-rustc" }), try path.join(keep, &.{ bin, "libblaze-macro-host.dylib" }), try path.join(keep, &.{ bin, "blaze-host-tool" }), try path.join(keep, &.{ user, ".local", "zig" }));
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
        const outputs = try live.replay(keep, std.math.maxInt(usize), &plan);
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
    var known: usize = 0;
    for (packages.items, 0..) |pkg, i| {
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
        _ = try live.replay(a, i, &plan);
        // Readers get each program as soon as it is there.
        if (live.compiled != known) try live.commit(false);
        known = live.compiled;
    }
    try live.commit(true);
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
