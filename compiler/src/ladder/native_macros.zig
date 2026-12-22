//! zig build ladder-dev && zig-out/bin/blaze-ladder-dev --macros-native DIR --out=OUT [--only=NAME] [--top=25] [--jobs=4] [--keep] [--root=NAME-VERSION]
//! Compiles the programs that run the macro crates of the first 300 roots of DIR/top5000.tsv with this compiler. Then
//! it resolves the crates of each root and runs every macro call twice, confined: with that program and with the one
//! the older compiler left in DIR/host. The answers must have the same bytes. Changes nothing in DIR.
//! --root takes that directory of DIR/src instead of the first 300.
//! --keep uses the programs of an earlier run in OUT, to compare again.
//! OUT/NAME-ID: a program, or why there is none. OUT/report: a line for each macro crate, then the causes.
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const graph = @import("../rust/package/mod.zig");
const session = @import("../rust/session.zig");
const files = @import("../project/files.zig");
const host_program = @import("../project/host_program.zig");
const library = @import("../project/library.zig");
const Replay = @import("../project/scripts.zig").Replay;
const names = @import("names.zig");
const pool = @import("../fast/work_pool.zig");
const now = @import("../accel/platform.zig").now;
const Macros = host.expander.Macros;
const Unit = graph.Unit;
const Io = std.Io;
const Dir = Io.Dir;
const S = []const u8;
const A = std.mem.Allocator;
const path = std.fs.path;

const Options = struct { out: S = "", only: ?S = null, root: ?S = null, keep: bool = false, limit: usize = 300, top: usize = 25, jobs: u32 = 4 };

const Row = struct {
    name: S,
    dir: S,
    roots: usize = 0,
    ns: u64 = 0,
    built: bool = false,
    /// Null without a program to compare with.
    oracle: bool,
    calls: usize = 0,
    wrong: usize = 0,
};

const Live = struct {
    keep: A,
    io: Io,
    w: *Io.Writer,
    o: Options,
    lib: *const library.Library,
    replay: *Replay,
    workers: ?*pool.WorkPool,
    records: Dir,
    /// By the crate's identity.
    rows: std.AutoArrayHashMapUnmanaged([32]u8, Row) = .empty,
    macros: Macros = undefined,
    /// Crates resolve on several threads.
    lock: Io.Mutex = .init,

    fn package(l: *Live, a: A, units: []const Unit, main: []const usize) !void {
        var plan = try session.Session.Plan.init(a, units, main);
        plan.scoring = true;
        _ = try l.replay.outputs(a, &plan);
        const stored = plan.macros.?;
        var silent = false;
        for (stored.ids, plan.needed, 0..) |key, needed, i| {
            if (!needed) continue;
            const id = key orelse continue;
            const entry = try l.rows.getOrPut(l.keep, id);
            if (!entry.found_existing) {
                const unit = units[i];
                const name = try std.fmt.allocPrint(l.keep, "{s}-{s}", .{ unit.package.name, unit.package.version });
                const old = try l.replay.store.program(a, host.images.macroProgram(id), .older);
                entry.value_ptr.* = .{ .name = name, .dir = try std.fmt.allocPrint(l.keep, "{s}/{s}-{s}", .{ l.o.out, name, std.fmt.bytesToHex(id, .lower)[0..8] }), .oracle = try files.hasFile(l.io, old) };
                if (l.o.only == null or std.mem.startsWith(u8, name, l.o.only.?)) try l.compile(&plan, i, entry.value_ptr);
            }
            entry.value_ptr.roots += 1;
            // Most crates that link a macro crate never call it.
            if (entry.value_ptr.built and entry.value_ptr.oracle and entry.value_ptr.calls == 0) silent = true;
        }
        if (!silent) return;
        l.macros = stored.*;
        l.macros.records = l.records;
        l.macros.program = program;
        l.macros.twin = .{ .context = l, .program = second, .compared = compared };
        plan.macros = &l.macros;
        var roots: std.ArrayList(S) = .empty;
        try roots.append(a, l.replay.store.home);
        for (plan.units, plan.needed) |unit, needed| if (needed) {
            try roots.append(a, try Dir.cwd().realPathFileAlloc(l.io, unit.package.dir, a));
            try roots.appendSlice(a, try host.modules.siblings(a, l.io, unit));
        };
        var front = try l.lib.program(a);
        _ = files.build(&plan, &front, .{ .io = l.io, .roots = roots.items }, l.workers) catch |err| {
            if (err == error.OutOfMemory) return err;
            try l.w.print("{s} does not resolve: {t}\n", .{ units[main[0]].package.name, err });
        };
    }

    fn compile(l: *Live, plan: *const session.Session.Plan, index: usize, row: *Row) !void {
        var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        if (l.o.keep and try files.hasFile(l.io, try path.join(a, &.{ row.dir, "program" }))) {
            row.ns = 1;
            row.built = true;
            return;
        }
        // The next line tells which crate a crash belongs to.
        try l.w.print("{s}: ", .{row.name});
        try l.w.flush();
        const start = now();
        const why: ?S = l.one(a, plan, index, row.dir) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => try std.fmt.allocPrint(a, "`macros`: {t}\n", .{err}),
        };
        row.ns = now() - start;
        row.built = why == null;
        if (why) |text| try Dir.cwd().writeFile(l.io, .{ .sub_path = try path.join(a, &.{ row.dir, "refused" }), .data = text });
        try l.w.print("{d:.1} s, {s}\n", .{ @as(f64, @floatFromInt(row.ns)) / 1e9, if (row.built) "compiles" else "does not compile" });
        try l.w.flush();
    }

    fn one(l: *Live, a: A, plan: *const session.Session.Plan, index: usize, dir: S) !?S {
        try Dir.cwd().deleteTree(l.io, dir);
        try Dir.cwd().createDirPath(l.io, dir);
        const unit = plan.units[index];
        const list = try host.macros.defined(a, l.io, if (unit.build_script) |script| try (plan.scripts[script] orelse return error.MissingBuildScriptOutput).apply(a, unit) else unit);
        const units = try host.macros.programUnits(a, l.io, plan.units, index, list, dir);
        const compiler: host_program.Compiler = .{ .io = l.io, .library = l.lib, .code = l.o.out, .stored = l.replay.store.home, .workers = l.workers, .names = true };
        return compiler.compile(a, units, units.len - 1, plan.scripts, plan.macros.?, try path.join(a, &.{ dir, "program" }));
    }

    fn program(m: *const Macros, a: A, id: [32]u8) anyerror!?S {
        const l: *const Live = @fieldParentPtr("macros", m);
        const row = l.rows.get(id) orelse return error.UnknownMacroCrate;
        if (row.oracle) return try l.replay.store.program(a, host.images.macroProgram(id), .older);
        return if (row.built) try path.join(a, &.{ row.dir, "program" }) else null;
    }

    fn second(context: *anyopaque, a: A, id: [32]u8) anyerror!?S {
        const l: *Live = @ptrCast(@alignCast(context));
        const row = l.rows.get(id) orelse return error.UnknownMacroCrate;
        return if (row.oracle and row.built) try path.join(a, &.{ row.dir, "program" }) else null;
    }

    fn compared(context: *anyopaque, id: [32]u8, calls: usize, old: S, new: ?S, why: S) anyerror!void {
        const l: *Live = @ptrCast(@alignCast(context));
        l.lock.lockUncancelable(l.io);
        defer l.lock.unlock(l.io);
        const row = l.rows.getPtr(id) orelse return error.UnknownMacroCrate;
        row.calls += calls;
        if (new) |text| if (std.mem.eql(u8, old, text)) return;
        row.wrong += calls;
        // The first difference is enough to look at.
        if (row.wrong != calls) return;
        for ([_]S{ "answer.old", "answer.new" }, [_]S{ old, new orelse why }) |name, text| {
            const to = try path.join(l.keep, &.{ row.dir, name });
            try Dir.cwd().writeFile(l.io, .{ .sub_path = to, .data = text });
        }
        try l.w.print("  {s}: {s}{s}\n", .{ row.name, if (new == null) "stops: " else "WRONG: another answer", if (new == null) why[0..@min(why.len, 300)] else "" });
        try l.w.flush();
    }

    fn report(l: *Live) !void {
        const a = l.keep;
        const Cause = struct {
            text: S,
            crates: usize = 0,
            first: S,
            fn before(_: void, x: @This(), y: @This()) bool {
                return if (x.crates != y.crates) x.crates > y.crates else std.mem.lessThan(u8, x.text, y.text);
            }
        };
        var causes: std.StringArrayHashMapUnmanaged(Cause) = .empty;
        var out = Io.Writer.Allocating.init(a);
        const rows = l.rows.values();
        std.mem.sort(Row, rows, {}, struct {
            fn before(_: void, x: Row, y: Row) bool {
                return if (x.roots != y.roots) x.roots > y.roots else std.mem.lessThan(u8, x.name, y.name);
            }
        }.before);
        var tried: usize = 0;
        var built: usize = 0;
        var same: usize = 0;
        for (rows) |row| if (row.ns != 0) {
            tried += 1;
            built += @intFromBool(row.built);
            same += @intFromBool(row.calls != 0 and row.wrong == 0);
            try out.writer.print("{d} roots  {s}: {d:.1} s, ", .{ row.roots, row.name, @as(f64, @floatFromInt(row.ns)) / 1e9 });
            if (row.built) {
                if (row.oracle) try out.writer.print("{d} of {d} calls differ\n", .{ row.wrong, row.calls }) else try out.writer.writeAll("compiles; the older compiler left no program to compare with\n");
                continue;
            }
            const text = try Dir.cwd().readFileAlloc(l.io, try path.join(a, &.{ row.dir, "refused" }), a, .limited(16 << 20));
            const list = try host_program.causes(a, text);
            try out.writer.print("{f}\n", .{list[0]});
            for (list) |line| {
                const cause = line.name;
                const g = try causes.getOrPut(a, cause);
                if (!g.found_existing) g.value_ptr.* = .{ .text = cause, .first = row.name };
                g.value_ptr.crates += 1;
            }
        };
        const list = causes.values();
        std.mem.sort(Cause, list, {}, Cause.before);
        try out.writer.writeAll("\ncrates  cause\n");
        for (list) |c| try out.writer.print("{d}  {s}  ({s})\n", .{ c.crates, c.text, c.first });
        try Dir.cwd().writeFile(l.io, .{ .sub_path = try path.join(a, &.{ l.o.out, "report" }), .data = out.written() });
        try l.w.print("{d} of {d} macro crates compile, {d} answer all their calls as before; {d} causes\n", .{ built, tried, same, list.len });
        for (list[0..@min(l.o.top, list.len)]) |c| try l.w.print("  {d} crates  {s}  ({s})\n", .{ c.crates, c.text, c.first });
    }
};

pub fn command(gpa: A, io: Io, args: []const S, w: *Io.Writer) !u8 {
    var o: Options = .{};
    var home: ?S = null;
    for (args) |arg| {
        if (std.mem.startsWith(u8, arg, "--out=")) {
            o.out = arg["--out=".len..];
        } else if (std.mem.startsWith(u8, arg, "--only=")) {
            o.only = arg["--only=".len..];
        } else if (std.mem.startsWith(u8, arg, "--root=")) {
            o.root = arg["--root=".len..];
        } else if (std.mem.startsWith(u8, arg, "--top=")) {
            o.top = try std.fmt.parseInt(usize, arg["--top=".len..], 10);
        } else if (std.mem.startsWith(u8, arg, "--jobs=")) {
            o.jobs = try std.fmt.parseInt(u32, arg["--jobs=".len..], 10);
        } else if (std.mem.eql(u8, arg, "--keep")) {
            o.keep = true;
        } else if (std.mem.startsWith(u8, arg, "-")) {
            return error.UnknownFlag;
        } else {
            if (home != null) return error.ExpectedOneCorpus;
            home = arg;
        }
    }
    if (o.out.len == 0) return error.ExpectedOut;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const keep = arena.allocator();
    const dir = try Dir.cwd().realPathFileAlloc(io, home orelse return error.ExpectedOneCorpus, keep);
    try Dir.cwd().createDirPath(io, o.out);
    o.out = try Dir.cwd().realPathFileAlloc(io, o.out, keep);
    // Answers of an earlier run would hide what this one is for.
    const records = try path.join(keep, &.{ o.out, "records" });
    try Dir.cwd().deleteTree(io, records);
    try Dir.cwd().createDirPath(io, records);
    var records_dir = try Dir.cwd().openDir(io, records, .{});
    defer records_dir.close(io);
    var replay = try Replay.open(keep, io, dir) orelse return error.NoStoredOutputs;
    defer replay.close();
    const lease = if (o.jobs == 1) null else try pool.acquirePool(io, o.jobs);
    defer if (lease) |l| l.release();
    const workers = if (lease) |l| l.pool else null;
    const lib = try library.Library.load(keep, std.heap.smp_allocator, io, .{}, workers);
    var packages: std.ArrayList(names.Package) = .empty;
    if (o.root) |name| {
        const src: S = try Dir.cwd().realPathFileAlloc(io, try path.join(keep, &.{ dir, "src" }), keep);
        try packages.append(keep, .{ .root = try path.resolve(keep, &.{ src, name }), .base = src });
    } else if (!try names.ranked(keep, io, dir, o.limit, &packages)) return error.ExpectedOneCorpus;
    var registry: graph.Cache = .{ .a = keep, .io = io, .src_dir = packages.items[0].base, .index_dir = try path.join(keep, &.{ dir, "index" }) };
    var live: Live = .{ .keep = keep, .io = io, .w = w, .o = o, .lib = &lib, .replay = &replay, .workers = workers, .records = records_dir };
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var unplanned: usize = 0;
    for (packages.items) |pkg| {
        _ = scratch.reset(.{ .retain_with_limit = 64 << 20 });
        const a = scratch.allocator();
        const units = graph.plan(a, &registry, pkg.root, .{ .use_lock = false }) catch |err| {
            if (err == error.OutOfMemory) return err;
            try w.print("{s}: {t}\n", .{ path.basename(pkg.root), err });
            unplanned += 1;
            continue;
        };
        const roots = session.mainUnits(a, units, pkg.root) catch |err| {
            if (err == error.OutOfMemory) return err;
            try w.print("{s}: {t}\n", .{ path.basename(pkg.root), err });
            unplanned += 1;
            continue;
        };
        try live.package(a, units, roots);
    }
    if (unplanned != 0) try w.print("{d} of {d} roots not planned\n", .{ unplanned, packages.items.len });
    try live.report();
    return 0;
}
