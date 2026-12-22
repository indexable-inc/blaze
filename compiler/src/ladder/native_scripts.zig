//! zig build ladder-dev && zig-out/bin/blaze-ladder-dev --scripts-native DIR --out=OUT [--only=NAME] [--top=25] [--jobs=2]
//! Compiles the build scripts of the first 300 roots of DIR/top5000.tsv with this compiler, runs each confined, and
//! compares what it says and writes with the outputs that DIR/host has from the older compiler. Changes nothing in DIR.
//! OUT/report: a line for each script, then the causes, the one that stops most scripts first. OUT/NAME: its program
//! and output.
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const environment = @import("../rust/host/environment.zig");
const graph = @import("../rust/package/mod.zig");
const cfg = @import("../rust/package/cfg.zig");
const session = @import("../rust/session.zig");
const files = @import("../project/files.zig");
const library = @import("../project/library.zig");
const commands = @import("../project/commands.zig");
const Replay = @import("../project/scripts.zig").Replay;
const names = @import("names.zig");
const pool = @import("../fast/work_pool.zig");
const now = @import("../accel/platform.zig").now;
const Unit = graph.Unit;
const Io = std.Io;
const Dir = Io.Dir;
const S = []const u8;
const A = std.mem.Allocator;
const path = std.fs.path;

pub const Options = struct { out: S, only: ?S = null, limit: usize = 300, top: usize = 25, jobs: u32 = 2 };

/// The program of script `index`, or null after `w` has the reason. `ready` has the outputs and macros that the
/// script's own libraries need.
pub fn compile(a: A, io: Io, lib: *const library.Library, home: S, ready: *const session.Session.Plan, index: usize, stored: S, to: S, workers: ?*pool.WorkPool, w: *Io.Writer) !bool {
    const units = try a.dupe(Unit, ready.units[0 .. index + 1]);
    // Cargo builds host crates to unwind. A program of ours does what its target does, and its code must say so too.
    // Where that is an abort, a script that panics fails as a whole, and nothing takes its output.
    const does = try std.fmt.allocPrint(a, "panic=\"{t}\"", .{try cfg.panic(commands.checked.triple(), .target)});
    for (units) |*unit| {
        const own = try a.dupe(S, unit.cfgs);
        for (own) |*flag| if (std.mem.startsWith(u8, flag.*, "panic=")) {
            flag.* = does;
        };
        unit.cfgs = own;
    }
    var plan = try session.Session.Plan.init(a, units, index);
    plan.scripts = ready.scripts;
    plan.macros = ready.macros;
    var roots: std.ArrayList(S) = .empty;
    try roots.append(a, stored);
    for (plan.units, plan.needed) |unit, needed| if (needed) {
        try roots.append(a, try Dir.cwd().realPathFileAlloc(io, unit.package.dir, a));
        try roots.appendSlice(a, try host.modules.siblings(a, io, unit));
    };
    var front = try lib.program(a);
    _ = try files.build(&plan, &front, .{ .io = io, .roots = roots.items }, workers);
    const db = try a.create(session.Database);
    db.* = try front.queries(if (workers) |p| @intCast(p.threadCount()) else 1);
    const made = try commands.program(a, io, home, commands.checked, db, plan.built[index].?, workers, w) orelse return false;
    try made.image.write(a, io, to, made.product.entry, plan.units[index].crate_name);
    return true;
}

const Script = struct { name: S, roots: usize = 1, last: usize, says: S = "", ns: u64 = 0, good: bool = false };
const Cause = struct { text: S, scripts: usize = 0, roots: usize = 0, first: S };

const Live = struct {
    keep: A,
    io: Io,
    w: *Io.Writer,
    o: Options,
    lib: *const library.Library,
    replay: *Replay,
    workers: ?*pool.WorkPool,
    scripts: std.AutoArrayHashMapUnmanaged([32]u8, Script) = .empty,
    causes: std.StringArrayHashMapUnmanaged(Cause) = .empty,
    /// The scripts whose key was seen in the plan at hand.
    keys: std.ArrayList(struct { unit: usize, id: [32]u8 }) = .empty,
    scratch: A = undefined,

    pub fn image(l: *Live, units: []const Unit, index: usize, keys: []const [32]u8, _: []const ?host.Output) !?host.Image {
        const id = keys[index];
        try l.keys.append(l.keep, .{ .unit = index, .id = id });
        var store = l.replay.store;
        store.library = store.published;
        if (!try files.hasFile(l.io, try store.program(l.scratch, id))) return null;
        return try store.image(l.scratch, units, index, id);
    }

    pub fn refused(_: *Live, _: usize, err: anyerror) !void {
        if (err != error.MissingHostTranscript) return err;
    }

    fn blame(l: *Live, s: *Script, text: S) !void {
        const g = try l.causes.getOrPut(l.keep, text);
        if (!g.found_existing) {
            g.key_ptr.* = try l.keep.dupe(u8, text);
            g.value_ptr.* = .{ .text = g.key_ptr.*, .first = s.name };
        }
        g.value_ptr.scripts += 1;
        g.value_ptr.roots += s.roots;
    }

    fn package(l: *Live, a: A, number: usize, units: []const Unit, root: usize) !void {
        l.scratch = a;
        l.keys.clearRetainingCapacity();
        var plan = try session.Session.Plan.init(a, units, root);
        plan.scoring = true;
        const found = try l.replay.cache.collect(a, l.replay.store.compiler, plan.units, plan.needed, l);
        plan.scripts = found.outputs;
        const stored = try a.create(host.expander.Macros);
        stored.* = try .stored(a, l.replay.store, l.replay.cache.store.?, found.macros);
        plan.macros = stored;
        for (l.keys.items) |k| {
            const g = try l.scripts.getOrPut(l.keep, k.id);
            if (g.found_existing) {
                g.value_ptr.roots += @intFromBool(g.value_ptr.last != number);
                g.value_ptr.last = number;
                continue;
            }
            const unit = units[k.unit];
            const s = g.value_ptr;
            s.* = .{ .name = try std.fmt.allocPrint(l.keep, "{s}-{s}", .{ unit.package.name, unit.package.version }), .last = number };
            if (l.o.only) |only| if (!std.mem.startsWith(u8, s.name, only)) continue;
            var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
            defer arena.deinit();
            // The next line tells which script a crash belongs to.
            try l.w.print("{s}: ", .{s.name});
            try l.w.flush();
            const start = now();
            const says = l.one(arena.allocator(), &plan, k.unit, k.id, s) catch |err| switch (err) {
                error.OutOfMemory => return err,
                else => try std.fmt.allocPrint(l.keep, "stopped: {t}", .{err}),
            };
            s.ns = now() - start;
            s.says = try l.keep.dupe(u8, says);
            try l.w.print("{d:.1} s, {s}\n", .{ @as(f64, @floatFromInt(s.ns)) / 1e9, s.says });
            try l.w.flush();
        }
    }

    fn one(l: *Live, a: A, plan: *const session.Session.Plan, index: usize, id: [32]u8, s: *Script) !S {
        const hex = std.fmt.bytesToHex(id, .lower);
        const dir = try path.join(a, &.{ l.o.out, try std.fmt.allocPrint(a, "{s}-{s}", .{ s.name, hex[0..8] }) });
        try Dir.cwd().deleteTree(l.io, dir);
        const out = try path.join(a, &.{ dir, "out" });
        try Dir.cwd().createDirPath(l.io, out);
        const file = try path.join(a, &.{ dir, "program" });
        var text = Io.Writer.Allocating.init(a);
        if (!try compile(a, l.io, l.lib, l.o.out, plan, index, l.replay.store.home, file, l.workers, &text.writer)) {
            try Dir.cwd().writeFile(l.io, .{ .sub_path = try path.join(a, &.{ dir, "refused" }), .data = text.written() });
            return "does not compile";
        }
        const old = plan.scripts[index] orelse return "compiles; the older compiler gave no output to compare";
        const unit = plan.units[index];
        var store = l.replay.store;
        store.library = store.published;
        const at = try store.image(a, plan.units, index, id);
        const metadata = try a.alloc(?[]const @import("../rust/package/model.zig").Env, index);
        for (metadata, plan.scripts[0..index]) |*m, given| m.* = if (given) |g| try g.metadata(a) else null;
        var runtime = at.runtime;
        runtime.out_dir = out;
        var runner = l.replay.cache.runner;
        runner.reads = at.reads;
        runner.program = at.program;
        const ran = runner.run(a, file, at.source, out, try environment.ofScript(a, unit, runtime, metadata)) catch |err| {
            try Dir.cwd().writeFile(l.io, .{ .sub_path = try path.join(a, &.{ dir, "refused" }), .data = runner.diagnostic });
            return std.fmt.allocPrint(a, "compiles but stops: {t}: {s}", .{ err, std.mem.trim(u8, runner.diagnostic[0..@min(runner.diagnostic.len, 300)], " \r\n") });
        };
        try Dir.cwd().writeFile(l.io, .{ .sub_path = try path.join(a, &.{ dir, "stdout" }), .data = ran.stdout });
        if (!std.mem.eql(u8, ran.stdout, try std.mem.replaceOwned(u8, a, old.stdout, old.out_dir, out))) return "WRONG: other directives";
        if (try differs(a, l.io, old.out_dir, out)) |name| return std.fmt.allocPrint(a, "WRONG: another {s}", .{name});
        s.good = true;
        return "same output";
    }

    /// The first file that only one side has, or that is not equal.
    fn differs(a: A, io: Io, old: S, new: S) !?S {
        for ([_][2]S{ .{ old, new }, .{ new, old } }) |side| {
            var dir = try Dir.cwd().openDir(io, side[0], .{ .iterate = true, .follow_symlinks = false });
            defer dir.close(io);
            var walk = try dir.walk(a);
            while (try walk.next(io)) |item| if (item.kind != .directory) {
                const mine = try dir.readFileAlloc(io, item.path, a, .limited(64 << 20));
                const theirs = Dir.cwd().readFileAlloc(io, try path.join(a, &.{ side[1], item.path }), a, .limited(64 << 20)) catch |err| switch (err) {
                    error.FileNotFound => return try a.dupe(u8, item.path),
                    else => return err,
                };
                // A file may name the directory it is in.
                if (!std.mem.eql(u8, try std.mem.replaceOwned(u8, a, mine, side[0], ""), try std.mem.replaceOwned(u8, a, theirs, side[1], ""))) return try a.dupe(u8, item.path);
            };
        }
        return null;
    }

    /// Reads back what each script left, now that `roots` is final.
    fn report(l: *Live) !void {
        const a = l.keep;
        var out = Io.Writer.Allocating.init(a);
        const Order = struct {
            fn script(_: void, x: Script, y: Script) bool {
                return if (x.roots != y.roots) x.roots > y.roots else std.mem.lessThan(u8, x.name, y.name);
            }
            fn cause(_: void, x: Cause, y: Cause) bool {
                if (x.scripts != y.scripts) return x.scripts > y.scripts;
                return if (x.roots != y.roots) x.roots > y.roots else std.mem.lessThan(u8, x.text, y.text);
            }
        };
        for (l.scripts.keys(), l.scripts.values()) |id, *s| if (s.says.len != 0 and !s.good) {
            const hex = std.fmt.bytesToHex(id, .lower);
            if (!std.mem.eql(u8, s.says, "does not compile")) {
                try l.blame(s, s.says);
                continue;
            }
            const text = try Dir.cwd().readFileAlloc(l.io, try std.fmt.allocPrint(a, "{s}/{s}-{s}/refused", .{ l.o.out, s.name, hex[0..8] }), a, .limited(16 << 20));
            var lines = std.mem.tokenizeScalar(u8, text, '\n');
            const head = lines.next() orelse return error.NoReason;
            var some = false;
            while (lines.next()) |line| if (line[0] != ' ') {
                some = true;
                try l.blame(s, line[(std.mem.findScalar(u8, line, ' ') orelse return error.NoReason) + 1 ..]);
            };
            if (!some) try l.blame(s, head[(std.mem.findPos(u8, head, 0, "`: ") orelse return error.NoReason) + 3 ..]);
        };
        const scripts = l.scripts.values();
        var tried: usize = 0;
        var good: usize = 0;
        for (scripts) |s| {
            tried += @intFromBool(s.says.len != 0);
            good += @intFromBool(s.good);
        }
        std.mem.sort(Script, scripts, {}, Order.script);
        for (scripts) |s| if (s.says.len != 0) try out.writer.print("{d} roots  {s}: {d:.1} s, {s}\n", .{ s.roots, s.name, @as(f64, @floatFromInt(s.ns)) / 1e9, s.says });
        const causes = l.causes.values();
        std.mem.sort(Cause, causes, {}, Order.cause);
        try out.writer.writeAll("\nscripts  roots  cause\n");
        for (causes) |c| try out.writer.print("{d}  {d}  {s}  ({s})\n", .{ c.scripts, c.roots, c.text, c.first });
        try Dir.cwd().writeFile(l.io, .{ .sub_path = try path.join(a, &.{ l.o.out, "report" }), .data = out.written() });
        try l.w.print("{d} of {d} scripts give the output of the older compiler; {d} causes\n", .{ good, tried, causes.len });
        for (causes[0..@min(l.o.top, causes.len)]) |c| try l.w.print("  {d} scripts, {d} roots  {s}  ({s})\n", .{ c.scripts, c.roots, c.text, c.first });
    }
};

pub fn command(gpa: A, io: Io, args: []const S, w: *Io.Writer) !u8 {
    var o: Options = .{ .out = "" };
    var home: ?S = null;
    for (args) |arg| {
        if (std.mem.startsWith(u8, arg, "--out=")) {
            o.out = arg["--out=".len..];
        } else if (std.mem.startsWith(u8, arg, "--only=")) {
            o.only = arg["--only=".len..];
        } else if (std.mem.startsWith(u8, arg, "--top=")) {
            o.top = try std.fmt.parseInt(usize, arg["--top=".len..], 10);
        } else if (std.mem.startsWith(u8, arg, "--jobs=")) {
            o.jobs = try std.fmt.parseInt(u32, arg["--jobs=".len..], 10);
        } else if (std.mem.startsWith(u8, arg, "-")) {
            return error.UnknownFlag;
        } else {
            if (home != null) return error.ExpectedOneCorpus;
            home = arg;
        }
    }
    if (o.out.len == 0) return error.ExpectedOut;
    return run(gpa, io, home orelse return error.ExpectedOneCorpus, o, w);
}

pub fn run(gpa: A, io: Io, home: S, given: Options, w: *Io.Writer) !u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const keep = arena.allocator();
    var o = given;
    try Dir.cwd().createDirPath(io, o.out);
    o.out = try Dir.cwd().realPathFileAlloc(io, o.out, keep);
    const dir = try Dir.cwd().realPathFileAlloc(io, home, keep);
    var replay = try Replay.open(keep, io, dir) orelse return error.NoOutputsToCompare;
    defer replay.close();
    const lease = if (o.jobs == 1) null else try pool.acquirePool(io, o.jobs);
    defer if (lease) |l| l.release();
    const workers = if (lease) |l| l.pool else null;
    const start = now();
    const lib = try library.Library.load(keep, std.heap.smp_allocator, io, .{}, workers);
    try w.print("library in {d:.1} s\n", .{@as(f64, @floatFromInt(now() - start)) / 1e9});
    var packages: std.ArrayList(names.Package) = .empty;
    if (!try names.ranked(keep, io, dir, o.limit, &packages)) return error.ExpectedOneCorpus;
    var registry: graph.Cache = .{ .a = keep, .io = io, .src_dir = packages.items[0].base, .index_dir = try path.join(keep, &.{ dir, "index" }) };
    var live: Live = .{ .keep = keep, .io = io, .w = w, .o = o, .lib = &lib, .replay = &replay, .workers = workers };
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var unplanned: usize = 0;
    for (packages.items, 0..) |pkg, i| {
        _ = scratch.reset(.{ .retain_with_limit = 64 << 20 });
        const a = scratch.allocator();
        const units = graph.plan(a, &registry, pkg.root, .{ .use_lock = false }) catch |err| {
            if (err == error.OutOfMemory) return err;
            unplanned += 1;
            continue;
        };
        const root = session.libraryUnit(units, pkg.root) catch {
            unplanned += 1;
            continue;
        };
        try live.package(a, i, units, root);
    }
    if (unplanned != 0) try w.print("{d} of {d} roots not planned\n", .{ unplanned, packages.items.len });
    try live.report();
    return 0;
}
