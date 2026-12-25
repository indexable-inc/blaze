//! The scripts of many roots, each once, for the lanes of `--scripts`. A task runs once what it needs has run, and
//! the one that most roots wait for goes first. A lane is a process: one that dies costs its task.
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const graph = @import("../rust/package/mod.zig");
const now = @import("../accel/platform.zig").now;
const Unit = graph.Unit;
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;

/// What a lane answers. `scripts.zig` writes it.
const Refusal = host.images.Refusal;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const meta = std.meta;
const time = std.time;
const Done = struct {
    good: bool,
    ran: []const S,
    checking: []const S,
    refused: []const Refusal,
    compiled: usize,
    executions: usize,
    spent: Spent = .{},
};

/// Nanoseconds in the lanes, and of processor time: for scripts that of every process that was waited for.
pub const Spent = struct {
    compiling: [2]u64 = @splat(0),
    running: [2]u64 = @splat(0),
    /// Planning, reading and comparing.
    other: [2]u64 = @splat(0),

    fn lane(s: Spent) u64 {
        return s.compiling[0] + s.running[0] + s.other[0];
    }
};

fn owned(a: A, options: graph.Options) !graph.Options {
    var out = options;
    const features = try a.alloc(S, options.features.len);
    for (features, options.features) |*to, from| to.* = try a.dupe(u8, from);
    out.features = features;
    return out;
}

const Item = struct {
    name: S,
    /// Where it was seen first, and as which unit there.
    root: S,
    unit: usize,
    /// With which the root is planned. `unit` is a place in that plan and in no other.
    options: graph.Options,
    /// Tasks before it whose outputs it needs.
    needs: []const u32,
    script: bool,
    roots: usize = 0,
    state: enum { waiting, running, good, refused, blocked } = .waiting,
    err: S = "",
    detail: S = "",
    spent: Spent = .{},
};

const Plan = struct {
    root: S,
    options: graph.Options,
    tasks: []const u32,
    /// The plan with other features for the same root, when a script of this one was refused.
    otherwise: ?u32 = null,
    second: bool = false,
};

/// The status of a lane whose compile passed its limit.
pub const too_long = 73;

pub const Queue = struct {
    a: A,
    io: Io,
    w: *Io.Writer,
    store: host.images.Store,
    /// How many roots the run is for.
    roots: usize,
    /// The run is for another system than this one, whose outputs the mark counts.
    abroad: bool = false,
    unplanned: usize = 0,
    /// By what a script is before any script ran: its sources and those of all that it needs. Two of these can still
    /// be one program, which the lanes find out.
    items: std.AutoArrayHashMapUnmanaged([32]u8, Item) = .empty,
    plans: std.ArrayList(Plan) = .empty,
    /// The scripts that have outputs, by id. True for those that are for checking only, as a system library is missing.
    ran: std.StringArrayHashMapUnmanaged(bool) = .empty,
    order: []u32 = &.{},
    lock: Io.Mutex = .init,
    changed: Io.Condition = .init,
    compiled: usize = 0,
    executions: usize = 0,
    spent: Spent = .{},
    failed: ?anyerror = null,
    settled: usize = 0,
    said: u64 = 0,

    pub fn add(
        q: *Queue,
        a: A,
        cache: *host.Cache,
        root: S,
        options: graph.Options,
        units: []const Unit,
        needed: []const bool,
        macros: bool,
    ) !void {
        const need = try host.Cache.required(a, units, needed);
        var planner = host.modules.Planner{ .a = a, .io = q.io, .cache = cache };
        const ids = try a.alloc([32]u8, units.len);
        const task = try a.alloc(?u32, units.len);
        @memset(task, null);
        var mine: std.ArrayList(u32) = .empty;
        const only = try a.alloc(bool, units.len);
        @memset(only, false);
        for (units, need, 0..) |unit, wanted, i| {
            if (!wanted) continue;
            ids[i] = planner.next(
                unit,
                ids[0..i],
                if (unit.build_script) |script| q.items.keys()[task[script].?] else null,
            ) catch |err| {
                if (err == error.OutOfMemory) return err;
                // Such as a script that the package names and does not contain. It costs this root alone.
                try q.w.print("not planned {s}: {s}: {t}\n", .{ fs.path.basename(root), unit.root, err });
                q.unplanned += 1;
                return;
            };
            if (unit.target.kind != .build and !(macros and unit.target.kind == .proc_macro)) continue;
            const given = try a.alloc(host.modules.Before, unit.metadata_sources.len);
            for (given, unit.metadata_sources) |*one, src| {
                one.* = .{
                    .given = q.items.keys()[task[src.script].?],
                    .package = host.modules.published(units[src.script].package),
                };
            }
            const g = try q.items.getOrPut(
                q.a,
                if (unit.target.kind == .build) host.modules.run(ids[i], unit.run_env, given) else ids[i],
            );
            task[i] = @intCast(g.index);
            if (!g.found_existing) {
                only[i] = true;
                defer only[i] = false;
                var needs: std.ArrayList(u32) = .empty;
                for (try host.Cache.required(a, units, only), 0..) |up, k| {
                    if (up and k != i and units[k].target.kind == .build) try needs.append(q.a, task[k].?);
                }
                g.value_ptr.* = .{
                    .name = try std.fmt.allocPrint(q.a, "{s}{s}-{s}", .{
                        if (unit.target.kind == .build) "" else "the macros of ",
                        unit.package.name,
                        unit.package.version,
                    }),
                    .root = try q.a.dupe(u8, root),
                    .unit = i,
                    .options = try owned(q.a, options),
                    .needs = needs.items,
                    .script = unit.target.kind == .build,
                };
            }
            g.value_ptr.roots += 1;
            try mine.append(q.a, @intCast(g.index));
        }
        try q.plans.append(q.a, .{
            .root = try q.a.dupe(u8, root),
            .options = try owned(q.a, options),
            .tasks = mine.items,
        });
    }

    /// Whether a script of this package was refused in the plan.
    pub fn refuses(q: *const Queue, plan: u32, package: S) bool {
        for (q.plans.items[plan].tasks) |i| {
            const item = &q.items.values()[i];
            if (item.script and item.state == .refused and mem.eql(u8, item.name, package)) return true;
        }
        return false;
    }

    pub fn whole(q: *const Queue, plan: u32) bool {
        for (q.plans.items[plan].tasks) |i| if (q.items.values()[i].state != .good) return false;
        return true;
    }

    /// The first script that a plan without all of them lacks.
    fn stopper(q: *const Queue, plan: u32) S {
        return for (q.plans.items[plan].tasks) |i| {
            const item = &q.items.values()[i];
            if (item.state != .good) break if (item.state == .refused) item.name else item.err;
        } else unreachable;
    }

    /// Runs what was added since the last call.
    pub fn run(q: *Queue, lanes: usize, setup: S) !void {
        const items = q.items.values();
        q.order = try q.a.alloc(u32, items.len);
        for (q.order, 0..) |*to, i| to.* = @intCast(i);
        mem.sort(u32, q.order, @as([]const Item, items), struct {
            fn before(all: []const Item, x: u32, y: u32) bool {
                return if (all[x].roots != all[y].roots) all[x].roots > all[y].roots else x < y;
            }
        }.before);
        try q.w.print("{d} programs for {d} roots\n", .{ items.len, q.plans.items.len });
        try q.w.flush();
        q.said = now();
        const threads = try q.a.alloc(std.Thread, @min(lanes, items.len));
        for (threads) |*t| t.* = try .spawn(.{}, work, .{ q, setup });
        for (threads) |t| t.join();
        if (q.failed) |err| return err;
    }

    pub fn finished(q: *Queue, top: usize) !u8 {
        try q.commit(true);
        return q.report(top);
    }

    fn work(q: *Queue, setup: S) void {
        q.serve(setup) catch |err| {
            q.lock.lockUncancelable(q.io);
            defer q.lock.unlock(q.io);
            if (q.failed == null) q.failed = err;
            q.changed.broadcast(q.io);
        };
    }

    fn serve(q: *Queue, setup: S) !void {
        var arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer arena.deinit();
        const buffer = try heap.smp_allocator.alloc(u8, 4 << 20);
        defer heap.smp_allocator.free(buffer);
        var child: ?std.process.Child = null;
        var from: Io.File.Reader = undefined;
        defer if (child) |*c| c.kill(q.io);
        while (try q.next()) |i| {
            _ = arena.reset(.retain_capacity);
            const a = arena.allocator();
            if (child == null) {
                const argv = [_]S{ try std.process.executablePathAlloc(q.io, a), "--scripts-lane" };
                // One at a time: a lane that starts between another's pipe and its close-on-exec flag keeps that pipe
                // open, and the end of a crashed lane is never seen.
                try q.lock.lock(q.io);
                defer q.lock.unlock(q.io);
                child = try std.process.spawn(q.io, .{ .argv = &argv, .stdin = .pipe, .stdout = .pipe });
                from = child.?.stdout.?.readerStreaming(q.io, buffer);
                try child.?.stdin.?.writeStreamingAll(q.io, setup);
            }
            const item = q.items.values()[i];
            const answer = blk: {
                child.?.stdin.?.writeStreamingAll(
                    q.io,
                    try std.fmt.allocPrint(a, "{f}\n", .{std.json.fmt(
                        .{ .root = item.root, .unit = item.unit, .options = item.options },
                        .{},
                    )}),
                ) catch break :blk null;
                break :blk from.interface.takeDelimiter('\n') catch null;
            };
            if (answer) |line| {
                try q.finish(i, try std.json.parseFromSliceLeaky(Done, a, line, .{}));
                continue;
            }
            // It wrote why on the error stream, which is ours too.
            const term = try child.?.wait(q.io);
            child = null;
            const how = try std.fmt.allocPrint(a, "{any}", .{term});
            const err: S = if (meta.eql(term, .{ .exited = too_long })) "CompileTimeExceeded" else "CompilerDied";
            try q.finish(i, .{
                .good = false,
                .ran = &.{},
                .checking = &.{},
                .refused = &.{.{ .id = "", .script = item.name, .err = err, .detail = how }},
                .compiled = 0,
                .executions = 0,
            });
        }
    }

    /// The first task that can run now. Null when none is left.
    fn next(q: *Queue) !?u32 {
        try q.lock.lock(q.io);
        defer q.lock.unlock(q.io);
        const items = q.items.values();
        while (q.failed == null) {
            var running = false;
            for (q.order) |i| {
                const item = &items[i];
                running = running or item.state == .running;
                if (item.state != .waiting) continue;
                const ready = for (item.needs) |up| switch (items[up].state) {
                    .good => {},
                    .waiting, .running => break false,
                    .refused, .blocked => {
                        item.state = .blocked;
                        item.err = items[up].name;
                        q.settled += 1;
                        break false;
                    },
                } else true;
                if (!ready) continue;
                item.state = .running;
                return i;
            }
            if (!running) return null;
            try q.changed.wait(q.io, &q.lock);
        }
        return null;
    }

    fn finish(q: *Queue, i: u32, done: Done) !void {
        try q.lock.lock(q.io);
        defer q.lock.unlock(q.io);
        defer q.changed.broadcast(q.io);
        const item = &q.items.values()[i];
        item.state = if (done.good) .good else .refused;
        item.spent = done.spent;
        q.settled += 1;
        q.compiled += done.compiled;
        q.executions += done.executions;
        inline for (comptime meta.fieldNames(Spent)) |name| {
            for (&@field(q.spent, name), @field(done.spent, name)) |*sum, n| {
                sum.* += n;
            }
        }
        const before = q.ran.count();
        for ([_][]const S{ done.ran, done.checking }, [_]bool{ false, true }) |ids, checking| {
            for (ids) |id| if (!q.ran.contains(id)) try q.ran.put(q.a, try q.a.dupe(u8, id), checking);
        }
        if (!done.good) {
            // Another script can have failed in its place, such as one that its own needs share.
            const why: Refusal = if (done.refused.len != 0)
                done.refused[done.refused.len - 1]
            else
                .{ .id = "", .script = "", .err = "NoOutput", .detail = "" };
            item.err = try q.a.dupe(u8, why.err);
            item.detail = try mem.concat(
                q.a,
                u8,
                &.{
                    if (mem.eql(u8, why.script, item.name)) "" else why.script,
                    " ",
                    mem.trim(u8, why.detail, " \r\n"),
                },
            );
            try q.w.print("refused {s} ({d} roots): {s}:{s}\n", .{ item.name, item.roots, item.err, item.detail });
        }
        // Readers get each output as soon as it is there.
        if (q.ran.count() != before) try q.commit(false);
        if (now() - q.said > 30 * time.ns_per_s) {
            q.said = now();
            try q.w.print("{d} of {d} programs settled, {d} outputs\n", .{ q.settled, q.order.len, q.ran.count() });
        }
        try q.w.flush();
    }

    /// Readers move to these outputs. They stay with a store that has more until this run is over.
    fn commit(q: *Queue, over: bool) !void {
        var store = q.store;
        store.count = q.ran.count();
        // Until the run is over some roots still wait.
        store.roots = if (over) q.roots else 0;
        var arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        if (try host.images.Store.open(a, q.io, store.home)) |b| {
            if (q.abroad or b.count > store.count) {
                // A finished run over as many roots knows better than a mark that counts what readers no longer take.
                if (!q.abroad and
                    over and
                    store.roots >= b.roots and
                    mem.eql(u8, try b.makers(a), try store.makers(a)))
                {
                    return store.commit(a);
                }
                if (mem.eql(u8, try b.makers(a), try store.makers(a))) return;
                if (over) {
                    try q.w.print(
                        "readers keep the {d} outputs of tools {s}: this run has {d}. Run it with the roots of the larger run (--all).\n",
                        .{ b.count, b.tools[0..8], store.count },
                    );
                }
                return;
            }
        }
        try store.commit(a);
    }

    fn report(q: *Queue, top: usize) !u8 {
        const items = q.items.values();
        var plans: usize = 0;
        var have: usize = 0;
        var others: usize = 0;
        for (q.plans.items, 0..) |plan, i| {
            if (plan.second) continue;
            plans += 1;
            if (q.whole(@intCast(i))) have += 1 else if (plan.otherwise) |k| others += @intFromBool(q.whole(k));
        }
        var checking: usize = 0;
        for (q.ran.values()) |only| checking += @intFromBool(only);
        var refused: usize = 0;
        var blocked: usize = 0;
        for (items) |item| {
            refused += @intFromBool(item.state == .refused);
            blocked += @intFromBool(item.state == .blocked);
        }
        try q.w.print(
            "build scripts: {d} have outputs, {d} are for checking only, {d} refused, {d} wait for a refused one; {d} compiled and {d} started now\n",
            .{ q.ran.count() - checking, checking, refused, blocked, q.compiled, q.executions },
        );
        inline for (comptime meta.fieldNames(Spent)) |name| {
            const wall, const processor = @field(q.spent, name);
            try q.w.print("{s}: {d} s in the lanes, {d} s of processor\n", .{
                name,
                wall / time.ns_per_s,
                processor / time.ns_per_s,
            });
        }
        const slow = try q.a.dupe(u32, q.order);
        mem.sort(u32, slow, @as([]const Item, items), struct {
            fn before(all: []const Item, x: u32, y: u32) bool {
                return all[x].spent.lane() > all[y].spent.lane();
            }
        }.before);
        for (slow[0..@min(slow.len, 10)]) |i| {
            const spent = items[i].spent;
            if (spent.lane() < time.ns_per_s) break;
            try q.w.print("  slow {s}:", .{items[i].name});
            inline for (comptime meta.fieldNames(Spent)) |name| {
                try q.w.print(" {s} {d:.1} s ({d:.1} s of processor)", .{
                    name,
                    @as(f64, @floatFromInt(@field(spent, name)[0])) / time.ns_per_s,
                    @as(f64, @floatFromInt(@field(spent, name)[1])) / time.ns_per_s,
                });
            }
            try q.w.writeByte('\n');
        }
        try q.w.print("roots: {d} of {d} have all they need, {d} more with other features, {d} not planned\n", .{
            have,
            plans,
            others,
            q.unplanned,
        });
        var left = top;
        for (q.plans.items, 0..) |plan, i| {
            if (plan.second or q.whole(@intCast(i))) continue;
            if (plan.otherwise) |k| if (q.whole(k)) continue;
            if (left == 0) break;
            left -= 1;
            // With other features another script can be the one that stops it.
            try q.w.print("  left {s}: {s}", .{ fs.path.basename(plan.root), q.stopper(@intCast(i)) });
            if (plan.otherwise) |k| {
                try q.w.print("; with", .{});
                for (q.plans.items[k].options.features) |name| try q.w.print(" {s}", .{name});
                try q.w.print(": {s}", .{q.stopper(k)});
            }
            try q.w.writeByte('\n');
        }
        left = top;
        for (q.order) |i| {
            const item = items[i];
            if (item.state != .refused) continue;
            if (left == 0) break;
            left -= 1;
            try q.w.print("  {d} roots  {s}: {s}:{s}\n", .{ item.roots, item.name, item.err, item.detail });
        }
        return @intFromBool(refused != 0);
    }
};

test "rust.session a script runs once for each thing that it is told, and for each run whose metadata it reads" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var units: [2]Unit = undefined;
    for (&units, [_]S{ "ring", "tls" }) |*unit, name| {
        const dir = try fs.path.join(a, &.{ base, name });
        try tmp.dir.createDirPath(t.io, name);
        const root = try fs.path.join(a, &.{ dir, "build.rs" });
        try Io.Dir.cwd().writeFile(t.io, .{ .sub_path = root, .data = "fn main() {}" });
        unit.* = .{
            .package = .{ .dir = dir, .name = name, .version = "1.0.0" },
            .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
            .root = root,
            .crate_name = "build",
            .edition = .rust2021,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &.{.{ .name = "TARGET", .value = "here" }},
            .dependencies = &.{},
            .build_script = null,
            .host = true,
            .harness = false,
        };
    }
    units[1].metadata_sources = &.{.{ .script = 0, .links = "ring" }};
    var cache = host.Cache{ .arena = a, .runner = .{ .io = t.io, .worker = "" } };
    var said = Io.Writer.Allocating.init(a);
    var q = Queue{ .a = a, .io = t.io, .w = &said.writer, .store = undefined, .roots = 3 };
    try q.add(a, &cache, "one", .own, &units, &.{ false, true }, false);
    try q.add(a, &cache, "same", .own, &units, &.{ false, true }, false);
    try t.expectEqual(2, q.items.count());
    units[0].features = &.{"std"};
    try q.add(a, &cache, "other metadata", .own, &units, &.{ false, true }, false);
    try t.expectEqual(4, q.items.count());
    units[1].run_env = &.{.{ .name = "TARGET", .value = "there" }};
    try q.add(a, &cache, "other system", .own, &units, &.{ false, true }, false);
    try t.expectEqual(5, q.items.count());
    try t.expectEqualStrings("", said.written());
}

test "rust.session a run for another system leaves the mark that readers of this one follow" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const store = host.images.Store{
        .io = t.io,
        .home = try tmp.dir.realPathFileAlloc(t.io, ".", a),
        .tools = &@as([64]u8, @splat('2')),
    };
    var said = Io.Writer.Allocating.init(a);
    var q = Queue{ .a = a, .io = t.io, .w = &said.writer, .store = store, .roots = 300 };
    try q.ran.put(a, "here", false);
    try q.commit(true);
    const mark = (try host.images.Store.open(a, t.io, store.home)).?;
    try t.expectEqual(300, mark.roots);
    try q.ran.put(a, "there", false);
    q.abroad = true;
    q.roots = 5000;
    try q.commit(true);
    try t.expectEqualDeep(mark, (try host.images.Store.open(a, t.io, store.home)).?);
    try t.expectEqualStrings("", said.written());
}
