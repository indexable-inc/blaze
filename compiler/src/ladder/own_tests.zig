//! The crates' own tests, as proof that compiled code is right. Our compiler and rustc build the same units of one plan
//! with the library's `test` crate as harness, both programs run confined, and every test that rustc's program passes
//! has to pass in ours. A file of `tests/` is a program of its own, so an error of ours in one costs that one only.
//! What runs is what cargo runs without options, so a target with `test = false` is left out, and so are doc tests.
//! A crate whose dev-dependencies are not in the corpus is named and not judged. Nothing is fetched.
const std = @import("std");
const commands = @import("../project/commands.zig");
const confined = @import("../project/confined.zig");
const graph = @import("../rust/package/mod.zig");
const ledger = @import("ledger.zig");
const library = @import("../project/library.zig");
const names = @import("names.zig");
const packages = @import("packages.zig");
const project = @import("../project/package.zig");
const rustc = @import("../rust/rustc.zig");
const score = @import("score.zig");
const snapshot = @import("../rust/host/cache.zig").snapshot;
const work = @import("../fast/work_pool.zig");
const now = @import("../accel/platform.zig").now;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const join = std.fs.path.join;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const fs = std.fs;
const hash = std.hash;
const heap = std.heap;
const mem = std.mem;
const process = std.process;

pub const Options = struct { corpus: S, ranks: score.Ranks, only: ?S, jobs: u32, output: ?S, since: ?S };

const State = enum { ok, failed, ignored, crashed, slow, loud, unasked };
const Outcome = struct { state: State, detail: S = "" };
const Outcomes = std.StringArrayHashMapUnmanaged(Outcome);

pub fn run(a: A, io: Io, o: Options, w: *Io.Writer) !u8 {
    const files = @import("../project/files.zig");
    var ranked: ArrayList(names.Package) = .empty;
    if (!try names.ranked(a, io, o.corpus, if (o.only == null) o.ranks.last else 5000, &ranked)) {
        return error.IncompleteCorpus;
    }
    if (o.only == null and ranked.items.len != o.ranks.last) return error.IncompleteCorpus;
    var all: ArrayList(S) = .empty;
    for (ranked.items, 1..) |p, rank| {
        const name = fs.path.basename(p.root);
        if (if (o.only) |only| !named(only, name) else rank < o.ranks.first) continue;
        try all.append(a, name);
    }
    if (all.items.len == 0) return error.UnknownCrate;
    const home = fs.path.dirname(o.corpus) orelse return error.MissingHome;
    const file = o.output orelse
        try fmt.allocPrint(a, "{s}/ladder-{s}.tests.ledger", .{
            home,
            if (o.only) |only| only else try o.ranks.name(a),
        });
    const since: ?ledger.Table = if (o.since) |from| try ledger.load(a, io, from) else null;
    var skip: std.StringHashMapUnmanaged(u64) = .empty;
    if (since) |*s| skip = try score.choose(a, s, all.items, .initOne(.tests));

    const lease = try work.acquirePool(io, o.jobs);
    defer lease.release();
    const start = now();
    var lib = try library.Library.load(a, heap.smp_allocator, io, .own, lease.pool);
    defer commands.keep(&lib, w);
    const judge: Judge = .{
        .io = io,
        .lib = &lib,
        .pool = lease.pool,
        .jobs = o.jobs,
        .oracles = try .open(io, try join(a, &.{ o.corpus, "oracle" })),
        .w = w,
    };
    var table: ledger.Table = .initFill(.empty);
    const roots = table.getPtr(.corpus);
    // A crate that ends this process leaves what was known before it. `--since` goes on from there.
    const part = try fmt.allocPrint(a, "{s}.part", .{file});
    for (all.items) |name| {
        const dir = try join(a, &.{ o.corpus, "src", name });
        if (skip.contains(name)) {
            try roots.put(a, name, .{ .dir = dir, .age = 1 });
            continue;
        }
        var root: ledger.Root = .{ .dir = dir };
        root.cells.getPtr(.names).measured = true;
        const from = now();
        judge.crate(a, name, &root) catch |err| {
            if (err == error.OutOfMemory) return err;
            try fault(a, &root, .gap, .{ .reason = @errorName(err) });
        };
        root.cells.getPtr(.tests).measured = true;
        root.cells.getPtr(.tests).ns = now() - from;
        try root.rows.settle(a);
        const cell = root.cells.get(.tests);
        try w.print("tests: {s} {d}/{d} {d:.1}s\n", .{ name, cell.done, cell.total, packages.seconds(cell.ns) });
        for (root.rows.bad.items) |row| {
            try w.writeAll("  ");
            try row.print(w);
        }
        try w.flush();
        try roots.put(a, name, root);
        try ledger.save(a, io, part, &table, ledger.own_builds, "");
    }
    if (since) |*s| try score.carry(&table, s, all.items, w);
    try summary(a, &table, w);
    try w.print("{d:.1}s\n", .{packages.seconds(now() - start)});
    const previous: ?ledger.Table = since orelse
        if (try files.hasFile(io, file)) try ledger.load(a, io, file) else null;
    if (try files.hasFile(io, file)) {
        try Io.Dir.cwd().rename(file, Io.Dir.cwd(), try fmt.allocPrint(a, "{s}.before", .{file}), io);
    }
    try ledger.save(a, io, file, &table, ledger.own_builds, "");
    Io.Dir.cwd().deleteFile(io, part) catch |err| if (err != error.FileNotFound) return err;
    if (previous) |*p| _ = try @import("compare.zig").print(a, w, p, &table, o.only != null);
    try w.print("saved {s}\n", .{file});
    for (roots.values()) |*root| for (root.rows.bad.items) |row| if (row.mark == .wrong) return 1;
    return 0;
}

/// Whether `only`, crate names between commas, has the crate of `NAME-VERSION`.
fn named(only: S, name: S) bool {
    var list = mem.splitScalar(u8, only, ',');
    while (list.next()) |n| {
        if (name.len > n.len + 1 and
            mem.startsWith(u8, name, n) and
            name[n.len] == '-' and
            std.ascii.isDigit(name[n.len + 1]))
        {
            return true;
        }
    }
    return false;
}

fn summary(a: A, table: *const ledger.Table, w: *Io.Writer) !void {
    var done: u64 = 0;
    var total: u64 = 0;
    var clean: usize = 0;
    var judged: usize = 0;
    var empty: usize = 0;
    const Cause = struct {
        reason: S,
        mark: ledger.Mark,
        n: usize = 0,
        crates: usize = 0,
        last: S = "",

        fn before(_: void, x: @This(), y: @This()) bool {
            if (x.mark != y.mark) return x.mark == .wrong or (y.mark != .wrong and x.mark == .gap);
            return if (x.crates != y.crates) x.crates > y.crates else mem.lessThan(u8, x.reason, y.reason);
        }
    };
    var causes: std.StringArrayHashMapUnmanaged(Cause) = .empty;
    const roots = table.getPtrConst(.corpus);
    for (roots.keys(), roots.values()) |name, *root| {
        if (root.age != 0) continue;
        const cell = root.cells.get(.tests);
        done += cell.done;
        total += cell.total;
        judged += @intFromBool(cell.total != 0);
        clean += @intFromBool(cell.total != 0 and root.answered(.tests));
        empty += @intFromBool(cell.total == 0 and root.answered(.tests));
        for (root.rows.bad.items) |row| {
            const slot = try causes.getOrPut(a, try fmt.allocPrint(a, "{t} {s}", .{ row.mark, row.reason }));
            if (!slot.found_existing) slot.value_ptr.* = .{ .reason = row.reason, .mark = row.mark };
            const c = slot.value_ptr;
            c.n += 1;
            c.crates += @intFromBool(!mem.eql(u8, c.last, name));
            c.last = name;
        }
    }
    mem.sortUnstable(Cause, causes.values(), {}, Cause.before);
    try w.print(
        "{d} of the {d} tests that rustc's programs pass, pass in ours. All pass in {d} of {d} crates; {d} crates have no test that counts\n",
        .{ done, total, clean, judged, empty },
    );
    for (causes.values()) |c| try w.print("  {d} in {d} crates: {t} {s}\n", .{ c.n, c.crates, c.mark, c.reason });
}

const Why = struct { reason: S, file: S = "", line: u32 = 0, detail: S = "" };

/// Of the whole crate.
fn fault(a: A, root: *ledger.Root, mark: ledger.Mark, c: Why) !void {
    // Rows with one key are one.
    try root.rows.bad.append(a, .{
        .key = hash.Wyhash.hash(0, c.reason),
        .rung = .tests,
        .mark = mark,
        .reason = try a.dupe(u8, c.reason),
        .file = try a.dupe(u8, c.file),
        .line = c.line,
        .detail = try a.dupe(u8, c.detail),
    });
}

const Judge = struct {
    io: Io,
    lib: *library.Library,
    pool: *work.WorkPool,
    jobs: u32,
    oracles: rustc.Oracles,
    w: *Io.Writer,

    fn crate(j: *const Judge, keep: A, name: S, root: *ledger.Root) !void {
        const io = j.io;
        const cwd = Io.Dir.cwd();
        var arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const top = try rustc.scratchDir(a, io);
        defer cwd.deleteTree(io, top) catch |err| std.log.err("remove {s}: {t}", .{ top, err });
        const app = try join(a, &.{ top, "app" });
        try fresh(a, io, root.dir, app);
        var cache = try project.registry(a, io, graph.corpus_date);
        const missing = graph.missingSources(a, &cache, app, .{
            .host = graph.machine,
            .target = graph.machine,
            .testing = true,
        }) catch |err| {
            if (err != error.MissingIndex) return err;
            return fault(keep, root, .blocked, .{ .reason = try fmt.allocPrint(
                a,
                "no index of {s}",
                .{cache.last_missing orelse return err},
            ) });
        };
        for (missing) |source| {
            try fault(keep, root, .blocked, .{ .reason = try fmt.allocPrint(a, "no source of {s}", .{source}) });
        }
        if (missing.len != 0) return;

        var out: Io.Writer.Allocating = .init(a);
        // As after `blaze test`, the next crate has what this one found out. The dependencies go before `a` does.
        defer {
            commands.keep(j.lib, &out.writer);
            j.lib.leave();
        }
        const made = try commands.make(
            a,
            io,
            try commands.userHome(),
            j.lib,
            .{ .dir = app, .tests = true, .stored_macros = true, .until = graph.corpus_date, .each = true },
            j.pool,
            &out.writer,
        );
        // rustc builds all units, so it reads the outputs of all.
        if (made.plan) |plan| {
            for (plan.units, 0..) |u, i| {
                if (plan.missingOutput(i)) {
                    try fault(keep, root, .blocked, .{ .reason = try fmt.allocPrint(
                        a,
                        "no output of the build script of {s}",
                        .{u.package.name},
                    ) });
                }
            }
        }
        if (root.rows.bad.items.len != 0) return;
        if (made.status != 0) try whyNot(a, keep, try mem.replaceOwned(u8, a, out.written(), app, name), root);
        const plan = made.plan orelse return;
        const units = plan.units;
        // Each side starts in a new copy, so ours move out of the first.
        const own = try join(a, &.{ top, "ours" });
        try cwd.createDirPath(io, own);
        for (made.programs) |p| try cwd.rename(p, cwd, try join(a, &.{ own, fs.path.basename(p) }), io);
        const theirs = try packages.link(a, plan, top, app, try @import("../rust/names/cfg.zig").appleSilicon.panic());
        const files = try a.alloc(S, units.len);
        for (units, files) |u, *digest| {
            digest.* = try a.dupe(
                u8,
                &try snapshot(a, io, if (mem.eql(u8, u.package.dir, app)) root.dir else u.package.dir, .package, null),
            );
        }
        const ids = try a.alloc(rustc.Digest, units.len);
        const answers = try a.alloc(?rustc.Result, units.len);
        @memset(answers, null);
        var unknown: ArrayList(usize) = .empty;
        for (units, 0..) |u, i| {
            if (u.harness) {
                const needed = try packages.reach(a, units, &.{i});
                var said: ArrayList(S) = .empty;
                var argvs: ArrayList([]const S) = .empty;
                try said.append(a, "own-tests-v2");
                for (needed, theirs.commands, files) |yes, argv, digest| {
                    if (yes) {
                        try said.append(a, digest);
                        if (argv.len != 0) try argvs.append(a, argv);
                    }
                }
                ids[i] = try rustc.digest(a, top, argvs.items, said.items);
                answers[i] = try j.oracles.load(a, io, ids[i]);
                if (answers[i] == null) try unknown.append(a, i);
            }
        }
        const refused: []const ?S = if (unknown.items.len == 0)
            &.{}
        else
            try j.ask(a, plan, theirs.commands, try packages.reach(a, units, unknown.items), top);
        var inputs = hash.Wyhash.init(0);
        var unbuilt: u64 = 0;
        var aside: u64 = 0;
        var refusals: ArrayList(S) = .empty;
        var absent: ArrayList(S) = .empty;
        for (units, 0..) |u, i| {
            if (u.harness) {
                inputs.update(&ids[i]);
                var env: process.Environ.Map = .init(a);
                for (u.env) |v| try env.put(v.name, v.value);
                const kept = answers[i] orelse blk: {
                    const answer: rustc.Result = if (refused[i]) |text|
                        .{ .term = .{ .exited = 1 }, .stdout = "", .stderr = try a.dupe(u8, text) }
                    else answer: {
                        try fresh(a, io, root.dir, app);
                        break :answer try written(a, try outcomes(a, io, app, theirs.programs[i], &env));
                    };
                    try j.oracles.keep(a, io, ids[i], answer);
                    break :blk answer;
                };
                if (!kept.term.success()) {
                    const end = mem.indexOf(u8, kept.stderr, "error") orelse 0;
                    try refusals.append(a, u.target.path);
                    try fault(keep, root, .blocked, .{
                        .reason = "rustc does not build these tests",
                        .detail = try oneLine(a, kept.stderr[end..]),
                    });
                    continue;
                }
                const expected = try read(a, kept.stdout);
                const program = try join(a, &.{ own, try commands.testsOf(a, u.target) });
                const ours: ?Outcomes = if (cwd.access(io, program, .{})) |_| ours: {
                    try fresh(a, io, root.dir, app);
                    break :ours try outcomes(a, io, app, program, &env);
                } else |err| if (err == error.FileNotFound) null else return err;
                const before = unbuilt;
                try compare(keep, root, try fmt.allocPrint(a, "{s}{s}", .{ switch (u.target.kind) {
                    .bin => "bin ",
                    .@"test" => "test ",
                    .lib, .proc_macro, .build => "",
                }, u.crate_name }), &expected, if (ours) |*x| x else null, &unbuilt, &aside);
                if (unbuilt != before) try absent.append(a, u.target.path);
            }
        }
        for (try commands.ownHarnesses(a, units, app)) |target| {
            try j.w.print("{s}: {s} has its own test harness, and is not run\n", .{ name, target });
        }
        if (aside != 0) {
            try j.w.print("{s}: {d} tests end rustc's program by a crash or a limit, and are not compared\n", .{
                name,
                aside,
            });
        }
        root.inputs = inputs.final() | 1;
        for (refusals.items) |path| without(root, path, unbuilt == 0);
        if (unbuilt == 0) return;
        const text = try fmt.allocPrint(keep, "{d} tests are not built", .{unbuilt});
        var caused = false;
        for (root.rows.bad.items) |*row| {
            if (row.path.len == 0 and row.mark != .blocked) {
                row.detail = text;
                caused = true;
            }
        }
        if (caused) return;
        try fault(keep, root, .gap, .{ .reason = "not built, and no cause is named", .detail = text });
        try j.w.print("{s}: no tests from {s}. All that the build said:\n{s}\n", .{
            name,          try mem.join(a, ", ", absent.items),
            out.written(),
        });
    }

    /// Builds what is `needed` with rustc. By unit: what rustc says against it or what it is built from.
    fn ask(
        j: *const Judge,
        a: A,
        plan: @import("../rust/session.zig").Plan,
        argvs: []const []const S,
        needed: []const bool,
        top: S,
    ) ![]const ?S {
        const io = j.io;
        try Io.Dir.cwd().createDirPath(io, try join(a, &.{ top, "rustc" }));
        var build: Build = .{
            .io = io,
            .oracle = try .of(a, io, top, plan),
            .units = plan.units,
            .argvs = argvs,
            .state = try a.alloc(Build.Step, argvs.len),
            .said = try a.alloc(?S, argvs.len),
            .a = a,
        };
        @memset(build.said, null);
        for (build.state, needed, argvs) |*to, yes, argv| to.* = if (yes and argv.len != 0) .waits else .done;
        const threads = try a.alloc(std.Thread, @max(j.jobs, 1) - 1);
        var started: usize = 0;
        defer for (threads[0..started]) |t| t.join();
        for (threads) |*t| {
            t.* = try std.Thread.spawn(.{}, Build.work, .{&build});
            started += 1;
        }
        build.work();
        for (threads[0..started]) |t| t.join();
        started = 0;
        if (build.err) |err| return err;
        return build.said;
    }
};

/// rustc on the units of a plan, each after what it is built from.
const Build = struct {
    const Step = enum { waits, runs, done };
    io: Io,
    oracle: rustc.Confined,
    units: []const @import("../rust/package/units.zig").Unit,
    argvs: []const []const S,
    /// `lock` guards all below.
    lock: Io.Mutex = .init,
    changed: Io.Condition = .init,
    state: []Step,
    said: []?S,
    a: A,
    err: ?anyerror = null,

    fn work(b: *Build) void {
        b.lock.lockUncancelable(b.io);
        defer b.lock.unlock(b.io);
        while (b.err == null) {
            const i = switch (b.next()) {
                .unit => |i| i,
                .none => return,
                .later => {
                    b.changed.waitUncancelable(b.io, &b.lock);
                    continue;
                },
            };
            b.state[i] = .runs;
            b.lock.unlock(b.io);
            var arena = heap.ArenaAllocator.init(heap.smp_allocator);
            defer arena.deinit();
            const said = b.oracle.refusal(arena.allocator(), b.io, b.argvs[i]);
            b.lock.lockUncancelable(b.io);
            b.state[i] = .done;
            b.changed.broadcast(b.io);
            const text = said catch |err| {
                b.err = err;
                return;
            } orelse continue;
            b.said[i] = b.a.dupe(u8, text) catch |err| {
                b.err = err;
                return;
            };
        }
    }

    fn next(b: *Build) union(enum) { unit: usize, later, none } {
        var open = false;
        // A unit is after what it is built from, so one pass passes a refusal on.
        for (b.state, b.units, 0..) |*state, u, i| {
            if (state.* == .waits) {
                const ready = for (u.dependencies) |dep| {
                    if (b.state[dep.unit] != .done) break false;
                } else true;
                open = true;
                if (!ready) continue;
                const refused = for (u.dependencies) |dep| {
                    if (b.said[dep.unit]) |text| break text;
                } else null;
                if (refused == null) return .{ .unit = i };
                b.said[i] = refused;
                state.* = .done;
            }
        }
        return if (open and for (b.state) |state| {
            if (state != .done) break true;
        } else false) .later else .none;
    }
};

/// A copy that shares the corpus's blocks. The lock file of the author names versions that nobody fetched.
fn fresh(a: A, io: Io, from: S, to: S) !void {
    const cwd = Io.Dir.cwd();
    try cwd.deleteTree(io, to);
    const copied = try process.run(a, io, .{ .argv = &.{ "/bin/cp", "-cR", from, to } });
    if (!copied.term.success()) return error.PackageNotCopied;
    cwd.deleteFile(io, try join(a, &.{ to, "Cargo.lock" })) catch |err| if (err != error.FileNotFound) return err;
}

/// Why nothing was built, from what `blaze test` prints: an error of ours, or something not supported by name.
fn whyNot(a: A, keep: A, text: S, root: *ledger.Root) !void {
    const before = root.rows.bad.items.len;
    var lines = mem.splitScalar(u8, text, '\n');
    var listed = false;
    while (lines.next()) |line| {
        const reason: S, const mark: ledger.Mark = if (mem.startsWith(u8, line, "error: could not compile"))
            continue
        else if (mem.startsWith(u8, line, "error"))
            .{ line, .wrong }
        else if (mem.startsWith(u8, line, "not checked: "))
            .{ line["not checked: ".len..], .gap }
        else if (mem.startsWith(u8, line, "not built: ")) blk: {
            listed = mem.indexOf(u8, line, "` cannot be built yet. ") != null;
            if (listed) continue;
            const rest = line["not built: ".len..];
            break :blk .{ rest[if (mem.indexOf(u8, rest, ": ")) |i| i + 2 else 0..], .gap };
        } else if (listed and line.len != 0 and std.ascii.isDigit(line[0]))
            .{ line[(mem.indexOfScalar(u8, line, ' ') orelse continue) + 1 ..], .gap }
        else
            continue;
        var c: Why = .{ .reason = reason };
        // The place is on the next line, after an arrow or two spaces.
        var next = lines;
        const at = mem.trimStart(u8, next.next() orelse "", " ");
        const mention = if (mem.startsWith(u8, at, "--> "))
            at[4..]
        else if (listed)
            at[if (mem.indexOf(u8, at, "  ")) |i| i + 2 else at.len..]
        else
            "";
        var parts = mem.splitScalar(u8, mention, ':');
        const file = parts.first();
        if (parts.next()) |number| {
            c.file = file;
            c.line = fmt.parseInt(u32, number, 10) catch 0;
        }
        try fault(keep, root, mark, c);
    }
    if (root.rows.bad.items.len == before) {
        try fault(keep, root, .gap, .{ .reason = "not built, and no cause is named", .detail = try oneLine(a, text) });
    }
}

/// Forgets what we say against the file of a target that rustc refuses too: one that names a crate which only the
/// author's checkout has, say. `whole`: rustc builds nothing that we do not, so what we say against a module beside
/// the file is about the refused target as well.
fn without(root: *ledger.Root, path: S, whole: bool) void {
    const dir = if (mem.startsWith(u8, path, "tests/"))
        path
    else
        path[0..if (mem.lastIndexOfScalar(u8, path, '/')) |i| i + 1 else path.len];
    var kept: usize = 0;
    for (root.rows.bad.items) |row| {
        if (row.path.len == 0 and
            row.mark != .blocked and
            (mem.eql(u8, row.file, path) or (whole and mem.startsWith(u8, row.file, dir))))
        {
            continue;
        }
        root.rows.bad.items[kept] = row;
        kept += 1;
    }
    root.rows.bad.shrinkRetainingCapacity(kept);
}

fn compare(
    keep: A,
    root: *ledger.Root,
    crate: S,
    expected: *const Outcomes,
    ours: ?*const Outcomes,
    unbuilt: *u64,
    aside: *u64,
) !void {
    const cell = root.cells.getPtr(.tests);
    for (expected.keys(), expected.values()) |name, theirs| {
        const counts = theirs.state == .ok;
        cell.total += @intFromBool(counts);
        const all = ours orelse {
            unbuilt.* += @intFromBool(counts);
            continue;
        };
        const own: Outcome = all.get(name) orelse .{ .state = .unasked, .detail = "our program does not have it" };
        const key = hash.Wyhash.hash(hash.Wyhash.hash(0, crate), name);
        if (own.state == theirs.state) {
            if (!counts) continue;
            cell.done += 1;
            try root.rows.ok.getPtr(.tests).append(keep, key);
            continue;
        }
        // What ends rustc's program too says nothing about ours. A test that fails there has to fail here.
        if (!counts and theirs.state != .failed and theirs.state != .ignored) {
            aside.* += 1;
            continue;
        }
        try root.rows.bad.append(keep, .{
            .key = key,
            .rung = .tests,
            .mark = .wrong,
            .path = try fmt.allocPrint(keep, "{s}::{s}", .{ crate, name }),
            .reason = try fmt.allocPrint(keep, "{s}, but {s} with rustc", .{ verb(own.state), verb(theirs.state) }),
            .detail = try keep.dupe(u8, if (own.detail.len != 0) own.detail else theirs.detail),
        });
    }
    if (ours) |all| {
        for (all.keys()) |name| {
            if (!expected.contains(name)) {
                try fault(keep, root, .wrong, .{
                    .reason = "a test that rustc's program does not have",
                    .detail = name,
                });
            }
        }
    }
}

fn verb(s: State) S {
    return switch (s) {
        .ok => "passes",
        .failed => "fails",
        .ignored => "is ignored",
        .crashed => "crashes",
        .slow => "does not end in time",
        .loud => "prints too much",
        .unasked => "does not run",
    };
}

/// Runs every test. One that ends the process, by a crash or by a limit, is found, and those after it still run.
fn outcomes(a: A, io: Io, app: S, program: S, env: *process.Environ.Map) !Outcomes {
    // Our choice: a crate with more crashes than this has one cause.
    const most = 60;
    var out: Outcomes = .empty;
    const scratch = try join(a, &.{ app, "target", "tmp" });
    try Io.Dir.cwd().createDirPath(io, scratch);
    try env.put("TMPDIR", scratch);
    const listed = try confined.capture(a, io, app, program, &.{ "--list", "--format=terse" }, true, env);
    if (listed.end != .term or !listed.end.term.success()) {
        try out.put(a, "--list", .{ .state = .crashed, .detail = try ending(a, listed) });
        return out;
    }
    var rest: ArrayList(S) = .empty;
    var lines = mem.splitScalar(u8, listed.stdout, '\n');
    while (lines.next()) |line| {
        for ([_]S{ ": test", ": benchmark" }) |end| {
            if (mem.endsWith(u8, line, end)) try rest.append(a, line[0 .. line.len - end.len]);
        }
    }
    var runs: usize = 0;
    while (rest.items.len != 0) : (runs += 1) {
        if (runs == most) {
            for (rest.items) |name| {
                try out.put(a, name, .{ .state = .unasked, .detail = "too many before it ended the process" });
            }
            break;
        }
        const args = [_]S{ "-Zunstable-options", "--format=json", "--test-threads=1", "--exact" };
        const said = try confined.capture(
            a,
            io,
            app,
            program,
            if (runs == 0) args[0..3] else try mem.concat(a, S, &.{ &args, rest.items }),
            true,
            env,
        );
        const before = out.count();
        const open = try events(a, said.stdout, &out);
        const state: State = switch (said.end) {
            .term => .crashed,
            // Those before it have used a part of the limit, so it gets a run of its own.
            .limit => |limit| if (out.count() != before) .unasked else switch (limit) {
                .slow => .slow,
                .loud => .loud,
            },
        };
        const why: Outcome = .{ .state = state, .detail = try ending(a, said) };
        if (state != .unasked) if (open) |name| try out.put(a, name, why);
        var left: ArrayList(S) = .empty;
        for (rest.items) |name| if (!out.contains(name)) try left.append(a, name);
        // Without progress the same would happen again.
        if (left.items.len == rest.items.len) {
            for (left.items) |name| try out.put(a, name, why);
            break;
        }
        rest = left;
    }
    return out;
}

fn ending(a: A, said: confined.Said) !S {
    return switch (said.end) {
        .term => |term| fmt.allocPrint(a, "{f}: {s}", .{ term, try oneLine(a, said.stderr) }),
        .limit => |limit| fmt.allocPrint(a, "ended as too {t}", .{limit}),
    };
}

/// Puts what the harness says of each test into `out`, and gives the one that began and did not end.
fn events(a: A, text: S, out: *Outcomes) !?S {
    const Event = struct { type: S, event: S = "", name: S = "", stdout: S = "", message: S = "" };
    var open: ?S = null;
    var lines = mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        // A test can write to the stream itself, and leave its line open.
        const at = mem.lastIndexOf(u8, line, "{ \"type\": \"test\"") orelse continue;
        const e = std.json.parseFromSliceLeaky(Event, a, line[at..], .{
            .ignore_unknown_fields = true,
        }) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            // Cut off by the end of the process.
            else => continue,
        };
        if (mem.eql(u8, e.event, "started")) {
            open = e.name;
            continue;
        }
        const state = std.meta.stringToEnum(State, e.event) orelse continue;
        if (open) |name| {
            if (mem.eql(u8, name, e.name)) {
                open = null;
            }
        }
        try out.put(a, e.name, .{
            .state = state,
            .detail = if (state == .failed)
                try oneLine(a, if (e.message.len != 0) e.message else fromPanic(e.stdout))
            else
                "",
        });
    }
    return open;
}

/// What a test wrote before it panicked says less than the panic.
fn fromPanic(text: S) S {
    const at = mem.lastIndexOf(u8, text, " panicked at ") orelse return text;
    return text[if (mem.lastIndexOfScalar(u8, text[0..at], '\n')) |n| n + 1 else 0..];
}

fn oneLine(a: A, text: S) !S {
    const line = try a.dupe(u8, mem.trim(u8, text, " \r\n\t"));
    for (line) |*c| {
        if (c.* < 32 or c.* == 127) {
            c.* = ' ';
        }
    }
    var end = @min(line.len, 300);
    while (end != line.len and end != 0 and line[end] & 0xc0 == 0x80) end -= 1;
    return line[0..end];
}

/// A line for each test: its state, its name and the detail.
fn written(a: A, all: Outcomes) !process.RunResult {
    var text: ArrayList(u8) = .empty;
    for (all.keys(), all.values()) |name, o| try text.print(a, "{t}\t{s}\t{s}\n", .{ o.state, name, o.detail });
    return .{ .term = .{ .exited = 0 }, .stdout = text.items, .stderr = "" };
}

fn read(a: A, text: S) !Outcomes {
    var out: Outcomes = .empty;
    var lines = mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |line| {
        var parts = mem.splitScalar(u8, line, '\t');
        const state = std.meta.stringToEnum(State, parts.first()) orelse return error.CorruptOracle;
        const name = parts.next() orelse return error.CorruptOracle;
        try out.put(a, name, .{ .state = state, .detail = parts.rest() });
    }
    return out;
}

test "ladder.tests a test that never ended is the culprit, and what is kept reads back" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: Outcomes = .empty;
    const text =
        \\{ "type": "suite", "event": "started", "test_count": 4 }
        \\{ "type": "test", "event": "started", "name": "a" }
        \\{ "type": "test", "name": "a", "event": "ok" }
        \\{ "type": "test", "event": "started", "name": "m::b" }
        \\said by the test{ "type": "test", "name": "m::b", "event": "failed", "stdout": "\nat x\t1\n" }
        \\{ "type": "test", "name": "c", "event": "ignored", "message": "slow" }
        \\{ "type": "test", "event": "started", "name": "d" }
        \\{ "type": "te
    ;
    try t.expectEqualStrings("d", (try events(a, text, &out)).?);
    const back = try read(a, (try written(a, out)).stdout);
    try t.expectEqual(3, back.count());
    try t.expectEqual(State.ok, back.get("a").?.state);
    try t.expectEqualStrings("at x 1", back.get("m::b").?.detail);
    try t.expectEqual(State.ignored, back.get("c").?.state);

    var root: ledger.Root = .{ .dir = "/x" };
    var ours: Outcomes = .empty;
    try ours.put(a, "a", .{ .state = .crashed, .detail = "signal" });
    try ours.put(a, "m::b", .{ .state = .ok });
    try ours.put(a, "c", .{ .state = .ignored });
    var unbuilt: u64 = 0;
    var aside: u64 = 0;
    try compare(a, &root, "x", &back, &ours, &unbuilt, &aside);
    try compare(a, &root, "y", &back, null, &unbuilt, &aside);
    try t.expectEqual(1, unbuilt);
    try t.expectEqual(2, root.cells.get(.tests).total);
    try t.expectEqual(0, root.cells.get(.tests).done);
    try t.expectEqual(2, root.rows.bad.items.len);
    try t.expectEqualStrings("crashes, but passes with rustc", root.rows.bad.items[0].reason);
    try t.expectEqualStrings("passes, but fails with rustc", root.rows.bad.items[1].reason);
}

test "ladder.tests every named cause of a failed build is a row" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var root: ledger.Root = .{ .dir = "/x" };
    try whyNot(a, a,
        \\error[E0308]: this has type `u8`
        \\  --> src/lib.rs:7:22
        \\error: could not compile `x` due to 1 error
        \\not checked: GapX
        \\ --> src/a.rs:3:1
        \\not built: `x` cannot be built yet. Of the functions found so far, 1 compile and these 2 do not
        \\2 GapAsm
        \\    x::f  library/core/src/lib.rs:9
        \\        as x::f<u8>
        \\            called by main  src/lib.rs:8
        \\not built: `x`: `y` links z, which is not on this machine
        \\
    , &root);
    const want = [_]struct { S, S, u32, ledger.Mark }{
        .{ "error[E0308]: this has type `u8`", "src/lib.rs", 7, .wrong },
        .{ "GapX", "src/a.rs", 3, .gap },
        .{ "GapAsm", "library/core/src/lib.rs", 9, .gap },
        .{ "`y` links z, which is not on this machine", "", 0, .gap },
    };
    try t.expectEqual(want.len, root.rows.bad.items.len);
    for (want, root.rows.bad.items) |x, row| {
        try t.expectEqualStrings(x[0], row.reason);
        try t.expectEqualStrings(x[1], row.file);
        try t.expectEqual(x[2], row.line);
        try t.expectEqual(x[3], row.mark);
    }
    without(&root, "src/a.rs", false);
    try t.expectEqual(want.len - 1, root.rows.bad.items.len);
    try t.expectEqualStrings("GapAsm", root.rows.bad.items[1].reason);
    try fault(a, &root, .wrong, .{ .reason = "x", .file = "src/b.rs" });
    without(&root, "src/lib.rs", true);
    try t.expectEqual(want.len - 2, root.rows.bad.items.len);
    try t.expect(named("a,strsim", "strsim-0.11.1") and
        !named("str", "strsim-0.11.1") and
        !named("windows", "windows-sys-0.1.0"));
}
