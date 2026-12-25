//! zig build ladder -- <top or top/src> --rung=graph [--oracle] [--unlocked]
//! zig build ladder -- [dir] --fetch resumes the pinned population (default ~/.blaze/corpus).
//! TSV order defines the population. Missing sources stay in the denominator.
const std = @import("std");
const p = @import("../rust/package/mod.zig");
const pool = @import("../fast/work_pool.zig");
const now = @import("../accel/platform.zig").now;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const Arena = std.heap.ArenaAllocator;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const threads = 6;

const Lane = struct {
    scratch: Arena = .init(heap.smp_allocator),
    keep: Arena = .init(heap.smp_allocator),
    cache: p.Cache,

    fn reset(self: *Lane) A {
        _ = self.scratch.reset(.retain_capacity);
        return self.scratch.allocator();
    }
};

const Case = struct { dir: S, bytes: u64, fault: ?anyerror = null };
const Result = struct {
    missing: ?S = null,
    fault: ?anyerror = null,
    packages: usize = 0,
    ns: u64 = 0,
    lane: usize = 0,
};
const Batch = struct {
    lanes: []Lane,
    opts: p.Options,
    cases: []Case,
    results: []Result,
    graphs: []?p.Graph,

    fn read(self: *const Batch, i: usize, worker: *pool.WorkerCtx) void {
        const case = &self.cases[i];
        if (case.fault != null) return;
        _ = self.lanes[worker.worker_id].cache.readPublished(case.dir) catch |err| {
            case.fault = err;
            return;
        };
    }

    fn work(self: *const Batch, i: usize, worker: *pool.WorkerCtx) void {
        const lane = &self.lanes[worker.worker_id];
        const a = lane.reset();
        const case = self.cases[i];
        if (case.fault) |err| {
            self.results[i] = .{ .fault = err };
            return;
        }
        const start = now();
        const owner = if (self.graphs[i] != null) self.results[i].lane else worker.worker_id;
        const g = self.graphs[i] orelse p.snapshot(a, &lane.cache, case.dir, self.opts) catch |err| {
            self.results[i] = .{
                .fault = err,
                .ns = now() - start,
                .lane = worker.worker_id,
                .missing = lane.cache.last_missing,
            };
            return;
        };
        self.graphs[i] = g;
        const units = g.emit(a) catch |err| {
            self.results[i] = .{
                .fault = err,
                .ns = now() - start,
                .lane = worker.worker_id,
                .missing = lane.cache.last_missing,
            };
            return;
        };
        const elapsed = now() - start;
        const count = packageCount(a, units) catch |err| {
            self.results[i] = .{ .fault = err, .ns = elapsed };
            return;
        };
        self.results[i] = .{ .packages = count, .ns = elapsed, .lane = owner };
    }
};

fn packageCount(a: A, units: []const p.Unit) !usize {
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    for (units) |unit| {
        const pkg = unit.package;
        try seen.put(a, pkg.dir, {});
    }
    return seen.count();
}

fn list(a: A, io: Io, base: S, src: S) ![]Case {
    const path = try fs.path.join(a, &.{ base, "top5000.tsv" });
    const bytes = try Io.Dir.cwd().readFileAlloc(io, path, a, .limited(4 << 20));
    var lines = mem.tokenizeScalar(u8, bytes, '\n');
    var cases: std.ArrayList(Case) = .empty;
    while (lines.next()) |line| {
        var fields = mem.splitScalar(u8, mem.trimEnd(u8, line, "\r"), '\t');
        const name = fields.next() orelse return error.BadCorpusRow;
        _ = fields.next() orelse return error.BadCorpusRow;
        _ = fields.next() orelse return error.BadCorpusRow;
        const version = fields.next() orelse return error.BadCorpusRow;
        if (fields.next() != null or name.len == 0 or version.len == 0 or mem.indexOfAny(u8, line, "/\\") != null) {
            return error.BadCorpusRow;
        }
        const dir = try fs.path.join(a, &.{ src, try std.fmt.allocPrint(a, "{s}-{s}", .{ name, version }) });
        const manifest = try fs.path.join(a, &.{ dir, "Cargo.toml" });
        const stat = Io.Dir.cwd().statFile(io, manifest, .{}) catch |err| {
            try cases.append(a, .{ .dir = dir, .bytes = 0, .fault = err });
            continue;
        };
        try cases.append(a, .{ .dir = dir, .bytes = stat.size });
    }
    if (cases.items.len == 0) return error.EmptyCorpus;
    return cases.items;
}

const Cluster = struct {
    kind: S,
    example: S,
    count: usize = 0,

    fn before(_: void, x: Cluster, y: Cluster) bool {
        return if (x.count == y.count) mem.lessThan(u8, x.kind, y.kind) else x.count > y.count;
    }
};
const Faults = struct {
    map: std.StringArrayHashMapUnmanaged(Cluster) = .empty,

    fn record(self: *Faults, a: A, dir: S, err: anyerror) !void {
        const key = @errorName(err);
        const item = try self.map.getOrPut(a, key);
        if (!item.found_existing) item.value_ptr.* = .{ .kind = key, .example = fs.path.basename(dir) };
        item.value_ptr.count += 1;
    }

    fn report(self: *Faults, top: usize, w: *Io.Writer) !void {
        const clusters = self.map.values();
        mem.sortUnstable(Cluster, clusters, {}, Cluster.before);
        for (clusters[0..@min(top, clusters.len)]) |c| {
            try w.print("{d} {s} e.g. {s}\n", .{ c.count, c.kind, c.example });
        }
    }
};

fn oracleSample(a: A, lane: *Lane, cases: []const Case, top: usize, w: *Io.Writer) !u8 {
    var score: p.Comparison = .{};
    var attempts: usize = 0;
    var compared: usize = 0;
    var agreed: usize = 0;
    var total: usize = 0;
    var matched: usize = 0;
    var faults: Faults = .{};
    for (cases) |case| {
        attempts += 1;
        if (case.fault) |err| {
            try faults.record(a, case.dir, err);
            continue;
        }
        const comparison = p.compare(lane.reset(), &lane.cache, case.dir) catch |err| {
            try faults.record(a, case.dir, err);
            continue;
        };
        if (comparison.total == 0) {
            try faults.record(a, case.dir, error.NoRegistrySelections);
            continue;
        }
        score.add(comparison);
        matched += comparison.matched;
        total += comparison.total;
        compared += 1;
        if (comparison.matched == comparison.total) agreed += 1;
        if (compared == 1000) break;
    }
    try w.print(
        "graph oracle: {d}/{d} selected registry versions in published locks, all selections matched for {d}/{d} roots ({d} attempted)\n",
        .{ matched, total, agreed, compared, attempts },
    );
    try faults.report(top, w);
    try score.report(w);
    return @intFromBool(compared < 1000 or score.unexplained() != 0);
}

fn ms(ns: u64) f64 {
    return @as(f64, @floatFromInt(ns)) / 1e6;
}

pub fn run(a: A, io: Io, root: S, top: usize, oracle: bool, unlocked: bool, w: *Io.Writer) !u8 {
    const canonical = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
    const base = if (mem.eql(u8, fs.path.basename(canonical), "src"))
        fs.path.dirname(canonical) orelse return error.MissingCorpus
    else
        canonical;
    const src = try fs.path.join(a, &.{ base, "src" });
    const index = try fs.path.join(a, &.{ base, "index" });
    const cases = try list(a, io, base, src);
    var lanes: [threads]Lane = undefined;
    for (&lanes) |*lane| {
        lane.* = .{ .cache = .{
            .until = p.corpus_date,
            .a = lane.keep.allocator(),
            .io = io,
            .index_dir = index,
            .src_dir = src,
        } };
    }
    defer for (&lanes) |*lane| {
        lane.scratch.deinit();
        lane.keep.deinit();
    };
    if (oracle) return oracleSample(a, &lanes[0], cases, top, w);
    const workers = try pool.WorkPool.init(a, io, threads);
    defer workers.deinit();
    const results = try a.alloc(Result, cases.len);
    const graphs = try a.alloc(?p.Graph, cases.len);
    @memset(graphs, null);
    const batch: Batch = .{
        .graphs = graphs,
        .opts = .{ .use_lock = !unlocked, .host = p.machine, .target = p.machine },
        .lanes = &lanes,
        .cases = cases,
        .results = results,
    };
    if (unlocked) try w.writeAll("Ignoring root lockfiles\n");
    const start = now();
    workers.parallelFor(cases.len, &batch, Batch.read);
    const loaded = now();
    workers.parallelFor(cases.len, &batch, Batch.work);
    const warm = now();
    workers.parallelFor(cases.len, &batch, Batch.work);
    const end = now();
    var bytes: u64 = 0;
    var passed: usize = 0;
    var largest: usize = 0;
    var missing: Faults = .{};
    var faults: Faults = .{};
    for (cases, results, 0..) |case, result, i| {
        bytes += case.bytes;
        if (result.fault) |err| {
            if (err == error.MissingIndex) {
                const kind = try std.fmt.allocPrint(a, "MissingIndex {s}", .{result.missing orelse "?"});
                const item = try faults.map.getOrPut(a, kind);
                if (!item.found_existing) item.value_ptr.* = .{ .kind = kind, .example = fs.path.basename(case.dir) };
                item.value_ptr.count += 1;
                continue;
            }
            try faults.record(a, case.dir, err);
            if (err == error.MissingRegistrySource) {
                for (try p.missingSources(a, &lanes[result.lane].cache, case.dir, batch.opts)) |key| {
                    const item = try missing.map.getOrPut(a, key);
                    if (!item.found_existing) {
                        item.value_ptr.* = .{ .kind = key, .example = fs.path.basename(case.dir) };
                    }
                    item.value_ptr.count += 1;
                }
            }
            continue;
        }
        passed += 1;
        if (result.packages > results[largest].packages) largest = i;
    }
    try w.print("graph aarch64-apple-darwin: {d}/{d} planned\n", .{ passed, cases.len });
    const rate = @as(f64, @floatFromInt(bytes)) * 1000 / @as(f64, @floatFromInt(@max(loaded - start, 1) * threads));
    try w.print("root manifests {d:.2} ms, {d:.2} MB/s per core\n", .{ ms(loaded - start), rate });
    try w.print("{d} threads, empty caches {d:.2} ms, warm (resolved graphs) {d:.2} ms\n", .{
        threads,
        ms(warm - start),
        ms(end - warm),
    });
    if (passed > 0) {
        const lane = &lanes[results[largest].lane];
        const dir = cases[largest].dir;
        const tmp = lane.reset();
        const begin = now();
        const units = try p.plan(tmp, &lane.cache, dir, batch.opts);
        const duration = now() - begin;
        if (try packageCount(tmp, units) != results[largest].packages) return error.UnstablePlan;
        try w.print(
            "largest {s}: {d} packages, {d} units, warm resolution + units {d:.3} ms, units from snapshot {d:.3} ms\n",
            .{ fs.path.basename(dir), results[largest].packages, units.len, ms(duration), ms(results[largest].ns) },
        );
    }
    try faults.report(top, w);
    if (missing.map.count() != 0) {
        try w.print("{d} missing registry sources\n", .{missing.map.count()});
        try missing.report(top, w);
    }
    return @intFromBool(passed != cases.len);
}

test "rust.package graph ladder counts missing roots and repeats a warm plan" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "top5000.tsv", .data = "first\t1\t1\t1.2.3\nsecond\t1\t1\t1.2.3\n" });
    try tmp.dir.createDirPath(t.io, "src/first-1.2.3/src");
    try tmp.dir.createDirPath(t.io, "index");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "src/first-1.2.3/Cargo.toml",
        .data = "[package]\nname='first'\nversion='1.2.3'\n[workspace]\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/first-1.2.3/src/lib.rs", .data = "" });
    var arena = Arena.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out = Io.Writer.Allocating.init(a);
    const root = try tmp.dir.realPathFileAlloc(t.io, "src", a);
    try t.expectEqual(1, try run(a, t.io, root, 10, false, false, &out.writer));
    for ([_]S{ "1/2 planned", "largest first-1.2.3: 1 packages", "e.g. second-1.2.3" }) |part|
        try t.expect(mem.indexOf(u8, out.written(), part) != null);
}

pub fn complete(a: A, io: Io, base: S, w: *Io.Writer) !void {
    for ([_]S{ "crates", "src", "index" }) |sub| {
        try Io.Dir.cwd().createDirPath(io, try fs.path.join(a, &.{ base, sub }));
    }
    const guard = try Io.Dir.cwd().createFile(io, try fs.path.join(a, &.{ base, "fetch.lock" }), .{
        .truncate = false,
        .lock = .exclusive,
    });
    defer guard.close(io);
    try @import("../rust/package/fetch.zig").ensurePopulation(a, io, base);
    const src = try fs.path.join(a, &.{ base, "src" });
    const index = try fs.path.join(a, &.{ base, "index" });
    const cases = try list(a, io, base, src);
    try fill(io, base, src, index, cases, w);
}

const Set = std.StringArrayHashMapUnmanaged(void);

fn fill(io: Io, base: S, src: S, index: S, cases: []const Case, w: *Io.Writer) !void {
    const alloc = heap.smp_allocator;
    var keep = Arena.init(alloc);
    defer keep.deinit();
    var cache: p.Cache = .{
        .until = p.corpus_date,
        .io = io,
        .a = keep.allocator(),
        .src_dir = src,
        .index_dir = index,
    };
    var scratch = Arena.init(alloc);
    defer scratch.deinit();
    var pending: std.ArrayList(struct { dir: S, opts: p.Options }) = .empty;
    var roots = true;
    var planned = false;
    while (!planned or pending.items.len != 0) {
        var wave = Arena.init(alloc);
        defer wave.deinit();
        const a = wave.allocator();
        var keys: Set = .empty;
        var names: Set = .empty;
        if (roots) {
            for (cases) |case| {
                const key = fs.path.basename(case.dir);
                const name = try @import("../rust/package/corpus.zig").registryName(key);
                _ = cache.records(name) catch |err| switch (err) {
                    error.MissingIndex => try names.put(a, name, {}),
                    else => return err,
                };
                if (case.fault) |err| {
                    if (err != error.FileNotFound) return err;
                    try keys.put(a, key, {});
                }
            }
            roots = false;
        } else {
            // A score plans a crate again as docs.rs builds it when it does not build with its defaults.
            if (!planned) {
                for (cases) |case| {
                    _ = scratch.reset(.retain_capacity);
                    const file = try fs.path.join(scratch.allocator(), &.{ case.dir, "Cargo.toml" });
                    const manifest = try Io.Dir.cwd().readFileAlloc(io, file, cache.a, .limited(16 << 20));
                    // A score does not use the lock file, and the rungs that run alone do.
                    for ([_]bool{ true, false }) |use_lock| {
                        const opts: p.Options = .{ .use_lock = use_lock, .host = p.machine, .target = p.machine };
                        try pending.append(cache.a, .{ .dir = case.dir, .opts = opts });
                        if (try docsOptions(cache.a, manifest, try cache.readPublished(case.dir), opts)) |docs| {
                            try pending.append(cache.a, .{ .dir = case.dir, .opts = docs });
                        }
                    }
                }
            }
            planned = true;
            var i: usize = 0;
            while (i < pending.items.len) {
                const dir = pending.items[i].dir;
                _ = scratch.reset(.retain_capacity);
                const missing = p.missingSources(
                    scratch.allocator(),
                    &cache,
                    dir,
                    pending.items[i].opts,
                ) catch |err| switch (err) {
                    error.MissingIndex => {
                        try names.put(a, cache.last_missing orelse return error.MissingIndex, {});
                        i += 1;
                        continue;
                    },
                    error.OutOfMemory => return err,
                    // The rungs name what has no plan. The others still need their sources.
                    else => {
                        try w.print("no plan {s}: {t}\n", .{ fs.path.basename(dir), err });
                        _ = pending.swapRemove(i);
                        continue;
                    },
                };
                if (missing.len == 0) {
                    _ = pending.swapRemove(i);
                    continue;
                }
                for (missing) |key| {
                    if (!keys.contains(key)) {
                        try keys.put(a, try a.dupe(u8, key), {});
                    }
                }
                i += 1;
            }
        }
        if (names.count() != 0 or keys.count() != 0) {
            try w.print("fetch {d} index records, {d} sources\n", .{ names.count(), keys.count() });
            try w.flush();
            try p.fetch(alloc, io, index, names.keys());
            try @import("../rust/package/corpus.zig").install(a, io, base, src, &cache, keys.keys(), w);
            cache.missing.clearRetainingCapacity();
        }
    }
}

const toml = @import("../rust/package/toml.zig");
const Package = @import("../rust/package/model.zig").Package;

fn docsFlag(t: toml.Table, key: S) !bool {
    const f = t.field(key) orelse return false;
    if (!f.quoted and f.array == null) {
        if (mem.eql(u8, f.value, "true")) return true;
        if (mem.eql(u8, f.value, "false")) return false;
    }
    return error.InvalidDocsFeatureFlag;
}

/// Called only after names reaches a compile error in the default root.
/// Replan the dependency graph so optional dependencies and forwarded
/// requests agree with the new root configuration.
pub fn docsOptions(a: A, manifest: S, pkg: Package, base: p.Options) !?p.Options {
    const table = try @import("system.zig").docs(a, manifest) orelse return null;
    var opts = base;
    opts.default_features = !try docsFlag(table, "no-default-features");
    if (try docsFlag(table, "all-features")) {
        opts.features = try @import("../rust/package/features.zig").every(a, pkg);
    } else if (table.field("features")) |f| {
        opts.features = f.array orelse return error.InvalidDocsFeatureList;
    }
    if (opts.features.len == 0 and opts.default_features) return null;
    return opts;
}

test "rust.builtin docs feature selection preserves lock mode and optional alias rules" {
    const t = std.testing;
    var arena = Arena.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const pkg: Package = .{
        .name = "sample",
        .version = "1.0.0",
        .features = &.{.{ .name = "extra", .values = &.{"dep:hidden"} }},
        .deps = &.{
            .{ .name = "hidden", .package = "other", .optional = true },
            .{ .name = "visible", .package = "visible", .optional = true },
        },
    };
    const opts = (try docsOptions(a, "[package.metadata.docs.rs]\nfeatures=['extra']\nno-default-features=true", pkg, .{
        .use_lock = false,
        .host = p.machine,
        .target = p.machine,
    })).?;
    try t.expect(!opts.default_features and !opts.use_lock);
    try t.expectEqualStrings("extra", opts.features[0]);
    const all = (try docsOptions(a, "package.metadata.docs.rs.all-features=true", pkg, .own)).?;
    try t.expectEqual(2, all.features.len);
    try t.expectEqualStrings("visible", all.features[1]);
    try t.expect(try docsOptions(a, "[package.metadata.docs.rs]\ntargets=['other']", pkg, .own) == null);
    try t.expectError(
        error.InvalidDocsFeatureList,
        docsOptions(a, "package.metadata.docs.rs.features=true", pkg, .own),
    );
}
