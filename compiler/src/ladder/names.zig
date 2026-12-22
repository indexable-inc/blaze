//! zig build ladder -- --rung=names <package|directory of packages>...
//! Pass the directory containing top5000.tsv to plan each root offline in download order.
//! For a ranked subset, copy the first rows of top5000.tsv and symlink src and index.
//! --names-root=<dir> permits sibling modules confined to a shared source tree.
//! Append the corpus after library packages to share their declared preludes.
//! With that flag, path dependencies between the supplied packages are built
//! first, sharing symbols. All other dependency edges remain explicit gaps.
//! Planned roots reaching compile_error retry once with docs.rs features.
//! The rate includes reading the crate. Discovery and clustering stay off
//! the per-core clock. The denominator includes missing inputs.
const std = @import("std");
const Io = std.Io;
const A = std.mem.Allocator;
const path = std.fs.path;
const manifest = @import("../front/manifest.zig");
const pool = @import("../fast/work_pool.zig");
const now = @import("../accel/platform.zig").now;
const graph = @import("../rust/package/mod.zig");
const names = @import("../rust/names/crate.zig");
const cfg = @import("../rust/names/cfg.zig");
const Edition = @import("../rust/ids.zig").Edition;

const Reader = struct {
    io: Io,
    base: []const u8,

    fn contains(self: Reader, file: []const u8) bool {
        return file.len > self.base.len and std.mem.startsWith(u8, file, self.base) and path.isSep(file[self.base.len]);
    }

    fn canonical(self: Reader, a: A, file: []const u8) ![]const u8 {
        if (std.mem.indexOfScalar(u8, file, 0) != null or !path.isAbsolute(file)) return error.InvalidPath;
        const clean = try path.resolveAlloc(a, &.{file});
        if (!self.contains(clean)) return error.OutsideSourceRoot;
        const real = try Io.Dir.cwd().realPathFileAlloc(self.io, file, a);
        if (!self.contains(real)) return error.OutsideSourceRoot;
        return real;
    }

    fn read(a: A, file: []const u8) anyerror![]const u8 {
        const self = current orelse return error.NoSourceRoot;
        const real = try self.canonical(a, file);
        const cwd = Io.Dir.cwd();
        const stat = try cwd.statFile(self.io, real, .{ .follow_symlinks = false });
        if (stat.kind != .file) return error.NotRegularFile;
        return cwd.readFileAlloc(self.io, real, a, .limited(64 << 20));
    }
};

// The file callback has no context parameter. One synchronous build owns
// the callback on a worker, and no result retains it.
threadlocal var current: ?Reader = null;

const Package = struct {
    root: []const u8,
    base: []const u8,
};

fn hasFile(io: Io, file: []const u8) !bool {
    const stat = Io.Dir.cwd().statFile(io, file, .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return stat.kind == .file;
}

fn collect(a: A, io: Io, root: []const u8, packages: *std.ArrayList(Package)) !void {
    const base = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
    const cargo = try path.join(a, &.{ base, "Cargo.toml" });
    if (try hasFile(io, cargo)) {
        const doc = try Io.Dir.cwd().readFileAlloc(io, cargo, a, .limited(16 << 20));
        const m = try manifest.parse(a, doc);
        if (m.package.name.len != 0 or !m.has_workspace) {
            try packages.append(a, .{ .root = base, .base = base });
            return;
        }
    }
    var dir = try Io.Dir.cwd().openDir(io, base, .{ .iterate = true });
    defer dir.close(io);
    var it = dir.iterate();
    const start = packages.items.len;
    while (try it.next(io)) |entry| {
        if (entry.kind != .directory) continue;
        const child = try path.join(a, &.{ base, entry.name });
        if (!try hasFile(io, try path.join(a, &.{ child, "Cargo.toml" }))) continue;
        try packages.append(a, .{ .root = child, .base = base });
    }
    std.mem.sortUnstable(Package, packages.items[start..], {}, struct {
        fn before(_: void, x: Package, y: Package) bool {
            return std.mem.lessThan(u8, x.root, y.root);
        }
    }.before);
}

const Result = struct {
    bytes: usize = 0,
    resolved: usize = 0,
    total: usize = 0,
    ns: u64 = 0,
    counts: std.StringArrayHashMapUnmanaged(usize) = .empty,
    failed: ?anyerror = null,
    compile_error: bool = false,
    docs_retry: bool = false,

    fn count(self: *Result, keep: A, key: []const u8) !void {
        if (self.counts.getPtr(key)) |n| {
            n.* += 1;
        } else try self.counts.put(keep, try keep.dupe(u8, key), 1);
    }

    fn measure(self: *Result, a: A, keep: A, io: Io, pkg: Package, session: ?*Session, index: usize) !void {
        const previous = current;
        current = .{ .io = io, .base = pkg.base };
        defer current = previous;
        const doc = try Reader.read(a, try path.join(a, &.{ pkg.root, "Cargo.toml" }));
        const m = try manifest.parse(a, doc);
        if (m.package.name.len == 0) return error.MissingPackage;
        if (m.package.inherits.contains(.edition)) return error.WorkspaceEdition;
        const edition: Edition = if (m.package.edition.len == 0) .rust2015 else .fromString(m.package.edition);
        if (m.package.edition.len != 0 and !std.mem.eql(u8, m.package.edition, edition.name())) return error.UnknownEdition;
        const file = try path.join(a, &.{ pkg.root, m.lib_path orelse "src/lib.rs" });
        const crate_name = try a.dupe(u8, m.lib_name orelse m.package.name);
        std.mem.replaceScalar(u8, crate_name, '-', '_');
        const syms = if (session) |g| g.symbols else try newSymbols(a);
        var deps: std.ArrayList(names.Dependency) = .empty;
        if (session) |g| {
            for (m.dependencies.items) |d| {
                if (d.optional or d.target != null) continue;
                const relative = d.path orelse continue;
                const target = try path.resolveAlloc(a, &.{ pkg.root, relative });
                const id = g.indices.get(target) orelse continue;
                const dep = g.visit(id) orelse continue;
                const alias = try a.dupe(u8, d.name);
                std.mem.replaceScalar(u8, alias, '-', '_');
                try deps.append(a, .{ .name = alias, .crate = dep });
                if (g.results[id].counts.count() != 0 or g.results[id].failed != null) try self.count(keep, "gap: incomplete dependency");
                if (d.features.items.len != 0 or d.default_features and g.defaults[id]) try self.count(keep, "gap: dependency features");
            }
            g.defaults[index] = m.default_features.items.len != 0;
        }
        var preludes: std.ArrayList(*const names.Crate) = .empty;
        for (deps.items) |dep| if (dep.crate.table.prelude != null) {
            try preludes.append(a, dep.crate);
        };
        const start = now();
        const c = try names.build(a, .{
            .symbols = syms,
            .file = file,
            .read = Reader.read,
            .edition = edition,
            .cfg = cfg.appleSilicon,
            .env = if (session != null) &.{.{ .key = "STD_ENV_ARCH", .value = "aarch64" }} else &.{},
            .id = @fromBackingInt(@as(u32, @intCast(if (session != null) index else 0))),
            .deps = deps.items,
            .libraries = preludes.items,
            .name = crate_name,
        });
        self.ns = now() - start;
        self.bytes = c.bytes;
        self.resolved = c.resolved;
        self.total = c.total;
        if (session) |g| g.crates[index] = c;
        if (m.dependencies.items.len != deps.items.len) try self.count(keep, "gap: dependency graph");
        const scripted = if (m.package.build) |script| script.len != 0 else try hasFile(io, try path.join(a, &.{ pkg.root, "build.rs" }));
        if (scripted) try self.count(keep, "gap: build outputs");
        try self.report(keep, &c);
    }

    fn report(self: *Result, keep: A, c: *const names.Crate) !void {
        for (c.faults()) |fault| {
            if (fault.code == .compile_error) self.compile_error = true;
            const code = @tagName(fault.code);
            switch (fault.code) {
                .compile_error, .unresolved_path, .unresolved_import, .gap, .syntax, .invalid_attribute, .no_rule_matched, .unresolved_macro => {
                    var buffer: [256]u8 = undefined;
                    const label = try std.fmt.bufPrint(&buffer, "{s}: {s}", .{ code, fault.text[0..@min(200, fault.text.len)] });
                    for (label) |*ch| if (ch.* < 32 or ch.* == 127) {
                        ch.* = '?';
                    };
                    try self.count(keep, label);
                },
                .private, .duplicate, .ambiguous, .missing_file, .recursion_limit => try self.count(keep, code),
            }
        }
        if (self.counts.count() == 0 and self.total != self.resolved) return error.UnreportedPath;
    }
};

fn newSymbols(a: A) !*names.Symbols {
    const syms = try a.create(names.Symbols);
    try syms.init(a);
    return syms;
}

const Session = struct {
    a: A,
    io: Io,
    packages: []const Package,
    results: []Result,
    symbols: *names.Symbols,
    indices: std.StringHashMapUnmanaged(usize) = .empty,
    crates: []?names.Crate,
    defaults: []bool,
    seen: []bool,
    depth: usize = 0,

    fn visit(g: *Session, i: usize) ?*const names.Crate {
        if (!g.seen[i]) {
            if (g.depth == 128) return null;
            g.depth += 1;
            defer g.depth -= 1;
            g.seen[i] = true;
            const r = &g.results[i];
            r.* = .{};
            r.measure(g.a, g.a, g.io, g.packages[i], g, i) catch |err| {
                r.failed = err;
            };
        }
        return if (g.crates[i]) |*crate| crate else null;
    }

    fn runOrdered(a: A, io: Io, packages: []const Package, results: []Result, syms: *names.Symbols) ![]?names.Crate {
        if (packages.len > 2048) return error.TooManyCrates;
        var g: Session = .{
            .a = a,
            .io = io,
            .packages = packages,
            .results = results,
            .symbols = syms,
            .crates = try a.alloc(?names.Crate, packages.len),
            .defaults = try a.alloc(bool, packages.len),
            .seen = try a.alloc(bool, packages.len),
        };
        @memset(g.crates, null);
        @memset(g.seen, false);
        for (packages, 0..) |pkg, i| try g.indices.put(a, pkg.root, i);
        for (0..packages.len) |i| _ = g.visit(i);
        return g.crates;
    }
};

const Lane = struct {
    scratch: std.heap.ArenaAllocator,
    keep: std.heap.ArenaAllocator,
    cache: ?graph.Cache = null,
    libraries: []const *const names.Crate = &.{},
    unlocked: bool = false,

    fn planned(l: *Lane, pkg: Package, r: *Result) !void {
        const defaults: graph.Options = .{ .use_lock = !l.unlocked };
        try l.attempt(pkg, r, defaults);
        if (!r.compile_error) return;
        const a = l.scratch.allocator();
        const cache = &l.cache.?;
        const reader: Reader = .{ .io = cache.io, .base = pkg.base };
        const file = try reader.canonical(a, try path.join(a, &.{ pkg.root, "Cargo.toml" }));
        const doc = try Io.Dir.cwd().readFileAlloc(cache.io, file, a, .limited(16 << 20));
        const opts = try @import("graph.zig").docsOptions(a, doc, try cache.readPublished(pkg.root), defaults) orelse return;
        var retry: Result = .{ .docs_retry = true };
        r.docs_retry = true;
        try l.attempt(pkg, &retry, opts);
        r.* = retry;
    }

    fn attempt(l: *Lane, pkg: Package, r: *Result, opts: graph.Options) !void {
        const a = l.scratch.allocator();
        const keep = l.keep.allocator();
        const cache = &l.cache.?;
        const units = try graph.plan(a, cache, pkg.root, opts);
        const root = for (units, 0..) |u, i| {
            if (std.mem.eql(u8, u.package.dir, pkg.root) and u.target.kind == .lib) break i;
        } else return error.MissingLibraryTarget;
        const need = try a.alloc(bool, root + 1);
        @memset(need, false);
        need[root] = true;
        var n = root + 1;
        while (n != 0) {
            n -= 1;
            if (!need[n]) continue;
            for (units[n].dependencies) |dep| {
                if (dep.unit >= n) return error.InvalidBuildOrder;
                need[dep.unit] = true;
            }
        }
        const crates = try a.alloc(?names.Crate, need.len);
        @memset(crates, null);
        const symbols = if (l.libraries.len == 0) try newSymbols(a) else l.libraries[0].symbols;
        const previous = current;
        defer current = previous;
        current = .{ .io = cache.io, .base = pkg.base };
        for (units[0..need.len], need, 0..) |u, required, i| {
            if (!required or u.target.kind == .proc_macro) continue;
            var deps: std.ArrayList(names.Dependency) = .empty;
            for (u.dependencies) |dep| {
                if (crates[dep.unit]) |*other| {
                    try deps.append(a, .{ .name = dep.extern_name, .crate = other });
                } else if (i == root) try r.count(keep, "gap: proc macro dependency");
            }
            var set = cfg.appleSilicon;
            set.features = u.features;
            const env = try a.alloc(@import("../rust/names/builtin.zig").Env, u.env.len);
            for (env, u.env) |*out, v| out.* = .{ .key = v.name, .value = v.value };
            const start = now();
            crates[i] = try names.build(a, .{ .id = @fromBackingInt(@as(u32, @intCast(i + l.libraries.len))), .symbols = symbols, .libraries = l.libraries, .file = u.root, .read = Reader.read, .edition = u.edition, .cfg = set, .deps = deps.items, .env = env, .name = u.crate_name });
            if (i != root) continue;
            r.ns = now() - start;
            const c = &crates[i].?;
            r.bytes = c.bytes;
            r.resolved = c.resolved;
            r.total = c.total;
            if (u.build_script != null) try r.count(keep, "gap: build outputs");
            try r.report(keep, c);
        }
    }
};

const Batch = struct {
    io: Io,
    packages: []const Package,
    results: []Result,
    lanes: []Lane,

    fn work(self: *const Batch, i: usize, worker: *pool.WorkerCtx) void {
        const lane = &self.lanes[worker.worker_id];
        _ = lane.scratch.reset(.retain_capacity);
        const result = &self.results[i];
        result.* = .{};
        if (lane.cache != null) {
            lane.planned(self.packages[i], result) catch |err| {
                result.failed = err;
            };
            return;
        }
        result.measure(lane.scratch.allocator(), lane.keep.allocator(), self.io, self.packages[i], null, 0) catch |err| {
            result.failed = err;
        };
    }
};

const Cluster = struct {
    key: []const u8,
    example: []const u8,
    sole: usize = 0,
    crates: usize = 0,
    faults: usize = 0,

    fn before(_: void, x: Cluster, y: Cluster) bool {
        if (x.sole != y.sole) return x.sole > y.sole;
        if (x.crates != y.crates) return x.crates > y.crates;
        if (x.faults != y.faults) return x.faults > y.faults;
        return std.mem.lessThan(u8, x.key, y.key);
    }
};

pub fn run(a: A, io: Io, roots: []const []const u8, top: usize, names_root: ?[]const u8, jobs: u32, unlocked: bool, w: *Io.Writer) !u8 {
    var packages: std.ArrayList(Package) = .empty;
    var corpus: ?[]const u8 = null;
    if (roots.len == 1 or names_root != null) {
        const dir = try Io.Dir.cwd().realPathFileAlloc(io, roots[roots.len - 1], a);
        const tsv = try path.join(a, &.{ dir, "top5000.tsv" });
        if (try hasFile(io, tsv)) {
            corpus = dir;
            const src = try Io.Dir.cwd().realPathFileAlloc(io, try path.join(a, &.{ dir, "src" }), a);
            const rows = try Io.Dir.cwd().readFileAlloc(io, tsv, a, .limited(16 << 20));
            var lines = std.mem.tokenizeAny(u8, rows, "\r\n");
            while (lines.next()) |line| {
                if (std.mem.indexOfAny(u8, line, "/\\") != null) return error.BadCorpusRow;
                const first = std.mem.indexOfScalar(u8, line, '\t') orelse return error.BadCorpusRow;
                const last = std.mem.lastIndexOfScalar(u8, line, '\t').?;
                const name = try std.fmt.allocPrint(a, "{s}-{s}", .{ line[0..first], line[last + 1 ..] });
                try packages.append(a, .{ .root = try path.join(a, &.{ src, name }), .base = src });
            }
        }
    }
    if (corpus == null) for (roots) |root| {
        try collect(a, io, root, &packages);
    };
    if (packages.items.len == 0) return error.EmptyCorpus;

    var lib_packages: std.ArrayList(Package) = .empty;
    const syms = try a.create(names.Symbols);
    try syms.init(std.heap.smp_allocator);
    defer syms.deinit();
    var libraries: std.ArrayList(*const names.Crate) = .empty;
    const ordered = names_root != null and corpus == null;
    if (names_root) |root| {
        if (corpus != null) for (roots[0 .. roots.len - 1]) |dir| {
            try collect(a, io, dir, &lib_packages);
        };
        const reader: Reader = .{ .io = io, .base = try Io.Dir.cwd().realPathFileAlloc(io, root, a) };
        for (if (ordered) packages.items else lib_packages.items) |*pkg| {
            if (!reader.contains(pkg.root) and !std.mem.eql(u8, reader.base, pkg.root)) return error.OutsideSourceRoot;
            pkg.base = reader.base;
        }
        if (lib_packages.items.len != 0) {
            const lib_results = try a.alloc(Result, lib_packages.items.len);
            const libs = try Session.runOrdered(a, io, lib_packages.items, lib_results, syms);
            var faults: usize = 0;
            for (libs, lib_results) |*lib, r| {
                if (r.failed) |err| return err;
                const c = if (lib.*) |*crate| crate else return error.LibraryNotLoaded;
                faults += c.faults().len;
                try libraries.append(a, c);
            }
            try w.print("prelude inputs: {d} libraries with {d} faults outside root counts\n", .{ libs.len, faults });
        }
    }
    const lease = try pool.acquirePool(io, jobs);
    defer lease.release();
    const lanes = try a.alloc(Lane, if (ordered) 1 else lease.pool.threadCount());
    for (lanes) |*lane| lane.* = .{ .scratch = .init(std.heap.smp_allocator), .keep = .init(std.heap.smp_allocator) };
    if (corpus) |dir| for (lanes) |*lane| {
        lane.unlocked = unlocked;
        lane.libraries = libraries.items;
        lane.cache = .{ .a = lane.keep.allocator(), .io = io, .src_dir = packages.items[0].base, .index_dir = try path.join(a, &.{ dir, "index" }) };
    };
    defer for (lanes) |*lane| {
        lane.scratch.deinit();
        lane.keep.deinit();
    };
    const results = try a.alloc(Result, packages.items.len);
    const batch: Batch = .{ .io = io, .packages = packages.items, .results = results, .lanes = lanes };
    const start = now();
    if (ordered) {
        _ = try Session.runOrdered(lanes[0].scratch.allocator(), io, packages.items, results, syms);
    } else lease.pool.parallelForSteal(results.len, &batch, Batch.work);
    const elapsed = now() - start;

    var clusters: std.StringArrayHashMapUnmanaged(Cluster) = .empty;
    var passed: usize = 0;
    var measured: usize = 0;
    var sum: Result = .{};
    for (packages.items, results) |pkg, *r| {
        if (r.failed) |err| try r.count(a, @errorName(err));
        sum.bytes += r.bytes;
        sum.ns += r.ns;
        sum.resolved += r.resolved;
        sum.total += r.total;
        if (r.ns != 0) measured += 1;
        if (r.counts.count() == 0) passed += 1;
        for (r.counts.keys(), r.counts.values()) |key, n| {
            const e = try clusters.getOrPut(a, key);
            if (!e.found_existing) e.value_ptr.* = .{ .key = key, .example = pkg.root };
            e.value_ptr.faults += n;
            e.value_ptr.crates += 1;
            if (r.counts.count() == 1) e.value_ptr.sole += 1;
        }
    }
    std.mem.sortUnstable(Cluster, clusters.values(), {}, Cluster.before);
    try w.print("names: {d}/{d} crates fully expanded and resolved, {d}/{d} paths resolved in {d} measured crates (Apple silicon, {s})\n", .{ passed, results.len, sum.resolved, sum.total, measured, if (corpus != null) "planned features" else "no features" });
    try w.print("wall {d:.2} ms on {d} workers, {d} bytes", .{ @as(f64, @floatFromInt(elapsed)) / 1e6, lanes.len, sum.bytes });
    if (sum.ns != 0) {
        const rate = @as(f64, @floatFromInt(sum.bytes)) * 1000 / @as(f64, @floatFromInt(sum.ns));
        try w.print(", {d:.2} MB/s per core\n", .{rate});
    } else try w.writeAll(", throughput unavailable\n");
    if (corpus != null) {
        var retries: usize = 0;
        var unresolved: usize = 0;
        for (results) |r| {
            retries += @intFromBool(r.docs_retry);
            unresolved += @intFromBool(r.compile_error);
        }
        try w.print("docs.rs features: {d} roots retried, {d} still blocked by compile_error\n", .{ retries, unresolved });
        for (packages.items, results) |pkg, r| {
            if (!r.compile_error and !r.docs_retry) continue;
            const status = if (r.failed) |err| @errorName(err) else if (r.compile_error) "compile_error" else if (r.counts.count() != 0) "other faults" else "resolved";
            try w.print("    {s} ({s}): {s}\n", .{ path.basename(pkg.root), if (r.docs_retry) "docs.rs" else "defaults", status });
        }
    }
    for (clusters.values()[0..@min(top, clusters.count())]) |c| try w.print("{d} sole, {d} crates, {d} faults: {s}\n    {s}\n", .{ c.sole, c.crates, c.faults, c.key, c.example });
    return @intFromBool(passed != results.len);
}

test "rust.names ladder restricts module reads to the corpus" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "inside");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "inside/lib.rs", .data = "mod a;" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "outside", .data = "" });
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const base = try tmp.dir.realPathFileAlloc(t.io, "inside", a);
    current = .{ .io = t.io, .base = base };
    defer current = null;
    try t.expectEqualStrings("mod a;", try Reader.read(a, try path.join(a, &.{ base, "lib.rs" })));
    try t.expectError(error.OutsideSourceRoot, Reader.read(a, try path.join(a, &.{ base, "..", "outside" })));
    try t.expectError(error.FileNotFound, Reader.read(a, try path.join(a, &.{ base, "missing.rs" })));
}

test "rust.names ladder groups inputs missing workspace configuration" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_][]const u8{ "b", "a" }) |name| {
        var dir = try tmp.dir.createDirPathOpen(t.io, name, .{});
        defer dir.close(t.io);
        try dir.writeFile(t.io, .{
            .sub_path = "Cargo.toml",
            .data =
            \\[package]
            \\name = "x"
            \\edition.workspace = true
            ,
        });
    }
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out = Io.Writer.Allocating.init(a);
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try t.expectEqual(1, try run(a, t.io, &.{base}, 5, null, 1, false, &out.writer));
    try t.expect(std.mem.startsWith(u8, out.written(), "names: 0/2 crates"));
    try t.expect(std.mem.indexOf(u8, out.written(), "2 sole, 2 crates, 2 faults: WorkspaceEdition") != null);
    try t.expect(std.mem.endsWith(u8, out.written(), "a\n"));
}

test "rust.builtin root compile errors alone request one docs.rs replan" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "top5000.tsv", .data = "first\t0\t0\t1.0.0\nsecond\t0\t0\t1.0.0\nthird\t0\t0\t1.0.0\n" });
    inline for (.{ "first", "second", "third" }, 0..) |name, i| {
        const dir = "src/" ++ name ++ "-1.0.0";
        try tmp.dir.createDirPath(t.io, dir ++ "/src");
        try tmp.dir.writeFile(t.io, .{ .sub_path = dir ++ "/Cargo.toml", .data = "[package]\nname='" ++ name ++ "'\nversion='1.0.0'\n[workspace]\n[features]\nextra=[]\n[package.metadata.docs.rs]\nfeatures=['extra']\n" });
        const condition = switch (i) {
            0 => "not(feature=\"extra\")",
            1 => "all()",
            2 => "feature=\"extra\"",
            else => unreachable,
        };
        try tmp.dir.writeFile(t.io, .{ .sub_path = dir ++ "/src/lib.rs", .data = "#[rustc_builtin_macro(compile_error)] macro_rules! stop {()=>{}}\n#[cfg(" ++ condition ++ ")] stop!(\"blocked\");\n" });
    }
    var out = Io.Writer.Allocating.init(a);
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try t.expectEqual(1, try run(a, t.io, &.{base}, 10, null, 1, true, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "docs.rs features: 2 roots retried, 1 still blocked by compile_error") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "first-1.0.0 (docs.rs): resolved") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "second-1.0.0 (docs.rs): compile_error") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "compile_error: blocked") != null);
}
