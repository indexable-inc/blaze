//! zig build ladder -- --rung=names <package|directory of packages>...
//! Pass the directory containing top5000.tsv to plan each root offline in download order.
//! For a ranked subset, copy the first rows of top5000.tsv and symlink src and index.
//! --names-root=<dir> permits sibling modules confined to a shared source tree.
//! Append the corpus after library packages to share their declared preludes.
//! For a locked workspace with vendor/, put the aggregate package last.
//! Its plan supplies dependencies and features. Otherwise only supplied
//! path dependencies are available. Append a corpus to reuse this sysroot.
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

const Session = @import("../rust/session.zig").Session;
const items = @import("items.zig");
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

pub fn isVendored(a: A, io: Io, base: []const u8) !bool {
    if (!try hasFile(io, try path.join(a, &.{ base, "Cargo.lock" }))) return false;
    const info = Io.Dir.cwd().statFile(io, try path.join(a, &.{ base, "vendor" }), .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return info.kind == .directory;
}

pub fn hasFile(io: Io, file: []const u8) !bool {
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

pub const Result = struct {
    definitions: usize = 0,
    answered: usize = 0,
    query_ns: u64 = 0,
    bytes: usize = 0,
    resolved: usize = 0,
    total: usize = 0,
    ns: u64 = 0,
    counts: std.StringArrayHashMapUnmanaged(usize) = .empty,
    failed: ?anyerror = null,
    compile_error: bool = false,
    docs_retry: bool = false,

    pub fn count(self: *Result, keep: A, key: []const u8) !void {
        if (self.counts.getPtr(key)) |n| {
            n.* += 1;
        } else try self.counts.put(keep, try keep.dupe(u8, key), 1);
    }

    fn measure(self: *Result, a: A, keep: A, io: Io, pkg: Package, session: ?*Ordered, index: usize, queries: bool) !void {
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
        var isolated: Session = undefined;
        if (session == null) isolated = try Session.init(a, &.{});
        const frontend = if (session) |g| &g.frontend else &isolated;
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
        const c = try frontend.add(.{
            .symbols = frontend.symbols,
            .file = file,
            .read = Reader.read,
            .edition = edition,
            .cfg = cfg.appleSilicon,
            .id = @fromBackingInt(@as(u32, @intCast(frontend.crates.items.len))),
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
        try self.report(keep, c);
        if (queries and session == null) try items.score(frontend, keep, std.heap.smp_allocator, &.{self});
    }

    fn report(self: *Result, keep: A, c: *const names.Crate) !void {
        self.definitions = c.rows.len;
        for (c.faults()) |fault| {
            if (fault.code == .compile_error) self.compile_error = true;
            const code = @tagName(fault.code);
            var buffer: [256]u8 = undefined;
            const label = try std.fmt.bufPrint(&buffer, "{s}: {s}", .{ code, fault.text[0..@min(200, fault.text.len)] });
            for (label) |*ch| if (ch.* < 32 or ch.* == 127) {
                ch.* = '?';
            };
            try self.count(keep, label);
        }
        if (self.counts.count() == 0 and self.total != self.resolved) return error.UnreportedPath;
    }
};

const Ordered = struct {
    a: A,
    io: Io,
    packages: []const Package,
    results: []Result,
    frontend: Session,
    indices: std.StringHashMapUnmanaged(usize) = .empty,
    crates: []?*const names.Crate,
    defaults: []bool,
    seen: []bool,
    depth: usize = 0,

    fn visit(g: *Ordered, i: usize) ?*const names.Crate {
        if (!g.seen[i]) {
            if (g.depth == 128) return null;
            g.depth += 1;
            defer g.depth -= 1;
            g.seen[i] = true;
            const r = &g.results[i];
            r.* = .{};
            r.measure(g.a, g.a, g.io, g.packages[i], g, i, false) catch |err| {
                r.failed = err;
            };
        }
        return g.crates[i];
    }

    // A vendored workspace carries its registry snapshot beside the lockfile.
    // Use the requested aggregate's transitive plan, including host libraries.
    fn vendored(g: *Ordered, queries: bool) ![]const *const names.Crate {
        const a = g.a;
        const base = g.packages[0].base;
        const previous = current;
        defer current = previous;
        current = .{ .io = g.io, .base = base };
        const aggregate = g.packages[g.packages.len - 1].root;
        const units = try a.dupe(graph.Unit, try Session.vendored(a, g.io, base, aggregate, Reader.read));
        // The pinned sysroot forwards this target value unconditionally. Keep
        // build outputs incomplete, even when we can supply this one input.
        for (units) |*unit| {
            const script = units[unit.build_script orelse continue];
            const source = try Reader.read(a, script.root);
            if (!std.mem.containsAtLeast(u8, source, 1,
                \\"cargo:rustc-env=STD_ENV_ARCH={}", env::var("CARGO_CFG_TARGET_ARCH").unwrap());
            )) continue;
            for (script.run_env) |var_| {
                if (!std.mem.eql(u8, var_.name, "CARGO_CFG_TARGET_ARCH")) continue;
                const Env = std.meta.Child(@TypeOf(unit.env));
                unit.env = try std.mem.concat(a, Env, &.{ unit.env, &.{.{ .name = "STD_ENV_ARCH", .value = var_.value }} });
                break;
            }
        }
        const root = try libraryUnit(units, aggregate);
        var plan = try Session.Plan.init(a, units, root);
        const targets = try a.alloc(?*Result, units.len);
        @memset(targets, null);
        @memset(g.results, .{});
        const blocked = try a.alloc(bool, units.len);
        const scripted = try a.alloc(bool, units.len);
        @memset(blocked, false);
        @memset(scripted, false);
        while (plan.cursor <= root) {
            const start = now();
            const c = try plan.next(&g.frontend, Reader.read) orelse return error.InvalidBuildOrder;
            const elapsed = now() - start;
            const unit = units[plan.cursor - 1];
            const index = plan.cursor - 1;
            scripted[index] = unit.build_script != null;
            for (unit.dependencies) |dep| {
                blocked[index] = blocked[index] or blocked[dep.unit];
                scripted[index] = scripted[index] or scripted[dep.unit];
            }
            const incomplete = blocked[index];
            blocked[index] = incomplete or c.faults().len != 0 or c.total != c.resolved;
            if (c.table.prelude) |prelude| if (prelude.owner() == c.options.id) {
                g.frontend.libraries = try std.mem.concat(a, *const names.Crate, &.{ g.frontend.libraries, &.{c} });
            };
            const i = g.indices.get(unit.package.dir) orelse continue;
            const r = &g.results[i];
            targets[@backingInt(c.options.id)] = r;
            r.ns = elapsed;
            r.bytes = c.bytes;
            r.resolved = c.resolved;
            r.total = c.total;
            if (scripted[index]) try r.count(a, "gap: build outputs");
            if (incomplete) try r.count(a, "gap: incomplete dependency");
            try r.report(a, c);
        }
        for (g.results) |*r| if (r.ns == 0) {
            r.failed = error.OutsideDependencyPlan;
        };
        if (queries) try items.score(&g.frontend, a, std.heap.smp_allocator, targets[0..g.frontend.crates.items.len]);
        return g.frontend.crates.items;
    }

    fn runOrdered(a: A, io: Io, packages: []const Package, results: []Result, queries: bool, symbols: ?*names.Symbols) ![]const *const names.Crate {
        if (packages.len > 2048) return error.TooManyCrates;
        var g: Ordered = .{
            .a = a,
            .io = io,
            .packages = packages,
            .results = results,
            .frontend = if (symbols) |syms| .{ .a = a, .symbols = syms, .libraries = &.{} } else try Session.init(a, &.{}),
            .crates = try a.alloc(?*const names.Crate, packages.len),
            .defaults = try a.alloc(bool, packages.len),
            .seen = try a.alloc(bool, packages.len),
        };
        @memset(g.crates, null);
        @memset(g.seen, false);
        for (packages, 0..) |pkg, i| try g.indices.put(a, pkg.root, i);
        if (try isVendored(a, io, packages[0].base)) return g.vendored(queries);
        for (0..packages.len) |i| _ = g.visit(i);
        if (queries) {
            const by_id = try a.alloc(?*Result, g.frontend.crates.items.len);
            @memset(by_id, null);
            for (g.crates, results) |opt, *r| if (opt) |c| {
                by_id[@backingInt(c.options.id)] = r;
            };
            try items.score(&g.frontend, a, std.heap.smp_allocator, by_id);
        }
        return g.frontend.crates.items;
    }
};

fn libraryUnit(units: []const graph.Unit, root: []const u8) !usize {
    for (units, 0..) |u, i| if (std.mem.eql(u8, u.package.dir, root) and (u.target.kind == .lib or u.target.kind == .proc_macro) and !u.harness) return i;
    return error.MissingLibraryTarget;
}

const Database = @import("../rust/session.zig").Database;
const Lane = struct {
    base: ?*const Database = null,
    scratch: std.heap.ArenaAllocator,
    keep: std.heap.ArenaAllocator,
    registry: std.heap.ArenaAllocator,
    cache: ?graph.Cache = null,
    libraries: []const *const names.Crate = &.{},
    unlocked: bool = false,
    queries: bool = false,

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
        if (l.registry.queryCapacity() > 64 << 20) {
            _ = l.registry.reset(.free_all);
            cache.* = .{ .a = l.registry.allocator(), .io = cache.io, .src_dir = cache.src_dir, .index_dir = cache.index_dir };
        }
        const units = try graph.plan(a, cache, pkg.root, opts);
        const root = try libraryUnit(units, pkg.root);
        var plan = try Session.Plan.init(a, units, root);
        var frontend = try Session.init(a, l.libraries);
        frontend.base = l.base;
        const previous = current;
        defer current = previous;
        current = .{ .io = cache.io, .base = pkg.base };
        for (l.libraries) |lib| if (lib.faults().len != 0) {
            try r.count(keep, "gap: incomplete sysroot");
            break;
        };
        while (plan.cursor <= root) {
            const start = now();
            const c = try plan.next(&frontend, Reader.read) orelse return error.InvalidBuildOrder;
            const i = plan.cursor - 1;
            if (units[i].build_script != null) try r.count(keep, "gap: build outputs");
            if (i != root) {
                if (c.faults().len != 0 or c.total != c.resolved) try r.count(keep, "gap: incomplete dependency");
                continue;
            }
            r.ns = now() - start;
            r.bytes = c.bytes;
            r.resolved = c.resolved;
            r.total = c.total;
            try r.report(keep, c);
            if (l.queries) {
                const targets = try a.alloc(?*Result, frontend.crates.items.len);
                @memset(targets, null);
                targets[targets.len - 1] = r;
                try items.score(&frontend, keep, l.scratch.child_allocator, targets);
            }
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
        _ = lane.scratch.reset(.{ .retain_with_limit = 8 << 20 });
        const result = &self.results[i];
        result.* = .{};
        if (lane.cache != null) {
            lane.planned(self.packages[i], result) catch |err| {
                if (err == error.MissingRegistrySource and lane.cache.?.last_missing != null) {
                    const keep = lane.keep.allocator();
                    const key = std.fmt.allocPrint(keep, "MissingRegistrySource {s}", .{path.basename(lane.cache.?.last_missing.?)}) catch {
                        result.failed = error.OutOfMemory;
                        return;
                    };
                    result.count(keep, key) catch {
                        result.failed = error.OutOfMemory;
                    };
                } else result.failed = err;
            };
            return;
        }
        result.measure(lane.scratch.allocator(), lane.keep.allocator(), self.io, self.packages[i], null, 0, lane.queries) catch |err| {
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

pub fn run(a: A, io: Io, roots: []const []const u8, top: usize, names_root: ?[]const u8, jobs: u32, unlocked: bool, failures: bool, w: *Io.Writer) !u8 {
    return runStage(a, io, roots, top, names_root, jobs, unlocked, false, failures, w);
}

pub fn runStage(_: A, io: Io, roots: []const []const u8, top: usize, names_root: ?[]const u8, jobs: u32, unlocked: bool, queries: bool, failures: bool, w: *Io.Writer) !u8 {
    var budget = items.Budget.init(std.heap.smp_allocator, 6_000_000_000);
    const backing = budget.allocator();
    var arena = std.heap.ArenaAllocator.init(backing);
    defer arena.deinit();
    const a = arena.allocator();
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
    const shared = try a.create(names.Symbols);
    try shared.init(backing);
    defer shared.deinit();
    var libraries: std.ArrayList(*const names.Crate) = .empty;
    const ordered = names_root != null and corpus == null;
    var planned = corpus != null;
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
            const libs = try Ordered.runOrdered(a, io, lib_packages.items, lib_results, false, shared);
            var faults: usize = 0;
            for (lib_results) |r| if (r.failed) |err| return err;
            for (libs) |c| {
                faults += c.faults().len;
                try libraries.append(a, c);
            }
            try w.print("prelude inputs: {d} libraries with {d} faults outside root counts\n", .{ libs.len, faults });
        }
    }
    var prefix: ?*Database = null;
    if (queries and libraries.items.len != 0) {
        var session = try Session.init(a, libraries.items);
        const db = try a.create(Database);
        db.* = try session.queries(1);
        var q = db.worker(a, 0);
        q.buildIndex() catch |err| switch (err) {
            error.OutOfMemory => return err,
            error.Reported, error.Cycle => if (!db.indexed) return error.IncompleteLibraryIndex,
        };
        try w.print("sysroot index: {d} faults, {d} unplaced impls outside root counts\n", .{ q.faults.items.len, db.index.unplaced.items.len });
        prefix = db;
    }
    const lease = try pool.acquirePool(io, jobs);
    defer lease.release();
    const lanes = try a.alloc(Lane, if (ordered) 1 else lease.pool.threadCount());
    for (lanes) |*lane| lane.* = .{ .queries = queries, .scratch = .init(backing), .keep = .init(backing), .registry = .init(backing) };
    if (corpus) |dir| for (lanes) |*lane| {
        lane.unlocked = unlocked;
        lane.libraries = libraries.items;
        lane.base = prefix;
        lane.cache = .{ .a = lane.registry.allocator(), .io = io, .src_dir = packages.items[0].base, .index_dir = try path.join(a, &.{ dir, "index" }) };
    };
    defer for (lanes) |*lane| {
        lane.scratch.deinit();
        lane.keep.deinit();
        lane.registry.deinit();
    };
    const results = try a.alloc(Result, packages.items.len);
    const batch: Batch = .{ .io = io, .packages = packages.items, .results = results, .lanes = lanes };
    const start = now();
    if (ordered) {
        planned = try isVendored(a, io, packages.items[0].base);
        _ = try Ordered.runOrdered(lanes[0].scratch.allocator(), io, packages.items, results, queries, null);
    } else lease.pool.parallelForSteal(results.len, &batch, Batch.work);
    const elapsed = now() - start;

    var clusters: std.StringArrayHashMapUnmanaged(Cluster) = .empty;
    var passed: usize = 0;
    var measured: usize = 0;
    var sum: Result = .{};
    for (packages.items, results) |pkg, *r| {
        if (r.failed) |err| try r.count(a, if (err == error.OutOfMemory and budget.exceeded()) "CorpusMemoryLimit" else @errorName(err));
        if (queries) {
            r.total = r.definitions;
            r.resolved = r.answered;
            r.ns = r.query_ns;
            if (r.ns == 0) r.bytes = 0;
            if (r.answered != r.definitions and r.counts.count() == 0) try r.count(a, "unreported item failure");
        }
        if (failures and r.counts.count() != 0) {
            try w.print("{s}: {d}/{d}\n", .{ pkg.root, r.resolved, r.total });
            for (r.counts.keys(), r.counts.values()) |key, n| try w.print("  {d} {s}\n", .{ n, key });
        }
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
    if (queries) try w.print("items: {d}/{d} crates complete, {d}/{d} known definitions answered, {d} crates measured\n", .{ passed, results.len, sum.resolved, sum.total, measured }) else try w.print("names: {d}/{d} crates fully expanded and resolved, {d}/{d} paths resolved in {d} measured crates (Apple silicon, {s})\n", .{ passed, results.len, sum.resolved, sum.total, measured, if (planned) "planned features" else "explicit packages" });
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
    try t.expectEqual(1, try run(a, t.io, &.{base}, 5, null, 1, false, false, &out.writer));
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
    try t.expectEqual(1, try run(a, t.io, &.{base}, 10, null, 1, true, true, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "docs.rs features: 2 roots retried, 1 still blocked by compile_error") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "first-1.0.0 (docs.rs): resolved") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "second-1.0.0 (docs.rs): compile_error") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "  1 compile_error: blocked") != null);
}
