//! plan(arena, &cache, dir, options) reads Cargo.toml and the workspace lock.
//! debug(units, writer) lists units with dependency indices. Keep both arenas alive.
//! Cache expects index/<name> JSON lines and src/<name>-<version>/Cargo.toml.
//! Supply Cache.online only to refresh the index. ladder --fetch fills source gaps explicitly.
//!
//! zig build ladder -- <top> --rung=graph reports the first missing source per failed root.
//! Add --unlocked to ignore lockfiles or --oracle to compare index selections
//! through each root publication date against the withheld lockfile.
const std = @import("std");
const m = @import("model.zig");
const A = std.mem.Allocator;
const S = m.S;
const ws = @import("workspace.zig");
const index = @import("index.zig");
const solver = @import("solve.zig");
const project = @import("project.zig");
const no_script = @import("no_script.zig");
pub const updateLock = @import("project_platforms.zig").updateLock;
pub const Project = project.Project;
pub const locateProject = project.locate;
pub const Written = project.Written;
pub const packagesIn = project.packagesIn;
const Lock = @import("lock.zig").Lock;
pub const Unit = @import("units.zig").Unit;
pub const debug = @import("units.zig").debug;
pub const manifest = @import("manifest.zig");
pub const from_cargo = @import("from_cargo.zig");
pub const fetch = @import("fetch.zig").batch;
const Io = std.Io;
const StringHashMapUnmanaged = std.StringHashMapUnmanaged;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const process = std.process;
const assert = std.debug.assert;

test {
    _ = fetch;
    _ = from_cargo;
    _ = @import("oracle.zig");
    _ = @import("corpus.zig");
    _ = ws;
    _ = index;
    _ = Lock;
    _ = Unit;
    _ = @import("features.zig");
    _ = @import("cfg.zig");
}

// One cache per worker and immutable source snapshot. Returned units borrow both arenas.
/// The day the scored crates were downloaded, and with them every version that they needed then.
pub const corpus_date = "2026-12-22T00:00:00Z";

/// What the resolves of one `blaze.lock` share. None of it depends on a platform.
pub const Shared = struct {
    /// Has the downloads, the index and the published packages.
    cache: *Cache,
    scans: @import("references.zig").Scans,
};

pub const Cache = struct {
    a: A,
    io: Io,
    index_dir: S,
    src_dir: S,
    /// Versions published later than this do not exist. No default: a score asks the same question every time, whatever
    /// others fetch into the shared index, and a build wants all there is.
    until: ?S,
    /// Opt in with a thread-safe allocator. Each active frontier refreshes once per cache.
    online: ?A = null,
    configure_registry: ?*const fn (*Cache, S) anyerror!void = null,
    mirror: ?@import("fetch.zig").Mirror = null,
    headers: StringHashMapUnmanaged([]const index.Record) = .empty,
    missing: StringHashMapUnmanaged(void) = .empty,
    last_missing: ?S = null,
    together: ?*const m.Together = null,
    /// What `error.VersionConflict` or `error.UnknownFeature` is about.
    clash: S = "",
    script_refusal: ?no_script.Refusal = null,
    note: S = "",
    /// Read Cargo.toml also where a project.bl is around it.
    cargo: bool = false,
    project_root: ?S = null,
    /// Projects that a package outside them has a path into, by root.
    projects: StringHashMapUnmanaged(*project.Provider) = .empty,
    options: m.Options = .own,
    home: ?S = null,
    download: ?struct { allocator: A, log: *Io.Writer, env: *const process.Environ.Map } = null,
    sources: StringHashMapUnmanaged(m.Package) = .empty,
    checkouts: StringHashMapUnmanaged(StringHashMapUnmanaged([]const ws.GitPackage)) = .empty,
    checkout_specs: StringHashMapUnmanaged(S) = .empty,
    git_sources: StringHashMapUnmanaged(m.Package) = .empty,
    decoded: std.AutoHashMapUnmanaged(usize, m.Package) = .empty,
    /// Set while a lock is written. This cache is then for one platform, and its own maps hold only what depends on it.
    shared: ?*Shared = null,

    pub fn forPlatform(a: A, shared: *Shared) Cache {
        const c = shared.cache;
        assert(c.shared == null);
        return .{
            .a = a,
            .io = c.io,
            .index_dir = c.index_dir,
            .src_dir = c.src_dir,
            .until = c.until,
            .home = c.home,
            .download = c.download,
            .shared = shared,
        };
    }

    /// The cache of what is the same on every platform.
    pub fn common(c: *Cache) *Cache {
        return if (c.shared) |shared| shared.cache else c;
    }

    pub fn prepare(c: *Cache, a: A, deps: []const m.Dep, requests: []const m.Request, patches: []const m.Patch) !void {
        const allocator = c.online orelse return;
        var names: std.StringArrayHashMapUnmanaged(void) = .empty;
        next: for (requests) |r| {
            const d = deps[r.dep];
            if (d.path != null or d.git != null or c.headers.contains(d.package)) continue;
            for (patches) |patch| if (mem.eql(u8, patch.package, d.package)) continue :next;
            try names.put(a, d.package, {});
        }
        try @import("fetch.zig").batchFrom(allocator, c.io, c.index_dir, names.keys(), c.mirror);
        for (names.keys()) |name| _ = try c.records(name);
    }

    pub fn records(c: *Cache, name: S) ![]const index.Record {
        assert(c.shared == null);
        if (c.headers.get(name)) |rs| return rs;
        if (name.len == 0) return error.InvalidRegistryName;
        for (name) |ch| if (!std.ascii.isAlphanumeric(ch) and ch != '-' and ch != '_') return error.InvalidRegistryName;
        const path = try fs.path.join(c.a, &.{ c.index_dir, name });
        const bytes = Io.Dir.cwd().readFileAlloc(c.io, path, c.a, .limited(32 << 20)) catch |err| switch (err) {
            error.FileNotFound => {
                c.last_missing = try c.a.dupe(u8, name);
                return error.MissingIndex;
            },
            else => return err,
        };
        const rs = try index.parse(c.a, bytes);
        try c.headers.put(c.a, try c.a.dupe(u8, name), rs);
        return rs;
    }

    fn checkoutDirs(c: *Cache, a: A) ![]const S {
        const out = try a.alloc(S, c.checkouts.count());
        var roots = c.checkouts.keyIterator();
        for (out) |*to| to.* = roots.next().?.*;
        return out;
    }

    pub fn checkoutRoot(c: *const Cache, dir: S) ?S {
        var best: ?S = null;
        var roots = c.checkouts.keyIterator();
        while (roots.next()) |root| {
            if (!ws.within(root.*, dir)) continue;
            if (best == null or root.*.len > best.?.len) best = root.*;
        }
        return best;
    }

    pub fn recordCheckoutSpec(c: *Cache, dir: S, spec: S) !void {
        const root = c.checkoutRoot(dir) orelse return;
        try c.checkout_specs.put(c.a, root, try c.a.dupe(u8, spec));
    }

    pub fn checkoutSpec(c: *const Cache, dir: S) ?S {
        const root = c.checkoutRoot(dir) orelse return null;
        return c.checkout_specs.get(root);
    }

    pub fn local(c: *Cache, dir: S) !m.Package {
        if (c.checkoutRoot(dir)) |root| {
            if (c.git_sources.get(dir)) |p| return p;
            var p = ws.singleBelow(c.a, c.io, dir, root) catch |err| blk: {
                if (err == error.FileNotFound or err == error.MissingPackage) {
                    if (try project.fromOutsideBelow(c, dir, root)) |found| break :blk found;
                }
                return err;
            };
            p.overflowing = .capped;
            try no_script.check(c, p.dir, p.edition, p.targets);
            try c.git_sources.put(c.a, p.dir, p);
            return p;
        }
        if (c.sources.get(dir)) |p| return p;
        const key = try c.a.dupe(u8, dir);
        const p = ws.single(c.a, c.io, key) catch |err| blk: {
            if (err == error.FileNotFound) if (try project.fromOutside(c, key)) |found| break :blk found;
            return err;
        };
        try no_script.check(c, p.dir, p.edition, p.targets);
        try c.sources.put(c.a, key, p);
        return p;
    }

    pub fn readPublished(c: *Cache, dir: S) !m.Package {
        if (c.sources.get(dir)) |pkg| return pkg;
        const key = try c.a.dupe(u8, dir);
        const p = try published(c.a, try ws.single(c.a, c.io, key));
        try no_script.check(c, p.dir, p.edition, p.targets);
        try c.sources.put(c.a, key, p);
        return p;
    }

    pub fn registry(c: *Cache, name: S, r: index.Record) !m.Package {
        assert(c.shared == null);
        var buf: [4096]u8 = undefined;
        const dir = try fmt.bufPrint(&buf, "{s}/{s}-{s}", .{ c.src_dir, name, r.text });
        if (c.missing.getKey(dir)) |key| {
            c.last_missing = key;
            return error.MissingRegistrySource;
        }
        var p = c.readPublished(dir) catch |err| switch (err) {
            error.FileNotFound => {
                const key = try c.a.dupe(u8, dir);
                try c.missing.put(c.a, key, {});
                c.last_missing = key;
                return error.MissingRegistrySource;
            },
            else => return err,
        };
        if (p.checksum == null) {
            if (try r.checksum()) |digest| {
                p.checksum = digest;
                c.sources.getPtr(dir).?.checksum = digest;
            }
        }
        return p;
    }

    /// The packages in the checkout at `root`, by name.
    fn checkout(c: *Cache, root: S) !StringHashMapUnmanaged([]const ws.GitPackage) {
        if (c.checkouts.get(root)) |packages| return packages;
        const packages = if (c.shared) |shared|
            try shared.cache.checkout(root)
        else
            try ws.gitPackages(c.a, c.io, root);
        try c.checkouts.put(c.a, try c.a.dupe(u8, root), packages);
        return packages;
    }

    pub fn resolveGit(c: *Cache, url: S, commit: S, name: S, version: S, req_str: S) !S {
        const remote = @import("gh_fetch.zig");
        const sv = @import("semver.zig");
        assert(name.len != 0);
        const home = c.home orelse return error.MissingGitHome;
        const found = try remote.cachedUrl(c.a, c.io, home, url, commit) orelse blk: {
            const d = c.download orelse return error.MissingRegistrySource;
            break :blk try remote.checkoutUrl(c.a, c.io, d.env, home, url, commit, d.log);
        };
        const root = try fs.path.resolveAlloc(c.a, &.{found});
        const packages = try c.checkout(root);
        const candidates = packages.get(name) orelse return error.MissingGitPackage;
        const req = try sv.Req.parse(req_str);
        var has_primary = false;
        for (candidates) |cand| {
            if (!cand.excluded) {
                has_primary = true;
                break;
            }
        }
        // Only inspect excluded manifests when the checkout has no non-excluded candidate with `name`.
        const want_excluded = !has_primary;
        var matched: ?S = null;
        var saw_mismatch = false;
        for (candidates) |cand| {
            if (cand.excluded != want_excluded) continue;
            const p = try c.local(cand.dir);
            const ok = if (version.len != 0)
                mem.eql(u8, p.version, version)
            else if (!mem.eql(u8, req_str, "*"))
                req.matches(try sv.Version.parse(p.version))
            else
                true;
            if (!ok) {
                saw_mismatch = true;
                continue;
            }
            if (matched != null) return error.AmbiguousGitPackage;
            matched = cand.dir;
        }
        return matched orelse if (saw_mismatch) error.GitVersionMismatch else error.MissingGitPackage;
    }
};

/// A registry package takes its dependencies from the registry. Crates published before
/// Cargo rewrote manifests still carry the author's `path`, which means nothing here.
fn published(a: A, p: m.Package) !m.Package {
    var out = p;
    const deps = try a.dupe(m.Dep, p.deps);
    for (deps) |*d| {
        d.path = null;
        d.git = null;
    }
    out.deps = deps;
    // It has no workspace here.
    out.wanted_reads = &.{};
    out.wanted_test_writes = &.{};
    return out;
}

fn readWorkspace(a: A, c: *Cache, dir: S) !ws.Workspace {
    if (c.src_dir.len == 0 or !mem.eql(u8, fs.path.dirname(dir) orelse "", c.src_dir)) return ws.read(a, c.io, dir);
    // A published root is independent of any workspace enclosing the corpus.
    const roots = try a.alloc(m.Package, 1);
    roots[0] = try c.readPublished(dir);
    return .{ .roots = roots, .dir = dir, .patches = &.{}, .profile = try ws.profileOf(a, c.io, dir) };
}

pub fn readLock(a: A, io: Io, dir: S) !Lock {
    const file = try fs.path.join(a, &.{ dir, "Cargo.lock" });
    const src = Io.Dir.cwd().readFileAlloc(io, file, a, .limited(32 << 20)) catch |err| switch (err) {
        error.FileNotFound => return .{},
        else => return err,
    };
    return Lock.parse(a, src);
}

pub const Options = m.Options;
pub const machine = m.machine;
pub const Together = m.Together;
pub const resolve = solver.resolve;
/// Borrows immutable sources and options. Unit emission can move across
/// workers without retaining solver scratch.
pub const Graph = struct {
    nodes: []const m.Node,
    opts: Options,

    pub fn emit(g: Graph, a: A) ![]const Unit {
        return @import("units.zig").emit(a, g.nodes, g.opts);
    }
};

/// The directory of the workspace that the package in `dir` is of.
pub fn workspaceDir(a: A, c: *Cache, dir: S) !S {
    if (try project.locate(a, c, dir)) |location| return location.root;
    return (try readWorkspace(a, c, dir)).dir;
}

/// What a tool asks about the package in `dir`, from Cargo.toml or from the project.
pub const About = struct { name: S, call_grant: ?S = null, call_context: ?S = null };

pub fn about(a: A, c: *Cache, dir: S) !About {
    if (try project.locate(a, c, dir)) |location| {
        const it = try Project.open(a, c, location.root);
        for (it.members) |member| {
            if (mem.eql(u8, member.dir, location.dir)) {
                const facts = try @import("package_file.zig").read(a, c.io, member.dir, &c.clash) orelse
                    return .{ .name = member.name };
                return .{ .name = member.name, .call_grant = facts.call_grant, .call_context = facts.call_context };
            }
        }
        return error.FileNotFound;
    }
    const bytes = try Io.Dir.cwd().readFileAlloc(
        c.io,
        try fs.path.join(a, &.{ dir, "Cargo.toml" }),
        a,
        .limited(16 << 20),
    );
    const read = try manifest.parse(a, bytes);
    return .{ .name = read.package.name, .call_grant = read.call_grant, .call_context = read.call_context };
}

/// Where the packages lie that a command in `dir` is about: itself, or the members of a workspace, in its order.
pub fn chosenDirs(a: A, c: *Cache, dir: S) ![]const S {
    if (try project.locate(a, c, dir)) |location| return location.dirs(a, c);
    const packages = (try readWorkspace(a, c, dir)).roots;
    const out = try a.alloc(S, packages.len);
    for (packages, out) |p, *to| to.* = p.dir;
    return out;
}

fn select(a: A, c: *Cache, dir: S, opts: Options) ![]const m.Node {
    c.last_missing = null;
    c.options = opts;
    const w = if (opts.single_package) try ws.readSelected(a, c.io, dir, .single) else try readWorkspace(a, c, dir);
    if (c.configure_registry) |configure| try configure(c, w.dir);
    for (w.roots) |p| try no_script.check(c, p.dir, p.edition, p.targets);
    const nodes = try resolve(a, Selection{ .c = c }, .{
        .roots = w.roots,
        .patches = w.patches,
        .clash = &c.clash,
        .together = c.together,
        .opts = opts,
        .cutoff = c.until,
        .lock = if (opts.use_lock) try readLock(a, c.io, w.dir) else .{},
    });
    c.clash = "";
    try project.settleFeatures(a, c, null, nodes);
    if (w.profile.len != 0) {
        for (nodes) |*n| {
            n.checks = try @import("profile.zig").of(w.profile, n.pkg, n.root or ws.within(w.dir, n.pkg.dir));
        }
    }
    try @import("build_reads.zig").settle(a, c.io, w.dir, c.src_dir, try c.checkoutDirs(a), nodes, &c.clash);
    if (opts.testing) try @import("test_writes.zig").settle(a, c.io, w.dir, .cargo, nodes, &c.clash);
    return nodes;
}

fn selected(a: A, c: *Cache, dir: S, opts: Options) ![]const m.Node {
    const nodes = try select(a, c, dir, opts);
    for (nodes) |n| if (n.pkg.dir.len == 0) return error.MissingRegistrySource;
    c.last_missing = null;
    return nodes;
}

pub fn snapshot(a: A, c: *Cache, dir: S, opts: Options) !Graph {
    if (c.src_dir.len == 0 or !mem.eql(u8, fs.path.dirname(dir) orelse "", c.src_dir)) {
        return error.ExpectedPublishedRoot;
    }
    const nodes = try c.a.dupe(m.Node, try selected(a, c, dir, opts));
    for (nodes) |*n| {
        n.edges = try c.a.dupe(m.Edge, n.edges);
        n.features = try c.a.dupe(S, n.features);
    }
    return .{ .nodes = nodes, .opts = opts };
}

pub fn plan(a: A, c: *Cache, dir: S, opts: Options) ![]const Unit {
    c.script_refusal = null;
    c.note = "";
    c.project_root = null;
    c.clash = "";
    if (try project.locate(a, c, dir)) |location| return project.plan(a, c, location, opts);
    const nodes = try selected(a, c, dir, opts);
    if (opts.testing) {
        const own = try a.dupe(m.Node, nodes);
        for (own) |*n| {
            if (n.root) {
                const src = try Io.Dir.cwd().readFileAlloc(
                    c.io,
                    try fs.path.join(a, &.{ n.pkg.dir, "Cargo.toml" }),
                    a,
                    .limited(32 << 20),
                );
                n.pkg.targets = try mem.concat(
                    a,
                    m.Target,
                    &.{
                        n.pkg.targets,
                        try @import("targets.zig").integration(a, c.io, try @import("toml.zig").parse(a, src), n.pkg),
                    },
                );
            }
        }
        return @import("units.zig").emit(a, own, opts);
    }
    return @import("units.zig").emit(a, nodes, opts);
}

/// `name-version` of every registry source that `plan` would read and that is not on
/// disk, chosen from the index alone, so one round of downloads can run in parallel.
/// The index does not say which packages are procedural macros, so features can shift
/// once those are read: fetch, then ask again until the answer is empty.
pub fn missingSources(a: A, c: *Cache, dir: S, opts: Options) ![]const S {
    const nodes = try select(a, c, dir, opts);
    var out: std.StringArrayHashMapUnmanaged(void) = .empty;
    for (nodes) |n| {
        if (n.pkg.dir.len == 0) try out.put(a, try fmt.allocPrint(a, "{s}-{s}", .{ n.pkg.name, n.pkg.version }), {});
    }
    return out.keys();
}

/// Reads the source when it is there and the index record otherwise.
const Selection = struct {
    c: *Cache,

    pub fn git(s: Selection, pin: Lock.GitPin, req: S) !S {
        return s.c.resolveGit(pin.url, pin.commit, pin.name, pin.version, req);
    }

    pub fn prepare(
        s: Selection,
        a: A,
        deps: []const m.Dep,
        requests: []const m.Request,
        patches: []const m.Patch,
    ) !void {
        return s.c.prepare(a, deps, requests, patches);
    }

    pub fn records(s: Selection, name: S) ![]const index.Record {
        return s.c.records(name);
    }

    pub fn local(s: Selection, dir: S) !m.Package {
        return s.c.local(dir);
    }

    pub fn registry(s: Selection, name: S, r: index.Record) !m.Package {
        return s.c.registry(name, r) catch |err| switch (err) {
            error.MissingRegistrySource => (Historical{ .c = s.c }).registry(name, r),
            else => err,
        };
    }
};

// The oracle checks version membership only. Index records do not specify target paths.
pub const Historical = struct {
    c: *Cache,
    pub fn prepare(_: Historical, _: A, _: []const m.Dep, _: []const m.Request, _: []const m.Patch) !void {}

    pub fn records(h: Historical, name: S) ![]const index.Record {
        return h.c.records(name);
    }

    pub fn local(_: Historical, _: S) error{LocalOracleDependency}!m.Package {
        return error.LocalOracleDependency;
    }

    pub fn registry(h: Historical, _: S, r: index.Record) !m.Package {
        const id = @intFromPtr(r.line.ptr);
        if (h.c.decoded.get(id)) |p| return p;
        const p = try r.package(h.c.a);
        try h.c.decoded.put(h.c.a, id, p);
        return p;
    }
};
pub const Comparison = @import("oracle.zig").Comparison;

pub fn compare(a: A, c: *Cache, dir: S) !Comparison {
    const lock = try readLock(a, c.io, dir);
    if (lock.registry.count() == 0) return error.NoPublishedLock;
    const root = try published(a, try ws.single(a, c.io, dir));
    return @import("oracle.zig").compare(a, Historical{ .c = c }, root, lock);
}

test "rust.package backtrack a compatible selection and split build features" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var c: Cache = .{ .until = null, .a = a, .io = t.io, .src_dir = "", .index_dir = "" };
    const data =
        \\{"name":"child","vers":"1.1.0","deps":[],"features":{"extra":[]},"yanked":false}
        \\{"name":"child","vers":"1.0.0","deps":[],"features":{"extra":[]},"yanked":false}
        \\{"name":"child","vers":"1.2.0","deps":[],"features":{"extra":[]},"yanked":true}
    ;
    try c.headers.put(a, "child", try index.parse(a, data));
    var root: m.Package = .{ .name = "parent", .version = "0.1.0", .deps = &.{
        .{ .package = "child", .name = "child", .req = "1" },
        .{ .package = "child", .name = "child", .kind = .build, .req = "=1.0.0", .features = &.{"extra"} },
    } };
    for (1..4) |resolver| {
        root.resolver = @intCast(resolver);
        const nodes = try resolve(a, Historical{ .c = &c }, .{ .roots = &.{root} });
        try t.expectEqual(3, nodes.len);
        try t.expectEqualStrings("1.0.0", nodes[1].pkg.version);
        try t.expect(nodes[2].host and !nodes[1].host);
        try t.expectEqual(@as(usize, @intFromBool(resolver == 1)), nodes[1].features.len);
        try t.expectEqualStrings("extra", nodes[2].features[0]);
    }
    root.deps = &.{
        .{ .package = "child", .name = "child", .req = "=1.1.0" },
        .{ .package = "child", .name = "other", .req = "=1.0.0" },
    };
    var clash: S = "";
    try t.expectError(
        error.VersionConflict,
        resolve(a, Historical{ .c = &c }, .{ .roots = &.{root}, .clash = &clash }),
    );
    try t.expectEqualStrings(
        "parent 0.1.0 needs child =1.0.0, which no version chosen for another package is: 1.1.0",
        clash,
    );
    root.deps = &.{};
    try t.expectError(
        error.UnknownFeature,
        resolve(a, Historical{ .c = &c }, .{
            .roots = &.{root},
            .opts = .{ .host = m.machine, .target = m.machine, .features = &.{"absent"} },
            .clash = &clash,
        }),
    );
    try t.expectEqualStrings("parent 0.1.0 has no feature absent", clash);
}

test "rust.package resolver preference, links and locked yanks" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var c: Cache = .{ .until = null, .a = a, .io = t.io, .src_dir = "", .index_dir = "" };
    const data =
        \\{"name":"child","vers":"1.0.0","deps":[],"features":{},"yanked":false}
        \\{"name":"child","vers":"1.1.0","deps":[],"features":{},"yanked":false,"links":"native","rust_version":"1.77"}
        \\{"name":"child","vers":"1.2.0","deps":[],"features":{},"yanked":true}
    ;
    try c.headers.put(a, "child", try index.parse(a, data));
    const lock = try Lock.parse(a,
        \\version = 4
        \\[[package]]
        \\name = "parent"
        \\version = "0.1.0"
        \\dependencies = [
        \\ "child",
        \\]
        \\[[package]]
        \\name = "child"
        \\version = "1.2.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
    );
    const Case = struct { resolver: u8, links: ?S = null, locked: bool = false, want: S };
    for ([_]Case{
        .{ .resolver = 2, .want = "1.1.0" },
        .{ .resolver = 3, .want = "1.0.0" },
        .{ .resolver = 2, .links = "native", .want = "1.0.0" },
        .{ .resolver = 3, .locked = true, .want = "1.2.0" },
    }) |case| {
        const root: m.Package = .{
            .name = "parent",
            .version = "0.1.0",
            .resolver = case.resolver,
            .rust_version = "1.75",
            .links = case.links,
            .deps = &.{.{ .package = "child", .name = "alias", .req = "1" }},
        };
        const nodes = try resolve(a, Historical{ .c = &c }, .{
            .roots = &.{root},
            .lock = if (case.locked) lock else .{},
        });
        try t.expectEqualStrings(case.want, nodes[1].pkg.version);
    }
}

test "rust.package a published crate ignores its author's paths" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_][2]S{
        .{ "outer-1.0.0", "[dependencies]\nmiddle = { version = \"1\", path = \"../..\" }" },
        .{ "middle-1.0.0", "[dependencies]\ninner = { version = \"1\", path = \"gone\" }" },
        .{ "inner-1.0.0", "" },
    }) |c| {
        const src = try fmt.allocPrint(a, "{s}/src", .{c[0]});
        try tmp.dir.createDirPath(t.io, src);
        try tmp.dir.writeFile(t.io, .{ .sub_path = try fmt.allocPrint(a, "{s}/lib.rs", .{src}), .data = "" });
        const name = c[0][0 .. c[0].len - "-1.0.0".len];
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fmt.allocPrint(a, "{s}/Cargo.toml", .{c[0]}),
            .data = try fmt.allocPrint(a, "[package]\nname = \"{s}\"\nversion = \"1.0.0\"\n{s}\n", .{ name, c[1] }),
        });
    }
    const src_dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var c: Cache = .{ .until = null, .a = a, .io = t.io, .src_dir = src_dir, .index_dir = "" };
    try c.headers.put(
        a,
        "middle",
        try index.parse(
            a,
            "{\"name\":\"middle\",\"vers\":\"1.0.0\",\"deps\":[{\"name\":\"inner\",\"req\":\"^1\",\"features\":[],\"optional\":false,\"default_features\":true,\"target\":null,\"kind\":\"normal\"}],\"features\":{},\"yanked\":false}",
        ),
    );
    try c.headers.put(
        a,
        "inner",
        try index.parse(a, "{\"name\":\"inner\",\"vers\":\"1.0.0\",\"deps\":[],\"features\":{},\"yanked\":false}"),
    );
    const units = try plan(a, &c, try fs.path.join(a, &.{ src_dir, "outer-1.0.0" }), .own);
    try t.expectEqual(3, units.len);
    var scratch = heap.ArenaAllocator.init(t.allocator);
    defer scratch.deinit();
    const saved = try snapshot(scratch.allocator(), &c, units[2].package.dir, .own);
    _ = scratch.reset(.free_all);
    try t.expectEqualDeep(units, try saved.emit(scratch.allocator()));
}

test "rust.package Git patches apply only to active registry dependencies" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[workspace]
        \\members = ["independent", "dependent"]
        \\[patch.crates-io]
        \\fork = { package = "calloop", git = "https://example.invalid/calloop", rev = "3759371fee14c40066d64777e2a36b6ffcc22590" }
        \\terminal = { path = "vendor" }
    });
    inline for (.{ "independent", "dependent", "vendor" }) |dir| {
        try tmp.dir.createDirPath(io, dir ++ "/src");
        try tmp.dir.writeFile(io, .{ .sub_path = dir ++ "/src/lib.rs", .data = "" });
    }
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/Cargo.toml", .data =
        \\[package]
        \\name = "terminal"
        \\version = "1.0.0"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "independent/Cargo.toml", .data =
        \\[package]
        \\name = "independent"
        \\version = "1.0.0"
        \\[dependencies]
        \\terminal = "1"
        \\calloop = { version = "1", optional = true }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "dependent/Cargo.toml", .data =
        \\[package]
        \\name = "dependent"
        \\version = "1.0.0"
        \\[dependencies]
        \\events = { package = "calloop", version = "1" }
    });
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    const independent = try tmp.dir.realPathFileAlloc(io, "independent", a);
    const dependent = try tmp.dir.realPathFileAlloc(io, "dependent", a);
    var c: Cache = .{ .a = a, .io = io, .until = null, .index_dir = root, .src_dir = "" };
    const nodes = try select(a, &c, independent, .own);
    try t.expectEqual(2, nodes.len);
    for (nodes) |node| {
        if (!node.root) try t.expectEqualStrings(try tmp.dir.realPathFileAlloc(io, "vendor", a), node.pkg.dir);
    }
    var opts: Options = .own;
    opts.features = &.{"calloop"};
    try t.expectError(error.UnsupportedPatchSource, select(a, &c, independent, opts));
    try t.expectError(error.UnsupportedPatchSource, select(a, &c, dependent, .own));
    try t.expectError(error.UnsupportedPatchSource, select(a, &c, root, .own));
}

test "rust.package locked git plans a nested proc macro from the pinned tree" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const rev = "abcdef0123456789abcdef0123456789abcdef01";
    const root = ".blaze/gh/org/tool/" ++ rev;
    for ([_]S{ "app", root, root ++ "/impl" }) |folder| {
        try tmp.dir.createDirPath(t.io, try fs.path.join(a, &.{ folder, "src" }));
        try tmp.dir.writeFile(t.io, .{ .sub_path = try fs.path.join(a, &.{ folder, "src/lib.rs" }), .data = "" });
    }
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/Cargo.toml", .data =
        \\[package]
        \\name = "app"
        \\version = "0.1.0"
        \\[workspace.dependencies]
        \\alias = { package = "tool", git = "https://github.com/org/tool", tag = "v1" }
        \\[dependencies]
        \\alias = { workspace = true }
    });
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const app = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    var cache: Cache = .{ .until = null, .a = a, .io = t.io, .home = home, .src_dir = "", .index_dir = "" };
    try t.expectError(error.MissingGitPin, plan(a, &cache, app, .own));
    const lock = "[[package]]\nname = \"tool\"\nversion = \"1.0.0\"\nsource = \"git+https://github.com/org/tool?";
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/Cargo.lock", .data = lock ++ "branch=v1#" ++ rev ++ "\"\n" });
    try t.expectError(error.MissingGitPin, plan(a, &cache, app, .own));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/Cargo.lock", .data = lock ++ "tag=v1#" ++ rev ++ "\"\n" });
    try t.expectError(error.MissingRegistrySource, plan(a, &cache, app, .own));
    try tmp.dir.writeFile(t.io, .{ .sub_path = root ++ "/.blaze-fetched-ok", .data = "" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = root ++ "/Cargo.toml", .data =
        \\[package]
        \\name = "tool"
        \\version = "1.0.0"
        \\[dependencies]
        \\tool-impl = { version = "=1.0.0", path = "impl" }
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = root ++ "/impl/Cargo.toml", .data =
        \\[package]
        \\name = "tool-impl"
        \\version = "1.0.0"
        \\[lib]
        \\proc-macro = true
    });
    const units = try plan(a, &cache, app, .own);
    try t.expectEqual(3, units.len);
    try t.expect(units[0].host and units[0].target.kind == .proc_macro);
    try t.expectEqualStrings("tool-impl", units[0].package.name);
    try t.expectEqual(0, units[1].dependencies[0].unit);
    try t.expectEqualStrings("alias", units[2].dependencies[0].extern_name);
    // Its sources name files of its own repository and none of ours.
    const checkout = try tmp.dir.realPathFileAlloc(t.io, root, a);
    for (units, [_]S{ checkout, checkout, app }) |unit, dir| try t.expectEqualStrings(dir, unit.package.workspace.?);
}

test "rust.package locked git rejects checkout escapes before probing targets and workspaces" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data = "" });
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{
        "workspace = \"../other\"",
        "[lib]\npath = \"../outside.rs\"",
        "[dependencies]\nother = { path = \"../other\" }",
    }) |snippet| {
        const toml_text = try mem.concat(a, u8, &.{ "[package]\nname = \"tool\"\nversion = \"1.0.0\"\n", snippet });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = toml_text });
        try t.expectError(error.OutsideGitCheckout, ws.singleBelow(a, t.io, root, root));
    }
}

test "rust.package locked git permits links only to regular files in the same tree" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "repo/impl");
    const root = try tmp.dir.realPathFileAlloc(t.io, "repo", a);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "repo/LICENSE", .data = "example" });
    try tmp.dir.symLink(t.io, "../LICENSE", "repo/impl/LICENSE", .{});
    _ = try ws.gitPackages(a, t.io, root);

    const probe = "repo/impl/link";
    for ([_]S{ "LICENSE", "missing", "../impl", "/LICENSE" }) |target| {
        try tmp.dir.symLink(t.io, target, probe, .{});
        try t.expectError(error.UnsupportedGitEntry, ws.gitPackages(a, t.io, root));
        try tmp.dir.deleteFile(t.io, probe);
    }
    for ([_]S{ "../../LICENSE", "../impl/../LICENSE" }) |target| {
        try tmp.dir.symLink(t.io, target, probe, .{});
        try t.expectError(error.OutsideGitCheckout, ws.gitPackages(a, t.io, root));
        try tmp.dir.deleteFile(t.io, probe);
    }
    for ([_]S{ "repo/impl/Cargo.toml", "repo/impl/project.bl", "repo/impl/package.bl" }) |file| {
        try tmp.dir.symLink(t.io, "../LICENSE", file, .{});
        try t.expectError(error.UnsupportedGitEntry, ws.gitPackages(a, t.io, root));
        try tmp.dir.deleteFile(t.io, file);
    }
}

test "rust.package local file git workspace resolves members, excludes fixtures and caches offline" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_][2]S{
        .{
            "repo/Cargo.toml",
            "[workspace]\nmembers = [\"crates/*\"]\nexclude = [\"tests/fixtures\"]\n[workspace.package]\nversion = \"0.2.0\"\nedition = \"2021\"\n[workspace.dependencies]\nleaf = { path = \"crates/leaf\" }\n",
        },
        .{
            "repo/crates/leaf/Cargo.toml",
            "[package]\nname = \"leaf\"\nversion.workspace = true\nedition.workspace = true\n",
        },
        .{ "repo/crates/leaf/src/lib.rs", "pub fn val() -> i32 { 1 }\n" },
        .{
            "repo/crates/alpha/Cargo.toml",
            "[package]\nname = \"alpha\"\nversion.workspace = true\nedition.workspace = true\n[dependencies]\nleaf = { workspace = true }\n",
        },
        .{ "repo/crates/alpha/src/lib.rs", "pub fn run() -> i32 { leaf::val() }\n" },
        .{
            "repo/crates/beta/Cargo.toml",
            "[package]\nname = \"beta\"\nversion.workspace = true\nedition.workspace = true\n[lib]\nproc-macro = true\n",
        },
        .{ "repo/crates/beta/src/lib.rs", "" },
        // Excluded fixture workspace with a duplicate package name and a malformed manifest.
        .{
            "repo/tests/fixtures/broken/Cargo.toml",
            "[workspace]\nmembers = [\"crates/alpha\"]\n[workspace.package]\nversion = \"0.2.0\"\n",
        },
        .{
            "repo/tests/fixtures/broken/crates/alpha/Cargo.toml",
            "[package]\nname = \"alpha\"\nversion.workspace = true\n",
        },
        .{ "repo/tests/fixtures/broken/crates/alpha/src/lib.rs", "compile_error!(\"fixture\");\n" },
        .{ "repo/tests/fixtures/bad/Cargo.toml", "[broken" },
        .{ "app/src/lib.rs", "pub fn go() -> i32 { alpha::run() }\n" },
    }) |f| {
        try tmp.dir.createDirPath(io, fs.path.dirname(f[0]) orelse ".");
        try tmp.dir.writeFile(io, .{ .sub_path = f[0], .data = f[1] });
    }
    try tmp.dir.createDirPath(io, "home");
    const repo = try tmp.dir.realPathFileAlloc(io, "repo", a);
    const home = try tmp.dir.realPathFileAlloc(io, "home", a);
    const app = try tmp.dir.realPathFileAlloc(io, "app", a);
    var env = try t.environ.createMap(a);
    try env.put("GIT_TERMINAL_PROMPT", "0");
    try env.put("GIT_CONFIG_NOSYSTEM", "1");
    try env.put("GIT_CONFIG_GLOBAL", "/dev/null");
    for ([_][]const S{
        &.{ "git", "-c", "core.hooksPath=/dev/null", "init", "--quiet", "-b", "main", "--", repo },
        &.{ "git", "-c", "core.hooksPath=/dev/null", "-C", repo, "config", "user.email", "test@example.invalid" },
        &.{ "git", "-c", "core.hooksPath=/dev/null", "-C", repo, "config", "user.name", "Test" },
        &.{ "git", "-c", "core.hooksPath=/dev/null", "-C", repo, "add", "." },
        &.{
            "git",                  "-c",     "core.hooksPath=/dev/null",
            "-C",                   repo,     "-c",
            "commit.gpgsign=false", "commit", "--quiet",
            "-m",                   "init",
        },
    }) |argv| {
        const res = try process.run(a, io, .{ .argv = argv, .environ_map = &env });
        try t.expect(res.term == .exited and res.term.exited == 0);
    }
    const rev_res = try process.run(a, io, .{
        .argv = &.{ "git", "-C", repo, "rev-parse", "HEAD" },
        .environ_map = &env,
    });
    try t.expect(rev_res.term == .exited and rev_res.term.exited == 0);
    const rev = mem.trimEnd(u8, rev_res.stdout, "\r\n");
    const url = try fmt.allocPrint(a, "file://{s}", .{repo});
    try tmp.dir.writeFile(io, .{ .sub_path = "app/Cargo.toml", .data = try fmt.allocPrint(a,
        \\[package]
        \\name = "app"
        \\version = "0.1.0"
        \\edition = "2021"
        \\[dependencies]
        \\alpha = {{ git = "{s}", branch = "main" }}
        \\beta_alias = {{ package = "beta", git = "{s}.git", branch = "main" }}
        \\
    , .{ url, url }) });
    try tmp.dir.writeFile(io, .{ .sub_path = "app/Cargo.lock", .data = try fmt.allocPrint(a,
        \\version = 4
        \\[[package]]
        \\name = "alpha"
        \\version = "0.2.0"
        \\source = "git+{s}?branch=main#{s}"
        \\[[package]]
        \\name = "beta"
        \\version = "0.2.0"
        \\source = "git+{s}?branch=main#{s}"
        \\
    , .{ url, rev, url, rev }) });

    var offline: Cache = .{ .until = null, .a = a, .io = io, .home = home, .src_dir = "", .index_dir = "" };
    try t.expectError(error.MissingRegistrySource, plan(a, &offline, app, .own));

    var log: Io.Writer.Allocating = .init(a);
    var online: Cache = .{
        .until = null,
        .a = a,
        .io = io,
        .home = home,
        .src_dir = "",
        .index_dir = "",
        .download = .{ .allocator = a, .log = &log.writer, .env = &env },
    };
    const units = try plan(a, &online, app, .own);
    try t.expectEqual(4, units.len);
    var found_alpha = false;
    var found_beta = false;
    var found_leaf = false;
    for (units) |u| {
        if (mem.eql(u8, u.package.name, "alpha")) {
            found_alpha = true;
            try t.expect(mem.indexOf(u8, u.package.dir, "tests/fixtures") == null);
        }
        if (mem.eql(u8, u.package.name, "beta")) {
            found_beta = true;
            try t.expect(u.host and u.target.kind == .proc_macro);
        }
        if (mem.eql(u8, u.package.name, "leaf")) found_leaf = true;
    }
    try t.expect(found_alpha and found_beta and found_leaf);

    // Warm offline plan succeeds without network or git invocation.
    var cached: Cache = .{ .until = null, .a = a, .io = io, .home = home, .src_dir = "", .index_dir = "" };
    const warm = try plan(a, &cached, app, .own);
    try t.expectEqual(4, warm.len);

    // Explicit 40-char rev in Cargo.toml also plans without Cargo.lock.
    try tmp.dir.deleteFile(io, "app/Cargo.lock");
    try tmp.dir.writeFile(io, .{ .sub_path = "app/Cargo.toml", .data = try fmt.allocPrint(a,
        \\[package]
        \\name = "app"
        \\version = "0.1.0"
        \\edition = "2021"
        \\[dependencies]
        \\alpha = {{ git = "{s}", rev = "{s}" }}
        \\
    , .{ url, rev }) });
    var unlocked: Cache = .{ .until = null, .a = a, .io = io, .home = home, .src_dir = "", .index_dir = "" };
    const direct_units = try plan(a, &unlocked, app, .own);
    try t.expectEqual(3, direct_units.len);
}

test "rust.package locked git rejects ambiguous duplicates and never falls back to excluded fixtures on version mismatch" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const rev = "1111111111111111111111111111111111111111";
    const root = ".blaze/gh/org/dup/" ++ rev;
    for ([_][2]S{
        .{ root ++ "/.blaze-fetched-ok", "" },
        .{ root ++ "/Cargo.toml", "[workspace]\nmembers = [\"a\", \"b\"]\nexclude = [\"fixtures\"]\n" },
        .{ root ++ "/a/Cargo.toml", "[package]\nname = \"dup\"\nversion = \"1.0.0\"\n" },
        .{ root ++ "/a/src/lib.rs", "" },
        .{ root ++ "/b/Cargo.toml", "[package]\nname = \"dup\"\nversion = \"1.0.0\"\n" },
        .{ root ++ "/b/src/lib.rs", "" },
        .{ root ++ "/fixtures/c/Cargo.toml", "[package]\nname = \"dup\"\nversion = \"2.0.0\"\n" },
        .{ root ++ "/fixtures/c/src/lib.rs", "" },
    }) |f| {
        try tmp.dir.createDirPath(io, fs.path.dirname(f[0]) orelse ".");
        try tmp.dir.writeFile(io, .{ .sub_path = f[0], .data = f[1] });
    }
    const home = try tmp.dir.realPathFileAlloc(io, ".", a);
    var cache: Cache = .{ .until = null, .a = a, .io = io, .home = home, .src_dir = "", .index_dir = "" };
    // Two non-excluded packages with the same name and version fail loudly.
    try t.expectError(
        error.AmbiguousGitPackage,
        cache.resolveGit("https://github.com/org/dup", rev, "dup", "1.0.0", "*"),
    );
    // Version mismatch against non-excluded packages must not fall back to an excluded fixture.
    try t.expectError(
        error.GitVersionMismatch,
        cache.resolveGit("https://github.com/org/dup", rev, "dup", "2.0.0", "*"),
    );
}

test "rust.package default_features affects only the root and interacts with all_features" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var c: Cache = .{ .until = null, .a = a, .io = t.io, .src_dir = "", .index_dir = "" };
    const data =
        \\{"name":"dep","vers":"1.0.0","deps":[],"features":{"default":["dep_def"],"dep_def":[],"dep_extra":[]},"yanked":false}
    ;
    const nodef_data =
        \\{"name":"nodef","vers":"1.0.0","deps":[],"features":{"default":["n_def"],"n_def":[]},"yanked":false}
    ;
    try c.headers.put(a, "dep", try index.parse(a, data));
    try c.headers.put(a, "nodef", try index.parse(a, nodef_data));
    const root: m.Package = .{
        .name = "app",
        .version = "0.1.0",
        .deps = &.{
            .{ .package = "dep", .name = "dep", .req = "1", .default_features = true },
            .{ .package = "nodef", .name = "nodef", .req = "1", .default_features = false },
        },
        .features = &.{
            .{ .name = "default", .values = &.{"bad_default"} },
            .{ .name = "bad_default", .values = &.{} },
            .{ .name = "alt", .values = &.{} },
        },
    };
    const Case = struct {
        opts: Options,
        root_features: []const S,
        dep_features: []const S,
    };
    for ([_]Case{
        .{
            .opts = .own,
            .root_features = &.{ "bad_default", "default" },
            .dep_features = &.{ "default", "dep_def" },
        },
        .{
            .opts = .{ .host = m.machine, .target = m.machine, .default_features = false },
            .root_features = &.{},
            .dep_features = &.{ "default", "dep_def" },
        },
        .{
            .opts = .{ .host = m.machine, .target = m.machine, .default_features = false, .features = &.{"alt"} },
            .root_features = &.{"alt"},
            .dep_features = &.{ "default", "dep_def" },
        },
        .{
            .opts = .{ .host = m.machine, .target = m.machine, .all_features = true },
            .root_features = &.{ "alt", "bad_default", "default" },
            .dep_features = &.{ "default", "dep_def" },
        },
        .{
            .opts = .{ .host = m.machine, .target = m.machine, .default_features = false, .all_features = true },
            .root_features = &.{ "alt", "bad_default", "default" },
            .dep_features = &.{ "default", "dep_def" },
        },
        .{
            .opts = .{
                .host = m.machine,
                .target = m.machine,
                .default_features = false,
                .all_features = true,
                .features = &.{"dep/dep_extra"},
            },
            .root_features = &.{ "alt", "bad_default", "default" },
            .dep_features = &.{ "default", "dep_def", "dep_extra" },
        },
    }) |case| {
        const nodes = try resolve(a, Historical{ .c = &c }, .{ .roots = &.{root}, .opts = case.opts });
        try t.expectEqual(3, nodes.len);
        try t.expectEqualDeep(case.root_features, nodes[0].features);
        try t.expectEqualDeep(case.dep_features, nodes[1].features);
        // A dependency with default_features = false stays without defaults even under root --all-features.
        try t.expectEqualDeep(@as([]const S, &.{}), nodes[2].features);
    }
    var clash: S = "";
    try t.expectError(
        error.UnknownFeature,
        resolve(a, Historical{ .c = &c }, .{
            .roots = &.{root},
            .opts = .{ .host = m.machine, .target = m.machine, .all_features = true, .features = &.{"absent"} },
            .clash = &clash,
        }),
    );
}

test "rust.package local file git project.bl workspace resolves sibling deps, editions, features and locks" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_][2]S{
        .{
            "repo/project.bl",
            "name: \"kit\", packages: (hash: (features: [\"fast\"])), older: (\"2024\": [\"crypto\", \"hash\"])",
        },
        .{ "repo/packages/hash/package.bl", "features: (fast: [])" },
        .{ "repo/packages/hash/src/lib.bl", "pub fn sum() -> i32 { 40 }\n" },
        // Empty source file named project.bl inside src/ must not be treated as a workspace manifest.
        .{ "repo/packages/hash/src/project.bl", "" },
        .{ "repo/packages/helper/src/lib.rs", "pub fn two() -> i32 { 2 }\n" },
        .{
            "repo/packages/crypto/src/lib.bl",
            "mod project; pub fn val() -> i32 { kit_hash::sum() + helper::two() + dual::dual() }\n",
        },
        .{ "repo/packages/crypto/src/project.bl", "pub fn ignored() {}\n" },
        .{ "repo/packages/modern/src/lib.bl", "pub fn fresh() -> i32 { 7 }\n" },
        .{ "repo/packages/binonly/src/main.bl", "fn main() {}\n" },
        // Hybrid member with Cargo.toml keeps Cargo precedence without duplicating into AmbiguousGitPackage.
        .{
            "repo/packages/dual/Cargo.toml",
            "[package]\nname = \"dual\"\nversion = \"1.2.3\"\nedition = \"2021\"\n[features]\ndefault = [\"keep\"]\nkeep = []\n",
        },
        .{ "repo/packages/dual/src/lib.rs", "pub fn dual() -> i32 { 9 }\n" },
        // Cargo package with hyphen blocks project.bl short alias with underscore, while full name stays available.
        .{ "repo/crates/Cargo.toml", "[workspace]\nmembers = [\"foo-bar\"]\n" },
        .{
            "repo/crates/foo-bar/Cargo.toml",
            "[package]\nname = \"foo-bar\"\nversion = \"0.5.0\"\nedition = \"2021\"\n",
        },
        .{ "repo/crates/foo-bar/src/lib.rs", "pub fn cargo_ver() -> i32 { 5 }\n" },
        .{ "repo/packages/foo_bar/src/lib.bl", "pub fn proj_ver() -> i32 { 6 }\n" },
        // Nested project.bl workspace in a subdirectory.
        .{ "repo/sub/project.bl", "name: \"nested\"" },
        .{ "repo/sub/packages/util/src/lib.bl", "pub fn tag() -> i32 { 1 }\n" },
        // Ignored vendor/ directory must not expose nested project.bl packages.
        .{ "repo/vendor/hidden/project.bl", "name: \"vend\"" },
        .{ "repo/vendor/hidden/src/lib.bl", "pub fn nope() -> i32 { 0 }\n" },
        .{
            "app/src/main.bl",
            "fn main() { let _ = crypto::val() + util::tag() + kit_modern::fresh() + dual::dual(); }\n",
        },
        .{ "cargo_app/src/lib.rs", "pub fn go() -> i32 { crypto::val() }\n" },
    }) |f| {
        try tmp.dir.createDirPath(io, fs.path.dirname(f[0]) orelse ".");
        try tmp.dir.writeFile(io, .{ .sub_path = f[0], .data = f[1] });
    }
    try tmp.dir.createDirPath(io, "home");
    const repo = try tmp.dir.realPathFileAlloc(io, "repo", a);
    const home = try tmp.dir.realPathFileAlloc(io, "home", a);
    const app = try tmp.dir.realPathFileAlloc(io, "app", a);
    const cargo_app = try tmp.dir.realPathFileAlloc(io, "cargo_app", a);
    var env = try t.environ.createMap(a);
    try env.put("GIT_TERMINAL_PROMPT", "0");
    try env.put("GIT_CONFIG_NOSYSTEM", "1");
    try env.put("GIT_CONFIG_GLOBAL", "/dev/null");
    for ([_][]const S{
        &.{ "git", "-c", "core.hooksPath=/dev/null", "init", "--quiet", "-b", "main", "--", repo },
        &.{ "git", "-c", "core.hooksPath=/dev/null", "-C", repo, "config", "user.email", "test@example.invalid" },
        &.{ "git", "-c", "core.hooksPath=/dev/null", "-C", repo, "config", "user.name", "Test" },
        &.{ "git", "-c", "core.hooksPath=/dev/null", "-C", repo, "add", "." },
        &.{
            "git",                  "-c",     "core.hooksPath=/dev/null",
            "-C",                   repo,     "-c",
            "commit.gpgsign=false", "commit", "--quiet",
            "-m",                   "init",
        },
    }) |argv| {
        const res = try process.run(a, io, .{ .argv = argv, .environ_map = &env });
        try t.expect(res.term == .exited and res.term.exited == 0);
    }
    const rev_res = try process.run(a, io, .{
        .argv = &.{ "git", "-C", repo, "rev-parse", "HEAD" },
        .environ_map = &env,
    });
    try t.expect(rev_res.term == .exited and rev_res.term.exited == 0);
    const rev = mem.trimEnd(u8, rev_res.stdout, "\r\n");
    const url = try fmt.allocPrint(a, "file://{s}", .{repo});
    const spec = try fmt.allocPrint(a, "git+{s}#{s}", .{ url, rev });
    try tmp.dir.writeFile(io, .{ .sub_path = "app/project.bl", .data = try fmt.allocPrint(
        a,
        "uses: (crypto: \"{s}\", util: \"{s}\", \"kit-modern\": \"{s}\", dual: \"{s}\")",
        .{ spec, spec, spec, spec },
    ) });

    var offline: Cache = .{ .until = null, .a = a, .io = io, .home = home, .src_dir = "", .index_dir = "" };
    try t.expectError(error.MissingRegistrySource, updateLock(a, &offline, app));

    var log: Io.Writer.Allocating = .init(a);
    var online: Cache = .{
        .until = null,
        .a = a,
        .io = io,
        .home = home,
        .src_dir = "",
        .index_dir = "",
        .download = .{ .allocator = a, .log = &log.writer, .env = &env },
    };
    try updateLock(a, &online, app);
    const lock_bytes = try tmp.dir.readFileAlloc(io, "app/blaze.lock", a, .limited(1 << 20));
    // Direct and transitive workspace siblings from the Git checkout all carry the pinned Git spec.
    for ([_]S{ "kit-crypto", "kit-hash", "kit-helper", "kit-modern", "nested-util", "dual" }) |pkg_name| {
        const needle = try fmt.allocPrint(a, "{s} {s} ", .{ pkg_name, spec });
        try t.expect(mem.indexOf(u8, lock_bytes, needle) != null);
    }
    // Ignored vendor/ project.bl and binary-only members are not exposed as Git library packages.
    try t.expectError(error.MissingGitPackage, online.resolveGit(url, rev, "vend", "", "*"));
    try t.expectError(error.MissingGitPackage, online.resolveGit(url, rev, "binonly", "", "*"));
    // Normalized Cargo primary name `foo-bar` blocks `foo_bar` short alias; full `kit-foo_bar` stays addressable.
    try t.expectError(error.MissingGitPackage, online.resolveGit(url, rev, "foo_bar", "", "*"));
    const proj_foobar = try online.resolveGit(url, rev, "kit-foo_bar", "", "*");
    try t.expect(mem.endsWith(u8, proj_foobar, "/packages/foo_bar"));

    // Warm offline plan succeeds with exact editions, features, and extern crate names.
    var cached: Cache = .{ .until = null, .a = a, .io = io, .home = home, .src_dir = "", .index_dir = "" };
    const units = try plan(a, &cached, app, .own);
    try t.expectEqual(7, units.len);
    var saw_crypto = false;
    var saw_hash = false;
    var saw_modern = false;
    var saw_dual = false;
    for (units) |u| {
        if (mem.eql(u8, u.package.name, "kit-crypto")) {
            saw_crypto = true;
            try t.expectEqual(m.Edition.rust2024, u.edition);
            try t.expectEqual(m.Overflowing.capped, u.package.overflowing);
        } else if (mem.eql(u8, u.package.name, "kit-hash")) {
            saw_hash = true;
            try t.expectEqual(m.Edition.rust2024, u.edition);
            try t.expectEqualDeep(@as([]const S, &.{"fast"}), u.features);
        } else if (mem.eql(u8, u.package.name, "kit-modern")) {
            saw_modern = true;
            try t.expectEqual(m.Edition.blaze2027, u.edition);
        } else if (mem.eql(u8, u.package.name, "dual")) {
            saw_dual = true;
            try t.expectEqualStrings("1.2.3", u.package.version);
            try t.expectEqual(m.Edition.rust2021, u.edition);
            try t.expectEqualDeep(@as([]const S, &.{ "default", "keep" }), u.features);
        }
    }
    try t.expect(saw_crypto and saw_hash and saw_modern and saw_dual);

    // Cargo consumer can depend on a project.bl package by its short alias with an explicit commit rev.
    try tmp.dir.writeFile(io, .{ .sub_path = "cargo_app/Cargo.toml", .data = try fmt.allocPrint(a,
        \\[package]
        \\name = "cargo-app"
        \\version = "0.1.0"
        \\edition = "2024"
        \\[dependencies]
        \\crypto = {{ git = "{s}", rev = "{s}" }}
        \\
    , .{ url, rev }) });
    var cargo_cache: Cache = .{ .until = null, .a = a, .io = io, .home = home, .src_dir = "", .index_dir = "" };
    const cargo_units = try plan(a, &cargo_cache, cargo_app, .own);
    try t.expectEqual(5, cargo_units.len);
    for (cargo_units) |u| {
        if (mem.eql(u8, u.package.name, "kit-hash")) {
            try t.expectEqualDeep(@as([]const S, &.{"fast"}), u.features);
        } else if (mem.eql(u8, u.package.name, "dual")) {
            try t.expectEqualDeep(@as([]const S, &.{ "default", "keep" }), u.features);
        }
    }
    const root_unit = cargo_units[cargo_units.len - 1];
    try t.expectEqualStrings("cargo_app", root_unit.crate_name);
    try t.expectEqual(1, root_unit.dependencies.len);
    try t.expectEqualStrings("crypto", root_unit.dependencies[0].extern_name);

    // Unnamed root project.bl package does not expose the checkout directory's commit hash as a package name.
    try tmp.dir.createDirPath(io, "unnamed/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "unnamed/project.bl", .data = "" });
    try tmp.dir.writeFile(io, .{ .sub_path = "unnamed/src/lib.bl", .data = "pub fn x() {}\n" });
    const unnamed_root = try tmp.dir.realPathFileAlloc(io, "unnamed", a);
    const unnamed_pkgs = try ws.gitPackages(a, io, unnamed_root);
    try t.expectEqual(0, unnamed_pkgs.count());
    try t.expect((try project.fromOutsideBelow(&cargo_cache, unnamed_root, unnamed_root)) == null);

    // Reusing one Cache across projects with different Git URL spellings keeps each project's own lock spec.
    try tmp.dir.createDirPath(io, "app2/src");
    const alt_spec = try fmt.allocPrint(a, "git+{s}.git#{s}", .{ url, rev });
    try tmp.dir.writeFile(io, .{
        .sub_path = "app2/project.bl",
        .data = try fmt.allocPrint(a, "uses: (crypto: \"{s}\")", .{alt_spec}),
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "app2/src/main.bl", .data = "fn main() { let _ = crypto::val(); }\n" });
    const app2 = try tmp.dir.realPathFileAlloc(io, "app2", a);
    try updateLock(a, &online, app2);
    const lock2 = try tmp.dir.readFileAlloc(io, "app2/blaze.lock", a, .limited(1 << 20));
    try t.expect(mem.indexOf(u8, lock2, try fmt.allocPrint(a, "kit-hash {s} ", .{alt_spec})) != null);
    try t.expect(mem.indexOf(u8, lock2, try fmt.allocPrint(a, "kit-hash {s} ", .{spec})) == null);

    // Bounded project.bl loading refuses checkout escapes via dir or `path:` uses.
    try tmp.dir.createDirPath(io, "escape/sub/src");
    try tmp.dir.createDirPath(io, "outside/src");
    try tmp.dir.writeFile(io, .{
        .sub_path = "outside/Cargo.toml",
        .data = "[package]\nname='out'\nversion='1.0.0'\n",
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "outside/src/lib.rs", .data = "" });
    const outside_dir = try tmp.dir.realPathFileAlloc(io, "outside", a);
    try tmp.dir.writeFile(io, .{
        .sub_path = "escape/project.bl",
        .data = try fmt.allocPrint(a, "uses: (out: \"path:{s}\")", .{outside_dir}),
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "escape/sub/src/lib.bl", .data = "pub fn x() { out::y(); }\n" });
    const escape_root = try tmp.dir.realPathFileAlloc(io, "escape", a);
    const escape_sub = try tmp.dir.realPathFileAlloc(io, "escape/sub", a);
    var esc_cache: Cache = .{ .until = null, .a = a, .io = io, .src_dir = "", .index_dir = "" };
    // Even after an unbounded load caches the project provider, a bounded Git load must still enforce `limit`.
    const unbounded = (try project.fromOutside(&esc_cache, escape_sub)).?;
    try t.expectEqualStrings("sub", unbounded.name);
    try t.expectError(error.OutsideGitCheckout, project.fromOutsideBelow(&esc_cache, outside_dir, escape_root));
    try t.expectError(error.OutsideGitCheckout, project.fromOutsideBelow(&esc_cache, escape_sub, escape_root));
}
