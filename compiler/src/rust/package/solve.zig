const std = @import("std");
const m = @import("model.zig");
const A = std.mem.Allocator;
const S = m.S;
const sv = @import("semver.zig");
const Record = @import("index.zig").Record;
const Lock = @import("lock.zig").Lock;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const mem = std.mem;
pub const Inputs = struct {
    roots: []const m.Package,
    patches: []const m.Patch = &.{},
    opts: m.Options = .own,
    lock: Lock = .{},
    cutoff: ?S = null,
    together: ?*const m.Together = null,
    /// Set where no version of a package serves all: who asked last, and what the others got. Also set to the feature
    /// that a package does not have.
    clash: ?*S = null,
};
const State = struct {
    p: m.Package,
    host: bool,
    root: bool = false,
    peer: ?usize = null,
    defaults: bool = false,
    queued: bool = false,
    requested: std.StringArrayHashMapUnmanaged(void) = .empty,
    enabled: []const S = &.{},
    edges: ArrayList(m.Edge) = .empty,
    choice: ?usize = null,
    git_source: ?S = null,
};
const Selection = struct { v: sv.Version, id: usize };
const Decision = struct { skip: usize = 0, more: bool = false };

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

fn newer(x: S, y: S) !bool {
    var a = mem.splitScalar(u8, x, '.');
    var b = mem.splitScalar(u8, y, '.');
    for (0..3) |_| {
        const l = try fmt.parseInt(u64, a.next() orelse "0", 10);
        const r = try fmt.parseInt(u64, b.next() orelse "0", 10);
        if (l != r) return l > r;
    }
    return false;
}

const LocalKey = struct {
    dir: S,
    git_source: ?S = null,

    pub fn hash(_: Context, k: LocalKey) u64 {
        const h = std.hash.Wyhash.hash(0, k.dir);
        return if (k.git_source) |src| std.hash.Wyhash.hash(h, src) else h;
    }

    pub fn eql(_: Context, a: LocalKey, b: LocalKey) bool {
        if (!eq(a.dir, b.dir)) return false;
        if (a.git_source == null and b.git_source == null) return true;
        if (a.git_source == null or b.git_source == null) return false;
        return eq(a.git_source.?, b.git_source.?);
    }

    const Context = struct {
        pub const hash = LocalKey.hash;
        pub const eql = LocalKey.eql;
    };
};

const Solver = struct {
    a: A,
    in: Inputs,
    decisions: *ArrayList(Decision),
    next: usize = 0,
    nodes: ArrayList(State) = .empty,
    queue: ArrayList(usize) = .empty,
    locals: std.HashMapUnmanaged(LocalKey, usize, LocalKey.Context, 80) = .empty,
    registry: std.StringHashMapUnmanaged(ArrayList(Selection)) = .empty,
    links: std.StringHashMapUnmanaged(usize) = .empty,
    conflict: ArrayList(usize) = .empty,

    fn enqueue(s: *Solver, id: usize) !void {
        if (s.nodes.items[id].queued) return;
        s.nodes.items[id].queued = true;
        try s.queue.append(s.a, id);
    }

    fn request(s: *Solver, id: usize, fs: []const S, defaults: bool) !void {
        const n = &s.nodes.items[id];
        var changed = defaults and !n.defaults;
        n.defaults = n.defaults or defaults;
        for (fs) |f| {
            if (!(try n.requested.getOrPut(s.a, f)).found_existing) {
                changed = true;
            }
        }
        if (changed) try s.enqueue(id);
    }

    fn proc(p: m.Package) bool {
        for (p.targets) |t| if (t.kind == .proc_macro) return true;
        return false;
    }

    fn add(s: *Solver, p: m.Package, host: bool, root: bool, choice: ?usize, git_source: ?S) !usize {
        const id = s.nodes.items.len;
        try s.nodes.append(s.a, .{
            .p = p,
            .host = host or proc(p),
            .root = root,
            .choice = choice,
            .git_source = git_source,
        });
        if (p.links) |link| {
            const e = try s.links.getOrPut(s.a, link);
            if (e.found_existing) {
                try s.conflict.appendSlice(s.a, &.{ id, e.value_ptr.* });
                return error.LinksConflict;
            }
            e.value_ptr.* = id;
        }
        try s.enqueue(id);
        try s.unite(id);
        return id;
    }

    fn unite(s: *Solver, id: usize) !void {
        const all = s.in.together orelse return;
        const p = s.nodes.items[id].p;
        if (all.get(try fmt.allocPrint(s.a, "{s}-{s}", .{ p.name, p.version }))) |features| {
            try s.request(id, features, false);
        }
    }

    fn domain(s: *Solver, id: usize, host: bool) !usize {
        const n = s.nodes.items[id];
        if (n.host == host or proc(n.p)) return id;
        if (n.peer) |i| return i;
        const other = s.nodes.items.len;
        s.nodes.items[id].peer = other;
        try s.nodes.append(s.a, .{
            .p = n.p,
            .host = host,
            .peer = id,
            .choice = n.choice,
            .git_source = n.git_source,
        });
        try s.enqueue(other);
        try s.unite(other);
        if (s.in.roots[0].resolver == 1) try s.request(other, n.requested.keys(), n.defaults);
        return other;
    }

    /// Whether somebody else maintains the package in a folder that `parent` asks for with `d`. A path that an outside
    /// package writes leads to another one of its author's. A `[patch]` of the user is no path of `d`: it puts the
    /// user's own package there, whoever asks for it.
    fn outside(d: m.Dep, parent: m.Package) bool {
        return d.git != null or d.fetched or (d.path != null and parent.lints == .capped);
    }

    fn choose(s: *Solver, provider: anytype, parent: usize, d: m.Dep, host: bool) !usize {
        const req = try sv.Req.parse(d.req);
        var path = d.path;
        // Intra-repository path dependencies inside a Git checkout share their parent's Cargo.lock Git source.
        var git_source: ?S = if (d.path != null) s.nodes.items[parent].git_source else null;
        if (d.git) |source| {
            if (comptime !std.meta.hasMethod(@TypeOf(provider), "git")) return error.UnsupportedGitDependency;
            const pin = try s.in.lock.gitPin(d.package, source);
            git_source = pin.source;
            path = try provider.git(pin, d.req);
        }
        if (path == null) {
            for (s.in.patches) |patch| {
                if (!eq(patch.package, d.package)) continue;
                // Aliases can supply multiple patches for one package. Never silently
                // substitute a local or registry version for an unresolved Git source.
                switch (patch.source) {
                    .git => return error.UnsupportedPatchSource,
                    .path => |dir| if (path == null) {
                        const p = try provider.local(dir);
                        if (req.matches(try sv.Version.parse(p.version))) path = p.dir;
                    },
                }
            }
        }
        if (path) |dir| {
            const key: LocalKey = .{ .dir = dir, .git_source = git_source };
            const id = s.locals.get(key) orelse blk: {
                var p = try provider.local(dir);
                if (outside(d, s.nodes.items[parent].p)) p.lints = .capped;
                const i = try s.add(p, host, false, null, git_source);
                try s.locals.put(s.a, key, i);
                break :blk i;
            };
            const p = s.nodes.items[id].p;
            const name_ok = eq(p.name, d.package) or (p.alias != null and eq(p.alias.?, d.package));
            if (!name_ok or (!eq(d.req, "*") and !req.matches(try sv.Version.parse(p.version)))) {
                return error.PathVersionMismatch;
            }
            return s.domain(id, host);
        }
        const entry = try s.registry.getOrPut(s.a, d.package);
        if (!entry.found_existing) entry.value_ptr.* = .empty;
        const selected = entry.value_ptr;
        const from_state = s.nodes.items[parent];
        const from = from_state.p;
        const from_is_registry = from_state.choice != null;
        var reuse: ?usize = null;
        for (selected.items) |prev| {
            if (req.matches(prev.v)) {
                reuse = prev.id;
                if (s.in.lock.edgeFor(
                    from.name,
                    from.version,
                    from_state.git_source,
                    from_is_registry,
                    d.package,
                    s.nodes.items[prev.id].p.version,
                )) {
                    return s.domain(prev.id, host);
                }
            }
        }
        if (reuse != null and s.in.lock.registry.count() == 0) return s.domain(reuse.?, host);
        const records = try provider.records(d.package);
        const idx = s.next;
        if (idx == s.decisions.items.len) try s.decisions.append(s.a, .{});
        const decision = &s.decisions.items[idx];
        var skip = decision.skip;
        var best: ?Record = null;
        const root = s.in.roots[0];
        const msrv = if (root.resolver == 3) root.rust_version else null;
        const start: usize = if (s.in.lock.registry.count() == 0) 2 else 0;
        decision.more = false;
        passes: for (start..4) |pass| {
            if (pass == 3 and msrv == null) break;
            if (pass > 0 and reuse != null) break;
            // Once a preferred edge is known, any eligible lower priority
            // candidate suffices to establish that backtracking is possible.
            var later = false;
            candidates: for (records) |r| {
                if (s.in.cutoff) |date| {
                    if (mem.order(u8, r.pubtime orelse return error.UnknownPublication, date) == .gt) continue;
                }
                if (!req.matches(r.version)) continue;
                const locked = s.in.lock.contains(d.package, r.text);
                if (r.yanked and !locked) continue;
                const score: usize = if (locked)
                    (if (s.in.lock.edgeFor(
                        from.name,
                        from.version,
                        from_state.git_source,
                        from_is_registry,
                        d.package,
                        r.text,
                    )) @as(usize, 0) else @as(usize, 1))
                else if (msrv != null and r.rust_version != null and try newer(r.rust_version.?, msrv.?))
                    @as(usize, 3)
                else
                    2;
                if (score < pass or (score > pass and reuse != null)) continue;
                for (selected.items) |prev| if (prev.v.compatible(r.version)) continue :candidates;
                if (score > pass) {
                    later = true;
                    if (best != null) {
                        decision.more = true;
                        break :passes;
                    }
                    continue;
                }
                if (skip != 0) {
                    skip -= 1;
                    continue;
                }
                if (best != null) {
                    decision.more = true;
                    break :passes;
                }
                best = r;
                if (later) {
                    decision.more = true;
                    break :passes;
                }
            }
            if (best != null or !later) break;
        }
        const r = best orelse {
            if (reuse) |id| return s.domain(id, host);
            for (selected.items) |prev| try s.conflict.append(s.a, prev.id);
            if (s.in.clash) |to| {
                var out: std.Io.Writer.Allocating = .init(s.a);
                out.writer.print("{s} {s} needs {s} {s}, which no version chosen for another package is:", .{
                    from.name,
                    from.version,
                    d.package,
                    d.req,
                }) catch return error.OutOfMemory;
                for (selected.items) |prev| {
                    out.writer.print(" {s}", .{s.nodes.items[prev.id].p.version}) catch return error.OutOfMemory;
                }
                to.* = out.written();
            }
            return error.VersionConflict;
        };
        s.next += 1;
        var p = try provider.registry(d.package, r);
        p.lints = .capped;
        if (!eq(p.name, d.package) or !eq(p.version, r.text)) return error.RegistryMismatch;
        const id = try s.add(p, host, false, idx, null);
        try selected.append(s.a, .{ .v = r.version, .id = id });
        return id;
    }

    fn run(s: *Solver, provider: anytype) ![]m.Node {
        const opts = s.in.opts;
        for (s.in.roots) |root| {
            const id = try s.add(root, false, true, null, null);
            try s.locals.put(s.a, .{ .dir = root.dir }, id);
            if (opts.all_features) {
                try s.request(id, try @import("features.zig").every(s.a, root), opts.default_features);
            }
            if (!opts.all_features or opts.features.len != 0) {
                try s.request(id, opts.features, opts.default_features);
            }
        }
        var at: usize = 0;
        while (at < s.queue.items.len) : (at += 1) {
            const id = s.queue.items[at];
            s.nodes.items[id].queued = false;
            const n = s.nodes.items[id];
            var unknown: S = "";
            const exp = @import("features.zig").expand(
                s.a,
                n.p,
                n.requested.keys(),
                n.defaults,
                n.root and opts.testing,
                &unknown,
            ) catch |err| {
                if (err == error.UnknownFeature) {
                    if (s.in.clash) |to| {
                        to.* = try fmt.allocPrint(s.a, "{s} {s} has no feature {s}", .{
                            n.p.name,
                            n.p.version,
                            unknown,
                        });
                    }
                }
                try s.conflict.append(s.a, id);
                return err;
            };
            s.nodes.items[id].enabled = exp.features;
            var edges: ArrayList(m.Edge) = .empty;
            try edges.ensureTotalCapacity(s.a, exp.requests.len);
            var active: ArrayList(m.Request) = .empty;
            try active.ensureTotalCapacity(s.a, exp.requests.len);
            for (exp.requests) |r| {
                const d = n.p.deps[r.dep];
                const host = n.host or d.kind == .build;
                if (d.target) |expr| {
                    if (!try @import("cfg.zig").matches(
                        expr,
                        if (host) opts.host else opts.target,
                        if (host) .host else .target,
                    )) {
                        continue;
                    }
                }
                active.appendAssumeCapacity(r);
            }
            try provider.prepare(s.a, n.p.deps, active.items, s.in.patches);
            for (active.items) |r| {
                const d = n.p.deps[r.dep];
                const host = n.host or d.kind == .build;
                const child = s.choose(provider, id, d, host) catch |err| {
                    try s.conflict.append(s.a, id);
                    return err;
                };
                edges.appendAssumeCapacity(.{ .dep = r.dep, .node = child });
                s.nodes.items[id].edges = edges;
                try s.request(child, r.features, d.default_features);
                if (s.in.roots[0].resolver == 1) {
                    if (s.nodes.items[child].peer) |peer| try s.request(peer, r.features, d.default_features);
                }
            }
        }
        const out = try s.a.alloc(m.Node, s.nodes.items.len);
        for (out, s.nodes.items) |*o, n| {
            o.* = .{ .pkg = n.p, .root = n.root, .host = n.host, .features = n.enabled, .edges = n.edges.items };
        }
        return out;
    }

    // Only decisions feeding the conflicting packages can change their requirements.
    // Learn the exhausted prefix and jump past unrelated branches.
    fn retry(s: *Solver) !bool {
        const parents = try s.a.alloc(ArrayList(usize), s.nodes.items.len);
        @memset(parents, .empty);
        for (s.nodes.items, 0..) |n, i| {
            for (n.edges.items) |e| try parents[e.node].append(s.a, i);
            if (n.peer) |j| try parents[j].append(s.a, i);
        }
        const seen = try s.a.alloc(bool, parents.len);
        @memset(seen, false);
        var end: usize = 0;
        while (s.conflict.pop()) |id| {
            if (seen[id]) continue;
            seen[id] = true;
            if (s.nodes.items[id].choice) |k| {
                if (s.decisions.items[k].more) {
                    end = @max(end, k + 1);
                }
            }
            try s.conflict.appendSlice(s.a, parents[id].items);
        }
        if (end == 0) return false;
        s.decisions.shrinkRetainingCapacity(end);
        s.decisions.items[end - 1].skip += 1;
        return true;
    }
};

pub fn resolve(a: A, provider: anytype, in: Inputs) ![]m.Node {
    if (in.roots.len == 0) return error.EmptyWorkspace;
    var decisions: ArrayList(Decision) = .empty;
    for (0..256) |_| {
        var s: Solver = .{ .a = a, .in = in, .decisions = &decisions };
        return s.run(provider) catch |err| switch (err) {
            error.UnknownFeature, error.VersionConflict, error.LinksConflict => {
                if (try s.retry()) continue;
                return err;
            },
            else => return err,
        };
    }
    return error.ResolutionBudget;
}

test "rust.package the lints of a user's own patch are heard, whoever asks for the package" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const Shelf = struct {
        const only: Record = .{
            .version = sv.Version.parse("1.0.0") catch unreachable,
            .text = "1.0.0",
            .yanked = false,
            .line = "",
        };

        fn package(name: S, needs: []const m.Dep) m.Package {
            return .{ .name = name, .version = "1.0.0", .deps = needs, .dir = name };
        }

        pub fn local(_: @This(), dir: S) !m.Package {
            return package(dir, &.{});
        }

        pub fn records(_: @This(), _: S) ![]const Record {
            return &.{only};
        }

        pub fn registry(_: @This(), name: S, _: Record) !m.Package {
            return package(name, &.{.{ .name = "inner", .package = "inner", .req = "1" }});
        }

        pub fn prepare(_: @This(), _: A, _: []const m.Dep, _: []const m.Request, _: []const m.Patch) !void {}
    };
    const app = Shelf.package("app", &.{.{ .name = "outer", .package = "outer", .req = "1" }});
    const nodes = try resolve(arena.allocator(), Shelf{}, .{
        .roots = &.{app},
        .patches = &.{.{ .package = "inner", .source = .{ .path = "inner" } }},
    });
    try t.expectEqual(3, nodes.len);
    for (nodes, [_]S{ "app", "outer", "inner" }, [_]std.meta.Tag(m.Lints){ .ruled, .capped, .ruled }) |n, name, lints| {
        try t.expectEqualStrings(name, n.pkg.name);
        try t.expectEqual(lints, std.meta.activeTag(n.pkg.lints));
    }
}
