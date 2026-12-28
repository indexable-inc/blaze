const std = @import("std");
const m = @import("model.zig");
const A = std.mem.Allocator;
const S = m.S;
const sv = @import("semver.zig");
const failure = @import("failure.zig");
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
    /// Set to what an error is about: the packages, and what one wants of the other.
    clash: ?*S = null,
    /// When to give up.
    tries: u32 = 1 << 14,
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
    /// Every node that had an edge to this one, also if that now leads to another version. What it asked for stays.
    parents: ArrayList(usize) = .empty,
    choice: ?usize = null,
    git_source: ?S = null,
};
const Selection = struct { v: sv.Version, id: usize };
const Decision = struct {
    /// How many versions failed before this one.
    skip: usize = 0,
    more: bool = false,
    package: S = "",
    /// For each choice before this one, whether a version that failed here did so because of it.
    blamed: []bool = &.{},
};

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
    /// Holds one try.
    a: A,
    /// Holds what the next try has to know.
    keep: A,
    in: Inputs,
    decisions: *ArrayList(Decision),
    next: usize = 0,
    nodes: ArrayList(State) = .empty,
    queue: ArrayList(usize) = .empty,
    locals: std.HashMapUnmanaged(LocalKey, usize, LocalKey.Context, 80) = .empty,
    registry: std.StringHashMapUnmanaged(ArrayList(Selection)) = .empty,
    links: std.StringHashMapUnmanaged(usize) = .empty,
    conflict: ArrayList(usize) = .empty,

    /// Says what `err` is about, if what raised it did not.
    fn about(s: *Solver, err: anyerror, comptime format: S, args: anytype) anyerror {
        const to = s.in.clash orelse return err;
        if (to.len == 0) to.* = fmt.allocPrint(s.a, format, args) catch |full| return full;
        return err;
    }

    const Lost = struct { v: sv.Version, text: S };

    /// The newest pin of `name` that fits here and that the index of this machine lacks.
    fn lost(s: *const Solver, name: S, req: sv.Req, records: []const Record) ?Lost {
        if (!s.in.lock.only) return null;
        const selected = s.registry.get(name).?.items;
        var found: ?Lost = null;
        var ids = s.in.lock.registry.keyIterator();
        pins: while (ids.next()) |id| {
            if (!eq(id.name, name)) continue;
            const version = Lock.unknown(id.version, records) orelse continue;
            if (!req.matches(version) or (found != null and version.order(found.?.v) != .gt)) continue;
            for (selected) |prev| if (prev.v.compatible(version)) continue :pins;
            found = .{ .v = version, .text = id.version };
        }
        return found;
    }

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
                const other = s.nodes.items[e.value_ptr.*].p;
                return s.about(error.LinksConflict, "{s} {s} and {s} {s} both link {s}, and only one package may", .{
                    other.name, other.version, p.name, p.version, link,
                });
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
                const found = try provider.local(dir);
                if (comptime std.meta.hasMethod(@TypeOf(provider), "allows")) {
                    if (!provider.allows(&s.in.lock, found)) {
                        const text = "{s} {s} needs {s}, which blaze.lock does not pin as it is at {s}";
                        return s.about(error.VersionConflict, text, .{
                            s.nodes.items[parent].p.name, s.nodes.items[parent].p.version, found.name, dir,
                        });
                    }
                }
                const i = try s.add(found, host, false, null, git_source);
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
        const records = if (s.in.lock.allows(d.package)) try provider.records(d.package) else &.{};
        const idx = s.next;
        if (idx == s.decisions.items.len) try s.decisions.append(s.keep, .{});
        const decision = &s.decisions.items[idx];
        var skip = decision.skip;
        var best: ?Record = null;
        const root = s.in.roots[0];
        const msrv = if (root.resolver == 3) root.rust_version else null;
        const start: usize = if (s.in.lock.registry.count() == 0) 2 else 0;
        decision.more = false;
        decision.package = d.package;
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
                if (s.in.lock.only and !locked) continue;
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
        if (best == null) if (reuse) |id| return s.domain(id, host);
        const gone = s.lost(d.package, req, records);
        if (gone) |pin| {
            if (best == null or pin.v.order(best.?.version) == .gt) {
                const text = "{s} {s} needs {s} {s}, and this machine does not have the {s} that blaze.lock pins";
                return s.about(error.MissingIndex, text, .{ from.name, from.version, d.package, d.req, pin.text });
            }
        }
        const r = best orelse {
            for (selected.items) |prev| try s.conflict.append(s.a, prev.id);
            const chosen = try s.a.alloc(S, selected.items.len);
            for (selected.items, chosen) |prev, *text| text.* = s.nodes.items[prev.id].p.version;
            return s.about(error.VersionConflict, "{s} {s} needs {s} {s}, {s}{s}", .{
                from.name,
                from.version,
                d.package,
                d.req,
                if (chosen.len != 0)
                    "which no version chosen for another package is: "
                else if (s.in.lock.only)
                    "and blaze.lock pins no version that fits"
                else
                    "and no version fits",
                try mem.join(s.a, " ", chosen),
            });
        };
        // A pin that is not here can also come after this one.
        decision.more = decision.more or gone != null;
        s.next += 1;
        const p = try provider.registry(d.package, r);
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
                try s.conflict.append(s.a, id);
                return s.about(err, "{s} {s}{s}{s}", .{
                    n.p.name,
                    n.p.version,
                    if (err == error.UnknownFeature) " has no feature " else "",
                    unknown,
                });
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
                    const holds = @import("cfg.zig").matches(
                        expr,
                        if (host) opts.host else opts.target,
                        if (host) .host else .target,
                    ) catch |err| {
                        try s.conflict.append(s.a, id);
                        return s.about(err, "{s} {s} has the condition {s}", .{ n.p.name, n.p.version, expr });
                    };
                    if (!holds) continue;
                }
                active.appendAssumeCapacity(r);
            }
            try provider.prepare(s.a, n.p.deps, active.items, s.in.patches);
            for (active.items) |r| {
                const d = n.p.deps[r.dep];
                const host = n.host or d.kind == .build;
                const child = s.choose(provider, id, d, host) catch |err| {
                    try s.conflict.append(s.a, id);
                    const any = eq(d.req, "*");
                    return s.about(err, "{s} {s} needs {s}{s}{s}", .{
                        n.p.name,
                        n.p.version,
                        d.package,
                        if (any) "" else " ",
                        if (any) "" else d.req,
                    });
                };
                edges.appendAssumeCapacity(.{ .dep = r.dep, .node = child });
                try s.nodes.items[child].parents.append(s.a, id);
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

    /// Moves the last choice that the conflict depends on to its next version, and forgets those after it. If it has
    /// none, no version of it fits what was chosen before. That is then the fault of the choices that its versions
    /// failed for, of those that led to it, and of the versions of the same crate before it, as only one of those that
    /// are compatible can be chosen, and a request takes one that is there.
    ///
    /// A round takes one version from a choice and leaves those before it as they are. So no two tries choose the same,
    /// and they end, as versions are finite. `resolve` ends them sooner if they are too many.
    fn retry(s: *Solver) !bool {
        const seen = try s.a.alloc(bool, s.nodes.items.len);
        @memset(seen, false);
        const blamed = try s.a.alloc(bool, s.decisions.items.len);
        @memset(blamed, false);
        var last = blamed.len;
        // Ends because each round comes to an earlier choice.
        while (true) {
            while (s.conflict.pop()) |id| {
                if (seen[id]) continue;
                seen[id] = true;
                const n = s.nodes.items[id];
                if (n.choice) |k| {
                    // What was chosen later is not why an earlier one is there.
                    if (k >= last) continue;
                    blamed[k] = true;
                }
                if (n.peer) |other| try s.conflict.append(s.a, other);
                try s.conflict.appendSlice(s.a, n.parents.items);
            }
            last = mem.findScalarLast(bool, blamed[0..last], true) orelse return false;
            const decision = &s.decisions.items[last];
            for (decision.blamed, blamed[0..decision.blamed.len]) |before, *now| now.* = now.* or before;
            if (decision.more) {
                decision.skip += 1;
                decision.blamed = try s.keep.dupe(bool, blamed[0..last]);
                s.decisions.shrinkRetainingCapacity(last + 1);
                return true;
            }
            for (s.registry.get(decision.package).?.items) |other| {
                if (s.nodes.items[other.id].choice.? < last) try s.conflict.append(s.a, other.id);
            }
        }
    }
};

pub fn resolve(a: A, provider: anytype, in: Inputs) ![]m.Node {
    if (in.roots.len == 0) return error.EmptyWorkspace;
    var decisions: ArrayList(Decision) = .empty;
    // There can be many tries, so each takes the memory of the one before. What the last one answers stays with `a`.
    var one: std.heap.ArenaAllocator = .init(a);
    for (0..in.tries) |_| {
        _ = one.reset(.retain_capacity);
        var s: Solver = .{ .a = one.allocator(), .keep = a, .in = in, .decisions = &decisions };
        // What stopped the last try is not what stops this one.
        if (in.clash) |to| to.* = "";
        return s.run(provider) catch |err| {
            // A pin can be of another platform, and wrong for this one in any way that its crate can be.
            const closed = failure.conflict(err) or (in.lock.only and !failure.mayPass(err));
            if (closed and try s.retry()) continue;
            return err;
        };
    }
    if (in.clash) |to| {
        const text = "no answer in {d} tries, and there are more. The last one: {s}";
        to.* = try fmt.allocPrint(a, text, .{ in.tries, to.* });
    }
    return error.ResolutionBudget;
}

test "rust.package a conflict goes back to every choice that it depends on" {
    const t = std.testing;
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Crates = struct {
        a: A,
        /// The newest version of each first.
        all: []const m.Package,

        pub fn prepare(_: @This(), _: A, _: []const m.Dep, _: []const m.Request, _: []const m.Patch) !void {}

        pub fn records(c: @This(), name: S) ![]const Record {
            var out: ArrayList(Record) = .empty;
            for (c.all) |p| if (eq(p.name, name)) try out.append(c.a, .{
                .version = try .parse(p.version),
                .text = p.version,
                .rust_version = null,
                .line = "",
                .yanked = false,
            });
            return out.items;
        }

        pub fn registry(c: @This(), name: S, r: Record) !m.Package {
            return for (c.all) |p| {
                if (eq(p.name, name) and eq(p.version, r.text)) break p;
            } else error.FileNotFound;
        }

        pub fn local(_: @This(), _: S) !m.Package {
            return error.FileNotFound;
        }
    };
    const f: []const S = &.{"f"};
    const has_f: []const m.Feature = &.{.{ .name = "f", .values = &.{} }};
    for ([_]struct { deps: []const m.Dep, all: []const m.Package, want: S }{
        // What y 1.0.0 needs is y 2.0.0, but it takes the version that came last. So y 2.0.0 must not come first, and
        // no other request that fails leads to it.
        .{
            .deps = &.{
                .{ .name = "x", .package = "x", .req = "2" },
                .{ .name = "y", .package = "y" },
                .{ .name = "z", .package = "y", .req = "<1.2" },
            },
            .all = &.{
                .{ .name = "x", .version = "2.0.0", .deps = &.{.{ .name = "y", .package = "y", .req = ">=1.1" }} },
                .{ .name = "y", .version = "2.0.0", .features = has_f },
                .{ .name = "y", .version = "1.0.0", .deps = &.{
                    .{ .name = "y", .package = "y", .req = ">=1", .features = f },
                } },
            },
            .want = "x 2.0.0, y 1.0.0, y 2.0.0",
        },
        // With its own feature x goes from y 2.0.0 to y 1.0.0. What it asked of y 2.0.0 stays, and only x is at fault.
        .{
            .deps = &.{
                .{ .name = "y", .package = "y", .req = "2" },
                .{ .name = "x", .package = "x" },
            },
            .all = &.{
                .{ .name = "x", .version = "1.2.0", .features = &.{.{ .name = "f", .values = &.{"dep:z"} }}, .deps = &.{
                    .{ .name = "x", .package = "x", .req = "=1.2.0", .features = f },
                    .{ .name = "z", .package = "y", .req = "=1.0.0", .optional = true },
                    .{ .name = "y", .package = "y", .features = f },
                } },
                .{ .name = "x", .version = "1.0.0" },
                .{ .name = "y", .version = "2.0.0" },
                .{ .name = "y", .version = "1.0.0", .features = has_f },
            },
            .want = "y 2.0.0, x 1.0.0",
        },
    }) |case| {
        const root: m.Package = .{ .name = "app", .version = "0.0.0", .resolver = 2, .deps = case.deps };
        var clash: S = "";
        errdefer std.debug.print("for {s}: {s}\n", .{ case.want, clash });
        const crates: Crates = .{ .a = a, .all = case.all };
        const nodes = try resolve(a, crates, .{ .roots = &.{root}, .clash = &clash });
        const got = try a.alloc(S, nodes.len - 1);
        for (nodes[1..], got) |n, *text| text.* = try fmt.allocPrint(a, "{s} {s}", .{ n.pkg.name, n.pkg.version });
        try t.expectEqualStrings(case.want, try mem.join(a, ", ", got));
    }

    // Every version of c and d needs one version of a or of b, and only the oldest a leaves one for both. So for each
    // a that is newer, the search goes through every b with every c.
    var all: ArrayList(m.Package) = .empty;
    const count = 10;
    for ([_]S{ "a", "b", "c", "d" }) |name| {
        for (0..count) |i| {
            const of_a = i % 2 == 0;
            const wanted: S = if (of_a) "=1.0.0" else if (eq(name, "c")) "=1.1.0" else "=1.2.0";
            const deps: []const m.Dep = if (name[0] < 'c') &.{} else try a.dupe(m.Dep, &.{if (of_a)
                .{ .name = "a", .package = "a", .req = wanted }
            else
                .{ .name = "b", .package = "b", .req = wanted }});
            const version = try fmt.allocPrint(a, "1.{d}.0", .{count - 1 - i});
            try all.append(a, .{ .name = name, .version = version, .deps = deps });
        }
    }
    const root: m.Package = .{ .name = "app", .version = "0.0.0", .resolver = 2, .deps = &.{
        .{ .name = "a", .package = "a" },
        .{ .name = "b", .package = "b" },
        .{ .name = "c", .package = "c" },
        .{ .name = "d", .package = "d" },
    } };
    const crates: Crates = .{ .a = a, .all = all.items };
    const nodes = try resolve(a, crates, .{ .roots = &.{root} });
    try t.expectEqualStrings("1.0.0", nodes[1].pkg.version);
    var clash: S = "";
    try t.expectError(error.ResolutionBudget, resolve(a, crates, .{ .roots = &.{root}, .clash = &clash, .tries = 9 }));
    try t.expectStringStartsWith(clash, "no answer in 9 tries, and there are more. The last one: ");
    try t.expectStringEndsWith(clash, "which no version chosen for another package is: 1.9.0");
}
