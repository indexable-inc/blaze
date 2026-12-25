//! Score with Cargo.lock withheld. Classify only misses absent on locked replay.
//! An alternative resolver or dev build must also recover the exact lock edge.
const std = @import("std");
const m = @import("model.zig");
const sv = @import("semver.zig");
const Lock = @import("lock.zig").Lock;
const solve = @import("solve.zig");
const A = std.mem.Allocator;
const S = m.S;
const eq = std.mem.eql;
const fmt = std.fmt;
const mem = std.mem;

const Cause = enum {
    dev_replay,
    resolver_replay,
    yanked_pin,
    required_dependency_yanked,
    transitive_dependency_yanked,
    optional_edge_disabled_by_pins,
    newer_than_every_lock_entry,
    older_pin_available_update,
    older_pin_incomplete_history,
    newer_locked_edge,
    equal_precedence,
    changed_parent,
    unexplained,
};
const Item = struct {
    count: usize = 0,
    example: [384]u8 = undefined,
    len: usize = 0,
};
const Faults = struct {
    count: usize = 0,
    first: ?anyerror = null,

    fn record(self: *Faults, err: ?anyerror) void {
        if (err) |failure| {
            self.count += 1;
            if (self.first == null) self.first = failure;
        }
    }

    fn add(self: *Faults, other: Faults) void {
        self.count += other.count;
        if (self.first == null) self.first = other.first;
    }

    fn report(self: Faults, w: *std.Io.Writer, name: S) !void {
        if (self.first) |err| {
            try w.print("{d} {s} counterfactual runs unavailable e.g. {s}\n", .{ self.count, name, @errorName(err) });
        }
    }
};

pub const Comparison = struct {
    matched: usize = 0,
    total: usize = 0,
    classes: [@backingInt(Cause.unexplained) + 1]Item = @splat(.{}),
    dev_unavailable: Faults = .{},
    resolver_unavailable: Faults = .{},

    pub fn add(self: *Comparison, other: Comparison) void {
        self.matched += other.matched;
        self.total += other.total;
        self.dev_unavailable.add(other.dev_unavailable);
        self.resolver_unavailable.add(other.resolver_unavailable);
        for (&self.classes, other.classes) |*dst, src| {
            if (dst.count == 0) dst.* = src else dst.count += src.count;
        }
    }

    pub fn unexplained(self: *const Comparison) usize {
        return self.classes[@backingInt(Cause.unexplained)].count;
    }

    pub fn report(self: *const Comparison, w: *std.Io.Writer) !void {
        for (self.classes, 0..) |item, i| {
            if (item.count == 0) continue;
            const cause: Cause = @fromBackingInt(@intCast(i));
            try w.print("{d} {s} e.g. {s}\n", .{ item.count, @tagName(cause), item.example[0..item.len] });
        }
        try self.dev_unavailable.report(w, "dev");
        try self.resolver_unavailable.report(w, "resolver");
        try w.print("{d}/{d} disagreements removed by restoring published pins\n", .{
            self.total - self.matched - self.unexplained(),
            self.total - self.matched,
        });
    }

    fn miss(self: *Comparison, cause: Cause, root: m.Package, candidate: m.Package, witness: S) !void {
        const slot = &self.classes[@backingInt(cause)];
        slot.count += 1;
        if (slot.count == 1) slot.len = (try fmt.bufPrint(&slot.example, "{s}@{s} selected {s}@{s} {s}", .{
            root.name, root.version, candidate.name, candidate.version, witness,
        })).len;
    }
};

fn publication(provider: anytype, name: S, version: S) !S {
    for (try provider.records(name)) |r| {
        if (eq(u8, r.text, version)) return r.pubtime orelse error.UnknownPublication;
    }
    return error.UnknownPublication;
}

// The newest release in a lock is a lower bound on its generation date.
// Never impute a timestamp for an absent index entry.
fn latest(provider: anytype, lock: Lock) !?S {
    var it = lock.registry.keyIterator();
    var date: S = "";
    while (it.next()) |id| {
        const stamp = publication(provider, id.name, id.version) catch |err| switch (err) {
            error.MissingIndex, error.UnknownPublication => return null,
            else => return err,
        };
        if (mem.order(u8, stamp, date) == .gt) date = stamp;
    }
    return date;
}

const Mode = enum { dev, resolver, pins };
const Replay = struct {
    const Edge = struct {
        parent: m.Package,
        dep: m.Dep,
        version: S,
    };
    locked: std.StringHashMapUnmanaged(std.ArrayList(Edge)) = .empty,
    others: std.StringHashMapUnmanaged(void) = .empty,
    present: std.StringHashMapUnmanaged(void) = .empty,
    fault: ?anyerror = null,
    graph: []const m.Node = &.{},

    fn run(a: A, provider: anytype, root: m.Package, date: S, mode: Mode, lock: Lock) !Replay {
        const nodes = solve.resolve(a, provider, .{
            .roots = &.{root},
            .cutoff = date,
            .opts = .{ .host = m.machine, .target = m.machine, .testing = mode == .dev },
            .lock = if (mode == .pins) lock else .{},
        }) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => return .{ .fault = err },
        };
        var result: Replay = .{ .graph = nodes };
        for (nodes) |n| {
            const key = try fmt.allocPrint(a, "{s}@{s}", .{ n.pkg.name, n.pkg.version });
            try result.present.put(a, key, {});
            if (!n.root and !lock.contains(n.pkg.name, n.pkg.version)) {
                try result.others.put(a, key, {});
                continue;
            }
            for (n.edges) |edge| {
                const to = nodes[edge.node].pkg;
                if (!lock.edge(n.pkg.name, n.pkg.version, to.name, to.version)) continue;
                const item = try result.locked.getOrPut(a, to.name);
                if (!item.found_existing) item.value_ptr.* = .empty;
                try item.value_ptr.append(a, .{ .parent = n.pkg, .dep = n.pkg.deps[edge.dep], .version = to.version });
            }
        }
        return result;
    }

    fn active(self: Replay, parent: m.Package, dep: usize) bool {
        for (self.graph) |node| {
            if (!eq(u8, node.pkg.name, parent.name) or !eq(u8, node.pkg.version, parent.version)) continue;
            for (node.edges) |edge| if (edge.dep == dep) return true;
        }
        return false;
    }

    fn recovers(self: Replay, key: S, dep: m.Dep, parent: m.Package) ?S {
        if (self.others.contains(key)) return null;
        const list = self.locked.get(dep.package) orelse return null;
        for (list.items) |e| {
            if (eq(u8, e.parent.name, parent.name) and eq(u8, e.parent.version, parent.version) and
                eq(u8, e.dep.name, dep.name) and eq(u8, e.dep.req, dep.req) and e.dep.kind == dep.kind)
            {
                return e.version;
            }
        }
        return null;
    }
};

// Yanks are current, even for queries with a historical cutoff.
fn yankedRequirement(a: A, provider: anytype, name: S, record: @import("index.zig").Record, date: S) !?S {
    const pkg = try provider.registry(name, record);
    deps: for (pkg.deps) |d| {
        if (d.kind == .dev or d.optional or d.target != null) continue;
        const req = try sv.Req.parse(d.req);
        var candidate: ?S = null;
        for (try provider.records(d.package)) |r| {
            if (!req.matches(r.version) or
                mem.order(u8, r.pubtime orelse return error.UnknownPublication, date) == .gt)
            {
                continue;
            }
            if (!r.yanked) continue :deps;
            candidate = r.text;
        }
        if (candidate != null) {
            return try fmt.allocPrint(a, "locked {s} requires {s} {s}, all releases matching by {s} now yanked", .{
                record.text,
                d.package,
                d.req,
                date,
            });
        }
    }
    return null;
}

fn transitiveYank(a: A, provider: anytype, pins: Replay, name: S, version: S, date: S) !?S {
    const seen = try a.alloc(bool, pins.graph.len);
    @memset(seen, false);
    var queue: std.ArrayList(usize) = .empty;
    for (pins.graph, 0..) |node, i| {
        if (eq(u8, node.pkg.name, name) and eq(u8, node.pkg.version, version)) {
            try queue.append(a, i);
            seen[i] = true;
        }
    }
    var cursor: usize = 0;
    while (cursor < queue.items.len) : (cursor += 1) {
        const node = pins.graph[queue.items[cursor]];
        for (node.edges) |edge| {
            if (seen[edge.node]) continue;
            seen[edge.node] = true;
            try queue.append(a, edge.node);
            const p = pins.graph[edge.node].pkg;
            for (try provider.records(p.name)) |r| {
                if (!eq(u8, p.version, r.text)) continue;
                if (try yankedRequirement(a, provider, p.name, r, date)) |reason| {
                    return try fmt.allocPrint(a, "locked {s} reaches {s}, {s}", .{ version, p.name, reason });
                }
                break;
            }
        }
    }
    return null;
}

const Incoming = struct { parent: usize, dep: usize };
const Subject = struct { pkg: m.Package, incoming: ?Incoming = null, changed: ?usize = null };

pub fn compare(a: A, provider: anytype, root: m.Package, lock: Lock) !Comparison {
    const date = try publication(provider, root.name, root.version);
    const nodes = try solve.resolve(a, provider, .{ .roots = &.{root}, .cutoff = date });
    var result: Comparison = .{};
    var subjects: std.StringArrayHashMapUnmanaged(Subject) = .empty;
    const ids = try a.alloc(usize, nodes.len);
    for (nodes, 0..) |n, i| {
        if (n.root) continue;
        const key = try fmt.allocPrint(a, "{s}@{s}", .{ n.pkg.name, n.pkg.version });
        const entry = try subjects.getOrPut(a, key);
        ids[i] = entry.index;
        if (entry.found_existing) continue;
        entry.value_ptr.* = .{ .pkg = n.pkg };
        result.total += 1;
        if (lock.contains(n.pkg.name, n.pkg.version)) result.matched += 1;
    }
    if (result.matched == result.total) return result;
    for (nodes, 0..) |parent, i| {
        for (parent.edges) |edge| {
            if (nodes[edge.node].root) continue;
            const subject = &subjects.values()[ids[edge.node]];
            if (parent.root or lock.contains(parent.pkg.name, parent.pkg.version)) {
                subject.incoming = .{ .parent = i, .dep = edge.dep };
            } else subject.changed = i;
        }
    }
    const pins = try Replay.run(a, provider, root, date, .pins, lock);
    const horizon = try latest(provider, lock);
    const dev = for (root.deps) |dep| {
        if (dep.kind == .dev) break try Replay.run(a, provider, root, date, .dev, lock);
    } else Replay{};
    var other = root;
    other.resolver = if (root.resolver == 3) 2 else 3;
    const resolver = if (root.rust_version != null)
        try Replay.run(a, provider, other, date, .resolver, lock)
    else
        Replay{};
    result.dev_unavailable.record(dev.fault);
    result.resolver_unavailable.record(resolver.fault);
    for (subjects.keys(), subjects.values()) |key, subject| {
        const p = subject.pkg;
        if (lock.contains(p.name, p.version)) continue;
        if (pins.fault) |err| {
            try result.miss(.unexplained, root, p, @errorName(err));
            continue;
        }
        if (pins.others.contains(key)) {
            try result.miss(.unexplained, root, p, "still selected with lock");
            continue;
        }
        if (subject.incoming) |edge| {
            const parent = nodes[edge.parent].pkg;
            const dep = parent.deps[edge.dep];
            const req = try sv.Req.parse(dep.req);
            if (dev.recovers(key, dep, parent)) |v| {
                try result.miss(.dev_replay, root, p, try fmt.allocPrint(a, "testing selects {s}", .{v}));
                continue;
            }
            if (resolver.recovers(key, dep, parent)) |v| {
                try result.miss(
                    .resolver_replay,
                    root,
                    p,
                    try fmt.allocPrint(a, "resolver {d} selects {s}", .{ other.resolver, v }),
                );
                continue;
            }
            const recovered = pins.recovers(key, dep, parent);
            const stamp = try publication(provider, p.name, p.version);
            const version = try sv.Version.parse(p.version);
            for (try provider.records(p.name)) |r| {
                if (recovered) |v| if (!eq(u8, v, r.text)) continue;
                if (!req.matches(r.version) or !lock.edge(parent.name, parent.version, p.name, r.text)) continue;
                if (!r.yanked and version.order(r.version) == .lt) {
                    if (try yankedRequirement(a, provider, p.name, r, date)) |reason| {
                        try result.miss(.required_dependency_yanked, root, p, reason);
                        break;
                    }
                    if (try transitiveYank(a, provider, pins, p.name, r.text, date)) |reason| {
                        try result.miss(.transitive_dependency_yanked, root, p, reason);
                        break;
                    }
                }
                const cause: Cause = if (r.yanked) .yanked_pin else switch (version.order(r.version)) {
                    .lt => .newer_locked_edge,
                    .eq => .equal_precedence,
                    .gt => if (horizon == null)
                        .older_pin_incomplete_history
                    else if (mem.order(u8, stamp, horizon.?) == .gt)
                        .newer_than_every_lock_entry
                    else
                        .older_pin_available_update,
                };
                try result.miss(
                    cause,
                    root,
                    p,
                    try fmt.allocPrint(a, "{s}@{s} requires {s}, locks {s}, selected published {s}, lock max {s}", .{
                        parent.name, parent.version, dep.req,
                        r.text,      stamp,          horizon orelse "unknown",
                    }),
                );
                break;
            } else {
                if (dep.optional and
                    !pins.active(parent, edge.dep) and
                    pins.present.contains(try fmt.allocPrint(a, "{s}@{s}", .{ parent.name, parent.version })))
                {
                    try result.miss(
                        .optional_edge_disabled_by_pins,
                        root,
                        p,
                        try fmt.allocPrint(a, "{s}@{s} remains, optional dependency {s} disappears", .{
                            parent.name,
                            parent.version,
                            dep.name,
                        }),
                    );
                    continue;
                }
                try result.miss(
                    .unexplained,
                    root,
                    p,
                    try fmt.allocPrint(a, "no matching lock edge from {s}@{s} requires {s}", .{
                        parent.name,
                        parent.version,
                        dep.req,
                    }),
                );
            }
        } else if (subject.changed) |i| {
            const parent = nodes[i].pkg;
            try result.miss(
                .changed_parent,
                root,
                p,
                try fmt.allocPrint(a, "all parents absent from lock including {s}@{s}", .{
                    parent.name,
                    parent.version,
                }),
            );
        } else return error.UnreachableSelection;
    }
    return result;
}

test "rust.package oracle distinguishes newer releases, dev and rust-version replays without changing raw score" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const package = @import("mod.zig");
    var cache: package.Cache = .{ .until = null, .a = a, .io = t.io, .src_dir = "", .index_dir = "" };
    const index = @import("index.zig");
    try cache.headers.put(a, "app", try index.parse(a,
        \\{"name":"app","vers":"0.1.0","deps":[],"features":{},"yanked":false,"pubtime":"2025-03-01T00:00:00Z"}
    ));
    try cache.headers.put(a, "dep", try index.parse(a,
        \\{"name":"dep","vers":"1.0.0","deps":[],"features":{},"yanked":false,"pubtime":"2025-01-01T00:00:00Z"}
        \\{"name":"dep","vers":"1.1.0","deps":[],"features":{},"yanked":false,"rust_version":"1.78","pubtime":"2025-02-01T00:00:00Z"}
    ));
    const lock = try Lock.parse(a,
        \\version = 4
        \\[[package]]
        \\name = "app"
        \\version = "0.1.0"
        \\dependencies = [
        \\ "dep",
        \\]
        \\[[package]]
        \\name = "dep"
        \\version = "1.0.0"
        \\source = "sparse+https://index.crates.io/"
    );
    const deps = [_]m.Dep{
        .{ .name = "dep", .package = "dep", .req = "1" },
        .{ .name = "dep", .package = "dep", .req = "=1.0.0", .kind = .dev },
    };
    var all: Comparison = .{};
    for ([_]Cause{ .newer_than_every_lock_entry, .dev_replay, .resolver_replay }) |cause| {
        const root: m.Package = .{
            .name = "app",
            .version = "0.1.0",
            .deps = if (cause == .dev_replay) &deps else deps[0..1],
            .rust_version = if (cause == .resolver_replay) "1.70" else null,
        };
        const result = try compare(a, package.Historical{ .c = &cache }, root, lock);
        try t.expectEqual(1, result.classes[@backingInt(cause)].count);
        all.add(result);
    }
    try t.expectEqual(3, all.total);
    try t.expectEqual(0, all.matched);
    try t.expectEqual(0, all.unexplained());
}
