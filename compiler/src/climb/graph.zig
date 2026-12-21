const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const manifest = @import("../front/manifest.zig");

pub const SourceKind = enum { rs, bl, mixed, unknown };
pub const DagOptions = struct { cargo_home: ?[]const u8 = null };

pub const CrateNode = struct {
    id: usize,
    name: []const u8,
    version: []const u8,
    source: ?[]const u8,
    is_workspace_member: bool = false,
    dir_path: ?[]const u8 = null,
    entry_path: ?[]const u8 = null,
    source_kind: SourceKind = .unknown,
    deps: []usize,
    dependents: []usize = &.{},
    depth: u32 = 0,
    in_cycle: bool = false,

    fn less(nodes: []const CrateNode, i: usize, j: usize) bool {
        const a = nodes[i];
        const b = nodes[j];
        if (a.depth != b.depth) return a.depth < b.depth;
        const name_order = std.mem.order(u8, a.name, b.name);
        if (name_order != .eq) return name_order == .lt;
        const version_order = std.mem.order(u8, a.version, b.version);
        if (version_order != .eq) return version_order == .lt;
        return i < j;
    }

    fn target(n: *CrateNode, a: Allocator, io: Io, dir: []const u8, rel: []const u8) !void {
        const path = try std.fs.path.resolveAlloc(a, &.{ dir, rel });
        Io.Dir.cwd().access(io, path, .{}) catch |err| switch (err) {
            error.FileNotFound => return,
            else => return err,
        };
        if (n.entry_path == null) n.entry_path = path;
        const kind: SourceKind = if (std.mem.endsWith(u8, path, ".bl")) .bl else if (std.mem.endsWith(u8, path, ".rs")) .rs else return;
        n.source_kind = if (n.source_kind == .unknown or n.source_kind == kind) kind else .mixed;
    }

    fn locate(n: *CrateNode, a: Allocator, io: Io, dir: []const u8, m: manifest.Manifest) !void {
        n.dir_path = dir;
        if (m.lib_path) |p| try n.target(a, io, dir, p);
        for (m.bins.items) |bin| {
            if (bin.path) |p| try n.target(a, io, dir, p);
        }
        for ([_][]const u8{ "src/lib.bl", "src/main.bl", "src/lib.rs", "src/main.rs" }) |p| try n.target(a, io, dir, p);
    }
};

pub const CrateDag = struct {
    nodes: []CrateNode,
    topo_order: []usize,
    arena: std.heap.ArenaAllocator,

    pub fn deinit(self: *CrateDag, _: Allocator) void {
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn maxDepth(self: *const CrateDag) u32 {
        var depth: u32 = 0;
        for (self.nodes) |n| depth = @max(depth, n.depth);
        return depth;
    }

    pub fn depthCounts(self: *const CrateDag, gpa: Allocator) ![]usize {
        const counts = try gpa.alloc(usize, @as(usize, self.maxDepth()) + 1);
        @memset(counts, 0);
        for (self.nodes) |n| counts[n.depth] += 1;
        return counts;
    }

    pub fn leafCount(self: *const CrateDag) usize {
        var count: usize = 0;
        for (self.nodes) |n| count += @intFromBool(n.deps.len == 0);
        return count;
    }
};

const PackageIndex = std.StringHashMapUnmanaged(std.ArrayListUnmanaged(usize));

fn lockedDependency(index: PackageIndex, nodes: []const CrateNode, spec: []const u8) !usize {
    var words = std.mem.tokenizeScalar(u8, spec, ' ');
    const candidates = index.get(words.next() orelse return error.InvalidCargoLock) orelse return error.MissingLockedDependency;
    const version = words.next();
    const src = words.next();
    var found: ?usize = null;
    for (candidates.items) |id| {
        const n = nodes[id];
        if (version) |v| if (!std.mem.eql(u8, n.version, v)) continue;
        if (src) |s| {
            if (s.len < 2 or s[0] != '(' or s[s.len - 1] != ')') return error.InvalidCargoLock;
            if (!std.mem.eql(u8, n.source orelse continue, s[1 .. s.len - 1])) continue;
        }
        if (found != null) return error.AmbiguousLockedDependency;
        found = id;
    }
    return found orelse error.MissingLockedDependency;
}

fn orderPackages(a: Allocator, tmp: Allocator, nodes: []CrateNode) ![]usize {
    const pending = try tmp.alloc(usize, nodes.len);
    @memset(pending, 0);
    for (nodes) |n| {
        for (n.deps) |id| pending[id] += 1;
    }
    for (nodes, pending) |*n, count| n.dependents = try a.alloc(usize, count);
    for (nodes) |n| {
        for (n.deps) |id| {
            pending[id] -= 1;
            nodes[id].dependents[pending[id]] = n.id;
        }
    }
    const order = try a.alloc(usize, nodes.len);
    var tail: usize = 0;
    for (nodes) |n| {
        pending[n.id] = n.deps.len;
        if (n.deps.len == 0) {
            order[tail] = n.id;
            tail += 1;
        }
    }
    var head: usize = 0;
    var last: u32 = 0;
    while (head < tail) : (head += 1) {
        const n = nodes[order[head]];
        last = @max(last, n.depth);
        for (n.dependents) |id| {
            nodes[id].depth = @max(nodes[id].depth, n.depth + 1);
            pending[id] -= 1;
            if (pending[id] == 0) {
                order[tail] = id;
                tail += 1;
            }
        }
    }
    // Put the entire blocked remainder last. Only mark nodes with a path
    // back to themselves, excluding acyclic dependents of a cycle.
    if (tail < nodes.len) {
        const seen = try tmp.alloc(usize, nodes.len);
        @memset(seen, nodes.len);
        const stack = try tmp.alloc(usize, nodes.len);
        for (nodes) |*n| {
            if (pending[n.id] == 0) continue;
            n.depth = last + 1;
            order[tail] = n.id;
            tail += 1;
            var len: usize = 1;
            stack[0] = n.id;
            walk: while (len > 0) {
                len -= 1;
                for (nodes[stack[len]].deps) |id| {
                    if (id == n.id) {
                        n.in_cycle = true;
                        break :walk;
                    }
                    if (pending[id] == 0 or seen[id] == n.id) continue;
                    seen[id] = n.id;
                    stack[len] = id;
                    len += 1;
                }
            }
        }
    }
    std.mem.sortUnstable(usize, order, @as([]const CrateNode, nodes), CrateNode.less);
    return order;
}

const CargoDirs = std.ArrayListUnmanaged([]const u8);

fn cargoChildren(tmp: Allocator, io: Io, base: []const u8, dirs: *CargoDirs) !void {
    var dir = Io.Dir.cwd().openDir(io, base, .{ .iterate = true }) catch |err| switch (err) {
        error.FileNotFound => return,
        else => return err,
    };
    defer dir.close(io);
    var iter = dir.iterate();
    while (try iter.next(io)) |e| {
        if (e.kind == .directory or e.kind == .sym_link)
            try dirs.append(tmp, try std.fs.path.join(tmp, &.{ base, e.name }));
    }
}

pub fn cargoManifest(tmp: Allocator, io: Io, dir: []const u8) !?manifest.Manifest {
    const path = try std.fs.path.join(tmp, &.{ dir, "Cargo.toml" });
    const bytes = Io.Dir.cwd().readFileAlloc(io, path, tmp, .limited(32 << 20)) catch |err| switch (err) {
        error.FileNotFound, error.NotDir => return null,
        else => return err,
    };
    return try manifest.parse(tmp, bytes);
}

const LocalPackage = struct { dir: []const u8, member: bool, patched: bool, m: manifest.Manifest };

fn discoverPackages(tmp: Allocator, io: Io, root: []const u8) !struct { packages: []LocalPackage, vendor: ?[]const u8 } {
    var packages: std.ArrayList(LocalPackage) = .empty;
    const workspace = try cargoManifest(tmp, io, root) orelse return error.MissingWorkspaceManifest;
    var dirs: CargoDirs = .empty;
    try dirs.append(tmp, root);
    for (workspace.workspace_members.items) |member| {
        if (std.mem.eql(u8, member, "*") or std.mem.endsWith(u8, member, "/*")) {
            const base = try std.fs.path.resolveAlloc(tmp, &.{ root, member[0 .. member.len - 1] });
            try cargoChildren(tmp, io, base, &dirs);
        } else {
            try dirs.append(tmp, try std.fs.path.resolveAlloc(tmp, &.{ root, member }));
        }
    }
    const member_end = dirs.items.len;
    var patches: std.StringHashMapUnmanaged([]const u8) = .empty;
    var vendor: ?[]const u8 = null;
    const config = try manifest.loadCargoConfigUpwards(tmp, io, root);
    if (config) |loaded| {
        if (loaded.config.vendoredDirectory()) |path|
            vendor = try std.fs.path.resolveAlloc(tmp, &.{ loaded.config_root, path });
    }
    for ([_][]const manifest.PatchSpec{ workspace.patches.items, if (config) |loaded| loaded.config.patches.items else &.{} }, 0..) |specs, i| {
        const base = if (i == 0) root else if (config) |loaded| loaded.config_root else continue;
        for (specs) |patch| {
            const path = patch.path orelse continue;
            const dir = try std.fs.path.resolveAlloc(tmp, &.{ base, path });
            try patches.put(tmp, dir, patch.package orelse patch.name);
            try dirs.append(tmp, dir);
        }
    }
    var visited: std.StringHashMapUnmanaged(void) = .empty;
    var pos: usize = 0;
    while (pos < dirs.items.len) : (pos += 1) {
        const dir = dirs.items[pos];
        if ((try visited.getOrPut(tmp, dir)).found_existing) continue;
        const m = if (pos == 0) workspace else try cargoManifest(tmp, io, dir) orelse continue;
        for ([_][]const manifest.Dependency{ m.workspace_dependencies.items, m.dependencies.items, m.dev_dependencies.items, m.build_dependencies.items }) |deps| {
            for (deps) |d| {
                if (d.path) |p| try dirs.append(tmp, try std.fs.path.resolveAlloc(tmp, &.{ dir, p }));
            }
        }
        if (m.package.name.len != 0)
            try packages.append(tmp, .{ .dir = dir, .member = pos < member_end, .patched = std.mem.eql(u8, patches.get(dir) orelse "", m.package.name), .m = m });
    }
    return .{ .packages = packages.items, .vendor = vendor };
}

fn localPackages(a: Allocator, tmp: Allocator, io: Io, root: []const u8, index: PackageIndex, nodes: []CrateNode) !void {
    const discovery = try discoverPackages(tmp, io, root);
    for (discovery.packages) |local| {
        const m = local.m;
        const candidates = index.get(m.package.name) orelse continue;
        for (candidates.items) |id| {
            const n = &nodes[id];
            if (n.source != null and (!local.patched or !registrySource(n) or m.package.version.len == 0)) continue;
            if (m.package.version.len != 0 and !std.mem.eql(u8, n.version, m.package.version)) continue;
            n.is_workspace_member = local.member;
            try n.locate(a, io, try a.dupe(u8, local.dir), m);
        }
    }
    if (discovery.vendor) |base| try locateRegistry(a, tmp, io, &.{base}, nodes, true);
}

fn registrySource(n: *const CrateNode) bool {
    const source = n.source orelse return false;
    return std.mem.startsWith(u8, source, "registry+") or std.mem.startsWith(u8, source, "sparse+");
}

fn cargoHome(tmp: Allocator, opts: DagOptions) !?[]const u8 {
    if (opts.cargo_home) |home| return home;
    if (@import("../store/os_fast.zig").getenv("CARGO_HOME")) |home| return std.mem.span(home);
    const home = @import("../store/os_fast.zig").getenv("HOME") orelse return null;
    return try std.fs.path.join(tmp, &.{ std.mem.span(home), ".cargo" });
}

fn registryPackages(a: Allocator, tmp: Allocator, io: Io, home: []const u8, nodes: []CrateNode) !void {
    for (nodes) |*n| {
        if (n.dir_path == null and registrySource(n)) break;
    } else return;
    const src = try std.fs.path.join(tmp, &.{ home, "registry", "src" });
    var dirs: CargoDirs = .empty;
    try cargoChildren(tmp, io, src, &dirs);
    std.mem.sortUnstable([]const u8, dirs.items, {}, struct {
        fn less(_: void, lhs: []const u8, rhs: []const u8) bool {
            return std.mem.order(u8, lhs, rhs) == .lt;
        }
    }.less);
    try locateRegistry(a, tmp, io, dirs.items, nodes, false);
}

fn locateRegistry(a: Allocator, tmp: Allocator, io: Io, bases: []const []const u8, nodes: []CrateNode, vendored: bool) !void {
    for (nodes) |*n| {
        if (n.dir_path != null or !registrySource(n)) continue;
        if (std.mem.findAny(u8, n.name, "/\\") != null or std.mem.findAny(u8, n.version, "/\\") != null)
            return error.InvalidLockedPackage;
        const leaf = try std.fmt.allocPrint(tmp, "{s}-{s}", .{ n.name, n.version });
        const leaves = [_][]const u8{ leaf, n.name };
        found: for (bases) |base| {
            for (leaves[0..if (vendored) @as(usize, 2) else 1]) |candidate| {
                const dir = try std.fs.path.join(tmp, &.{ base, candidate });
                const m = try cargoManifest(tmp, io, dir) orelse continue;
                if (!std.mem.eql(u8, m.package.name, n.name) or !std.mem.eql(u8, m.package.version, n.version)) {
                    return error.RegistryPackageMismatch;
                }
                try n.locate(a, io, try a.dupe(u8, dir), m);
                break :found;
            }
        }
    }
}

fn manifestNodes(a: Allocator, tmp: Allocator, io: Io, root: []const u8) ![]CrateNode {
    const packages = (try discoverPackages(tmp, io, root)).packages;
    const nodes = try a.alloc(CrateNode, packages.len);
    var paths: std.StringHashMapUnmanaged(usize) = .empty;
    var names: std.StringHashMapUnmanaged(?usize) = .empty;
    for (packages, nodes, 0..) |local, *node, id| {
        const pkg = local.m.package;
        try paths.put(tmp, local.dir, id);
        // A path can disambiguate local packages with identical names.
        const name = try names.getOrPut(tmp, pkg.name);
        name.value_ptr.* = if (name.found_existing) null else id;
        node.* = .{
            .id = id,
            .name = try a.dupe(u8, pkg.name),
            .version = if (pkg.version.len == 0) "0.0.0" else try a.dupe(u8, pkg.version),
            .source = null,
            .is_workspace_member = local.member,
            .deps = &.{},
        };
        try node.locate(a, io, try a.dupe(u8, local.dir), local.m);
    }

    // Stamp each target with its last parent to deduplicate across sections.
    const seen = try tmp.alloc(usize, nodes.len);
    @memset(seen, nodes.len);
    var edges: std.ArrayList(usize) = .empty;
    for (packages, nodes) |local, *node| {
        edges.clearRetainingCapacity();
        const m = local.m;
        for ([_][]const manifest.Dependency{ m.dependencies.items, m.dev_dependencies.items, m.build_dependencies.items }) |deps| {
            for (deps) |dep| {
                const target = if (dep.path) |p| paths.get(try std.fs.path.resolveAlloc(tmp, &.{ local.dir, p })) else null;
                const id = target orelse (names.get(dep.package orelse dep.name) orelse null) orelse continue;
                if (id == node.id or seen[id] == node.id) continue;
                seen[id] = node.id;
                try edges.append(tmp, id);
            }
        }
        node.deps = try a.dupe(usize, edges.items);
    }
    return nodes;
}

pub fn buildCrateDag(gpa: Allocator, io: Io, workspace_root: []const u8, opts: DagOptions) !CrateDag {
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const tmp = scratch.allocator();
    const root = try std.fs.path.resolveAlloc(tmp, &.{workspace_root});
    const path = try std.fs.path.join(tmp, &.{ root, "Cargo.lock" });
    // Parsed package strings borrow the lock buffer for the life of the DAG.
    const bytes = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(128 << 20)) catch |err| switch (err) {
        error.FileNotFound => {
            const nodes = try manifestNodes(a, tmp, io, root);
            const order = try orderPackages(a, tmp, nodes);
            return .{ .nodes = nodes, .topo_order = order, .arena = arena };
        },
        else => return err,
    };
    const lock = try manifest.parseCargoLock(tmp, bytes);
    const nodes = try a.alloc(CrateNode, lock.packages.items.len);
    var index: PackageIndex = .empty;
    for (nodes, lock.packages.items, 0..) |*node, pkg, id| {
        node.* = .{
            .id = id,
            .name = pkg.name,
            .version = pkg.version,
            .source = pkg.source,
            .deps = try a.alloc(usize, pkg.dependencies.items.len),
        };
        const entry = try index.getOrPut(tmp, pkg.name);
        if (!entry.found_existing) entry.value_ptr.* = .empty;
        try entry.value_ptr.append(tmp, id);
    }
    for (nodes, lock.packages.items) |node, pkg| {
        for (node.deps, pkg.dependencies.items) |*dep, spec| dep.* = try lockedDependency(index, nodes, spec);
    }
    const order = try orderPackages(a, tmp, nodes);
    try localPackages(a, tmp, io, root, index, nodes);
    if (try cargoHome(tmp, opts)) |home| try registryPackages(a, tmp, io, home, nodes);
    return .{ .nodes = nodes, .topo_order = order, .arena = arena };
}
