//! Cargo lockfile and manifest traversal, test execution and blocker prioritization.
const state = @import("climb_state.zig");
const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const manifest = @import("front/manifest.zig");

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

fn cargoManifest(tmp: Allocator, io: Io, dir: []const u8) !?manifest.Manifest {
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
    if (std.c.getenv("CARGO_HOME")) |home| return std.mem.span(home);
    const home = std.c.getenv("HOME") orelse return null;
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

pub const SubprocessResult = struct {
    stdout: []u8,
    stderr: []u8,
    exit_code: ?u8,
    signal: ?u8,
    timed_out: bool,
    elapsed_ms: u64,
    child_pid: std.posix.pid_t,

    pub fn deinit(self: SubprocessResult, gpa: Allocator) void {
        gpa.free(self.stdout);
        gpa.free(self.stderr);
    }
};

fn watchElapsed(io: Io, start: Io.Clock.Timestamp) u64 {
    const ms = start.durationTo(Io.Clock.Timestamp.now(io, .boot)).raw.toMilliseconds();
    return if (ms <= 0) 0 else @intCast(ms);
}

fn watchWait(pid: std.posix.pid_t, status: *c_int, flags: c_int) !bool {
    while (true) {
        const rc = std.c.waitpid(pid, status, flags);
        if (rc >= 0) return rc == pid;
        switch (std.c.errno(rc)) {
            .INTR => continue,
            .CHILD => return error.ChildAlreadyReaped,
            else => return error.WaitFailed,
        }
    }
}

// Only the test driver emits this record, immediately before arming its
// own hard per-test timer. Ordinary output must never renew a watchdog.
pub const test_start = "{\"blaze_test_start\":true}\n";

pub fn runSubprocessWithWatchdog(gpa: Allocator, io: Io, argv: []const []const u8, timeout_ms: u64) !SubprocessResult {
    return watchProcess(gpa, io, argv, timeout_ms, false);
}

fn watchProcess(gpa: Allocator, io: Io, argv: []const []const u8, timeout_ms: u64, progress: bool) !SubprocessResult {
    if (builtin.os.tag == .windows) return error.UnsupportedPlatform;
    var deadline = timeout_ms;
    const start = Io.Clock.Timestamp.now(io, .boot);
    var child = try std.process.spawn(io, .{ .argv = argv, .stdin = .ignore, .stdout = .pipe, .stderr = .pipe });
    const pid = child.id.?;
    defer {
        if (child.id != null) {
            child.kill(io);
        } else {
            child.stdout.?.close(io);
            child.stderr.?.close(io);
        }
    }
    var fds = [_]std.c.pollfd{
        .{ .fd = child.stdout.?.handle, .events = std.c.POLL.IN, .revents = 0 },
        .{ .fd = child.stderr.?.handle, .events = std.c.POLL.IN, .revents = 0 },
    };
    var streams: [2]std.ArrayListUnmanaged(u8) = .{ .empty, .empty };
    defer for (&streams) |*stream| stream.deinit(gpa);
    var status: c_int = 0;
    var timed_out = false;
    const limit = 2 * 1024 * 1024;
    var buf: [16384]u8 = undefined;
    while (true) {
        const elapsed = watchElapsed(io, start);
        if (child.id != null) {
            const done = watchWait(pid, &status, std.posix.W.NOHANG) catch |err| {
                if (err == error.ChildAlreadyReaped) child.id = null;
                return err;
            };
            if (done) {
                child.id = null;
            } else if (elapsed >= deadline) {
                std.posix.kill(pid, .KILL) catch |err| switch (err) {
                    error.ProcessNotFound => {},
                    else => return err,
                };
                _ = watchWait(pid, &status, 0) catch |err| {
                    if (err == error.ChildAlreadyReaped) child.id = null;
                    return err;
                };
                child.id = null;
                timed_out = true;
                break;
            }
        }
        // Descendants can retain a pipe after the direct child exits.
        const delay: c_int = if (child.id == null) 0 else @intCast(@min(10, deadline - elapsed));
        const ready = std.c.poll(&fds, fds.len, delay);
        if (ready < 0) {
            if (std.c.errno(ready) == .INTR) continue;
            return error.PollFailed;
        }
        if (ready == 0 and child.id == null) break;
        for (&fds, &streams) |*fd, *stream| {
            if (fd.revents == 0) continue;
            if (fd.revents & std.c.POLL.NVAL != 0) return error.InvalidPipe;
            // Continue consuming beyond the capture limit to avoid backpressure.
            const n = try std.posix.read(fd.fd, &buf);
            const before = stream.items.len;
            try stream.appendSlice(gpa, buf[0..@min(n, limit - before)]);
            if (progress and stream == &streams[1] and stream.items.len > before) {
                // Include partial records split across reads. Give the parent
                // time to reap a timed-out child and publish its diagnostic.
                const offset = before -| (test_start.len - 1);
                const tail = stream.items[offset..];
                if (std.mem.find(u8, tail, test_start) != null) {
                    deadline = watchElapsed(io, start) +| timeout_ms +| 500;
                    // Control records must not crowd out captured diagnostics.
                    var records = std.mem.splitSequence(u8, tail, test_start);
                    var kept: usize = 0;
                    while (records.next()) |part| {
                        std.mem.copyForwards(u8, tail[kept..][0..part.len], part);
                        kept += part.len;
                    }
                    stream.items.len = offset + kept;
                }
            }
            if (n == 0 or (child.id == null and stream.items.len == limit)) fd.fd = -1;
        }
    }
    const out = try streams[0].toOwnedSlice(gpa);
    errdefer gpa.free(out);
    const sig: u8 = @intCast(status & 0x7f);
    return .{
        .stdout = out,
        .stderr = try streams[1].toOwnedSlice(gpa),
        .child_pid = pid,
        .timed_out = timed_out,
        .elapsed_ms = watchElapsed(io, start),
        .exit_code = if (sig == 0) @intCast((status >> 8) & 0xff) else null,
        .signal = if (sig == 0) null else sig,
    };
}

pub const CrateStatus = enum { PASS, FAIL_EXEC, BLOCKED_LOWER, BLOCKED_TYPECK, BLOCKED_PARSE, TIMEOUT, UNRESOLVED };

pub const CrateError = struct {
    line: ?u32 = null,
    fn_name: ?[]const u8 = null,
    error_class: []const u8,
    symbol_or_construct: []const u8,
    file: ?[]const u8 = null,
    message: []const u8 = "",
};

pub const DiffStatus = enum { skipped, match, mismatch, rustc_failed, rustc_timeout };

pub const CrateRunResult = struct {
    failing_tests: []const []const u8 = &.{},
    crate_id: usize,
    name: []const u8,
    version: []const u8 = "",
    depth: u32 = 0,
    status: CrateStatus,
    elapsed_ms: u64 = 0,
    exit_code: ?u8 = null,
    signal: ?u8 = null,
    passed_tests: u32 = 0,
    failed_tests: u32 = 0,
    errors: []CrateError = &.{},
    diff_status: DiffStatus = .skipped,
    rustc_passed: u32 = 0,
    rustc_failed: u32 = 0,
    raw_stderr_snippet: []const u8 = "",
};

pub const RunOptions = struct {
    inputs: []const state.Input = &.{},
    emit_repros_dir: ?[]const u8 = null,
    blaze_bin: []const u8,
    jobs: usize = 18,
    timeout_ms: u64 = 5_000,
    max_depth: ?u32 = null,
    collect_errors_limit: u32 = 200,
    try_json_errors: bool = true,
    diff_rustc: bool = false,
    rustc_bin: []const u8 = "rustc",
    rustc_timeout_ms: u64 = 10_000,
};

const DiagList = std.ArrayListUnmanaged(CrateError);
fn diagField(v: std.json.Value, keys: []const []const u8) ?[]const u8 {
    for (keys) |key| {
        const field = v.object.get(key) orelse continue;
        if (field == .string) return field.string;
    }
    return null;
}

fn diagJson(a: Allocator, out: *DiagList, v: std.json.Value) Allocator.Error!void {
    if (v == .array) {
        for (v.array.items) |item| try diagJson(a, out, item);
    } else if (v == .object) {
        if (v.object.get("errors")) |items| if (items == .array) return diagJson(a, out, items);
        const class = diagField(v, &.{ "error_class", "kind", "error" }) orelse return;
        try out.append(a, .{
            .error_class = class,
            .symbol_or_construct = diagField(v, &.{ "symbol_or_construct", "symbol", "construct", "name" }) orelse "",
            .fn_name = diagField(v, &.{ "fn_name", "function" }),
            .line = if (v.object.get("line")) |l| if (l == .integer) std.math.cast(u32, l.integer) else null else null,
            .file = diagField(v, &.{"file"}),
            .message = diagField(v, &.{"message"}) orelse "",
        });
    }
}

/// Accept a complete document or individual records mixed with stderr.
pub fn parseJsonErrors(arena: Allocator, input: []const u8) ![]CrateError {
    var out: DiagList = .empty;
    const parse = std.json.parseFromSliceLeaky;
    if (parse(std.json.Value, arena, input, .{ .allocate = .alloc_always })) |doc| {
        try diagJson(arena, &out, doc);
    } else |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        var lines = std.mem.tokenizeScalar(u8, input, '\n');
        while (lines.next()) |line| {
            const trimmed = std.mem.trimStart(u8, line, " \t");
            if (trimmed.len == 0 or (trimmed[0] != '{' and trimmed[0] != '[')) continue;
            const record = parse(std.json.Value, arena, line, .{ .allocate = .alloc_always }) catch |e| switch (e) {
                error.OutOfMemory => return error.OutOfMemory,
                else => continue,
            };
            try diagJson(arena, &out, record);
        }
    }
    return out.items;
}

fn diagWord(s: []const u8) []const u8 {
    return s[0 .. std.mem.findAny(u8, s, " \t") orelse s.len];
}

/// Diagnostic strings borrow the input buffer.
/// Returned details borrow input. Allocate the list in a report arena.
pub fn parseStderrErrors(arena: Allocator, input: []const u8) ![]CrateError {
    const details = [_]struct { prefix: []const u8, class: []const u8 }{
        .{ .prefix = "-> unknown call: ", .class = "UnknownFunction" },
        .{ .prefix = "-> unknown method: ", .class = "UnknownMethod" },
        .{ .prefix = "-> unresolved path ending in ", .class = "UnresolvedPath" },
        .{ .prefix = "-> unexpanded macro: ", .class = "UnexpandedMacro" },
        .{ .prefix = "-> default for ", .class = "MissingDefault" },
    };
    var out: DiagList = .empty;
    var row: ?u32 = null;
    var context: ?[]const u8 = null;
    var file: ?[]const u8 = null;
    var fallback: ?CrateError = null;
    var paired = false;
    var lines = std.mem.tokenizeScalar(u8, input, '\n');
    next_line: while (lines.next()) |raw| {
        const line = std.mem.trim(u8, raw, " \t\r");
        const loc = if (std.mem.findLast(u8, line, " in ")) |i| line[i + 4 ..] else null;
        for (details) |detail| {
            if (!std.mem.startsWith(u8, line, detail.prefix)) continue;
            try out.append(arena, .{
                .error_class = detail.class,
                .symbol_or_construct = diagWord(line[detail.prefix.len..]),
                .line = row,
                .fn_name = context,
                .file = loc orelse file,
                .message = line,
            });
            paired = true;
            continue :next_line;
        }
        const lower = "blaze: lower error ";
        const generic = "blaze: error: ";
        if (std.mem.startsWith(u8, line, lower)) {
            if (paired) {
                const last = &out.items[out.items.len - 1];
                if (last.file == null) last.file = loc;
            } else try out.append(arena, .{
                .error_class = diagWord(line[lower.len..]),
                .symbol_or_construct = context orelse loc orelse "",
                .line = row,
                .fn_name = context,
                .file = file orelse loc,
                .message = line,
            });
            paired = false;
            context = null;
            row = null;
            file = null;
        } else if (std.mem.startsWith(u8, line, generic)) {
            fallback = .{
                .error_class = diagWord(line[generic.len..]),
                .symbol_or_construct = context orelse "",
                .file = file,
                .message = line,
            };
        } else if (std.mem.find(u8, line, ": ")) |i| {
            const tail = line[i + 2 ..];
            const at = std.mem.find(u8, tail, " at ") orelse continue;
            var parts = std.mem.splitScalar(u8, line[0..i], ':');
            const path = parts.first();
            const number = std.fmt.parseInt(u32, parts.next() orelse continue, 10) catch continue;
            _ = std.fmt.parseInt(u32, parts.next() orelse continue, 10) catch continue;
            row = number;
            context = tail[0..at];
            file = path;
        }
    }
    if (out.items.len == 0) {
        if (fallback) |err| try out.append(arena, err);
    }
    return out.items;
}

fn classifyFailure(input: []const u8) CrateStatus {
    const has = std.ascii.findIgnoreCase;
    if (std.mem.eql(u8, input, "CompileError")) return .BLOCKED_PARSE;
    if (std.mem.eql(u8, input, "UnsupportedConstruct")) return .BLOCKED_LOWER;
    if (has(input, "parse error") != null or has(input, "ParseError") != null or has(input, "ParseFailed") != null or has(input, "syntax error") != null) return .BLOCKED_PARSE;
    if (has(input, "typeck") != null or has(input, "type check") != null or has(input, "TypeMismatch") != null or has(input, "type error") != null) return .BLOCKED_TYPECK;
    if (has(input, "lower") != null or has(input, "-> ") != null or has(input, "UnknownFunction") != null or has(input, "UnknownMethod") != null or has(input, "UnresolvedPath") != null or has(input, "UnexpandedMacro") != null or has(input, "MissingDefault") != null) return .BLOCKED_LOWER;
    return .FAIL_EXEC;
}

pub const LowerModule = enum {
    expr,
    call,
    methods,
    iter,
    traits,
    stdlib,

    pub fn path(self: LowerModule) []const u8 {
        return switch (self) {
            inline else => |m| "lower/" ++ @tagName(m) ++ ".zig",
        };
    }
};

pub fn routeLowerModule(error_class: []const u8, symbol_or_construct: []const u8) LowerModule {
    const sym = symbol_or_construct;
    for ([_][]const u8{ "std::", "core::", "alloc::", "libc::" }) |prefix| {
        if (std.mem.startsWith(u8, sym, prefix)) return .stdlib;
    }
    const method = std.mem.trimStart(u8, sym, ".");
    for ([_][]const u8{
        "iter",         "iter_mut",     "into_iter", "next",     "map",       "flat_map",
        "filter",       "filter_map",   "collect",   "fold",     "enumerate", "zip",
        "chain",        "take",         "skip",      "rev",      "for_each",  "any",
        "all",          "find",         "position",  "peekable", "expr_for",  "Iterator",
        "IntoIterator", "FromIterator",
    }) |name| {
        if (std.mem.eql(u8, method, name)) return .iter;
    }
    if (std.mem.find(u8, error_class, "Iter") != null) return .iter;
    if (std.mem.find(u8, error_class, "Trait") != null or std.mem.eql(u8, error_class, "MissingDefault")) return .traits;
    for ([_][]const u8{ "Default", "Clone", "Debug", "Display", "From", "Into", "AsRef", "Deref", "Drop", "DynTrait", "Vtable" }) |name| {
        if (std.mem.eql(u8, method, name)) return .traits;
    }
    for ([_][]const u8{ "catch_unwind", "create_dir", "read_to_string", "max_value", "min_value", "from_utf8" }) |name| {
        if (std.mem.eql(u8, method, name)) return .stdlib;
    }
    if (std.mem.find(u8, error_class, "Method") != null) return .methods;
    if (std.mem.find(u8, error_class, "Function") != null or std.mem.find(u8, error_class, "Call") != null) return .call;
    if (std.mem.eql(u8, error_class, "UnresolvedPath")) return .stdlib;
    return .expr;
}

pub const BlockerCluster = struct {
    owner: []const u8 = "",
    error_class: []const u8,
    symbol_or_construct: []const u8,
    total_hits: usize,
    crates_affected: [][]const u8,
    crates_exclusively_blocked_count: usize,
    suggested_lower_module: LowerModule,
    bellman_ev: u64,
};

fn blockerBefore(_: void, a: BlockerCluster, b: BlockerCluster) bool {
    if (a.bellman_ev != b.bellman_ev) return a.bellman_ev > b.bellman_ev;
    const order = std.mem.order(u8, a.error_class, b.error_class);
    if (order != .eq) return order == .lt;
    return std.mem.order(u8, a.symbol_or_construct, b.symbol_or_construct) == .lt;
}

/// One result per crate. Names and diagnostics borrow the input. Free each
/// crates_affected slice and then the returned slice, or use an arena.
pub fn rankBlockers(gpa: Allocator, results: []const CrateRunResult) ![]BlockerCluster {
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const a = scratch.allocator();
    const Group = struct {
        key: CrateError,
        owner: []const u8,
        hits: usize = 0,
        names: std.ArrayListUnmanaged([]const u8) = .empty,
        exclusive: usize = 0,
        last: ?usize = null,
    };
    var groups: std.StringHashMapUnmanaged(Group) = .empty;
    for (results, 0..) |r, i| {
        if (r.status == .PASS or r.errors.len == 0) continue;
        var distinct: usize = 0;
        var last_key: []const u8 = undefined;
        for (r.errors) |e| {
            // Length prefix makes the key unambiguous even for symbols containing colons.
            last_key = try std.fmt.allocPrint(a, "{d}:{s}{s}", .{ e.error_class.len, e.error_class, e.symbol_or_construct });
            const slot = try groups.getOrPut(a, last_key);
            const group = slot.value_ptr;
            if (!slot.found_existing) group.* = .{ .key = e, .owner = state.owner(r.status, e) };
            group.hits += 1;
            if (group.last != i) {
                group.last = i;
                distinct += 1;
                try group.names.append(a, r.name);
            }
        }
        if (distinct == 1) groups.getPtr(last_key).?.exclusive += 1;
    }
    const out = try gpa.alloc(BlockerCluster, groups.count());
    var filled: usize = 0;
    errdefer {
        for (out[0..filled]) |b| gpa.free(b.crates_affected);
        gpa.free(out);
    }
    var it = groups.valueIterator();
    while (it.next()) |group| {
        const key = group.key;
        out[filled] = .{
            .owner = group.owner,
            .error_class = key.error_class,
            .symbol_or_construct = key.symbol_or_construct,
            .total_hits = group.hits,
            .crates_affected = try gpa.dupe([]const u8, group.names.items),
            .crates_exclusively_blocked_count = group.exclusive,
            .suggested_lower_module = routeLowerModule(key.error_class, key.symbol_or_construct),
            .bellman_ev = (group.exclusive * 10 + group.names.items.len) * 100 + group.hits,
        };
        filled += 1;
    }
    std.mem.sort(BlockerCluster, out, {}, blockerBefore);
    return out;
}

fn testCount(output: []const u8, label: []const u8) u32 {
    const end = std.mem.findLast(u8, output, label) orelse return 0;
    var start = end;
    while (start > 0 and std.ascii.isDigit(output[start - 1])) start -= 1;
    return std.fmt.parseInt(u32, output[start..end], 10) catch 0;
}

pub fn classifyDiff(blaze: CrateRunResult, oracle: SubprocessResult) DiffStatus {
    if (oracle.timed_out) return .rustc_timeout;
    if (oracle.exit_code == null or oracle.exit_code != blaze.exit_code or
        testCount(oracle.stdout, " passed") != blaze.passed_tests or
        testCount(oracle.stdout, " failed") != blaze.failed_tests) return .mismatch;
    return .match;
}

fn oracleRun(io: Io, opts: RunOptions, entry: []const u8, result: *CrateRunResult) !DiffStatus {
    if (builtin.os.tag == .windows) return error.UnsupportedPlatform;
    const a = std.heap.page_allocator;
    var nonce: u128 = undefined;
    try io.randomSecure(std.mem.asBytes(&nonce));
    var buf: [96]u8 = undefined;
    const suffix = "/tests";
    const bin = try std.fmt.bufPrint(&buf, "/tmp/blaze-climb-{x}" ++ suffix, .{nonce});
    const dir = bin[0 .. bin.len - suffix.len];
    try Io.Dir.cwd().createDir(io, dir, .fromMode(0o700));
    defer Io.Dir.cwd().deleteTree(io, dir) catch |err| {
        std.log.err("cleanup {s}: {t}", .{ dir, err });
    };
    const build = runSubprocessWithWatchdog(a, io, &.{ opts.rustc_bin, "--test", entry, "-o", bin }, opts.rustc_timeout_ms) catch |err| switch (err) {
        error.FileNotFound => return .rustc_failed,
        else => return err,
    };
    defer build.deinit(a);
    if (build.timed_out) return .rustc_timeout;
    if (build.exit_code != 0) return .rustc_failed;
    const run = try runSubprocessWithWatchdog(a, io, &.{bin}, opts.rustc_timeout_ms);
    defer run.deinit(a);
    result.rustc_passed = testCount(run.stdout, " passed");
    result.rustc_failed = testCount(run.stdout, " failed");
    return classifyDiff(result.*, run);
}

pub const ClimbReport = struct {
    delta: state.Delta = .{},
    tracks: []const state.Track = &.{},
    results: []CrateRunResult,
    blockers: []BlockerCluster,
    arena_state: std.heap.ArenaAllocator.State = .init,

    pub fn deinit(self: ClimbReport, gpa: Allocator) void {
        self.arena_state.promote(gpa).deinit();
    }
};

fn rejectedOptions(s: []const u8) bool {
    return (std.mem.find(u8, s, "unexpected or incomplete option") != null or std.mem.find(u8, s, "unknown option") != null) and
        (std.mem.find(u8, s, "--collect-errors") != null or std.mem.find(u8, s, "--json-errors") != null or std.mem.find(u8, s, "--timeout-ms") != null or std.mem.find(u8, s, "--climb-progress") != null);
}

fn dependencyAliases(tmp: Allocator, package: manifest.Manifest) !std.StringHashMapUnmanaged(std.ArrayList([]const u8)) {
    const macro = @import("front/macro.zig");
    const options = @import("sema/workspace.zig").LoadOptions{ .include_tests = true };
    const cfg = macro.CfgEnv{ .is_test = options.include_tests };
    var aliases: std.StringHashMapUnmanaged(std.ArrayList([]const u8)) = .empty;
    for ([_][]const manifest.Dependency{ package.dependencies.items, package.dev_dependencies.items, package.build_dependencies.items }) |group| {
        for (group) |dep| {
            const entry = try aliases.getOrPut(tmp, dep.package orelse dep.name);
            if (!entry.found_existing) entry.value_ptr.* = .empty;
            // CargoGraph activates optional dependencies from the feature closure.
            // An unconditional override would load them even when disabled.
            if (dep.optional) continue;
            if (dep.target) |target| {
                if (!std.mem.eql(u8, target, options.target) and !try macro.evalCfg(tmp, &cfg, target)) continue;
            }
            try entry.value_ptr.append(tmp, dep.name);
        }
    }
    return aliases;
}

const ClimbPool = struct {
    io: Io,
    opts: RunOptions,
    results: []CrateRunResult,
    dag: *const CrateDag,
    cursor: std.atomic.Value(usize) = .init(0),
    json: std.atomic.Value(bool),
    timeout: []const u8,
    collect: []const u8,
    alloc: Allocator,
    mutex: Io.Mutex = .init,

    fn worker(pool: *ClimbPool, failure: *?anyerror) void {
        while (true) {
            const index = pool.cursor.fetchAdd(1, .monotonic);
            if (index >= pool.results.len) return;
            const node = pool.dag.nodes[pool.dag.topo_order[index]];
            pool.results[index] = pool.run(node) catch |err| {
                failure.* = err;
                return;
            };
        }
    }

    fn run(pool: *ClimbPool, node: CrateNode) !CrateRunResult {
        const opts = pool.opts;
        const a = pool.alloc;
        var r: CrateRunResult = .{ .crate_id = node.id, .name = node.name, .version = node.version, .depth = node.depth, .status = .UNRESOLVED };
        if (opts.inputs.len != 0 and opts.inputs[node.id].reuse) {
            const old = opts.inputs[node.id].old.?;
            r.status = .PASS;
            r.exit_code = 0;
            r.elapsed_ms = old.elapsed_ms;
            r.passed_tests = old.pass_count;
            return r;
        }
        const dir = node.dir_path orelse return r;
        const entry = node.entry_path orelse return r;
        const scratch = std.heap.page_allocator;
        var arena = std.heap.ArenaAllocator.init(scratch);
        defer arena.deinit();
        const tmp = arena.allocator();
        var args: std.ArrayList([]const u8) = .empty;
        try args.appendSlice(tmp, &.{ opts.blaze_bin, "test", dir });
        if (!node.is_workspace_member and node.source != null) {
            // Cargo.lock contains edges for every platform. Explicit overrides
            // bypass CargoGraph's target selection, so apply it before injection.
            const package = try cargoManifest(tmp, pool.io, dir) orelse return error.MissingDependencyManifest;
            const aliases = try dependencyAliases(tmp, package);
            for (node.deps) |id| {
                const dep = pool.dag.nodes[id];
                // CargoGraph.resolve loads the root source file directly for overrides.
                const path = dep.entry_path orelse continue;
                // An empty list means all declarations were target-disabled.
                // Keep lock-only edges that have no declaration in this manifest.
                const names: []const []const u8 = if (aliases.get(dep.name)) |list| list.items else &.{dep.name};
                for (names) |name| try args.appendSlice(tmp, &.{ "--dep", try std.fmt.allocPrint(tmp, "{s}={s}", .{ name, path }) });
            }
        }
        const legacy_len = args.items.len;
        try args.appendSlice(tmp, &.{ pool.collect, "--json-errors", pool.timeout, "--climb-progress" });
        while (true) {
            const json = pool.json.load(.acquire);
            const proc = try watchProcess(scratch, pool.io, if (json) args.items else args.items[0..legacy_len], opts.timeout_ms, json);
            defer proc.deinit(scratch);
            r.elapsed_ms += proc.elapsed_ms;
            if (json and !proc.timed_out and rejectedOptions(proc.stderr)) {
                pool.json.store(false, .release);
                continue;
            }
            r.exit_code = proc.exit_code;
            r.signal = proc.signal;
            r.passed_tests = testCount(proc.stdout, " passed");
            r.failed_tests = testCount(proc.stdout, " failed");
            if (proc.timed_out) {
                r.status = .TIMEOUT;
                pool.mutex.lockUncancelable(pool.io);
                defer pool.mutex.unlock(pool.io);
                r.raw_stderr_snippet = try a.dupe(u8, proc.stderr[0..@min(2048, proc.stderr.len)]);
                r.errors = try a.dupe(CrateError, &.{.{
                    .error_class = "Timeout",
                    .symbol_or_construct = "watchdog_timeout",
                    .message = "exceeded per-crate wall watchdog",
                }});
            } else if (proc.exit_code == 0 and r.failed_tests == 0) {
                r.status = .PASS;
                if (opts.diff_rustc and node.depth == 0) r.diff_status = try oracleRun(pool.io, opts, entry, &r);
                pool.mutex.lockUncancelable(pool.io);
                defer pool.mutex.unlock(pool.io);
                r.raw_stderr_snippet = try a.dupe(u8, proc.stderr[0..@min(2048, proc.stderr.len)]);
            } else {
                r.status = classifyFailure(proc.stderr);
                pool.mutex.lockUncancelable(pool.io);
                defer pool.mutex.unlock(pool.io);
                r.raw_stderr_snippet = try a.dupe(u8, proc.stderr[0..@min(2048, proc.stderr.len)]);
                var names: std.ArrayList([]const u8) = .empty;
                var lines = std.mem.tokenizeScalar(u8, proc.stdout, '\n');
                while (lines.next()) |line| {
                    const suffix = " ... FAILED";
                    if (std.mem.startsWith(u8, line, "test ") and std.mem.endsWith(u8, line, suffix) and line.len > 5 + suffix.len) try names.append(a, try a.dupe(u8, line[5 .. line.len - suffix.len]));
                }
                r.failing_tests = names.items;
                if (json) {
                    r.errors = try parseJsonErrors(a, proc.stderr);
                    if (r.errors.len == 0) r.errors = try parseJsonErrors(a, proc.stdout);
                    for (r.errors) |diag| {
                        if (std.mem.eql(u8, diag.error_class, "TestTimeout")) {
                            r.status = .TIMEOUT;
                            break;
                        }
                    }
                }
                if (r.errors.len == 0) r.errors = try parseStderrErrors(a, try a.dupe(u8, proc.stderr));
                if (r.status == .FAIL_EXEC and r.errors.len != 0) r.status = classifyFailure(r.errors[0].error_class);
            }
            return r;
        }
    }
};

/// Result names borrow the DAG. As with std.heap.ArenaAllocator, the backing
/// allocator must support concurrent allocations when jobs > 1.
pub fn runClimb(gpa: Allocator, io: Io, dag: *const CrateDag, opts: RunOptions) !ClimbReport {
    if (opts.jobs == 0) return error.InvalidJobs;
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    var count: usize = 0;
    for (dag.topo_order) |id| {
        if (dag.nodes[id].depth > (opts.max_depth orelse std.math.maxInt(u32))) break;
        count += 1;
    }
    const jobs = @min(count, opts.jobs);
    var pool: ClimbPool = .{
        .io = io,
        .opts = opts,
        .dag = dag,
        .alloc = a,
        .results = try a.alloc(CrateRunResult, count),
        .json = .init(opts.try_json_errors),
        .timeout = try std.fmt.allocPrint(a, "--timeout-ms={d}", .{opts.timeout_ms}),
        .collect = try std.fmt.allocPrint(a, "--collect-errors={d}", .{opts.collect_errors_limit}),
    };
    const threads = try gpa.alloc(std.Thread, jobs);
    defer gpa.free(threads);
    const failures = try gpa.alloc(?anyerror, jobs);
    defer gpa.free(failures);
    @memset(failures, null);
    {
        var started: usize = 0;
        defer for (threads[0..started]) |t| t.join();
        for (threads, failures) |*t, *failure| {
            t.* = try std.Thread.spawn(.{}, ClimbPool.worker, .{ &pool, failure });
            started += 1;
        }
    }
    for (failures) |failure| if (failure) |err| return err;
    for (pool.results) |*r| {
        if (r.status == .PASS or r.errors.len != 0) continue;
        r.errors = try a.alloc(CrateError, @max(1, r.failing_tests.len));
        for (r.errors, 0..) |*e, i| e.* = .{ .error_class = @tagName(r.status), .symbol_or_construct = if (r.failing_tests.len != 0) r.failing_tests[i] else r.name };
    }
    const blockers = try rankBlockers(a, pool.results);
    return .{ .results = pool.results, .blockers = blockers, .arena_state = arena.state };
}

pub const StatusSummary = struct {
    pass: usize = 0,
    fail_exec: usize = 0,
    blocked_lower: usize = 0,
    blocked_typeck: usize = 0,
    blocked_parse: usize = 0,
    timeout: usize = 0,
    unresolved: usize = 0,

    pub fn fromResults(results: []const CrateRunResult) StatusSummary {
        var s: StatusSummary = .{};
        for (results) |r| switch (r.status) {
            .PASS => s.pass += 1,
            .FAIL_EXEC => s.fail_exec += 1,
            .BLOCKED_LOWER => s.blocked_lower += 1,
            .BLOCKED_TYPECK => s.blocked_typeck += 1,
            .BLOCKED_PARSE => s.blocked_parse += 1,
            .TIMEOUT => s.timeout += 1,
            .UNRESOLVED => s.unresolved += 1,
        };
        return s;
    }
};

pub fn writeReportTable(writer: anytype, dag: *const CrateDag, report: *const ClimbReport) !void {
    const s = StatusSummary.fromResults(report.results);
    try writer.print(
        "{d} crates, {d} leaves, max depth {d} | PASS={d} FAIL_EXEC={d} LOWER={d} TYPECK={d} PARSE={d} TIMEOUT={d} UNRESOLVED={d}\nDEPTH  STATUS  MS  PASS/FAIL  DIFF  CRATE\n",
        .{ dag.nodes.len, dag.leafCount(), dag.maxDepth(), s.pass, s.fail_exec, s.blocked_lower, s.blocked_typeck, s.blocked_parse, s.timeout, s.unresolved },
    );
    for (report.results) |r| try writer.print("{d}  {t}  {d}  {d}/{d}  {t}  {s} {s}\n", .{ r.depth, r.status, r.elapsed_ms, r.passed_tests, r.failed_tests, r.diff_status, r.name, r.version });
    try writer.writeAll("EV  HITS  EXCLUSIVE/TOTAL  MODULE  BLOCKER\n");
    for (report.blockers) |b| try writer.print("{d}  {d}  {d}/{d}  {s}  {s} {s}\n", .{ b.bellman_ev, b.total_hits, b.crates_exclusively_blocked_count, b.crates_affected.len, b.owner, b.error_class, b.symbol_or_construct });
}

pub fn writeReportJson(writer: anytype, dag: *const CrateDag, report: *const ClimbReport) !void {
    const s = StatusSummary.fromResults(report.results);
    try std.json.Stringify.value(.{
        .crate_count = dag.nodes.len,
        .leaf_count = dag.leafCount(),
        .max_depth = dag.maxDepth(),
        .summary = s,
        .results = report.results,
        .blockers = report.blockers,
        .tracks = report.tracks,
        .delta = .{ .newly_pass = report.delta.newly_pass.items, .regressions = report.delta.regressions, .unchanged = report.delta.unchanged, .blocked = report.delta.blocked, .reused = report.delta.reused },
    }, .{}, writer);
    try writer.writeAll("\n");
}

const ui = @import("report/mod.zig");

/// The caller owns the arena and keeps the climb results alive through rendering.
pub fn buildUnifiedReport(a: Allocator, subject: []const u8, dag: *const CrateDag, r: *const ClimbReport) !ui.Report {
    const rows = try a.alloc(ui.ClimbRow, r.results.len);
    var aggregate_ms: f64 = 0;
    var diff_failed = false;
    for (r.results, rows) |result, *row| {
        row.* = .{
            .depth = result.depth,
            .name = result.name,
            .version = result.version,
            .status = switch (result.status) {
                .PASS => .pass,
                .FAIL_EXEC => .exec,
                .BLOCKED_LOWER => .lower,
                .BLOCKED_TYPECK => .sema,
                .BLOCKED_PARSE => .parse,
                .TIMEOUT => .timeout,
                .UNRESOLVED => .skipped,
            },
            .elapsed_ms = @floatFromInt(result.elapsed_ms),
            .passed_tests = result.passed_tests,
            .failed_tests = result.failed_tests,
            .diff_status = @tagName(result.diff_status),
        };
        aggregate_ms += row.elapsed_ms;
        if (result.diff_status != .skipped and result.diff_status != .match) diff_failed = true;
    }
    const blockers = try a.alloc(ui.BlockerRow, r.blockers.len);
    for (r.blockers, blockers) |b, *row| row.* = .{
        .bellman_ev = b.bellman_ev,
        .hits = std.math.cast(u32, b.total_hits) orelse return error.Overflow,
        .exclusive_crates = std.math.cast(u32, b.crates_exclusively_blocked_count) orelse return error.Overflow,
        .affected_crates = std.math.cast(u32, b.crates_affected.len) orelse return error.Overflow,
        .module_path = b.owner,
        .error_class = b.error_class,
        .symbol = b.symbol_or_construct,
    };
    var rep = ui.climbReport(subject, aggregate_ms, rows, blockers);
    if (diff_failed) {
        rep.header.status = .err;
        rep.header.summary = "Differential check failed";
    }
    const s = StatusSummary.fromResults(r.results);
    rep.metrics = try a.dupe(ui.MetricChip, &.{
        .{ .label = "Crates", .value = try std.fmt.allocPrint(a, "{d}", .{dag.nodes.len}) },
        .{ .label = "Leaves", .value = try std.fmt.allocPrint(a, "{d}", .{dag.leafCount()}) },
        .{ .label = "Max depth", .value = try std.fmt.allocPrint(a, "{d}", .{dag.maxDepth()}) },
        .{ .label = "Passed", .value = try std.fmt.allocPrint(a, "{d}", .{s.pass}), .tone = .ok },
        .{ .label = "Blockers", .value = try std.fmt.allocPrint(a, "{d}", .{blockers.len}), .tone = if (blockers.len == 0) .ok else .err },
    });
    return rep;
}

pub fn runCli(gpa: Allocator, io: Io, args: []const []const u8, stdout: anytype) !u8 {
    var buf: [4096]u8 = undefined;
    var stderr: Io.File.Writer = .init(.stderr(), io, &buf);
    const status = try runCliWithOutput(gpa, io, args, stdout, &stderr.interface, null, null);
    try stderr.interface.flush();
    return status;
}

pub fn runCliWithOutput(gpa: Allocator, io: Io, args: []const []const u8, stdout: anytype, stderr: anytype, explicit_format: ?ui.Format, report_html: ?[]const u8) !u8 {
    var cfg: ui.OutputConfig = .{ .explicit_format = explicit_format, .report_html = report_html };
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const tmp = arena.allocator();
    var opts: RunOptions = .{ .blaze_bin = "" };
    var root: ?[]const u8 = null;
    var state_path: ?[]const u8 = null;
    var failed_only = false;
    var top: usize = 8;
    var json = false;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        const eq = std.mem.eql;
        if (try cfg.consume(args, &i)) continue;
        if (eq(u8, arg, "--failed-only")) {
            failed_only = true;
        } else if (eq(u8, arg, "--json")) {
            json = true;
        } else if (eq(u8, arg, "--diff-rustc")) {
            opts.diff_rustc = true;
        } else if (std.mem.startsWith(u8, arg, "-")) {
            const end = std.mem.findScalar(u8, arg, '=') orelse arg.len;
            const key = arg[0..end];
            const value = if (end < arg.len) arg[end + 1 ..] else blk: {
                i += 1;
                if (i >= args.len) return error.MissingOptionValue;
                break :blk args[i];
            };
            if (value.len == 0) return error.MissingOptionValue;
            if (eq(u8, key, "--state")) {
                state_path = value;
            } else if (eq(u8, key, "--top")) {
                top = try std.fmt.parseInt(usize, value, 10);
            } else if (eq(u8, key, "--blaze")) {
                opts.blaze_bin = value;
            } else if (eq(u8, key, "--emit-repros")) {
                opts.emit_repros_dir = value;
            } else if (eq(u8, key, "--jobs")) {
                opts.jobs = try std.fmt.parseInt(usize, value, 10);
            } else if (eq(u8, key, "--timeout-ms")) {
                opts.timeout_ms = try std.fmt.parseInt(u64, value, 10);
            } else if (eq(u8, key, "--max-depth")) {
                opts.max_depth = try std.fmt.parseInt(u32, value, 10);
            } else return error.UnknownOption;
        } else if (root == null) {
            root = arg;
        } else return error.MultipleRoots;
    }
    if (opts.blaze_bin.len == 0) opts.blaze_bin = std.process.executablePathAlloc(io, tmp) catch "blaze-zig";
    var dag = try buildCrateDag(gpa, io, root orelse return error.MissingRoot, .{});
    defer dag.deinit(gpa);
    const start = Io.Clock.Timestamp.now(io, .boot);
    const ledger_path = state_path orelse try std.fs.path.join(tmp, &.{ root.?, ".blaze", "climb-state.json" });
    const prev = try state.Ledger.load(tmp, io, ledger_path);
    opts.inputs = try state.prepare(tmp, io, &dag, prev, failed_only and !opts.diff_rustc, opts.max_depth);
    var report = try runClimb(gpa, io, &dag, opts);
    defer report.deinit(gpa);
    const next = try state.finish(tmp, &dag, opts.inputs, prev.epoch + 1, &report, top);
    try next.save(tmp, io, ledger_path);
    try report.delta.print(stderr);
    if (!json) for (report.tracks) |track| {
        try stderr.print("Track {s}\n", .{track.file});
        for (track.blockers) |b| try stderr.print("  EV={d} unlock={d} hits={d} {s} {s}\n", .{ b.bellman_ev, b.crates_unlocked, b.hits, b.kind, b.symbol });
    };
    const elapsed = watchElapsed(io, start);
    if (opts.emit_repros_dir) |dir| _ = try emitRepros(gpa, io, dir, &dag, &report);
    const is_tty = if (builtin.os.tag == .windows) false else std.c.isatty(1) != 0;
    cfg.format = ui.detectFormatFromEnv(is_tty, cfg.explicit_format);
    const unified = !json and cfg.unified();
    if (unified or cfg.report_html != null) {
        var rep = try buildUnifiedReport(tmp, root orelse return error.MissingRoot, &dag, &report);
        rep.header.total_ms = @floatFromInt(elapsed);
        if (cfg.report_html) |path| try ui.writeHtmlReport(io, path, rep);
        if (unified) switch (cfg.format) {
            .plain, .tty => try ui.render(rep, cfg.format, stderr),
            .json, .agent, .html => try ui.render(rep, cfg.format, stdout),
        };
    }
    if (json) try writeReportJson(stdout, &dag, &report) else if (!unified) try writeReportTable(stdout, &dag, &report);
    for (report.results) |r| {
        if (r.status != .PASS or (r.diff_status != .skipped and r.diff_status != .match)) return 1;
    }
    return 0;
}

fn reproStem(buf: *[32]u8, text: []const u8) []const u8 {
    const stem = buf[0..@min(buf.len, text.len)];
    for (stem, text[0..stem.len]) |*out, c| out.* = if (std.ascii.isAlphanumeric(c)) c else '_';
    return stem;
}

fn reproContext(a: Allocator, io: Io, writer: *Io.Writer, dir: ?[]const u8, file: []const u8, symbol: []const u8) !void {
    const path = if (std.fs.path.isAbsolute(file) or dir == null) file else try std.fs.path.join(a, &.{ dir.?, file });
    const source = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(256 * 1024)) catch |err| switch (err) {
        error.OutOfMemory, error.Canceled => return err,
        else => return writer.print("// Source unavailable ({s})\n", .{@errorName(err)}),
    };
    const pos = std.mem.find(u8, source, symbol) orelse 0;
    const start = std.mem.countScalar(u8, source[0..pos], '\n') -| 14;
    var lines = std.mem.splitScalar(u8, source, '\n');
    for (0..start) |_| _ = lines.next();
    for (0..30) |_| {
        const line = lines.next() orelse break;
        try writer.print("// {s}\n", .{std.mem.trimEnd(u8, line, "\r")});
    }
}

pub fn emitRepros(gpa: Allocator, io: Io, dir_path: []const u8, dag: *const CrateDag, report: *const ClimbReport) !usize {
    try Io.Dir.cwd().createDirPath(io, dir_path);
    var dir = try Io.Dir.cwd().openDir(io, dir_path, .{});
    defer dir.close(io);
    var index: Io.Writer.Allocating = .init(gpa);
    defer index.deinit();
    try index.writer.writeByte('[');
    const count = @min(50, report.blockers.len);
    for (report.blockers[0..count], 1..) |b, rank| {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();
        var class: [32]u8 = undefined;
        var sym: [32]u8 = undefined;
        const file = try std.fmt.allocPrint(a, "repro_{d:0>3}_{s}_{s}.rs", .{ rank, reproStem(&class, b.error_class), reproStem(&sym, b.symbol_or_construct) });
        const match = search: for (report.results) |r| {
            if (r.status == .PASS) continue;
            for (r.errors) |e| {
                if (std.mem.eql(u8, e.error_class, b.error_class) and std.mem.eql(u8, e.symbol_or_construct, b.symbol_or_construct)) {
                    break :search .{ .diag = e, .node = dag.nodes[r.crate_id] };
                }
            }
        } else return error.MissingBlockerDiagnostic;
        const diag = match.diag;
        const node = match.node;
        const source = diag.file orelse node.entry_path;
        const metadata = try std.json.Stringify.valueAlloc(a, .{
            .rank = rank,
            .file = file,
            .bellman_ev = b.bellman_ev,
            .error_class = b.error_class,
            .symbol_or_construct = b.symbol_or_construct,
            .suggested_lower_module = b.suggested_lower_module,
            .crates_affected = b.crates_affected,
            .source_file = source,
            .message = diag.message,
            .crate_dir = node.dir_path,
        }, .{});
        if (rank > 1) try index.writer.writeByte(',');
        try index.writer.writeAll(metadata);
        var out: Io.Writer.Allocating = .init(a);
        try out.writer.print("// {s}\n// Quick repro (<1s target): blaze test {s}\n// Source context\n", .{ metadata, file });
        if (source) |path| try reproContext(a, io, &out.writer, node.dir_path, path, b.symbol_or_construct);
        try out.writer.writeAll("\n#[test]\nfn repro_blocker() {}\n");
        try dir.writeFile(io, .{ .sub_path = file, .data = out.written() });
    }
    try index.writer.writeAll("]\n");
    try dir.writeFile(io, .{ .sub_path = "index.json", .data = index.written() });
    return count;
}

test "emitRepros through --emit-repros=<dir> writes ranked context and index" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const gpa = t.allocator;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = @as([40]u8, @splat(10)) ++ "fn example() { foo::bar(); }\n" });
    const package = "name = \"tiny\"\nversion = \"1.0.0\"\n";
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "[package]\n" ++ package });
    try tmp.dir.writeFile(io, .{ .sub_path = "fixture", .data =
        \\#!/bin/sh
        \\echo '{"error_class":"Bad/Call","symbol":"foo::bar","file":"src/lib.rs","message":"missing"}' >&2
        \\exit 1
        \\
    });
    try tmp.dir.setFilePermissions(io, "fixture", .fromMode(0o755), .{});
    const fixture = try tmp.dir.realPathFileAlloc(io, "fixture", gpa);
    defer gpa.free(fixture);
    const opt = try std.fmt.allocPrint(gpa, "--emit-repros={s}/out", .{root});
    defer gpa.free(opt);
    var out: Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    try t.expectEqual(1, try runCli(gpa, io, &.{ root, "--blaze", fixture, "--jobs=1", opt }, &out.writer));
    const name = "repro_001_Bad_Call_foo__bar.rs";
    const index = try tmp.dir.readFileAlloc(io, "out/index.json", gpa, .limited(4096));
    defer gpa.free(index);
    const parsed = try std.json.parseFromSlice(std.json.Value, gpa, index, .{});
    defer parsed.deinit();
    try t.expectEqual(1, parsed.value.array.items.len);
    try t.expectEqualStrings(name, parsed.value.array.items[0].object.get("file").?.string);
    const repro = try tmp.dir.readFileAlloc(io, "out/" ++ name, gpa, .limited(4096));
    defer gpa.free(repro);
    try t.expect(std.mem.find(u8, repro, "// fn example() { foo::bar(); }") != null);
    try t.expect(std.mem.endsWith(u8, repro, "#[test]\nfn repro_blocker() {}\n"));
}

test "climb registry overrides respect target selection and dependency aliases" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const tmp = arena.allocator();
    const package = try manifest.parse(tmp,
        \\[package]
        \\name = "sample"
        \\version = "0.1.0"
        \\[dependencies]
        \\renamed = { package = "actual", version = "1" }
        \\extra = { version = "1", optional = true }
        \\[target.'cfg(windows)'.dependencies]
        \\windows-only = "1"
    );
    const aliases = try dependencyAliases(tmp, package);
    try std.testing.expectEqualStrings("renamed", aliases.get("actual").?.items[0]);
    try std.testing.expectEqual(0, aliases.get("extra").?.items.len);
    try std.testing.expectEqual(0, aliases.get("windows-only").?.items.len);
}
