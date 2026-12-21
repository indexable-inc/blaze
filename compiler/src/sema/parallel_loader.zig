//! Priority-scheduled discovery and expansion with ordered DFS publication.
const std = @import("std");
const Allocator = std.mem.Allocator;
const cas = @import("../cas.zig");
const pool_api = @import("../fast/work_pool.zig");
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser.zig");
const manifest = @import("../front/manifest.zig");
const macro = @import("../front/macro.zig");

const api = @import("workspace.zig");
const Workspace = api.Workspace;
const Worker = pool_api.WorkerCtx;
const dep_store = @import("../store/item_store.zig");
const SysrootTier = api.SysrootTier;
const metadata = "@blaze.inputs";
pub const CrateLoadSpec = struct {
    crate_id: u32,
    name: []const u8,
    root_path: []const u8,
    cfg: macro.CfgEnv,
    locked: ?*const manifest.LockPackage = null,
};

pub fn ensureShards(gpa: Allocator, ws: *Workspace, count: usize) !void {
    if (ws.shards.len >= count) return;
    // Grow the pointer table without moving live allocator headers.
    const next = try gpa.alloc(*std.heap.ArenaAllocator, count);
    errdefer gpa.free(next);
    var initialized = ws.shards.len;
    @memcpy(next[0..initialized], ws.shards);
    errdefer for (next[ws.shards.len..initialized]) |shard| gpa.destroy(shard);
    for (next[initialized..]) |*slot| {
        slot.* = try gpa.create(std.heap.ArenaAllocator);
        slot.*.* = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        initialized += 1;
    }
    gpa.free(ws.shards);
    ws.shards = next;
}

const universe = @import("../store/dep_universe.zig");
const registry = @import("../store/registry_store.zig");
const dep_pack = @import("../store/dep_pack.zig");

pub const Interface = struct {
    owner: dep_pack.Pack,
    macros: []const u8,

    pub fn deinit(self: *Interface) void {
        self.owner.deinit();
    }

    // Registry extents verify the entire content digest before exposing bytes.
    // Read only the first ZBP2 row written below. The extent owns the mapping,
    // so opening or unmapping the embedded pack as a standalone file is invalid.
    fn inputs(owner: *const dep_pack.Pack, key: cas.ContentId) ![]const u8 {
        const b = owner.bytes();
        if (b.len < 64 or !std.mem.eql(u8, b[0..4], "ZBP2") or std.mem.readInt(u32, b[4..8], .little) != 1)
            return error.InvalidDepPack;
        const n: usize = std.mem.readInt(u32, b[8..12], .little);
        const slots: usize = std.mem.readInt(u32, b[12..16], .little);
        const names: usize = std.mem.readInt(u32, b[16..20], .little);
        const exports: usize = std.mem.readInt(u32, b[20..24], .little);
        const start = 64 + 48 * n + 4 * slots;
        if (n == 0 or start + names + exports != b.len or names < metadata.len or
            std.mem.readInt(u32, b[64..68], .little) != 0 or
            std.mem.readInt(u32, b[64 + 4 * n ..][0..4], .little) != metadata.len or
            !std.mem.eql(u8, b[start..][0..metadata.len], metadata) or
            !cas.idEql(b[64 + 8 * n ..][0..32].*, key) or
            std.mem.readInt(u32, b[64 + 40 * n ..][0..4], .little) != 0) return error.InvalidDepPack;
        const len = std.mem.readInt(u32, b[64 + 44 * n ..][0..4], .little);
        if (len == 0 or len > exports) return error.InvalidDepPack;
        return b[start + names ..][0..len];
    }
};

const Job = struct {
    spec: CrateLoadSpec,
    paths: std.StringHashMapUnmanaged(*Node) = .empty,
    root: ?*Node = null,
    local: ?Workspace = null,
    root_size: u64 = 0,
    imports_macros: bool = false,
    pending: usize = 0,
    failed: bool = false,
    defs: bool = false,
    failure: ?anyerror = null,
    path: ?[]const u8 = null,
    key: cas.ContentId = undefined,
    tier: SysrootTier = undefined,
    pack: ?Interface = null,
    scope: ?registry.Registry = null,
    mapped: ?universe.Pending = null,
    heap: ?universe.Heap = null,
    heap_key: cas.ContentId = undefined,
    heap_path: ?[]const u8 = null,
    registry_key: registry.Key = undefined,

    fn probe(self: *Job, tmp: Allocator, opts: api.LoadOptions, shared: ?registry.Registry) !void {
        const pkg = self.spec.locked orelse return;
        const environ = opts.environ;
        const home = api.lookupEnv(environ, "HOME") orelse return error.MissingHome;
        const checksum = pkg.checksum orelse return error.MissingRegistryChecksum;
        if (checksum.len == 0) return error.MissingRegistryChecksum;
        for (checksum) |c| if (!std.ascii.isHex(c)) return error.InvalidRegistryChecksum;
        for ([_][]const u8{ pkg.name, pkg.version }) |part| {
            for (part) |c| if (!std.ascii.isAlphanumeric(c) and c != '-' and c != '_' and c != '.' and c != '+') return error.InvalidPackageName;
        }

        const dir = try std.fs.path.join(tmp, &.{ home, ".blaze/cache/zig-v1/deps" });
        const features = api.depPackKey(pkg, checksum, self.spec.cfg, opts.include_tests);
        if (isCratesIo(pkg)) {
            self.scope = shared.?;
            self.registry_key = .{ .crate_name = pkg.name, .version = pkg.version, .source_blake3 = cas.hashRaw(checksum), .features_hash = features, .target_triple = opts.target };
        }
        const key = if (self.scope != null) self.registry_key.valId() else features;
        const path = try std.fmt.allocPrint(tmp, "{s}/{s}-{s}-{s}.zbp", .{ dir, pkg.name, pkg.version, std.fmt.bytesToHex(key, .lower) });
        self.path = path;
        self.key = key;
        var owner: dep_pack.Pack = if (self.scope) |*scope|
            try dep_pack.lookup(scope, self.registry_key, path) orelse return
        else
            .{ .local = dep_store.openZbpMmapVerified(path) catch |err| switch (err) {
                error.NotFound => return,
                else => return err,
            } };
        errdefer owner.deinit();
        const inputs = try Interface.inputs(&owner, key);
        if (inputs[0] > @backingInt(SysrootTier.std)) return error.InvalidDepPack;
        self.tier = @fromBackingInt(@intCast(inputs[0]));
        self.pack = .{ .owner = owner, .macros = inputs[1..] };
    }
    fn write(self: *Job, ws: *const Workspace) !void {
        var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer arena.deinit();
        const tmp = arena.allocator();
        const path = self.path.?;
        const key = self.key;
        const crate_id = self.spec.crate_id;
        const crate = ws.crates.get(crate_id);
        var entries: std.ArrayListUnmanaged(dep_store.ExportEntry) = .empty;
        var names: std.StringHashMapUnmanaged(void) = .empty;
        // Interface-only hits have no source rows. Keep the exported rules after the tier byte.
        var payload: std.ArrayListUnmanaged(u8) = .empty;
        try payload.append(tmp, @backingInt(crate.sysroot_tier));
        for (0..crate.file_len) |i| try api.appendMacroExports(tmp, &payload, ws.files.get(crate.file_start + i), ws.include_tests);
        try entries.append(tmp, .{ .item_name = metadata, .sig_hash = key, .export_slice = payload.items });
        for (0..crate.file_len) |i| try api.appendDepExports(tmp, &entries, &names, ws, crate.file_start + i, i);

        try dep_store.writeZbpAtomic(tmp, path, entries.items);
        var pack = try dep_store.openZbpMmapVerified(path);
        errdefer pack.deinit();
        const entry = pack.lookup(metadata) orelse return error.InvalidDepPack;
        if (!cas.idEql(entry.sig_hash, key)) return error.DepPackChanged;
        if (self.scope) |*scope| try scope.publish(self.registry_key, &pack);
        self.pack = .{ .owner = .{ .local = pack }, .macros = entry.export_slice[1..] };
    }

    // Isolate generated modules and all mutable symbol tables until join.
    fn expand(self: *Job, a: Allocator, io: std.Io, ws: *const Workspace) !void {
        self.local = try Workspace.initEmpty(a, ws.include_tests);
        const local = &self.local.?;
        local.compute_content_hashes = ws.compute_content_hashes;
        try local.files.ensureTotalCapacity(a, self.paths.count());
        try local.mod_files.ensureTotalCapacity(a, self.paths.count());
        _ = try self.root.?.emit(a, local, 0);
        try api.expandModuleTree(local, a, .{ .disk = io }, 0, self.spec.cfg);
    }

    fn publish(self: *Job, gpa: Allocator, ws: *Workspace) !void {
        std.debug.assert(ws.crates.len == self.spec.crate_id);
        const name = try ws.interner.intern(gpa, self.spec.name);
        const edition = try ws.interner.intern(gpa, "2024");
        const start: u32 = @intCast(ws.files.len);
        if (self.heap) |heap| {
            for (heap.files, 0..) |file, i| {
                var row = file.row;
                row.path = try ws.interner.intern(gpa, file.path);
                try ws.files.append(gpa, row);
                for (file.edges) |edge| try ws.mod_files.put(gpa, (@as(u64, start + i) << 32) | edge.node, start + edge.child);
            }
            try ws.dep_heaps.append(gpa, heap);
            self.heap = null;
        } else if (self.local) |*local| {
            for (0..local.files.len) |i| {
                var row = local.files.get(i);
                row.path = try ws.interner.intern(gpa, local.interner.get(row.path));
                row.batch_owned = true;
                try ws.files.append(gpa, row);
                for (row.ast.rootItems()) |n| {
                    if (row.ast.nodes.items(.tag)[n] != .item_mod) continue;
                    if (local.lookupModFile(@intCast(i), n)) |child| try ws.mod_files.put(gpa, (@as(u64, start + i) << 32) | n, start + child);
                }
            }
        } else if (self.root) |root| {
            _ = try root.emit(gpa, ws, 0);
        }
        if (ws.files.len != start) self.tier = api.detectSysrootTier(&ws.files.items(.ast)[start].summary);
        try ws.crates.append(gpa, .{ .name = name, .edition = edition, .sysroot_tier = self.tier, .root_file = if (ws.files.len == start) api.NONE else start, .file_start = start, .file_len = @intCast(ws.files.len - start), .dep_start = 0, .dep_len = 0 });
        ws.recordSysrootTier(self.tier);
        if (self.pack != null) {
            try self.attach(gpa, ws);
            ws.dep_pack_hits += 1;
            if (self.scope) |scope| ws.global_registry_hits += scope.global_registry_hits;
        }
    }

    fn attach(self: *Job, gpa: Allocator, ws: *Workspace) !void {
        try ws.dep_packs.put(gpa, self.spec.crate_id, self.pack.?);
        self.pack = null;
    }
};

/// All retained data belongs to a workspace arena, including generated modules.
pub fn parseDisk(a: Allocator, io: std.Io, ws: *const Workspace, id: u32, path: []const u8, cfg: *const macro.CfgEnv) !api.SourceFileRow {
    return parseFile(a, null, io, ws, id, path, cfg);
}

fn parseFile(a: Allocator, scratch: ?*std.heap.ArenaAllocator, io: std.Io, ws: *const Workspace, id: u32, path: []const u8, cfg: *const macro.CfgEnv) !api.SourceFileRow {
    var data = try api.readSource(std.Io.Dir.cwd(), io, a, path);
    var lexed = try lexer.lex(a, data);
    const dir = std.fs.path.dirname(path) orelse ".";
    if (macro.MacroEngine.expansion(data) != .none or std.mem.find(u8, data, "macro_use") != null) {
        // Expansion tokens die here. Only rendered source survives the next file.
        const tmp = if (scratch) |arena| arena.allocator() else a;
        defer if (scratch) |arena| {
            _ = arena.reset(.retain_capacity);
        };
        if (try macro.MacroEngine.expandLexed(tmp, data, &lexed.tokens, cfg, .{ .io = io, .base_dir = dir })) |expanded| {
            lexed.deinit(a);
            data = if (scratch != null) try a.dupe(u8, expanded) else expanded;
            lexed = try lexer.lex(a, data);
        }
    }
    const ast = try parser.parseWithCfg(a, data, &lexed.tokens, cfg);
    return .{ .path = .empty, .crate_id = id, .src = data, .lexed = lexed, .ast = ast, .content_id = if (ws.compute_content_hashes) cas.hashDomain("blaze.src.v1", data) else cas.zero_id, .owns_src = true, .batch_owned = true };
}

const Child = struct {
    index: parser.NodeIndex,
    path: []const u8,
    size: u64,
    target: *Node = undefined,
};
const Node = struct {
    job: *Job,
    path: []const u8,
    size: u64,
    depth: u32,
    row: api.SourceFileRow = undefined,
    children: std.ArrayListUnmanaged(Child) = .empty,
    failure: ?anyerror = null,
    id: ?u32 = null,

    // Only the scheduler touches best_depth and complete. depth stays fixed
    // during load, even if another branch finds a shorter route.
    best_depth: u32,
    parsed: bool = false,
    complete: bool = false,
    checked: bool = false,

    fn check(self: *Node, tmp: Allocator) !void {
        var stack: std.ArrayListUnmanaged(*Node) = .empty;
        try stack.append(tmp, self);
        while (stack.pop()) |node| {
            if (node.checked) continue;
            node.checked = true;
            if (node.failure) |err| return err;
            var i = node.children.items.len;
            while (i != 0) {
                i -= 1;
                try stack.append(tmp, node.children.items[i].target);
            }
        }
    }

    fn load(self: *Node, a: Allocator, scratch: *std.heap.ArenaAllocator, io: std.Io, ws: *const Workspace) !void {
        if (!self.parsed) {
            self.row = try parseFile(a, scratch, io, ws, self.job.spec.crate_id, self.path, &self.job.spec.cfg);
            // Only the root is running until finishParse publishes its children.
            // A textual hint affects scheduling only, never macro visibility.
            if (self.depth == 0) self.job.imports_macros = std.mem.find(u8, self.row.src, "macro_use") != null;
            self.parsed = true;
        }
        const ast = &self.row.ast;
        const lexed = &self.row.lexed;
        const data = self.row.src;
        const dir = std.fs.path.dirname(self.path) orelse ".";
        if (self.depth >= 16) return;
        const base = std.fs.path.basename(self.path);
        for (ast.rootItems()) |n| {
            if (ast.cfg_disabled_nodes.contains(n) or (!ws.include_tests and ast.cfg_test_nodes.contains(n))) continue;
            if (ast.nodes.items(.tag)[n] != .item_mod or ast.nodes.items(.rhs)[n] != parser.null_node) continue;
            const kw = ast.nodes.items(.main_tok)[n];
            if (kw + 1 >= lexed.tokens.len) continue;
            const name = lexed.slice(data, kw + 1);
            if (name.len == 0) continue;
            const file = if (ast.module_paths.get(n)) |custom| blk: {
                const path = try std.fs.path.resolveAlloc(a, &.{ dir, custom });
                break :blk Located{ .path = path, .size = (try std.Io.Dir.cwd().statFile(io, path, .{})).size };
            } else try locate(a, io, dir, base, self.depth == 0, name) orelse continue;
            try self.children.append(a, .{ .index = n, .path = file.path, .size = file.size });
        }
    }

    fn emit(self: *Node, a: Allocator, ws: *Workspace, depth: u32) anyerror!u32 {
        if (self.id) |id| return id;
        const id: u32 = @intCast(ws.files.len);
        self.id = id;
        self.row.path = try ws.interner.intern(a, self.path);
        try ws.files.append(a, self.row);
        if (depth < 16) for (self.children.items) |child| {
            const fid = try child.target.emit(a, ws, depth + 1);
            try ws.mod_files.put(a, (@as(u64, id) << 32) | child.index, fid);
        };
        return id;
    }
};

pub const Located = struct { path: []u8, size: u64 };
pub fn locate(a: Allocator, io: std.Io, dir: []const u8, base: []const u8, root: bool, name: []const u8) !?Located {
    const rust = [_][]const u8{ ".rs", "/mod.rs", ".bl", "/mod.bl" };
    const suffixes = if (std.mem.endsWith(u8, base, ".rs")) rust else api.module_suffixes;
    for (suffixes) |suffix| {
        for ([_]bool{ true, false }) |nested| {
            if (nested and (root or api.isDirRoot(base))) continue;
            const path = if (nested) try std.fmt.allocPrint(a, "{s}/{s}/{s}{s}", .{ dir, api.sourceStem(base), name, suffix }) else try std.fmt.allocPrint(a, "{s}/{s}{s}", .{ dir, name, suffix });
            const stat = std.Io.Dir.cwd().statFile(io, path, .{}) catch |err| {
                a.free(path);
                if (err == error.FileNotFound) continue;
                return err;
            };
            return .{ .path = path, .size = stat.size };
        }
    }
    return null;
}

fn isCratesIo(pkg: *const manifest.LockPackage) bool {
    const source = pkg.source orelse return false;
    return std.mem.eql(u8, source, "registry+https://github.com/rust-lang/crates.io-index") or
        std.mem.eql(u8, source, "sparse+https://index.crates.io/");
}

const Tasks = struct {
    scope: ?registry.Registry = null,
    io: std.Io,
    ws: *Workspace,
    opts: api.LoadOptions,
    jobs: []Job,
    heap_dir: ?std.Io.Dir = null,
    selected: []*Job = &.{},

    fn probe(self: *Tasks, i: usize, w: *Worker) void {
        const job = &self.jobs[i];
        job.probe(self.ws.shards[w.worker_id].allocator(), self.opts, self.scope) catch |err| {
            job.failure = err;
            return;
        };
        if (job.pack != null and self.opts.dep_interface_only) return;
        if (job.scope != null) if (self.heap_dir) |dir| {
            const a = self.ws.shards[w.worker_id].allocator();
            job.heap_key = universe.identity(job.key, job.spec.root_path);
            job.heap_path = std.fmt.allocPrint(a, "{s}.heap", .{std.fmt.bytesToHex(job.heap_key, .lower)}) catch |err| {
                job.failure = err;
                return;
            };
            job.mapped = universe.mapPending(a, self.io, dir, job.heap_path.?, job.heap_key) catch |err| switch (err) {
                error.FileNotFound, error.Corrupt, error.AccessDenied => null,
                else => {
                    job.failure = err;
                    return;
                },
            };
            if (job.mapped != null) return;
        };
        const stat = std.Io.Dir.cwd().statFile(self.io, job.spec.root_path, .{}) catch |err| {
            job.failure = err;
            return;
        };
        job.root_size = stat.size;
    }
    fn persist(self: *Tasks, i: usize, _: *Worker) void {
        const job = &self.jobs[i];
        const path = job.heap_path orelse return;
        if (job.root == null) return;
        universe.write(std.heap.smp_allocator, self.io, self.heap_dir.?, path, job.heap_key, self.ws, job.spec.crate_id) catch |err| switch (err) {
            error.AccessDenied, error.ReadOnlyFileSystem, error.PermissionDenied => {},
            else => job.failure = err,
        };
    }
    fn write(self: *Tasks, i: usize, _: *Worker) void {
        const job = self.selected[i];
        job.write(self.ws) catch |err| {
            job.failure = err;
        };
    }
};

const WorkItem = struct {
    priority: packed struct(u64) {
        bytes: u61 = 0,
        imports_macros: bool = false,
        discovery: bool = false,
        expansion: bool = false,
    },
    payload: union(enum) {
        parse: *Node,
        expand: *Job,
        block: struct { job: *Job, index: usize },
        decode: *Job,
    },

    fn heavier(_: void, a: WorkItem, b: WorkItem) std.math.Order {
        return std.math.order(@as(u64, @bitCast(b.priority)), @as(u64, @bitCast(a.priority)));
    }
};

const Scheduler = struct {
    tmp: Allocator,
    io: std.Io,
    ws: *const Workspace,
    queue: std.PriorityQueue(WorkItem, void, WorkItem.heavier) = .empty,
    // Counts queued plus executing items. Only completion can create work.
    in_flight: usize = 0,
    populate: bool = false,
    failure: ?anyerror = null,
    mutex: std.Io.Mutex = .init,
    wake_epoch: std.atomic.Value(u32) = .init(0),
    waiters: usize = 0,

    fn push(self: *Scheduler, item: WorkItem) !void {
        try self.queue.push(self.tmp, item);
        self.in_flight += 1;
    }

    fn schedule(self: *Scheduler, node: *Node) !void {
        // Directory roots unlock more files. Finish crates with inherited
        // macros early so their serial expansion overlaps other parses.
        try self.push(.{
            .priority = .{
                .discovery = node.depth == 0 or api.isDirRoot(std.fs.path.basename(node.path)),
                .imports_macros = node.job.imports_macros,
                .bytes = @intCast(@min(node.size, std.math.maxInt(u61))),
            },
            .payload = .{ .parse = node },
        });
        node.job.pending += 1;
    }

    fn enqueue(self: *Scheduler, job: *Job, path: []const u8, size: u64, depth: u32) !*Node {
        const slot = try job.paths.getOrPut(self.tmp, path);
        if (slot.found_existing) {
            const node = slot.value_ptr.*;
            try self.shorten(node, depth);
            return node;
        }
        const node = try self.tmp.create(Node);
        node.* = .{ .job = job, .path = path, .size = size, .depth = depth, .best_depth = depth };
        slot.value_ptr.* = node;
        try self.schedule(node);
        return node;
    }

    // Recover breadth-first minimum depths without waiting for siblings.
    // Each recursive edge increases depth, so cycles stop within 16 steps.
    fn shorten(self: *Scheduler, node: *Node, depth: u32) Allocator.Error!void {
        if (depth >= node.best_depth) return;
        node.best_depth = depth;
        if (!node.complete or node.failure != null) return;
        if (node.depth == 16) {
            try self.resumeDiscovery(node);
            return;
        }
        for (node.children.items) |child| try self.shorten(child.target, depth + 1);
    }

    // A boundary file already has a row, but skipped child discovery.
    fn resumeDiscovery(self: *Scheduler, node: *Node) Allocator.Error!void {
        node.complete = false;
        node.depth = node.best_depth;
        try self.schedule(node);
    }

    fn finishParse(self: *Scheduler, node: *Node) !void {
        const job = node.job;
        job.pending -= 1;
        node.complete = true;
        if (node.failure != null) {
            job.failed = true;
            return;
        }
        if (node.row.ast.summary.macro_def_count != 0) job.defs = true;
        if (node.depth == 16 and node.best_depth < 16) {
            try self.resumeDiscovery(node);
            return;
        }
        for (node.children.items) |*child| {
            child.target = try self.enqueue(job, child.path, child.size, node.best_depth + 1);
        }
        if (job.pending == 0 and job.defs and !job.failed) {
            try self.push(.{ .priority = .{ .expansion = true }, .payload = .{ .expand = job } });
        }
    }

    fn take(self: *Scheduler) ?WorkItem {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        while (self.in_flight != 0) {
            if (self.queue.pop()) |item| return item;
            const epoch = self.wake_epoch.load(.acquire);
            self.waiters += 1;
            self.mutex.unlock(self.io);
            self.io.futexWaitUncancelable(u32, &self.wake_epoch.raw, epoch);
            self.mutex.lockUncancelable(self.io);
            self.waiters -= 1;
        }
        return null;
    }

    fn worker(self: *Scheduler, _: usize, w: *Worker) void {
        const a = self.ws.shards[w.worker_id].allocator();
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        while (self.take()) |item| {
            switch (item.payload) {
                .block => |block| block.job.mapped.?.hashBlock(block.index),
                .decode => |job| {
                    job.heap = job.mapped.?.finish(a, job.spec.crate_id, job.spec.cfg, self.ws.compute_content_hashes) catch |err| blk: {
                        if (err != error.Corrupt) job.failure = err;
                        job.mapped.?.deinit();
                        break :blk null;
                    };
                    job.mapped = null;
                },
                .parse => |node| node.load(a, &scratch, self.io, self.ws) catch |err| {
                    node.failure = err;
                },
                .expand => |job| job.expand(a, self.io, self.ws) catch |err| {
                    job.failure = err;
                },
            }

            self.mutex.lockUncancelable(self.io);
            defer self.mutex.unlock(self.io);
            const before = self.in_flight;
            // On allocation failure drain already queued work without
            // touching partially initialized path entries or publishing.
            if (self.failure == null) switch (item.payload) {
                .parse => |node| self.finishParse(node) catch |err| {
                    self.failure = err;
                },
                .block => |block| {
                    const job = block.job;
                    job.pending -= 1;
                    if (job.pending == 0) self.push(.{ .priority = .{ .expansion = true }, .payload = .{ .decode = job } }) catch |err| {
                        self.failure = err;
                    };
                },
                .decode => |job| {
                    if (job.heap == null and job.failure == null) {
                        self.populate = true;
                        job.root = self.enqueue(job, job.spec.root_path, 0, 0) catch |err| blk: {
                            self.failure = err;
                            break :blk null;
                        };
                    }
                },
                .expand => {},
            };
            const added = self.in_flight - before;
            self.in_flight -= 1;
            if (self.waiters != 0 and (added != 0 or self.in_flight == 0)) {
                _ = self.wake_epoch.fetchAdd(1, .seq_cst);
                const count = if (self.in_flight == 0) self.waiters else @min(added, self.waiters);
                self.io.futexWake(u32, &self.wake_epoch.raw, @intCast(count));
            }
        }
    }
};

pub fn loadCratesParallel(gpa: Allocator, io: std.Io, ws: *Workspace, opts: api.LoadOptions, specs: []const CrateLoadSpec) !void {
    const lease = try pool_api.acquirePool(io, opts.jobs);
    defer lease.release();
    const pool = lease.pool;
    try ensureShards(gpa, ws, pool.threadCount());
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const tmp = arena.allocator();
    const jobs = try tmp.alloc(Job, specs.len);
    for (jobs, specs) |*job, spec| {
        job.* = .{ .spec = spec };
        job.spec.cfg.is_test = ws.include_tests;
    }
    defer for (jobs) |*job| {
        if (job.mapped) |mapped| mapped.deinit();
        if (job.heap) |*heap| heap.deinit();
        if (job.pack) |*pack| pack.deinit();
    };
    const probe_start = std.Io.Clock.awake.now(io);
    var tasks = Tasks{ .io = io, .ws = ws, .opts = opts, .jobs = jobs };
    defer if (tasks.heap_dir) |dir| dir.close(io);
    // Borrow one directory across workers. Each job owns its hit counter.
    for (specs) |spec| {
        const pkg = spec.locked orelse continue;
        if (!isCratesIo(pkg)) continue;
        const home = try std.Io.Dir.openDirAbsolute(io, api.lookupEnv(opts.environ, "HOME") orelse return error.MissingHome, .{});
        defer home.close(io);
        if (!std.mem.eql(u8, api.lookupEnv(opts.environ, "BLAZE_NO_DEP_HEAP") orelse "", "1"))
            tasks.heap_dir = home.createDirPathOpen(io, ".blaze/store/dep-heaps", .{}) catch |err| switch (err) {
                error.AccessDenied, error.ReadOnlyFileSystem, error.PermissionDenied => null,
                else => return err,
            };
        tasks.scope = try registry.Registry.open(std.heap.smp_allocator, io, home);
        break;
    }
    defer if (tasks.scope) |*scope| scope.close();
    pool.parallelFor(jobs.len, &tasks, Tasks.probe);
    const parse_start = std.Io.Clock.awake.now(io);
    ws.dep_probe_ns = probe_start.durationTo(parse_start).nanoseconds;
    var sched = Scheduler{ .tmp = tmp, .io = io, .ws = ws };

    var misses: std.ArrayListUnmanaged(*Job) = .empty;
    for (jobs) |*job| {
        if (job.failure) |err| return err;
        if (job.pack != null and opts.dep_interface_only) continue;
        if (job.path != null and job.pack == null) try misses.append(tmp, job);
        if (job.mapped) |mapped| {
            job.pending = mapped.leaves.len;
            for (0..job.pending) |i| try sched.push(.{ .priority = .{ .bytes = universe.block_size }, .payload = .{ .block = .{ .job = job, .index = i } } });
            continue;
        }
        if (job.heap_path != null) sched.populate = true;
        const path = job.spec.root_path;
        job.root = try sched.enqueue(job, path, job.root_size, 0);
    }

    if (sched.in_flight != 0) {
        const worker_count = pool.threadCount();
        pool.parallelFor(worker_count, &sched, Scheduler.worker);
    }
    ws.parse_expand_ns = parse_start.durationTo(std.Io.Clock.awake.now(io)).nanoseconds;
    if (sched.failure) |err| return err;
    var count: usize = 0;
    for (jobs) |*job| {
        count += if (job.heap) |heap| heap.files.len else if (job.local) |*local| local.files.len else job.paths.count();
        if (job.root) |root| try root.check(tmp);
        if (job.failure) |err| return err;
    }
    try ws.files.ensureUnusedCapacity(gpa, count);
    try ws.mod_files.ensureUnusedCapacity(gpa, @intCast(count));
    for (jobs) |*job| try job.publish(gpa, ws);

    if (sched.populate) {
        pool.parallelFor(jobs.len, &tasks, Tasks.persist);
        for (jobs) |job| if (job.failure) |err| return err;
    }
    if (misses.items.len == 0) return;
    tasks.selected = misses.items;
    try std.Io.Dir.cwd().createDirPath(io, std.fs.path.dirname(tasks.selected[0].path.?).?);
    pool.parallelFor(tasks.selected.len, &tasks, Tasks.write);
    for (tasks.selected) |job| {
        if (job.failure) |err| return err;
        try job.attach(gpa, ws);
        ws.dep_pack_misses += 1;
    }
}
