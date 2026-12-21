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

const registry = @import("../store/registry_store.zig");

const Job = struct {
    spec: CrateLoadSpec,
    paths: std.StringHashMapUnmanaged(*Node) = .empty,
    root: ?*Node = null,
    local: ?Workspace = null,
    root_size: u64 = 0,
    imports_macros: bool = false,
    validation: []Validation = &.{},
    pending: usize = 0,
    failed: bool = false,
    defs: bool = false,
    failure: ?anyerror = null,
    key: ?registry.Key = null,
    tier: SysrootTier = undefined,
    pack: ?registry.Pack = null,
    mapped: ?registry.Pending = null,
    heap: ?registry.Heap = null,
    heap_key: ?cas.ContentId = null,

    fn probe(self: *Job, opts: api.LoadOptions, shared: ?registry.Registry) !void {
        const pkg = self.spec.locked orelse {
            if (opts.heap_policy == .all and shared != null and shared.?.heaps)
                self.heap_key = opts.snapshotSlot("modules.stat.v1", self.spec.root_path, self.spec.name, self.spec.cfg);
            return;
        };
        const checksum = pkg.checksum orelse return error.MissingRegistryChecksum;
        if (checksum.len == 0) return error.MissingRegistryChecksum;
        for (checksum) |c| if (!std.ascii.isHex(c)) return error.InvalidRegistryChecksum;
        for ([_][]const u8{ pkg.name, pkg.version }) |part| {
            for (part) |c| if (!std.ascii.isAlphanumeric(c) and c != '-' and c != '_' and c != '.' and c != '+') return error.InvalidPackageName;
        }

        const scope = shared.?;
        const crates_io = isCratesIo(pkg);
        const source = cas.hashRaw(checksum);
        self.key = .{
            .crate_name = pkg.name,
            .version = pkg.version,
            .source_blake3 = if (crates_io) source else cas.hashDomain("blaze.other.registry.v1", &(cas.hashRaw(pkg.source orelse "") ++ source)),
            .features_hash = api.depPackKey(pkg, checksum, self.spec.cfg, opts.include_tests),
            .target_triple = opts.target,
        };
        const key = self.key.?.valId();
        if (crates_io and scope.heaps) self.heap_key = registry.identity(key, self.spec.root_path);
        self.pack = try scope.get(self.key.?);
        if (self.pack) |pack| self.tier = pack.tier;
    }
    fn write(self: *Job, scope: *const registry.Registry, ws: *const Workspace) !void {
        var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer arena.deinit();
        const tmp = arena.allocator();
        const key = self.key.?.valId();
        const crate_id = self.spec.crate_id;
        const crate = ws.crates.get(crate_id);
        var entries: std.ArrayListUnmanaged(dep_store.ExportEntry) = .empty;
        var names: std.StringHashMapUnmanaged(void) = .empty;
        // Interface-only hits have no source rows. Keep the exported rules after the tier byte.
        var payload: std.ArrayListUnmanaged(u8) = .empty;
        try payload.append(tmp, @backingInt(crate.sysroot_tier));
        for (0..crate.file_len) |i| try api.appendMacroExports(tmp, &payload, ws.files.get(crate.file_start + i), ws.include_tests);
        try entries.append(tmp, .{ .item_name = registry.metadata, .sig_hash = key, .export_slice = payload.items });
        for (0..crate.file_len) |i| try api.appendDepExports(tmp, &entries, &names, ws, crate.file_start + i, i);

        self.pack = try scope.publish(tmp, self.key.?, entries.items);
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
            if (self.key == null and ws.compute_content_hashes) heap.restoreContentIds();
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
            if (isCratesIo(self.spec.locked.?)) ws.global_registry_hits += 1;
        }
    }

    fn attach(self: *Job, gpa: Allocator, ws: *Workspace) !void {
        try ws.dep_packs.put(gpa, self.spec.crate_id, self.pack.?);
        self.pack = null;
    }
};

/// All retained data belongs to a workspace arena, including generated modules.
pub fn parseDisk(a: Allocator, io: std.Io, ws: *const Workspace, id: u32, path: []const u8, cfg: *const macro.CfgEnv) !api.SourceFileRow {
    return parseFile(a, null, io, ws, id, path, cfg, null);
}

fn parseFile(a: Allocator, scratch: ?*std.heap.ArenaAllocator, io: std.Io, ws: *const Workspace, id: u32, path: []const u8, cfg: *const macro.CfgEnv, digest: ?*cas.ContentId) !api.SourceFileRow {
    var data = try api.readStamped(std.Io.Dir.cwd(), io, a, path, digest);
    const raw = data;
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
    if (digest) |out| {
        if (api.externalInput(raw, cfg.*)) out.* = cas.hashRaw(&(out.* ++ cas.hashRaw(data)));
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
    digest: cas.ContentId = undefined,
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
            self.row = try parseFile(a, scratch, io, ws, self.job.spec.crate_id, self.path, &self.job.spec.cfg, if (self.job.key == null and self.job.heap_key != null) &self.digest else null);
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
    selected: []*Job = &.{},

    fn probe(self: *Tasks, i: usize, w: *Worker) void {
        const job = &self.jobs[i];
        job.probe(self.opts, self.scope) catch |err| {
            job.failure = err;
            return;
        };
        if (job.pack != null and self.opts.dep_interface_only) return;
        if (job.heap_key) |key| {
            const a = self.ws.shards[w.worker_id].allocator();
            job.mapped = self.scope.?.mapPending(a, key) catch |err| switch (err) {
                error.FileNotFound, error.Corrupt, error.AccessDenied => null,
                else => {
                    job.failure = err;
                    return;
                },
            };
            if (job.mapped != null) return;
        }
        const stat = std.Io.Dir.cwd().statFile(self.io, job.spec.root_path, .{}) catch |err| {
            job.failure = err;
            return;
        };
        job.root_size = stat.size;
    }
    fn persist(self: *Tasks, i: usize, _: *Worker) void {
        const job = &self.jobs[i];
        const key = job.heap_key orelse return;
        if (job.root == null) return;
        var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer arena.deinit();
        const inputs = if (job.key == null) blk: {
            const crate = self.ws.crates.get(job.spec.crate_id);
            const stamps = arena.allocator().alloc(cas.ContentId, crate.file_len) catch |err| {
                job.failure = err;
                return;
            };
            for (stamps, 0..) |*stamp, offset| {
                const path = self.ws.interner.get(self.ws.files.items(.path)[crate.file_start + offset]);
                const node = job.paths.get(path) orelse return;
                stamp.* = node.digest;
            }
            break :blk stamps;
        } else null;
        self.scope.?.writeSnapshot(std.heap.smp_allocator, key, self.ws, job.spec.crate_id, null, inputs) catch |err| switch (err) {
            error.AccessDenied, error.ReadOnlyFileSystem, error.PermissionDenied => {},
            else => job.failure = err,
        };
    }
    fn write(self: *Tasks, i: usize, _: *Worker) void {
        const job = self.selected[i];
        job.write(&self.scope.?, self.ws) catch |err| {
            job.failure = err;
        };
    }
};

// Recheck the original inputs and module choices, including previously
// absent modules and higher-priority paths that appeared since publication.
const Validation = struct {
    job: *Job,
    index: usize,
    valid: bool = false,
    fn verify(self: *Validation, a: Allocator, scratch: *std.heap.ArenaAllocator, io: std.Io, ws: *const Workspace) !void {
        const job = self.job;
        const files = job.heap.?.files;
        const file = files[self.index];
        const path = file.path;
        const stat = try std.Io.Dir.cwd().statFile(io, path, .{});
        const stamp = api.sourceStamp(stat);
        if (!cas.idEql(stamp, file.digest)) {
            const data = try api.readSource(.cwd(), io, a, path);
            if (!api.externalInput(data, job.spec.cfg)) return;
            const expanded = try macro.MacroEngine.expandSource(a, data, &job.spec.cfg, .{ .io = io, .base_dir = std.fs.path.dirname(path) orelse "." }) orelse data;
            if (!cas.idEql(cas.hashRaw(&(stamp ++ cas.hashRaw(expanded))), file.digest)) return;
        }
        var node = Node{ .job = job, .path = path, .size = stat.size, .depth = if (self.index == 0) 0 else 1, .best_depth = 0, .parsed = true, .row = file.row };
        try node.load(a, scratch, io, ws);
        if (node.children.items.len != file.edges.len) return;
        for (node.children.items, file.edges) |child, edge| {
            if (child.index != edge.node or !std.mem.eql(u8, child.path, files[edge.child].path)) return;
        }
        self.valid = true;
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
        validate: *Validation,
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

    fn validate(self: *Scheduler, job: *Job) !void {
        if (job.failure != null) return;
        if (job.heap) |heap| {
            if (job.key != null) return;
            job.validation = try self.tmp.alloc(Validation, heap.files.len);
            job.pending = heap.files.len;
            for (job.validation, 0..) |*check, i| {
                check.* = .{ .job = job, .index = i };
                try self.push(.{ .priority = .{ .bytes = @intCast(heap.files[i].row.src.len) }, .payload = .{ .validate = check } });
            }
            return;
        }
        try self.miss(job);
    }
    fn miss(self: *Scheduler, job: *Job) !void {
        if (job.heap) |*heap| heap.deinit();
        job.heap = null;
        self.populate = true;
        job.root = try self.enqueue(job, job.spec.root_path, 0, 0);
    }
    fn verified(job: *Job) bool {
        for (job.validation) |check| if (!check.valid) return false;
        return true;
    }

    fn worker(self: *Scheduler, _: usize, w: *Worker) void {
        const a = self.ws.shards[w.worker_id].allocator();
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        while (self.take()) |item| {
            switch (item.payload) {
                .validate => |check| {
                    var temp = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
                    defer temp.deinit();
                    check.verify(temp.allocator(), &scratch, self.io, self.ws) catch {
                        // A failed probe is a miss. The normal loader owns diagnostics.
                        check.valid = false;
                    };
                },
                .block => |block| block.job.mapped.?.hashBlock(block.index),
                .decode => |job| {
                    job.heap = job.mapped.?.finish(a, job.spec.crate_id, job.spec.cfg, job.key != null and self.ws.compute_content_hashes) catch |err| blk: {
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
                .decode => |job| self.validate(job) catch |err| {
                    self.failure = err;
                },
                .validate => |check| {
                    const job = check.job;
                    job.pending -= 1;
                    if (job.pending == 0 and !verified(job)) self.miss(job) catch |err| {
                        self.failure = err;
                    };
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
    // All workers borrow one registry directory until publication completes.
    for (specs) |spec| {
        if (spec.locked == null and !(opts.heap_policy == .all and opts.heapsEnabled() and api.lookupEnv(opts.environ, "HOME") != null)) continue;
        const home = try std.Io.Dir.openDirAbsolute(io, api.lookupEnv(opts.environ, "HOME") orelse return error.MissingHome, .{});
        defer home.close(io);
        tasks.scope = try registry.Registry.open(std.heap.smp_allocator, io, home);
        tasks.scope.?.heaps = opts.heapsEnabled();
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
        if (job.key != null and job.pack == null) try misses.append(tmp, job);
        if (job.mapped) |mapped| {
            job.pending = mapped.leaves.len;
            for (0..job.pending) |i| try sched.push(.{ .priority = .{ .bytes = registry.block_size }, .payload = .{ .block = .{ .job = job, .index = i } } });
            continue;
        }
        if (job.heap_key != null) sched.populate = true;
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
    pool.parallelFor(tasks.selected.len, &tasks, Tasks.write);
    for (tasks.selected) |job| {
        if (job.failure) |err| return err;
        try job.attach(gpa, ws);
        ws.dep_pack_misses += 1;
    }
}
