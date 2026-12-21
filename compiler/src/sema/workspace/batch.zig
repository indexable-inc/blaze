const Edition = @import("../../front/edition.zig").Edition;
const std = @import("std");
const Allocator = std.mem.Allocator;
const registry = @import("../../store/registry_store.zig");
const os_fast = @import("../../store/os_fast.zig");
const cas = @import("../../cas.zig");
const pool_api = @import("../../fast/work_pool.zig");
const lexer = @import("../../front/lexer.zig");
const parser = @import("../../front/parser/mod.zig");
const manifest = @import("../../front/manifest.zig");
const macro = @import("../../front/macro/mod.zig");
const SourceFileRow = @import("mod.zig").SourceFileRow;
const LoadOptions = @import("mod.zig").LoadOptions;
const Workspace = @import("mod.zig").Workspace;
const MemberMeta = @import("discovery.zig").MemberMeta;
const matchOwningCrate = @import("discovery.zig").matchOwningCrate;
const isIgnoredDir = @import("discovery.zig").isIgnoredDir;
const isSource = @import("discovery.zig").isSource;
const sourceStamp = @import("discovery.zig").sourceStamp;
const stampFields = @import("discovery.zig").stampFields;
const externalInput = @import("discovery.zig").externalInput;
const readSource = @import("discovery.zig").readSource;
const readStamped = @import("discovery.zig").readStamped;
const excluded = @import("discovery.zig").excluded;
const CargoGraph = @import("graph.zig").CargoGraph;
const read = @import("packages.zig").read;
const register = @import("packages.zig").register;
const canonical = @import("packages.zig").canonical;
const ParsedFileSlot = @import("expansion.zig").ParsedFileSlot;
const Snapshot = @import("cache.zig").Snapshot;
const restore = @import("cache.zig").restore;

pub const Batch = struct {
    dir: std.Io.Dir,
    io: std.Io,
    base_dir: []const u8,
    members: []const MemberMeta,
    compute_content_hashes: bool,
    results: []ParsedFileSlot = undefined,
    shards: []*std.heap.ArenaAllocator,
    files: []Input = undefined,
    tasks: []Task = undefined,
    graph: *CargoGraph,
    root: manifest.Manifest = undefined,
    manifest_error: ?anyerror = null,
    scope: ?*registry.Registry = null,
    snapshots: []Snapshot = &.{},
    ws: *Workspace = undefined,
    const Input = struct { path: []u8, owner: ?u32 = null, data: []u8 = &.{}, digest: cas.ContentId = undefined, expected: ?cas.ContentId = null, size: usize = 0, expand: macro.MacroEngine.Expansion = .none };
    const Entry = struct { path: []u8, directory: bool, stamp: ?struct { size: u64, digest: cas.ContentId } = null };
    const Task = struct {
        entry: Entry,
        children: std.ArrayListUnmanaged(Entry) = .empty,
        inputs: std.ArrayListUnmanaged(Input) = .empty,
        failure: ?anyerror = null,
    };
    pub fn parseFile(self: *Batch, alloc: Allocator, idx: usize) !SourceFileRow {
        const path = self.files[idx].path;
        const input = &self.files[idx];
        if (self.scope != null) {
            input.data = try readStamped(self.dir, self.io, alloc, path, &input.digest);
            input.expand = macro.MacroEngine.expansion(input.data);
        }
        const owner = input.owner orelse matchOwningCrate(path, self.members);
        const rel = std.fs.path.dirname(path) orelse "";
        const nested = input.expand != .none and rel.len != 0;
        const base = if (nested) try std.fs.path.join(alloc, &.{ self.base_dir, rel }) else self.base_dir;
        defer if (nested) alloc.free(base);
        return parseSource(alloc, input.data, owner, &self.members[owner].cfg, self.compute_content_hashes, if (self.scope != null) &input.digest else null, if (input.expand == .none) null else .{ .io = self.io, .base_dir = base, .edition = Edition.fromString(self.members[owner].edition), .file_path = path }, .{ .indexed = &self.results[idx].compile_error });
    }

    fn manifests(self: *Batch) !void {
        const graph = self.graph;
        const base = self.base_dir;
        const tmp = graph.tmp;
        const root = self.root;
        if (root.package.name.len > 0 or root.workspace_members.items.len == 0) try register(graph, base, root);
        for (root.workspace_members.items) |rel| {
            if (excluded(&root, rel)) continue;
            const sub = try canonical(graph, try std.fs.path.join(tmp, &.{ base, rel }));
            if (graph.dirs.contains(sub)) continue;
            try register(graph, sub, try read(graph, sub) orelse return error.MissingMemberManifest);
        }
    }
    const Listing = struct {
        batch: *Batch,
        parent: []const u8,
        alloc: Allocator,
        pending: *std.ArrayListUnmanaged(Entry),

        fn visit(self: *Listing, entry: os_fast.Entry) anyerror!void {
            try self.add(entry.name, entry.kind, entry);
        }

        fn add(self: *Listing, name: []const u8, kind: std.Io.File.Kind, metadata: ?os_fast.Entry) !void {
            const directory = kind == .directory;
            if (directory) {
                if (isIgnoredDir(name)) return;
            } else if (kind != .file or !isSource(name)) return;
            const path = if (self.parent.len == 0) try self.alloc.dupe(u8, name) else try std.fs.path.join(self.alloc, &.{ self.parent, name });
            if (directory and excluded(&self.batch.root, path)) return;
            var entry = Entry{ .path = path, .directory = directory };
            if (!directory) {
                if (metadata) |m| {
                    if (m.inode) |inode| entry.stamp = .{ .size = m.size, .digest = stampFields(@intCast(inode), m.size, m.mtime_ns, m.ctime_ns) };
                }
            }
            try self.pending.append(self.alloc, entry);
        }
    };

    fn list(self: *Batch, parent: []const u8, alloc: Allocator, pending: *std.ArrayListUnmanaged(Entry)) !void {
        const root = parent.len == 0;
        var dir = if (root) self.dir else try self.dir.openDir(self.io, parent, .{ .iterate = true });
        defer if (!root) dir.close(self.io);
        var listing = Listing{ .batch = self, .parent = parent, .alloc = alloc, .pending = pending };
        if (self.scope != null) {
            _ = try os_fast.bulkScanDir(self.io, dir, &listing, Listing.visit);
            return;
        }
        var it = dir.iterateAssumeFirstIteration();
        while (try it.next(self.io)) |entry| try listing.add(entry.name, entry.kind, null);
    }
    fn walk(self: *Batch, task: *Task, alloc: Allocator) !void {
        // Iterative DFS keeps just one directory open even on deep trees.
        var pending: std.ArrayListUnmanaged(Entry) = .empty;
        var entry = task.entry;
        while (true) {
            if (entry.directory) {
                try self.list(entry.path, alloc, &pending);
            } else {
                if (entry.stamp) |stamp| {
                    try task.inputs.append(alloc, .{ .path = entry.path, .size = @intCast(stamp.size), .digest = stamp.digest });
                } else if (self.scope != null) {
                    const stat = try self.dir.statFile(self.io, entry.path, .{});
                    try task.inputs.append(alloc, .{ .path = entry.path, .size = @intCast(stat.size), .digest = sourceStamp(stat) });
                } else {
                    const data = try readSource(self.dir, self.io, alloc, entry.path);
                    try task.inputs.append(alloc, .{ .path = entry.path, .data = data, .expand = macro.MacroEngine.expansion(data) });
                }
            }
            entry = pending.pop() orelse break;
        }
    }
    fn discover(self: *Batch, i: usize, w: *pool_api.WorkerCtx) void {
        if (i == 0) {
            // Only this job uses graph.tmp until the pool joins.
            self.manifests() catch |err| {
                self.manifest_error = err;
            };
            return;
        }
        const task = &self.tasks[i - 1];
        if (!task.entry.directory) return;
        self.list(task.entry.path, self.shards[w.worker_id].allocator(), &task.children) catch |err| {
            task.failure = err;
        };
    }

    fn readSubtree(self: *Batch, i: usize, w: *pool_api.WorkerCtx) void {
        const task = &self.tasks[i];
        self.walk(task, self.shards[w.worker_id].allocator()) catch |err| {
            task.failure = err;
        };
    }
    const Parse = struct {
        batch: *Batch,
        order: []usize,
        fn work(self: *Parse, job: usize, w: *pool_api.WorkerCtx) void {
            const i = self.order[job];
            const b = self.batch;
            b.results[i].row = b.parseFile(b.shards[w.worker_id].allocator(), i) catch |err| {
                b.results[i].failure = err;
                return;
            };
        }
    };
    pub fn collect(self: *Batch, tmp: Allocator, pool: *pool_api.WorkPool) !void {
        self.root = try read(self.graph, self.base_dir) orelse .{};
        var entries: std.ArrayListUnmanaged(Entry) = .empty;
        try self.list("", tmp, &entries);
        // Expose sibling packages and source modules before assigning subtrees.
        var i = entries.items.len;
        while (i > 0) {
            i -= 1;
            const entry = entries.items[i];
            if (entry.directory and (std.mem.eql(u8, entry.path, "crates") or std.mem.eql(u8, entry.path, "src"))) {
                _ = entries.swapRemove(i);
                try self.list(entry.path, tmp, &entries);
            }
        }
        self.tasks = try tmp.alloc(Task, entries.items.len);
        for (self.tasks, entries.items) |*task, entry| task.* = .{ .entry = entry };
        pool.parallelForLpt(self.tasks.len + 1, self, discover);
        if (self.manifest_error) |err| return err;
        // Split large module trees across workers. Paths and bytes stay in
        // their originating shards until teardown. Only the final sort assigns IDs.
        const parents = self.tasks;
        entries.clearRetainingCapacity();
        for (parents) |parent| {
            if (parent.failure) |err| return err;
            if (parent.entry.directory) {
                try entries.appendSlice(tmp, parent.children.items);
            } else try entries.append(tmp, parent.entry);
        }
        self.tasks = try tmp.alloc(Task, entries.items.len);
        for (self.tasks, entries.items) |*task, entry| task.* = .{ .entry = entry };
        pool.parallelForLpt(self.tasks.len, self, readSubtree);
        var count: usize = 0;
        for (self.tasks) |task| {
            if (task.failure) |err| return err;
            count += task.inputs.items.len;
        }
        var inputs = try std.ArrayListUnmanaged(Input).initCapacity(tmp, count);
        for (self.tasks) |task| inputs.appendSliceAssumeCapacity(task.inputs.items);
        self.files = if (self.graph.packages.items.len == 0) &.{} else inputs.items;
        std.mem.sortUnstable(Input, self.files, {}, struct {
            fn less(_: void, a: Input, b: Input) bool {
                return std.mem.lessThan(u8, a.path, b.path);
            }
        }.less);
    }
    pub fn parseAll(self: *Batch, tmp: Allocator, pool: *pool_api.WorkPool, gpa: Allocator, ws: *Workspace, opts: LoadOptions) !void {
        const n = self.files.len;
        self.results = try tmp.alloc(ParsedFileSlot, n);
        @memset(self.results, .{});
        var parse = Parse{ .batch = self, .order = try tmp.alloc(usize, n) };
        self.ws = ws;
        if (self.scope != null) try restore(self, tmp, pool, gpa, opts);
        var count: usize = 0;
        for (self.results, 0..) |result, i| {
            if (result.failure) |err| return err;
            if (result.row != null) continue;
            parse.order[count] = i;
            count += 1;
        }
        parse.order = parse.order[0..count];
        std.mem.sortUnstable(usize, parse.order, self.files, struct {
            fn larger(files: []Input, a: usize, b: usize) bool {
                // Includes incur extra reads even when the source itself is tiny.
                const left = files[a];
                const right = files[b];
                return cost(left) > cost(right);
            }
            fn cost(file: Input) usize {
                if (file.size != 0) return file.size;
                return switch (file.expand) {
                    .none => file.data.len,
                    .local => file.data.len * 4,
                    .include => file.data.len * 4 + 64 * 1024,
                };
            }
        }.larger);
        pool.parallelForLpt(count, &parse, Parse.work);
    }
};

// Indexed sources may be unreachable. Delay their diagnostics until target
// selection. A disk walk follows reachable modules and fails immediately.
const ParseMode = union(enum) {
    indexed: *?*macro.ExpansionDiagnostic,
    disk: ?*std.heap.ArenaAllocator,
};

pub fn parseDisk(alloc: Allocator, scratch: ?*std.heap.ArenaAllocator, io: std.Io, ws: *const Workspace, owner: u32, edition: Edition, path: []const u8, cfg: *const macro.CfgEnv, digest: ?*cas.ContentId) !SourceFileRow {
    const raw = try readStamped(std.Io.Dir.cwd(), io, alloc, path, digest);
    const expand = macro.MacroEngine.expansion(raw) != .none or std.mem.find(u8, raw, "macro_use") != null;
    return parseSource(alloc, raw, owner, cfg, ws.compute_content_hashes, digest, if (expand) .{ .io = io, .edition = edition, .base_dir = std.fs.path.dirname(path) orelse "." } else null, .{ .disk = scratch });
}

fn parseSource(alloc: Allocator, raw: []u8, owner: u32, cfg: *const macro.CfgEnv, hash: bool, digest: ?*cas.ContentId, expansion: ?macro.ExpandOptions, mode: ParseMode) !SourceFileRow {
    var data = raw;
    var lexed = try lexer.lex(alloc, raw);
    errdefer lexed.deinit(alloc);
    if (expansion) |opts| {
        const scratch = switch (mode) {
            .disk => |arena| arena,
            .indexed => null,
        };
        const tmp = if (scratch) |arena| arena.allocator() else alloc;
        defer if (scratch) |arena| {
            _ = arena.reset(.retain_capacity);
        };
        var options = opts;
        if (mode == .indexed) options.diagnostic = .{ .arena = alloc, .result = mode.indexed, .source = raw };
        const output = macro.MacroEngine.expandLexed(tmp, raw, &lexed.tokens, cfg, options) catch |err| switch (err) {
            error.CompileError => switch (mode) {
                .disk => return err,
                .indexed => |failure| blk: {
                    if (failure.* == null) return err;
                    break :blk null;
                },
            },
            else => return err,
        };
        if (output) |expanded| {
            data = if (scratch != null) try alloc.dupe(u8, expanded) else expanded;
            const replacement = try lexer.lex(alloc, data);
            lexed.deinit(alloc);
            lexed = replacement;
        }
    }
    if (digest) |out| {
        if (externalInput(raw, cfg.*)) out.* = cas.hashRaw(&(out.* ++ cas.hashRaw(data)));
    }
    const ast = try parser.parseWithCfg(alloc, data, &lexed.tokens, cfg);
    return .{ .path = .empty, .crate_id = owner, .src = data, .lexed = lexed, .ast = ast, .content_id = if (hash) cas.hashDomain("blaze.src.v1", data) else cas.zero_id, .owns_src = true, .batch_owned = true };
}
