//! Workspace, Cargo Manifest, and Minimal Transitive Sysroot Closure Loader.
//!
//! Silicon-floor invariants:
//! - Flat SoA `std.MultiArrayList` tables for crates and parsed source files.
//! - Minimal transitive sysroot closure:
//!     * `#![no_core]` -> 0 sysroot crates
//!     * `#![no_std]`  -> 1 sysroot crate (`core` only; zero `std`/`alloc` tax)
//!     * normal        -> minimal (`core`, `alloc`, `std` — zero 22-crate tax!)
//! - Single-file `.bl` or `.rs` mode AND multi-crate Cargo workspace directory mode.

const std = @import("std");
const Allocator = std.mem.Allocator;
const registry = @import("../store/registry_store.zig");
const os_fast = @import("../store/os_fast.zig");
const cas = @import("../cas.zig");
const pool_api = @import("../fast/work_pool.zig");
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser.zig");
pub const sysroot_loader = @import("sysroot_loader.zig");
const runner = @import("../front/build_script_runner.zig");
const manifest = @import("../front/manifest.zig");
const macro = @import("../front/macro.zig");
const lang = @import("../lang/mod.zig");

pub const SymId = cas.SymId;
pub const CrateId = u32;
pub const FileId = u32;
pub const NONE: u32 = std.math.maxInt(u32);

pub const SysrootTier = enum(u8) {
    no_core = 0,
    no_std = 1,
    std = 2,
};

pub fn sysrootCratesForTier(tier: SysrootTier) []const []const u8 {
    return switch (tier) {
        .no_core => &.{},
        .no_std => &.{"core"},
        .std => &.{ "core", "alloc", "std" },
    };
}

pub const CrateRow = struct {
    name: SymId,
    edition: SymId,
    sysroot_tier: SysrootTier,
    root_file: FileId,
    file_start: u32,
    file_len: u32,
    dep_start: u32,
    dep_len: u32,
};

pub const SourceFileRow = struct {
    path: SymId,
    crate_id: CrateId,
    src: []const u8,
    lexed: lexer.LexResult,
    ast: parser.Ast,
    content_id: cas.ContentId,
    owns_src: bool,
    batch_owned: bool = false,
};

pub const DepSpec = struct {
    name: []const u8,
    path: []const u8,
};

pub const UsingCapabilities = struct {
    net: bool = false,
    rpc: bool = false,
    cas: bool = false,

    // using_caps lowers a declaration into a parameter and a matching
    // let at function entry. Inspect only active functions of the root crate.
    fn collect(w: *const Workspace, gpa: Allocator, io: std.Io) !UsingCapabilities {
        var result: UsingCapabilities = .{};
        for (0..w.files.len) |i| {
            const row = w.files.get(i);
            if (row.crate_id != 0 or row.ast.cfg_disabled_nodes.contains(0)) continue;
            var checked_source = false;
            for (row.ast.nodes.items(.tag), 0..) |tag, n| {
                if (tag != .item_fn or row.ast.cfg_disabled_nodes.contains(@intCast(n)) or row.ast.cfg_test_nodes.contains(@intCast(n))) continue;
                const info = row.ast.fnInfo(@intCast(n));
                if (info.body == parser.null_node) continue;
                const body = row.ast.nodes.get(info.body);
                const stmts = row.ast.extra_data.items[body.lhs..body.rhs];
                for (info.params) |p| {
                    const param = row.lexed.slice(row.src, row.ast.nodes.items(.main_tok)[p]);
                    if (!std.mem.startsWith(u8, param, "__cap_")) continue;
                    // Only .bl files go through using_caps before this scan.
                    // Reject a user-written copy of the lowering's private names.
                    const path = w.interner.get(row.path);
                    if (!std.mem.endsWith(u8, path, ".bl")) continue;
                    if (!checked_source) {
                        const raw = try readFileAnyPath(gpa, io, path);
                        defer gpa.free(raw);
                        const tokens = try lang.codeTokens(gpa, raw);
                        defer gpa.free(tokens);
                        var declared = false;
                        for (tokens) |token| {
                            if (std.mem.startsWith(u8, token.text, "__cap_")) return error.UndeclaredCapability;
                            if (token.is("using")) declared = true;
                        }
                        if (!declared) return error.UndeclaredCapability;
                        checked_source = true;
                    }
                    for (stmts) |s| {
                        const stmt = row.ast.nodes.get(s);
                        if (stmt.tag != .stmt_let or stmt.rhs == parser.null_node) break;
                        const binding = row.lexed.slice(row.src, stmt.main_tok + 1);
                        const init = row.lexed.slice(row.src, row.ast.nodes.items(.main_tok)[stmt.rhs]);
                        if (!std.mem.eql(u8, init, param)) continue;
                        inline for (.{ "net", "rpc", "cas" }) |name| {
                            if (std.mem.eql(u8, param, "__cap_" ++ name) and std.mem.eql(u8, binding, name)) @field(result, name) = true;
                        }
                    }
                }
            }
        }
        return result;
    }
};

pub const LoadOptions = struct {
    pub fn heapsEnabled(self: LoadOptions) bool {
        return self.heap_policy != .disabled and !std.mem.eql(u8, lookupEnv(self.environ, "BLAZE_NO_DEP_HEAP") orelse "", "1");
    }

    pub fn snapshotSlot(self: LoadOptions, mode: []const u8, root: []const u8, name: []const u8, cfg: macro.CfgEnv) cas.ContentId {
        const config = depPackKey(&.{ .name = name, .version = self.target }, mode, cfg, self.include_tests);
        return registry.identity(config, root);
    }
    using_capabilities: ?*?UsingCapabilities = null,
    heap_policy: enum { registry_only, all, disabled } = .registry_only,
    target: []const u8 = "aarch64-apple-darwin",
    patch_policy: manifest.patches.PatchPolicy = .{},
    /// Caller owns the cache arena across workspace loads.
    build_scripts: ?struct { cache: *runner.Cache, allocator: Allocator, files: []const runner.Pair = &.{} } = null,
    features: []const []const u8 = &.{},
    dep_interface_only: bool = false,
    /// Structural scans and their workspace digest are independent of parsing.
    /// Run them only for telemetry consumers or an explicit BLAZE_GPU_LEX mode.
    auto_lex_telemetry: bool = false,
    compute_content_hashes: bool = true,
    resolve_cargo_lock: bool = false,
    environ: std.process.Environ = .empty,
    jobs: u32 = 0,
    deps: []const DepSpec = &.{},
    include_tests: bool = false,
};

const LexBatch = @import("../front/workspace_lex.zig").WorkspaceLexBatch;

fn lexMode(opts: LoadOptions) LexBatch.Mode {
    const value = lookupEnv(opts.environ, "BLAZE_GPU_LEX") orelse return .auto;
    if (std.mem.eql(u8, value, "1")) return .gpu;
    if (std.mem.eql(u8, value, "0")) return .cpu;
    return .auto;
}

pub const Workspace = struct {
    /// Directory members before macro expansion, or resolved files for single-root loads.
    lex_telemetry: ?LexBatch.Telemetry = null,

    shards: []*std.heap.ArenaAllocator = &.{},
    compute_content_hashes: bool = true,
    /// Wall times for build --stats, measured across the worker joins.
    dep_probe_ns: i96 = 0,
    parse_expand_ns: i96 = 0,
    global_registry_hits: usize = 0,
    dep_pack_hits: usize = 0,
    dep_pack_misses: usize = 0,
    dep_heaps: std.ArrayListUnmanaged(@import("../store/registry_store.zig").Heap) = .empty,
    dep_packs: std.AutoHashMapUnmanaged(CrateId, @import("../store/registry_store.zig").Pack) = .empty,
    interner: cas.StringInterner,
    crates: std.MultiArrayList(CrateRow) = .{},
    files: std.MultiArrayList(SourceFileRow) = .{},
    crate_dep_edges: std.ArrayListUnmanaged(CrateDepEdge) = .empty,
    crate_dag_order: std.ArrayListUnmanaged(CrateId) = .empty,
    /// Maps `(@as(u64, parent_file_id) << 32) | mod_node_index` -> child `FileId` for out-of-line `mod foo;`.
    mod_files: std.AutoHashMapUnmanaged(u64, FileId) = .empty,
    /// Deduplicated transitive sysroot flags: [0] = core, [1] = alloc, [2] = std.
    sysroot_present: [3]bool = .{ false, false, false },
    include_tests: bool = false,

    fn needsBatch(self: *Workspace, io: std.Io, sources: []const []const u8, mode: LexBatch.Mode) !bool {
        if (mode == .gpu) return true;
        var bytes: usize = 0;
        for (sources) |src| bytes = try std.math.add(usize, bytes, src.len);
        if (bytes >= 4 * 1024 * 1024) return true;
        if (mode == .auto) return false;

        // Explicit CPU telemetry uses the original slices, without a slab.
        const simd = @import("../fast/simd_lex.zig");
        const start = std.Io.Clock.awake.now(io);
        var hash = std.crypto.hash.Blake3.init(.{});
        var total: usize = 0;
        for (sources) |src| {
            hash.update(src);
            var blocks = std.mem.window(u8, src, 64, 64);
            while (blocks.next()) |block| {
                var masks: [1]simd.Masks = undefined;
                simd.scanBlocks(block, &masks);
                const m = masks[0];
                total += @popCount(m.newline | m.quote | m.brace | m.comment);
            }
        }
        var digest: [32]u8 = undefined;
        hash.final(&digest);
        const us = @as(f64, @floatFromInt(@max(1, start.durationTo(std.Io.Clock.awake.now(io)).nanoseconds))) / 1000;
        self.lex_telemetry = .{
            .backend = if (@import("builtin").cpu.arch.endian() == .little and bytes >= 64) .neon_parallel else .scalar,
            .total_bytes = bytes,
            .file_count = sources.len,
            .elapsed_us = us,
            .throughput_gb_s = @as(f64, @floatFromInt(bytes)) / us / 1000,
            .structural_tokens = total,
            .workspace_blake3 = digest,
        };
        return false;
    }

    fn scanResolved(self: *Workspace, gpa: Allocator, io: std.Io, opts: LoadOptions) !void {
        const sources = self.files.items(.src);
        const mode = lexMode(opts);
        if (mode == .auto and !opts.auto_lex_telemetry) return;
        if (!try self.needsBatch(io, sources, mode)) return;
        var batch = try LexBatch.init(gpa, sources);
        defer batch.deinit();
        self.lex_telemetry = try batch.run(io, mode);
    }

    pub fn initEmpty(gpa: Allocator, include_tests: bool) !Workspace {
        return .{ .interner = try cas.StringInterner.init(gpa), .include_tests = include_tests };
    }

    pub fn deinit(self: *Workspace, gpa: Allocator) void {
        for (self.dep_heaps.items) |*heap| heap.deinit();
        self.dep_heaps.deinit(gpa);
        var packs = self.dep_packs.valueIterator();
        while (packs.next()) |pack| pack.deinit();
        self.dep_packs.deinit(gpa);
        const srcs = self.files.items(.src);
        const lexeds = self.files.items(.lexed);
        const asts = self.files.items(.ast);
        const owns = self.files.items(.owns_src);
        for (0..self.files.len) |i| {
            if (self.files.items(.batch_owned)[i]) continue;
            asts[i].deinit(gpa);
            lexeds[i].deinit(gpa);
            if (owns[i]) gpa.free(srcs[i]);
        }
        for (self.shards) |shard| {
            shard.deinit();
            gpa.destroy(shard);
        }
        gpa.free(self.shards);
        self.files.deinit(gpa);
        self.crates.deinit(gpa);
        self.crate_dep_edges.deinit(gpa);
        self.crate_dag_order.deinit(gpa);
        self.mod_files.deinit(gpa);
        self.interner.deinit(gpa);
    }

    pub inline fn lookupModFile(self: *const Workspace, parent_file: FileId, mod_node: parser.NodeIndex) ?FileId {
        return self.mod_files.get((@as(u64, parent_file) << 32) | @as(u64, mod_node));
    }

    pub fn sysrootCrateCount(self: *const Workspace) u32 {
        var c: u32 = 0;
        for (self.sysroot_present) |present| {
            if (present) c += 1;
        }
        return c;
    }

    pub fn totalParseErrors(self: *const Workspace) u32 {
        var total: u32 = 0;
        for (self.files.items(.ast)) |a| total += a.summary.error_count;
        return total;
    }

    pub fn totalInvalidTokens(self: *const Workspace) u32 {
        var total: u32 = 0;
        for (self.files.items(.lexed)) |l| total += l.invalid_count;
        return total;
    }

    pub fn totalFns(self: *const Workspace) u32 {
        var total: u32 = 0;
        for (self.files.items(.ast)) |a| total += a.summary.fn_count;
        return total;
    }

    pub fn totalItems(self: *const Workspace) u32 {
        var total: u32 = 0;
        for (self.files.items(.ast)) |a| total += a.summary.item_count;
        return total;
    }

    pub fn totalTokens(self: *const Workspace) usize {
        var total: usize = 0;
        for (self.files.items(.lexed)) |l| total += l.tokens.len;
        return total;
    }

    pub fn totalNodes(self: *const Workspace) usize {
        var total: usize = 0;
        for (self.files.items(.ast)) |a| total += a.nodeCount();
        return total;
    }

    pub fn recordSysrootTier(self: *Workspace, tier: SysrootTier) void {
        switch (tier) {
            .no_core => {},
            .no_std => {
                self.sysroot_present[0] = true; // core only
            },
            .std => {
                self.sysroot_present[0] = true; // core
                self.sysroot_present[1] = true; // alloc
                self.sysroot_present[2] = true; // std
            },
        }
    }

    /// Loads an in-memory single-file Rust crate (zero disk I/O).
    pub fn loadFromSource(gpa: Allocator, crate_name: []const u8, src: []const u8) !Workspace {
        var ws = try initEmpty(gpa, false);
        errdefer ws.deinit(gpa);
        try ws.addInMemoryCrate(gpa, crate_name, src);
        try ws.crate_dag_order.append(gpa, 0);
        return ws;
    }

    /// Loads an in-memory root crate linked against one or more local dependency crates on disk.
    pub fn loadFromSourceWithOptions(
        gpa: Allocator,
        io: std.Io,
        crate_name: []const u8,
        src: []const u8,
        opts: LoadOptions,
    ) !Workspace {
        var ws = try initEmpty(gpa, opts.include_tests);
        errdefer ws.deinit(gpa);
        try ws.addInMemoryCrate(gpa, crate_name, src);
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        var graph = CargoGraph{ .tmp = arena.allocator(), .io = io };
        graph.memory_root = true;
        try graph.register("", .{});
        try graph.resolve(&ws, gpa, opts, null);
        try ws.scanResolved(gpa, io, opts);
        return ws;
    }

    fn addInMemoryCrate(self: *Workspace, gpa: Allocator, crate_name: []const u8, src_in: []const u8) !void {
        const cfg_env = macro.CfgEnv{ .is_test = self.include_tests };
        var committed = false;
        var owned = try lang.expandBlazeSource(gpa, crate_name, src_in);
        errdefer if (!committed) if (owned) |buf| gpa.free(buf);
        if (try macro.MacroEngine.expandSource(gpa, owned orelse src_in, &cfg_env, .{ .file_path = crate_name, .module_path = crate_name })) |expanded| {
            if (owned) |buf| gpa.free(buf);
            owned = expanded;
        }
        const src = owned orelse src_in;
        const owns_src = owned != null;
        var lexed = try lexer.lex(gpa, src);
        errdefer if (!committed) lexed.deinit(gpa);
        var ast = try parser.parseWithCfg(gpa, src, &lexed.tokens, &cfg_env);
        errdefer if (!committed) ast.deinit(gpa);

        const tier = detectSysrootTier(&ast.summary);
        self.recordSysrootTier(tier);

        const crate_id: CrateId = @intCast(self.crates.len);
        const file_id: FileId = @intCast(self.files.len);
        const name_sym = try self.interner.intern(gpa, crate_name);
        const ed_sym = try self.interner.intern(gpa, "2024");
        const path_sym = try self.interner.intern(gpa, "<memory>");
        const content_id = cas.hashDomain("blaze.src.v1", src);

        try self.files.append(gpa, .{
            .path = path_sym,
            .crate_id = crate_id,
            .src = src,
            .lexed = lexed,
            .ast = ast,
            .content_id = content_id,
            .owns_src = owns_src,
        });
        committed = true;

        try self.crates.append(gpa, .{
            .name = name_sym,
            .edition = ed_sym,
            .sysroot_tier = tier,
            .root_file = file_id,
            .file_start = file_id,
            .file_len = 1,
            .dep_start = 0,
            .dep_len = 0,
        });
    }

    /// Loads a single .bl or .rs file with its modules, or a workspace directory.
    pub fn loadFromPath(gpa: Allocator, io: std.Io, path: []const u8) !Workspace {
        return loadFromPathWithOptions(gpa, io, path, .{});
    }

    pub fn loadFromPathWithOptions(gpa: Allocator, io: std.Io, path: []const u8, opts: LoadOptions) !Workspace {
        if (isSource(path)) {
            var ws = try initEmpty(gpa, opts.include_tests);
            ws.compute_content_hashes = opts.compute_content_hashes;
            errdefer ws.deinit(gpa);

            const base = std.fs.path.basename(path);
            const stem = sourceStem(base);
            var arena = std.heap.ArenaAllocator.init(gpa);
            defer arena.deinit();
            var graph = CargoGraph{ .tmp = arena.allocator(), .io = io };
            var base_dir = try graph.canonical(std.fs.path.dirname(path) orelse ".");
            var m = try graph.read(base_dir);
            var ancestor = base_dir;
            for (0..4) |_| {
                if (m != null) break;
                ancestor = std.fs.path.dirname(ancestor) orelse break;
                m = try graph.read(ancestor);
                if (m != null) base_dir = ancestor;
            }
            try graph.register(base_dir, m orelse .{});
            try graph.prepareRoot(opts);
            try graph.resolve(&ws, gpa, opts, .{ .name = stem, .path = path });
            try ws.scanResolved(gpa, io, opts);
            if (opts.using_capabilities) |caps| caps.* = try UsingCapabilities.collect(&ws, gpa, io);
            return ws;
        }
        var ws = try loadWorkspaceDir(gpa, io, path, opts);
        errdefer ws.deinit(gpa);
        if (opts.using_capabilities) |caps| caps.* = try UsingCapabilities.collect(&ws, gpa, io);
        return ws;
    }
    fn loadDiskFileAndMods(
        self: *Workspace,
        gpa: Allocator,
        io: std.Io,
        crate_id: CrateId,
        file_path: []const u8,
        is_crate_root: bool,
        depth: u32,
        cfg_env: macro.CfgEnv,
    ) !FileId {
        if (self.interner.lookup(file_path)) |sym| {
            for (self.files.items(.path), self.files.items(.crate_id), 0..) |path, owner, idx| {
                if (owner == crate_id and path.index() == sym.index()) return @intCast(idx);
            }
        }
        // A worker's local workspace uses its arena directly. Post-import
        // discovery runs after join and can reuse the first shard.
        const alloc = if (self.shards.len == 0) gpa else self.shards[0].allocator();
        var row = try @import("parallel_loader.zig").parseDisk(alloc, io, self, crate_id, file_path, &cfg_env);
        const file_id: FileId = @intCast(self.files.len);
        row.path = try self.interner.intern(gpa, file_path);
        try self.files.append(gpa, row);

        try self.loadDiskChildren(gpa, io, file_id, is_crate_root, depth, cfg_env);
        return file_id;
    }

    fn loadDiskChildren(self: *Workspace, gpa: Allocator, io: std.Io, file_id: FileId, is_crate_root: bool, depth: u32, cfg_env: macro.CfgEnv) anyerror!void {
        if (depth >= 16) return;
        const crate_id = self.files.items(.crate_id)[file_id];

        // Collect out-of-line `mod foo;` declarations (copy node indices first since `self.files` may grow).
        const PendingMod = struct {
            node: parser.NodeIndex,
            name: []const u8,
        };
        var pending: std.ArrayListUnmanaged(PendingMod) = .empty;
        defer pending.deinit(gpa);

        {
            const f_ast = &self.files.items(.ast)[file_id];
            const f_lexed = &self.files.items(.lexed)[file_id];
            const f_src = self.files.items(.src)[file_id];
            const tags = f_ast.nodes.items(.tag);
            const toks = f_ast.nodes.items(.main_tok);
            const rhss = f_ast.nodes.items(.rhs);
            const tok_tags = f_lexed.tokens.items(.tag);

            for (f_ast.rootItems()) |node| {
                if (f_ast.cfg_disabled_nodes.contains(node)) continue;
                if (!self.include_tests and f_ast.cfg_test_nodes.contains(node)) continue;
                if (tags[node] == .item_mod and rhss[node] == parser.null_node) {
                    if (self.lookupModFile(file_id, node) != null) continue;
                    const kw_tok = toks[node];
                    const name_tok = if (kw_tok + 1 < tok_tags.len) kw_tok + 1 else kw_tok;
                    const mod_name = f_lexed.slice(f_src, name_tok);
                    if (mod_name.len > 0) {
                        try pending.append(gpa, .{ .node = node, .name = mod_name });
                    }
                }
            }
        }

        if (pending.items.len == 0) return;
        // Interning child paths may move the interner's backing bytes.
        const file_path = try gpa.dupe(u8, self.interner.get(self.files.items(.path)[file_id]));
        defer gpa.free(file_path);
        const parent_dir = std.fs.path.dirname(file_path) orelse ".";
        const base_name = std.fs.path.basename(file_path);
        const is_dir_root = is_crate_root or isDirRoot(base_name);

        for (pending.items) |pm| {
            const mod_path = if (self.files.items(.ast)[file_id].module_paths.get(pm.node)) |path|
                try std.fs.path.resolveAlloc(gpa, &.{ parent_dir, path })
            else
                (try @import("parallel_loader.zig").locate(gpa, io, parent_dir, base_name, is_dir_root, pm.name) orelse continue).path;
            defer gpa.free(mod_path);
            const child_fid = try self.loadDiskFileAndMods(gpa, io, crate_id, mod_path, false, depth + 1, cfg_env);
            try self.mod_files.put(gpa, (@as(u64, file_id) << 32) | @as(u64, pm.node), child_fid);
        }
    }

    const MemberMeta = struct { cfg: macro.CfgEnv, prefix: []const u8, crate_id: CrateId, lib_path: ?[]const u8, has_macros: bool = false };
    fn loadWorkspaceDir(gpa: Allocator, io: std.Io, dir_path: []const u8, opts: LoadOptions) !Workspace {
        var ws = Workspace{ .compute_content_hashes = opts.compute_content_hashes, .interner = try cas.StringInterner.initCapacity(gpa, 4096, 65536), .include_tests = opts.include_tests };
        errdefer ws.deinit(gpa);
        var dir = try openDirAnyPath(io, dir_path, .{ .iterate = true });
        defer dir.close(io);
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const tmp = arena.allocator();
        var graph = CargoGraph{ .tmp = tmp, .io = io };
        var members: std.ArrayListUnmanaged(MemberMeta) = .empty;
        const base = try graph.canonical(dir_path);
        graph.root_dir = base;
        var batch = Batch{ .dir = dir, .io = io, .base_dir = base, .members = undefined, .graph = &graph, .compute_content_hashes = opts.compute_content_hashes, .shards = undefined };
        var scope: ?registry.Registry = null;
        if (opts.heap_policy == .all and opts.heapsEnabled() and lexMode(opts) == .auto and !opts.auto_lex_telemetry) {
            if (lookupEnv(opts.environ, "HOME")) |home_path| {
                const home = try std.Io.Dir.openDirAbsolute(io, home_path, .{});
                defer home.close(io);
                scope = try registry.Registry.open(tmp, io, home);
                batch.scope = &scope.?;
            }
        }
        defer if (scope) |*store| store.close();
        {
            const lease = try pool_api.acquirePool(io, opts.jobs);
            defer lease.release();
            const pool = lease.pool;
            try @import("parallel_loader.zig").ensureShards(gpa, &ws, pool.threadCount());
            batch.shards = ws.shards;
            try batch.collect(tmp, pool);
            try graph.prepareRoot(opts);
            const root = batch.root;
            try members.ensureTotalCapacity(tmp, graph.packages.items.len);
            try ws.crates.ensureTotalCapacity(gpa, graph.packages.items.len);
            for (graph.packages.items, 0..) |*pkg, i| {
                try graph.configureBuild(pkg, opts, i != 0);
                const m = pkg.m;
                const name = m.lib_name orelse if (m.package.name.len > 0) m.package.name else std.fs.path.basename(pkg.dir);
                const edition = if (m.package.edition.len > 0) m.package.edition else root.workspace_edition orelse "2024";
                const prefix = if (pkg.dir.len > base.len) pkg.dir[base.len + 1 ..] else "";
                try ws.crates.append(gpa, .{ .name = try ws.interner.intern(gpa, try normalizeCrateName(tmp, name)), .edition = try ws.interner.intern(gpa, edition), .sysroot_tier = .std, .root_file = NONE, .file_start = 0, .file_len = 0, .dep_start = 0, .dep_len = 0 });
                const cfg = pkg.cfg;
                try members.append(tmp, .{ .cfg = cfg, .prefix = prefix, .crate_id = @intCast(i), .lib_path = if (m.lib_path) |p| try std.fs.path.resolveAlloc(tmp, &.{ prefix, p }) else null });
            }
            batch.members = members.items;
            const mode = lexMode(opts);
            if (mode != .auto or opts.auto_lex_telemetry) {
                const sources = try tmp.alloc([]const u8, batch.files.len);
                for (batch.files, sources) |file, *src| src.* = file.data;
                if (try ws.needsBatch(io, sources, mode)) {
                    var prelex = try LexBatch.init(tmp, sources);
                    defer prelex.deinit();
                    ws.lex_telemetry = try prelex.runWithPool(io, mode, pool);
                }
            }
            try batch.parseAll(tmp, pool, gpa, &ws, opts);
        }
        const results = batch.results;
        try ws.files.ensureTotalCapacity(gpa, batch.files.len);
        const by_sym = try tmp.alloc(FileId, ws.interner.count() + batch.files.len);
        @memset(by_sym, NONE);
        const roots = ws.crates.items(.root_file);
        for (batch.files, results) |input, *slot| {
            const rel = input.path;
            if (slot.failure) |err| return err;
            var row = slot.row.?;
            const crate_id = row.crate_id;
            if (row.ast.summary.macro_def_count != 0) members.items[crate_id].has_macros = true;
            const file_id: FileId = @intCast(ws.files.len);
            row.path = try ws.interner.intern(gpa, rel);
            by_sym[row.path.index()] = file_id;
            const is_root_file = if (members.items[crate_id].lib_path) |lib| std.mem.eql(u8, lib, rel) else isRootName(std.fs.path.basename(rel));

            if (is_root_file and roots[crate_id] == NONE) roots[crate_id] = file_id;
            if (ws.crates.items(.file_len)[crate_id] == 0) ws.crates.items(.file_start)[crate_id] = file_id;
            ws.crates.items(.file_len)[crate_id] += 1;
            ws.files.appendAssumeCapacity(row);
            slot.row = null;
        }

        // A nested package's lib can sort before the package's own src/lib.
        // Prefer conventional targets in the directory index, preserving an
        // explicit [lib].path and the loose-source fallback.
        for (members.items, roots, ws.crates.items(.sysroot_tier)) |member, *root, *tier| {
            if (member.lib_path == null) {
                targets: for ([_][]const u8{ "src/lib", "src/main" }) |stem| {
                    for (source_extensions) |ext| {
                        const path = try std.mem.concat(tmp, u8, &.{ member.prefix, if (member.prefix.len == 0) "" else "/", stem, ext });
                        const sym = ws.interner.lookup(path) orelse continue;
                        const id = by_sym[sym.index()];
                        if (id == NONE or ws.files.items(.crate_id)[id] != member.crate_id) continue;
                        root.* = id;
                        break :targets;
                    }
                }
            }
            if (root.* == NONE and member.lib_path == null) {
                for (graph.packages.items[member.crate_id].m.bins.items) |target| {
                    const path = target.path orelse continue;
                    const resolved = try std.fs.path.resolveAlloc(tmp, &.{ member.prefix, path });
                    const sym = ws.interner.lookup(resolved) orelse continue;
                    const id = by_sym[sym.index()];
                    if (id == NONE or ws.files.items(.crate_id)[id] != member.crate_id) continue;
                    root.* = id;
                    break;
                }
            }
            if (root.* != NONE) tier.* = detectSysrootTier(&ws.files.items(.ast)[root.*].summary);
        }
        graph.batch_paths = by_sym;
        try ws.mod_files.ensureTotalCapacity(gpa, @intCast(batch.files.len));
        for (0..batch.files.len) |i| try ws.linkBatchChildren(gpa, tmp, @intCast(i), by_sym);

        for (roots, members.items) |root, member| {
            if (root != NONE and member.has_macros and !batch.hit(member.crate_id)) try expandModuleTree(&ws, gpa, .{ .batch = .{ .paths = by_sym, .io = io, .jobs = opts.jobs } }, root, member.cfg);
        }

        if (batch.scope != null) {
            const lease = try pool_api.acquirePool(io, opts.jobs);
            defer lease.release();
            lease.pool.parallelFor(batch.snapshots.len, &batch, Batch.persist);
            for (batch.snapshots) |snapshot| if (snapshot.failure) |err| return err;
        }

        // Compute minimal transitive sysroot closure across all active crates.
        const tiers = ws.crates.items(.sysroot_tier);
        const file_lens = ws.crates.items(.file_len);
        for (0..ws.crates.len) |ci| {
            if (file_lens[ci] > 0) {
                ws.recordSysrootTier(tiers[ci]);
            }
        }

        try graph.resolve(&ws, gpa, opts, null);
        // Keep the complete directory index. Only resolve modules reachable
        // from targets after local and imported macros have introduced links.
        const active = try tmp.alloc(bool, ws.files.len);
        @memset(active, true);
        const failures = try tmp.alloc(bool, ws.files.len);
        @memset(failures, false);
        var work: std.ArrayListUnmanaged(FileId) = .empty;
        for (batch.files, results) |input, slot| {
            const id = by_sym[ws.interner.lookup(input.path).?.index()];
            const cid = ws.files.items(.crate_id)[id];
            const member = members.items[cid];
            const pkg = graph.packages.items[cid].m;
            const local = if (member.prefix.len != 0 and input.path.len > member.prefix.len and input.path[member.prefix.len] == '/' and std.mem.startsWith(u8, input.path, member.prefix)) input.path[member.prefix.len + 1 ..] else input.path;
            const parent_dir = std.fs.path.dirname(local) orelse "";
            const managed = std.mem.startsWith(u8, local, "src/") or std.mem.startsWith(u8, local, "tests/");
            const root = ws.crates.items(.root_file)[cid];
            active[id] = root == NONE or root == id or pkg.package.name.len == 0 or !managed or
                std.mem.eql(u8, parent_dir, "tests") or std.mem.eql(u8, parent_dir, "src/bin") or std.mem.eql(u8, sourceStem(local), "src/main") or
                ((std.mem.startsWith(u8, parent_dir, "tests/") or std.mem.startsWith(u8, parent_dir, "src/bin/")) and std.mem.eql(u8, sourceStem(std.fs.path.basename(local)), "main"));
            for ([_][]const manifest.TargetEntry{ pkg.bins.items, pkg.tests.items }) |targets| {
                for (targets) |target| if (target.path) |path| {
                    if (std.mem.eql(u8, path, local)) active[id] = true;
                };
            }
            failures[id] = slot.compile_error;
            if (active[id]) try work.append(tmp, id);
        }
        while (work.pop()) |id| {
            const ast = &ws.files.items(.ast)[id];
            if (ast.cfg_disabled_nodes.contains(0)) continue;
            if (failures[id]) return error.CompileError;
            for (ast.rootItems()) |node| {
                if (ast.nodes.items(.tag)[node] != .item_mod) continue;
                const child = ws.lookupModFile(id, node) orelse continue;
                if (active[child]) continue;
                active[child] = true;
                try work.append(tmp, child);
            }
        }

        // Directory indexing retains every declaration. A test build only
        // resolves active targets. Use the persisted root cfg bit so the
        // same selection survives a workspace cache round trip.
        if (opts.include_tests) {
            for (active, ws.files.items(.ast)) |reachable, *ast| {
                if (!reachable) try ast.cfg_disabled_nodes.put(ws.shards[0].allocator(), 0, {});
            }
        }
        return ws;
    }

    fn linkBatchChildren(ws: *Workspace, gpa: Allocator, tmp: Allocator, fid: FileId, by_sym: []const FileId) !void {
        const rel = ws.interner.get(ws.files.items(.path)[fid]);
        const f_ast = &ws.files.items(.ast)[fid];
        const f_lexed = &ws.files.items(.lexed)[fid];
        const f_src = ws.files.items(.src)[fid];
        const tags = f_ast.nodes.items(.tag);
        const toks = f_ast.nodes.items(.main_tok);
        const rhss = f_ast.nodes.items(.rhs);
        const tok_tags = f_lexed.tokens.items(.tag);

        const base_name = std.fs.path.basename(rel);
        const cid = ws.files.items(.crate_id)[fid];
        const is_dir_root = ws.crates.items(.root_file)[cid] == fid or isDirRoot(base_name);
        const stem = sourceStem(base_name);

        for (f_ast.rootItems()) |node| {
            if (tags[node] != .item_mod or rhss[node] != parser.null_node) continue;
            if (f_ast.cfg_disabled_nodes.contains(node)) continue;
            if (!ws.include_tests and f_ast.cfg_test_nodes.contains(node)) continue;
            if (ws.lookupModFile(fid, node) != null) continue;
            const kw_tok = toks[node];
            const name_tok = if (kw_tok + 1 < tok_tags.len) kw_tok + 1 else kw_tok;
            const mod_name = f_lexed.slice(f_src, name_tok);
            if (mod_name.len == 0) continue;

            var buf: [std.Io.Dir.max_path_bytes]u8 = undefined;
            const prefix = rel[0 .. rel.len - base_name.len];
            const child_fid: ?FileId = blk: {
                if (f_ast.module_paths.get(node)) |override| {
                    const path = try std.fs.path.resolveAlloc(tmp, &.{ prefix, override });
                    const sym = ws.interner.lookup(path) orelse break :blk null;
                    if (sym.index() >= by_sym.len) break :blk null;
                    break :blk if (by_sym[sym.index()] != NONE) by_sym[sym.index()] else null;
                }
                for (module_suffixes) |suffix| {
                    for ([_]bool{ true, false }) |nested| {
                        if (nested and is_dir_root) continue;
                        const path = if (nested)
                            try std.fmt.bufPrint(&buf, "{s}{s}/{s}{s}", .{ prefix, stem, mod_name, suffix })
                        else
                            try std.fmt.bufPrint(&buf, "{s}{s}{s}", .{ prefix, mod_name, suffix });
                        const sym = ws.interner.lookup(path) orelse continue;
                        if (sym.index() >= by_sym.len) continue;
                        if (by_sym[sym.index()] != NONE) break :blk by_sym[sym.index()];
                    }
                }
                break :blk null;
            };
            if (child_fid) |cfid| {
                try ws.mod_files.put(gpa, (@as(u64, fid) << 32) | @as(u64, node), cfid);
            }
        }
    }
};

pub fn detectSysrootTier(summary: *const parser.AstSummary) SysrootTier {
    if (summary.has_no_core) return .no_core;
    if (summary.has_no_std) return .no_std;
    return .std;
}

fn matchOwningCrate(rel_path: []const u8, members: []const Workspace.MemberMeta) CrateId {
    var best_crate: CrateId = 0;
    var best_len: usize = 0;
    for (members) |m| {
        if (m.prefix.len == 0) {
            if (best_len == 0) best_crate = m.crate_id;
            continue;
        }
        if (std.mem.startsWith(u8, rel_path, m.prefix) and
            (rel_path.len == m.prefix.len or rel_path[m.prefix.len] == '/'))
        {
            if (m.prefix.len > best_len) {
                best_len = m.prefix.len;
                best_crate = m.crate_id;
            }
        }
    }
    return best_crate;
}

fn isIgnoredDir(name: []const u8) bool {
    return std.mem.eql(u8, name, ".git") or std.mem.eql(u8, name, "target") or
        std.mem.eql(u8, name, "zig-out") or std.mem.eql(u8, name, ".zig-cache");
}

pub const source_extensions = [_][]const u8{ ".bl", ".rs" };
pub const module_suffixes = [_][]const u8{ ".bl", "/mod.bl", ".rs", "/mod.rs" };

pub fn isSource(path: []const u8) bool {
    for (source_extensions) |ext| {
        if (std.mem.endsWith(u8, path, ext)) return true;
    }
    return false;
}

pub fn sourceStem(base: []const u8) []const u8 {
    return if (isSource(base)) base[0 .. base.len - 3] else base;
}

fn isRootName(base: []const u8) bool {
    const stem = sourceStem(base);
    return stem.len != base.len and (std.mem.eql(u8, stem, "lib") or std.mem.eql(u8, stem, "main"));
}

pub fn isDirRoot(base: []const u8) bool {
    return isRootName(base) or (isSource(base) and std.mem.eql(u8, sourceStem(base), "mod"));
}

pub fn pathExists(io: std.Io, path: []const u8) !bool {
    std.Io.Dir.cwd().access(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}

pub fn implicitSource(tmp: Allocator, io: std.Io, dir: []const u8, stem: []const u8) !?[]const u8 {
    for (source_extensions) |ext| {
        const path = try std.fmt.allocPrint(tmp, "{s}/{s}{s}", .{ dir, stem, ext });
        errdefer tmp.free(path);
        if (try pathExists(io, path)) return path;
        tmp.free(path);
    }
    return null;
}

fn readFileAnyPath(gpa: Allocator, io: std.Io, path: []const u8) ![]u8 {
    return std.Io.Dir.cwd().readFileAlloc(io, path, gpa, .limited(32 * 1024 * 1024));
}

fn openDirAnyPath(io: std.Io, path: []const u8, opts: std.Io.Dir.OpenOptions) !std.Io.Dir {
    if (std.fs.path.isAbsolute(path)) {
        return std.Io.Dir.openDirAbsolute(io, path, opts);
    }
    return std.Io.Dir.cwd().openDir(io, path, opts);
}

pub const CrateDepEdge = struct { from: CrateId, to: CrateId, alias: SymId };

pub fn normalizeCrateName(gpa: Allocator, name: []const u8) ![]u8 {
    const buf = try gpa.dupe(u8, name);
    std.mem.replaceScalar(u8, buf, '-', '_');
    return buf;
}

pub fn lookupEnv(environ: std.process.Environ, comptime name: [:0]const u8) ?[]const u8 {
    if (@import("builtin").os.tag != .windows) return environ.getPosix(name) orelse envVar(name);
    return envVar(name) orelse if (comptime std.mem.eql(u8, name, "HOME")) envVar("USERPROFILE") else null;
}

pub fn envVar(name: [*:0]const u8) ?[]const u8 {
    return std.mem.span(std.c.getenv(name) orelse return null);
}

const CargoGraph = struct {
    batch_paths: []FileId = &.{},
    memory_root: bool = false,
    lock: ?manifest.CargoLock = null,
    root_dir: ?[]const u8 = null,
    patches: std.StringHashMapUnmanaged([]const u8) = .empty,
    vendor: ?[]const u8 = null,
    vendor_index: ?std.StringHashMapUnmanaged(std.ArrayListUnmanaged([]const u8)) = null,
    registry_dirs: std.ArrayListUnmanaged([]const u8) = .empty,
    tmp: Allocator,
    io: std.Io,
    packages: std.ArrayListUnmanaged(Package) = .empty,
    dirs: std.StringHashMapUnmanaged(CrateId) = .empty,
    manifests: std.StringHashMapUnmanaged(?manifest.Manifest) = .empty,
    const DiskSource = struct { name: []const u8, path: []const u8 };
    const Package = struct {
        source: ?DiskSource = null,
        dir: []const u8,
        m: manifest.Manifest,
        cfg: macro.CfgEnv = .{},
        locked: ?*const manifest.LockPackage = null,
        // Vendored registry sources share path semantics, but not checksum cache eligibility.
        published: bool = false,
        alias: []const u8 = "",
        edge_start: u32 = 0,
        enabled: std.ArrayListUnmanaged([]const u8) = .empty,

        fn enable(self: *Package, tmp: Allocator, name: []const u8) !void {
            for (self.enabled.items) |item| {
                if (std.mem.eql(u8, item, name)) return;
            }
            try self.enabled.append(tmp, name);
        }

        fn configure(self: *Package, tmp: Allocator, defaults: bool, requested: []const []const u8) !void {
            var i = self.enabled.items.len;
            if (defaults) {
                for (self.m.feature_names.items) |name| {
                    if (std.mem.eql(u8, name, "default")) try self.enable(tmp, name);
                }
                for (self.m.default_features.items) |name| try self.enable(tmp, name);
            }
            for (requested) |name| try self.enable(tmp, name);
            while (i < self.enabled.items.len) : (i += 1) {
                const name = self.enabled.items[i];
                for (self.m.featureEnables(name)) |child| try self.enable(tmp, child);
                if (std.mem.findScalar(u8, name, '/')) |slash| {
                    if (slash > 0 and name[slash - 1] != '?') try self.enable(tmp, name[0..slash]);
                }
            }
            self.cfg.features = self.enabled.items;
            if (self.m.package.version.len != 0) self.cfg.package_version = self.m.package.version;
        }

        fn forwardedFeature(feature: []const u8, alias: []const u8) ?[]const u8 {
            const slash = std.mem.findScalar(u8, feature, '/') orelse return null;
            if (!std.mem.eql(u8, std.mem.trimEnd(u8, feature[0..slash], "?"), alias)) return null;
            return feature[slash + 1 ..];
        }

        fn configureForwarded(self: *Package, tmp: Allocator, alias: []const u8, features: []const []const u8) !void {
            for (features) |feature| {
                if (forwardedFeature(feature, alias)) |name| try self.configure(tmp, false, &.{name});
            }
        }

        fn optionalEnabled(self: Package, alias: []const u8) bool {
            if (self.cfg.hasFeature(alias)) return true;
            for (self.enabled.items) |name| {
                if (std.mem.startsWith(u8, name, "dep:") and std.mem.eql(u8, name[4..], alias)) return true;
            }
            return false;
        }
    };

    fn addPatches(self: *CargoGraph, base: []const u8, patches: []const manifest.PatchSpec) !void {
        for (patches) |patch| {
            const path = patch.path orelse continue;
            try self.patches.put(self.tmp, patch.package orelse patch.name, try std.fs.path.resolveAlloc(self.tmp, &.{ base, path }));
        }
    }

    fn discoverSources(self: *CargoGraph, start: []const u8) ![]const u8 {
        const config = try manifest.loadCargoConfigUpwards(self.tmp, self.io, start);
        var origin = start;
        if (config) |loaded| {
            if (loaded.config.vendoredDirectory()) |path| {
                const vendor = try std.fs.path.resolveAlloc(self.tmp, &.{ loaded.config_root, path });
                self.vendor = vendor;
                // Packaged crates can ship a standalone lockfile and workspace.
                // Resolve them in the consuming project's source context.
                var ancestor = std.fs.path.dirname(start);
                while (ancestor) |dir| : (ancestor = std.fs.path.dirname(dir)) {
                    if (std.mem.eql(u8, dir, vendor)) {
                        origin = loaded.config_root;
                        break;
                    }
                }
            }
        }
        var base = origin;
        while (true) {
            if (try self.readRaw(base)) |m| {
                if (m.has_workspace or std.mem.eql(u8, base, origin)) try self.addPatches(base, m.patches.items);
                if (m.has_workspace) break;
            }
            base = std.fs.path.dirname(base) orelse break;
        }
        if (config) |loaded| try self.addPatches(loaded.config_root, loaded.config.patches.items);
        return origin;
    }

    fn vendorMatches(self: *CargoGraph, dir: []const u8, name: []const u8, locked: ?*const manifest.LockPackage, req: ?[]const u8) !bool {
        const m = try self.read(dir) orelse return false;
        if (!std.mem.eql(u8, m.package.name, name)) return false;
        if (locked) |pkg| return std.mem.eql(u8, m.package.version, pkg.version);
        return req == null or manifest.matchesVersionPrefix(m.package.version, req.?);
    }

    fn vendorDir(self: *CargoGraph, dep: manifest.Dependency, locked: ?*const manifest.LockPackage) !?[]const u8 {
        const base = self.vendor orelse return null;
        const name = dep.package orelse dep.name;
        if (name.len == 0 or std.mem.eql(u8, name, ".") or std.mem.eql(u8, name, "..") or std.mem.findAny(u8, name, "/\\") != null)
            return error.InvalidVendorPackage;
        const version = if (locked) |pkg| pkg.version else dep.version;
        if (version) |ver| {
            if (std.mem.findAny(u8, ver, "/\\") != null) return error.InvalidVendorPackage;
            const leaf = try std.fmt.allocPrint(self.tmp, "{s}-{s}", .{ name, ver });
            const path = try std.fs.path.join(self.tmp, &.{ base, leaf });
            if (try self.vendorMatches(path, name, locked, dep.version)) return try self.canonical(path);
        }
        const plain = try std.fs.path.join(self.tmp, &.{ base, name });
        if (try self.vendorMatches(plain, name, locked, dep.version)) return try self.canonical(plain);

        // Nonstandard directory names require manifest inspection. Index once per graph.
        if (self.vendor_index == null) {
            var dir = openDirAnyPath(self.io, base, .{ .iterate = true }) catch |err| switch (err) {
                error.FileNotFound => return null,
                else => return err,
            };
            defer dir.close(self.io);
            self.vendor_index = .empty;
            var iter = dir.iterate();
            while (try iter.next(self.io)) |entry| {
                if (entry.kind != .directory) continue;
                const path = try std.fs.path.join(self.tmp, &.{ base, entry.name });
                const m = try self.readRaw(path) orelse continue;
                const slot = try self.vendor_index.?.getOrPut(self.tmp, m.package.name);
                if (!slot.found_existing) slot.value_ptr.* = .empty;
                try slot.value_ptr.append(self.tmp, path);
            }
        }
        const candidates = self.vendor_index.?.get(name) orelse return null;
        var found: ?[]const u8 = null;
        for (candidates.items) |path| {
            if (!try self.vendorMatches(path, name, locked, dep.version)) continue;
            if (found != null) return error.AmbiguousVendorPackage;
            found = path;
        }
        return if (found) |path| try self.canonical(path) else null;
    }

    fn readLock(self: *CargoGraph, start: []const u8) !void {
        var base = start;
        for (0..6) |_| {
            const path = try std.fs.path.join(self.tmp, &.{ base, "Cargo.lock" });
            const data = readFileAnyPath(self.tmp, self.io, path) catch |err| switch (err) {
                error.FileNotFound => {
                    base = std.fs.path.dirname(base) orelse break;
                    continue;
                },
                else => return err,
            };
            self.lock = try manifest.parseCargoLock(self.tmp, data);
            const root = &self.packages.items[0];
            if (!std.mem.eql(u8, base, self.root_dir orelse root.dir)) {
                if (self.lock.?.findPackage(root.m.package.name, root.m.package.version) != null)
                    try self.restrictDefaults(root);
            }
            break;
        }
    }

    // An ancestor lock may omit optional dependencies, including ones enabled
    // by a forwarded feature (e.g. rand_core/os_rng). Keep each default atomic.
    fn restrictDefaults(self: *CargoGraph, root: *Package) !void {
        var kept: std.ArrayList([]const u8) = .empty;
        for (root.m.default_features.items) |feature| {
            if (try self.availableDefault(root, feature)) try kept.append(self.tmp, feature);
        }
        if (kept.items.len == root.m.default_features.items.len) return;
        root.enabled.clearRetainingCapacity();
        try root.configure(self.tmp, false, kept.items);
    }

    fn availableDefault(self: *CargoGraph, root: *const Package, feature: []const u8) !bool {
        var branch = Package{ .dir = root.dir, .m = root.m };
        try branch.configure(self.tmp, false, &.{feature});
        var pending: std.ArrayList(Package) = .empty;
        var children: std.StringHashMapUnmanaged(Package) = .empty;
        try pending.append(self.tmp, branch);
        while (pending.pop()) |pkg| {
            for (pkg.m.dependencies.items) |dep| {
                if (dep.workspace or dep.path != null or self.patches.contains(dep.package orelse dep.name)) continue;
                // Required dependencies bring their own features independently
                // of this branch. Only follow features forwarded to them.
                if (dep.optional) {
                    if (!pkg.optionalEnabled(dep.name)) continue;
                } else {
                    for (pkg.enabled.items) |name| {
                        if (Package.forwardedFeature(name, dep.name) != null) break;
                    } else continue;
                }
                const locked = try self.lockedDep(&pkg, dep) orelse {
                    // Required edges are diagnosed by resolve, independent of defaults.
                    if (dep.optional) return false;
                    continue;
                };
                const dir = try self.vendorDir(dep, locked) orelse continue;
                const entry = try children.getOrPut(self.tmp, dir);
                const child = entry.value_ptr;
                if (!entry.found_existing) child.* = .{
                    .dir = dir,
                    .m = try self.read(dir) orelse return error.MissingDependencyManifest,
                    .locked = locked,
                };
                const before = child.enabled.items.len;
                if (dep.optional) try child.configure(self.tmp, dep.default_features, dep.features.items);
                try child.configureForwarded(self.tmp, dep.name, pkg.enabled.items);
                if (child.enabled.items.len != before) try pending.append(self.tmp, child.*);
            }
        }
        return true;
    }

    fn lockedDep(self: *CargoGraph, pkg: *const Package, dep: manifest.Dependency) !?*const manifest.LockPackage {
        const lock = self.lock orelse return null;
        const name = dep.package orelse dep.name;
        const parent = pkg.locked orelse lock.findPackage(pkg.m.package.name, pkg.m.package.version);
        var requirement = dep.version;
        if (parent) |p| {
            for (p.dependencies.items) |ref| {
                var parts = std.mem.tokenizeScalar(u8, ref, ' ');
                if (!std.mem.eql(u8, parts.next() orelse continue, name)) continue;
                // A lock edge already records Cargo’s resolved version, which
                // may be newer than the manifest’s minimum requirement.
                requirement = null;
                const version = parts.next() orelse break;
                for (lock.packages.items) |*candidate| {
                    if (std.mem.eql(u8, candidate.name, name) and std.mem.eql(u8, candidate.version, version))
                        return candidate;
                }
                return null;
            }
        }
        var found: ?*const manifest.LockPackage = null;
        for (lock.packages.items) |*candidate| {
            if (!std.mem.eql(u8, candidate.name, name)) continue;
            if (requirement) |req| {
                if (!manifest.matchesVersionPrefix(candidate.version, req)) continue;
            }
            if (found != null) return error.AmbiguousLockedPackage;
            found = candidate;
        }
        return found;
    }

    fn registryDir(self: *CargoGraph, environ: std.process.Environ, pkg: *const manifest.LockPackage) ![]const u8 {
        if (self.registry_dirs.items.len == 0) {
            const home = lookupEnv(environ, "CARGO_HOME") orelse try std.fs.path.join(self.tmp, &.{ lookupEnv(environ, "HOME") orelse return error.MissingCargoHome, ".cargo" });
            const src = try std.fs.path.join(self.tmp, &.{ home, "registry", "src" });
            var dir = try openDirAnyPath(self.io, src, .{ .iterate = true });
            defer dir.close(self.io);
            var iter = dir.iterate();
            while (try iter.next(self.io)) |entry| {
                if (entry.kind == .directory) try self.registry_dirs.append(self.tmp, try std.fs.path.join(self.tmp, &.{ src, entry.name }));
            }
        }
        if (std.mem.findAny(u8, pkg.name, "/\\") != null or std.mem.findAny(u8, pkg.version, "/\\") != null)
            return error.InvalidLockedPackage;
        const leaf = try std.fmt.allocPrint(self.tmp, "{s}-{s}", .{ pkg.name, pkg.version });
        for (self.registry_dirs.items) |base| {
            const dir = try std.fs.path.join(self.tmp, &.{ base, leaf });
            if (try self.read(dir)) |m| {
                if (!std.mem.eql(u8, m.package.name, pkg.name) or !std.mem.eql(u8, m.package.version, pkg.version))
                    return error.RegistryPackageMismatch;
                return dir;
            }
        }
        return error.MissingRegistrySource;
    }

    fn read(self: *CargoGraph, dir: []const u8) !?manifest.Manifest {
        var m = try self.readRaw(dir) orelse return null;
        if (m.package.version_workspace) {
            var root = m;
            var base = dir;
            while (!root.has_workspace) {
                base = std.fs.path.dirname(base) orelse return error.MissingWorkspaceVersion;
                root = try self.readRaw(base) orelse continue;
            }
            m.package.version = root.workspace_version orelse return error.MissingWorkspaceVersion;
        }
        return m;
    }

    fn readRaw(self: *CargoGraph, dir: []const u8) !?manifest.Manifest {
        const entry = try self.manifests.getOrPut(self.tmp, dir);
        if (entry.found_existing) return entry.value_ptr.*;
        entry.value_ptr.* = null;
        const path = try std.fs.path.join(self.tmp, &.{ dir, "Cargo.toml" });
        const data = readFileAnyPath(self.tmp, self.io, path) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        entry.value_ptr.* = try manifest.parse(self.tmp, data);
        return entry.value_ptr.*;
    }
    fn register(self: *CargoGraph, dir: []const u8, m: manifest.Manifest) !void {
        try self.dirs.put(self.tmp, dir, @intCast(self.packages.items.len));
        var pkg = Package{ .dir = dir, .m = m };
        try pkg.configure(self.tmp, true, &.{});
        try self.packages.append(self.tmp, pkg);
    }
    fn canonical(self: *CargoGraph, path: []const u8) ![]const u8 {
        if (self.dirs.getKey(path)) |known| return known;
        return std.Io.Dir.cwd().realPathFileAlloc(self.io, path, self.tmp);
    }

    fn depDir(self: *CargoGraph, pkg: *const Package, dep: *manifest.Dependency) !?[]const u8 {
        // A published path refers to the author's checkout, never to our filesystem.
        if (pkg.published) return null;
        var base = pkg.dir;
        var path = dep.path;
        if (dep.workspace) {
            for (0..5) |_| {
                if (try self.read(base)) |m| {
                    if (m.findWorkspaceDependency(dep.name)) |inherited| {
                        path = inherited.path;
                        dep.package = inherited.package;
                        dep.version = inherited.version;
                        dep.default_features = inherited.default_features and dep.default_features;
                        dep.optional = inherited.optional or dep.optional;
                        var features = try inherited.features.clone(self.tmp);
                        try features.appendSlice(self.tmp, dep.features.items);
                        dep.features = features;
                        break;
                    }
                    if (m.has_workspace) {
                        for (m.workspace_members.items) |member| {
                            if (excluded(&m, member)) continue;
                            const sub = try std.fs.path.join(self.tmp, &.{ base, member });
                            if (try self.read(sub)) |candidate| {
                                if (std.mem.eql(u8, candidate.package.name, dep.package orelse dep.name)) return try self.canonical(sub);
                            }
                        }
                        break;
                    }
                }
                base = std.fs.path.dirname(base) orelse break;
            }
        }
        const rel = path orelse return null;
        return try self.canonical(if (std.fs.path.isAbsolute(rel)) rel else try std.fs.path.join(self.tmp, &.{ base, rel }));
    }

    fn configureTarget(cfg: *macro.CfgEnv, opts: LoadOptions) void {
        cfg.is_test = opts.include_tests;
        var parts = std.mem.splitScalar(u8, opts.target, '-');
        cfg.target_arch = parts.next().?;
        const wasm = std.mem.eql(u8, cfg.target_arch, "wasm32");
        cfg.target_pointer_width = if (wasm or std.mem.eql(u8, cfg.target_arch, "i686")) "32" else "64";
        cfg.target_vendor = parts.next() orelse "unknown";
        const os = parts.next() orelse if (wasm) "wasi" else "unknown";
        cfg.target_os = if (std.mem.eql(u8, os, "darwin")) "macos" else os;
        cfg.target_env = parts.next() orelse "";
        cfg.target_family = if (wasm) "wasm" else if (std.mem.eql(u8, os, "windows")) "windows" else "unix";
        if (wasm and std.mem.startsWith(u8, cfg.target_vendor, "wasip")) {
            cfg.target_env = cfg.target_vendor[4..];
            cfg.target_vendor = "unknown";
        }
    }

    // Stable key/value pairs for AST retention and dependency pack hashing.
    fn pairs(tmp: Allocator, table: anytype) ![]const []const u8 {
        const keys = try tmp.alloc([]const u8, table.count());
        var it = table.keyIterator();
        for (keys) |*key| key.* = it.next().?.*;
        std.mem.sort([]const u8, keys, {}, struct {
            fn less(_: void, a: []const u8, b: []const u8) bool {
                return std.mem.lessThan(u8, a, b);
            }
        }.less);
        const result = try tmp.alloc([]const u8, keys.len * 2);
        for (keys, 0..) |key, i| {
            result[i * 2] = key;
            result[i * 2 + 1] = table.get(key).?;
        }
        return result;
    }

    fn configureBuild(self: *CargoGraph, pkg: *Package, opts: LoadOptions, dependency: bool) !void {
        const cfg = &pkg.cfg;
        configureTarget(cfg, opts);
        const info = pkg.m.package;
        if (dependency) {
            if (info.buildScriptCfgs(opts.target, opts.patch_policy)) |flags| {
                cfg.build_cfgs = flags;
                return;
            }
        }
        const scripts = opts.build_scripts orelse return;
        if (pkg.dir.len == 0 or info.name.len == 0) return;
        const path = if (info.build) |explicit| try std.fs.path.join(self.tmp, &.{ pkg.dir, explicit }) else (try implicitSource(self.tmp, self.io, pkg.dir, "build")) orelse return;
        const source = readFileAnyPath(self.tmp, self.io, path) catch |err| switch (err) {
            error.FileNotFound => if (info.build == null) return else return err,
            else => return err,
        };
        var vars: std.ArrayList(runner.Pair) = .empty;
        inline for (.{ "arch", "os", "env", "family", "vendor", "pointer_width", "endian", "abi" }) |field| {
            const key = try self.tmp.dupe(u8, "CARGO_CFG_TARGET_" ++ field);
            _ = std.ascii.upperString(key, key);
            try vars.append(self.tmp, .{ .key = key, .value = @field(cfg, "target_" ++ field) });
        }
        for (cfg.features) |feature| {
            const key = try std.fmt.allocPrint(self.tmp, "CARGO_FEATURE_{s}", .{feature});
            for (key) |*c| c.* = if (c.* == '-') '_' else std.ascii.toUpper(c.*);
            try vars.append(self.tmp, .{ .key = key, .value = "1" });
        }
        const result = try scripts.cache.run(scripts.allocator, source, .{
            .name = info.name,
            .version = info.version,
            .target = opts.target,
            .vars = vars.items,
            .files = scripts.files,
        });
        cfg.build_cfgs = result.env.cfgs.items;
        cfg.out_files = try pairs(self.tmp, &result.env.files);
        cfg.build_env = try pairs(self.tmp, &result.env.rustc_env);
    }

    fn prepareRoot(self: *CargoGraph, opts: LoadOptions) !void {
        if (self.packages.items.len != 0 and self.packages.items[0].dir.len != 0) {
            const start = self.root_dir orelse self.packages.items[0].dir;
            const origin = try self.discoverSources(start);
            if (opts.resolve_cargo_lock) try self.readLock(origin);
            // Apply explicit requests after pruning implicit defaults.
            try self.packages.items[0].configure(self.tmp, false, opts.features);
        }
    }

    fn resolve(self: *CargoGraph, ws: *Workspace, gpa: Allocator, opts: LoadOptions, root_source: ?DiskSource) !void {
        if (root_source) |source| self.packages.items[0].source = source;
        var overrides: std.AutoHashMapUnmanaged(SymId, CrateId) = .empty;
        for (opts.deps) |dep| {
            const name = try normalizeCrateName(self.tmp, dep.name);
            const sym = try ws.interner.intern(gpa, name);
            if (overrides.contains(sym)) continue;
            const id: CrateId = @intCast(self.packages.items.len);
            try overrides.put(self.tmp, sym, id);
            try self.packages.append(self.tmp, .{ .dir = "", .m = .{}, .source = .{ .name = name, .path = dep.path } });
            try ws.crate_dep_edges.append(gpa, .{ .from = 0, .to = id, .alias = sym });
        }
        // Feature requests can arrive through longer paths. Replay the affected
        // suffix until no previously visited package gains a feature.
        const explicit_edges = ws.crate_dep_edges.items.len;
        var restart: ?CrateId = 0;
        while (restart) |first| {
            restart = null;
            var i = first;
            ws.crate_dep_edges.shrinkRetainingCapacity(if (first == 0) explicit_edges else self.packages.items[first].edge_start);
            while (i < self.packages.items.len) : (i += 1) {
                // Only retain manifest slices across package appends.
                const groups = blk: {
                    const pkg = &self.packages.items[i];
                    configureTarget(&pkg.cfg, opts);
                    pkg.edge_start = if (i == 0) 0 else @intCast(ws.crate_dep_edges.items.len);
                    break :blk [_][]const manifest.Dependency{
                        pkg.m.dependencies.items,
                        if (i == 0 and opts.include_tests) pkg.m.dev_dependencies.items else &.{},
                    };
                };
                for (groups, 0..) |deps, group| {
                    const is_dev = group == 1;
                    for (deps) |raw_dep| {
                        const pkg = &self.packages.items[i];
                        var dep = raw_dep;
                        if (dep.optional and !pkg.optionalEnabled(dep.name)) continue;
                        if (opts.resolve_cargo_lock) {
                            if (dep.target) |target| {
                                if (!std.mem.eql(u8, target, opts.target) and !try macro.evalCfg(self.tmp, &pkg.cfg, target)) continue;
                            }
                        }
                        const sym = try ws.interner.intern(gpa, try normalizeCrateName(self.tmp, dep.name));
                        if (i == 0 and overrides.contains(sym)) continue;
                        const id = overrides.get(sym) orelse blk: {
                            var locked: ?*const manifest.LockPackage = null;
                            var published = false;
                            const dir = try self.depDir(pkg, &dep) orelse registry: {
                                const name = dep.package orelse dep.name;
                                if (self.patches.get(name)) |path| {
                                    const m = try self.read(path) orelse return error.MissingDependencyManifest;
                                    if (!std.mem.eql(u8, m.package.name, name)) return error.PatchPackageMismatch;
                                    break :registry try self.canonical(path);
                                }
                                if (self.lock == null) {
                                    published = true;
                                    break :registry try self.vendorDir(dep, null) orelse continue;
                                }
                                const selected = try self.lockedDep(pkg, dep) orelse {
                                    if (is_dev) continue;
                                    return error.MissingLockedPackage;
                                };
                                if (selected.source) |source| published = std.mem.startsWith(u8, source, "registry+") or std.mem.startsWith(u8, source, "sparse+");
                                if (pkg.published and dep.path != null and !published) return error.InvalidLockedPackage;
                                if (try self.vendorDir(dep, selected)) |path| break :registry path;
                                // Only registry sources may reuse packs keyed by a registry checksum.
                                locked = selected;
                                break :registry self.registryDir(opts.environ, selected) catch |err| {
                                    if (is_dev and (err == error.MissingRegistrySource or err == error.FileNotFound)) continue;
                                    return err;
                                };
                            };
                            const entry = try self.dirs.getOrPut(self.tmp, dir);
                            if (!entry.found_existing) {
                                const m = try self.read(dir) orelse return error.MissingDependencyManifest;
                                entry.value_ptr.* = @intCast(self.packages.items.len);
                                try self.packages.append(self.tmp, .{ .dir = dir, .m = m, .locked = locked, .published = published, .alias = dep.name });
                            }
                            const child = &self.packages.items[entry.value_ptr.*];
                            const before = child.enabled.items.len;
                            try child.configure(self.tmp, dep.default_features, dep.features.items);
                            try child.configureForwarded(self.tmp, dep.name, self.packages.items[i].enabled.items);
                            const child_id = entry.value_ptr.*;
                            if (child_id <= i and before != child.enabled.items.len)
                                restart = @min(restart orelse child_id, child_id);
                            break :blk child_id;
                        };
                        try ws.crate_dep_edges.append(gpa, .{ .from = i, .to = id, .alias = sym });
                    }
                }
            }
        }
        // Package indices reserve crate IDs even before any disk source is loaded.
        const loader = @import("parallel_loader.zig");
        const first_unloaded = ws.crates.len;
        const specs = try self.tmp.alloc(loader.CrateLoadSpec, self.packages.items.len - first_unloaded);
        for (self.packages.items[first_unloaded..], specs, first_unloaded..) |*pkg, *spec, idx| {
            try self.configureBuild(pkg, opts, idx != 0);
            const source = pkg.source orelse blk: {
                const root = if (pkg.m.lib_path) |path|
                    try std.fs.path.join(self.tmp, &.{ pkg.dir, path })
                else
                    (try implicitSource(self.tmp, self.io, pkg.dir, "src/lib")) orelse return error.FileNotFound;
                const name = pkg.m.lib_name orelse if (pkg.locked != null) pkg.m.package.name else pkg.alias;
                break :blk DiskSource{ .name = try normalizeCrateName(self.tmp, name), .path = root };
            };
            spec.* = .{ .crate_id = @intCast(idx), .name = source.name, .root_path = source.path, .cfg = pkg.cfg, .locked = pkg.locked };
        }
        if (specs.len != 0) try loader.loadCratesParallel(gpa, self.io, ws, opts, specs);
        for (self.packages.items, 0..) |pkg, idx| {
            const i: CrateId = @intCast(idx);
            const end = if (idx + 1 < self.packages.items.len) self.packages.items[idx + 1].edge_start else ws.crate_dep_edges.items.len;
            ws.crates.items(.dep_start)[i] = pkg.edge_start;
            ws.crates.items(.dep_len)[i] = @intCast(end - pkg.edge_start);
        }
        try ws.crate_dag_order.ensureTotalCapacity(gpa, ws.crates.len);
        const counts = try self.tmp.alloc(usize, ws.crates.len);
        @memset(counts, 0);
        const dependents = try self.tmp.alloc(std.ArrayListUnmanaged(CrateId), ws.crates.len);
        @memset(dependents, .empty);
        for (ws.crate_dep_edges.items) |edge| {
            counts[edge.from] += 1;
            try dependents[edge.to].append(self.tmp, edge.from);
        }
        for (counts, 0..) |count, id| {
            if (count == 0) try ws.crate_dag_order.append(gpa, @intCast(id));
        }
        var n: usize = 0;
        while (n < ws.crate_dag_order.items.len) : (n += 1) {
            for (dependents[ws.crate_dag_order.items[n]].items) |id| {
                counts[id] -= 1;
                if (counts[id] == 0) try ws.crate_dag_order.append(gpa, id);
            }
        }
        if (n != ws.crates.len) return error.CrateDependencyCycle;
        const initial_len = ws.files.len;
        var first: usize = 0;
        while (first < ws.files.len) {
            const end = ws.files.len;
            try self.expandImports(ws, gpa, first, opts.jobs);
            first = end;
        }
        // Preserve IDs until the append-only import frontier is exhausted.
        // Batch inputs are sorted by path, so nested members can interleave too.
        if (ws.files.len != initial_len or !std.sort.isSorted(CrateId, ws.files.items(.crate_id), {}, std.sort.asc(CrateId)))
            try self.groupFiles(ws, gpa);
    }

    fn groupFiles(self: *CargoGraph, ws: *Workspace, gpa: Allocator) !void {
        const next = try gpa.alloc(FileId, ws.crates.len);
        defer gpa.free(next);
        const remap = try gpa.alloc(FileId, ws.files.len);
        defer gpa.free(remap);
        var grouped: @TypeOf(ws.files) = .{};
        defer grouped.deinit(gpa);
        try grouped.resize(gpa, ws.files.len);
        var links: @TypeOf(ws.mod_files) = .empty;
        defer links.deinit(gpa);
        try links.ensureTotalCapacity(gpa, ws.mod_files.count());

        // All allocations succeeded. Scatter in discovery order, moving row
        // ownership without copying the underlying source, tokens or AST.
        const lengths = ws.crates.items(.file_len);
        @memset(lengths, 0);
        for (ws.files.items(.crate_id)) |owner| lengths[owner] += 1;
        var start: FileId = 0;
        for (ws.crates.items(.file_start), lengths, next) |*offset, len, *cursor| {
            offset.* = start;
            cursor.* = start;
            start += len;
        }
        for (ws.files.items(.crate_id), remap, 0..) |owner, *dest, old| {
            dest.* = next[owner];
            next[owner] += 1;
            grouped.set(dest.*, ws.files.get(old));
        }
        for (ws.crates.items(.root_file)) |*root| {
            if (root.* != NONE) root.* = remap[root.*];
        }
        for (self.batch_paths) |*id| {
            if (id.* != NONE) id.* = remap[id.*];
        }
        var it = ws.mod_files.iterator();
        while (it.next()) |entry| {
            const key = entry.key_ptr.*;
            const parent = remap[@as(FileId, @truncate(key >> 32))];
            links.putAssumeCapacity((@as(u64, parent) << 32) | (key & 0xffff_ffff), remap[entry.value_ptr.*]);
        }
        std.mem.swap(@TypeOf(ws.files), &ws.files, &grouped);
        std.mem.swap(@TypeOf(ws.mod_files), &ws.mod_files, &links);
    }

    fn expandImports(self: *CargoGraph, ws: *Workspace, gpa: Allocator, first: usize, jobs: u32) !void {
        if (ws.crate_dep_edges.items.len == 0) return;
        // Keep engine addresses stable as the temporary arena-backed maps grow.
        const Target = struct {
            source: std.ArrayListUnmanaged(u8) = .empty,
            engine: macro.MacroEngine,
        };
        var targets: std.AutoHashMapUnmanaged(CrateId, *Target) = .empty;
        defer {
            var cleanup = targets.valueIterator();
            while (cleanup.next()) |ptr| ptr.*.engine.deinit();
        }
        var imports: std.AutoHashMapUnmanaged(CrateId, std.ArrayListUnmanaged(macro.MacroImport)) = .empty;
        var files: std.ArrayListUnmanaged(usize) = .empty;
        for (ws.files.items(.crate_id)[first..], first..) |from, i| {
            const count = ws.crates.items(.dep_len)[from];
            if (count == 0) continue;
            const start = ws.crates.items(.dep_start)[from];
            const edges = ws.crate_dep_edges.items[start..][0..count];
            const lexed = &ws.files.items(.lexed)[i];
            const tags = lexed.tokens.items(.tag);
            const src = ws.files.items(.src)[i];
            var needed = false;
            var pos: usize = 3;
            while (std.mem.findScalarPos(u8, std.mem.sliceAsBytes(tags), pos, @backingInt(lexer.TokenTag.bang))) |j| {
                pos = j + 1;
                if (pos >= tags.len or tags[j - 2] != .colon_colon or
                    !tags[j - 3].isIdentLike() or !tags[j - 1].isIdentLike() or !macro.isOpenDelim(tags[j + 1])) continue;
                // Accept ::alias::name! but exclude suffixes of longer paths.
                if (j >= 5 and tags[j - 4] == .colon_colon) {
                    const prev = tags[j - 5];
                    if (prev.isIdentLike() or prev == .kw_crate or prev == .kw_self or prev == .kw_super or prev == .colon_colon) continue;
                }
                const alias = lexed.slice(src, j - 3);
                for (edges) |edge| {
                    if (!std.mem.eql(u8, ws.interner.get(edge.alias), alias)) continue;
                    const package_name = self.packages.items[edge.to].m.package.name;
                    if (macro.MacroImport.preserveCall(package_name, lexed.slice(src, j - 1))) continue;
                    needed = true;
                    const target = targets.get(edge.to) orelse blk: {
                        const fresh = try self.tmp.create(Target);
                        fresh.* = .{ .engine = macro.MacroEngine.init(gpa) };
                        try targets.put(self.tmp, edge.to, fresh);
                        break :blk fresh;
                    };
                    const entry = try imports.getOrPut(self.tmp, from);
                    if (!entry.found_existing) entry.value_ptr.* = .empty;
                    for (entry.value_ptr.items) |dep| {
                        if (dep.engine == &target.engine and std.mem.eql(u8, dep.alias, alias)) break;
                    } else try entry.value_ptr.append(self.tmp, .{
                        .alias = try self.tmp.dupe(u8, ws.interner.get(edge.alias)),
                        .package_name = package_name,
                        .engine = &target.engine,
                    });
                }
            }
            if (needed) try files.append(self.tmp, i);
        }
        if (files.items.len == 0) return;

        // Register all definitions before replacing any source files.
        for (ws.files.items(.crate_id), 0..) |id, i| {
            const target = targets.get(id) orelse continue;
            if (!ws.dep_packs.contains(id))
                try appendMacroExports(self.tmp, &target.source, ws.files.get(i), ws.include_tests);
        }
        var iter = targets.iterator();
        while (iter.next()) |entry| {
            const target = entry.value_ptr.*;
            const src = if (ws.dep_packs.getPtr(entry.key_ptr.*)) |pack|
                pack.macros
            else
                target.source.items;
            if (src.len != 0) _ = try target.engine.registerFromSource(src);
        }
        // Workers only read the frozen engines and source tables. Module
        // discovery can grow both file and symbol tables, so it follows join.
        const slots = try self.tmp.alloc(ParsedFileSlot, files.items.len);
        @memset(slots, .{});
        var tasks = ImportTasks{ .graph = self, .ws = ws, .imports = imports, .files = files.items, .slots = slots };
        const loader = @import("parallel_loader.zig");
        if (files.items.len == 1) {
            try loader.ensureShards(gpa, ws, 1);
            slots[0].row = try tasks.expand(0, ws.shards[0].allocator());
        } else {
            const lease = try pool_api.acquirePool(self.io, jobs);
            defer lease.release();
            try loader.ensureShards(gpa, ws, lease.pool.threadCount());
            lease.pool.parallelFor(files.items.len, &tasks, ImportTasks.work);
        }
        for (files.items, slots) |i, slot| {
            if (slot.failure) |err| return err;
            const row = slot.row orelse continue;
            const cfg = self.packages.items[row.crate_id].cfg;
            try commitExpanded(ws, gpa, self.tmp, i, row);
            if (self.memory_root and row.crate_id == 0) continue;
            const source: ModuleSource = if (row.path.index() < self.batch_paths.len and self.batch_paths[row.path.index()] == i)
                .{ .batch = .{ .paths = self.batch_paths, .io = self.io, .jobs = jobs } }
            else
                .{ .disk = self.io };
            try source.discover(ws, gpa, self.tmp, @intCast(i), ws.crates.items(.root_file)[row.crate_id] == i, 0, cfg);
        }
    }
};

test "late module discovery preserves sibling roots and module links" {
    const gpa = std.testing.allocator;
    var ws = try Workspace.initEmpty(gpa, false);
    defer ws.deinit(gpa);
    for ([_][]const u8{ "a", "b", "a_child", "b_child" }) |name|
        try ws.addInMemoryCrate(gpa, name, "");
    ws.crates.len = 2;
    ws.files.items(.crate_id)[2] = 0;
    ws.files.items(.crate_id)[3] = 1;
    try ws.mod_files.put(gpa, 7, 2);
    try ws.mod_files.put(gpa, (@as(u64, 1) << 32) | 8, 3);
    var paths = [_]FileId{ 0, 1, 2, 3, NONE };
    var graph = CargoGraph{ .tmp = gpa, .io = std.testing.io, .batch_paths = &paths };
    try graph.groupFiles(&ws, gpa);
    try std.testing.expectEqualSlices(CrateId, &.{ 0, 0, 1, 1 }, ws.files.items(.crate_id));
    try std.testing.expectEqualSlices(FileId, &.{ 0, 2 }, ws.crates.items(.root_file));
    try std.testing.expectEqualSlices(u32, &.{ 0, 2 }, ws.crates.items(.file_start));
    try std.testing.expectEqualSlices(u32, &.{ 2, 2 }, ws.crates.items(.file_len));
    try std.testing.expectEqualSlices(FileId, &.{ 0, 2, 1, 3, NONE }, &paths);
    try std.testing.expectEqual(@as(?FileId, 1), ws.lookupModFile(0, 7));
    try std.testing.expectEqual(@as(?FileId, 3), ws.lookupModFile(2, 8));
}

const ImportTasks = struct {
    graph: *const CargoGraph,
    ws: *Workspace,
    imports: std.AutoHashMapUnmanaged(CrateId, std.ArrayListUnmanaged(macro.MacroImport)),
    files: []const usize,
    slots: []ParsedFileSlot,

    fn work(self: *ImportTasks, job: usize, w: *pool_api.WorkerCtx) void {
        self.slots[job].row = self.expand(job, self.ws.shards[w.worker_id].allocator()) catch |err| {
            self.slots[job].failure = err;
            return;
        };
    }

    fn expand(self: *ImportTasks, job: usize, alloc: Allocator) !?SourceFileRow {
        const row = self.ws.files.get(self.files[job]);
        const deps = self.imports.get(row.crate_id).?.items;
        for (deps) |dep| {
            if (dep.engine.defs.items.len != 0) break;
        } else return null;
        const cfg = self.graph.packages.items[row.crate_id].cfg;
        const src = try macro.MacroEngine.expandLexed(alloc, row.src, &row.lexed.tokens, &cfg, .{ .imports = deps, .file_path = self.ws.interner.get(row.path) }) orelse return null;
        return try parseExpanded(alloc, row, src, cfg, self.ws.compute_content_hashes);
    }
};

pub fn parseExpanded(alloc: Allocator, row: SourceFileRow, src: []u8, cfg: macro.CfgEnv, hash: bool) !SourceFileRow {
    const lexed = try lexer.lex(alloc, src);
    const ast = try parser.parseWithCfg(alloc, src, &lexed.tokens, &cfg);
    return .{
        .path = row.path,
        .crate_id = row.crate_id,
        .src = src,
        .lexed = lexed,
        .ast = ast,
        .content_id = if (hash) cas.hashDomain("blaze.src.v1", src) else cas.zero_id,
        .owns_src = true,
        .batch_owned = true,
    };
}

pub fn commitExpanded(ws: *Workspace, gpa: Allocator, tmp: Allocator, i: usize, next: SourceFileRow) !void {
    const row = ws.files.get(i);
    const ast = next.ast;
    const lexed = next.lexed;
    const src = next.src;
    // Node indices can shift. Resolve old links by module name before replacing them.
    var children: std.StringHashMapUnmanaged(FileId) = .empty;
    const prefix = @as(u64, i) << 32;
    for (row.ast.rootItems()) |node| {
        const child = ws.lookupModFile(@intCast(i), node) orelse continue;
        const name = row.lexed.slice(row.src, row.ast.nodes.items(.main_tok)[node] + 1);
        try children.put(tmp, name, child);
        _ = ws.mod_files.remove(prefix | node);
    }
    for (ast.rootItems()) |node| {
        if (ast.nodes.items(.tag)[node] != .item_mod or ast.nodes.items(.rhs)[node] != parser.null_node) continue;
        if (ast.cfg_disabled_nodes.contains(node) or (!ws.include_tests and ast.cfg_test_nodes.contains(node))) continue;
        const name = lexed.slice(src, ast.nodes.items(.main_tok)[node] + 1);
        if (children.get(name)) |child| try ws.mod_files.put(gpa, prefix | node, child);
    }
    if (!row.batch_owned) {
        ws.files.items(.ast)[i].deinit(gpa);
        ws.files.items(.lexed)[i].deinit(gpa);
        if (row.owns_src) gpa.free(row.src);
    }
    ws.files.set(i, next);
}

pub const ModuleSource = union(enum) {
    disk: std.Io,
    batch: struct { paths: []const FileId, io: std.Io, jobs: u32 },

    fn discover(self: ModuleSource, ws: *Workspace, gpa: Allocator, tmp: Allocator, id: FileId, root: bool, depth: u32, cfg: macro.CfgEnv) !void {
        switch (self) {
            .disk => |io| try ws.loadDiskChildren(gpa, io, id, root, depth, cfg),
            .batch => |paths| try ws.linkBatchChildren(gpa, tmp, id, paths.paths),
        }
    }
};

pub fn mayExpand(row: SourceFileRow, scope: *macro.MacroEngine) bool {
    const tags = row.lexed.tokens.items(.tag);
    var pos: usize = 1;
    while (std.mem.findScalarPos(u8, std.mem.sliceAsBytes(tags), pos, @backingInt(lexer.TokenTag.bang))) |i| {
        pos = i + 1;
        if (!tags[i - 1].isIdentLike()) continue;
        if (i + 1 >= tags.len or !macro.isOpenDelim(tags[i + 1])) continue;
        if (scope.findDefIndex(row.lexed.slice(row.src, i - 1)) != null) return true;
    }
    return false;
}

pub fn expandModuleTree(ws: *Workspace, gpa: Allocator, source: ModuleSource, root: FileId, cfg: macro.CfgEnv) !void {
    var tree = ExpansionTree{ .ws = ws, .gpa = gpa, .source = source, .cfg = cfg, .scope = macro.MacroEngine.init(gpa) };
    defer tree.scope.deinit();
    tree.exports = macro.MacroEngine.init(gpa);
    defer tree.exports.deinit();
    defer if (tree.pool) |lease| lease.release();
    try tree.indexImports(root);
    try tree.visit(root, 0, null);
}

const ExpansionTree = struct {
    ws: *Workspace,
    gpa: Allocator,
    source: ModuleSource,
    cfg: macro.CfgEnv,
    scope: macro.MacroEngine,
    exports: macro.MacroEngine = undefined,
    imports: std.AutoHashMapUnmanaged(FileId, std.ArrayList(macro.MacroDef)) = .empty,
    ancestors: [129]FileId = undefined,
    pool: ?pool_api.SharedPoolLease = null,

    const Module = struct {
        parent: FileId,
        children: std.StringHashMapUnmanaged(FileId) = .empty,
        declarations: std.StringHashMapUnmanaged(parser.NodeIndex) = .empty,
    };
    const Modules = std.AutoHashMapUnmanaged(FileId, Module);

    // Textual scope is ordered. Path imports can refer to a later sibling, so
    // resolve them over the linked, cfg-filtered tree before scheduling workers.
    fn indexImports(self: *ExpansionTree, root: FileId) !void {
        const a = self.scope.arena.allocator();
        var modules: Modules = .empty;
        var files: std.ArrayList(FileId) = .empty;
        try files.append(a, root);
        try modules.put(a, root, .{ .parent = NONE });
        var i: usize = 0;
        while (i < files.items.len) : (i += 1) {
            const id = files.items[i];
            const row = self.ws.files.get(id);
            if (row.ast.cfg_disabled_nodes.contains(0)) continue;
            for (row.ast.rootItems()) |node| {
                if (row.ast.cfg_disabled_nodes.contains(node) or (!self.ws.include_tests and row.ast.cfg_test_nodes.contains(node))) continue;
                const kw = row.ast.nodes.items(.main_tok)[node];
                switch (row.ast.nodes.items(.tag)[node]) {
                    .item_mod => {
                        const child = self.ws.lookupModFile(id, node) orelse continue;
                        if (self.ws.files.items(.crate_id)[child] != row.crate_id) continue;
                        try modules.getPtr(id).?.children.put(a, row.lexed.slice(row.src, kw + 1), child);
                        if (!modules.contains(child)) {
                            try modules.put(a, child, .{ .parent = id });
                            try files.append(a, child);
                        }
                    },
                    .item_macro_rules => {
                        const name = kw + @as(u32, if (row.lexed.tokens.items(.tag)[kw] == .kw_macro_rules) 2 else 1);
                        if (name >= row.lexed.tokens.len) continue;
                        try modules.getPtr(id).?.declarations.put(a, row.lexed.slice(row.src, name), node);
                        if (hasMacroAttr(row, kw, "macro_export"))
                            try self.exports.registerDeclaration(row.src, &row.lexed.tokens, kw, row.ast.nodes.items(.rhs)[node]);
                    },
                    else => {},
                }
            }
        }
        for (files.items) |id| {
            const row = self.ws.files.get(id);
            if (row.ast.cfg_disabled_nodes.contains(0)) continue;
            for (row.ast.rootItems()) |node| {
                if (row.ast.nodes.items(.tag)[node] != .item_use) continue;
                if (row.ast.cfg_disabled_nodes.contains(node) or (!self.ws.include_tests and row.ast.cfg_test_nodes.contains(node))) continue;
                const start = row.ast.nodes.items(.lhs)[node];
                const end = row.ast.nodes.items(.rhs)[node];
                if (start + 1 >= end) continue;
                const tags = row.lexed.tokens.items(.tag);
                const base = if (tags[start] == .kw_super or tags[start] == .kw_self) id else root;
                try self.bindUse(&modules, id, base, start, end, 0);
            }
        }
    }

    fn bindUse(self: *ExpansionTree, modules: *const Modules, id: FileId, base: FileId, start: u32, end: u32, depth: u32) !void {
        if (depth >= self.ancestors.len) return error.ModuleDepthExceeded;
        const row = self.ws.files.get(id);
        const tags = row.lexed.tokens.items(.tag);
        var owner = base;
        var i = start;
        while (i < end) : (i += 1) {
            if (tags[i] == .l_brace) {
                var level: usize = 0;
                var first = i + 1;
                for (first..end) |j| {
                    if (level == 0 and (tags[j] == .comma or tags[j] == .r_brace)) {
                        try self.bindUse(modules, id, owner, first, @intCast(j), depth + 1);
                        if (tags[j] == .r_brace) break;
                        first = @intCast(j + 1);
                    } else if (tags[j] == .l_brace) level += 1 else if (tags[j] == .r_brace) level -= 1;
                }
                return;
            }
            const module = modules.getPtr(owner) orelse return;
            const name = row.lexed.slice(row.src, i);
            if (i + 1 < end and tags[i + 1] == .colon_colon) {
                owner = switch (tags[i]) {
                    .kw_crate, .kw_self => owner,
                    .kw_super => module.parent,
                    else => module.children.get(name) orelse return,
                };
                i += 1;
                continue;
            }
            const alias = if (i + 2 < end and tags[i + 1] == .kw_as) row.lexed.slice(row.src, i + 2) else name;
            var def = if (module.parent == NONE and self.exports.findDefIndex(name) != null)
                self.exports.defs.items[self.exports.findDefIndex(name).?]
            else blk: {
                const node = module.declarations.get(name) orelse return;
                if (owner == id and std.mem.eql(u8, alias, name)) return;
                const decl = self.ws.files.get(owner);
                const mark = self.scope.defs.items.len;
                try self.scope.registerDeclaration(decl.src, &decl.lexed.tokens, decl.ast.nodes.items(.main_tok)[node], decl.ast.nodes.items(.rhs)[node]);
                if (self.scope.defs.items.len == mark) return;
                break :blk self.scope.defs.pop().?;
            };
            def.name = alias;
            const a = self.scope.arena.allocator();
            const entry = try self.imports.getOrPut(a, id);
            if (!entry.found_existing) entry.value_ptr.* = .empty;
            try entry.value_ptr.append(a, def);
            return;
        }
    }

    fn needsExpansion(self: *ExpansionTree, id: FileId) bool {
        return self.imports.contains(id) or mayExpand(self.ws.files.get(id), &self.exports) or mayExpand(self.ws.files.get(id), &self.scope);
    }

    const Child = struct {
        id: FileId,
        input: []const u8,
        result: ParsedFileSlot = .{},
    };
    const Tasks = struct {
        tree: *ExpansionTree,
        children: []*Child,
        fn work(self: *Tasks, i: usize, w: *pool_api.WorkerCtx) void {
            const child = self.children[i];
            child.result.row = self.tree.expand(child.id, w.worker_id) catch |err| {
                child.result.failure = err;
                return;
            };
        }
    };

    fn expand(self: *ExpansionTree, id: FileId, worker: usize) !?SourceFileRow {
        const row = self.ws.files.get(id);
        // Disk jobs use the loader's thread-safe ArenaAllocator over smp_allocator.
        const alloc = switch (self.source) {
            .disk => self.gpa,
            .batch => self.ws.shards[worker].allocator(),
        };
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        const inherited = if (self.imports.get(id)) |defs| try std.mem.concat(scratch.allocator(), macro.MacroDef, &.{ self.scope.defs.items, defs.items }) else self.scope.defs.items;
        const a = scratch.allocator();
        // The qualified expansion pass resolves identifiers through imports and
        // treats kw_crate as the engine's local scope. Present our crate as an
        // import on a temporary token view, keeping source locations intact.
        var qualified: ?[]u8 = null;
        if (self.exports.defs.items.len != 0 and mayExpand(row, &self.exports)) {
            var tokens = try row.lexed.tokens.clone(a);
            const tags = tokens.items(.tag);
            for (tags, 0..) |tag, i| {
                if (tag == .kw_crate and i + 3 < tags.len and tags[i + 1] == .colon_colon and tags[i + 3] == .bang) tags[i] = .ident;
            }
            qualified = try macro.MacroEngine.expandLexed(a, row.src, &tokens, &self.cfg, .{ .imports = &.{.{ .alias = "crate", .package_name = "crate", .engine = &self.exports }} });
        }
        const text = qualified orelse row.src;
        const lexed = if (qualified != null) try lexer.lex(a, text) else row.lexed;
        const src = try macro.MacroEngine.expandLexed(a, text, &lexed.tokens, &self.cfg, .{ .inherited = inherited, .file_path = self.ws.interner.get(row.path) }) orelse qualified orelse return null;
        return try parseExpanded(alloc, row, try alloc.dupe(u8, src), self.cfg, self.ws.compute_content_hashes);
    }

    // Plan across module boundaries while the visible prefix is unchanged.
    // Declaration and macro_use barriers are resolved only by the ordered walk.
    const Plan = std.array_hash_map.Auto(FileId, Child);
    fn collect(self: *ExpansionTree, plan: *Plan, tmp: Allocator, row_id: FileId, nodes: []const parser.NodeIndex, depth: u32) Allocator.Error!void {
        if (depth >= self.ancestors.len) return;
        const row = self.ws.files.get(row_id);
        for (nodes) |node| {
            if (row.ast.cfg_disabled_nodes.contains(node) or (!self.ws.include_tests and row.ast.cfg_test_nodes.contains(node))) continue;
            if (row.ast.nodes.items(.tag)[node] == .item_macro_rules) break;
            if (row.ast.nodes.items(.tag)[node] != .item_mod) continue;
            const id = self.ws.lookupModFile(row_id, node) orelse continue;
            const child = self.ws.files.get(id);
            if (child.crate_id != row.crate_id) continue;
            const entry = try plan.getOrPut(tmp, id);
            if (!entry.found_existing) {
                entry.value_ptr.* = .{ .id = id, .input = child.src };
                try self.collect(plan, tmp, id, child.ast.rootItems(), depth + 1);
            }
            if (hasMacroAttr(row, row.ast.nodes.items(.main_tok)[node], "macro_use")) break;
        }
    }

    fn run(self: *ExpansionTree, plan: *Plan, tmp: Allocator) !void {
        var jobs: std.ArrayListUnmanaged(*Child) = .empty;
        for (plan.values()) |*child| {
            if (self.needsExpansion(child.id)) try jobs.append(tmp, child);
        }
        if (jobs.items.len == 0) return;
        // Small disk waves already overlap other crates in the loader.
        // Run them on the caller to avoid starting a nested pool.
        var bytes: usize = 0;
        for (jobs.items) |child| bytes += child.input.len;
        if (jobs.items.len == 1 or (self.source == .disk and bytes < 32 * 1024)) {
            for (jobs.items) |child| {
                child.result.row = self.expand(child.id, 0) catch |err| {
                    child.result.failure = err;
                    continue;
                };
            }
            return;
        }
        // Disk expansion runs inside the loader pool. Reacquiring its shared
        // lease would deadlock. Bound the nested pool by available file work.
        if (self.pool == null) self.pool = switch (self.source) {
            .disk => |io| try pool_api.acquirePool(io, @intCast(@min(18, jobs.items.len))),
            .batch => |b| try pool_api.acquirePool(b.io, b.jobs),
        };
        // Publish by FileId in visit, independent of dispatch order.
        std.mem.sortUnstable(*Child, jobs.items, {}, struct {
            fn larger(_: void, l: *Child, r: *Child) bool {
                return l.input.len > r.input.len;
            }
        }.larger);
        var tasks = Tasks{ .tree = self, .children = jobs.items };
        self.pool.?.pool.parallelForSteal(jobs.items.len, &tasks, Tasks.work);
    }

    fn visit(self: *ExpansionTree, id: FileId, depth: u32, inherited: ?*Plan) anyerror!void {
        if (depth >= self.ancestors.len) return error.ModuleDepthExceeded;
        if (std.mem.indexOfScalar(FileId, self.ancestors[0..depth], id) != null) return error.ModuleCycle;
        self.ancestors[depth] = id;
        var arena = std.heap.ArenaAllocator.init(self.gpa);
        defer arena.deinit();
        const tmp = arena.allocator();
        var plan = inherited;
        if (self.exports.defs.items.len != 0 or self.scope.defs.items.len != 0 or self.imports.contains(id)) {
            const slot = if (plan) |p| p.getPtr(id) else null;
            // Generated modules and aliases can change the input after planning.
            const next = if (slot != null and slot.?.input.ptr == self.ws.files.items(.src)[id].ptr) blk: {
                if (slot.?.result.failure) |err| return err;
                break :blk slot.?.result.row;
            } else if (self.needsExpansion(id)) try self.expand(id, 0) else null;
            if (next) |expanded| {
                try commitExpanded(self.ws, self.gpa, tmp, id, expanded);
                try self.source.discover(self.ws, self.gpa, tmp, id, false, depth, self.cfg);
            }
        }
        const row = self.ws.files.get(id);
        const nodes = row.ast.rootItems();
        var local: Plan = .empty;
        for (nodes, 0..) |node, i| {
            const tag = row.ast.nodes.items(.tag)[node];
            if (tag != .item_mod and tag != .item_macro_rules) continue;
            if (row.ast.cfg_disabled_nodes.contains(node) or (!self.ws.include_tests and row.ast.cfg_test_nodes.contains(node))) continue;
            const kw = row.ast.nodes.items(.main_tok)[node];
            if (tag == .item_macro_rules) {
                try self.scope.registerDeclaration(row.src, &row.lexed.tokens, kw, row.ast.nodes.items(.rhs)[node]);
                plan = null;
            } else if (self.ws.lookupModFile(id, node)) |child| {
                if (self.ws.files.items(.crate_id)[child] != row.crate_id) continue;
                const mark = self.scope.defs.items.len;
                if (plan == null and mark != 0) {
                    local.clearRetainingCapacity();
                    try self.collect(&local, tmp, id, nodes[i..], depth + 1);
                    try self.run(&local, tmp);
                    plan = &local;
                }
                try self.visit(child, depth + 1, plan);
                if (hasMacroAttr(row, kw, "macro_use")) plan = null else self.scope.defs.shrinkRetainingCapacity(mark);
            }
        }
    }
};

const ParsedFileSlot = struct {
    compile_error: bool = false,
    row: ?SourceFileRow = null,
    failure: ?anyerror = null,
};
const limit = 32 * 1024 * 1024;

pub fn sourceStamp(stat: std.Io.File.Stat) cas.ContentId {
    return stampFields(stat.inode, stat.size, stat.mtime.nanoseconds, stat.ctime.nanoseconds);
}

fn stampFields(inode: std.Io.File.INode, size: u64, mtime: i128, ctime: i128) cas.ContentId {
    return cas.hashDomain("bzdh.stat.v1", &(std.mem.toBytes(inode) ++ std.mem.toBytes(size) ++ std.mem.toBytes(mtime) ++ std.mem.toBytes(ctime)));
}

pub fn externalInput(raw: []const u8, cfg: macro.CfgEnv) bool {
    return macro.MacroEngine.expansion(raw) == .include or std.mem.find(u8, raw, "macro_use") != null or cfg.is_test;
}

pub fn readSource(dir: std.Io.Dir, io: std.Io, alloc: Allocator, path: []const u8) ![]u8 {
    return readStamped(dir, io, alloc, path, null);
}
pub fn readStamped(dir: std.Io.Dir, io: std.Io, alloc: Allocator, path: []const u8, stamp: ?*cas.ContentId) ![]u8 {
    const file = try dir.openFile(io, path, .{});
    defer file.close(io);
    const stat = try file.stat(io);
    if (stamp) |out| out.* = sourceStamp(stat);
    const size = stat.size;
    var full_buf: ?[]u8 = null;
    if (size < limit) {
        os_fast.adviseRead(file, size);
        // A single contiguous read covers the data and the growth probe.
        const buf = try alloc.alloc(u8, @intCast(size + 1));
        errdefer alloc.free(buf);
        const n = try file.readPositionalAll(io, buf, 0);
        if (n == size) full_buf = buf else alloc.free(buf);
    }
    // Short reads and concurrent edits require a bounded streaming read.
    const raw = if (full_buf) |buf| buf[0 .. buf.len - 1] else try dir.readFileAlloc(io, path, alloc, .limited(limit));
    if (std.mem.endsWith(u8, path, ".bl")) {
        errdefer alloc.free(full_buf orelse raw);
        if (try lang.expandBlazeSource(alloc, path, raw)) |expanded| {
            alloc.free(full_buf orelse raw);
            return expanded;
        }
        if (full_buf) |buf| return alloc.realloc(buf, raw.len);
    }
    return raw;
}

fn excluded(root: *const manifest.Manifest, path: []const u8) bool {
    entries: for (root.workspace_exclude.items) |entry| {
        var parts = std.mem.tokenizeAny(u8, path, "/\\");
        var excluded_parts = std.mem.tokenizeAny(u8, entry, "/\\");
        while (excluded_parts.next()) |expected| {
            if (std.mem.eql(u8, expected, ".")) continue;
            var actual = parts.next() orelse continue :entries;
            while (std.mem.eql(u8, actual, ".")) actual = parts.next() orelse continue :entries;
            if (!std.mem.eql(u8, actual, expected)) continue :entries;
        }
        if (entry.len != 0) return true;
    }
    return false;
}

test "workspace exclusions respect directory boundaries" {
    const gpa = std.testing.allocator;
    var root = try manifest.parse(gpa, "[workspace]\nexclude = ['./crates/a/']");
    defer root.deinit(gpa);
    try std.testing.expect(excluded(&root, "crates/a"));
    try std.testing.expect(excluded(&root, "crates/a/src"));
    try std.testing.expect(!excluded(&root, "crates/ab"));
}

const Batch = struct {
    dir: std.Io.Dir,
    io: std.Io,
    base_dir: []const u8,
    members: []const Workspace.MemberMeta,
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
    const Snapshot = struct {
        ids: std.ArrayList(u32) = .empty,
        slot: cas.ContentId = undefined,
        digests: []cas.ContentId = &.{},
        heap: ?registry.Heap = null,
        pending: ?registry.Pending = null,
        hit: bool = false,
        failure: ?anyerror = null,
    };
    fn hit(self: *Batch, id: u32) bool {
        return self.scope != null and self.snapshots[id].hit;
    }

    fn persist(self: *Batch, i: usize, _: *pool_api.WorkerCtx) void {
        const snap = &self.snapshots[i];
        if (snap.hit or snap.ids.items.len == 0) return;
        for (snap.ids.items) |id| if (self.results[id].compile_error) return;
        for (snap.ids.items, snap.digests) |id, *digest| digest.* = self.files[id].digest;
        self.scope.?.writeSnapshot(std.heap.smp_allocator, snap.slot, self.ws, @intCast(i), snap.ids.items, snap.digests) catch |err| switch (err) {
            error.AccessDenied, error.ReadOnlyFileSystem, error.PermissionDenied => {},
            else => snap.failure = err,
        };
    }

    const Block = struct {
        pending: registry.Pending,
        index: usize,
        fn verify(blocks: []Block, i: usize, _: *pool_api.WorkerCtx) void {
            blocks[i].pending.hashBlock(blocks[i].index);
        }
    };

    // Only re-render files that may observe inputs outside the directory.
    // A changed stamp on an ordinary file leaves its old digest unmatched.
    fn fingerprint(self: *Batch, i: usize, w: *pool_api.WorkerCtx) void {
        const file = &self.files[i];
        const expected = file.expected orelse return;
        if (cas.idEql(expected, file.digest)) return;
        self.results[i].row = self.parseFile(self.shards[w.worker_id].allocator(), i) catch |err| {
            self.results[i].failure = err;
            return;
        };
    }

    fn restore(self: *Batch, tmp: Allocator, pool: *pool_api.WorkPool, gpa: Allocator, opts: LoadOptions) !void {
        const scope = self.scope.?;
        self.snapshots = try tmp.alloc(Snapshot, self.members.len);
        @memset(self.snapshots, .{});
        defer for (self.snapshots) |snap| {
            if (snap.pending) |pending| pending.deinit();
        };

        for (self.files, 0..) |file, i| {
            const id = matchOwningCrate(file.path, self.members);
            try self.snapshots[id].ids.append(tmp, @intCast(i));
        }
        var blocks: std.ArrayList(Block) = .empty;
        for (self.snapshots, self.members) |*snap, member| {
            if (snap.ids.items.len == 0) continue;
            snap.slot = opts.snapshotSlot("batch.stat.v1", self.base_dir, member.prefix, member.cfg);
            snap.digests = try tmp.alloc(cas.ContentId, snap.ids.items.len);
            const pending = scope.mapPending(tmp, snap.slot) catch |err| switch (err) {
                error.FileNotFound, error.Corrupt, error.AccessDenied => continue,
                else => return err,
            };
            os_fast.adviseMapping(pending.mapping);
            snap.pending = pending;
            for (0..pending.leaves.len) |i| try blocks.append(tmp, .{ .pending = pending, .index = i });
        }
        pool.parallelForSteal(blocks.items.len, blocks.items, Block.verify);
        for (self.snapshots, self.members) |*snap, member| {
            const pending = snap.pending orelse continue;
            const heap = pending.finish(self.shards[0].allocator(), member.crate_id, member.cfg, false) catch |err| switch (err) {
                error.Corrupt => continue,
                else => return err,
            };
            if (heap.files.len != snap.ids.items.len) continue;
            snap.heap = heap;
            for (heap.files, snap.ids.items) |file, id| self.files[id].expected = file.digest;
        }
        pool.parallelForSteal(self.files.len, self, fingerprint);
        for (self.snapshots) |*snap| {
            const heap = snap.heap orelse continue;
            for (heap.files, snap.ids.items) |file, id| {
                if (self.results[id].failure) |err| return err;
                if (!cas.idEql(file.digest, self.files[id].digest) or !std.mem.eql(u8, file.path, self.files[id].path)) break;
            } else {
                if (self.compute_content_hashes) heap.restoreContentIds();
                try self.ws.dep_heaps.append(gpa, heap);
                snap.pending = null;
                snap.hit = true;
                for (heap.files, snap.ids.items) |file, id| self.results[id].row = file.row;
            }
        }
    }

    const Input = struct { path: []u8, data: []u8 = &.{}, digest: cas.ContentId = undefined, expected: ?cas.ContentId = null, size: usize = 0, expand: macro.MacroEngine.Expansion = .none };
    const Entry = struct { path: []u8, directory: bool, stamp: ?struct { size: u64, digest: cas.ContentId } = null };
    const Task = struct {
        entry: Entry,
        children: std.ArrayListUnmanaged(Entry) = .empty,
        inputs: std.ArrayListUnmanaged(Input) = .empty,
        failure: ?anyerror = null,
    };
    fn parseFile(self: *Batch, alloc: Allocator, idx: usize) !SourceFileRow {
        const path = self.files[idx].path;
        const input = &self.files[idx];
        if (self.scope != null) {
            input.data = try readStamped(self.dir, self.io, alloc, path, &input.digest);
            input.expand = macro.MacroEngine.expansion(input.data);
        }
        var data = input.data;
        // Discovery and parsing can use different shards. Both live until workspace teardown.
        const crate_id = matchOwningCrate(path, self.members);
        const cfg_env = self.members[crate_id].cfg;
        var lexed = try lexer.lex(alloc, data);
        errdefer lexed.deinit(alloc);
        if (self.files[idx].expand != .none) {
            const rel = std.fs.path.dirname(path) orelse "";
            const base = if (rel.len == 0) self.base_dir else try std.fs.path.join(alloc, &.{ self.base_dir, rel });
            defer if (rel.len != 0) alloc.free(base);
            if (macro.MacroEngine.expandLexed(alloc, data, &lexed.tokens, &cfg_env, .{ .io = self.io, .base_dir = base, .file_path = path }) catch |err| switch (err) {
                error.CompileError => blk: {
                    self.results[idx].compile_error = true;
                    break :blk null;
                },
                else => return err,
            }) |expanded| {
                const replacement = try lexer.lex(alloc, expanded);
                lexed.deinit(alloc);
                lexed = replacement;
                data = expanded;
            }
        }
        if (self.scope != null and externalInput(input.data, cfg_env)) input.digest = cas.hashRaw(&(input.digest ++ cas.hashRaw(data)));
        const ast = try parser.parseWithCfg(alloc, data, &lexed.tokens, &cfg_env);
        return .{ .path = .empty, .crate_id = crate_id, .src = data, .lexed = lexed, .ast = ast, .content_id = if (self.compute_content_hashes) cas.hashDomain("blaze.src.v1", data) else cas.zero_id, .owns_src = true, .batch_owned = true };
    }

    fn manifests(self: *Batch) !void {
        const graph = self.graph;
        const base = self.base_dir;
        const tmp = graph.tmp;
        const root = self.root;
        if (root.package.name.len > 0 or root.workspace_members.items.len == 0) try graph.register(base, root);
        for (root.workspace_members.items) |rel| {
            if (excluded(&root, rel)) continue;
            const sub = try graph.canonical(try std.fs.path.join(tmp, &.{ base, rel }));
            if (graph.dirs.contains(sub)) continue;
            try graph.register(sub, try graph.read(sub) orelse return error.MissingMemberManifest);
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
    fn collect(self: *Batch, tmp: Allocator, pool: *pool_api.WorkPool) !void {
        self.root = try self.graph.read(self.base_dir) orelse .{};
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
    fn parseAll(self: *Batch, tmp: Allocator, pool: *pool_api.WorkPool, gpa: Allocator, ws: *Workspace, opts: LoadOptions) !void {
        const n = self.files.len;
        self.results = try tmp.alloc(ParsedFileSlot, n);
        @memset(self.results, .{});
        var parse = Parse{ .batch = self, .order = try tmp.alloc(usize, n) };
        self.ws = ws;
        if (self.scope != null) try self.restore(tmp, pool, gpa, opts);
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

test "single source root with modules and dependency loads identically across job counts" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = "mod a; mod b; fn main() { a::run(); b::run(); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "a.rs", .data = "pub fn run() { dep::call(); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "b.rs", .data = "pub fn run() { let _ = stringify!(b); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep.rs", .data = "pub fn call() {}" });
    const root = try tmp.dir.realPathFileAlloc(io, "main.rs", gpa);
    defer gpa.free(root);
    const dep = try tmp.dir.realPathFileAlloc(io, "dep.rs", gpa);
    defer gpa.free(dep);
    const deps = [_]DepSpec{.{ .name = "dep", .path = dep }};
    var serial = try Workspace.loadFromPathWithOptions(gpa, io, root, .{ .jobs = 1, .deps = &deps });
    defer serial.deinit(gpa);
    var parallel = try Workspace.loadFromPathWithOptions(gpa, io, root, .{ .jobs = 0, .deps = &deps });
    defer parallel.deinit(gpa);

    try std.testing.expectEqual(4, serial.files.len);
    try std.testing.expectEqual(serial.files.len, parallel.files.len);
    for (0..serial.files.len) |i| {
        const want = serial.files.get(i);
        const got = parallel.files.get(i);
        try std.testing.expectEqual(want.crate_id, got.crate_id);
        try std.testing.expectEqualStrings(serial.interner.get(want.path), parallel.interner.get(got.path));
        try std.testing.expectEqualStrings(want.src, got.src);
        try std.testing.expectEqual(want.ast.summary.item_count, got.ast.summary.item_count);
        try std.testing.expectEqual(want.ast.summary.fn_count, got.ast.summary.fn_count);
        try std.testing.expectEqual(want.content_id, got.content_id);
    }
}

test "workspace preserves front spans and counters" {
    const a = std.testing.allocator;
    for ([_][]const u8{
        "",                                      "/// docs\nfn f() { x! ( 42 ); } // end", "a/**doc*/b /* outer /*inner*/ */",
        "r##\"a b\"## b\"a b\" \"a b\"foo",      "1f32 0b2 'abc' 'a",                      "#! /bin/sh\nfn main(){}",
        "x \xff",                                "r##\"a b\"## b\"hello\" cr#\"raw\"#",    "//! docs\n/// doc\nmacro_rules! foo { ($x:expr) => { $x / 2 } }",
        "fn f<'a>(x: &'a str) -> &'a str { x }", "let a = \"//\"; // trailing",            "0b2",
        "1f32",                                  "'abc'",                                  "/* unclosed",
        "r#\"unclosed",
        "é λ",
    }) |src| {
        var want = try lexer.lex(a, src);
        defer want.deinit(a);
        var ws = try Workspace.loadFromSource(a, "test", src);
        defer ws.deinit(a);
        const got = ws.files.items(.lexed)[0];
        try std.testing.expectEqual(want.invalid_count, got.invalid_count);
        try std.testing.expectEqual(want.doc_comment_count, got.doc_comment_count);
        try std.testing.expectEqual(want.tokens.len, got.tokens.len);
        for (0..got.tokens.len) |i| try std.testing.expectEqual(want.tokens.get(i), got.tokens.get(i));
    }
}

const dep_store = @import("../store/item_store.zig");

pub fn appendMacroExports(tmp: Allocator, out: *std.ArrayListUnmanaged(u8), row: SourceFileRow, tests: bool) !void {
    if (row.ast.summary.macro_def_count == 0) return;
    const starts = row.lexed.tokens.items(.start);
    for (row.ast.nodes.items(.tag), 0..) |kind, index| {
        if (kind != .item_macro_rules) continue;
        const node: parser.NodeIndex = @intCast(index);
        if (row.ast.cfg_disabled_nodes.contains(node) or (!tests and row.ast.cfg_test_nodes.contains(node))) continue;
        const kw = row.ast.nodes.items(.main_tok)[node];
        if (hasMacroAttr(row, kw, "macro_export")) {
            const end = row.ast.nodes.items(.rhs)[node];
            try out.appendSlice(tmp, row.src[starts[kw]..starts[end]]);
            try out.append(tmp, '\n');
        }
    }
}

fn hasMacroAttr(row: SourceFileRow, kw: u32, name: []const u8) bool {
    const tags = row.lexed.tokens.items(.tag);
    var pos = kw;
    while (pos > 0 and tags[pos - 1] == .r_bracket) {
        var depth: usize = 1;
        pos -= 1;
        while (pos > 0 and depth != 0) {
            pos -= 1;
            if (tags[pos] == .l_bracket) depth -= 1;
            if (tags[pos] == .r_bracket) depth += 1;
        }
        if (pos == 0 or tags[pos - 1] != .pound) break;
        if (std.mem.eql(u8, row.lexed.slice(row.src, pos + 1), name)) return true;
        pos -= 1;
    }
    return false;
}

pub fn depPackKey(pkg: *const manifest.LockPackage, checksum: []const u8, cfg: macro.CfgEnv, is_test: bool) cas.ContentId {
    var hash = std.crypto.hash.Blake3.init(.{});
    hash.update("blaze.dep.interface.v8");
    hash.update(&cas.hashRaw(pkg.name));
    hash.update(&cas.hashRaw(pkg.version));
    hash.update(&cas.hashRaw(checksum));
    hash.update(&.{@intFromBool(is_test)});
    // Conditional module selection can change the entire exported interface.
    inline for (@typeInfo(macro.CfgEnv).@"struct".field_names) |field| {
        const value = @field(cfg, field);
        switch (@TypeOf(value)) {
            bool => hash.update(&.{@intFromBool(value)}),
            []const u8 => hash.update(&cas.hashRaw(value)),
            ?[]const u8 => {
                hash.update(&.{@intFromBool(value != null)});
                if (value) |v| hash.update(&cas.hashRaw(v));
            },
            []const []const u8 => {
                hash.update(&std.mem.toBytes(std.mem.nativeToLittle(u64, value.len)));
                for (value) |feature| hash.update(&cas.hashRaw(feature));
            },
            else => @compileError("unhandled CfgEnv field"),
        }
    }
    var out: cas.ContentId = undefined;
    hash.final(&out);
    return out;
}

pub fn appendDepExports(tmp: Allocator, entries: *std.ArrayListUnmanaged(dep_store.ExportEntry), names: *std.StringHashMapUnmanaged(void), ws: *const Workspace, file: usize, ordinal: usize) !void {
    const ast = &ws.files.items(.ast)[file];
    const lexed = &ws.files.items(.lexed)[file];
    const src = ws.files.items(.src)[file];
    const tags = lexed.tokens.items(.tag);
    const starts = lexed.tokens.items(.start);
    const lens = lexed.tokens.items(.len);
    const kws = ast.nodes.items(.main_tok);
    const roots = ast.rootItems();
    for (roots, 0..) |node, index| {
        if (ast.cfg_disabled_nodes.contains(node) or (!ws.include_tests and ast.cfg_test_nodes.contains(node))) continue;
        const kind = ast.nodes.items(.tag)[node];
        switch (kind) {
            .item_fn, .item_mod, .item_struct, .item_enum, .item_union, .item_trait, .item_const, .item_static, .item_type_alias => {},
            else => continue,
        }
        const kw: usize = kws[node];
        var first = kw;
        while (first > 0) switch (tags[first - 1]) {
            .kw_const, .kw_async, .kw_unsafe, .kw_auto, .kw_default, .kw_extern, .str_lit, .raw_str_lit => first -= 1,
            else => break,
        };
        if (first == 0 or tags[first - 1] != .kw_pub) continue;
        var id = kw + 1;
        if (kind == .item_static and id < tags.len and tags[id] == .kw_mut) id += 1;
        if (id >= tags.len or !tags[id].isIdentLike()) continue;
        var end: usize = if (index + 1 < roots.len) kws[roots[index + 1]] else tags.len;
        while (end > id and tags[end - 1] != .semi and tags[end - 1] != .r_brace) end -= 1;
        if (end <= id) continue;
        const name = lexed.slice(src, id);
        // Pack keys share one namespace. Preserve homonyms across modules.
        const key = if ((try names.getOrPut(tmp, name)).found_existing)
            try std.fmt.allocPrint(tmp, "{d}:{d}::{s}", .{ ordinal, kw, name })
        else
            name;
        const decl = src[starts[first - 1] .. starts[end - 1] + lens[end - 1]];
        const signature = switch (kind) {
            .item_fn, .item_mod => decl[0 .. std.mem.findScalar(u8, decl, '{') orelse decl.len],
            .item_const, .item_static => sig: {
                for (id + 1..end) |tok| {
                    if (tags[tok] == .eq) break :sig src[starts[first - 1]..starts[tok]];
                }
                break :sig decl;
            },
            else => decl,
        };
        try entries.append(tmp, .{ .item_name = key, .sig_hash = cas.hashRaw(decl), .export_slice = signature });
    }
}

test "manifest library root controls reachability of nested test modules" {
    const io = std.testing.io;
    const a = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = tmp.dir;
    try dir.createDirPath(io, "bl");
    try dir.createDirPath(io, "src/block");
    try dir.writeFile(io, .{ .sub_path = "bl/lib.bl", .data = "pub fn other() {}" });
    try dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = "mod block;" });
    try dir.writeFile(io, .{ .sub_path = "src/block.rs", .data = "#[cfg(test)] mod storage_tests;" });
    try dir.writeFile(io, .{ .sub_path = "src/block/storage_tests.rs", .data = "#[test] fn storage() {}" });
    const root = try dir.realPathFileAlloc(io, ".", a);
    defer a.free(root);
    inline for (.{ "", "path = \"bl/lib.bl\"" }) |override| {
        try dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n[lib]\nname = \"demo\"\n" ++ override });
        var ws = try Workspace.loadFromPathWithOptions(a, io, root, .{ .include_tests = true });
        defer ws.deinit(a);
        const lib = ws.crates.items(.root_file)[0];
        try std.testing.expectEqualStrings(if (override.len == 0) "src/lib.rs" else "bl/lib.bl", ws.interner.get(ws.files.items(.path)[lib]));
        var count: usize = 0;
        for (ws.files.items(.path), ws.files.items(.ast)) |path, ast| {
            if (!std.mem.startsWith(u8, ws.interner.get(path), "src/block")) continue;
            try std.testing.expectEqual(override.len != 0, ast.cfg_disabled_nodes.contains(0));
            count += 1;
        }
        try std.testing.expectEqual(2, count);
    }
}

test "BZDH workspace and module snapshots invalidate on a same-size syntax edit" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const a = t.allocator;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    defer a.free(root);
    const home = try std.fmt.allocPrintSentinel(a, "HOME={s}", .{root}, 0);
    defer a.free(home);
    const vars = [_:null]?[*:0]const u8{ home.ptr, "BLAZE_NO_DEP_HEAP=0" };
    const opts = LoadOptions{ .heap_policy = .all, .jobs = 3, .environ = .{ .block = .{ .slice = &vars } } };
    try tmp.dir.writeFile(t.io, .{ .sub_path = "lib.rs", .data = "mod child;" });
    const path = try tmp.dir.realPathFileAlloc(t.io, "lib.rs", a);
    defer a.free(path);
    for ([_][]const u8{ root, path }) |input| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "child.rs", .data = "pub fn good() {}" });
        for (0..4) |i| {
            if (i == 2) try tmp.dir.writeFile(t.io, .{ .sub_path = "child.rs", .data = "pub fn good() {(" });
            var ws = try Workspace.loadFromPathWithOptions(a, t.io, input, opts);
            defer ws.deinit(a);
            try t.expectEqual(i % 2, ws.dep_heaps.items.len);
            try t.expectEqual(i >= 2, ws.totalParseErrors() != 0);
        }
    }
}

test "workspace resolves .bl modules and later sibling macro imports without leaking aliases" {
    const a = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = tmp.dir;
    try dir.createDirPath(io, "src/helpers");
    try dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n" });
    try dir.writeFile(io, .{ .sub_path = "src/main.bl", .data = "mod consumer; mod unrelated; mod helpers; fn main() {}" });
    try dir.writeFile(io, .{ .sub_path = "src/consumer.rs", .data = "use crate::helpers::macros::{make as local}; local!(); crate::shared!();" });
    try dir.writeFile(io, .{ .sub_path = "src/unrelated.bl", .data = "local!();" });
    try dir.writeFile(io, .{ .sub_path = "src/helpers/mod.bl", .data = "#[path = \"defs.bl\"] mod macros;" });
    try dir.writeFile(io, .{ .sub_path = "src/helpers/defs.bl", .data = "macro_rules! make { () => { fn imported() {} } } pub(crate) use make; #[macro_export] macro_rules! shared { () => { fn exported() {} } }" });
    for ([_][]const u8{ ".", "src/main.bl" }) |target| {
        const path = try dir.realPathFileAlloc(io, target, a);
        defer a.free(path);
        var ws = try Workspace.loadFromPathWithOptions(a, io, path, .{ .jobs = 2 });
        defer ws.deinit(a);
        try std.testing.expectEqual(5, ws.files.len);
        for (ws.files.items(.path), ws.files.items(.src)) |sym, src| {
            const name = std.fs.path.basename(ws.interner.get(sym));
            if (std.mem.eql(u8, name, "consumer.rs")) {
                try std.testing.expect(std.mem.find(u8, src, "imported") != null);
                try std.testing.expect(std.mem.find(u8, src, "exported") != null);
            }
            if (std.mem.eql(u8, name, "unrelated.bl")) try std.testing.expectEqualStrings("local!();", src);
        }
    }
}

test "vendored defaults keep local and locked branches but prune absent forwarded dependencies" {
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(io, ".cargo");
    try tmp.dir.createDirPath(io, "vendor/root");
    try tmp.dir.createDirPath(io, "vendor/helper");
    try tmp.dir.writeFile(io, .{ .sub_path = ".cargo/config.toml", .data =
        \\[source.crates-io]
        \\replace-with = "local"
        \\[source.local]
        \\directory = "vendor"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data =
        \\[[package]]
        \\name = "root"
        \\version = "1.0.0"
        \\[[package]]
        \\name = "helper"
        \\version = "1.0.0"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/helper/Cargo.toml", .data =
        \\[package]
        \\name = "helper"
        \\version = "1.0.0"
        \\[features]
        \\extra = ["dep:missing"]
        \\[dependencies]
        \\missing = { version = "1", optional = true }
    });
    const m = try manifest.parse(a,
        \\[package]
        \\name = "root"
        \\version = "1.0.0"
        \\[features]
        \\default = ["plain", "local", "direct", "nested"]
        \\plain = ["absent?/std"]
        \\local = ["dep:alias"]
        \\direct = ["dep:absent"]
        \\nested = ["alias/extra"]
        \\[dependencies]
        \\alias = { package = "helper", version = "1", optional = true }
        \\absent = { version = "1", optional = true }
    );
    var graph = CargoGraph{ .tmp = a, .io = io };
    try graph.register(try tmp.dir.realPathFileAlloc(io, "vendor/root", a), m);
    const root = &graph.packages.items[0];
    try t.expect(root.cfg.hasFeature("nested"));
    try graph.prepareRoot(.{ .resolve_cargo_lock = true, .include_tests = true });
    try t.expect(root.cfg.hasFeature("plain"));
    try t.expect(root.cfg.hasFeature("local"));
    try t.expect(root.optionalEnabled("alias"));
    try t.expect(!root.cfg.hasFeature("direct"));
    try t.expect(!root.cfg.hasFeature("nested"));
    try t.expect(!root.optionalEnabled("absent"));
}
