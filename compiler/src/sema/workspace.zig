//! Workspace, Cargo Manifest, and Minimal Transitive Sysroot Closure Loader.
//!
//! Silicon-floor invariants:
//! - Flat SoA `std.MultiArrayList` tables for crates and parsed source files.
//! - Minimal transitive sysroot closure:
//!     * `#![no_core]` -> 0 sysroot crates
//!     * `#![no_std]`  -> 1 sysroot crate (`core` only; zero `std`/`alloc` tax)
//!     * normal        -> minimal (`core`, `alloc`, `std` — zero 22-crate tax!)
//! - Single-file `.rs` mode AND multi-crate Cargo workspace directory mode.

const std = @import("std");
const Allocator = std.mem.Allocator;
const cas = @import("../cas.zig");
const pool_api = @import("../fast/work_pool.zig");
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser.zig");
const manifest = @import("../front/manifest.zig");
const macro = @import("../front/macro.zig");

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

pub const LoadOptions = struct {
    dep_interface_only: bool = false,
    compute_content_hashes: bool = true,
    resolve_cargo_lock: bool = false,
    environ: std.process.Environ = .empty,
    jobs: u32 = 0,
    deps: []const DepSpec = &.{},
    include_tests: bool = false,
};

pub const Workspace = struct {
    shards: []std.heap.ArenaAllocator = &.{},
    compute_content_hashes: bool = true,
    dep_pack_hits: usize = 0,
    dep_pack_misses: usize = 0,
    dep_packs: std.AutoHashMapUnmanaged(CrateId, dep_store.MappedZbp) = .empty,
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

    pub fn initEmpty(gpa: Allocator, include_tests: bool) !Workspace {
        return .{ .interner = try cas.StringInterner.init(gpa), .include_tests = include_tests };
    }

    pub fn deinit(self: *Workspace, gpa: Allocator) void {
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
        for (self.shards) |*shard| shard.deinit();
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
        try graph.resolve(&ws, gpa, opts);
        return ws;
    }

    fn addInMemoryCrate(self: *Workspace, gpa: Allocator, crate_name: []const u8, src_in: []const u8) !void {
        const cfg_env = macro.CfgEnv{ .is_test = self.include_tests };
        const expanded = try macro.MacroEngine.expandSource(gpa, src_in, &cfg_env, .{});
        const src = expanded orelse src_in;
        const owns_src = expanded != null;
        var committed = false;
        errdefer if (!committed and owns_src) gpa.free(src);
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

    /// Loads either a single `.rs` source file (plus sibling `mod` files) OR a Cargo workspace/crate directory.
    pub fn loadFromPath(gpa: Allocator, io: std.Io, path: []const u8) !Workspace {
        return loadFromPathWithOptions(gpa, io, path, .{});
    }

    pub fn loadFromPathWithOptions(gpa: Allocator, io: std.Io, path: []const u8, opts: LoadOptions) !Workspace {
        if (std.mem.endsWith(u8, path, ".rs")) {
            var ws = try initEmpty(gpa, opts.include_tests);
            ws.compute_content_hashes = opts.compute_content_hashes;
            errdefer ws.deinit(gpa);

            const base = std.fs.path.basename(path);
            const stem = if (std.mem.endsWith(u8, base, ".rs")) base[0 .. base.len - 3] else base;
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
            try ws.addDiskCrate(gpa, io, stem, path, graph.packages.items[0].cfg);
            try graph.resolve(&ws, gpa, opts);
            return ws;
        }
        return loadWorkspaceDir(gpa, io, path, opts);
    }
    fn addDiskCrate(self: *Workspace, gpa: Allocator, io: std.Io, crate_name: []const u8, root_path: []const u8, cfg: macro.CfgEnv) !void {
        var cfg_env = cfg;
        cfg_env.is_test = self.include_tests;
        const crate_id: CrateId = @intCast(self.crates.len);
        const file_start: FileId = @intCast(self.files.len);
        const name_sym = try self.interner.intern(gpa, crate_name);
        const ed_sym = try self.interner.intern(gpa, "2024");

        const root_file_id = try self.loadDiskFileAndMods(gpa, io, crate_id, root_path, true, 0, cfg_env);
        try expandModuleTree(self, gpa, .{ .disk = io }, root_file_id, cfg_env);
        const tier = detectSysrootTier(&self.files.items(.ast)[root_file_id].summary);
        self.recordSysrootTier(tier);

        try self.crates.append(gpa, .{
            .name = name_sym,
            .edition = ed_sym,
            .sysroot_tier = tier,
            .root_file = root_file_id,
            .file_start = file_start,
            .file_len = @intCast(self.files.len - file_start),
            .dep_start = 0,
            .dep_len = 0,
        });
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
        const raw_data = try readFileAnyPath(gpa, io, file_path);
        const expanded = macro.MacroEngine.expandSource(gpa, raw_data, &cfg_env, .{
            .io = io,
            .base_dir = std.fs.path.dirname(file_path) orelse ".",
        }) catch |err| {
            gpa.free(raw_data);
            return err;
        };
        const data = if (expanded) |exp| blk: {
            gpa.free(raw_data);
            break :blk exp;
        } else raw_data;
        var committed = false;
        errdefer if (!committed) gpa.free(data);

        var lexed = try lexer.lex(gpa, data);
        errdefer if (!committed) lexed.deinit(gpa);
        var ast = try parser.parseWithCfg(gpa, data, &lexed.tokens, &cfg_env);
        errdefer if (!committed) ast.deinit(gpa);

        const file_id: FileId = @intCast(self.files.len);
        const path_sym = try self.interner.intern(gpa, file_path);
        const content_id = if (self.compute_content_hashes) cas.hashDomain("blaze.src.v1", data) else cas.zero_id;

        try self.files.append(gpa, .{
            .path = path_sym,
            .crate_id = crate_id,
            .src = data,
            .lexed = lexed,
            .ast = ast,
            .content_id = content_id,
            .owns_src = true,
        });
        committed = true;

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
        const is_dir_root = is_crate_root or std.mem.eql(u8, base_name, "mod.rs");
        const stem = if (std.mem.endsWith(u8, base_name, ".rs")) base_name[0 .. base_name.len - 3] else base_name;

        for (pending.items) |pm| {
            const mod_path = if (self.files.items(.ast)[file_id].module_paths.get(pm.node)) |path|
                try std.fs.path.resolveAlloc(gpa, &.{ parent_dir, path })
            else
                try resolveModFilePath(gpa, io, parent_dir, stem, is_dir_root, pm.name) orelse continue;
            defer gpa.free(mod_path);
            const child_fid = try self.loadDiskFileAndMods(gpa, io, crate_id, mod_path, false, depth + 1, cfg_env);
            try self.mod_files.put(gpa, (@as(u64, file_id) << 32) | @as(u64, pm.node), child_fid);
        }
    }

    const MemberMeta = struct { cfg: macro.CfgEnv, prefix: []const u8, crate_id: CrateId, lib_path: ?[]const u8 };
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
        var batch = Batch{ .dir = dir, .io = io, .base_dir = base, .members = undefined, .graph = &graph, .compute_content_hashes = opts.compute_content_hashes, .shards = undefined };
        {
            const lease = try pool_api.acquirePool(io, opts.jobs);
            defer lease.release();
            const pool = lease.pool;
            ws.shards = try gpa.alloc(std.heap.ArenaAllocator, pool.threadCount());
            for (ws.shards) |*shard| shard.* = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
            batch.shards = ws.shards;
            try batch.collect(tmp, pool);
            const root = batch.root;
            try members.ensureTotalCapacity(tmp, graph.packages.items.len);
            try ws.crates.ensureTotalCapacity(gpa, graph.packages.items.len);
            for (graph.packages.items, 0..) |pkg, i| {
                const m = pkg.m;
                const name = m.lib_name orelse if (m.package.name.len > 0) m.package.name else std.fs.path.basename(pkg.dir);
                const edition = if (m.package.edition.len > 0) m.package.edition else root.workspace_edition orelse "2024";
                const prefix = if (pkg.dir.len > base.len) pkg.dir[base.len + 1 ..] else "";
                try ws.crates.append(gpa, .{ .name = try ws.interner.intern(gpa, try normalizeCrateName(tmp, name)), .edition = try ws.interner.intern(gpa, edition), .sysroot_tier = .std, .root_file = NONE, .file_start = 0, .file_len = 0, .dep_start = 0, .dep_len = 0 });
                var cfg = pkg.cfg;
                cfg.is_test = opts.include_tests;
                try members.append(tmp, .{ .cfg = cfg, .prefix = prefix, .crate_id = @intCast(i), .lib_path = if (m.lib_path) |p| try std.fs.path.join(tmp, &.{ prefix, p }) else null });
            }
            batch.members = members.items;
            try batch.parseAll(tmp, pool);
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
            const file_id: FileId = @intCast(ws.files.len);
            row.path = try ws.interner.intern(gpa, rel);
            by_sym[row.path.index()] = file_id;
            const is_root_file = if (members.items[crate_id].lib_path) |lib| std.mem.eql(u8, lib, rel) else std.mem.endsWith(u8, rel, "/lib.rs") or
                std.mem.endsWith(u8, rel, "/main.rs") or
                std.mem.eql(u8, rel, "lib.rs") or
                std.mem.eql(u8, rel, "main.rs");

            if (is_root_file and roots[crate_id] == NONE) {
                roots[crate_id] = file_id;
                const tier = detectSysrootTier(&row.ast.summary);
                ws.crates.items(.sysroot_tier)[crate_id] = tier;
            }
            if (ws.crates.items(.file_len)[crate_id] == 0) ws.crates.items(.file_start)[crate_id] = file_id;
            ws.crates.items(.file_len)[crate_id] += 1;
            ws.files.appendAssumeCapacity(row);
            slot.row = null;
        }

        graph.batch_paths = by_sym;
        try ws.mod_files.ensureTotalCapacity(gpa, @intCast(batch.files.len));
        for (0..batch.files.len) |i| try ws.linkBatchChildren(gpa, tmp, @intCast(i), by_sym);

        for (roots, members.items) |root, member| {
            if (root != NONE) try expandModuleTree(&ws, gpa, .{ .batch = by_sym }, root, member.cfg);
        }

        // Compute minimal transitive sysroot closure across all active crates.
        const tiers = ws.crates.items(.sysroot_tier);
        const file_lens = ws.crates.items(.file_len);
        for (0..ws.crates.len) |ci| {
            if (file_lens[ci] > 0) {
                ws.recordSysrootTier(tiers[ci]);
            }
        }

        try graph.resolve(&ws, gpa, opts);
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
        const is_dir_root = (ws.crates.items(.root_file)[cid] == fid) or
            std.mem.eql(u8, base_name, "mod.rs") or
            std.mem.eql(u8, base_name, "lib.rs") or
            std.mem.eql(u8, base_name, "main.rs");
        const stem = if (std.mem.endsWith(u8, base_name, ".rs")) base_name[0 .. base_name.len - 3] else base_name;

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
                if (!is_dir_root) {
                    for ([_][]const u8{ ".rs", "/mod.rs" }) |suffix| {
                        const path = std.fmt.bufPrint(&buf, "{s}{s}/{s}{s}", .{ prefix, stem, mod_name, suffix }) catch continue;
                        const sym = ws.interner.lookup(path) orelse continue;
                        if (sym.index() >= by_sym.len) continue;
                        if (by_sym[sym.index()] != NONE) break :blk by_sym[sym.index()];
                    }
                }
                for ([_][]const u8{ ".rs", "/mod.rs" }) |suffix| {
                    const path = std.fmt.bufPrint(&buf, "{s}{s}{s}", .{ prefix, mod_name, suffix }) catch continue;
                    const sym = ws.interner.lookup(path) orelse continue;
                    if (sym.index() >= by_sym.len) continue;
                    if (by_sym[sym.index()] != NONE) break :blk by_sym[sym.index()];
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

fn resolveModFilePath(
    gpa: Allocator,
    io: std.Io,
    parent_dir: []const u8,
    parent_stem: []const u8,
    is_dir_root: bool,
    mod_name: []const u8,
) !?[]u8 {
    if (!is_dir_root) {
        const p1 = try std.fmt.allocPrint(gpa, "{s}/{s}/{s}.rs", .{ parent_dir, parent_stem, mod_name });
        if (fileExistsAnyPath(io, p1)) return p1;
        gpa.free(p1);

        const p2 = try std.fmt.allocPrint(gpa, "{s}/{s}/{s}/mod.rs", .{ parent_dir, parent_stem, mod_name });
        if (fileExistsAnyPath(io, p2)) return p2;
        gpa.free(p2);
    }

    const p3 = try std.fmt.allocPrint(gpa, "{s}/{s}.rs", .{ parent_dir, mod_name });
    if (fileExistsAnyPath(io, p3)) return p3;
    gpa.free(p3);

    const p4 = try std.fmt.allocPrint(gpa, "{s}/{s}/mod.rs", .{ parent_dir, mod_name });
    if (fileExistsAnyPath(io, p4)) return p4;
    gpa.free(p4);

    return null;
}

fn fileExistsAnyPath(io: std.Io, path: []const u8) bool {
    if (std.fs.path.isAbsolute(path)) {
        const dir_name = std.fs.path.dirname(path) orelse "/";
        const base = std.fs.path.basename(path);
        var dir = std.Io.Dir.openDirAbsolute(io, dir_name, .{}) catch return false;
        defer dir.close(io);
        var f = dir.openFile(io, base, .{}) catch return false;
        f.close(io);
        return true;
    }
    var f = std.Io.Dir.cwd().openFile(io, path, .{}) catch return false;
    f.close(io);
    return true;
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

fn envVar(name: [*:0]const u8) ?[]const u8 {
    return std.mem.span(std.c.getenv(name) orelse return null);
}

const CargoGraph = struct {
    batch_paths: []const FileId = &.{},
    memory_root: bool = false,
    lock: ?manifest.CargoLock = null,
    registry_dirs: std.ArrayListUnmanaged([]const u8) = .empty,
    tmp: Allocator,
    io: std.Io,
    packages: std.ArrayListUnmanaged(Package) = .empty,
    dirs: std.StringHashMapUnmanaged(CrateId) = .empty,
    manifests: std.StringHashMapUnmanaged(?manifest.Manifest) = .empty,
    const Package = struct {
        dir: []const u8,
        m: manifest.Manifest,
        cfg: macro.CfgEnv = .{},
        locked: ?*const manifest.LockPackage = null,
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

        fn optionalEnabled(self: Package, alias: []const u8) bool {
            if (self.cfg.hasFeature(alias)) return true;
            for (self.enabled.items) |name| {
                if (std.mem.startsWith(u8, name, "dep:") and std.mem.eql(u8, name[4..], alias)) return true;
            }
            return false;
        }
    };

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
            break;
        }
    }

    fn lockedDep(self: *CargoGraph, pkg: Package, dep: manifest.Dependency) !?*const manifest.LockPackage {
        const lock = self.lock orelse return null;
        const name = dep.package orelse dep.name;
        const parent = pkg.locked orelse lock.findPackage(pkg.m.package.name, pkg.m.package.version);
        if (parent) |p| {
            for (p.dependencies.items) |ref| {
                var parts = std.mem.tokenizeScalar(u8, ref, ' ');
                if (!std.mem.eql(u8, parts.next() orelse continue, name)) continue;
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
            if (found != null) return error.AmbiguousLockedPackage;
            found = candidate;
        }
        return found;
    }

    fn registryDir(self: *CargoGraph, environ: std.process.Environ, pkg: *const manifest.LockPackage) ![]const u8 {
        if (self.registry_dirs.items.len == 0) {
            const home = environ.getPosix("CARGO_HOME") orelse envVar("CARGO_HOME") orelse try std.fs.path.join(self.tmp, &.{ environ.getPosix("HOME") orelse envVar("HOME") orelse return error.MissingCargoHome, ".cargo" });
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

    fn depDir(self: *CargoGraph, pkg: Package, dep: *manifest.Dependency) !?[]const u8 {
        var base = pkg.dir;
        var path = dep.path;
        if (dep.workspace) {
            for (0..5) |_| {
                if (try self.read(base)) |m| {
                    if (m.findWorkspaceDependency(dep.name)) |inherited| {
                        path = inherited.path;
                        dep.package = inherited.package;
                        dep.default_features = inherited.default_features and dep.default_features;
                        dep.optional = inherited.optional or dep.optional;
                        var features = try inherited.features.clone(self.tmp);
                        try features.appendSlice(self.tmp, dep.features.items);
                        dep.features = features;
                        break;
                    }
                    if (m.has_workspace) {
                        for (m.workspace_members.items) |member| {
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

    fn resolve(self: *CargoGraph, ws: *Workspace, gpa: Allocator, opts: LoadOptions) !void {
        if (opts.resolve_cargo_lock and self.packages.items.len != 0 and self.packages.items[0].dir.len != 0) try self.readLock(self.packages.items[0].dir);
        var overrides: std.AutoHashMapUnmanaged(SymId, CrateId) = .empty;
        for (opts.deps) |dep| {
            const name = try normalizeCrateName(self.tmp, dep.name);
            const sym = try ws.interner.intern(gpa, name);
            if (overrides.contains(sym)) continue;
            const id: CrateId = @intCast(ws.crates.len);
            try ws.addDiskCrate(gpa, self.io, name, dep.path, .{});
            try overrides.put(self.tmp, sym, id);
            try self.packages.append(self.tmp, .{ .dir = "", .m = .{} });
            try ws.crate_dep_edges.append(gpa, .{ .from = 0, .to = id, .alias = sym });
        }
        const first_disk_dep = self.packages.items.len;
        // Feature requests can arrive through longer paths. Replay the affected
        // suffix until no previously visited package gains a feature.
        const explicit_edges = ws.crate_dep_edges.items.len;
        var restart: ?CrateId = 0;
        while (restart) |first| {
            restart = null;
            var i = first;
            ws.crate_dep_edges.shrinkRetainingCapacity(if (first == 0) explicit_edges else self.packages.items[first].edge_start);
            while (i < self.packages.items.len) : (i += 1) {
                var pkg = self.packages.items[i];
                pkg.cfg.is_test = opts.include_tests;
                const start: u32 = if (i == 0) 0 else @intCast(ws.crate_dep_edges.items.len);
                self.packages.items[i].edge_start = start;
                for ([_][]const manifest.Dependency{ pkg.m.dependencies.items, if (i == 0 and opts.include_tests) pkg.m.dev_dependencies.items else &.{} }, 0..) |deps, group| {
                    const is_dev = group == 1;
                    for (deps) |raw_dep| {
                        var dep = raw_dep;
                        if (opts.resolve_cargo_lock) {
                            if (dep.optional and !pkg.optionalEnabled(dep.name)) continue;
                            if (dep.target) |target| {
                                if (!std.mem.eql(u8, target, "aarch64-apple-darwin") and !try macro.evalCfg(self.tmp, &pkg.cfg, target)) continue;
                            }
                        }
                        const sym = try ws.interner.intern(gpa, try normalizeCrateName(self.tmp, dep.name));
                        if (i == 0 and overrides.contains(sym)) continue;
                        const id = overrides.get(sym) orelse blk: {
                            var locked: ?*const manifest.LockPackage = null;
                            const dir = try self.depDir(pkg, &dep) orelse registry: {
                                if (!opts.resolve_cargo_lock or self.lock == null) continue;
                                locked = try self.lockedDep(pkg, dep) orelse {
                                    if (is_dev) continue;
                                    return error.MissingLockedPackage;
                                };
                                break :registry self.registryDir(opts.environ, locked.?) catch |err| {
                                    if (is_dev and (err == error.MissingRegistrySource or err == error.FileNotFound)) continue;
                                    return err;
                                };
                            };
                            const entry = try self.dirs.getOrPut(self.tmp, dir);
                            if (!entry.found_existing) {
                                const m = try self.read(dir) orelse return error.MissingDependencyManifest;
                                entry.value_ptr.* = @intCast(self.packages.items.len);
                                try self.packages.append(self.tmp, .{ .dir = dir, .m = m, .locked = locked, .alias = dep.name });
                            }
                            const child = &self.packages.items[entry.value_ptr.*];
                            const before = child.enabled.items.len;
                            try child.configure(self.tmp, !opts.resolve_cargo_lock or dep.default_features, dep.features.items);
                            for (pkg.enabled.items) |feature| {
                                const slash = std.mem.findScalar(u8, feature, '/') orelse continue;
                                if (std.mem.eql(u8, std.mem.trimEnd(u8, feature[0..slash], "?"), dep.name))
                                    try child.configure(self.tmp, false, &.{feature[slash + 1 ..]});
                            }
                            const child_id = entry.value_ptr.*;
                            if (opts.resolve_cargo_lock and child_id <= i and before != child.enabled.items.len)
                                restart = @min(restart orelse child_id, child_id);
                            break :blk child_id;
                        };
                        try ws.crate_dep_edges.append(gpa, .{ .from = i, .to = id, .alias = sym });
                    }
                }
            }
        }
        for (self.packages.items, 0..) |pkg, idx| {
            const i: CrateId = @intCast(idx);
            if (i >= first_disk_dep) {
                const root = try std.fs.path.join(self.tmp, &.{ pkg.dir, pkg.m.lib_path orelse "src/lib.rs" });
                const name = pkg.m.lib_name orelse if (pkg.locked != null) pkg.m.package.name else pkg.alias;
                const normalized = try normalizeCrateName(self.tmp, name);
                if (pkg.locked) |locked| {
                    try cacheDepPack(gpa, self.io, opts, ws, i, locked, normalized, root, pkg.cfg);
                } else try ws.addDiskCrate(gpa, self.io, normalized, root, pkg.cfg);
            }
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
        var first: usize = 0;
        while (first < ws.files.len) {
            const end = ws.files.len;
            try self.expandImports(ws, gpa, first);
            first = end;
        }
    }

    fn expandImports(self: *CargoGraph, ws: *Workspace, gpa: Allocator, first: usize) !void {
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
            for (tags, 0..) |tag, j| {
                if (tag != .bang or j < 3 or j + 1 >= tags.len or tags[j - 2] != .colon_colon or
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
                (pack.lookup("@blaze.inputs") orelse return error.InvalidDepPack).export_slice[1..]
            else
                target.source.items;
            if (src.len != 0) _ = try target.engine.registerFromSource(src);
        }
        for (files.items) |i| {
            const row = ws.files.get(i);
            const deps = imports.get(row.crate_id).?.items;
            for (deps) |dep| {
                if (dep.engine.defs.items.len != 0) break;
            } else continue;
            const cfg = self.packages.items[row.crate_id].cfg;
            const src = try macro.MacroEngine.expandLexed(gpa, row.src, &row.lexed.tokens, &cfg, .{ .imports = deps }) orelse continue;
            try replaceExpanded(ws, gpa, self.tmp, i, src, cfg);
            if (self.memory_root and row.crate_id == 0) continue;
            const source: ModuleSource = if (row.path.index() < self.batch_paths.len and self.batch_paths[row.path.index()] == i)
                .{ .batch = self.batch_paths }
            else
                .{ .disk = self.io };
            const before = ws.files.len;
            try source.discover(ws, gpa, self.tmp, @intCast(i), ws.crates.items(.root_file)[row.crate_id] == i, 0, cfg);
            ws.crates.items(.file_len)[row.crate_id] += @intCast(ws.files.len - before);
        }
    }
};

fn replaceExpanded(ws: *Workspace, gpa: Allocator, tmp: Allocator, i: usize, src: []u8, cfg: macro.CfgEnv) !void {
    const row = ws.files.get(i);
    errdefer gpa.free(src);
    var lexed = try lexer.lex(gpa, src);
    errdefer lexed.deinit(gpa);
    var ast = try parser.parseWithCfg(gpa, src, &lexed.tokens, &cfg);
    errdefer ast.deinit(gpa);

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
    ws.files.set(i, .{
        .path = row.path,
        .crate_id = row.crate_id,
        .src = src,
        .lexed = lexed,
        .ast = ast,
        .content_id = if (ws.compute_content_hashes) cas.hashDomain("blaze.src.v1", src) else cas.zero_id,
        .owns_src = true,
    });
}

const ModuleSource = union(enum) {
    disk: std.Io,
    batch: []const FileId,

    fn discover(self: ModuleSource, ws: *Workspace, gpa: Allocator, tmp: Allocator, id: FileId, root: bool, depth: u32, cfg: macro.CfgEnv) !void {
        switch (self) {
            .disk => |io| try ws.loadDiskChildren(gpa, io, id, root, depth, cfg),
            .batch => |paths| try ws.linkBatchChildren(gpa, tmp, id, paths),
        }
    }
};

fn expandModuleTree(ws: *Workspace, gpa: Allocator, source: ModuleSource, root: FileId, cfg: macro.CfgEnv) !void {
    var scope = macro.MacroEngine.init(gpa);
    defer scope.deinit();
    var ancestors: [129]FileId = undefined;
    try expandModule(ws, gpa, source, root, cfg, &scope, &ancestors, 0);
}

// Walk declarations in source order. A normal module inherits the prefix at
// its declaration. Only macro_use leaves its definitions in the caller.
fn expandModule(ws: *Workspace, gpa: Allocator, source: ModuleSource, id: FileId, cfg: macro.CfgEnv, scope: *macro.MacroEngine, ancestors: []FileId, depth: u32) !void {
    if (depth >= ancestors.len) return error.ModuleDepthExceeded;
    if (std.mem.indexOfScalar(FileId, ancestors[0..depth], id) != null) return error.ModuleCycle;
    ancestors[depth] = id;
    const original = ws.files.get(id);
    if (scope.defs.items.len != 0 and std.mem.indexOfScalar(u8, original.src, '!') != null) {
        if (try macro.MacroEngine.expandLexed(gpa, original.src, &original.lexed.tokens, &cfg, .{ .inherited = scope.defs.items })) |src| {
            var arena = std.heap.ArenaAllocator.init(gpa);
            defer arena.deinit();
            try replaceExpanded(ws, gpa, arena.allocator(), id, src, cfg);
            try source.discover(ws, gpa, arena.allocator(), id, depth == 0, depth, cfg);
        }
    }
    const row = ws.files.get(id);
    for (row.ast.rootItems()) |node| {
        if (row.ast.cfg_disabled_nodes.contains(node) or (!ws.include_tests and row.ast.cfg_test_nodes.contains(node))) continue;
        const kw = row.ast.nodes.items(.main_tok)[node];
        if (row.ast.nodes.items(.tag)[node] == .item_macro_rules) {
            const end = row.ast.nodes.items(.rhs)[node];
            try scope.registerDeclaration(row.src, &row.lexed.tokens, kw, end);
        } else if (ws.lookupModFile(id, node)) |child| {
            if (ws.files.items(.crate_id)[child] != row.crate_id) continue;
            const mark = scope.defs.items.len;
            try expandModule(ws, gpa, source, child, cfg, scope, ancestors, depth + 1);
            if (!hasMacroAttr(row, kw, "macro_use")) scope.defs.shrinkRetainingCapacity(mark);
        }
    }
}

const ParsedFileSlot = struct {
    row: ?SourceFileRow = null,
    failure: ?anyerror = null,
};
const Batch = struct {
    dir: std.Io.Dir,
    io: std.Io,
    base_dir: []const u8,
    members: []const Workspace.MemberMeta,
    compute_content_hashes: bool,
    results: []ParsedFileSlot = undefined,
    shards: []std.heap.ArenaAllocator,
    files: []Input = undefined,
    tasks: []Task = undefined,
    graph: *CargoGraph,
    root: manifest.Manifest = undefined,
    manifest_error: ?anyerror = null,
    const Input = struct { path: []u8, data: []u8, expand: macro.MacroEngine.Expansion };
    const Entry = struct { path: []u8, directory: bool };
    const Task = struct {
        entry: Entry,
        inputs: std.ArrayListUnmanaged(Input) = .empty,
        failure: ?anyerror = null,
    };
    const limit = 32 * 1024 * 1024;

    fn read(self: *Batch, alloc: Allocator, path: []const u8) ![]u8 {
        const file = try self.dir.openFile(self.io, path, .{});
        defer file.close(self.io);
        const size = (try file.stat(self.io)).size;
        if (size < limit) {
            // A single contiguous read covers the data and the growth probe.
            const buf = try alloc.alloc(u8, @intCast(size + 1));
            const n = try file.readPositionalAll(self.io, buf, 0);
            if (n == size) return buf[0..n];
            alloc.free(buf);
        }
        // Short reads and concurrent edits require a bounded streaming read.
        return self.dir.readFileAlloc(self.io, path, alloc, .limited(limit));
    }

    fn parseFile(self: *Batch, alloc: Allocator, idx: usize) !SourceFileRow {
        const path = self.files[idx].path;
        var data = self.files[idx].data;
        // Discovery and parsing can use different shards. Both live until workspace teardown.
        const crate_id = matchOwningCrate(path, self.members);
        const cfg_env = self.members[crate_id].cfg;
        var lexed = try lexer.lex(alloc, data);
        errdefer lexed.deinit(alloc);
        if (self.files[idx].expand != .none) {
            const rel = std.fs.path.dirname(path) orelse "";
            const base = if (rel.len == 0) self.base_dir else try std.fs.path.join(alloc, &.{ self.base_dir, rel });
            defer if (rel.len != 0) alloc.free(base);
            if (try macro.MacroEngine.expandLexed(alloc, data, &lexed.tokens, &cfg_env, .{ .io = self.io, .base_dir = base })) |expanded| {
                const replacement = try lexer.lex(alloc, expanded);
                lexed.deinit(alloc);
                lexed = replacement;
                data = expanded;
            }
        }
        const ast = try parser.parseWithCfg(alloc, data, &lexed.tokens, &cfg_env);
        return .{ .path = .empty, .crate_id = crate_id, .src = data, .lexed = lexed, .ast = ast, .content_id = if (self.compute_content_hashes) cas.hashDomain("blaze.src.v1", data) else cas.zero_id, .owns_src = true, .batch_owned = true };
    }

    fn manifests(self: *Batch) !void {
        const graph = self.graph;
        const base = self.base_dir;
        const tmp = graph.tmp;
        const root = (try graph.read(base)) orelse manifest.Manifest{};
        if (root.package.name.len > 0 or root.workspace_members.items.len == 0) try graph.register(base, root);
        for (root.workspace_members.items) |rel| {
            const sub = try graph.canonical(try std.fs.path.join(tmp, &.{ base, rel }));
            if (graph.dirs.contains(sub)) continue;
            try graph.register(sub, try graph.read(sub) orelse return error.MissingMemberManifest);
        }
        self.root = root;
    }
    fn list(self: *Batch, parent: []const u8, alloc: Allocator, pending: *std.ArrayListUnmanaged(Entry)) !void {
        const root = parent.len == 0;
        var dir = if (root) self.dir else try self.dir.openDir(self.io, parent, .{ .iterate = true });
        defer if (!root) dir.close(self.io);
        var it = dir.iterateAssumeFirstIteration();
        while (try it.next(self.io)) |entry| {
            const directory = entry.kind == .directory;
            if (directory) {
                if (isIgnoredDir(entry.name)) continue;
            } else if (entry.kind != .file or !std.mem.endsWith(u8, entry.name, ".rs")) continue;
            const path = if (root) try alloc.dupe(u8, entry.name) else try std.fs.path.join(alloc, &.{ parent, entry.name });
            try pending.append(alloc, .{ .path = path, .directory = directory });
        }
    }
    fn walk(self: *Batch, task: *Task, alloc: Allocator) !void {
        // Iterative DFS keeps just one directory open even on deep trees.
        var pending: std.ArrayListUnmanaged(Entry) = .empty;
        var entry = task.entry;
        while (true) {
            if (entry.directory) {
                try self.list(entry.path, alloc, &pending);
            } else {
                const data = try self.read(alloc, entry.path);
                try task.inputs.append(alloc, .{ .path = entry.path, .data = data, .expand = macro.MacroEngine.expansion(data) });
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
        var count: usize = 0;
        for (self.tasks) |task| {
            if (task.failure) |err| return err;
            count += task.inputs.items.len;
        }
        var inputs = try std.ArrayListUnmanaged(Input).initCapacity(tmp, count);
        for (self.tasks) |task| inputs.appendSliceAssumeCapacity(task.inputs.items);
        self.files = inputs.items;
        std.mem.sortUnstable(Input, self.files, {}, struct {
            fn less(_: void, a: Input, b: Input) bool {
                return std.mem.lessThan(u8, a.path, b.path);
            }
        }.less);
    }
    fn parseAll(self: *Batch, tmp: Allocator, pool: *pool_api.WorkPool) !void {
        const n = self.files.len;
        self.results = try tmp.alloc(ParsedFileSlot, n);
        @memset(self.results, .{});
        var parse = Parse{ .batch = self, .order = try tmp.alloc(usize, n) };
        for (parse.order, 0..) |*slot, i| slot.* = i;
        std.mem.sortUnstable(usize, parse.order, self.files, struct {
            fn larger(files: []Input, a: usize, b: usize) bool {
                // Includes incur extra reads even when the source itself is tiny.
                const left = files[a];
                const right = files[b];
                return cost(left) > cost(right);
            }
            fn cost(file: Input) usize {
                return switch (file.expand) {
                    .none => file.data.len,
                    .local => file.data.len * 4,
                    .include => file.data.len * 4 + 64 * 1024,
                };
            }
        }.larger);
        pool.parallelForLpt(n, &parse, Parse.work);
    }
};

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

fn appendMacroExports(tmp: Allocator, out: *std.ArrayListUnmanaged(u8), row: SourceFileRow, tests: bool) !void {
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

fn depPackKey(pkg: *const manifest.LockPackage, checksum: []const u8, cfg: macro.CfgEnv, is_test: bool) cas.ContentId {
    var hash = std.crypto.hash.Blake3.init(.{});
    hash.update("blaze.dep.interface.v6");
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
                for (value) |feature| hash.update(&cas.hashRaw(feature));
            },
            else => @compileError("unhandled CfgEnv field"),
        }
    }
    var out: cas.ContentId = undefined;
    hash.final(&out);
    return out;
}

fn appendDepExports(tmp: Allocator, entries: *std.ArrayListUnmanaged(dep_store.ExportEntry), names: *std.StringHashMapUnmanaged(void), ws: *const Workspace, file: usize, ordinal: usize) !void {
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

fn cacheDepPack(gpa: Allocator, io: std.Io, opts: LoadOptions, ws: *Workspace, crate_id: CrateId, pkg: *const manifest.LockPackage, name: []const u8, root: []const u8, cfg: macro.CfgEnv) !void {
    const environ = opts.environ;
    const home = environ.getPosix("HOME") orelse envVar("HOME") orelse return error.MissingHome;
    const checksum = pkg.checksum orelse return error.MissingRegistryChecksum;
    if (checksum.len == 0) return error.MissingRegistryChecksum;
    for (checksum) |c| if (!std.ascii.isHex(c)) return error.InvalidRegistryChecksum;
    for ([_][]const u8{ pkg.name, pkg.version }) |part| {
        for (part) |c| if (!std.ascii.isAlphanumeric(c) and c != '-' and c != '_' and c != '.' and c != '+') return error.InvalidPackageName;
    }
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const tmp = arena.allocator();
    const dir = try std.fs.path.join(tmp, &.{ home, ".blaze/cache/zig-v1/deps" });
    const key = depPackKey(pkg, checksum, cfg, ws.include_tests);
    const path = try std.fmt.allocPrint(tmp, "{s}/{s}-{s}-{s}.zbp", .{ dir, pkg.name, pkg.version, std.fmt.bytesToHex(key, .lower) });
    const metadata = "@blaze.inputs";
    if (dep_store.openZbpMmapVerified(path)) |mapped| {
        var pack = mapped;
        errdefer pack.deinit();
        if (pack.lookup(metadata)) |entry| {
            if (cas.idEql(entry.sig_hash, key) and entry.export_slice.len >= 1 and entry.export_slice[0] <= @backingInt(SysrootTier.std)) {
                if (opts.dep_interface_only) {
                    const tier: SysrootTier = @fromBackingInt(@intCast(entry.export_slice[0]));
                    try ws.crates.append(gpa, .{
                        .name = try ws.interner.intern(gpa, name),
                        .edition = try ws.interner.intern(gpa, "2024"),
                        .sysroot_tier = tier,
                        .root_file = NONE,
                        .file_start = @intCast(ws.files.len),
                        .file_len = 0,
                        .dep_start = 0,
                        .dep_len = 0,
                    });
                    ws.recordSysrootTier(tier);
                } else try ws.addDiskCrate(gpa, io, name, root, cfg);
                try ws.dep_packs.put(gpa, crate_id, pack);
                ws.dep_pack_hits += 1;
                return;
            }
        }
        pack.deinit();
    } else |err| switch (err) {
        error.NotFound, error.InvalidMagic, error.UnsupportedVersion, error.TruncatedObject, error.CorruptBounds, error.CorruptDigest, error.CorruptHashTable => {},
        else => return err,
    }
    try ws.addDiskCrate(gpa, io, name, root, cfg);
    const crate = ws.crates.get(crate_id);
    var entries: std.ArrayListUnmanaged(dep_store.ExportEntry) = .empty;
    var names: std.StringHashMapUnmanaged(void) = .empty;
    // Interface-only hits have no source rows. Keep the exported rules after the tier byte.
    var payload: std.ArrayListUnmanaged(u8) = .empty;
    try payload.append(tmp, @backingInt(crate.sysroot_tier));
    for (0..crate.file_len) |i| try appendMacroExports(tmp, &payload, ws.files.get(crate.file_start + i), ws.include_tests);
    try entries.append(tmp, .{ .item_name = metadata, .sig_hash = key, .export_slice = payload.items });
    for (0..crate.file_len) |i| try appendDepExports(tmp, &entries, &names, ws, crate.file_start + i, i);
    try std.Io.Dir.cwd().createDirPath(io, dir);
    try dep_store.writeZbpAtomic(gpa, path, entries.items);
    var pack = try dep_store.openZbpMmapVerified(path);
    errdefer pack.deinit();
    const entry = pack.lookup(metadata) orelse return error.InvalidDepPack;
    if (!cas.idEql(entry.sig_hash, key)) return error.DepPackChanged;
    try ws.dep_packs.put(gpa, crate_id, pack);
    ws.dep_pack_misses += 1;
}
