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
    jobs: u32 = 0,
    deps: []const DepSpec = &.{},
    include_tests: bool = false,
};

pub const Workspace = struct {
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
        const srcs = self.files.items(.src);
        const lexeds = self.files.items(.lexed);
        const asts = self.files.items(.ast);
        const owns = self.files.items(.owns_src);
        for (0..self.files.len) |i| {
            const alloc = if (self.files.items(.batch_owned)[i]) std.heap.smp_allocator else gpa;
            asts[i].deinit(alloc);
            lexeds[i].deinit(alloc);
            if (owns[i]) alloc.free(srcs[i]);
        }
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
        var ast = try parser.parse(gpa, src, &lexed.tokens);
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
            errdefer ws.deinit(gpa);

            const base = std.fs.path.basename(path);
            const stem = if (std.mem.endsWith(u8, base, ".rs")) base[0 .. base.len - 3] else base;
            try ws.addDiskCrate(gpa, io, stem, path);
            var arena = std.heap.ArenaAllocator.init(gpa);
            defer arena.deinit();
            var graph = CargoGraph{ .tmp = arena.allocator(), .io = io };
            var base_dir = try graph.canonical(std.fs.path.dirname(path) orelse ".");
            var m = try graph.read(base_dir);
            if (m == null and std.mem.eql(u8, std.fs.path.basename(base_dir), "src")) {
                base_dir = std.fs.path.dirname(base_dir) orelse base_dir;
                m = try graph.read(base_dir);
            }
            try graph.register(base_dir, m orelse .{});
            try graph.resolve(&ws, gpa, opts);
            return ws;
        }
        return loadWorkspaceDir(gpa, io, path, opts);
    }
    fn addDiskCrate(self: *Workspace, gpa: Allocator, io: std.Io, crate_name: []const u8, root_path: []const u8) !void {
        const crate_id: CrateId = @intCast(self.crates.len);
        const file_start: FileId = @intCast(self.files.len);
        const name_sym = try self.interner.intern(gpa, crate_name);
        const ed_sym = try self.interner.intern(gpa, "2024");

        const root_file_id = try self.loadDiskFileAndMods(gpa, io, crate_id, root_path, true, 0);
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
    ) !FileId {
        const raw_data = try readFileAnyPath(gpa, io, file_path);
        const cfg_env = macro.CfgEnv{ .is_test = self.include_tests };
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
        var ast = try parser.parse(gpa, data, &lexed.tokens);
        errdefer if (!committed) ast.deinit(gpa);

        const file_id: FileId = @intCast(self.files.len);
        const path_sym = try self.interner.intern(gpa, file_path);
        const content_id = cas.hashDomain("blaze.src.v1", data);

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

        if (depth >= 16) return file_id;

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
                if (!self.include_tests and f_ast.cfg_test_nodes.contains(node)) continue;
                if (tags[node] == .item_mod and rhss[node] == parser.null_node) {
                    const kw_tok = toks[node];
                    const name_tok = if (kw_tok + 1 < tok_tags.len) kw_tok + 1 else kw_tok;
                    const mod_name = f_lexed.slice(f_src, name_tok);
                    if (mod_name.len > 0) {
                        try pending.append(gpa, .{ .node = node, .name = mod_name });
                    }
                }
            }
        }

        const parent_dir = std.fs.path.dirname(file_path) orelse ".";
        const base_name = std.fs.path.basename(file_path);
        const is_dir_root = is_crate_root or std.mem.eql(u8, base_name, "mod.rs");
        const stem = if (std.mem.endsWith(u8, base_name, ".rs")) base_name[0 .. base_name.len - 3] else base_name;

        for (pending.items) |pm| {
            const mod_path = try resolveModFilePath(gpa, io, parent_dir, stem, is_dir_root, pm.name) orelse continue;
            defer gpa.free(mod_path);
            const child_fid = try self.loadDiskFileAndMods(gpa, io, crate_id, mod_path, false, depth + 1);
            try self.mod_files.put(gpa, (@as(u64, file_id) << 32) | @as(u64, pm.node), child_fid);
        }

        return file_id;
    }

    const MemberMeta = struct { prefix: []const u8, crate_id: CrateId, lib_path: ?[]const u8 };
    fn loadWorkspaceDir(gpa: Allocator, io: std.Io, dir_path: []const u8, opts: LoadOptions) !Workspace {
        var ws = Workspace{ .interner = try cas.StringInterner.initCapacity(gpa, 4096, 65536), .include_tests = opts.include_tests };
        errdefer ws.deinit(gpa);
        var dir = try openDirAnyPath(io, dir_path, .{ .iterate = true });
        defer dir.close(io);
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const tmp = arena.allocator();
        var graph = CargoGraph{ .tmp = tmp, .io = io };
        const base = try graph.canonical(dir_path);
        const root = (try graph.read(base)) orelse manifest.Manifest{};
        if (root.package.name.len > 0 or root.workspace_members.items.len == 0) try graph.register(base, root);
        for (root.workspace_members.items) |rel| {
            const sub = try graph.canonical(try std.fs.path.join(tmp, &.{ base, rel }));
            if (graph.dirs.contains(sub)) continue;
            try graph.register(sub, try graph.read(sub) orelse return error.MissingMemberManifest);
        }
        var members: std.ArrayListUnmanaged(MemberMeta) = .empty;
        try members.ensureTotalCapacity(tmp, graph.packages.items.len);
        try ws.crates.ensureTotalCapacity(gpa, graph.packages.items.len);
        for (graph.packages.items, 0..) |pkg, i| {
            const m = pkg.m;
            const name = m.lib_name orelse if (m.package.name.len > 0) m.package.name else std.fs.path.basename(pkg.dir);
            const edition = if (m.package.edition.len > 0) m.package.edition else root.workspace_edition orelse "2024";
            const prefix = if (pkg.dir.len > base.len) pkg.dir[base.len + 1 ..] else "";
            try ws.crates.append(gpa, .{ .name = try ws.interner.intern(gpa, try normalizeCrateName(tmp, name)), .edition = try ws.interner.intern(gpa, edition), .sysroot_tier = .std, .root_file = NONE, .file_start = 0, .file_len = 0, .dep_start = 0, .dep_len = 0 });
            try members.append(tmp, .{ .prefix = prefix, .crate_id = @intCast(i), .lib_path = if (m.lib_path) |p| try std.fs.path.join(tmp, &.{ prefix, p }) else null });
        }
        // Collect all `.rs` file paths under `dir_path` (excluding `target/`, `.git/`, `zig-out/`).
        var rel_paths: std.ArrayListUnmanaged([]u8) = .empty;
        var walker = try dir.walkSelectively(gpa);
        defer walker.deinit();
        while (try walker.next(io)) |entry| {
            if (entry.kind == .directory) {
                if (!isIgnoredDir(entry.basename)) try walker.enter(io, entry);
                continue;
            }
            if (entry.kind != .file) continue;
            if (!std.mem.endsWith(u8, entry.basename, ".rs")) continue;
            try rel_paths.ensureUnusedCapacity(tmp, 1);
            rel_paths.appendAssumeCapacity(try tmp.dupe(u8, entry.path));
        }

        // Sort file paths deterministically so Crate/FileIds are reproducible.
        std.mem.sort([]u8, rel_paths.items, {}, struct {
            fn lessThan(_: void, a: []u8, b: []u8) bool {
                return std.mem.lessThan(u8, a, b);
            }
        }.lessThan);

        try ws.files.ensureTotalCapacity(gpa, rel_paths.items.len);

        // Track detected minimum sysroot tier per crate (starts as no_core if crate has a root file with no_core/no_std).
        const roots = ws.crates.items(.root_file);

        const results = try tmp.alloc(ParsedFileSlot, rel_paths.items.len);
        @memset(results, .{});
        defer for (results) |*slot| {
            if (slot.row) |*row| {
                row.lexed.deinit(std.heap.smp_allocator);
                row.ast.deinit(std.heap.smp_allocator);
                std.heap.smp_allocator.free(row.src);
            }
        };
        const sources = try tmp.alloc([]u8, results.len);
        const order = try tmp.alloc(usize, results.len);
        var batch = Batch{ .dispatch_order = order, .sources = sources, .dir = dir, .io = io, .base_dir = base, .include_tests = opts.include_tests, .paths = rel_paths.items, .results = results };
        try batch.run(opts.jobs);
        for (rel_paths.items, results) |rel, *slot| {
            if (slot.failure) |err| return err;
            var row = slot.row.?;
            const crate_id = matchOwningCrate(rel, members.items);
            const file_id: FileId = @intCast(ws.files.len);
            row.path = try ws.interner.intern(gpa, rel);
            row.crate_id = crate_id;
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

        // Wire out-of-line `mod foo;` declarations across all files loaded in this workspace directory.
        {
            var rel_to_fid: std.StringHashMapUnmanaged(FileId) = .empty;
            try rel_to_fid.ensureTotalCapacity(tmp, @intCast(rel_paths.items.len));
            try ws.mod_files.ensureTotalCapacity(gpa, @intCast(rel_paths.items.len));
            for (rel_paths.items, 0..) |rel, i| rel_to_fid.putAssumeCapacity(rel, @intCast(i));
            for (rel_paths.items, 0..) |rel, fi_u| {
                const fid: FileId = @intCast(fi_u);
                const f_ast = &ws.files.items(.ast)[fi_u];
                const f_lexed = &ws.files.items(.lexed)[fi_u];
                const f_src = ws.files.items(.src)[fi_u];
                const tags = f_ast.nodes.items(.tag);
                const toks = f_ast.nodes.items(.main_tok);
                const rhss = f_ast.nodes.items(.rhs);
                const tok_tags = f_lexed.tokens.items(.tag);

                const parent_dir = std.fs.path.dirname(rel) orelse "";
                const base_name = std.fs.path.basename(rel);
                const cid = ws.files.items(.crate_id)[fi_u];
                const is_dir_root = (ws.crates.items(.root_file)[cid] == fid) or
                    std.mem.eql(u8, base_name, "mod.rs") or
                    std.mem.eql(u8, base_name, "lib.rs") or
                    std.mem.eql(u8, base_name, "main.rs");
                const stem = if (std.mem.endsWith(u8, base_name, ".rs")) base_name[0 .. base_name.len - 3] else base_name;

                for (f_ast.rootItems()) |node| {
                    if (!ws.include_tests and f_ast.cfg_test_nodes.contains(node)) continue;
                    if (tags[node] != .item_mod or rhss[node] != parser.null_node) continue;
                    const kw_tok = toks[node];
                    const name_tok = if (kw_tok + 1 < tok_tags.len) kw_tok + 1 else kw_tok;
                    const mod_name = f_lexed.slice(f_src, name_tok);
                    if (mod_name.len == 0) continue;

                    const child_fid: ?FileId = blk: {
                        if (!is_dir_root) {
                            const c1 = if (parent_dir.len > 0)
                                try std.fmt.allocPrint(tmp, "{s}/{s}/{s}.rs", .{ parent_dir, stem, mod_name })
                            else
                                try std.fmt.allocPrint(tmp, "{s}/{s}.rs", .{ stem, mod_name });
                            if (rel_to_fid.get(c1)) |found| break :blk found;
                            const c2 = if (parent_dir.len > 0)
                                try std.fmt.allocPrint(tmp, "{s}/{s}/{s}/mod.rs", .{ parent_dir, stem, mod_name })
                            else
                                try std.fmt.allocPrint(tmp, "{s}/{s}/mod.rs", .{ stem, mod_name });
                            if (rel_to_fid.get(c2)) |found| break :blk found;
                        }
                        const c3 = if (parent_dir.len > 0)
                            try std.fmt.allocPrint(tmp, "{s}/{s}.rs", .{ parent_dir, mod_name })
                        else
                            try std.fmt.allocPrint(tmp, "{s}.rs", .{mod_name});
                        if (rel_to_fid.get(c3)) |found| break :blk found;
                        const c4 = if (parent_dir.len > 0)
                            try std.fmt.allocPrint(tmp, "{s}/{s}/mod.rs", .{ parent_dir, mod_name })
                        else
                            try std.fmt.allocPrint(tmp, "{s}/mod.rs", .{mod_name});
                        if (rel_to_fid.get(c4)) |found| break :blk found;
                        break :blk null;
                    };
                    if (child_fid) |cfid| {
                        try ws.mod_files.put(gpa, (@as(u64, fid) << 32) | @as(u64, node), cfid);
                    }
                }
            }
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

const CargoGraph = struct {
    tmp: Allocator,
    io: std.Io,
    packages: std.ArrayListUnmanaged(Package) = .empty,
    dirs: std.StringHashMapUnmanaged(CrateId) = .empty,
    manifests: std.StringHashMapUnmanaged(?manifest.Manifest) = .empty,
    const Package = struct { dir: []const u8, m: manifest.Manifest };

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
        try self.packages.append(self.tmp, .{ .dir = dir, .m = m });
    }
    fn canonical(self: *CargoGraph, path: []const u8) ![]const u8 {
        if (self.dirs.getKey(path)) |known| return known;
        return std.Io.Dir.cwd().realPathFileAlloc(self.io, path, self.tmp);
    }
    fn depDir(self: *CargoGraph, pkg: Package, dep: manifest.Dependency) !?[]const u8 {
        var base = pkg.dir;
        var path = dep.path;
        if (dep.workspace) {
            for (0..5) |_| {
                if (try self.read(base)) |m| {
                    if (m.findWorkspaceDependency(dep.name)) |inherited| {
                        path = inherited.path;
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
        var overrides: std.AutoHashMapUnmanaged(SymId, CrateId) = .empty;
        for (opts.deps) |dep| {
            const name = try normalizeCrateName(self.tmp, dep.name);
            const sym = try ws.interner.intern(gpa, name);
            if (overrides.contains(sym)) continue;
            const id: CrateId = @intCast(ws.crates.len);
            try ws.addDiskCrate(gpa, self.io, name, dep.path);
            try overrides.put(self.tmp, sym, id);
            try self.packages.append(self.tmp, .{ .dir = "", .m = .{} });
            try ws.crate_dep_edges.append(gpa, .{ .from = 0, .to = id, .alias = sym });
        }
        // Append each newly discovered package once, before processing its dependencies.
        var i: CrateId = 0;
        while (i < self.packages.items.len) : (i += 1) {
            const pkg = self.packages.items[i];
            const start: u32 = if (i == 0) 0 else @intCast(ws.crate_dep_edges.items.len);
            for ([_][]const manifest.Dependency{ pkg.m.dependencies.items, if (i == 0 and opts.include_tests) pkg.m.dev_dependencies.items else &.{} }) |deps| {
                for (deps) |dep| {
                    const sym = try ws.interner.intern(gpa, try normalizeCrateName(self.tmp, dep.name));
                    if (i == 0 and overrides.contains(sym)) continue;
                    const id = overrides.get(sym) orelse blk: {
                        const dir = try self.depDir(pkg, dep) orelse continue;
                        if (self.dirs.get(dir)) |existing| break :blk existing;
                        const m = try self.read(dir) orelse return error.MissingDependencyManifest;
                        const next: CrateId = @intCast(ws.crates.len);
                        try self.register(dir, m);
                        const root = try std.fs.path.join(self.tmp, &.{ dir, m.lib_path orelse "src/lib.rs" });
                        try ws.addDiskCrate(gpa, self.io, try normalizeCrateName(self.tmp, m.lib_name orelse dep.name), root);
                        break :blk next;
                    };
                    try ws.crate_dep_edges.append(gpa, .{ .from = i, .to = id, .alias = sym });
                }
            }
            ws.crates.items(.dep_start)[i] = start;
            ws.crates.items(.dep_len)[i] = @intCast(ws.crate_dep_edges.items.len - start);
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
    }
};

const ParsedFileSlot = struct {
    row: ?SourceFileRow = null,
    failure: ?anyerror = null,
};
const Batch = struct {
    dir: std.Io.Dir,
    io: std.Io,
    base_dir: []const u8,
    include_tests: bool,
    paths: []const []u8,
    results: []ParsedFileSlot,
    sources: [][]u8,
    dispatch_order: []usize,

    const alloc = std.heap.smp_allocator;
    const limit = 32 * 1024 * 1024;

    fn read(self: *Batch, path: []const u8) ![]u8 {
        const file = try self.dir.openFile(self.io, path, .{});
        defer file.close(self.io);
        const size = (try file.stat(self.io)).size;
        if (size < limit) {
            const buf = try alloc.alloc(u8, @intCast(size));
            errdefer alloc.free(buf);
            // Probe one byte past the measured length without growing the allocation.
            var extra: [1]u8 = undefined;
            const n = try file.readPositional(self.io, &.{ buf, &extra }, 0);
            if (n == size) return buf;
            alloc.free(buf);
        }
        // Short reads and concurrent edits require a bounded streaming read.
        return self.dir.readFileAlloc(self.io, path, alloc, .limited(limit));
    }

    // Mirror expandSource's literal triggers with one search for each bang.
    fn hasExpandableMacro(data: []const u8) bool {
        var pos: usize = 0;
        while (std.mem.indexOfScalarPos(u8, data, pos, '!')) |bang| {
            inline for (.{ "macro_rules", "concat", "stringify", "include_str", "include_bytes" }) |name| {
                if (std.mem.endsWith(u8, data[0..bang], name)) return true;
            }
            pos = bang + 1;
        }
        return false;
    }

    fn parseFile(self: *Batch, idx: usize) !SourceFileRow {
        const path = self.paths[idx];
        var data = self.sources[idx];
        errdefer alloc.free(data);
        if (hasExpandableMacro(data)) {
            const cfg_env = macro.CfgEnv{ .is_test = self.include_tests };
            const rel = std.fs.path.dirname(path) orelse "";
            const base = if (rel.len == 0) self.base_dir else try std.fs.path.join(alloc, &.{ self.base_dir, rel });
            defer if (rel.len != 0) alloc.free(base);
            if (try macro.MacroEngine.expandSource(alloc, data, &cfg_env, .{ .io = self.io, .base_dir = base })) |expanded| {
                alloc.free(data);
                data = expanded;
            }
        }
        var lexed = try lexer.lex(alloc, data);
        errdefer lexed.deinit(alloc);
        const ast = try parser.parse(alloc, data, &lexed.tokens);
        return .{ .path = .empty, .crate_id = NONE, .src = data, .lexed = lexed, .ast = ast, .content_id = cas.hashDomain("blaze.src.v1", data), .owns_src = true, .batch_owned = true };
    }

    fn process(self: *Batch, idx: usize) void {
        if (self.results[idx].failure != null) return;
        self.results[idx].row = self.parseFile(idx) catch |err| {
            self.results[idx].failure = err;
            return;
        };
    }

    fn workItem(self: *Batch, job: usize, _: *pool_api.WorkerCtx) void {
        self.process(self.dispatch_order[job]);
    }

    // A pool has one job slot. Its parking backend must outlive caller-owned Io instances.
    var shared: ?*pool_api.WorkPool = null;
    var mutex: std.Io.Mutex = .init;

    fn load(self: *Batch, i: usize) void {
        self.dispatch_order[i] = i;
        self.sources[i] = self.read(self.paths[i]) catch |err| {
            self.results[i].failure = err;
            self.sources[i] = &.{};
            return;
        };
    }

    fn readItem(self: *Batch, i: usize, _: *pool_api.WorkerCtx) void {
        self.load(i);
    }

    fn dispatch(self: *Batch, pool: *pool_api.WorkPool) void {
        // Schedule parsing by actual bytes read, without a separate metadata pass.
        pool.parallelFor(self.paths.len, self, readItem);
        std.mem.sort(usize, self.dispatch_order, self.sources, struct {
            fn larger(bytes: []const []u8, a: usize, b: usize) bool {
                return bytes[a].len > bytes[b].len;
            }
        }.larger);
        pool.parallelForLpt(self.paths.len, self, workItem);
    }

    fn run(self: *Batch, jobs: u32) !void {
        const n = self.paths.len;
        if (jobs == 1 or n <= 1) {
            for (0..n) |i| {
                self.load(i);
                self.process(i);
            }
            return;
        }
        if (jobs != 0) {
            const pool = try pool_api.WorkPool.initWithArena(alloc, self.io, @min(n, jobs), 0);
            defer pool.deinit();
            return self.dispatch(pool);
        }
        const io = std.Io.Threaded.global_single_threaded.io();
        mutex.lockUncancelable(io);
        defer mutex.unlock(io);
        if (shared == null) shared = try pool_api.WorkPool.initWithArena(alloc, io, 0, 0);
        self.dispatch(shared.?);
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
