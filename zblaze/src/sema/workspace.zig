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
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser.zig");
const manifest = @import("../front/manifest.zig");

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
};

pub const DepSpec = struct {
    name: []const u8,
    path: []const u8,
};

pub const LoadOptions = struct {
    deps: []const DepSpec = &.{},
    include_tests: bool = false,
};

pub const Workspace = struct {
    interner: cas.StringInterner,
    crates: std.MultiArrayList(CrateRow) = .{},
    files: std.MultiArrayList(SourceFileRow) = .{},
    crate_deps: std.ArrayListUnmanaged(SymId) = .empty,
    /// Maps `(@as(u64, parent_file_id) << 32) | mod_node_index` -> child `FileId` for out-of-line `mod foo;`.
    mod_files: std.AutoHashMapUnmanaged(u64, FileId) = .empty,
    /// Deduplicated transitive sysroot flags: [0] = core, [1] = alloc, [2] = std.
    sysroot_present: [3]bool = .{ false, false, false },
    include_tests: bool = false,

    pub fn deinit(self: *Workspace, gpa: Allocator) void {
        const srcs = self.files.items(.src);
        const lexeds = self.files.items(.lexed);
        const asts = self.files.items(.ast);
        const owns = self.files.items(.owns_src);
        for (0..self.files.len) |i| {
            asts[i].deinit(gpa);
            lexeds[i].deinit(gpa);
            if (owns[i]) gpa.free(srcs[i]);
        }
        self.files.deinit(gpa);
        self.crates.deinit(gpa);
        self.crate_deps.deinit(gpa);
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
        var ws = Workspace{
            .interner = try cas.StringInterner.init(gpa),
        };
        errdefer ws.deinit(gpa);
        try ws.addInMemoryCrate(gpa, crate_name, src);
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
        var ws = Workspace{
            .interner = try cas.StringInterner.init(gpa),
            .include_tests = opts.include_tests,
        };
        errdefer ws.deinit(gpa);
        try ws.addInMemoryCrate(gpa, crate_name, src);
        for (opts.deps) |dep| {
            try ws.addDepCrate(gpa, io, dep.name, dep.path);
        }
        return ws;
    }

    fn addInMemoryCrate(self: *Workspace, gpa: Allocator, crate_name: []const u8, src: []const u8) !void {
        var lexed = try lexer.lex(gpa, src);
        var committed = false;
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
        const content_id = cas.hashDomain("zblaze.src.v1", src);

        try self.files.append(gpa, .{
            .path = path_sym,
            .crate_id = crate_id,
            .src = src,
            .lexed = lexed,
            .ast = ast,
            .content_id = content_id,
            .owns_src = false,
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
            var ws = Workspace{
                .interner = try cas.StringInterner.init(gpa),
                .include_tests = opts.include_tests,
            };
            errdefer ws.deinit(gpa);

            const base = std.fs.path.basename(path);
            const stem = if (std.mem.endsWith(u8, base, ".rs")) base[0 .. base.len - 3] else base;
            try ws.addDiskCrate(gpa, io, stem, path);
            for (opts.deps) |dep| {
                try ws.addDepCrate(gpa, io, dep.name, dep.path);
            }
            return ws;
        }
        var ws = try loadWorkspaceDir(gpa, io, path);
        errdefer ws.deinit(gpa);
        ws.include_tests = opts.include_tests;
        for (opts.deps) |dep| {
            try ws.addDepCrate(gpa, io, dep.name, dep.path);
        }
        return ws;
    }

    fn addDepCrate(self: *Workspace, gpa: Allocator, io: std.Io, dep_name: []const u8, dep_path: []const u8) !void {
        const dep_sym = try self.interner.intern(gpa, dep_name);
        try self.crate_deps.append(gpa, dep_sym);
        if (self.crates.len > 0) {
            self.crates.items(.dep_len)[0] += 1;
        }
        try self.addDiskCrate(gpa, io, dep_name, dep_path);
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
        const data = try readFileAnyPath(gpa, io, file_path);
        var committed = false;
        errdefer if (!committed) gpa.free(data);

        var lexed = try lexer.lex(gpa, data);
        errdefer if (!committed) lexed.deinit(gpa);
        var ast = try parser.parse(gpa, data, &lexed.tokens);
        errdefer if (!committed) ast.deinit(gpa);

        const file_id: FileId = @intCast(self.files.len);
        const path_sym = try self.interner.intern(gpa, file_path);
        const content_id = cas.hashDomain("zblaze.src.v1", data);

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

    const MemberMeta = struct {
        prefix: []u8,
        name: []u8,
        edition: []u8,
        crate_id: CrateId,
    };

    fn loadWorkspaceDir(gpa: Allocator, io: std.Io, dir_path: []const u8) !Workspace {
        var ws = Workspace{
            .interner = try cas.StringInterner.initCapacity(gpa, 4096, 65536),
        };
        errdefer ws.deinit(gpa);

        var dir = try openDirAnyPath(io, dir_path, .{ .iterate = true });
        defer dir.close(io);

        var members: std.ArrayListUnmanaged(MemberMeta) = .empty;
        defer {
            for (members.items) |m| {
                gpa.free(m.prefix);
                gpa.free(m.name);
                gpa.free(m.edition);
            }
            members.deinit(gpa);
        }

        // Parse root Cargo.toml if present to discover workspace crates & dependency edges.
        if (dir.readFileAlloc(io, "Cargo.toml", gpa, .limited(4 * 1024 * 1024))) |root_toml| {
            defer gpa.free(root_toml);
            var root_m = try manifest.parse(gpa, root_toml);
            defer root_m.deinit(gpa);

            const ws_ed = root_m.workspace_edition orelse "2021";

            // Register root package if present.
            if (root_m.package.name.len > 0) {
                const dep_start: u32 = @intCast(ws.crate_deps.items.len);
                for (root_m.dependencies.items) |dep| {
                    const dep_sym = try ws.interner.intern(gpa, dep.name);
                    try ws.crate_deps.append(gpa, dep_sym);
                }
                const dep_len: u32 = @intCast(ws.crate_deps.items.len - dep_start);
                const crate_id: CrateId = @intCast(ws.crates.len);
                const pkg_ed = if (root_m.package.edition.len > 0) root_m.package.edition else ws_ed;
                try ws.crates.append(gpa, .{
                    .name = try ws.interner.intern(gpa, root_m.package.name),
                    .edition = try ws.interner.intern(gpa, pkg_ed),
                    .sysroot_tier = .std,
                    .root_file = NONE,
                    .file_start = 0,
                    .file_len = 0,
                    .dep_start = dep_start,
                    .dep_len = dep_len,
                });
                try members.append(gpa, .{
                    .prefix = try gpa.dupe(u8, ""),
                    .name = try gpa.dupe(u8, root_m.package.name),
                    .edition = try gpa.dupe(u8, pkg_ed),
                    .crate_id = crate_id,
                });
            }

            // Register workspace member crates from their own `Cargo.toml`.
            for (root_m.workspace_members.items) |member_rel| {
                const toml_rel = try std.fmt.allocPrint(gpa, "{s}/Cargo.toml", .{member_rel});
                defer gpa.free(toml_rel);
                const sub_toml = dir.readFileAlloc(io, toml_rel, gpa, .limited(2 * 1024 * 1024)) catch continue;
                defer gpa.free(sub_toml);
                var sub_m = try manifest.parse(gpa, sub_toml);
                defer sub_m.deinit(gpa);

                const dep_start: u32 = @intCast(ws.crate_deps.items.len);
                for (sub_m.dependencies.items) |dep| {
                    const dep_sym = try ws.interner.intern(gpa, dep.name);
                    try ws.crate_deps.append(gpa, dep_sym);
                }
                const dep_len: u32 = @intCast(ws.crate_deps.items.len - dep_start);
                const cname = if (sub_m.package.name.len > 0) sub_m.package.name else member_rel;
                const ced = if (sub_m.package.edition.len > 0) sub_m.package.edition else ws_ed;
                const crate_id: CrateId = @intCast(ws.crates.len);
                try ws.crates.append(gpa, .{
                    .name = try ws.interner.intern(gpa, cname),
                    .edition = try ws.interner.intern(gpa, ced),
                    .sysroot_tier = .std,
                    .root_file = NONE,
                    .file_start = 0,
                    .file_len = 0,
                    .dep_start = dep_start,
                    .dep_len = dep_len,
                });
                try members.append(gpa, .{
                    .prefix = try gpa.dupe(u8, member_rel),
                    .name = try gpa.dupe(u8, cname),
                    .edition = try gpa.dupe(u8, ced),
                    .crate_id = crate_id,
                });
            }
        } else |_| {}

        // Ensure at least one default crate exists if no Cargo.toml was found.
        if (ws.crates.len == 0) {
            const base = std.fs.path.basename(dir_path);
            try ws.crates.append(gpa, .{
                .name = try ws.interner.intern(gpa, if (base.len > 0) base else "crate"),
                .edition = try ws.interner.intern(gpa, "2024"),
                .sysroot_tier = .std,
                .root_file = NONE,
                .file_start = 0,
                .file_len = 0,
                .dep_start = 0,
                .dep_len = 0,
            });
        }

        // Collect all `.rs` file paths under `dir_path` (excluding `target/`, `.git/`, `zig-out/`).
        var rel_paths: std.ArrayListUnmanaged([]u8) = .empty;
        defer {
            for (rel_paths.items) |p| gpa.free(p);
            rel_paths.deinit(gpa);
        }

        var walker = try dir.walk(gpa);
        defer walker.deinit();
        while (try walker.next(io)) |entry| {
            if (entry.kind != .file) continue;
            if (!std.mem.endsWith(u8, entry.basename, ".rs")) continue;
            if (isIgnoredPath(entry.path)) continue;
            try rel_paths.append(gpa, try gpa.dupe(u8, entry.path));
        }

        // Sort file paths deterministically so Crate/FileIds are reproducible.
        std.mem.sort([]u8, rel_paths.items, {}, struct {
            fn lessThan(_: void, a: []u8, b: []u8) bool {
                return std.mem.lessThan(u8, a, b);
            }
        }.lessThan);

        try ws.files.ensureTotalCapacity(gpa, rel_paths.items.len);

        // Track detected minimum sysroot tier per crate (starts as no_core if crate has a root file with no_core/no_std).
        const crate_has_root = try gpa.alloc(bool, ws.crates.len);
        defer gpa.free(crate_has_root);
        @memset(crate_has_root, false);

        for (rel_paths.items) |rel| {
            const data = try dir.readFileAlloc(io, rel, gpa, .limited(32 * 1024 * 1024));
            var committed = false;
            errdefer if (!committed) gpa.free(data);

            var lexed = try lexer.lex(gpa, data);
            errdefer if (!committed) lexed.deinit(gpa);
            var ast = try parser.parse(gpa, data, &lexed.tokens);
            errdefer if (!committed) ast.deinit(gpa);

            const crate_id = matchOwningCrate(rel, members.items);
            const file_id: FileId = @intCast(ws.files.len);
            const path_sym = try ws.interner.intern(gpa, rel);
            const content_id = cas.hashDomain("zblaze.src.v1", data);

            const is_root_file = std.mem.endsWith(u8, rel, "/lib.rs") or
                std.mem.endsWith(u8, rel, "/main.rs") or
                std.mem.eql(u8, rel, "lib.rs") or
                std.mem.eql(u8, rel, "main.rs");

            if (is_root_file and !crate_has_root[crate_id]) {
                crate_has_root[crate_id] = true;
                ws.crates.items(.root_file)[crate_id] = file_id;
                const tier = detectSysrootTier(&ast.summary);
                ws.crates.items(.sysroot_tier)[crate_id] = tier;
            }
            ws.crates.items(.file_len)[crate_id] += 1;

            try ws.files.append(gpa, .{
                .path = path_sym,
                .crate_id = crate_id,
                .src = data,
                .lexed = lexed,
                .ast = ast,
                .content_id = content_id,
                .owns_src = true,
            });
            committed = true;
        }

        // Compute minimal transitive sysroot closure across all active crates.
        const tiers = ws.crates.items(.sysroot_tier);
        const file_lens = ws.crates.items(.file_len);
        for (0..ws.crates.len) |ci| {
            if (file_lens[ci] > 0) {
                ws.recordSysrootTier(tiers[ci]);
            }
        }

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

fn isIgnoredPath(path: []const u8) bool {
    var it = std.mem.splitScalar(u8, path, '/');
    while (it.next()) |seg| {
        if (std.mem.eql(u8, seg, ".git") or
            std.mem.eql(u8, seg, "target") or
            std.mem.eql(u8, seg, "zig-out") or
            std.mem.eql(u8, seg, ".zig-cache"))
        {
            return true;
        }
    }
    return false;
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
    if (std.fs.path.isAbsolute(path)) {
        const dir_name = std.fs.path.dirname(path) orelse "/";
        const base = std.fs.path.basename(path);
        var dir = try std.Io.Dir.openDirAbsolute(io, dir_name, .{});
        defer dir.close(io);
        return dir.readFileAlloc(io, base, gpa, .limited(32 * 1024 * 1024));
    }
    return std.Io.Dir.cwd().readFileAlloc(io, path, gpa, .limited(32 * 1024 * 1024));
}

fn openDirAnyPath(io: std.Io, path: []const u8, opts: std.Io.Dir.OpenOptions) !std.Io.Dir {
    if (std.fs.path.isAbsolute(path)) {
        return std.Io.Dir.openDirAbsolute(io, path, opts);
    }
    return std.Io.Dir.cwd().openDir(io, path, opts);
}
