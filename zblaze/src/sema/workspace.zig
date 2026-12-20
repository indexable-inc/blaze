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

pub const Workspace = struct {
    interner: cas.StringInterner,
    crates: std.MultiArrayList(CrateRow) = .{},
    files: std.MultiArrayList(SourceFileRow) = .{},
    crate_deps: std.ArrayListUnmanaged(SymId) = .empty,
    /// Deduplicated transitive sysroot flags: [0] = core, [1] = alloc, [2] = std.
    sysroot_present: [3]bool = .{ false, false, false },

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
        self.interner.deinit(gpa);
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

        var lexed = try lexer.lex(gpa, src);
        var committed = false;
        errdefer if (!committed) lexed.deinit(gpa);
        var ast = try parser.parse(gpa, src, &lexed.tokens);
        errdefer if (!committed) ast.deinit(gpa);

        const tier = detectSysrootTier(&ast.summary);
        ws.recordSysrootTier(tier);

        const name_sym = try ws.interner.intern(gpa, crate_name);
        const ed_sym = try ws.interner.intern(gpa, "2024");
        const path_sym = try ws.interner.intern(gpa, "<memory>");
        const content_id = cas.hashDomain("zblaze.src.v1", src);

        try ws.files.append(gpa, .{
            .path = path_sym,
            .crate_id = 0,
            .src = src,
            .lexed = lexed,
            .ast = ast,
            .content_id = content_id,
            .owns_src = false,
        });
        committed = true;

        try ws.crates.append(gpa, .{
            .name = name_sym,
            .edition = ed_sym,
            .sysroot_tier = tier,
            .root_file = 0,
            .file_start = 0,
            .file_len = 1,
            .dep_start = 0,
            .dep_len = 0,
        });

        return ws;
    }

    /// Loads either a single `.rs` source file OR a Cargo workspace/crate directory.
    pub fn loadFromPath(gpa: Allocator, io: std.Io, path: []const u8) !Workspace {
        if (std.mem.endsWith(u8, path, ".rs")) {
            return loadSingleFile(gpa, io, path);
        }
        return loadWorkspaceDir(gpa, io, path);
    }

    fn loadSingleFile(gpa: Allocator, io: std.Io, path: []const u8) !Workspace {
        var ws = Workspace{
            .interner = try cas.StringInterner.init(gpa),
        };
        errdefer ws.deinit(gpa);

        const data = try readFileAnyPath(gpa, io, path);
        var committed = false;
        errdefer if (!committed) gpa.free(data);

        var lexed = try lexer.lex(gpa, data);
        errdefer if (!committed) lexed.deinit(gpa);
        var ast = try parser.parse(gpa, data, &lexed.tokens);
        errdefer if (!committed) ast.deinit(gpa);

        const tier = detectSysrootTier(&ast.summary);
        ws.recordSysrootTier(tier);

        const base = std.fs.path.basename(path);
        const stem = if (std.mem.endsWith(u8, base, ".rs")) base[0 .. base.len - 3] else base;
        const name_sym = try ws.interner.intern(gpa, stem);
        const ed_sym = try ws.interner.intern(gpa, "2024");
        const path_sym = try ws.interner.intern(gpa, path);
        const content_id = cas.hashDomain("zblaze.src.v1", data);

        try ws.files.append(gpa, .{
            .path = path_sym,
            .crate_id = 0,
            .src = data,
            .lexed = lexed,
            .ast = ast,
            .content_id = content_id,
            .owns_src = true,
        });
        committed = true;

        try ws.crates.append(gpa, .{
            .name = name_sym,
            .edition = ed_sym,
            .sysroot_tier = tier,
            .root_file = 0,
            .file_start = 0,
            .file_len = 1,
            .dep_start = 0,
            .dep_len = 0,
        });

        return ws;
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
