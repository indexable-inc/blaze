const std = @import("std");
const Allocator = std.mem.Allocator;
const os_fast = @import("../../store/os_fast.zig");
const cas = @import("../../cas.zig");
const parser = @import("../../front/parser/mod.zig");
const manifest = @import("../../front/manifest.zig");
const macro = @import("../../front/macro/mod.zig");
const lang = @import("../../lang/mod.zig");
const CrateId = @import("mod.zig").CrateId;
const FileId = @import("mod.zig").FileId;
const NONE = @import("mod.zig").NONE;
const Workspace = @import("mod.zig").Workspace;
const lexer = @import("../../front/lexer.zig");

/// Workspace keys use Cargo's '/' separator, including for paths obtained
/// from a Windows directory walk. On POSIX a backslash is a filename byte.
pub fn logicalPath(path: []u8) []u8 {
    if (std.fs.path.sep == '\\') std.mem.replaceScalar(u8, path, '\\', '/');
    return path;
}

pub fn sourcePath(arena: Allocator, path: []const u8) ![]const u8 {
    if (std.fs.path.sep != '\\' or std.mem.findScalar(u8, path, '\\') == null) return path;
    return logicalPath(try arena.dupe(u8, path));
}

pub fn resolvePath(a: Allocator, parts: []const []const u8) ![]u8 {
    return logicalPath(try std.fs.path.resolveAlloc(a, parts));
}

// Indexed and late discovery retain the keyword for malformed declarations.
// The parallel disk walk skips them.
pub fn moduleName(ast: *const parser.Ast, lexed: *const lexer.LexResult, src: []const u8, node: parser.NodeIndex, tests: bool, missing: enum { skip, keyword }) ?[]const u8 {
    if (ast.nodes.items(.tag)[node] != .item_mod or ast.nodes.items(.rhs)[node] != parser.null_node) return null;
    if (ast.cfg_disabled_nodes.contains(node) or (!tests and ast.cfg_test_nodes.contains(node))) return null;
    const kw = ast.nodes.items(.main_tok)[node];
    const tok = if (kw + 1 < lexed.tokens.len) kw + 1 else switch (missing) {
        .skip => return null,
        .keyword => kw,
    };
    const name = lexed.slice(src, tok);
    return if (name.len == 0) null else name;
}
pub const Located = struct { path: []u8, size: u64 };
pub fn locate(a: Allocator, io: std.Io, dir: []const u8, base: []const u8, root: bool, name: []const u8) !?Located {
    const rust = [_][]const u8{ ".rs", "/mod.rs", ".bl", "/mod.bl" };
    const suffixes = if (std.mem.endsWith(u8, base, ".rs")) rust else module_suffixes;
    for (suffixes) |suffix| {
        for ([_]bool{ true, false }) |nested| {
            if (nested and (root or isDirRoot(base))) continue;
            const path = if (nested) try std.fmt.allocPrint(a, "{s}/{s}/{s}{s}", .{ dir, sourceStem(base), name, suffix }) else try std.fmt.allocPrint(a, "{s}/{s}{s}", .{ dir, name, suffix });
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
    const root = if (self.crates.len == 0) 0 else self.crates.items(.root_file)[crate_id];
    const recursion_limit = try @import("expansion.zig").rootLimit(self, alloc, root);
    var row = try @import("batch.zig").parseDisk(.{ .alloc = alloc, .io = io, .ws = self, .owner = crate_id, .edition = self.crateEdition(crate_id), .path = file_path, .cfg = &cfg_env, .limit = recursion_limit });
    const file_id: FileId = @intCast(self.files.len);
    row.path = try self.interner.intern(gpa, file_path);
    try self.files.append(gpa, row);

    try loadDiskChildren(self, gpa, io, file_id, is_crate_root, depth, cfg_env);
    return file_id;
}

pub fn loadDiskChildren(self: *Workspace, gpa: Allocator, io: std.Io, file_id: FileId, is_crate_root: bool, depth: u32, cfg_env: macro.CfgEnv) anyerror!void {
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
        for (f_ast.rootItems()) |node| {
            const name = moduleName(f_ast, f_lexed, f_src, node, self.include_tests, .keyword) orelse continue;
            if (self.lookupModFile(file_id, node) == null) try pending.append(gpa, .{ .node = node, .name = name });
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
            try resolvePath(gpa, &.{ parent_dir, path })
        else
            (try locate(gpa, io, parent_dir, base_name, is_dir_root, pm.name) orelse continue).path;
        defer gpa.free(mod_path);
        const child_fid = try loadDiskFileAndMods(self, gpa, io, crate_id, mod_path, false, depth + 1, cfg_env);
        try self.mod_files.put(gpa, (@as(u64, file_id) << 32) | @as(u64, pm.node), child_fid);
    }
}

pub const MemberMeta = struct { cfg: macro.CfgEnv, edition: []const u8, prefix: []const u8, crate_id: CrateId, lib_path: ?[]const u8, has_macros: bool = false, recursion_limit: ?u32 = null };
pub fn linkBatchChildren(ws: *Workspace, gpa: Allocator, tmp: Allocator, fid: FileId, by_sym: []const FileId) !void {
    const rel = ws.interner.get(ws.files.items(.path)[fid]);
    const f_ast = &ws.files.items(.ast)[fid];
    const f_lexed = &ws.files.items(.lexed)[fid];
    const f_src = ws.files.items(.src)[fid];
    const base_name = std.fs.path.basename(rel);
    const cid = ws.files.items(.crate_id)[fid];
    const is_dir_root = ws.crates.items(.root_file)[cid] == fid or isDirRoot(base_name);
    const stem = sourceStem(base_name);

    for (f_ast.rootItems()) |node| {
        const mod_name = moduleName(f_ast, f_lexed, f_src, node, ws.include_tests, .keyword) orelse continue;
        if (ws.lookupModFile(fid, node) != null) continue;
        var buf: [std.Io.Dir.max_path_bytes]u8 = undefined;
        const prefix = rel[0 .. rel.len - base_name.len];
        const child_fid: ?FileId = blk: {
            if (f_ast.module_paths.get(node)) |override| {
                const path = try resolvePath(tmp, &.{ prefix, override });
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
pub fn matchOwningCrate(rel_path: []const u8, members: []const MemberMeta) CrateId {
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

pub fn isIgnoredDir(name: []const u8) bool {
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

pub fn isRootName(base: []const u8) bool {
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

pub fn readFileAnyPath(gpa: Allocator, io: std.Io, path: []const u8) ![]u8 {
    return std.Io.Dir.cwd().readFileAlloc(io, path, gpa, .limited(32 * 1024 * 1024));
}

pub fn openDirAnyPath(io: std.Io, path: []const u8, opts: std.Io.Dir.OpenOptions) !std.Io.Dir {
    if (std.fs.path.isAbsolute(path)) {
        return std.Io.Dir.openDirAbsolute(io, path, opts);
    }
    return std.Io.Dir.cwd().openDir(io, path, opts);
}

const limit = 32 * 1024 * 1024;

pub fn sourceStamp(stat: std.Io.File.Stat) cas.ContentId {
    return stampFields(stat.inode, stat.size, stat.mtime.nanoseconds, stat.ctime.nanoseconds);
}

pub fn stampFields(inode: std.Io.File.INode, size: u64, mtime: i128, ctime: i128) cas.ContentId {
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

pub fn excluded(root: *const manifest.Manifest, path: []const u8) bool {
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
