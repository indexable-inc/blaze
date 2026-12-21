//! Discover the Blaze sysroot and Rust library independently of the caller's cwd.
const std = @import("std");
const workspace = @import("workspace.zig");
const Workspace = workspace.Workspace;
const Allocator = std.mem.Allocator;
const Io = std.Io;
const path = std.fs.path;

const Tree = enum { sysroot, library };

fn searchParents(gpa: Allocator, io: Io, start: []const u8, tree: Tree) !?[]u8 {
    const absolute = try Io.Dir.cwd().realPathFileAlloc(io, start, gpa);
    defer gpa.free(absolute);
    var dir: []const u8 = absolute;
    while (true) {
        const candidate = try path.join(gpa, &.{ dir, switch (tree) {
            .sysroot => "compiler/sysroot/lib.bl",
            .library => "library",
        } });
        errdefer gpa.free(candidate);
        const found = switch (tree) {
            .sysroot => try workspace.pathExists(io, candidate),
            .library => try isVendoredLibrary(io, candidate),
        };
        if (found) return candidate;
        gpa.free(candidate);
        dir = path.dirname(dir) orelse return null;
    }
}

fn isVendoredLibrary(io: Io, candidate: []const u8) !bool {
    var library = Io.Dir.cwd().openDir(io, candidate, .{}) catch |err| switch (err) {
        error.FileNotFound, error.NotDir => return false,
        else => return err,
    };
    defer library.close(io);
    const config = library.statFile(io, ".cargo/config.toml", .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    const vendor = library.statFile(io, "vendor", .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return config.kind == .file and vendor.kind == .directory;
}

fn discover(gpa: Allocator, io: Io, start_dir: []const u8, tree: Tree) !?[]u8 {
    if (try searchParents(gpa, io, start_dir, tree)) |found| return found;
    const exe_dir = try std.process.executableDirPathAlloc(io, gpa);
    defer gpa.free(exe_dir);
    return searchParents(gpa, io, exe_dir, tree);
}

/// Caller owns the path. An explicit BLAZE_SYSROOT directory or lib.bl
/// takes precedence, and an invalid override is an error.
pub fn locateSysroot(gpa: Allocator, io: Io, start_dir: []const u8) !?[]u8 {
    if (workspace.envVar("BLAZE_SYSROOT")) |value| {
        const file = if (std.mem.eql(u8, path.basename(value), "lib.bl"))
            try gpa.dupe(u8, value)
        else
            try path.join(gpa, &.{ value, "lib.bl" });
        defer gpa.free(file);
        const absolute = try Io.Dir.cwd().realPathFileAlloc(io, file, gpa);
        defer gpa.free(absolute);
        return try gpa.dupe(u8, absolute);
    }
    return discover(gpa, io, start_dir, .sysroot);
}

/// Caller owns the returned library directory.
pub fn locateLibrary(gpa: Allocator, io: Io, start_dir: []const u8) !?[]u8 {
    return discover(gpa, io, start_dir, .library);
}

/// Require direct module edges from lib.bl, so unrelated nested files cannot
/// mask a missing sysroot module.
pub fn verifyModules(ws: *const Workspace) !void {
    if (ws.totalParseErrors() != 0 or ws.totalInvalidTokens() != 0) return error.InvalidSysrootSyntax;
    if (ws.crates.len == 0) return error.MissingSysroot;
    const root = ws.crates.items(.root_file)[0];
    const required = [_][]const u8{ "borrow", "collections", "io", "iter", "sync" };
    var seen: std.StaticBitSet(required.len) = .empty;
    var edges = ws.mod_files.iterator();
    while (edges.next()) |edge| {
        if (edge.key_ptr.* >> 32 != root) continue;
        const child = ws.interner.get(ws.files.items(.path)[edge.value_ptr.*]);
        const base = path.basename(child);
        const name = if (std.mem.eql(u8, base, "mod.bl"))
            path.basename(path.dirname(child) orelse return error.InvalidSysrootPath)
        else
            workspace.sourceStem(base);
        for (required, 0..) |expected, index| {
            if (std.mem.eql(u8, name, expected)) seen.set(index);
        }
    }
    if (seen.count() != required.len) return error.MissingSysrootModule;
}

/// Single-slot snapshot for one compilation session. Borrowed workspaces
/// remain valid until replacement or deinit. Use one allocator throughout.
pub const SysrootCache = struct {
    entry: ?struct { file: [:0]u8, ws: Workspace } = null,

    pub fn deinit(self: *SysrootCache, gpa: Allocator) void {
        if (self.entry) |*entry| {
            entry.ws.deinit(gpa);
            gpa.free(entry.file);
            self.entry = null;
        }
    }

    pub fn load(self: *SysrootCache, gpa: Allocator, io: Io, file: []const u8) !*Workspace {
        const resolved = try Io.Dir.cwd().realPathFileAlloc(io, file, gpa);
        errdefer gpa.free(resolved);
        if (self.entry) |*entry| {
            if (std.mem.eql(u8, resolved, entry.file)) {
                gpa.free(resolved);
                return &entry.ws;
            }
        }
        var ws = try Workspace.loadFromPathWithOptions(gpa, io, resolved, .{});
        errdefer ws.deinit(gpa);
        try verifyModules(&ws);
        self.deinit(gpa);
        self.entry = .{ .file = resolved, .ws = ws };
        return &self.entry.?.ws;
    }
};
