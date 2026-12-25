//! The Zig files a run reads: parsed once, held for the whole run. Files outside
//! the converted tree (the Zig standard library) are read on demand for types only.
const std = @import("std");
pub const Ast = std.zig.Ast;
pub const Node = Ast.Node;
const A = std.mem.Allocator;
const Io = std.Io;
const fs = std.fs;
const mem = std.mem;

pub const File = struct {
    /// Path as given by the walk, `/` separated, relative to `root`; library files are absolute.
    path: []const u8,
    tree: Ast,
    /// Converted and scored. False for the standard library.
    ours: bool,
    /// `crate::a::b`, empty for the crate root and for library files.
    module: []const u8 = "",

    pub fn line(self: *const File, at: Ast.TokenIndex) usize {
        const start = self.tree.tokenStart(at);
        return mem.count(u8, self.tree.source[0..start], "\n") + 1;
    }

    pub fn text(self: *const File, node: Node.Index) []const u8 {
        return self.tree.getNodeSource(node);
    }

    pub fn token(self: *const File, index: Ast.TokenIndex) []const u8 {
        return self.tree.tokenSlice(index);
    }
};

pub const Program = struct {
    a: A,
    io: Io,
    root: []const u8,
    lib: []const u8,
    files: std.ArrayList(*File) = .empty,
    by_path: std.StringHashMapUnmanaged(*File) = .empty,

    /// Reads `path`: one file, or every `.zig` file below a directory, in path order.
    pub fn open(a: A, io: Io, path: []const u8, lib: []const u8) !Program {
        var self: Program = .{ .a = a, .io = io, .root = path, .lib = lib };
        if (mem.endsWith(u8, path, ".zig")) {
            self.root = fs.path.dirname(path) orelse ".";
            _ = try self.load(fs.path.basename(path), true);
            return self;
        }
        var dir = try Io.Dir.cwd().openDir(io, path, .{ .iterate = true });
        defer dir.close(io);
        var names: std.ArrayList([]const u8) = .empty;
        var walk = try dir.walk(a);
        defer walk.deinit();
        while (try walk.next(io)) |entry| {
            if (entry.kind == .file and mem.endsWith(u8, entry.path, ".zig"))
                try names.append(a, try mem.replaceOwned(u8, a, entry.path, "\\", "/"));
        }
        mem.sort([]const u8, names.items, {}, struct {
            fn less(_: void, l: []const u8, r: []const u8) bool {
                return mem.lessThan(u8, l, r);
            }
        }.less);
        for (names.items) |name| _ = try self.load(name, true);
        return self;
    }

    /// Null when there is no such file or it does not parse.
    pub fn load(self: *Program, path: []const u8, ours: bool) A.Error!?*File {
        if (self.by_path.get(path)) |file| return file;
        const a = self.a;
        const full = if (ours) try fs.path.join(a, &.{ self.root, path }) else path;
        const source = Io.Dir.cwd().readFileAllocOptions(
            self.io,
            full,
            a,
            .limited(1 << 28),
            .of(u8),
            0,
        ) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null,
        };
        const tree = try Ast.parse(a, source, .{});
        if (tree.errors.len != 0) return null;
        const file = try a.create(File);
        file.* = .{ .path = try a.dupe(u8, path), .tree = tree, .ours = ours };
        try self.by_path.put(a, file.path, file);
        if (ours) try self.files.append(a, file);
        return file;
    }

    /// The file `@import(name)` in `from` means, or null (a module, a missing file).
    pub fn import(self: *Program, from: *const File, name: []const u8) A.Error!?*File {
        const a = self.a;
        if (mem.eql(u8, name, "std")) return self.load(try fs.path.join(a, &.{ self.lib, "std/std.zig" }), false);
        if (!mem.endsWith(u8, name, ".zig")) return null;
        const dir = fs.path.dirname(from.path) orelse "";
        const path = try fs.path.resolvePosix(a, &.{ dir, name });
        return self.load(path, from.ours);
    }
};
