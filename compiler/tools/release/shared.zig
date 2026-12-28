//! The standard library's source as files: read from an archive or a folder, changed by `library.patch`, and packed.
const std = @import("std");
const builtin = @import("builtin");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const cwd = Io.Dir.cwd;
const flate = std.compress.flate;
const print = std.debug.print;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const process = std.process;
const testing = std.testing;
const ArrayList = std.ArrayList;

pub const digest_mark = "DIGEST";
pub const library_name = "library";

pub const File = struct { bytes: S, executable: bool = false };
pub const Files = std.array_hash_map.String(File);

pub fn sha256(bytes: S) [64]u8 {
    var digest: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
    return fmt.bytesToHex(digest, .lower);
}

/// The files below `prefix`, by their path in it.
pub fn unpack(a: A, reader: *Io.Reader, prefix: S) !Files {
    var files: Files = .empty;
    var name: [4096]u8 = undefined;
    var link: [4096]u8 = undefined;
    var it: std.tar.Iterator = .init(reader, .{ .file_name_buffer = &name, .link_name_buffer = &link });
    while (try it.next()) |entry| {
        const path = mem.cutPrefix(u8, entry.name, prefix) orelse continue;
        switch (entry.kind) {
            .directory => {},
            .sym_link => {
                if (!builtin.is_test) print("{s} is a link.\n", .{path});
                return error.LinkInLibrary;
            },
            .file => {
                var body: Io.Writer.Allocating = .init(a);
                try it.streamRemaining(entry, &body.writer);
                try files.put(a, try a.dupe(u8, path), .{
                    .bytes = body.written(),
                    .executable = entry.mode & 0o100 != 0,
                });
            },
        }
    }
    return files;
}

fn unfit(path: S, line: usize) error{PatchDoesNotFit} {
    if (!builtin.is_test) print("The patch does not fit {s}:{d}.\n", .{ path, line });
    return error.PatchDoesNotFit;
}

/// Says which change is refused, as a path or as git's lines about it.
pub fn unsupported(change: S, why: S) error{UnsupportedLibraryPatch} {
    if (!builtin.is_test) print("The library's patch cannot carry this change: {s}\n{s}\n", .{ change, why });
    return error.UnsupportedLibraryPatch;
}

/// Applies a patch of git. What this reader would skip without a word is an error, and so is a conflict marker: it is
/// text like any other, so that no comparison of the result finds it.
pub fn patch(a: A, files: *Files, text: S) !void {
    var lines = mem.splitScalar(u8, text, '\n');
    var change: S = "";
    var path: S = "";
    var old = mem.splitScalar(u8, "", '\n');
    var at: usize = 1;
    var out: ArrayList(u8) = .empty;
    var kept = false;
    while (true) {
        const line = lines.next();
        if (line == null or mem.startsWith(u8, line.?, "diff --git ")) {
            if (path.len != 0) {
                if (old.index) |_| try out.appendSlice(a, old.rest());
                const executable = if (files.get(path)) |f| f.executable else false;
                try files.put(a, path, .{ .bytes = try out.toOwnedSlice(a), .executable = executable });
            }
            path = "";
            change = line orelse return;
        } else if (path.len == 0 and mem.startsWith(u8, line.?, "+++ b/")) {
            path = line.?["+++ b/".len..];
            old = mem.splitScalar(u8, if (files.get(path)) |f| f.bytes else "", '\n');
            at = 1;
        } else if (mem.cutPrefix(u8, line.?, "@@ -")) |hunk| {
            const start = try fmt.parseInt(
                usize,
                hunk[0 .. mem.findAny(u8, hunk, ", ") orelse return error.BadPatch],
                10,
            );
            while (at < start) : (at += 1) try out.print(a, "{s}\n", .{old.next() orelse return unfit(path, at)});
        } else if (path.len == 0 or line.?.len == 0) {
            // What git says about the file, or the end of the patch.
            for ([_]S{ "+++ /dev/null", "rename ", "Binary files " }) |skipped| {
                if (mem.startsWith(u8, line.?, skipped)) return unsupported(change, line.?);
            }
        } else switch (line.?[0]) {
            '+' => {
                if (mem.startsWith(u8, line.?, "+<<<<<<<")) return unsupported(change, line.?);
                try out.print(a, "{s}\n", .{line.?[1..]});
                kept = true;
            },
            ' ', '-' => {
                const same = old.next() orelse return unfit(path, at);
                if (!mem.eql(u8, same, line.?[1..])) return unfit(path, at);
                kept = line.?[0] == ' ';
                if (kept) try out.print(a, "{s}\n", .{same});
                at += 1;
            },
            // The line before this one ends its file without a newline.
            '\\' => if (kept) {
                out.items.len -= 1;
            },
            else => return error.BadPatch,
        }
    }
}

const ByPath = struct {
    keys: []const S,

    pub fn lessThan(s: ByPath, x: usize, y: usize) bool {
        return mem.lessThan(u8, s.keys[x], s.keys[y]);
    }
};

/// The files in one folder, in the order of their paths, and without a time or an owner.
pub fn pack(a: A, files: *Files, folder: S) !S {
    files.sort(ByPath{ .keys = files.keys() });
    var out: Io.Writer.Allocating = try .initCapacity(a, 1 << 20);
    const window = try a.alloc(u8, flate.max_window_len);
    var gzip: flate.Compress = try .init(&out.writer, window, .gzip, .best);
    var tar: std.tar.Writer = .{ .underlying_writer = &gzip.writer };
    try tar.writeDir(folder, .{ .mode = 0o755 });
    var made: std.array_hash_map.String(void) = .empty;
    for (files.keys(), files.values()) |path, file| {
        for (path, 0..) |c, i| {
            if (c == '/' and !(try made.getOrPut(a, path[0..i])).found_existing) {
                try tar.writeDir(try mem.concat(a, u8, &.{ folder, "/", path[0..i] }), .{ .mode = 0o755 });
            }
        }
        try tar.writeFileBytes(try mem.concat(a, u8, &.{ folder, "/", path }), file.bytes, .{
            .mode = if (file.executable) 0o755 else 0o644,
        });
    }
    try tar.finishPedantically();
    try gzip.finish();
    return out.written();
}

/// What `DIGEST` must say: the patch is all that changes the library, and `DIGEST` is its first file.
pub fn libraryDigest(text: S) ![64]u8 {
    const next = mem.findPos(u8, text, 1, "diff --git ") orelse return error.BadPatch;
    if (mem.find(u8, text[0..next], "\n+++ b/DIGEST\n") == null) return error.LibraryHasNoDigest;
    return sha256(text[next..]);
}

/// The archive says which files are executable, and Windows keeps no such bit.
pub const keeps_executable_bit = builtin.os.tag != .windows;

/// The files of a patched library on this disk.
pub fn libraryFiles(a: A, io: Io, from: S, expected: S) !Files {
    if (!keeps_executable_bit) return error.NoExecutableBit;
    var files: Files = .empty;
    var dir = try cwd().openDir(io, from, .{ .iterate = true });
    defer dir.close(io);
    const digest = mem.trim(u8, try dir.readFileAlloc(io, digest_mark, a, .limited(256)), " \n");
    if (!mem.eql(u8, digest, expected)) return error.WrongLibrary;
    var it = try dir.walk(a);
    defer it.deinit();
    while (try it.next(io)) |e| switch (e.kind) {
        .directory => {},
        .file => {
            const mode = (try e.dir.statFile(io, e.basename, .{})).permissions.toMode();
            try files.put(a, try a.dupe(u8, e.path), .{
                .bytes = try e.dir.readFileAlloc(io, e.basename, a, .unlimited),
                .executable = mode & 0o100 != 0,
            });
        },
        else => return error.LinkInLibrary,
    };
    return files;
}

/// The checksum of the archive that `library` makes of them, without a download.
pub fn librarySum(a: A, files: *Files) ![64]u8 {
    return sha256(try pack(a, files, library_name));
}

pub fn put(a: A, io: Io, to: S, name: S, text: S) !void {
    try cwd().writeFile(io, .{ .sub_path = try fs.path.join(a, &.{ to, name }), .data = text });
}

pub fn passes(ran: process.RunResult) bool {
    return ran.term == .exited and ran.term.exited == 0;
}

test "release: a patch must match the upstream source and say nothing that its reader skips" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const text =
        "diff --git a/x b/x\n--- a/x\n+++ b/x\n@@ -2,2 +2,3 @@ f\n two\n+new\n three\ndiff --git a/y b/y\n--- /dev/null\n+++ b/y\n@@ -0,0 +1 @@\n+all\n";
    var files: Files = .empty;
    try files.put(a, "x", .{ .bytes = "one\ntwo\nthree\nfour\n" });
    try patch(a, &files, text);
    try t.expectEqualStrings("one\ntwo\nnew\nthree\nfour\n", files.get("x").?.bytes);
    try t.expectEqualStrings("all\n", files.get("y").?.bytes);
    try t.expectError(error.PatchDoesNotFit, patch(a, &files, text));
    const replace = "diff --git a/x b/x\n--- a/x\n+++ b/x\n@@ -2,2 +2 @@\n-two\n-new\n+changed\n";
    try patch(a, &files, replace);
    try t.expectEqualStrings("one\nchanged\nthree\nfour\n", files.get("x").?.bytes);
    try t.expectError(error.PatchDoesNotFit, patch(a, &files, replace));
    try files.put(a, "x", .{ .bytes = "one\ntwo\nthree", .executable = true });
    try patch(
        a,
        &files,
        "diff --git a/x b/x\n--- a/x\n+++ b/x\n@@ -1,3 +1,2 @@\n-one\n two\n three\n\\ No newline at end of file\n",
    );
    try t.expectEqualStrings("two\nthree", files.get("x").?.bytes);
    try t.expect(files.get("x").?.executable);
    try patch(
        a,
        &files,
        "diff --git a/x b/x\n--- a/x\n+++ b/x\n@@ -2 +2 @@\n-three\n\\ No newline at end of file\n+three\n",
    );
    try t.expectEqualStrings("two\nthree\n", files.get("x").?.bytes);
    for ([_]S{
        "--- a/x\n+++ /dev/null\n@@ -1,2 +0,0 @@\n-two\n-three\n",
        "rename from x\nrename to z\n",
        "Binary files a/x and b/x differ\n",
        "--- a/x\n+++ b/x\n@@ -1 +1,2 @@\n+<<<<<<< ours\n two\n",
    }) |change| {
        const refused = try mem.concat(a, u8, &.{ "diff --git a/x b/x\n", change });
        try t.expectError(error.UnsupportedLibraryPatch, patch(a, &files, refused));
        try t.expectEqualStrings("two\nthree\n", files.get("x").?.bytes);
    }
}

test "release: what is packed unpacks to the same, and twice to the same bytes" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var files: Files = .empty;
    try files.put(a, "src/one", .{ .bytes = "1" });
    try files.put(a, "blaze", .{ .bytes = "program", .executable = true });
    const bytes = try pack(a, &files, "top");
    try t.expectEqualStrings(bytes, try pack(a, &files, "top"));
    var in: Io.Reader = .fixed(bytes);
    var gzip: flate.Decompress = .init(&in, .gzip, try a.alloc(u8, flate.max_window_len));
    const got = try unpack(a, &gzip.reader, "top/");
    try t.expectEqual(2, got.count());
    try t.expect(got.get("blaze").?.executable and !got.get("src/one").?.executable);
    try t.expectEqualStrings("1", got.get("src/one").?.bytes);
}
