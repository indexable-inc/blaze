//! What the release commands and the library editor share: files read from an archive or a folder, changed by a patch
//! and packed, and a few helpers.
const std = @import("std");
const builtin = @import("builtin");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const cwd = Io.Dir.cwd;
const flate = std.compress.flate;
const print = std.debug.print;
const ascii = std.ascii;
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
                say("{s} is a link.\n", .{path});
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

/// Lines with their newline, which only the last one can lack.
const Lines = struct {
    rest: S,
    taken: u32 = 0,

    fn next(self: *Lines) ?S {
        if (self.rest.len == 0) return null;
        const end = if (mem.findScalar(u8, self.rest, '\n')) |newline| newline + 1 else self.rest.len;
        defer self.rest = self.rest[end..];
        self.taken += 1;
        return self.rest[0..end];
    }

    /// Whether the change of one file ends here.
    fn atEnd(self: *const Lines) bool {
        return self.rest.len == 0 or mem.startsWith(u8, self.rest, "diff --git ");
    }

    /// What follows `start` in the next line, which stays if it starts with something else.
    fn nextAfter(self: *Lines, start: S) ?S {
        if (!mem.startsWith(u8, self.rest, start)) return null;
        return self.next().?[start.len..];
    }
};

/// What `git diff` shows around a change, unless the file ends there.
const context_lines = 3;
const no_newline = "\\ No newline at end of file\n";

/// A file that a patch changes: `old` is what is left of its text, and `new` is what the patch made of the rest.
const Change = struct {
    path: S,
    old: Lines,
    new: ArrayList(u8) = .empty,
    /// The number of lines in `new`.
    made: u32 = 0,

    fn unfit(self: *const Change) error{PatchDoesNotFit} {
        say("The patch does not fit {s}:{d}.\n", .{ self.path, self.old.taken });
        return error.PatchDoesNotFit;
    }

    fn short(self: *const Change) error{UnsupportedLibraryPatch} {
        return unsupported(
            self.path,
            "a hunk has fewer than the three unchanged lines around its change that git diff gives it",
        );
    }

    fn append(self: *Change, a: A, line: S) !void {
        const ended = self.new.items.len != 0 and !mem.endsWith(u8, self.new.items, "\n");
        if (ended or line.len == 0) return self.unfit();
        try self.new.appendSlice(a, line);
        self.made += 1;
    }

    /// Applies one hunk, whose head goes on with `head` after `@@ -`. Its counts say where it ends. Both files must
    /// have it where the head says: git looks for the place from the number in the new file. It has the lines around
    /// its change that `git diff` gives it. With fewer, git can refuse it or put it elsewhere.
    fn hunk(self: *Change, a: A, lines: *Lines, head: S) !void {
        const old_range, const after = mem.cut(u8, head, " +") orelse return error.BadPatch;
        const new_range, _ = mem.cut(u8, after, " @@") orelse return error.BadPatch;
        const old_before, var old_left = try range(old_range);
        const new_before, var new_left = try range(new_range);
        if (old_before < self.old.taken) return self.unfit();
        while (self.old.taken < old_before) try self.append(a, self.old.next() orelse return self.unfit());
        if (self.made != new_before) return self.unfit();
        const first = old_before == 0 and new_before == 0;
        var changes = false;
        // The unchanged lines before the first change, then those after the last.
        var around: u32 = 0;
        while (old_left != 0 or new_left != 0) {
            const line = lines.next() orelse return error.BadPatch;
            switch (line[0]) {
                ' ', '-', '+' => {},
                else => return error.BadPatch,
            }
            if (line[0] == ' ') {
                around += 1;
            } else {
                if (!changes and !first and around < context_lines) return self.short();
                changes = true;
                around = 0;
            }
            if (line[0] == '+' and isConflictMarker(line[1..])) return unsupported(self.path, line);
            // The line after this one can say that this one ends its file without a newline.
            const text = line[1 .. line.len - @intFromBool(lines.nextAfter(no_newline) != null)];
            if (line[0] != '+') {
                if (old_left == 0) return error.BadPatch;
                old_left -= 1;
                if (!mem.eql(u8, self.old.next() orelse return self.unfit(), text)) return self.unfit();
            }
            if (line[0] != '-') {
                if (new_left == 0) return error.BadPatch;
                new_left -= 1;
                try self.append(a, text);
            }
        }
        if (!changes) return error.BadPatch;
        if (self.old.rest.len != 0 and around < context_lines) return self.short();
    }

    /// How many lines stand before the hunk, and how many it has, which git leaves out if it is one.
    fn range(text: S) error{BadPatch}!struct { u32, u32 } {
        // `parseInt` would also take a sign and `_`.
        if (mem.findNone(u8, text, "0123456789,") != null) return error.BadPatch;
        const start_text, const count_text = mem.cutScalar(u8, text, ',') orelse .{ text, "1" };
        const start = fmt.parseInt(u32, start_text, 10) catch return error.BadPatch;
        const count = fmt.parseInt(u32, count_text, 10) catch return error.BadPatch;
        // Without lines the hunk stands after line `start`, else at it.
        if (count == 0) return .{ start, 0 };
        return .{ if (start == 0) return error.BadPatch else start - 1, count };
    }
};

/// Whether `git diff --check` calls this line, with its newline, a leftover conflict marker.
fn isConflictMarker(line: S) bool {
    const rest = mem.trimStart(u8, line, line[0..1]);
    return line.len - rest.len == 7 and mem.findScalar(u8, "<|=>", line[0]) != null and ascii.isWhitespace(rest[0]);
}

/// Whether a new file can have this path. In an archive another one could lead out of the library's folder. Git also
/// refuses what Windows takes for `.git`, such as `git~1`, `.git.` and `.git `, so no name has a tilde, a colon, a
/// backslash or a space, or a dot at its end. It quotes a name with a quote or a control character, and `patch` takes
/// no quoted name.
fn isPath(path: S) bool {
    for (path) |c| if (ascii.isControl(c) or mem.findScalar(u8, "~:\\ \"", c) != null) return false;
    var parts = mem.splitScalar(u8, path, '/');
    while (parts.next()) |part| {
        if (part.len == 0 or part[part.len - 1] == '.' or ascii.eqlIgnoreCase(part, ".git")) return false;
    }
    return true;
}

/// Whether a file is where the new file `path` needs a folder, or the other way round.
fn isCovered(files: *const Files, path: S) bool {
    return for (files.keys()) |there| {
        const short, const long = if (there.len < path.len) .{ there, path } else .{ path, there };
        if (long.len > short.len and long[short.len] == '/' and mem.startsWith(u8, long, short)) break true;
    } else false;
}

/// Says which change is refused, as a path or as git's lines about it.
pub fn unsupported(change: S, why: S) error{UnsupportedLibraryPatch} {
    say("The library's patch cannot carry this change: {s}\n{s}\n", .{
        mem.trimEnd(u8, change, "\n"),
        mem.trimEnd(u8, why, "\n"),
    });
    return error.UnsupportedLibraryPatch;
}

/// Applies a patch of git, which may only add files of text and change their lines. Anything else in it is an error,
/// and so is an added conflict marker: it is text like any other, so that no comparison of the result finds it.
pub fn patch(a: A, files: *Files, text: S) !void {
    if (!mem.endsWith(u8, text, "\n")) {
        say("The patch does not end with a newline.\n", .{});
        return error.BadPatch;
    }
    var lines: Lines = .{ .rest = text };
    while (lines.nextAfter("diff --git ")) |names| {
        const added = lines.nextAfter("new file mode 100644\n") != null;
        _ = lines.nextAfter("index ");
        const from = lines.nextAfter("--- ") orelse "";
        const to = lines.nextAfter("+++ b/") orelse {
            return unsupported(names, if (lines.atEnd()) "it is an empty file" else lines.next().?);
        };
        // Git puts a tab after a name with a space.
        if (mem.endsWith(u8, to, "\t\n")) return unsupported(names, "its name has a space");
        const path = to[0 .. to.len - 1];
        if (added and !isPath(path)) return unsupported(names, "a new file cannot have this name");
        if (added and isCovered(files, path)) return unsupported(names, "a file is where another one needs a folder");
        const file: File = files.get(path) orelse .{ .bytes = "" };
        var change: Change = .{ .path = path, .old = .{ .rest = file.bytes } };
        const source = if (added) "/dev/null\n" else try mem.concat(a, u8, &.{ "a/", to });
        const both = try mem.concat(a, u8, &.{ "a/", path, " b/", to });
        if (added == files.contains(path) or
            !mem.eql(u8, from, source) or
            !mem.eql(u8, names, both))
        {
            return change.unfit();
        }
        if (lines.atEnd()) return unsupported(names, "it has no hunk");
        while (lines.nextAfter("@@ -")) |head| change.hunk(a, &lines, head) catch |err| {
            switch (err) {
                error.BadPatch => say("A hunk of {s} is not what its head says: @@ -{s}", .{ path, head }),
                error.UnsupportedLibraryPatch => say("That is in the hunk @@ -{s}", .{head}),
                else => {},
            }
            return err;
        };
        if (!lines.atEnd()) {
            say("No hunk of {s} counts this line: {s}", .{ path, lines.next().? });
            return error.BadPatch;
        }
        while (change.old.next()) |line| try change.append(a, line);
        try files.put(a, path, .{ .bytes = change.new.items, .executable = file.executable });
    }
    if (lines.next()) |line| {
        say("The patch does not start with a file: {s}", .{line});
        return error.BadPatch;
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

/// Tells the user something, and keeps it out of the output of the tests.
pub fn say(comptime text: S, args: anytype) void {
    if (!builtin.is_test) print(text, args);
}

pub fn put(a: A, io: Io, to: S, name: S, text: S) !void {
    try cwd().writeFile(io, .{ .sub_path = try fs.path.join(a, &.{ to, name }), .data = text });
}

pub fn randomName(io: Io) [16]u8 {
    var random: [8]u8 = undefined;
    io.random(&random);
    return fmt.bytesToHex(random, .lower);
}

pub fn passes(ran: process.RunResult) bool {
    return ran.term == .exited and ran.term.exited == 0;
}

test "release: a patch adds files and changes lines" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const end = no_newline;
    const ten = "1\n2\n3\n4\n5\n6\n7\n8\n9\n10\n";
    const cases = [_]struct { S, S, S }{
        .{ ten, "@@ -2,6 +2,7 @@ f\n 2\n 3\n 4\n+new\n 5\n 6\n 7\n", "1\n2\n3\n4\nnew\n5\n6\n7\n8\n9\n10\n" },
        .{ "one\ntwo\nthree\n", "@@ -1,3 +1,3 @@\n one\n-two\n+changed\n three\n", "one\nchanged\nthree\n" },
        .{
            ten,
            "@@ -1,4 +1,5 @@\n 1\n+x\n 2\n 3\n 4\n@@ -7,4 +8,4 @@\n 7\n 8\n 9\n-10\n+ten\n",
            "1\nx\n2\n3\n4\n5\n6\n7\n8\n9\nten\n",
        },
        .{ "a\nb\n", "@@ -1,2 +1,3 @@\n a\n b\n+x\n", "a\nb\nx\n" },
        .{ "one\ntwo\nthree", "@@ -1,3 +1,2 @@\n-one\n two\n three\n" ++ end, "two\nthree" },
        .{ "a\nb", "@@ -1,2 +1,2 @@\n a\n-b\n" ++ end ++ "+b\n", "a\nb\n" },
        .{ "a\nb\n", "@@ -1,2 +1,2 @@\n a\n-b\n+b\n" ++ end, "a\nb" },
        .{ "a\n", "@@ -1 +0,0 @@\n-a\n", "" },
        .{ "-- a/x\n", "@@ -1 +1 @@\n--- a/x\n+++ b/x\n", "++ b/x\n" },
        // These only look like conflict markers.
        .{ "=======\n", "@@ -1 +1,3 @@\n =======\n+========\n+<<<<<<<T\n", "=======\n========\n<<<<<<<T\n" },
    };
    for (cases) |case| {
        var files: Files = .empty;
        try files.put(a, "x", .{ .bytes = case[0], .executable = true });
        const added =
            "diff --git a/y b/y\nnew file mode 100644\nindex 0..1\n--- /dev/null\n+++ b/y\n@@ -0,0 +1 @@\n+all\n";
        try patch(a, &files, try mem.concat(a, u8, &.{ "diff --git a/x b/x\n--- a/x\n+++ b/x\n", case[1], added }));
        try t.expectEqualStrings(case[2], files.get("x").?.bytes);
        try t.expect(files.get("x").?.executable);
        try t.expectEqualStrings("all\n", files.get("y").?.bytes);
        try t.expect(!files.get("y").?.executable);
    }
}

test "release: a patch that does not fit, or that its reader cannot carry, is refused" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const end = no_newline;
    const ten = "1\n2\n3\n4\n5\n6\n7\n8\n9\n10\n";
    const names = "--- a/x\n+++ b/x\n";
    const new = "new file mode 100644\n";
    const cases = [_]struct { S, S, anyerror }{
        // The text around a hunk is not the file's.
        .{ "a\nc\n", names ++ "@@ -1,2 +1 @@\n a\n-b\n", error.PatchDoesNotFit },
        .{ "a\n", names ++ "@@ -3 +3 @@\n-c\n+d\n", error.PatchDoesNotFit },
        .{ "a\nb\n", names ++ "@@ -1,2 +1,3 @@\n a\n+x\n b\n@@ -1 +4,2 @@\n+y\n a\n", error.PatchDoesNotFit },
        .{
            ten,
            names ++ "@@ -1,4 +1,5 @@\n 1\n+x\n 2\n 3\n 4\n@@ -7,4 +7,4 @@\n 7\n 8\n 9\n-10\n+ten\n",
            error.PatchDoesNotFit,
        },
        .{ "a\n", names ++ "@@ -1 +3,2 @@\n a\n+x\n", error.PatchDoesNotFit },
        // The head does not agree with itself or with the file.
        .{ "a\n", "diff --git a/y b/y\n--- a/y\n+++ b/y\n@@ -0,0 +1 @@\n+x\n", error.PatchDoesNotFit },
        .{ "a\n", "diff --git a/y b/y\n--- /dev/null\n+++ b/y\n@@ -0,0 +1 @@\n+x\n", error.PatchDoesNotFit },
        .{ "a\n", new ++ names ++ "@@ -1 +1 @@\n-a\n+x\n", error.PatchDoesNotFit },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/x\n@@ -0,0 +1 @@\n+x\n", error.PatchDoesNotFit },
        .{ "a\n", "--- a/y\n+++ b/x\n@@ -1 +1 @@\n-a\n+x\n", error.PatchDoesNotFit },
        .{ "a\n", "--- /dev/null\n+++ b/x\n@@ -0,0 +1 @@\n+x\n", error.PatchDoesNotFit },
        .{ "a\n", "+++ b/x\n@@ -1 +1 @@\n-a\n+x\n", error.PatchDoesNotFit },
        .{ "a\n", "diff --git a/x b/y\n" ++ names ++ "@@ -1 +1 @@\n-a\n+x\n", error.PatchDoesNotFit },
        // The end of the file is not where the patch says.
        .{ "a\nb\n", names ++ "@@ -1,2 +1,3 @@\n a\n+x\n" ++ end ++ " b\n", error.PatchDoesNotFit },
        .{ "a\nb\n", names ++ "@@ -1,2 +1 @@\n a\n-b\n" ++ end, error.PatchDoesNotFit },
        .{ "a\nb\n", names ++ "@@ -1,2 +1,3 @@\n+new\n a\n b\n" ++ end, error.PatchDoesNotFit },
        .{ "a\nb", names ++ "@@ -1,2 +1,3 @@\n+new\n a\n b\n", error.PatchDoesNotFit },
        .{ "a\nb", names ++ "@@ -1,2 +1,3 @@\n a\n b\n" ++ end ++ "+c\n", error.PatchDoesNotFit },
        // The hunk is not what its head says.
        .{ "a\nb\nc\nd\n", names ++ "@@ -1,4 +1,2 @@\n a\n-b\n", error.BadPatch },
        .{ "a\n", names ++ "@@ -1 +1,2 @@\n a\n+x\n b\n", error.BadPatch },
        .{ "a\nb\n", names ++ "@@ -1 +1,2 @@\n a\n b\n", error.BadPatch },
        .{ "a\nb\n", names ++ "@@ -1,2 +1 @@\n a\n+x\n", error.BadPatch },
        .{ "a\n\nb\n", names ++ "@@ -1,2 +1,3 @@\n a\n\n+x\n", error.BadPatch },
        .{ "a\n", names ++ "@@ -1 +1,2 @@\n a\n+x", error.BadPatch },
        .{ "a\n", names ++ "@@ -1\n a\n", error.BadPatch },
        .{ "a\n", names ++ "@@ -1,0_1 +1 @@\n-a\n+x\n", error.BadPatch },
        .{ "a\n", names ++ "@@ -1 ++1 @@\n-a\n+x\n", error.BadPatch },
        .{ "a\n", names ++ "@@ -0 +1 @@\n-a\n+x\n", error.BadPatch },
        .{ "a\n", names ++ "@@ -1 +1 @@\n-a\n+x\n\\ x\n", error.BadPatch },
        .{
            "a\n",
            "diff --git a/y b/y\n" ++ new ++ "--- /dev/null\n+++ b/y\n@@ -0,0 +1 @@\n+x\n+y\n",
            error.BadPatch,
        },
        .{ "a\n", names ++ "@@ 1 +1 @@\n-a\n+x\n", error.BadPatch },
        .{ "a\n", names ++ "@@ -1 +1 @@\n a\n", error.BadPatch },
        // A hunk with fewer lines around it than the file has.
        .{ ten, names ++ "@@ -3,5 +3,6 @@\n 3\n 4\n+x\n 5\n 6\n 7\n", error.UnsupportedLibraryPatch },
        .{ ten, names ++ "@@ -2,5 +2,6 @@\n 2\n 3\n 4\n+x\n 5\n 6\n", error.UnsupportedLibraryPatch },
        .{ "a\n", names ++ "@@ -1,0 +2 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\nb\n", names ++ "@@ -1,2 +1,3 @@\n a\n b\n+x\n@@ -2,0 +4 @@\n+y\n", error.UnsupportedLibraryPatch },
        .{
            "a\n",
            "diff --git a/y b/y\n" ++ new ++ "--- /dev/null\n+++ b/y\n@@ -0,0 +1 @@\n+x\n@@ -0,0 +2 @@\n+y\n",
            error.UnsupportedLibraryPatch,
        },
        // One of both would have to be a file and a folder.
        .{ "a\n", new ++ "--- /dev/null\n+++ b/x/y\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/src\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        // Changes that this reader would lose.
        .{ "a\n", names, error.UnsupportedLibraryPatch },
        .{ "a\n", "old mode 100644\nnew mode 100755\n", error.UnsupportedLibraryPatch },
        .{ "a\n", "new file mode 100755\n--- /dev/null\n+++ b/y\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "index 0..1\n", error.UnsupportedLibraryPatch },
        .{ "a\n", "deleted file mode 100644\nindex 1..0\n", error.UnsupportedLibraryPatch },
        .{ "a\n", "--- a/x\n+++ /dev/null\n@@ -1 +0,0 @@\n-a\n", error.UnsupportedLibraryPatch },
        .{ "a\n", "similarity index 100%\nrename from x\nrename to z\n", error.UnsupportedLibraryPatch },
        .{ "a\n", "copy from x\ncopy to z\n", error.UnsupportedLibraryPatch },
        .{ "a\n", "index 1..2 100644\nBinary files a/x and b/x differ\n", error.UnsupportedLibraryPatch },
        .{ "a\n", "index 1..2 100644\nGIT binary patch\nliteral 3\nKcmZ\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/a name\t\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/../y\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/z/.GIT/y\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/git~1/y\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/.git./y\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/.git /y\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/a\tb\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/a\"b\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/a\x01b\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", new ++ "--- /dev/null\n+++ b/y\r\n@@ -0,0 +1 @@\n+x\n", error.UnsupportedLibraryPatch },
        .{ "a\n", names ++ "@@ -1 +1,2 @@\n+<<<<<<< ours\n a\n", error.UnsupportedLibraryPatch },
        .{ "a\n", names ++ "@@ -1 +1,2 @@\n+||||||| base\n a\n", error.UnsupportedLibraryPatch },
        .{ "a\n", names ++ "@@ -1 +1,2 @@\n+=======\n a\n", error.UnsupportedLibraryPatch },
        .{ "a\n", names ++ "@@ -1 +1,2 @@\n+>>>>>>> theirs\n a\n", error.UnsupportedLibraryPatch },
    };
    for (cases) |case| {
        var files: Files = .empty;
        try files.put(a, "x", .{ .bytes = case[0] });
        try files.put(a, "src/lib.rs", .{ .bytes = "" });
        const named = mem.startsWith(u8, case[1], "diff --git ");
        const refused = patch(
            a,
            &files,
            try mem.concat(a, u8, &.{ if (named) "" else "diff --git a/x b/x\n", case[1] }),
        );
        t.expectError(case[2], refused) catch |err| {
            print("{s}", .{case[1]});
            return err;
        };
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
