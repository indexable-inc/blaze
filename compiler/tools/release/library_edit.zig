//! Turns an edited copy of the library, or a merge of two patches of it, into `library.patch` and its two pins.
const std = @import("std");
const shared = @import("shared.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const cwd = Io.Dir.cwd;
const print = std.debug.print;
const fmt = std.fmt;
const fs = std.fs;
const assert = std.debug.assert;
const heap = std.heap;
const mem = std.mem;
const process = std.process;
const testing = std.testing;
const ArrayList = std.ArrayList;
const Files = shared.Files;
const digest_mark = shared.digest_mark;
const libraryDigest = shared.libraryDigest;
const library_name = shared.library_name;
const patch = shared.patch;
const put = shared.put;
const sha256 = shared.sha256;

const change_file = ".git/change";
const patch_file = "library.patch";
const pins_file = "src/store/pins.zig";
/// Below the home, where blaze installs a library under the digest of its patch.
const library_folder = ".blaze/library";

/// What git gets for a repository that this tool makes. Without a home it finds none of the user's settings, which
/// change the bytes of a diff, or with `core.fsmonitor` lose what is staged from another folder. The repository is
/// ours, also where the file system gives it another owner, and its hash is in the patch, whatever git's default is.
fn isolatedGitEnv(a: A, user: *const process.Environ.Map) !process.Environ.Map {
    var env: process.Environ.Map = .init(a);
    if (user.get("PATH")) |path| try env.put("PATH", path);
    try env.put("GIT_CONFIG_NOSYSTEM", "1");
    try env.put("GIT_ATTR_NOSYSTEM", "1");
    try env.put("GIT_CONFIG_COUNT", "1");
    try env.put("GIT_CONFIG_KEY_0", "safe.directory");
    try env.put("GIT_CONFIG_VALUE_0", "*");
    try env.put("GIT_DEFAULT_HASH", "sha1");
    return env;
}

const LibraryEdit = struct {
    a: A,
    io: Io,
    root: S,
    git_env: *const process.Environ.Map,

    fn git(self: LibraryEdit, args: []const S) !S {
        const who = [_]S{ "git", "-c", "user.name=release", "-c", "user.email=release@localhost" };
        const r = try process.run(self.a, self.io, .{
            .argv = try mem.concat(self.a, S, &.{ &who, args }),
            .cwd = .{ .path = self.root },
            .environ_map = self.git_env,
        });
        if (!shared.passes(r)) {
            shared.say("{s}{s}", .{ r.stdout, r.stderr });
            return error.GitFailed;
        }
        return mem.cutSuffix(u8, r.stdout, "\n") orelse r.stdout;
    }

    /// Stages every file of a folder, which stays as it is and may be read-only. Git believes the folder's executable
    /// bits, whatever `git init` found out about the disk that has the repository.
    fn add(self: LibraryEdit, folder: S) !void {
        const path = try cwd().realPathFileAlloc(self.io, folder, self.a);
        const tree = try mem.concat(self.a, u8, &.{ "--work-tree=", path });
        _ = try self.git(&.{ "-c", "core.fileMode=true", tree, "add", "-Af", "." });
    }

    /// Commits what Rust published with the patch `from`. The reader sees it first, because git also applies a hunk
    /// that is not where its head says, and looks for another place.
    fn snapshot(self: LibraryEdit, parent: S, from: Revision) !S {
        var files = try self.filesOf("up");
        patch(self.a, &files, from.text) catch |err| {
            shared.say("That is library.patch of {s}.\n", .{from.name});
            return err;
        };
        try put(self.a, self.io, self.root, change_file, from.text);
        _ = try self.git(&.{ "read-tree", "up" });
        _ = try self.git(&.{ "apply", "--cached", change_file });
        _ = try self.git(&.{ "update-index", "--force-remove", digest_mark });
        return self.git(&.{ "commit-tree", try self.git(&.{"write-tree"}), "-p", parent, "-m", "source" });
    }

    /// Makes the repository from the first of `versions` that has its library in `home`. The tag `up` has what Rust
    /// published: that library without its patch.
    fn start(self: LibraryEdit, home: S, versions: []const Revision) !void {
        const a = self.a;
        const io = self.io;
        // Why a library that is there is not that of its pins.
        var refused: ?error{ WrongLibrary, PinsDisagree, BadPins } = null;
        const installed, const text = for (versions) |version| {
            const path = version.installed(a, io, home) catch |err| {
                switch (err) {
                    // Whoever merges can move this one away, but not change what is committed.
                    error.WrongLibrary => refused = error.WrongLibrary,
                    error.PinsDisagree, error.BadPins => |pins| refused = refused orelse pins,
                    else => return err,
                }
                continue;
            } orelse continue;
            break .{ path, version.text };
        } else {
            const err = refused orelse return error.NeedInstalledLibrary;
            if (err == error.WrongLibrary) {
                shared.say("Move such a library away, let blaze install it again and repeat.\n", .{});
            }
            return err;
        };
        try cwd().createDirPath(io, self.root);
        _ = try self.git(&.{ "init", "-q" });
        // The library's own attributes could change the bytes that git stages, compares and archives.
        try cwd().createDirPath(io, try fs.path.join(a, &.{ self.root, ".git/info" }));
        try put(a, io, self.root, ".git/info/attributes", "* !text !eol !crlf !ident !filter !working-tree-encoding" ++
            " !diff !merge !export-ignore !export-subst\n");
        try self.add(installed);
        try put(a, io, self.root, change_file, text);
        _ = try self.git(&.{ "apply", "--cached", "-R", change_file });
        _ = try self.git(&.{ "update-ref", "refs/tags/up", try self.git(&.{"write-tree"}) });
    }

    /// Merges the sources of `revs` of the checkout `here`: the base, ours and theirs.
    fn startMerge(self: LibraryEdit, here: LibraryEdit, home: S, revs: [3]S) !void {
        const a = self.a;
        var versions: [3]Revision = undefined;
        for (&versions, revs) |*version, rev| version.* = .{
            .name = rev,
            .text = try mem.concat(a, u8, &.{ try here.show(rev, patch_file), "\n" }),
            .pins = try here.show(rev, pins_file),
        };
        // The base is the oldest, so the likeliest to come from an installer that lost the executable bits.
        try self.start(home, &.{ versions[2], versions[1], versions[0] });
        const ancestor = try self.snapshot(try self.git(&.{ "commit-tree", "up", "-m", "upstream" }), versions[0]);
        const ours = try self.snapshot(ancestor, versions[1]);
        const theirs = try self.snapshot(ancestor, versions[2]);
        _ = try self.git(&.{ "reset", "--hard", ours });
        _ = self.git(&.{ "merge", "--no-commit", "--no-ff", theirs }) catch |err| {
            if ((try self.conflicts()).len == 0) return err;
        };
    }

    fn conflicts(self: LibraryEdit) !S {
        return self.git(&.{ "diff", "--name-only", "--diff-filter=U" });
    }

    fn show(self: LibraryEdit, rev: S, path: S) !S {
        return self.git(&.{ "show", try mem.concat(self.a, u8, &.{ rev, ":compiler/", path }) });
    }

    fn diff(self: LibraryEdit, path: S) !S {
        const text = try self.git(&.{
            "-c",          "core.quotePath=false", "diff",         "--cached",        "--no-renames",
            "--histogram", "-U3",                  "--full-index", "--src-prefix=a/", "--dst-prefix=b/",
            "up",          "--",                   path,
        });
        return mem.concat(self.a, u8, &.{ text, "\n" });
    }

    /// The patch of what the index has now, with `DIGEST` as its first file.
    fn finished(self: LibraryEdit) !S {
        _ = try self.git(&.{ "update-index", "--force-remove", digest_mark });
        const edits = try self.diff(".");
        const digest = sha256(edits);
        try put(self.a, self.io, self.root, digest_mark, digest ++ "\n");
        _ = try self.git(&.{ "add", "-f", digest_mark });
        const text = try mem.concat(self.a, u8, &.{ try self.diff(digest_mark), edits });
        if (!mem.eql(u8, &try libraryDigest(text), &digest)) return error.WrongLibrary;
        return text;
    }

    fn filesOf(self: LibraryEdit, tree: S) !Files {
        var tar: Io.Reader = .fixed(try self.git(&.{ "archive", "--format=tar", tree }));
        return shared.unpack(self.a, &tar, "");
    }

    /// The checksum of the archive that `library` will make. It has only upstream and the patch, so what its reader
    /// makes of them must be the edited files, before a pin names an archive that nobody can make.
    fn archiveSum(self: LibraryEdit, text: S) ![64]u8 {
        const want = try self.filesOf(try self.git(&.{"write-tree"}));
        var made = try self.filesOf("up");
        try patch(self.a, &made, text);
        for (want.keys(), want.values()) |path, file| {
            if (made.get(path)) |same| {
                if (same.executable == file.executable and mem.eql(u8, same.bytes, file.bytes)) continue;
            }
            return shared.unsupported(path, "its text, name or executable bit");
        }
        assert(made.count() == want.count());
        return shared.librarySum(self.a, &made);
    }

    /// Puts the new library where the compiler looks for it, whole or not at all.
    fn install(self: LibraryEdit, home: S, digest: S, sum: S) !void {
        const a = self.a;
        const io = self.io;
        const folder = try fs.path.join(a, &.{ home, library_folder, digest });
        const dest = try fs.path.join(a, &.{ folder, library_name });
        const out = try fmt.allocPrint(a, "{s}.tmp-{s}", .{ dest, shared.randomName(io) });
        errdefer cwd().deleteDir(io, folder) catch |err| switch (err) {
            error.DirNotEmpty, error.FileNotFound => {},
            else => print("cleanup {s}: {s}\n", .{ folder, @errorName(err) }),
        };
        try cwd().createDirPath(io, out);
        defer discard(io, out);
        const prefix = try mem.concat(a, u8, &.{ "--prefix=", try cwd().realPathFileAlloc(io, out, a), "/" });
        _ = try self.git(&.{ "checkout-index", "-a", prefix });
        cwd().rename(out, cwd(), dest, io) catch |err| switch (err) {
            // Something is there already, and must be the same.
            error.DirNotEmpty, error.NotDir => {},
            else => return err,
        };
        checkLibrary(a, io, dest, digest, sum) catch |err| {
            if (err == error.WrongLibrary) shared.say("Remove it and repeat.\n", .{});
            return err;
        };
    }

    /// Installs and pins what the index has now, in the checkout `at`.
    fn finish(self: LibraryEdit, at: S, home: S) !void {
        const a = self.a;
        const io = self.io;
        const text = try self.finished();
        const digest = try libraryDigest(text);
        const sum = try self.archiveSum(text);
        const patch_path = try fs.path.join(a, &.{ at, patch_file });
        const pins_path = try fs.path.join(a, &.{ at, pins_file });
        const old = try cwd().readFileAlloc(io, patch_path, a, .unlimited);
        // Other pins can still be in conflict. That and a full disk must stop here, before the home has the library.
        const pins = try repin(a, try cwd().readFileAlloc(io, pins_path, a, .unlimited), &digest, &sum);
        var next_patch = try staged(io, patch_path, text);
        defer next_patch.deinit(io);
        var next_pins = try staged(io, pins_path, pins);
        defer next_pins.deinit(io);
        var undo = try staged(io, patch_path, old);
        defer undo.deinit(io);
        try self.install(home, &digest, &sum);
        // Both change together: a run that finds only one of them changed has no library to start from.
        try next_patch.replace(io);
        next_pins.replace(io) catch |err| {
            try undo.replace(io);
            return err;
        };
        shared.say("library {s}\n", .{digest});
    }
};

fn discard(io: Io, folder: S) void {
    cwd().deleteTree(io, folder) catch |err| print("cleanup {s}: {s}\n", .{ folder, @errorName(err) });
}

fn checkLibrary(a: A, io: Io, path: S, digest: S, sum: S) !void {
    if (shared.libraryFiles(a, io, path, digest)) |found| {
        var files = found;
        if (mem.eql(u8, &try shared.librarySum(a, &files), sum)) return;
    } else |err| switch (err) {
        error.WrongLibrary, error.FileNotFound, error.NotDir, error.LinkInLibrary, error.StreamTooLong => {},
        else => {
            shared.say("{s}: {s}\n", .{ path, @errorName(err) });
            return err;
        },
    }
    const why = "It was edited, or an older blaze lost its executable bits when it installed it.";
    shared.say("{s} is not the library of its pins. {s}\n", .{ path, why });
    return error.WrongLibrary;
}

fn temporary(a: A, io: Io, at: S) !S {
    return fmt.allocPrint(a, "{s}/.zig-cache/library-{s}", .{ at, shared.randomName(io) });
}

/// A file that waits beside `path` with its bytes already written, so that only a rename is left to fail.
fn staged(io: Io, path: S, bytes: S) !Io.File.Atomic {
    var next = try cwd().createFileAtomic(io, path, .{ .replace = true });
    errdefer next.deinit(io);
    try next.file.writeStreamingAll(io, bytes);
    return next;
}

fn exists(io: Io, path: S) !bool {
    cwd().access(io, path, .{}) catch |err| return if (err == error.FileNotFound) false else err;
    return true;
}

/// The patch and its pins, as one revision has them.
const Revision = struct {
    name: S,
    text: S,
    pins: S,

    /// The installed library of this patch, if there is one. Its checksum is the pinned one.
    fn installed(self: Revision, a: A, io: Io, home: S) !?S {
        const digest = try libraryDigest(self.text);
        const path = try fs.path.join(a, &.{ home, library_folder, &digest, library_name });
        if (!try exists(io, path)) return null;
        const pinned = LibraryPins.of(try a.dupe(u8, self.pins)) catch |err| {
            shared.say("pins.zig of {s} has no library pins.\n", .{self.name});
            return err;
        };
        if (!mem.eql(u8, pinned.digest, &digest)) {
            shared.say("library.patch and pins.zig of {s} disagree.\n", .{self.name});
            return error.PinsDisagree;
        }
        try checkLibrary(a, io, path, &digest, pinned.sum);
        return path;
    }
};

/// Pins the library in the folder `edit`, an edited copy of the installed one.
pub fn write(a: A, io: Io, user: *const process.Environ.Map, at: S, home: S, edit: S) !void {
    if (!shared.keeps_executable_bit) return error.NoExecutableBit;
    const now: Revision = .{
        .name = "this checkout",
        .text = try cwd().readFileAlloc(io, try fs.path.join(a, &.{ at, patch_file }), a, .unlimited),
        .pins = try cwd().readFileAlloc(io, try fs.path.join(a, &.{ at, pins_file }), a, .unlimited),
    };
    const env = try isolatedGitEnv(a, user);
    const work: LibraryEdit = .{ .a = a, .io = io, .root = try temporary(a, io, at), .git_env = &env };
    defer discard(io, work.root);
    work.start(home, &.{now}) catch |err| {
        if (err == error.PinsDisagree) shared.say("Restore both and repeat.\n", .{});
        return err;
    };
    _ = try work.git(&.{ "read-tree", "--empty" });
    try work.add(edit);
    try work.finish(at, home);
}

/// Pins the merged library where the checkout `at` is in a merge of two patches.
pub fn merge(a: A, io: Io, user: *const process.Environ.Map, at: S, home: S) !void {
    if (!shared.keeps_executable_bit) return error.NoExecutableBit;
    const here: LibraryEdit = .{ .a = a, .io = io, .root = at, .git_env = user };
    const ours = try here.git(&.{ "rev-parse", "HEAD" });
    const theirs = try here.git(&.{ "rev-parse", "MERGE_HEAD" });
    // Only a merge that waits for its user has a name that a later run finds, so nothing half made is ever continued.
    const kept = try fmt.allocPrint(a, "{s}/.zig-cache/merge-{s}-{s}", .{ at, ours, theirs });
    const unkept = try temporary(a, io, at);
    defer discard(io, unkept);
    const env = try isolatedGitEnv(a, user);
    var work: LibraryEdit = .{ .a = a, .io = io, .root = unkept, .git_env = &env };
    if (!try exists(io, kept)) {
        try work.startMerge(here, home, .{ try here.git(&.{ "merge-base", ours, theirs }), ours, theirs });
        if ((try work.conflicts()).len == 0) return work.finish(at, home);
        try cwd().rename(unkept, cwd(), kept, io);
    }
    work.root = kept;
    const conflicts = try work.conflicts();
    if (conflicts.len != 0) {
        shared.say("Resolve in {s}, git add and repeat:\n{s}\n", .{ kept, conflicts });
        return error.SourceConflict;
    }
    const unstaged = try work.git(&.{ "ls-files", "--modified", "--deleted", "--others" });
    if (unstaged.len != 0) {
        shared.say("Stage in {s} with git add and repeat:\n{s}\n", .{ kept, unstaged });
        return error.UnstagedResolution;
    }
    try work.finish(at, home);
    try cwd().rename(kept, cwd(), unkept, io);
}

fn repin(a: A, text: S, digest: S, sum: S) !S {
    // Git can group nearby pins and the unchanged lines between them.
    // Both sides must agree on everything except the regenerated values.
    const left = try pinSide(a, text, digest, sum, .ours);
    if (mem.find(u8, text, "<<<<<<< ") != null) {
        const right = try pinSide(a, text, digest, sum, .theirs);
        if (!mem.eql(u8, left, right)) return error.ResolveOtherPins;
    }
    return left;
}

/// The two pinned values, in place.
const LibraryPins = struct {
    digest: []u8,
    sum: []u8,

    fn of(text: []u8) !LibraryPins {
        return .{
            .digest = try quotedAfter(text, &.{ "pub const library_digest", "\"" }),
            .sum = try quotedAfter(text, &.{ "pub const library:", ".sha256", "\"" }),
        };
    }

    /// The quoted text after each of `marks` in turn.
    fn quotedAfter(text: []u8, marks: []const S) ![]u8 {
        var at: usize = 0;
        for (marks) |mark| at = (mem.findPos(u8, text, at, mark) orelse return error.BadPins) + mark.len;
        return text[at .. mem.findScalarPos(u8, text, at, '"') orelse return error.BadPins];
    }
};

const Part = enum { common, ours, base, theirs };

fn pinSide(a: A, text: S, digest: S, sum: S, side: Part) !S {
    var out: ArrayList(u8) = .empty;
    var part: Part = .common;
    var lines = mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        if (mem.startsWith(u8, line, "<<<<<<< ")) {
            if (part != .common) return error.BadPins;
            part = .ours;
            continue;
        }
        if (mem.startsWith(u8, line, "||||||| ")) {
            if (part != .ours) return error.BadPins;
            part = .base;
            continue;
        }
        if (mem.eql(u8, line, "=======")) {
            if (part != .ours and part != .base) return error.BadPins;
            part = .theirs;
            continue;
        }
        if (mem.startsWith(u8, line, ">>>>>>> ")) {
            if (part != .theirs) return error.BadPins;
            part = .common;
            continue;
        }
        if (part != .common and part != side) continue;
        try out.appendSlice(a, line);
        if (lines.peek() != null) try out.append(a, '\n');
    }
    if (part != .common) return error.BadPins;
    const old: LibraryPins = try .of(out.items);
    if (old.digest.len != digest.len or old.sum.len != sum.len) return error.BadPins;
    @memcpy(old.digest, digest);
    @memcpy(old.sum, sum);
    return out.items;
}

test "release: merge and diff3 preserve shared lines and refuse unrelated pin changes" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const between = "\n\npub const library: Input = .{\n";
    const left = "pub const library_digest = \"a\";" ++ between ++ "    .sha256 = \"b\",\n";
    const right = "pub const library_digest = \"c\";" ++ between ++ "    .sha256 = \"d\",\n";
    for ([_]S{ "", "||||||| base\n" ++ left }) |base| {
        const prefix = "<<<<<<< ours\n" ++ left;
        const suffix = ">>>>>>> theirs\n};\n";
        const input = try mem.concat(a, u8, &.{ prefix, base, "=======\n", right, suffix });
        try testing.expectEqualStrings(left ++ "};\n", try repin(a, input, "a", "b"));
        const other = try mem.concat(a, u8, &.{ prefix, base, "=======\n", right, "    .form = .gz,\n", suffix });
        try testing.expectError(error.ResolveOtherPins, repin(a, other, "a", "b"));
    }
    try testing.expectError(error.BadPins, repin(a, "<<<<<<< ours\n" ++ left, "a", "b"));
}

/// A checkout with a patch and its pins, and a home that has the library of that patch.
const LibrarySample = struct {
    arena: heap.ArenaAllocator,
    a: A,
    io: Io,
    ops: Io.VTable,
    tmp: testing.TmpDir,
    home: S,
    at: S,
    env: process.Environ.Map,

    fn init() !*LibrarySample {
        if (!shared.keeps_executable_bit) return error.SkipZigTest;
        const self = try testing.allocator.create(LibrarySample);
        errdefer testing.allocator.destroy(self);
        self.arena = .init(testing.allocator);
        errdefer self.arena.deinit();
        self.tmp = testing.tmpDir(.{});
        errdefer self.tmp.cleanup();
        const a = self.arena.allocator();
        self.a = a;
        self.io = testing.io;
        try self.tmp.dir.createDirPath(self.io, "compiler/.zig-cache");
        try self.tmp.dir.createDirPath(self.io, "compiler/src/store");
        self.home = try self.tmp.dir.realPathFileAlloc(self.io, ".", a);
        self.at = try fs.path.join(a, &.{ self.home, "compiler" });
        const user = try testing.environ.createMap(a);
        self.env = try isolatedGitEnv(a, &user);
        _ = try self.repo().git(&.{ "init", "-q", self.home });
        return self;
    }

    fn deinit(self: *LibrarySample) void {
        self.tmp.cleanup();
        self.arena.deinit();
        testing.allocator.destroy(self);
    }

    /// The patch and its pins as they were, after a run that changed both.
    fn restore(self: *const LibrarySample, before: State) !void {
        try put(self.a, self.io, self.at, patch_file, before.text);
        try put(self.a, self.io, self.at, pins_file, before.pins);
    }

    /// From now on the system refuses to make a file that waits for `name`.
    fn denyStaging(self: *LibrarySample, comptime name: S) void {
        self.ops = testing.io.vtable.*;
        self.ops.dirCreateFileAtomic = struct {
            fn create(
                ctx: ?*anyopaque,
                dir: Io.Dir,
                path: S,
                options: Io.Dir.CreateFileAtomicOptions,
            ) Io.Dir.CreateFileAtomicError!Io.File.Atomic {
                if (mem.eql(u8, fs.path.basename(path), name)) return error.AccessDenied;
                return testing.io.vtable.dirCreateFileAtomic(ctx, dir, path, options);
            }
        }.create;
        self.io.vtable = &self.ops;
    }

    /// From now on the system refuses to rename anything to `name`.
    fn deny(self: *LibrarySample, comptime name: S) void {
        self.ops = testing.io.vtable.*;
        self.ops.dirRename = struct {
            fn rename(ctx: ?*anyopaque, from: Io.Dir, old: S, to: Io.Dir, new: S) Io.Dir.RenameError!void {
                if (mem.startsWith(u8, fs.path.basename(new), name)) return error.AccessDenied;
                return testing.io.vtable.dirRename(ctx, from, old, to, new);
            }
        }.rename;
        self.io.vtable = &self.ops;
    }

    fn repo(self: *const LibrarySample) LibraryEdit {
        return .{ .a = self.a, .io = self.io, .root = self.at, .git_env = &self.env };
    }

    fn writeLibrary(self: *const LibrarySample, edit: S) !void {
        return write(self.a, self.io, &self.env, self.at, self.home, edit);
    }

    fn mergeLibrary(self: *const LibrarySample) !void {
        return merge(self.a, self.io, &self.env, self.at, self.home);
    }

    /// Commits a patch that adds `src` with one line. The home gets its library if there are `files` of Rust in it.
    fn commit(self: *const LibrarySample, line: S, files: ?Files) !S {
        const a = self.a;
        const body = try mem.concat(a, u8, &.{
            "diff --git a/src b/src\nnew file mode 100644\n--- /dev/null\n+++ b/src\n@@ -0,0 +1 @@\n+",
            line,
            "\n",
        });
        const digest = sha256(body);
        try put(a, self.io, self.at, patch_file, try mem.concat(a, u8, &.{
            "diff --git a/DIGEST b/DIGEST\nnew file mode 100644\n--- /dev/null\n+++ b/DIGEST\n@@ -0,0 +1 @@\n+",
            &digest,
            "\n",
            body,
        }));
        const sum = if (files) |rust| blk: {
            const lib = try self.installed();
            try self.fill(lib, rust);
            try put(a, self.io, lib, "src", try mem.concat(a, u8, &.{ line, "\n" }));
            try put(a, self.io, lib, digest_mark, digest ++ "\n");
            const marker = try fs.path.join(a, &.{ lib, digest_mark });
            try self.readOnly(marker);
            var made = try shared.libraryFiles(a, self.io, lib, &digest);
            break :blk try shared.librarySum(a, &made);
        } else digest;
        try put(a, self.io, self.at, pins_file, try fmt.allocPrint(
            a,
            "pub const library_digest = \"{s}\";\npub const library: Input = .{{\n    .name = \"library\",\n    .sha256 = \"{s}\",\n}};\n",
            .{ digest, sum },
        ));
        _ = try self.repo().git(&.{ "add", patch_file, pins_file });
        _ = try self.repo().git(&.{ "commit", "-qm", line });
        return self.repo().git(&.{ "rev-parse", "HEAD" });
    }

    fn fill(self: *const LibrarySample, folder: S, files: Files) !void {
        try cwd().createDirPath(self.io, folder);
        for (files.keys(), files.values()) |name, file| {
            const path = try fs.path.join(self.a, &.{ folder, name });
            try cwd().writeFile(self.io, .{ .sub_path = path, .data = file.bytes });
            if (file.executable) try cwd().setFilePermissions(self.io, path, .executable_file, .{});
        }
    }

    fn readOnly(self: *const LibrarySample, path: S) !void {
        // Windows has no such mode, and this must compile there.
        if (!shared.keeps_executable_bit) return error.SkipZigTest;
        try cwd().setFilePermissions(self.io, path, .fromMode(0o444), .{});
    }

    /// A new folder with these files, to give to `write-library`.
    fn edited(self: *const LibrarySample, files: Files) !S {
        const folder = try fs.path.join(self.a, &.{ self.home, "edited" });
        try cwd().deleteTree(self.io, folder);
        try self.fill(folder, files);
        return folder;
    }

    fn installed(self: *const LibrarySample) !S {
        const digest = try libraryDigest(try self.read(patch_file));
        return fs.path.join(self.a, &.{ self.home, library_folder, &digest, library_name });
    }

    fn read(self: *const LibrarySample, name: S) !S {
        return cwd().readFileAlloc(self.io, try fs.path.join(self.a, &.{ self.at, name }), self.a, .unlimited);
    }

    /// What a refused run may not change, with the number of entries of the libraries in the home and of work folders.
    const State = struct { text: S, pins: S, libraries: usize, work: usize };

    fn state(self: *const LibrarySample) !State {
        return .{
            .text = try self.read(patch_file),
            .pins = try self.read(pins_file),
            .libraries = try self.count(library_folder),
            .work = try self.count("compiler/.zig-cache"),
        };
    }

    fn count(self: *const LibrarySample, folder: S) !usize {
        var dir = try self.tmp.dir.openDir(self.io, folder, .{ .iterate = true });
        defer dir.close(self.io);
        var it = try dir.walk(self.a);
        var n: usize = 0;
        while (try it.next(self.io)) |_| n += 1;
        return n;
    }

    fn expectUnchanged(self: *const LibrarySample, before: State) !void {
        const now = try self.state();
        try testing.expectEqualStrings(before.text, now.text);
        try testing.expectEqualStrings(before.pins, now.pins);
        try testing.expectEqual(before.libraries, now.libraries);
        try testing.expectEqual(before.work, now.work);
    }
};

const Pair = struct { S, S };

fn filesFrom(a: A, pairs: []const Pair) !Files {
    var files: Files = .empty;
    for (pairs) |pair| try files.put(a, pair[0], .{ .bytes = pair[1] });
    return files;
}

test "release: merge source conflicts once and resume from the resolved index" {
    const t = testing;
    const sample: *LibrarySample = try .init();
    defer sample.deinit();
    const repo = sample.repo();
    const base = try sample.commit("base", .empty);
    const base_lib = try sample.installed();
    const left = try sample.commit("left", .empty);
    try put(sample.a, sample.io, try sample.installed(), "src", "stale\n");
    _ = try repo.git(&.{ "checkout", "-q", "--detach", base });
    const right = try sample.commit("right", null);
    try t.expectError(error.GitFailed, repo.git(&.{ "merge", "--no-commit", left }));
    try put(sample.a, sample.io, base_lib, "src", "stale\n");
    try t.expectError(error.WrongLibrary, sample.mergeLibrary());
    // One good library is enough, wherever the damaged one stands.
    try put(sample.a, sample.io, base_lib, "src", "base\n");
    sample.deny("merge-");
    try t.expectError(error.AccessDenied, sample.mergeLibrary());
    sample.io = t.io;
    try t.expectEqual(0, try sample.count("compiler/.zig-cache"));
    try t.expectError(error.SourceConflict, sample.mergeLibrary());
    var work = repo;
    work.root = try fmt.allocPrint(sample.a, "{s}/.zig-cache/merge-{s}-{s}", .{ sample.at, right, left });
    try put(sample.a, sample.io, work.root, "src", "both\n");
    try t.expectError(error.SourceConflict, sample.mergeLibrary());
    _ = try work.git(&.{ "add", "src" });
    try put(sample.a, sample.io, work.root, "src", "later\n");
    try t.expectError(error.UnstagedResolution, sample.mergeLibrary());
    _ = try work.git(&.{ "checkout", "src" });
    try sample.mergeLibrary();
    const lib = try sample.installed();
    const src = try cwd().readFileAlloc(sample.io, try fs.path.join(sample.a, &.{ lib, "src" }), sample.a, .unlimited);
    try t.expectEqualStrings("both\n", src);
    const merged = try sample.state();
    try t.expectEqual(0, merged.work);
    try sample.writeLibrary(lib);
    try sample.expectUnchanged(merged);
}

test "release: merge-library goes on from another revision if the pins of one are not those of its patch" {
    for ([_]?S{ null, "pub const other = 1;\n" }) |other| {
        const sample: *LibrarySample = try .init();
        defer sample.deinit();
        const repo = sample.repo();
        const base = try sample.commit("base", .empty);
        const base_library = try sample.installed();
        const stale = other orelse (try sample.state()).pins;
        _ = try sample.commit("left", .empty);
        try put(sample.a, sample.io, sample.at, pins_file, stale);
        _ = try repo.git(&.{ "commit", "-qam", "pins" });
        const left = try repo.git(&.{ "rev-parse", "HEAD" });
        _ = try repo.git(&.{ "checkout", "-q", "--detach", base });
        _ = try sample.commit("right", .empty);
        const right_library = try sample.installed();
        try testing.expectError(error.GitFailed, repo.git(&.{ "merge", "--no-commit", left }));
        // Of what stops all three, the error is the one that has a way out.
        for ([_]S{ base_library, right_library }) |library| try put(sample.a, sample.io, library, "src", "stale\n");
        try testing.expectError(error.WrongLibrary, sample.mergeLibrary());
        try put(sample.a, sample.io, base_library, "src", "base\n");
        try testing.expectError(error.SourceConflict, sample.mergeLibrary());
    }
}

test "release: merge-library refuses a patch with a hunk that is not where its head says" {
    const sample: *LibrarySample = try .init();
    defer sample.deinit();
    const repo = sample.repo();
    const base = try sample.commit("base", .empty);
    const left = try sample.commit("left", null);
    _ = try repo.git(&.{ "checkout", "-q", "--detach", base });
    const stale = try mem.replaceOwned(u8, sample.a, try sample.read(patch_file), "+1 @@\n+base\n", "+2 @@\n+base\n");
    try put(sample.a, sample.io, sample.at, patch_file, stale);
    _ = try repo.git(&.{ "commit", "-qam", "stale" });
    _ = try repo.git(&.{ "merge", "--no-commit", "-s", "ours", left });
    try testing.expectError(error.PatchDoesNotFit, sample.mergeLibrary());
}

test "release: write-library makes the same patch whatever the user set for git" {
    const t = testing;
    const samples = [_]*LibrarySample{ try .init(), try .init() };
    defer for (samples) |sample| sample.deinit();
    var texts: [2]S = undefined;
    for (&texts, 0..) |*text, i| {
        const sample = samples[i];
        const a = sample.a;
        const rust = try filesFrom(a, &.{.{ "notes", "title\n\nold\na\nb\nb\nstop\n" }});
        _ = try sample.commit("left", rust);
        var user = try isolatedGitEnv(a, &sample.env);
        if (i == 1) {
            try sample.tmp.dir.writeFile(sample.io, .{ .sub_path = "config", .data =
                \\[core]
                \\    fsmonitor = true
                \\[diff]
                \\    suppressBlankEmpty = true
                \\    context = 0
                \\    algorithm = minimal
                \\
            });
            try user.put("GIT_CONFIG_GLOBAL", try fs.path.join(a, &.{ sample.home, "config" }));
        }
        const edit = try sample.edited(try filesFrom(a, &.{
            .{ "notes", "title\n\nnew\nb\na\nfinish\n" },
            .{ "Acafé.rs", "ok\n" },
            .{ "src", "more\n" },
        }));
        try write(a, sample.io, &user, sample.at, sample.home, edit);
        text.* = (try sample.state()).text;
        try t.expect(mem.find(u8, text.*, "\n \n-old\n+new\n") != null);
    }
    try t.expectEqualStrings(texts[0], texts[1]);
}

test "release: the tool's own repository works for another owner" {
    const sample: *LibrarySample = try .init();
    defer sample.deinit();
    try sample.env.put("GIT_TEST_ASSUME_DIFFERENT_OWNER", "1");
    _ = try sample.repo().git(&.{ "status", "--short" });
}

test "release: an executable bit counts also where git init finds a disk without them" {
    const t = testing;
    const sample: *LibrarySample = try .init();
    defer sample.deinit();
    const a = sample.a;
    var library: Files = .empty;
    try library.put(a, "tool", .{ .bytes = "run\n", .executable = true });
    try library.put(a, "src", .{ .bytes = "text\n" });
    const sum = try shared.librarySum(a, &library);
    const folder = try sample.edited(library);
    for ([_]S{ "true", "false" }) |bits| {
        var work = sample.repo();
        work.root = try fs.path.join(a, &.{ sample.home, bits });
        try cwd().createDir(sample.io, work.root, .default_dir);
        _ = try work.git(&.{ "init", "-q" });
        _ = try work.git(&.{ "config", "core.fileMode", bits });
        try work.add(folder);
        var made = try work.filesOf(try work.git(&.{"write-tree"}));
        try t.expectEqualStrings(&sum, &try shared.librarySum(a, &made));
    }
}

test "release: write-library carries every change of text" {
    const t = testing;
    const gap = "1\n2\n3\n4\n5\n6\n7\n8\n9\n10\n";
    const cases = [_]struct { S, S, S }{
        .{ "line-removed", "#[inline]\nfn f() {}\n", "fn f() {}\n" },
        .{ "all-removed", "one\n", "" },
        .{ "moved", "old\nitem\nitem\nend\n", "new\nitem\nitem\nold\nend\n" },
        .{ "far", "A\nB\nB\n" ++ gap ++ "x\ny\n", "B\nA\nC\n" ++ gap ++ "y\nx\n" },
        .{ "end-unchanged", "first\nlast", "first\nextra\nlast" },
        .{ "end-lost", "first\nlast\n", "first\nlast" },
        .{ "end-gained", "first\nlast", "first\nlast\n" },
        .{ "end-new", "", "last" },
        .{ ".gitattributes", "", "* text ident\nmoved export-ignore\n" },
        .{ "windows", "a\r\n", "$Id$\r\nb\r\n" },
    };
    const sample: *LibrarySample = try .init();
    defer sample.deinit();
    const a = sample.a;
    var rust = try filesFrom(a, &.{.{ "same", "" }});
    var want = try filesFrom(a, &.{ .{ "same", "" }, .{ "src", "left\n" } });
    for (cases) |case| {
        if (case[1].len != 0) try rust.put(a, case[0], .{ .bytes = case[1] });
        try want.put(a, case[0], .{ .bytes = case[2] });
    }
    try rust.put(a, "tool", .{ .bytes = "run\n", .executable = true });
    try want.put(a, "tool", .{ .bytes = "run it\n", .executable = true });
    _ = try sample.commit("left", rust);
    try sample.writeLibrary(try sample.edited(want));
    const made = try sample.state();
    // What `library` does with the finished patch gives the pinned checksum, and the files are the edited ones.
    try patch(a, &rust, made.text);
    try want.put(a, digest_mark, .{ .bytes = try libraryDigest(made.text) ++ "\n" });
    const sum = try shared.librarySum(a, &want);
    try t.expectEqualStrings(&sum, &try shared.librarySum(a, &rust));
    try t.expect(mem.find(u8, made.pins, &sum) != null);
    try sample.writeLibrary(try sample.installed());
    try sample.expectUnchanged(made);
}

test "release: write-library leaves the pins, patch and cache alone if the reader refuses an edit" {
    const t = testing;
    const sample: *LibrarySample = try .init();
    defer sample.deinit();
    const a = sample.a;
    _ = try sample.commit("left", try filesFrom(a, &.{ .{ "gone", "text\n" }, .{ "empty", "" } }));
    const before = try sample.state();
    const cases = [_]struct { without: S = "", name: S = "src", file: shared.File = .{ .bytes = "left\n" } }{
        .{ .without = "gone" },
        .{ .without = "empty" },
        .{ .name = "A café.rs", .file = .{ .bytes = "spaced\n" } },
        .{ .name = "A\".rs", .file = .{ .bytes = "quoted\n" } },
        .{ .name = ".keep", .file = .{ .bytes = "" } },
        .{ .name = "A.sh", .file = .{ .bytes = "run\n", .executable = true } },
        .{ .name = "gone", .file = .{ .bytes = "a\x00b" } },
        .{ .name = "gone", .file = .{ .bytes = "<<<<<<< ours\n" } },
    };
    for (cases) |case| {
        var files = try filesFrom(a, &.{ .{ "gone", "text\n" }, .{ "empty", "" }, .{ "src", "left\n" } });
        _ = files.orderedRemove(case.without);
        try files.put(a, case.name, case.file);
        try t.expectError(error.UnsupportedLibraryPatch, sample.writeLibrary(try sample.edited(files)));
        try sample.expectUnchanged(before);
    }
}

test "release: a patch that lacks an edit gives no checksum to pin" {
    // Windows has no executable bit, and this must compile there.
    if (!shared.keeps_executable_bit) return error.SkipZigTest;
    const sample: *LibrarySample = try .init();
    defer sample.deinit();
    const a = sample.a;
    _ = try sample.commit("left", try filesFrom(a, &.{.{ "notes", "old\n" }}));
    const now = try sample.state();
    var work = sample.repo();
    work.root = try temporary(a, sample.io, sample.at);
    try work.start(sample.home, &.{.{ .name = "", .text = now.text, .pins = now.pins }});
    try work.add(try sample.edited(try filesFrom(a, &.{ .{ "notes", "new\n" }, .{ "src", "left\n" } })));
    try testing.expectError(error.UnsupportedLibraryPatch, work.archiveSum(now.text));
}

test "release: write-library starts only from the library of the pins" {
    const t = testing;
    const sample: *LibrarySample = try .init();
    defer sample.deinit();
    const a = sample.a;
    var rust = try filesFrom(a, &.{.{ "notes", "old\n" }});
    try rust.put(a, "tool", .{ .bytes = "run\n", .executable = true });
    _ = try sample.commit("left", rust);
    const before = try sample.state();
    const lib = try sample.installed();
    try rust.put(a, "src", .{ .bytes = "after\n" });
    const edit = try sample.edited(rust);
    const tool = try fs.path.join(a, &.{ lib, "tool" });
    try sample.readOnly(tool);
    try t.expectError(error.WrongLibrary, sample.writeLibrary(edit));
    try cwd().setFilePermissions(sample.io, tool, .executable_file, .{});
    try put(a, sample.io, lib, "notes", "stale\n");
    try t.expectError(error.WrongLibrary, sample.writeLibrary(edit));
    try put(a, sample.io, lib, "notes", "old\n");
    try cwd().symLink(sample.io, "notes", try fs.path.join(a, &.{ lib, "link" }), .{});
    try t.expectError(error.WrongLibrary, sample.writeLibrary(edit));
    try cwd().deleteFile(sample.io, try fs.path.join(a, &.{ lib, "link" }));
    try sample.expectUnchanged(before);
    try sample.writeLibrary(edit);
}

test "release: write-library checks the destination before it changes either pin" {
    const t = testing;
    const sample: *LibrarySample = try .init();
    defer sample.deinit();
    const a = sample.a;
    _ = try sample.commit("before", .empty);
    const before = try sample.state();
    const edit = try sample.edited(try filesFrom(a, &.{.{ "src", "after\n" }}));
    try sample.writeLibrary(edit);
    const after = try sample.state();
    const dest = try sample.installed();
    try put(a, sample.io, dest, "src", "stale\n");
    try sample.restore(before);
    const stale = try sample.state();
    try t.expectError(error.WrongLibrary, sample.writeLibrary(edit));
    try sample.expectUnchanged(stale);
    try cwd().deleteTree(sample.io, dest);
    try put(a, sample.io, fs.path.dirname(dest).?, library_name, "a file\n");
    const file = try sample.state();
    try t.expectError(error.WrongLibrary, sample.writeLibrary(edit));
    try sample.expectUnchanged(file);
    try cwd().deleteFile(sample.io, dest);
    try cwd().createDir(sample.io, dest, .default_dir);
    try sample.writeLibrary(edit);
    try sample.expectUnchanged(after);
}

test "release: a conflict in another pin stops write-library before the home gets a library" {
    const sample: *LibrarySample = try .init();
    defer sample.deinit();
    const a = sample.a;
    _ = try sample.commit("before", .empty);
    const pins = (try sample.state()).pins;
    const conflict = "<<<<<<< ours\nconst other = 1;\n=======\nconst other = 2;\n>>>>>>> theirs\n";
    try put(a, sample.io, sample.at, pins_file, try mem.concat(a, u8, &.{ pins, conflict }));
    const before = try sample.state();
    const edit = try sample.edited(try filesFrom(a, &.{.{ "src", "after\n" }}));
    try testing.expectError(error.ResolveOtherPins, sample.writeLibrary(edit));
    try sample.expectUnchanged(before);
}

test "release: a failed write leaves write-library retryable, and nothing in the home but a finished library" {
    const t = testing;
    const sample: *LibrarySample = try .init();
    defer sample.deinit();
    const a = sample.a;
    _ = try sample.commit("before", .empty);
    var before = try sample.state();
    const edit = try sample.edited(try filesFrom(a, &.{.{ "src", "after\n" }}));
    sample.denyStaging("pins.zig");
    try t.expectError(error.AccessDenied, sample.writeLibrary(edit));
    try sample.expectUnchanged(before);
    sample.deny(library_name);
    try t.expectError(error.AccessDenied, sample.writeLibrary(edit));
    try sample.expectUnchanged(before);
    sample.deny("pins.zig");
    try t.expectError(error.AccessDenied, sample.writeLibrary(edit));
    sample.io = t.io;
    // The new library has the same files as the old one.
    before.libraries *= 2;
    try sample.expectUnchanged(before);
    try sample.writeLibrary(edit);
    try t.expect(mem.endsWith(u8, try sample.read(patch_file), "\n+after\n"));
    try put(a, sample.io, sample.at, patch_file, before.text);
    try t.expectError(error.PinsDisagree, sample.writeLibrary(edit));
}

test "release: repinning preserves comments, spacing and unrelated checksums" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const source =
        \\pub const library_digest = "{s}"; // Source
        \\pub const library: Input = .{{
        \\  .sha256  =  "{s}", // Archive
        \\}};
        \\pub const other: Input = .{{ .sha256 = "b" }};
    ;
    const old = try fmt.allocPrint(a, source, .{ "a", "b" });
    const new = try fmt.allocPrint(a, source, .{ "x", "y" });
    try testing.expectEqualStrings(new, try repin(a, old, "x", "y"));
}
