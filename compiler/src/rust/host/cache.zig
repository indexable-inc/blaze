//! Cache lifetime matches the immutable input snapshots and private outputs.
//! A rerun directive cannot narrow the read grant. Hash the entire grant so
//! an omitted rerun line cannot hide an input from the cache.
const std = @import("std");
const dense = @import("../../store/dense.zig");
const host = @import("mod.zig");
const Known = @import("known.zig").Known;
const corpus = @import("../package/corpus.zig");
const Env = @import("../package/model.zig").Env;
const Unit = @import("../package/units.zig").Unit;
const Runtime = environment.Runtime;
const S = []const u8;
const A = std.mem.Allocator;
const Hash = std.crypto.hash.Blake3;
const environment = @import("environment.zig");
const ArrayList = std.ArrayList;
const Io = std.Io;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const meta = std.meta;
const Digest = [32]u8;
const Dir = std.Io.Dir;

const file_hash = @import("../../store/file_hash.zig");
pub const add = file_hash.add;
pub const finish = file_hash.finish;
pub const fileHash = file_hash.of;

const Entry = struct {
    path: S,
    digest: ?Digest,

    fn less(_: void, l: Entry, r: Entry) bool {
        return mem.lessThan(u8, l.path, r.path);
    }
};
/// How the same script fails again with the same inputs and compiler. A limit, or a machine that was busy, is not here.
pub const Final = enum {
    HostGuestFailed,
    BuildScriptDiagnostic,
    MissingSystemLibrary,
    UnansweredCompilerProbe,

    pub fn of(err: anyerror) ?Final {
        return meta.stringToEnum(Final, @errorName(err));
    }

    fn raise(f: Final) error{ HostGuestFailed, BuildScriptDiagnostic, MissingSystemLibrary, UnansweredCompilerProbe } {
        return switch (f) {
            .HostGuestFailed => error.HostGuestFailed,
            .BuildScriptDiagnostic => error.BuildScriptDiagnostic,
            .MissingSystemLibrary => error.MissingSystemLibrary,
            .UnansweredCompilerProbe => error.UnansweredCompilerProbe,
        };
    }
};
const Refused = struct { err: Final, said: S };

/// What is hashed. `made`: what a script wrote, with the directories that it could read, which are in the key of its
/// run.
pub const Tree = union(enum) { package, made: []const S };

/// Names what a script reads by a grant: a directory with all below it, or one file.
pub fn ofGrant(a: A, io: Io, path: S, known: ?*Known) !Digest {
    if ((try Dir.cwd().statFile(io, path, .{ .follow_symlinks = false })).kind == .file) {
        return Known.file(known, io, Dir.cwd(), path);
    }
    return if (known) |k| k.tree(a, path) else snapshot(a, io, path, .package, null);
}

/// Names what a script or a macro can read below `path`.
pub fn snapshot(a: A, io: Io, path: S, of: Tree, known: ?*Known) !Digest {
    return snapshotAt(a, io, Dir.cwd(), path, of, known);
}

pub fn snapshotAt(a: A, io: Io, parent: Dir, path: S, of: Tree, known: ?*Known) !Digest {
    var dir = try parent.openDir(io, path, .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(io);
    var walk = try dir.walk(a);
    defer walk.deinit();
    var entries: ArrayList(Entry) = .empty;
    while (try walk.next(io)) |item| {
        const target = item.kind == .directory and mem.eql(u8, item.basename, "target");
        if (of == .package and target and try isBuilt(io, item)) {
            walk.leave(io);
            continue;
        }
        if (entries.items.len >= 1 << 20) return error.HostTreeTooLarge;
        try entries.append(a, .{
            .path = try a.dupe(u8, item.path),
            .digest = switch (item.kind) {
                .file => try Known.file(known, io, dir, item.path),
                .directory => null,
                // A script can follow it only to what is hashed here or as another grant.
                .sym_link => blk: {
                    switch (of) {
                        .package => {},
                        .made => |grants| break :blk try link(a, io, dir, item.path, path, grants),
                    }
                    var buffer: [fs.max_path_bytes]u8 = undefined;
                    var h = Hash.init(.{});
                    add(&h, "link");
                    add(&h, buffer[0..try dir.readLink(io, item.path, &buffer)]);
                    break :blk finish(&h);
                },
                else => return error.UnsupportedHostFile,
            },
        });
    }
    mem.sort(Entry, entries.items, {}, Entry.less);
    var h = Hash.init(.{});
    for (entries.items) |item| {
        add(&h, item.path);
        if (item.digest) |d| add(&h, &d) else add(&h, "");
    }
    return finish(&h);
}

/// Cargo's outputs and ours change with every build. Cargo marks the directory so that tools leave it out. A package
/// can have others below it, each with outputs of its own.
fn isBuilt(io: Io, item: Dir.Walker.Entry) !bool {
    var dir = try item.dir.openDir(io, item.basename, .{ .follow_symlinks = false });
    defer dir.close(io);
    dir.access(io, "CACHEDIR.TAG", .{}) catch |err| return if (err == error.FileNotFound) false else err;
    return true;
}

/// A link that a script made. Whoever reads the output follows it without the script's sandbox, so it may only lead to
/// what the script could read. A place in the output itself counts from there: the directory follows the tools.
fn link(a: A, io: Io, dir: Dir, name: S, out: S, grants: []const S) !Digest {
    const to = dir.realPathFileAlloc(io, name, a) catch |err| return switch (err) {
        error.FileNotFound, error.SymLinkLoop => error.UnsupportedHostFile,
        else => err,
    };
    var h = Hash.init(.{});
    add(&h, "link");
    if (try inside(a, io, to, out)) |place| {
        add(&h, "output");
        add(&h, place);
        return finish(&h);
    }
    for (grants) |grant| {
        if (try inside(a, io, to, grant) != null) {
            add(&h, "grant");
            add(&h, to);
            return finish(&h);
        }
    }
    return error.UnsupportedHostFile;
}

/// The rest of `to` below `directory`.
fn inside(a: A, io: Io, to: S, directory: S) !?S {
    const real = try Dir.cwd().realPathFileAlloc(io, directory, a);
    if (!mem.startsWith(u8, to, real)) return null;
    const rest = to[real.len..];
    return if (rest.len == 0 or fs.path.isSep(rest[0])) rest else null;
}

/// The first link in `out` that leads to what the script could not read. A script may still be at work there, so one
/// that leads nowhere yet does not count, and neither does what is gone in the meantime.
pub fn escape(a: A, io: Io, out: S, grants: []const S) !?S {
    var dir = try Dir.cwd().openDir(io, out, .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(io);
    var walk = try dir.walkSelectively(a);
    defer walk.deinit();
    while (try walk.next(io)) |item| switch (item.kind) {
        .directory => {
            if (mem.eql(u8, item.path, fs.path.basename(try environment.temporary(a, out)))) continue;
            walk.enter(io, item) catch |err| if (err != error.FileNotFound) return err;
        },
        .sym_link => _ = link(a, io, dir, item.path, out, grants) catch |err| {
            if (err != error.UnsupportedHostFile) return err;
            const to = dir.realPathFileAlloc(io, item.path, a) catch |e| switch (e) {
                error.FileNotFound, error.SymLinkLoop => continue,
                else => return e,
            };
            return try mem.concat(a, u8, &.{ out, "/", item.path, " leads to ", to });
        },
        else => {},
    };
    return null;
}

/// The directory of a registry package, which a script may read while it holds what the registry's checksum covers.
pub const Published = struct { dir: S, checksum: Digest };

pub const Image = struct {
    module_id: Digest,
    /// `modules.run`. Its output directory belongs to no other.
    run: Digest,
    library: S,
    reads: []const S,
    /// Of the direct dependencies whose metadata it gets. `run` covers them.
    published: []const Published = &.{},
    source: S,
    runtime: Runtime,
    program: ?host.Program = null,
    /// Where the script runs and is recorded when it is not the cache's own place.
    place: ?struct { worker: S, records: Dir, probes: Dir } = null,

    /// All that the script may read besides its own package.
    fn readable(self: Image, a: A) ![]const S {
        const all = try a.alloc(S, self.reads.len + self.published.len);
        @memcpy(all[0..self.reads.len], self.reads);
        for (all[self.reads.len..], self.published) |*to, package| to.* = package.dir;
        return all;
    }
};

/// Identifies an output by what the script said and wrote, never by the tools
/// that ran it. Crates above it would otherwise get new ids, and be compiled
/// again, with each build of the worker or the probe. The directory's name
/// follows the tools too, so it counts only as a place.
fn said(stdout: S, out: S, generated: *const Digest) Digest {
    var h = Hash.init(.{});
    var parts = mem.splitSequence(u8, stdout, out);
    while (parts.next()) |part| add(&h, part);
    add(&h, generated);
    return finish(&h);
}

test "rust.host an output is the same whichever tools ran the script" {
    const t = std.testing;
    const tree: Digest = @splat(1);
    const first = said("cargo:root=/h/out-1/x\n", "/h/out-1", &tree);
    try t.expectEqual(first, said("cargo:root=/h/out-2/x\n", "/h/out-2", &tree));
    try t.expect(!mem.eql(u8, &first, &said("cargo:root=/h/out-1/y\n", "/h/out-1", &tree)));
    try t.expect(!mem.eql(u8, &first, &said("cargo:root=/h/out-1/x\n", "/h/out-1", &@splat(2))));
}

test "rust.host a build does not change what a package is, and its files and links do" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "target");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "target/kept", .data = "1" });
    const first = try snapshot(a, t.io, base, .package, null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "target/kept", .data = "2" });
    const other = try snapshot(a, t.io, base, .package, null);
    try t.expect(!mem.eql(u8, &first, &other)); // nothing says that it was built
    try tmp.dir.writeFile(t.io, .{ .sub_path = "target/CACHEDIR.TAG", .data = "" });
    const marked = try snapshot(a, t.io, base, .package, null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "target/kept", .data = "3" });
    try t.expectEqual(marked, try snapshot(a, t.io, base, .package, null));
    // Of a package in this one. The names of its directories are all that is left.
    try tmp.dir.createDirPath(t.io, "crates/one/target");
    const nested = try snapshot(a, t.io, base, .package, null);
    try t.expect(!mem.eql(u8, &marked, &nested));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "crates/one/target/kept", .data = "1" });
    try t.expect(!mem.eql(u8, &nested, &try snapshot(a, t.io, base, .package, null)));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "crates/one/target/CACHEDIR.TAG", .data = "" });
    const built = try snapshot(a, t.io, base, .package, null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "crates/one/target/kept", .data = "2" });
    try t.expectEqual(built, try snapshot(a, t.io, base, .package, null));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "crates/one/kept", .data = "2" });
    try t.expect(!mem.eql(u8, &built, &try snapshot(a, t.io, base, .package, null)));
    try tmp.dir.deleteTree(t.io, "crates");
    try t.expectEqual(marked, try snapshot(a, t.io, base, .package, null));
    try tmp.dir.symLink(t.io, "a", "link", .{});
    const linked = try snapshot(a, t.io, base, .package, null);
    try t.expect(!mem.eql(u8, &marked, &linked));
    try tmp.dir.deleteFile(t.io, "link");
    try tmp.dir.symLink(t.io, "b", "link", .{});
    try t.expect(!mem.eql(u8, &linked, &try snapshot(a, t.io, base, .package, null)));
}

test "rust.host a link in an output leads only to what the script could read" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const at = struct {
        fn f(b: A, root: S, name: S) !S {
            return fs.path.join(b, &.{ root, name });
        }
    }.f;
    for ([_]S{ "one", "two", "app", "app-secret" }) |name| {
        try tmp.dir.createDirPath(t.io, name);
        try tmp.dir.writeFile(t.io, .{ .sub_path = try at(a, name, "file"), .data = "1" });
    }
    const grants = [_]S{try at(a, base, "app")};
    const Case = struct { to: S, good: bool };
    for ([_]Case{
        .{ .to = "file", .good = true },
        .{ .to = "../app/file", .good = true },
        .{ .to = "../app", .good = true },
        .{ .to = "../app-secret/file", .good = false },
        .{ .to = "../app/../app-secret", .good = false },
        .{ .to = "/", .good = false },
        .{ .to = "nothing", .good = false },
        .{ .to = "link", .good = false },
    }) |case| {
        var got: [2]Digest = undefined;
        for ([_]S{ "one", "two" }, &got) |out, *digest| {
            const name = try at(a, out, "link");
            try tmp.dir.symLink(t.io, case.to, name, .{});
            defer tmp.dir.deleteFile(t.io, name) catch {};
            const answer = snapshot(a, t.io, try at(a, base, out), .{ .made = &grants }, null);
            if (case.good) digest.* = try answer else try t.expectError(error.UnsupportedHostFile, answer);
        }
        if (case.good) try t.expectEqual(got[0], got[1]);
    }
    const plain = try snapshot(a, t.io, try at(a, base, "one"), .{ .made = &grants }, null);
    try tmp.dir.symLink(t.io, try at(a, base, "one/file"), "one/link", .{});
    const absolute = try snapshot(a, t.io, try at(a, base, "one"), .{ .made = &grants }, null);
    try t.expect(!mem.eql(u8, &plain, &absolute));
    try tmp.dir.symLink(t.io, "file", "two/link", .{});
    try t.expectEqual(absolute, try snapshot(a, t.io, try at(a, base, "two"), .{ .made = &grants }, null));
}

test "rust.host two roots share a run whatever the order of what it may read" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "x", "y" }) |name| try tmp.dir.createDirPath(t.io, name);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "worker", .data = "" });
    const x, const y, const worker = .{
        try fs.path.join(a, &.{ base, "x" }),
        try fs.path.join(a, &.{ base, "y" }),
        try fs.path.join(a, &.{ base, "worker" }),
    };
    var cache = Cache{ .arena = a, .runner = .{ .io = t.io, .worker = worker } };
    var keys: [3]Digest = undefined;
    for (&keys, [_][]const S{ &.{ x, y }, &.{ y, x }, &.{x} }) |*key, reads| {
        cache.runner.reads = reads;
        key.* = try cache.inputs(a, worker, x, null, "/out");
    }
    try t.expectEqualDeep(keys[0], keys[1]);
    try t.expect(!mem.eql(u8, &keys[0], &keys[2]));
}

test "rust.host 5014 a missing input in a granted sibling stays in the cache key" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_]S{ "app", "data" }) |name| try tmp.dir.createDirPath(t.io, name);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "worker", .data = "" });
    const app = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    const data = try tmp.dir.realPathFileAlloc(t.io, "data", a);
    const worker = try tmp.dir.realPathFileAlloc(t.io, "worker", a);
    const input = "data/input.txt";
    // A narrower rerun list for app cannot narrow the grant for data.
    const Edit = union(enum) { write: S, delete, repeat };
    const steps = [_]Edit{
        .{ .write = "first" }, .repeat, .{ .write = "other" }, .delete,
        .{ .write = "again" }, .repeat, .{ .write = "third" },
    };
    for ([_]?Digest{ null, @as(Digest, @splat(1)) }) |own| {
        var previous: ?Digest = null;
        for (steps) |edit| {
            switch (edit) {
                .write => |value| try tmp.dir.writeFile(t.io, .{ .sub_path = input, .data = value }),
                .delete => try tmp.dir.deleteFile(t.io, input),
                .repeat => {},
            }
            var cache = Cache{
                .arena = a,
                .runner = .{ .io = t.io, .worker = worker, .reads = &.{data} },
                .immutable = true,
            };
            const key = try cache.inputs(a, worker, app, own, "/out");
            var buffer = Io.Writer.Allocating.init(a);
            var report: @import("script_inputs.zig").Report = .{ .a = a, .out = &buffer.writer };
            cache.script_inputs = &report;
            try t.expectEqual(key, try cache.inputs(a, worker, app, own, "/out"));
            try t.expectEqualStrings(data, report.current.items[1].path);
            try t.expectEqual(try snapshot(a, t.io, data, .package, null), report.current.items[1].digest);
            if (previous) |old| try t.expectEqual(edit == .repeat, mem.eql(u8, &old, &key));
            previous = key;
        }
    }
}

const Transcript = @import("records.zig").Transcript;
/// Raise it when `Cache.inputs`, `said`, `modules.run` or `Store.image` puts other parts into a key.
pub const version = "script-v5";
const Record = struct { result: host.Output, generated: Digest };
pub const Cache = struct {
    script_inputs: ?*@import("script_inputs.zig").Report = null,
    arena: A,
    runner: host.Runner,
    store: ?Dir = null,
    records: std.AutoHashMapUnmanaged(Digest, Record) = .empty,
    executions: usize = 0,
    /// Nanoseconds that those took.
    running: u64 = 0,

    /// Only read stored transcripts. Never start a guest.
    replay: bool = false,
    /// Outputs say what their scripts asked `rustc`, for a reader that compares the answers.
    tells: bool = false,
    /// Granted files and trees cannot change while this cache lives, so each
    /// is hashed once. Output directories are checked on every use.
    immutable: bool = false,
    hashes: std.StringHashMapUnmanaged(Digest) = .empty,

    /// For packages that are being edited.
    reruns: ?*@import("reruns.zig").Reruns = null,
    /// Names what expands the macros that a script calls.
    macros: S = "",
    known: ?*Known = null,

    /// What a supply knows of the units before the one it is asked for. `macros` names their macro crates, and `keys`
    /// also the one asked for.
    pub const Before = struct { keys: []const Digest, macros: []const ?Digest, outputs: []const ?host.Output };

    /// For a script or a macro crate with the key `seed` that is made with what macros gave, by what runs those
    /// (`macros`). It finds the answers, and `with` them is the key by which the script is stored: new answers of the
    /// same text start nothing again.
    fn asks(self: *const Cache, seed: Digest) Digest {
        return pair("asks", &seed, self.macros);
    }

    pub fn with(seed: Digest, answers: Digest) Digest {
        return pair("answers", &seed, &answers);
    }

    fn pair(name: S, x: S, y: S) Digest {
        var h = Hash.init(.{});
        for ([_]S{ name, x, y }) |part| add(&h, part);
        return finish(&h);
    }

    pub fn hashed(self: *Cache, a: A, path: S, kind: enum { file, tree }) !Digest {
        if (self.immutable) if (self.hashes.get(path)) |digest| return digest;
        const digest = switch (kind) {
            .file => try Known.file(self.known, self.runner.io, Dir.cwd(), path),
            .tree => try ofGrant(a, self.runner.io, path, self.known),
        };
        if (self.immutable) try self.hashes.put(self.arena, try self.arena.dupe(u8, path), digest);
        return digest;
    }

    fn inputs(self: *Cache, a: A, library: S, source: S, tree: ?Digest, out: S) !Digest {
        var h = Hash.init(.{});
        for ([_]S{ self.runner.worker, library }) |path| {
            add(&h, path);
            add(&h, &try self.hashed(a, path, .file));
        }
        if (self.runner.program) |program| {
            add(&h, "program");
            switch (program) {
                .macro_library => |path| {
                    add(&h, path);
                    add(&h, &try self.hashed(a, path, .file));
                },
                .script => |maybe| if (maybe) |tools| {
                    for ([_]S{ tools.zig, tools.shims, &tools.digest }) |part| add(&h, part);
                    for (tools.libraries) |lib| {
                        for ([_]S{ lib.name, lib.version, lib.cflags, lib.libs }) |part| add(&h, part);
                    }
                },
            }
        }
        add(&h, source);
        const own = tree orelse try self.hashed(a, source, .tree);
        add(&h, &own);
        if (self.script_inputs) |report| {
            report.current.clearRetainingCapacity();
            try report.tree(source, own);
        }
        var count: [8]u8 = undefined;
        mem.writeInt(u64, &count, self.runner.reads.len, .little);
        add(&h, &count);
        // They come in the order of the root's units, and roots share a run.
        const reads = try a.dupe(S, self.runner.reads);
        mem.sort(S, reads, {}, struct {
            fn before(_: void, x: S, y: S) bool {
                return mem.lessThan(u8, x, y);
            }
        }.before);
        for (reads) |path| {
            add(&h, path);
            const digest = try self.hashed(a, path, .tree);
            add(&h, &digest);
            if (self.script_inputs) |report| try report.tree(path, digest);
        }
        add(&h, out);
        return finish(&h);
    }

    /// `without` names the libraries that are not here, for the run that is for checking only.
    fn script(self: *Cache, image: Image, env: []const Env, without: []const S) !host.Output {
        var tmp = heap.ArenaAllocator.init(self.arena);
        defer tmp.deinit();
        const a = tmp.allocator();
        const io = self.runner.io;
        const out = image.runtime.out_dir;
        // Grants are per script. The next package must not inherit this one's roots.
        const previous = self.runner.reads;
        const program = self.runner.program;
        defer {
            self.runner.reads = previous;
            self.runner.program = program;
        }
        self.runner.reads = image.reads;
        self.runner.program = image.program;
        const id = try self.key(a, image, without);
        if (self.records.get(id)) |record| {
            const generated = try self.made(a, image, out);
            if (!mem.eql(u8, &generated, &record.generated)) try self.changed(out);
            return record.result;
        }
        const saved = if (self.store) |dir| try self.kept(a, dir, id, image) else null;
        var result = if (saved) |entry| try self.runner.parse(self.arena, out, entry.stdout, entry.stderr) else blk: {
            if (self.replay) return error.MissingHostTranscript;
            var root = try Dir.cwd().openDir(io, out, .{ .iterate = true, .follow_symlinks = false });
            defer root.close(io);
            var it = root.iterate();
            // A run that was stopped left these, and no record tells what they are.
            while (try it.next(io)) |left| try root.deleteTree(io, left.name);
            self.executions += 1;
            if (without.len == 0) if (self.store) |dir| try gone(dir, io, try beside(a, id, ".without"));
            const start = Io.Timestamp.now(io, .awake);
            defer self.running += @intCast(start.untilNow(io, .awake).nanoseconds);
            for (image.published) |package| {
                var why: S = package.dir;
                corpus.intact(a, io, package.dir, package.checksum, &why) catch |err| {
                    self.runner.diagnostic = try self.arena.dupe(u8, why);
                    return err;
                };
            }
            // Only now: the grants are in the key by their files, and these by their checksums.
            self.runner.reads = try image.readable(a);
            break :blk try self.runner.run(self.arena, image.library, image.source, out, env);
        };
        result.out_dir = try self.arena.dupe(u8, out);
        const generated = if (saved) |entry| entry.generated else try self.made(a, image, out);
        if (saved == null) {
            if (self.store) |dir| {
                // Before the transcript, which counts only with them.
                const list = try beside(a, id, ".asked");
                if (self.runner.asked.len == 0) {
                    try gone(dir, io, list);
                } else {
                    try dir.writeFile(io, .{ .sub_path = list, .data = dense.bytes(self.runner.asked) });
                }
                const transcript = Transcript{
                    .generated = generated,
                    .stdout = result.stdout,
                    .stderr = result.stderr,
                };
                try transcript.publish(dir, io, id);
            }
        }
        result.digest = said(result.stdout, out, &generated);
        if (self.tells) {
            if (self.store) |dir| {
                result.asked = try self.asked(dir, id);
            }
        }
        try self.records.put(self.arena, id, .{ .result = result, .generated = generated });
        return result;
    }

    fn made(self: *Cache, a: A, image: Image, out: S) !Digest {
        const grants = try mem.concat(a, S, &.{ &.{image.source}, try image.readable(a) });
        return snapshot(a, self.runner.io, out, .{ .made = grants }, self.known) catch |err| {
            if (err == error.UnsupportedHostFile) {
                self.runner.diagnostic = if (try escape(a, self.runner.io, out, grants)) |what|
                    try self.arena.dupe(u8, what)
                else
                    try mem.concat(
                        self.arena,
                        u8,
                        &.{ out, " holds a link to nothing, or neither a file nor a directory" },
                    );
            }
            return err;
        };
    }

    fn changed(self: *Cache, out: S) error{ OutOfMemory, ChangedHostOutput }!noreturn {
        self.runner.diagnostic = try mem.concat(self.arena, u8, &.{ out, " is not as the recorded run left it" });
        return error.ChangedHostOutput;
    }

    /// The grants of `image` are the runner's.
    fn key(self: *Cache, a: A, image: Image, without: []const S) !Digest {
        var h = Hash.init(.{});
        add(&h, version);
        add(&h, &image.run);
        add(
            &h,
            &try self.inputs(
                a,
                image.library,
                image.source,
                if (self.reruns) |r| r.trees.get(image.module_id) else null,
                image.runtime.out_dir,
            ),
        );
        for (without) |name| add(&h, name);
        return finish(&h);
    }

    fn beside(a: A, id: Digest, kind: S) !S {
        return mem.concat(a, u8, &.{ &fmt.bytesToHex(id, .lower), kind });
    }

    fn gone(dir: Dir, io: Io, name: S) !void {
        dir.deleteFile(io, name) catch |err| if (err != error.FileNotFound) return err;
    }

    /// The script's output, or one for checking only where a system library is not here. Then a file beside the
    /// record that the script would have names those libraries, and they are in the key of the output that it has.
    /// A run of the script always comes first, so a library that is there again brings the whole output back.
    fn output(
        self: *Cache,
        a: A,
        units: []const Unit,
        index: usize,
        image: Image,
        metadata: []const ?[]const Env,
    ) !host.Output {
        const worker = self.runner.worker;
        const asking = self.runner.probes;
        const store = self.store;
        defer {
            self.runner.worker = worker;
            self.runner.probes = asking;
            self.store = store;
        }
        if (image.place) |place| {
            self.runner.worker = place.worker;
            self.store = place.records;
            if (self.runner.probes) |*probes| probes.dir = place.probes;
        }
        const ofScript = environment.ofScript;
        const env = try ofScript(a, units[index], image.runtime, metadata);
        const probes = self.runner.probes;
        const dir = self.store;
        if (self.replay or probes == null or dir == null) return self.decided(a, units, index, image, env, metadata);
        const by = fmt.bytesToHex(probes.?.by, .lower);
        const name = try beside(a, try self.keyOf(a, image, &.{}), try mem.concat(a, u8, &.{ ".refused-", by[0..16] }));
        if (dir.?.readFileAlloc(self.runner.io, name, a, .limited(8 << 20))) |text| {
            const old = std.json.parseFromSliceLeaky(Refused, a, text, .{}) catch return error.CorruptHostStore;
            self.runner.diagnostic = try self.arena.dupe(u8, old.said);
            return old.err.raise();
        } else |err| if (err != error.FileNotFound) return err;
        return self.decided(a, units, index, image, env, metadata) catch |err| {
            // Another SDK can let it pass, and the name of this record holds none. So can a library installed later.
            if (host.apple_sdk.among(self.runner.asked) or err == error.MissingSystemLibrary) return err;
            if (Final.of(err)) |final| {
                var file = try dir.?.createFileAtomic(self.runner.io, name, .{ .replace = true });
                defer file.deinit(self.runner.io);
                try file.file.writeStreamingAll(
                    self.runner.io,
                    try std.json.Stringify.valueAlloc(a, Refused{ .err = final, .said = self.runner.diagnostic }, .{}),
                );
                try file.replace(self.runner.io);
            }
            return err;
        };
    }

    fn decided(
        self: *Cache,
        a: A,
        units: []const Unit,
        index: usize,
        image: Image,
        env: []const Env,
        metadata: []const ?[]const Env,
    ) !host.Output {
        const ofScript = environment.ofScript;
        var without: []const S = undefined;
        if (self.script(image, env, &.{})) |whole| return whole else |err| switch (err) {
            error.MissingSystemLibrary => without = self.runner.missing,
            error.MissingHostTranscript => {
                const name = try beside(a, try self.keyOf(a, image, &.{}), ".without");
                const text = self.store.?.readFileAlloc(self.runner.io, name, self.arena, .limited(1 << 16)) catch |e|
                    return if (e == error.FileNotFound) err else e;
                var lines: ArrayList(S) = .empty;
                var it = mem.tokenizeScalar(u8, text, '\n');
                while (it.next()) |line| try lines.append(self.arena, line);
                without = lines.items;
            },
            else => return err,
        }
        const io = self.runner.io;
        const why = self.runner.diagnostic;
        if (!self.replay) {
            const source = try Dir.cwd().readFileAlloc(io, units[index].root, a, .limited(16 << 20));
            // The author's own way to read the crate on a machine that lacks the library, as docs.rs does.
            if (mem.find(u8, source, "\"DOCS_RS\"") == null) return error.MissingSystemLibrary;
        }
        var again = image;
        again.runtime.out_dir = try mem.concat(a, u8, &.{ image.runtime.out_dir, "-check" });
        const other = try mem.concat(
            a,
            Env,
            &.{ try ofScript(a, units[index], again.runtime, metadata), &.{.{ .name = "DOCS_RS", .value = "1" }} },
        );
        if (!self.replay) try Dir.cwd().createDirPath(io, again.runtime.out_dir);
        var result = self.script(again, other, without) catch |err| switch (err) {
            error.HostGuestFailed, error.BuildScriptDiagnostic, error.MissingSystemLibrary => return self.undecided(
                a,
                again,
                without,
                why,
                "with DOCS_RS it fails too",
            ),
            else => return err,
        };
        if (!self.replay) {
            for (result.ordered) |item| switch (item) {
                .cfg => |name| return self.undecided(
                    a,
                    again,
                    without,
                    why,
                    try fmt.allocPrint(self.arena, "with DOCS_RS it sets the cfg `{s}`", .{name}),
                ),
                .env => |v| return self.undecided(
                    a,
                    again,
                    without,
                    why,
                    try fmt.allocPrint(self.arena, "with DOCS_RS it sets the variable `{s}`", .{v.name}),
                ),
                .rerun_path,
                .rerun_env,
                .link_arg,
                .link_lib,
                .link_search,
                .check_cfg,
                .err,
                .warning,
                .metadata,
                => {},
            };
            for (units) |unit| {
                if (unit.build_script != index) continue;
                if (try host.undecided.cfgOf(a, io, fs.path.dirname(unit.root).?)) |name|
                    return self.undecided(
                        a,
                        again,
                        without,
                        why,
                        try fmt.allocPrint(
                            self.arena,
                            "the crate reads the cfg `{s}`, which only the script can set",
                            .{name},
                        ),
                    );
            }
            if (self.store) |dir| {
                try dir.writeFile(io, .{
                    .sub_path = try beside(a, try self.keyOf(a, image, &.{}), ".without"),
                    .data = try mem.join(a, "\n", without),
                });
            }
        }
        result.without = without;
        return result;
    }

    fn undecided(self: *Cache, a: A, image: Image, without: []const S, why: S, but: S) !host.Output {
        self.runner.diagnostic = try mem.concat(self.arena, u8, &.{ why, "\n", but });
        // First: no record without its files.
        const id = try self.keyOf(a, image, without);
        if (self.store) |dir| try gone(dir, self.runner.io, &fmt.bytesToHex(id, .lower));
        _ = self.records.remove(id);
        try Dir.cwd().deleteTree(self.runner.io, image.runtime.out_dir);
        return error.MissingSystemLibrary;
    }

    /// `key`, with the grants of `image`.
    fn keyOf(self: *Cache, a: A, image: Image, without: []const S) !Digest {
        const reads = self.runner.reads;
        const program = self.runner.program;
        defer {
            self.runner.reads = reads;
            self.runner.program = program;
        }
        self.runner.reads = image.reads;
        self.runner.program = image.program;
        return self.key(a, image, without);
    }

    /// The stored run with the files that it left. A reader refuses other files. Else the script runs again.
    fn kept(self: *Cache, a: A, dir: Dir, id: Digest, image: Image) !?Transcript {
        const out = image.runtime.out_dir;
        const found = try self.still(a, dir, id, out) orelse return null;
        const io = self.runner.io;
        const now: ?Digest = if (Dir.cwd().access(io, out, .{})) self.made(a, image, out) catch |err| switch (err) {
            // No recorded run left such a file.
            error.UnsupportedHostFile => null,
            else => return err,
        } else |err| switch (err) {
            error.FileNotFound => null,
            else => return err,
        };
        if (now) |x| if (mem.eql(u8, &x, &found.generated)) return found;
        if (self.replay) try self.changed(out);
        try gone(dir, io, &fmt.bytesToHex(id, .lower));
        try Dir.cwd().createDirPath(io, out);
        return null;
    }

    /// The stored run, if `rustc` would answer all that it asked as it did then. Else `out` is emptied for another.
    fn still(self: *Cache, a: A, dir: Dir, id: Digest, out: S) !?Transcript {
        const io = self.runner.io;
        const found = try Transcript.load(self.arena, dir, io, id) orelse return null;
        // A reader takes what the last run left.
        if (self.replay) return found;
        const list = try self.asked(dir, id);
        if (list.len == 0) return found;
        if (self.runner.probes) |probes| if (try probes.same(a, list)) return found;
        // First: a run that then fails leaves no record without its files.
        try gone(dir, io, &fmt.bytesToHex(id, .lower));
        try Dir.cwd().deleteTree(io, out);
        try Dir.cwd().createDirPath(io, out);
        return null;
    }

    /// What the stored run asked `rustc`.
    fn asked(self: *Cache, dir: Dir, id: Digest) ![]const host.probes.Asked {
        const text = dir.readFileAlloc(
            self.runner.io,
            try beside(self.arena, id, ".asked"),
            self.arena,
            .limited(1 << 20),
        ) catch |err| switch (err) {
            error.FileNotFound => return &.{},
            else => return err,
        };
        if (text.len % @sizeOf(host.probes.Asked) != 0) return error.CorruptProbeRecord;
        return @ptrCast(text);
    }

    /// By unit. A macro crate has an identity once the scripts it needs ran.
    pub const Collected = struct { outputs: []const ?host.Output, macros: []const ?Digest, scripts: []const ?Digest };

    /// Script dependencies do not enter the target crate namespace.
    /// Only visit units required to produce the selected targets' build outputs.
    pub fn required(a: A, units: []const Unit, targets: []const bool) ![]bool {
        if (units.len != targets.len) return error.InvalidHostTargetCount;
        const need = try a.alloc(bool, units.len);
        @memset(need, false);
        var index = units.len;
        while (index != 0) {
            index -= 1;
            const unit = units[index];
            // The crates that call a macro crate need its identity. A run over all plans asks for scripts one by one.
            if (targets[index] and (unit.target.kind == .proc_macro or unit.target.kind == .build)) need[index] = true;
            if (!need[index] and !targets[index]) continue;
            if (unit.build_script) |id| {
                if (id >= index or units[id].target.kind != .build) return error.InvalidBuildOrder;
                need[id] = true;
            }
            if (!need[index]) continue;
            for (unit.dependencies) |dep| {
                if (dep.unit >= index) return error.InvalidBuildOrder;
                need[dep.unit] = true;
            }
            for (unit.metadata_sources) |src| {
                if (src.script >= index or units[src.script].target.kind != .build) return error.InvalidBuildOrder;
                need[src.script] = true;
            }
        }
        return need;
    }

    /// Images are supplied by unit number. Metadata comes only from earlier
    /// scripts, never from a sibling or an ambient environment variable.
    pub fn execute(
        self: *Cache,
        a: A,
        units: []const Unit,
        targets: []const bool,
        images: []const ?Image,
    ) ![]const ?host.Output {
        if (images.len != units.len) return error.InvalidHostImageCount;
        const Given = struct {
            images: []const ?Image,

            pub fn image(given: @This(), _: []const Unit, index: usize, _: Before) !?Image {
                return given.images[index] orelse error.MissingBuildScriptImage;
            }

            pub fn answers(_: @This(), _: []const Unit, _: usize, _: Digest, _: Before) !?Digest {
                return error.MissingBuildScriptImage;
            }

            pub fn refused(_: @This(), _: usize, err: anyerror) !void {
                return err;
            }
        };
        for (units, images) |unit, image| {
            if (image != null and unit.target.kind != .build) return error.UnexpectedHostImage;
        }
        return (try self.collect(a, units, targets, Given{ .images = images })).outputs;
    }

    /// Like execute, for a supply that can only name a script's image once its key is known. `supply.answers` is asked
    /// first where the key needs what macros gave. `supply.refused` decides whether a failed script ends the run. When
    /// it returns, that script and everything that needs its output stay null.
    pub fn collect(self: *Cache, a: A, units: []const Unit, targets: []const bool, supply: anytype) !Collected {
        // A miss in the replay pass starts another pass over the entire plan.
        if (self.script_inputs) |report| {
            report.runs.clearRetainingCapacity();
            report.watches.clearRetainingCapacity();
        }
        if (self.reruns) |r| r.script_inputs = self.script_inputs;
        const need = try required(a, units, targets);
        const outputs = try a.alloc(?host.Output, units.len);
        const metadata = try a.alloc(?[]const Env, units.len);
        @memset(outputs, null);
        @memset(metadata, null);
        const macros = try a.alloc(?Digest, units.len);
        @memset(macros, null);
        const scripts = try a.alloc(?Digest, units.len);
        @memset(scripts, null);
        var planner = host.modules.Planner{ .a = a, .io = self.runner.io, .cache = self };
        const ids = try a.alloc(Digest, units.len);
        const ready = try a.alloc(bool, units.len);
        @memset(ready, false);
        for (units, 0..) |unit, index| {
            if (!need[index]) continue;
            const completed = if (unit.build_script) |id| blk: {
                if (id >= index) return error.InvalidBuildOrder;
                break :blk (outputs[id] orelse continue).digest;
            } else null;
            for (unit.dependencies) |dep| {
                if (!ready[dep.unit]) break;
            } else {
                ids[index] = try planner.next(unit, ids[0..index], completed);
                ready[index] = true;
                if (unit.target.kind == .proc_macro) {
                    macros[index] = if (planner.expands(unit)) self.asks(ids[index]) else ids[index];
                }
            }
            if (!ready[index] or unit.target.kind != .build) continue;
            const expands = planner.expands(unit);
            scripts[index] = if (expands) self.asks(ids[index]) else ids[index];
            for (unit.metadata_sources) |src| {
                if (outputs[src.script] == null) break;
            } else {
                const before: Before = .{ .keys = ids[0 .. index + 1], .macros = macros[0..index], .outputs = outputs };
                if (expands) {
                    const answers = supply.answers(units, index, scripts[index].?, before) catch |err| {
                        if (err == error.OutOfMemory) return error.OutOfMemory;
                        try supply.refused(index, err);
                        continue;
                    } orelse continue;
                    ids[index] = with(ids[index], answers);
                    scripts[index] = ids[index];
                }
                const result = self.supplied(a, units, index, before, metadata, supply) catch |err| {
                    if (err == error.OutOfMemory) return error.OutOfMemory;
                    try supply.refused(index, err);
                    continue;
                } orelse continue;
                outputs[index] = result;
                metadata[index] = try result.metadata(a);
            }
        }
        return .{ .outputs = outputs, .macros = macros, .scripts = scripts };
    }

    fn supplied(
        self: *Cache,
        a: A,
        units: []const Unit,
        index: usize,
        before: Before,
        metadata: []const ?[]const Env,
        supply: anytype,
    ) !?host.Output {
        const unit = units[index];
        const image = try supply.image(units, index, before) orelse return null;
        const outputs = before.outputs;
        if (!mem.eql(u8, &before.keys[index], &image.module_id)) return error.StaleHostModule;
        if (!mem.eql(u8, unit.package.dir, image.source)) return error.ManifestGrantMismatch;
        var granted = image;
        // It gets these scripts' variables, and they name files that those wrote.
        var reads: ArrayList(S) = .empty;
        try reads.appendSlice(a, image.reads);
        for (unit.metadata_sources) |src| {
            const dir = outputs[src.script].?.out_dir;
            for (reads.items) |read| {
                if (mem.eql(u8, read, dir)) break;
            } else try reads.append(a, dir);
        }
        granted.reads = reads.items;
        const before_run = self.executions;
        var result = try self.output(a, units, index, granted, metadata[0..index]);
        if (self.script_inputs) |report| {
            const seen = if (self.reruns) |r| r.seen.get(index) else null;
            try report.ran(
                index,
                image.module_id,
                image.run,
                if (seen) |s| s.seed else null,
                self.executions != before_run,
            );
        }
        var without: ArrayList(S) = .empty;
        try without.appendSlice(self.arena, result.without);
        for (unit.metadata_sources) |src| {
            for (outputs[src.script].?.without) |name| {
                for (without.items) |old| {
                    if (mem.eql(u8, old, name)) break;
                } else try without.append(self.arena, name);
            }
        }
        if (without.items.len == 0) return result;
        result.without = without.items;
        // Whatever is built over it knows, even where the script said what it always says.
        var h = Hash.init(.{});
        add(&h, &result.digest);
        for (without.items) |name| add(&h, name);
        result.digest = finish(&h);
        return result;
    }
};

test "rust.host a script follows what its macros gave, and not what ran them" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const Supply = struct {
        /// By unit: what its macros give.
        given: []const S,
        asked: usize = 0,

        pub fn image(_: *@This(), _: []const Unit, _: usize, _: Cache.Before) !?Image {
            return null;
        }

        pub fn answers(s: *@This(), _: []const Unit, index: usize, _: Digest, _: Cache.Before) !?Digest {
            s.asked += 1;
            var h = Hash.init(.{});
            add(&h, s.given[index]);
            return finish(&h);
        }

        pub fn refused(_: *@This(), _: usize, err: anyerror) !void {
            return err;
        }
    };
    // A macro crate, one that calls it, a library that gives the macros on, and three scripts.
    const kinds = [_]struct { @FieldType(@FieldType(Unit, "target"), "kind"), []const usize }{
        .{ .proc_macro, &.{} }, .{ .proc_macro, &.{0} }, .{ .lib, &.{0} }, .{ .build, &.{0} },
        .{ .build, &.{2} },     .{ .build, &.{} },
    };
    var units: [kinds.len]Unit = undefined;
    for (&units, kinds, 0..) |*unit, kind, i| {
        const name = try fmt.allocPrint(a, "p{d}", .{i});
        try tmp.dir.createDirPath(t.io, name);
        const dir = try tmp.dir.realPathFileAlloc(t.io, name, a);
        const root = try fs.path.join(a, &.{ dir, "root.rs" });
        try Dir.cwd().writeFile(t.io, .{ .sub_path = root, .data = "" });
        const deps = try a.alloc(meta.Elem(@FieldType(Unit, "dependencies")), kind[1].len);
        for (deps, kind[1]) |*dep, k| dep.* = .{ .unit = k, .extern_name = "d" };
        unit.* = .{
            .package = .{ .dir = dir, .name = name, .version = "1.0.0" },
            .target = .{ .kind = kind[0], .name = name, .path = "root.rs" },
            .root = root,
            .crate_name = name,
            .edition = .rust2021,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &.{},
            .dependencies = deps,
            .build_script = null,
            .host = true,
            .harness = false,
        };
    }
    const same: []const S = &.{ "", "", "", "x", "y", "" };
    var found: [3]Cache.Collected = undefined;
    for (&found, [_]S{ "one", "two", "two" }, [_][]const S{
        same,
        same,
        &.{ "", "", "", "x", "z", "" },
    }) |*to, library, given| {
        var c: Cache = .{ .arena = a, .runner = .{ .io = t.io, .worker = "" }, .macros = library };
        var supply: Supply = .{ .given = given };
        to.* = try c.collect(a, &units, &@as([kinds.len]bool, @splat(true)), &supply);
        try t.expectEqual(2, supply.asked);
    }
    try t.expectEqualDeep(found[0].scripts, found[1].scripts);
    for (found[1].scripts, found[2].scripts, 0..) |x, y, i| try t.expectEqual(i != 4, meta.eql(x, y));
    // The program of a macro crate that is itself made with macros is made again.
    for (found[0].macros, found[1].macros, 0..) |x, y, i| try t.expectEqual(i != 1, meta.eql(x, y));
}
