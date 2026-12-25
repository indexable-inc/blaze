//! A batch borrows immutable sparse index rows. Only its producer mutates Cache.
const std = @import("std");
const staging = @import("gh_fetch.zig");
const fetch = @import("fetch.zig");
const Version = @import("semver.zig").Version;
const Cache = @import("mod.zig").Cache;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const fmt = std.fmt.allocPrint;
const crypto = std.crypto;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;

pub fn registryName(key: S) !S {
    // The name has no dots. A prerelease may contain both dots and dashes.
    const dot = mem.indexOfScalar(u8, key, '.') orelse return error.InvalidVersion;
    const dash = mem.lastIndexOfScalar(u8, key[0..dot], '-') orelse return error.InvalidRegistryName;
    try fetch.validate(key[0..dash]);
    _ = try Version.parse(key[dash + 1 ..]);
    return key[0..dash];
}

const Job = struct {
    key: S,
    name: S,
    line: S,
    failure: ?anyerror = null,

    fn init(cache: *Cache, key: S) !Job {
        const name = try registryName(key);
        const version = key[name.len + 1 ..];
        for (try cache.records(name)) |record| {
            if (mem.eql(u8, record.text, version)) return .{ .key = key, .name = name, .line = record.line };
        }
        return error.MissingRegistryVersion;
    }

    fn run(job: Job, a: A, io: Io, dir: Io.Dir, src: S, client: *fetch.Client) !void {
        const row = try std.json.parseFromSliceLeaky(struct {
            name: S,
            vers: S,
            cksum: S,
        }, a, job.line, .{ .ignore_unknown_fields = true });
        if (!mem.eql(u8, job.name, row.name) or !mem.eql(u8, job.key[job.name.len + 1 ..], row.vers)) {
            return error.IndexIdentityMismatch;
        }
        const path = try fmt(a, "{s}.crate", .{job.key});
        const saved = dir.readFileAlloc(io, path, a, .limited(64 << 20)) catch |err| switch (err) {
            error.FileNotFound => null,
            else => return err,
        };
        if (saved) |bytes| {
            publish(a, io, src, job.key, bytes, row.cksum) catch |err| switch (err) {
                error.CrateChecksumMismatch => return job.download(a, io, dir, src, client, path, row.cksum),
                else => return err,
            };
            return;
        }
        try job.download(a, io, dir, src, client, path, row.cksum);
    }

    fn download(job: Job, a: A, io: Io, dir: Io.Dir, src: S, client: *fetch.Client, path: S, checksum: S) !void {
        const uri = if (client.mirror) |m|
            try m.archive(a, job.name, job.key[job.name.len + 1 ..], checksum)
        else
            try fmt(a, "https://static.crates.io/crates/{s}/{s}", .{ job.name, path });
        const bytes = try client.get(a, uri);
        try verify(bytes, checksum);
        var part = try dir.createFileAtomic(io, path, .{ .replace = true });
        defer part.deinit(io);
        try part.file.writeStreamingAll(io, bytes);
        try part.replace(io);
        try unpackVerified(a, io, src, job.key, bytes);
    }
};

const Batch = struct {
    mirror: ?fetch.Mirror = null,
    jobs: []Job,
    dir: Io.Dir,
    src: S,
    io: Io,
    next: std.atomic.Value(usize) = .init(0),

    fn work(b: *Batch) Io.Cancelable!void {
        var client = fetch.Client.init(heap.smp_allocator, b.io);
        client.mirror = b.mirror;
        defer client.deinit();
        var scratch = heap.ArenaAllocator.init(heap.smp_allocator);
        defer scratch.deinit();
        while (true) {
            const i = b.next.fetchAdd(1, .monotonic);
            if (i >= b.jobs.len) return;
            _ = scratch.reset(.free_all);
            const job = &b.jobs[i];
            job.run(scratch.allocator(), b.io, b.dir, b.src, &client) catch |err| {
                if (err == error.Canceled) return error.Canceled;
                job.failure = err;
            };
        }
    }
};

pub fn install(a: A, io: Io, base: S, src: S, cache: *Cache, keys: []const S, w: *Io.Writer) !void {
    if (keys.len == 0) return;
    const path = try fs.path.join(a, &.{ base, "crates" });
    defer a.free(path);
    const dir = try Io.Dir.cwd().createDirPathOpen(io, path, .{});
    defer dir.close(io);
    const jobs = try a.alloc(Job, keys.len);
    defer a.free(jobs);
    for (keys, jobs) |key, *job| {
        job.* = Job.init(cache, key) catch |err| {
            try w.print("index {s} {s}\n", .{ key, @errorName(err) });
            try w.flush();
            return err;
        };
    }
    var batch: Batch = .{ .jobs = jobs, .io = io, .src = src, .dir = dir };
    var scratch = heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    if (cache.mirror) |mirror| {
        const arena = scratch.allocator();
        var client = fetch.Client.init(a, io);
        defer client.deinit();
        client.mirror = mirror;
        const data = try client.get(arena, try fmt(arena, "{s}config.json", .{mirror.base}));
        const config = try std.json.parseFromSliceLeaky(struct { dl: S }, arena, data, .{
            .ignore_unknown_fields = true,
        });
        batch.mirror = mirror;
        batch.mirror.?.dl = config.dl;
    }
    var group: Io.Group = .init;
    defer group.cancel(io);
    for (0..@min(12, jobs.len)) |_| group.async(io, Batch.work, .{&batch});
    try group.await(io);
    var failed: usize = 0;
    for (jobs) |job| {
        if (job.failure) |err| {
            if (err == error.RegistryUnauthorized or err == error.RegistryForbidden) return err;
            failed += 1;
            if (failed <= 20) try w.print("fetch {s} {s}\n", .{ job.key, @errorName(err) });
        }
    }
    try w.print("sources {d}/{d} installed\n", .{ jobs.len - failed, jobs.len });
    try w.flush();
    if (failed != 0) return error.CrateInstallFailed;
}

test "rust.package corpus pins full versions before using the filesystem" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var cache: Cache = .{ .until = null, .a = a, .io = t.io, .index_dir = "", .src_dir = "" };
    const line =
        \\{"name":"part-a","vers":"1.2.3-pre-1+meta","yanked":false,"cksum":"abc"}
    ;
    try cache.headers.put(a, "part-a", try @import("index.zig").parse(a, line));
    const job = try Job.init(&cache, "part-a-1.2.3-pre-1+meta");
    try t.expectEqualStrings("part-a", job.name);
    try t.expectEqualStrings(line, job.line);
    try t.expectError(error.MissingRegistryVersion, Job.init(&cache, "part-a-1.2.3-pre-1"));
    try t.expectError(error.InvalidRegistryName, Job.init(&cache, "part/a-1.2.3"));
    try t.expectError(error.InvalidVersion, Job.init(&cache, "part-a-1.2.3+../escape"));
}

const flate = std.compress.flate;
const max_expanded = 512 * 1024 * 1024;

fn verify(bytes: S, checksum: S) !void {
    if (bytes.len > 64 * 1024 * 1024) return error.CrateArchiveTooLarge;
    var digest: [32]u8 = undefined;
    crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
    if (!mem.eql(u8, &std.fmt.bytesToHex(digest, .lower), checksum)) return error.CrateChecksumMismatch;
}

fn component(part: S) !void {
    if (part.len == 0 or mem.eql(u8, part, ".") or mem.eql(u8, part, "..") or
        mem.findAny(u8, part, "/\\:\x00") != null) return error.InvalidCratePath;
    if (@import("builtin").os.tag == .windows and (part[part.len - 1] == '.' or part[part.len - 1] == ' ')) {
        return error.InvalidCratePath;
    }
}

fn relative(key: S, entry: std.tar.Iterator.File) !S {
    if (entry.kind == .sym_link or entry.link_name.len != 0) return error.CrateLink;
    const name = entry.name;
    const path = if (entry.kind == .directory and mem.endsWith(u8, name, "/")) name[0 .. name.len - 1] else name;
    var parts = mem.splitScalar(u8, path, '/');
    if (!mem.eql(u8, parts.first(), key)) return error.InvalidCratePrefix;
    if (path.len == key.len) {
        if (entry.kind != .directory) return error.InvalidCratePath;
        return "";
    }
    while (parts.next()) |part| try component(part);
    return path[key.len + 1 ..];
}

/// Hands each entry of the archive to `to`, and checks the archive to its last byte.
fn entries(a: A, key: S, bytes: S, to: anytype) !void {
    var input: Io.Reader = .fixed(bytes);
    const window = try a.alloc(u8, flate.max_window_len);
    defer a.free(window);
    var gzip: flate.Decompress = .init(&input, .gzip, window);
    // Count padding and extended headers too.
    var buffer: [8192]u8 = undefined;
    var limited = gzip.reader.limited(.limited(max_expanded + 1), &buffer);
    var name: [4096]u8 = undefined;
    var link: [4096]u8 = undefined;
    var it = std.tar.Iterator.init(&limited.interface, .{ .file_name_buffer = &name, .link_name_buffer = &link });
    var remaining: usize = 100_000;
    var manifest = false;
    var output: [16384]u8 = undefined;
    while (try it.next()) |entry| {
        if (remaining == 0) return error.TooManyCrateEntries;
        remaining -= 1;
        if (entry.size > max_expanded) return error.CrateArchiveTooLarge;
        const path = try relative(key, entry);
        switch (entry.kind) {
            .directory => {
                if (entry.size != 0) return error.InvalidCrateDirectory;
                if (path.len != 0) try to.directory(path);
            },
            .sym_link => return error.CrateLink,
            .file => {
                try to.file(path, &it, entry, &output);
                if (mem.eql(u8, path, "Cargo.toml")) manifest = true;
            },
        }
    }
    // The iterator stops at the first zero block, before the gzip trailer.
    while (true) {
        const n = try limited.interface.readSliceShort(&output);
        if (limited.remaining == .nothing) return error.CrateArchiveTooLarge;
        for (output[0..n]) |b| if (b != 0) return error.CrateTrailingData;
        if (n < output.len) break;
    }
    if (input.bufferedLen() != 0) return error.CrateTrailingData;
    if (!manifest) return error.MissingCrateManifest;
}

const Unpack = struct {
    io: Io,
    dir: Io.Dir,
    key: S,

    fn directory(u: Unpack, path: S) !void {
        try u.dir.createDirPath(u.io, path);
    }

    fn file(u: Unpack, path: S, it: *std.tar.Iterator, entry: std.tar.Iterator.File, output: []u8) !void {
        const dir = u.dir;
        const io = u.io;
        // As cargo does: a build script starts the package's own `configure`.
        const permissions: Io.File.Permissions = if (entry.mode & 0o111 != 0) .executable_file else .default_file;
        const made = dir.createFile(io, path, .{
            .exclusive = true,
            .permissions = permissions,
        }) catch |err| switch (err) {
            // On case-folding volumes tar extraction leaves the last spelling’s bytes.
            // The private staging tree contains only files and directories we created.
            error.PathAlreadyExists => blk: {
                std.debug.print("archive path collision {s}/{s}, replacing earlier entry\n", .{ u.key, path });
                break :blk try dir.createFile(io, path, .{ .permissions = permissions });
            },
            error.FileNotFound => blk: {
                try dir.createDirPath(io, fs.path.dirname(path) orelse return err);
                break :blk try dir.createFile(io, path, .{ .exclusive = true, .permissions = permissions });
            },
            else => return err,
        };
        defer made.close(io);
        var writer = made.writer(io, output);
        try it.streamRemaining(entry, &writer.interface);
        try writer.interface.flush();
    }
};

fn unpack(a: A, io: Io, tmp: S, key: S, bytes: S) !void {
    const dir = try Io.Dir.cwd().openDir(io, tmp, .{});
    defer dir.close(io);
    return entries(a, key, bytes, Unpack{ .io = io, .dir = dir, .key = key });
}

/// What an archive holds, by path.
const Listed = struct {
    a: A,
    files: std.StringHashMapUnmanaged([32]u8) = .empty,

    fn directory(_: *Listed, _: S) !void {}

    fn file(l: *Listed, path: S, it: *std.tar.Iterator, entry: std.tar.Iterator.File, output: []u8) !void {
        var h: Io.Writer.Hashing(crypto.hash.Blake3) = .init(output);
        try it.streamRemaining(entry, &h.writer);
        try h.writer.flush();
        var digest: [32]u8 = undefined;
        h.hasher.final(&digest);
        try l.files.put(l.a, try l.a.dupe(u8, path), digest);
    }
};

/// Whether `dir`, src/<name>-<version> of a corpus, holds the files of the archive with this checksum and nothing else.
/// `why` names the file of a refusal.
pub fn intact(a: A, io: Io, dir: S, checksum: [32]u8, why: *S) !void {
    const key = fs.path.basename(dir);
    const src = fs.path.dirname(dir) orelse return error.UnpublishedPackage;
    const base = fs.path.dirname(src) orelse return error.UnpublishedPackage;
    why.* = try mem.concat(a, u8, &.{ base, "/crates/", key, ".crate" });
    const bytes = Io.Dir.cwd().readFileAlloc(io, why.*, a, .limited(64 << 20)) catch |err| return switch (err) {
        error.FileNotFound => error.MissingCrateArchive,
        else => err,
    };
    try verify(bytes, &std.fmt.bytesToHex(checksum, .lower));
    var listed: Listed = .{ .a = a };
    try entries(a, key, bytes, &listed);
    var open = try Io.Dir.cwd().openDir(io, dir, .{ .iterate = true, .follow_symlinks = false });
    defer open.close(io);
    var walk = try open.walk(a);
    defer walk.deinit();
    var found: usize = 0;
    while (try walk.next(io)) |entry| {
        if (entry.kind == .directory) continue;
        why.* = try fs.path.join(a, &.{ dir, entry.path });
        if (entry.kind != .file) return error.UnlistedPackageFile;
        // An archive separates with `/` on every system.
        const name = try a.dupe(u8, entry.path);
        if (fs.path.sep != '/') mem.replaceScalar(u8, name, fs.path.sep, '/');
        const want = listed.files.get(name) orelse return error.UnlistedPackageFile;
        var digest: [32]u8 = undefined;
        crypto.hash.Blake3.hash(try open.readFileAlloc(io, entry.path, a, .limited(max_expanded)), &digest, .{});
        if (!mem.eql(u8, &digest, &want)) return error.ChangedPackageFile;
        found += 1;
    }
    why.* = dir;
    if (found != listed.files.count()) return error.MissingPackageFile;
}

fn publish(a: A, io: Io, src_dir: S, key: S, bytes: S, checksum: S) !void {
    try verify(bytes, checksum);
    return unpackVerified(a, io, src_dir, key, bytes);
}

fn unpackVerified(a: A, io: Io, src_dir: S, key: S, bytes: S) !void {
    try component(key);
    const dest = try fmt(a, "{s}/{s}", .{ src_dir, key });
    defer a.free(dest);
    const marker = try fmt(a, "{s}/Cargo.toml", .{dest});
    defer a.free(marker);
    const tmp = try staging.stage(a, io, dest);
    defer a.free(tmp);
    unpack(a, io, tmp, key, bytes) catch |err| {
        try Io.Dir.cwd().deleteTree(io, tmp);
        return err;
    };
    staging.publish(io, tmp, dest, marker) catch |err| {
        try Io.Dir.cwd().deleteTree(io, tmp);
        return err;
    };
}

test "rust.package archive verifies before decoding and publishes atomically" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const src = try tmp.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(src);
    const key = "sample-1.0.0";
    try t.expectError(error.CrateChecksumMismatch, publish(t.allocator, t.io, src, key, "garbage", ""));
    for ([_]S{
        "/absolute",         "sample-1.0.0/../escape",  "sample-1.0.0/hidden\\..", "sample-1.0.0//absolute",
        "sample-1.0.0/link", "sample-1.0.0/src/lib.rs",
    }, [_]?anyerror{
        error.InvalidCratePrefix, error.InvalidCratePath, error.InvalidCratePath, error.InvalidCratePath,
        error.CrateLink,          null,
    }) |path, fault| {
        var encoded: [8192]u8 = undefined;
        var out: Io.Writer = .fixed(&encoded);
        var window: [flate.max_window_len]u8 = undefined;
        var gzip = try flate.Compress.init(&out, &window, .gzip, .default);
        var tar: std.tar.Writer = .{ .underlying_writer = &gzip.writer };
        try tar.writeFileBytes(key ++ "/Cargo.toml", "manifest", .{});
        try tar.writeFileBytes(key ++ "/configure", "script", .{ .mode = 0o755 });
        if (fault != null and fault.? == error.CrateLink) {
            try tar.writeLink(path, "../../escape", .{});
        } else {
            try tar.writeFileBytes(path, "data", .{});
        }
        try tar.finishPedantically();
        try gzip.finish();
        const bytes = out.buffered();
        var digest: [32]u8 = undefined;
        crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
        const result = publish(t.allocator, t.io, src, key, bytes, &std.fmt.bytesToHex(digest, .lower));
        if (fault) |err| {
            try t.expectError(err, result);
            try t.expectError(error.FileNotFound, tmp.dir.access(t.io, key, .{}));
        } else {
            try result;
            try publish(t.allocator, t.io, src, key, bytes, &std.fmt.bytesToHex(digest, .lower));
            const data = try tmp.dir.readFileAlloc(t.io, key ++ "/src/lib.rs", t.allocator, .limited(16));
            defer t.allocator.free(data);
            try t.expectEqualStrings("data", data);
            if (Io.File.Permissions.has_executable_bit) {
                try tmp.dir.access(t.io, key ++ "/configure", .{ .execute = true });
                try t.expectError(error.AccessDenied, tmp.dir.access(t.io, key ++ "/src/lib.rs", .{ .execute = true }));
            }
        }
    }
}

/// For tests: a corpus in `base` with one package, which has a manifest and include/x.h. Returns its checksum.
pub fn sample(a: A, io: Io, base: S, key: S) ![32]u8 {
    var out: Io.Writer.Allocating = try .initCapacity(a, 4096);
    const window = try a.alloc(u8, flate.max_window_len);
    var gzip = try flate.Compress.init(&out.writer, window, .gzip, .default);
    var tar: std.tar.Writer = .{ .underlying_writer = &gzip.writer };
    for ([_][2]S{ .{ "Cargo.toml", "manifest" }, .{ "include/x.h", "data" } }) |file| {
        try tar.writeFileBytes(try fmt(a, "{s}/{s}", .{ key, file[0] }), file[1], .{});
    }
    try tar.finishPedantically();
    try gzip.finish();
    var checksum: [32]u8 = undefined;
    crypto.hash.sha2.Sha256.hash(out.written(), &checksum, .{});
    const src = try fmt(a, "{s}/src", .{base});
    const crates = try fmt(a, "{s}/crates", .{base});
    for ([_]S{ src, crates }) |dir| try Io.Dir.cwd().createDirPath(io, dir);
    try publish(a, io, src, key, out.written(), &std.fmt.bytesToHex(checksum, .lower));
    try Io.Dir.cwd().writeFile(io, .{
        .sub_path = try fmt(a, "{s}/{s}.crate", .{ crates, key }),
        .data = out.written(),
    });
    return checksum;
}

test "rust.package a package is intact only with the files of its archive" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const key = "sample-1.0.0";
    const checksum = try sample(a, t.io, base, key);
    const dir = try fs.path.join(a, &.{ base, "src", key });
    var why: S = "";
    try intact(a, t.io, dir, checksum, &why);
    try t.expectError(error.CrateChecksumMismatch, intact(a, t.io, dir, @splat(0), &why));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/" ++ key ++ "/secret", .data = "" });
    try t.expectError(error.UnlistedPackageFile, intact(a, t.io, dir, checksum, &why));
    try t.expectEqualStrings("secret", fs.path.basename(why));
    try tmp.dir.deleteFile(t.io, "src/" ++ key ++ "/secret");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/" ++ key ++ "/include/x.h", .data = "date" });
    try t.expectError(error.ChangedPackageFile, intact(a, t.io, dir, checksum, &why));
    try tmp.dir.deleteFile(t.io, "src/" ++ key ++ "/include/x.h");
    try t.expectError(error.MissingPackageFile, intact(a, t.io, dir, checksum, &why));
    if (@import("builtin").os.tag == .windows) return;
    try tmp.dir.symLink(t.io, "../Cargo.toml", "src/" ++ key ++ "/include/x.h", .{});
    try t.expectError(error.UnlistedPackageFile, intact(a, t.io, dir, checksum, &why));
    try tmp.dir.deleteTree(t.io, "crates");
    try t.expectError(error.MissingCrateArchive, intact(a, t.io, dir, checksum, &why));
}
