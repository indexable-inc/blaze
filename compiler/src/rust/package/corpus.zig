//! A batch borrows immutable sparse index rows. Only its producer mutates Cache.
const std = @import("std");
const archive = @import("archive.zig");
const fetch = @import("fetch.zig");
const Version = @import("semver.zig").Version;
const Cache = @import("mod.zig").Cache;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const fmt = std.fmt.allocPrint;

const Job = struct {
    key: S,
    name: S,
    line: S,
    failure: ?anyerror = null,

    fn init(cache: *Cache, key: S) !Job {
        const dot = std.mem.indexOfScalar(u8, key, '.') orelse return error.InvalidVersion;
        const dash = std.mem.lastIndexOfScalar(u8, key[0..dot], '-') orelse return error.InvalidRegistryName;
        const name = key[0..dash];
        try fetch.validate(name);
        const version = key[dash + 1 ..];
        _ = try Version.parse(version);
        for (try cache.records(name)) |record| {
            if (std.mem.eql(u8, record.text, version)) return .{ .key = key, .name = name, .line = record.line };
        }
        return error.MissingRegistryVersion;
    }

    fn run(job: Job, a: A, io: Io, dir: Io.Dir, src: S, client: *fetch.Client) !void {
        const row = try std.json.parseFromSliceLeaky(struct { name: S, vers: S, cksum: S }, a, job.line, .{ .ignore_unknown_fields = true });
        if (!std.mem.eql(u8, job.name, row.name) or !std.mem.eql(u8, job.key[job.name.len + 1 ..], row.vers)) return error.IndexIdentityMismatch;
        const path = try fmt(a, "{s}.crate", .{job.key});
        const saved = dir.readFileAlloc(io, path, a, .limited(64 << 20)) catch |err| switch (err) {
            error.FileNotFound => null,
            else => return err,
        };
        if (saved) |bytes| {
            archive.publish(a, io, src, job.key, bytes, row.cksum) catch |err| switch (err) {
                error.CrateChecksumMismatch => return job.download(a, io, dir, src, client, path, row.cksum),
                else => return err,
            };
            return;
        }
        try job.download(a, io, dir, src, client, path, row.cksum);
    }

    fn download(job: Job, a: A, io: Io, dir: Io.Dir, src: S, client: *fetch.Client, path: S, checksum: S) !void {
        const uri = try fmt(a, "https://static.crates.io/crates/{s}/{s}", .{ job.name, path });
        const bytes = try client.get(a, uri);
        try archive.verify(bytes, checksum);
        var part = try dir.createFileAtomic(io, path, .{ .replace = true });
        defer part.deinit(io);
        try part.file.writeStreamingAll(io, bytes);
        try part.replace(io);
        try archive.publish(a, io, src, job.key, bytes, checksum);
    }
};

const Batch = struct {
    jobs: []Job,
    dir: Io.Dir,
    src: S,
    io: Io,
    next: std.atomic.Value(usize) = .init(0),

    fn work(b: *Batch) Io.Cancelable!void {
        var client = fetch.Client.init(std.heap.smp_allocator, b.io);
        defer client.deinit();
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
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
    const path = try std.fs.path.join(a, &.{ base, "crates" });
    defer a.free(path);
    const dir = try Io.Dir.cwd().createDirPathOpen(io, path, .{});
    defer dir.close(io);
    const jobs = try a.alloc(Job, keys.len);
    defer a.free(jobs);
    for (keys, jobs) |key, *job| {
        job.* = Job.init(cache, key) catch |err| {
            try w.print("index {s} {s}\n", .{ key, @errorName(err) });
            return err;
        };
    }
    var batch: Batch = .{ .jobs = jobs, .io = io, .src = src, .dir = dir };
    var group: Io.Group = .init;
    defer group.cancel(io);
    for (0..@min(12, jobs.len)) |_| group.async(io, Batch.work, .{&batch});
    try group.await(io);
    var failed: usize = 0;
    for (jobs) |job| if (job.failure) |err| {
        failed += 1;
        if (failed <= 20) try w.print("fetch {s} {s}\n", .{ job.key, @errorName(err) });
    };
    try w.print("sources {d}/{d} installed\n", .{ jobs.len - failed, jobs.len });
    try w.flush();
    if (failed != 0) return error.CrateInstallFailed;
}

test "rust.package corpus pins full versions before using the filesystem" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var cache: Cache = .{ .a = a, .io = t.io, .index_dir = "", .src_dir = "" };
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
