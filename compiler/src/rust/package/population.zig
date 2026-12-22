//! Pin the population once complete. Keep each validated API response to
//! resume an interrupted first run without issuing the same request twice.
const std = @import("std");
const fetch = @import("fetch.zig");
const Version = @import("semver.zig").Version;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

const Page = struct {
    crates: []const struct {
        id: S,
        downloads: u64,
        recent_downloads: ?u64,
        max_stable_version: ?S,
        default_version: S,
    },
};

fn publish(dir: Io.Dir, io: Io, path: S, data: S) !void {
    var tmp = try dir.createFileAtomic(io, path, .{ .replace = true });
    defer tmp.deinit(io);
    try tmp.file.writeStreamingAll(io, data);
    try tmp.replace(io);
}

const Api = struct {
    client: fetch.Client,
    requested: bool = false,

    fn page(self: *Api, a: A, io: Io, number: usize) !S {
        if (self.requested) try Io.sleep(io, .fromSeconds(1), .awake);
        self.requested = true;
        const uri = try std.fmt.allocPrint(a, "https://crates.io/api/v1/crates?sort=downloads&per_page=100&page={d}", .{number});
        return self.client.get(a, uri);
    }
};

fn collect(a: A, io: Io, dir: Io.Dir, api: anytype, limit: usize) !void {
    try dir.createDirPath(io, "pages");
    var names: std.StringHashMapUnmanaged(void) = .empty;
    var rows = Io.Writer.Allocating.init(a);
    for (1..61) |number| {
        const path = try std.fmt.allocPrint(a, "pages/{d}.json", .{number});
        const saved = dir.readFileAlloc(io, path, a, .limited(4 << 20)) catch |err| switch (err) {
            error.FileNotFound => null,
            else => return err,
        };
        const bytes = saved orelse try api.page(a, io, number);
        if (bytes.len > 4 << 20) return error.PopulationPageTooLarge;
        const data = try std.json.parseFromSliceLeaky(Page, a, bytes, .{ .ignore_unknown_fields = true });
        if (data.crates.len == 0 or data.crates.len > 100) return error.BadPopulationPage;
        for (data.crates) |entry| {
            if (names.count() == limit) break;
            try fetch.validate(entry.id);
            // For an entirely yanked package max_version can be a placeholder.
            // The registry's default_version still names a published archive.
            const version = entry.max_stable_version orelse entry.default_version;
            _ = try Version.parse(version);
            // Downloads can move crates across page boundaries during a run.
            if ((try names.getOrPut(a, entry.id)).found_existing) continue;
            try rows.writer.print("{s}\t{d}\t{?d}\t{s}\n", .{ entry.id, entry.downloads, entry.recent_downloads, version });
        }
        if (saved == null) try publish(dir, io, path, bytes);
        if (names.count() == limit) return publish(dir, io, "top5000.tsv", rows.written());
    }
    return error.IncompleteRanking;
}

pub fn ensure(a: A, io: Io, base: S) !void {
    var dir = try Io.Dir.cwd().createDirPathOpen(io, base, .{});
    defer dir.close(io);
    if (dir.access(io, "top5000.tsv", .{})) |_| return else |err| switch (err) {
        error.FileNotFound => {},
        else => return err,
    }
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var api = Api{ .client = fetch.Client.init(a, io) };
    defer api.client.deinit();
    try collect(arena.allocator(), io, dir, &api, 5000);
}

test "rust.package resumable downloads ranking deduplicates boundary and retains yanked roots" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Fake = struct {
        calls: usize = 0,
        const first =
            \\{"id":"a","downloads":5,"recent_downloads":3,"default_version":"2.0.0-beta","max_stable_version":"1.0.0"}
        ;
        fn page(self: *@This(), _: A, _: Io, n: usize) !S {
            self.calls += 1;
            return switch (self.calls) {
                1 => "{\"crates\":[" ++ first ++ "]}",
                2 => error.Interrupted,
                3 => if (n != 2) error.Redownload else "{\"crates\":[" ++ first ++
                    \\,{"id":"b","downloads":4,"recent_downloads":1,"default_version":"0.1.1","max_stable_version":null,"max_version":"0.0.0"}]}
                ,
                else => error.UnexpectedRequest,
            };
        }
    };
    var fake: Fake = .{};
    try t.expectError(error.Interrupted, collect(a, t.io, tmp.dir, &fake, 2));
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "top5000.tsv", .{}));
    try collect(a, t.io, tmp.dir, &fake, 2);
    try t.expectEqualStrings("a\t5\t3\t1.0.0\nb\t4\t1\t0.1.1\n", try tmp.dir.readFileAlloc(t.io, "top5000.tsv", a, .limited(128)));
}
