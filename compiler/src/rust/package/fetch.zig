//! A missing source or failed download can succeed on the next command. Never cache either as a package verdict.
//! Online refresh is explicit. Offline plans never revalidate the index.
const std = @import("std");
const stage = @import("gh_fetch.zig").stage;
const Io = std.Io;
const cwd = Io.Dir.cwd;
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt.allocPrint;
pub const Mirror = @import("mirror.zig");
const heap = std.heap;

pub fn validate(name: S) !void {
    if (name.len == 0 or name.len > 64) return error.InvalidRegistryName;
    for (name) |c| if (!std.ascii.isAlphanumeric(c) and c != '_' and c != '-') return error.InvalidRegistryName;
}

fn url(a: A, name: S, mirror: ?Mirror) !S {
    try validate(name);
    var buf: [64]u8 = undefined;
    const n = std.ascii.lowerString(&buf, name);
    const base = if (mirror) |m| m.base else "https://index.crates.io/";
    return switch (n.len) {
        1, 2 => fmt(a, "{s}{d}/{s}", .{ base, n.len, n }),
        3 => fmt(a, "{s}3/{s}/{s}", .{ base, n[0..1], n }),
        else => fmt(a, "{s}{s}/{s}/{s}", .{ base, n[0..2], n[2..4], n }),
    };
}

const Request = struct {
    client: *Client,
    uri: S,
    condition: ?S,
    body: S,
    tag: S,
};

const Status = enum { changed, unchanged };

fn classify(status: std.http.Status) !Status {
    return switch (status) {
        .ok => .changed,
        .not_modified => .unchanged,
        .unauthorized => error.RegistryUnauthorized,
        .forbidden => error.RegistryForbidden,
        .not_found => error.RegistryNameMissing,
        .too_many_requests,
        .internal_server_error,
        .bad_gateway,
        .service_unavailable,
        .gateway_timeout,
        => error.RegistryBusy,
        else => error.RegistryHttpStatus,
    };
}

const Response = struct { body: S, tag: S };

pub const Client = struct {
    http: std.http.Client,
    mirror: ?Mirror = null,

    pub fn init(a: A, io: Io) Client {
        return .{ .http = .{ .allocator = a, .io = io } };
    }

    pub fn deinit(self: *Client) void {
        self.http.deinit();
    }

    pub fn get(self: *Client, a: A, uri: S) !S {
        const response = try self.download(a, uri, null) orelse return error.UnexpectedNotModified;
        a.free(response.tag);
        return response.body;
    }

    fn download(self: *Client, a: A, uri: S, condition: ?S) !?Response {
        if (!std.mem.startsWith(u8, uri, "https://")) return error.RegistryRequiresHttps;
        if (self.mirror) |m| try m.authorize(uri);
        const parsed = try std.Uri.parse(uri);
        var attempt: u32 = 0;
        while (true) : (attempt += 1) {
            return self.once(a, parsed, condition) catch |err| switch (err) {
                // A server that is busy also drops connections and handshakes. Without a network there is nothing to
                // wait for.
                error.ReadFailed,
                error.WriteFailed,
                error.HttpConnectionClosing,
                error.RegistryBusy,
                error.TlsInitializationFailed,
                error.ConnectionRefused,
                error.ConnectionResetByPeer,
                error.Timeout,
                => {
                    if (attempt == 3) return err;
                    try Io.sleep(self.http.io, .fromSeconds(@as(i64, 1) << @intCast(attempt)), .awake);
                    continue;
                },
                else => return err,
            };
        }
    }

    fn once(self: *Client, a: A, uri: std.Uri, condition: ?S) !?Response {
        const limit = 64 * 1024 * 1024;
        if (condition) |tag| {
            for (tag) |b| if (b < ' ' or b == 127) return error.InvalidRegistryTag;
        }
        const headers = [_]std.http.Header{.{ .name = "If-None-Match", .value = condition orelse "" }};
        var req = try self.http.request(.GET, uri, .{
            .headers = .{
                .user_agent = .{ .override = "blaze" },
                .accept_encoding = .{ .override = "identity" },
                .authorization = if (self.mirror) |m| if (m.token) |token| .{ .override = token } else .omit else .omit,
            },
            .extra_headers = headers[0..@intFromBool(condition != null)],
            .redirect_behavior = .unhandled,
        });
        defer req.deinit();
        errdefer if (req.connection) |conn| {
            conn.closing = true;
        };
        try req.sendBodiless();
        var response = try req.receiveHead(&.{});
        if (try classify(response.head.status) == .unchanged) {
            // A 304 can advertise the length of the unchanged representation.
            req.response_content_length = 0;
            req.response_transfer_encoding = .none;
            return null;
        }
        if (response.head.content_encoding != .identity) return error.RegistryEncoding;
        if ((response.head.content_length orelse 0) > limit) return error.RegistryResponseTooLarge;
        var headers_it = response.head.iterateHeaders();
        const tag = while (headers_it.next()) |header| {
            if (std.ascii.eqlIgnoreCase(header.name, "etag")) break try a.dupe(u8, header.value);
        } else "";
        errdefer a.free(tag);
        var buf: [16384]u8 = undefined;
        const body = try response.reader(&buf).allocRemaining(a, .limited(limit));
        return .{ .body = body, .tag = tag };
    }
};

fn sendIndex(a: A, io: Io, req: Request) !Status {
    const tag = if (req.condition) |path| try cwd().readFileAlloc(io, path, a, .limited(4096)) else null;
    const response = try req.client.download(a, req.uri, if (tag) |t| std.mem.trimEnd(u8, t, "\r\n") else null) orelse
        return .unchanged;
    try cwd().writeFile(io, .{ .sub_path = req.body, .data = response.body });
    if (response.tag.len != 0) try cwd().writeFile(io, .{ .sub_path = req.tag, .data = response.tag });
    return .changed;
}

fn present(io: Io, path: S) !bool {
    const stat = cwd().statFile(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return stat.size != 0;
}

fn refresh(a: A, io: Io, dir: S, name: S, client: *Client, comptime send: anytype) !void {
    const uri = try url(a, name, client.mirror);
    const dest = try fmt(a, "{s}/{s}", .{ dir, name });
    const guard = try cwd().createFile(io, try fmt(a, "{s}.lock", .{dest}), .{ .truncate = false, .lock = .exclusive });
    defer guard.close(io);
    const tmp = try stage(a, io, dest);
    const result = exchange(a, io, uri, dest, tmp, client, send);
    try cwd().deleteTree(io, tmp);
    return result;
}

fn exchange(a: A, io: Io, uri: S, dest: S, tmp: S, client: *Client, comptime send: anytype) !void {
    const tag = try fmt(a, "{s}.etag", .{dest});
    const req: Request = .{
        .client = client,
        .uri = uri,
        .condition = if (try present(io, dest) and try present(io, tag)) tag else null,
        .body = try fmt(a, "{s}/body", .{tmp}),
        .tag = try fmt(a, "{s}/tag", .{tmp}),
    };
    switch (try send(a, io, req)) {
        .unchanged => if (req.condition == null) return error.UnexpectedNotModified else return,
        .changed => {},
    }
    if (!try present(io, req.body)) return error.EmptyIndexResponse;
    // An interruption between renames must force an unconditional refresh.
    cwd().deleteFile(io, tag) catch |err| switch (err) {
        error.FileNotFound => {},
        else => return err,
    };
    try cwd().rename(req.body, cwd(), dest, io);
    if (try present(io, req.tag)) try cwd().rename(req.tag, cwd(), tag, io);
}

const Worker = struct {
    client: *Client,
    allocator: A,
    io: Io,
    dir: S,
    names: []const S,
    next: *std.atomic.Value(usize),
    failure: ?anyerror = null,

    fn work(w: *Worker) Io.Cancelable!void {
        var scratch = heap.ArenaAllocator.init(w.allocator);
        defer scratch.deinit();
        while (true) {
            const i = w.next.fetchAdd(1, .monotonic);
            if (i >= w.names.len) return;
            _ = scratch.reset(.retain_capacity);
            refresh(scratch.allocator(), w.io, w.dir, w.names[i], w.client, sendIndex) catch |err| {
                w.failure = err;
                return;
            };
        }
    }
};

/// The allocator backs independent worker arenas and must be thread-safe.
pub fn batch(a: A, io: Io, dir: S, names: []const S) !void {
    return batchFrom(a, io, dir, names, null);
}

pub fn batchFrom(a: A, io: Io, dir: S, names: []const S, mirror: ?Mirror) !void {
    if (names.len == 0) return;
    for (names) |name| try validate(name);
    try cwd().createDirPath(io, dir);
    var client = Client.init(a, io);
    client.mirror = mirror;
    defer client.deinit();
    const workers = try a.alloc(Worker, @min(8, names.len));
    defer a.free(workers);
    var next = std.atomic.Value(usize).init(0);
    var group: Io.Group = .init;
    defer group.cancel(io);
    for (workers) |*w| {
        w.* = .{ .client = &client, .allocator = a, .io = io, .dir = dir, .names = names, .next = &next };
        group.async(io, Worker.work, .{w});
    }
    try group.await(io);
    for (workers) |w| if (w.failure) |err| return err;
}

test "rust.package sparse index paths and conditional publication" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expectError(error.InvalidRegistryName, batch(a, t.io, ".", &.{"../invalid"}));
    for ([_]S{ "A", "AB", "AbC", "ABc_D" }, [_]S{ "1/a", "2/ab", "3/a/abc", "ab/c_/abc_d" }) |name, suffix| {
        try t.expect(std.mem.endsWith(u8, try url(a, name, null), suffix));
    }
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var client = Client.init(a, t.io);
    defer client.deinit();
    try t.expectError(error.RegistryRequiresHttps, client.get(a, "http://example.invalid"));
    const Fake = struct {
        fn first(_: A, io: Io, req: Request) !Status {
            try t.expect(req.condition == null);
            try cwd().writeFile(io, .{ .sub_path = req.tag, .data = "\"one\"" });
            try cwd().writeFile(io, .{ .sub_path = req.body, .data = "{}\n" });
            return .changed;
        }

        fn again(mem: A, io: Io, req: Request) !Status {
            try t.expectEqualStrings(
                "\"one\"",
                try cwd().readFileAlloc(io, req.condition orelse return error.MissingCondition, mem, .limited(64)),
            );
            return .unchanged;
        }

        fn broken(_: A, io: Io, req: Request) !Status {
            try cwd().writeFile(io, .{ .sub_path = req.body, .data = "partial" });
            return error.IndexTransport;
        }
    };
    try refresh(a, t.io, dir, "Ab_C", &client, Fake.first);
    try t.expectError(error.IndexTransport, refresh(a, t.io, dir, "Ab_C", &client, Fake.broken));
    try refresh(a, t.io, dir, "Ab_C", &client, Fake.again);
    try t.expectEqualStrings("{}\n", try tmp.dir.readFileAlloc(t.io, "Ab_C", a, .limited(64)));
}

// Preserve validated ranking pages until the entire population is pinned.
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
    client: Client,
    requested: bool = false,

    fn page(self: *Api, a: A, io: Io, number: usize) !S {
        if (self.requested) try Io.sleep(io, .fromSeconds(1), .awake);
        self.requested = true;
        const uri = try fmt(a, "https://crates.io/api/v1/crates?sort=downloads&per_page=100&page={d}", .{number});
        return self.client.get(a, uri);
    }
};

fn collect(a: A, io: Io, dir: Io.Dir, api: anytype, limit: usize) !void {
    try dir.createDirPath(io, "pages");
    var names: std.StringHashMapUnmanaged(void) = .empty;
    var rows = Io.Writer.Allocating.init(a);
    for (1..61) |number| {
        const path = try fmt(a, "pages/{d}.json", .{number});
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
            try validate(entry.id);
            // For an entirely yanked package max_version can be a placeholder.
            // The registry's default_version still names a published archive.
            const version = entry.max_stable_version orelse entry.default_version;
            _ = try @import("semver.zig").Version.parse(version);
            // Downloads can move crates across page boundaries during a run.
            if ((try names.getOrPut(a, entry.id)).found_existing) continue;
            try rows.writer.print("{s}\t{d}\t{?d}\t{s}\n", .{
                entry.id,
                entry.downloads,
                entry.recent_downloads,
                version,
            });
        }
        if (saved == null) try publish(dir, io, path, bytes);
        if (names.count() == limit) return publish(dir, io, "top5000.tsv", rows.written());
    }
    return error.IncompleteRanking;
}

pub fn ensurePopulation(a: A, io: Io, base: S) !void {
    var dir = try Io.Dir.cwd().createDirPathOpen(io, base, .{});
    defer dir.close(io);
    if (dir.access(io, "top5000.tsv", .{})) |_| return else |err| switch (err) {
        error.FileNotFound => {},
        else => return err,
    }
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var api = Api{ .client = Client.init(a, io) };
    defer api.client.deinit();
    try collect(arena.allocator(), io, dir, &api, 5000);
}

test "rust.package resumable downloads ranking deduplicates boundary and retains yanked roots" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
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
    try t.expectEqualStrings(
        "a\t5\t3\t1.0.0\nb\t4\t1\t0.1.1\n",
        try tmp.dir.readFileAlloc(t.io, "top5000.tsv", a, .limited(128)),
    );
}

test "rust.package sparse mirror binds the caller's endpoint before requesting credentials" {
    const t = std.testing;
    try t.expectError(error.RegistryUnauthorized, classify(.unauthorized));
    try t.expectError(error.RegistryForbidden, classify(.forbidden));
    try t.expectError(error.RegistryHttpStatus, classify(.found));
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src =
        \\[source.crates-io]
        \\replace-with = "test-mirror"
        \\[source.test-mirror]
        \\registry = "sparse+https://mirror.invalid/private/"
    ;
    const Env = struct {
        fn absent(_: [*:0]const u8) ?S {
            return null;
        }

        fn trusted(key: [*:0]const u8) ?S {
            if (std.mem.eql(u8, std.mem.span(key), "CARGO_REGISTRIES_TEST_MIRROR_INDEX")) {
                return "sparse+https://mirror.invalid/private/";
            }
            if (std.mem.eql(u8, std.mem.span(key), "CARGO_REGISTRIES_TEST_MIRROR_TOKEN")) return "synthetic";
            return null;
        }

        fn malformed(key: [*:0]const u8) ?S {
            return if (std.mem.endsWith(u8, std.mem.span(key), "_TOKEN")) "invalid\r\n" else trusted(key);
        }
    };
    var note: S = "";
    // What only the project says changes nothing, and is said when something is fetched.
    try t.expect(try Mirror.parse(a, src, false, Env.absent, &note) == null);
    try t.expectEqualStrings("", note);
    try t.expect(try Mirror.parse(a, src, true, Env.absent, &note) == null);
    try t.expect(std.mem.indexOf(u8, note, "CARGO_REGISTRIES_TEST_MIRROR_INDEX") != null);
    const redirected = try std.mem.replaceOwned(u8, a, src, "mirror.invalid", "untrusted.invalid");
    try t.expect(try Mirror.parse(a, redirected, true, Env.trusted, &note) == null);
    try t.expect(std.mem.indexOf(u8, note, "synthetic") == null);
    var none: S = "";
    for ([_]S{ "directory = \"vendor\"", "local-registry = \"crates\"" }) |folder| {
        const vendored = try std.mem.concat(
            a,
            u8,
            &.{ "[source.crates-io]\nreplace-with = \"vendored\"\n[source.vendored]\n", folder, "\n" },
        );
        try t.expect(try Mirror.parse(a, vendored, true, Env.trusted, &none) == null);
    }
    try t.expect(try Mirror.parse(
        a,
        "[source.crates-io]\nreplace-with = \"elsewhere\"\n",
        true,
        Env.trusted,
        &none,
    ) == null);
    try t.expectEqualStrings("", none);
    const git = try std.mem.replaceOwned(u8, a, src, "sparse+https", "https");
    try t.expect(try Mirror.parse(a, git, true, Env.trusted, &none) == null);
    try t.expect(std.mem.indexOf(u8, none, "sparse+https") != null);
    try t.expectError(error.InvalidRegistryToken, Mirror.parse(a, src, true, Env.malformed, &note));
    const offline = (try Mirror.parse(a, src, false, Env.malformed, &note)).?;
    try t.expect(offline.token == null);
    var mirror = (try Mirror.parse(a, src, true, Env.trusted, &note)).?;
    try t.expectEqualStrings("synthetic", mirror.token.?);
    try t.expectEqualStrings("https://mirror.invalid/private/te/st/test", try url(a, "Test", mirror));
    mirror.dl = "https://mirror.invalid/private/crates";
    try t.expectEqualStrings(
        "https://mirror.invalid/private/crates/test/1.0.0/download",
        try mirror.archive(a, "test", "1.0.0", ""),
    );
    mirror.dl = "https://mirror.invalid/private/{crate}/{version}.crate";
    try t.expectEqualStrings(
        "https://mirror.invalid/private/test/1.0.0.crate",
        try mirror.archive(a, "test", "1.0.0", ""),
    );
    mirror.dl = "https://other.invalid/";
    try t.expectError(error.OutsideMirror, mirror.archive(a, "test", "1.0.0", ""));
    try t.expectError(error.InvalidMirror, mirror.authorize("https://mirror.invalid/private/../other"));
    try t.expectError(error.InvalidMirror, mirror.authorize("https://mirror.invalid/private/%2e%2e/other"));
    try t.expectError(error.OutsideMirror, mirror.authorize("https://mirror.invalid/private2/"));
}
