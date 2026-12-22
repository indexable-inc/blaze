//! Online refresh is explicit. Offline plans never revalidate the index.
const std = @import("std");
const stage = @import("../../store/gh_fetch.zig").stage;
const Io = std.Io;
const cwd = Io.Dir.cwd;
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt.allocPrint;

pub fn validate(name: S) !void {
    if (name.len == 0 or name.len > 64) return error.InvalidRegistryName;
    for (name) |c| if (!std.ascii.isAlphanumeric(c) and c != '_' and c != '-') return error.InvalidRegistryName;
}

fn url(a: A, name: S) !S {
    try validate(name);
    var buf: [64]u8 = undefined;
    const n = std.ascii.lowerString(&buf, name);
    const base = "https://index.crates.io/";
    return switch (n.len) {
        1, 2 => fmt(a, base ++ "{d}/{s}", .{ n.len, n }),
        3 => fmt(a, base ++ "3/{s}/{s}", .{ n[0..1], n }),
        else => fmt(a, base ++ "{s}/{s}/{s}", .{ n[0..2], n[2..4], n }),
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

const Response = struct { body: S, tag: S };

pub const Client = struct {
    http: std.http.Client,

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
        const parsed = try std.Uri.parse(uri);
        var attempt: u32 = 0;
        while (true) : (attempt += 1) {
            return self.once(a, parsed, condition) catch |err| switch (err) {
                error.ReadFailed, error.WriteFailed, error.HttpConnectionClosing, error.RegistryBusy => {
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
            .headers = .{ .user_agent = .{ .override = "blaze" }, .accept_encoding = .{ .override = "identity" } },
            .extra_headers = headers[0..@intFromBool(condition != null)],
            .redirect_behavior = .unhandled,
        });
        defer req.deinit();
        errdefer if (req.connection) |conn| {
            conn.closing = true;
        };
        try req.sendBodiless();
        var response = try req.receiveHead(&.{});
        switch (response.head.status) {
            .ok => {},
            .not_modified => {
                // A 304 can advertise the length of the unchanged representation.
                req.response_content_length = 0;
                req.response_transfer_encoding = .none;
                return null;
            },
            .not_found => return error.RegistryNameMissing,
            .too_many_requests, .internal_server_error, .bad_gateway, .service_unavailable, .gateway_timeout => return error.RegistryBusy,
            else => return error.RegistryHttpStatus,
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
    const response = try req.client.download(a, req.uri, if (tag) |t| std.mem.trimEnd(u8, t, "\r\n") else null) orelse return .unchanged;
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
    const uri = try url(a, name);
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
        var scratch = std.heap.ArenaAllocator.init(w.allocator);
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
    if (names.len == 0) return;
    for (names) |name| try validate(name);
    try cwd().createDirPath(io, dir);
    var client = Client.init(a, io);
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
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expectError(error.InvalidRegistryName, batch(a, t.io, ".", &.{"../invalid"}));
    for ([_]S{ "A", "AB", "AbC", "ABc_D" }, [_]S{ "1/a", "2/ab", "3/a/abc", "ab/c_/abc_d" }) |name, suffix| {
        try t.expect(std.mem.endsWith(u8, try url(a, name), suffix));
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
            try t.expectEqualStrings("\"one\"", try cwd().readFileAlloc(io, req.condition orelse return error.MissingCondition, mem, .limited(64)));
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
