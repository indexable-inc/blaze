//! Online refresh is explicit. Offline plans never revalidate the index.
const std = @import("std");
const stage = @import("../../store/gh_fetch.zig").stage;
const Io = std.Io;
const cwd = Io.Dir.cwd;
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt.allocPrint;

fn validate(name: S) !void {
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
    uri: S,
    condition: ?S,
    body: S,
    tag: S,
};

const Status = enum { changed, unchanged };

fn curl(a: A, io: Io, request: Request) !Status {
    const args = [_]S{
        "curl",           "--disable",      "--silent",                  "--show-error",
        "--user-agent",   "blaze",          "--max-time",                "60",
        "--max-filesize", "67108864",       "--output",                  request.body,
        "--etag-save",    request.tag,      "--write-out",               "%{http_code}",
        request.uri,      "--etag-compare", request.condition orelse "",
    };
    const result = try std.process.run(a, io, .{
        .argv = args[0..if (request.condition != null) args.len else args.len - 2],
        .stdout_limit = .limited(16),
        .stderr_limit = .limited(8192),
    });
    defer a.free(result.stdout);
    defer a.free(result.stderr);
    if (result.term != .exited or result.term.exited != 0) return error.IndexTransport;
    if (std.mem.eql(u8, result.stdout, "304")) return .unchanged;
    if (std.mem.eql(u8, result.stdout, "200")) return .changed;
    if (std.mem.eql(u8, result.stdout, "404")) return error.RegistryNameMissing;
    return error.IndexHttpStatus;
}

fn present(io: Io, path: S) !bool {
    const stat = cwd().statFile(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return stat.size != 0;
}

fn refresh(a: A, io: Io, dir: S, name: S, comptime send: anytype) !void {
    const uri = try url(a, name);
    const dest = try fmt(a, "{s}/{s}", .{ dir, name });
    const guard = try cwd().createFile(io, try fmt(a, "{s}.lock", .{dest}), .{ .truncate = false, .lock = .exclusive });
    defer guard.close(io);
    const tmp = try stage(a, io, dest);
    const result = exchange(a, io, uri, dest, tmp, send);
    try cwd().deleteTree(io, tmp);
    return result;
}

fn exchange(a: A, io: Io, uri: S, dest: S, tmp: S, comptime send: anytype) !void {
    const tag = try fmt(a, "{s}.etag", .{dest});
    const req: Request = .{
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
            refresh(scratch.allocator(), w.io, w.dir, w.names[i], curl) catch |err| {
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
    const workers = try a.alloc(Worker, @min(8, names.len));
    defer a.free(workers);
    var next = std.atomic.Value(usize).init(0);
    var group: Io.Group = .init;
    defer group.cancel(io);
    for (workers) |*w| {
        w.* = .{ .allocator = a, .io = io, .dir = dir, .names = names, .next = &next };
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
    try refresh(a, t.io, dir, "Ab_C", Fake.first);
    try t.expectError(error.IndexTransport, refresh(a, t.io, dir, "Ab_C", Fake.broken));
    try refresh(a, t.io, dir, "Ab_C", Fake.again);
    try t.expectEqualStrings("{}\n", try tmp.dir.readFileAlloc(t.io, "Ab_C", a, .limited(64)));
}
