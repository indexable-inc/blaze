//! What blaze builds with and does not hold itself: the source of the standard library, and Zig for the C compiler that
//! build scripts call. store/pins.zig pins both, and the first command that finds one missing fetches it, so every way
//! of installing the program gives the same ones.
const std = @import("std");
const builtin = @import("builtin");
const fetch = @import("../rust/package/fetch.zig");
const stage = @import("../rust/package/gh_fetch.zig").stage;
const pins = @import("../store/pins.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const path = std.fs.path;
const compress = std.compress;
const heap = std.heap;

/// Null where blaze does not run build scripts yet.
pub const zig: ?pins.Input = for (pins.zigs) |one| {
    if (std.mem.eql(u8, one.system, @tagName(builtin.cpu.arch) ++ "-" ++ @tagName(builtin.os.tag))) break one.input;
} else null;

/// Makes `to`, unless it is there. A command that stops half way leaves nothing at `to`.
pub fn need(a: A, io: Io, comptime input: pins.Input, to: S, w: *Io.Writer) !void {
    if (try there(io, to)) return;
    var client = fetch.Client.init(a, io);
    defer client.deinit();
    try once(a, io, input, pins.origin ++ comptime input.file(), to, w, &client);
}

pub fn there(io: Io, to: S) !bool {
    Io.Dir.cwd().access(io, to, .{}) catch |err| return if (err == error.FileNotFound) false else err;
    return true;
}

/// Of the commands that miss `to` at the same time one fetches it, and the others wait for that. The lock file stays:
/// without it two commands could hold two files of one name.
fn once(a: A, io: Io, input: pins.Input, uri: S, to: S, w: *Io.Writer, client: anytype) !void {
    try Io.Dir.cwd().createDirPath(io, path.dirname(to) orelse return error.InvalidInputPlace);
    const name = try std.mem.concat(a, u8, &.{ to, ".lock" });
    defer a.free(name);
    const guard = try Io.Dir.cwd().createFile(io, name, .{ .truncate = false, .lock = .exclusive });
    defer guard.close(io);
    if (try there(io, to)) return;
    try begin(w, input);
    try w.flush();
    const bytes = client.get(a, uri) catch |err| {
        try w.print("not fetched: {s}: {t}\n", .{ uri, err });
        return err;
    };
    defer a.free(bytes);
    try place(a, io, bytes, input, to);
}

/// Indented, as every line that tells what is done on the way and not what was found.
pub fn begin(w: *Io.Writer, input: pins.Input) !void {
    try w.print("  fetching {s}\n", .{input.says});
}

fn place(a: A, io: Io, bytes: S, input: pins.Input, to: S) !void {
    var digest: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
    if (!std.mem.eql(u8, &std.fmt.bytesToHex(digest, .lower), input.sha256)) return error.InputChecksumMismatch;
    const above = path.dirname(to) orelse return error.InvalidInputPlace;
    try Io.Dir.cwd().createDirPath(io, above);
    const tmp = try stage(a, io, to);
    defer Io.Dir.cwd().deleteTree(io, tmp) catch |err| std.debug.print("blaze: {s} is left over: {t}\n", .{ tmp, err });
    {
        const dir = try Io.Dir.cwd().openDir(io, tmp, .{});
        defer dir.close(io);
        var in: Io.Reader = .fixed(bytes);
        const how: std.tar.ExtractOptions = .{ .strip_components = 1, .mode_mode = .executable_bit_only };
        switch (input.form) {
            .xz => {
                var xz = try compress.xz.Decompress.init(&in, a, &.{});
                defer xz.deinit();
                try std.tar.extract(io, dir, &xz.reader, how);
            },
            .gz => {
                const window = try a.alloc(u8, compress.flate.max_window_len);
                defer a.free(window);
                var gzip: compress.flate.Decompress = .init(&in, .gzip, window);
                try std.tar.extract(io, dir, &gzip.reader, how);
            },
        }
    }
    if (input.read_only) try protect(a, io, tmp);
    Io.Dir.cwd().rename(tmp, Io.Dir.cwd(), to, io) catch |err| {
        // Another command put the same bytes there first.
        if (Io.Dir.cwd().access(io, to, .{})) |_| return else |_| return err;
    };
}

/// Refuses an edit of a file in place, which `unpacked` in library_names.zig would not see. The directories stay as
/// they are, because `rm -r ~/.blaze`, which packages/site-web/guides/install.md gives for uninstalling, cannot empty
/// one that is read-only.
fn protect(a: A, io: Io, dir: S) !void {
    if (builtin.os.tag == .windows) return;
    const root = try Io.Dir.cwd().openDir(io, dir, .{ .iterate = true });
    defer root.close(io);
    var walk = try root.walk(a);
    defer walk.deinit();
    while (try walk.next(io)) |entry| {
        if (entry.kind != .file) continue;
        const stat = try entry.dir.statFile(io, entry.basename, .{});
        try entry.dir.setFilePermissions(io, entry.basename, stat.permissions.setReadOnly(true), .{});
    }
}

test "inputs: an archive with another checksum changes nothing" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);
    const to = try path.join(t.allocator, &.{ root, "one", "two" });
    defer t.allocator.free(to);
    try t.expectError(error.InputChecksumMismatch, place(t.allocator, t.io, "not it", pins.library, to));
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "one", .{}));
}

/// A source archive and its pin.
fn small(a: A) !struct { bytes: S, input: pins.Input } {
    var packed_: Io.Writer.Allocating = try .initCapacity(a, 1 << 16);
    var gzip: compress.flate.Compress = try .init(
        &packed_.writer,
        try a.alloc(u8, compress.flate.max_window_len),
        .gzip,
        .fastest,
    );
    var tar: std.tar.Writer = .{ .underlying_writer = &gzip.writer };
    try tar.writeFileBytes("library/core/lib.rs", "one", .{ .mode = 0o644 });
    try tar.writeFileBytes("library/tool", "two", .{ .mode = 0o755 });
    try gzip.finish();
    var digest: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(packed_.written(), &digest, .{});
    const hex = try a.create([64]u8);
    hex.* = std.fmt.bytesToHex(digest, .lower);
    var input = pins.library;
    input.sha256 = hex;
    return .{ .bytes = packed_.written(), .input = input };
}

test "inputs: without a network the message names what is missing, and the next command fetches it" {
    const t = std.testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const to = try path.join(a, &.{ try tmp.dir.realPathFileAlloc(t.io, ".", a), "digest", "library" });
    const packed_ = try small(a);
    var net: struct {
        bytes: ?S,

        fn get(n: *@This(), allocator: A, _: S) !S {
            return allocator.dupe(u8, n.bytes orelse return error.NetworkUnreachable);
        }
    } = .{ .bytes = null };
    var said: Io.Writer.Allocating = .init(a);
    for (0..2) |_| {
        said.clearRetainingCapacity();
        try t.expectError(
            error.NetworkUnreachable,
            once(a, t.io, packed_.input, "https://host/library", to, &said.writer, &net),
        );
        try t.expectEqualStrings(
            "  fetching the source of the standard library\nnot fetched: https://host/library: NetworkUnreachable\n",
            said.written(),
        );
        try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "digest/library", .{}));
    }
    net.bytes = "not it";
    try t.expectError(
        error.InputChecksumMismatch,
        once(a, t.io, packed_.input, "https://host/library", to, &said.writer, &net),
    );
    net.bytes = packed_.bytes;
    try once(a, t.io, packed_.input, "https://host/library", to, &said.writer, &net);
    try t.expectEqualStrings("one", try tmp.dir.readFileAlloc(t.io, "digest/library/core/lib.rs", a, .limited(8)));
}

test "inputs: commands that start at once fetch once" {
    const t = std.testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const packed_ = try small(a);
    const Command = struct {
        input: pins.Input,
        bytes: S,
        to: S,
        gets: std.atomic.Value(u32) = .init(0),
        failed: std.atomic.Value(u32) = .init(0),

        pub fn get(c: *@This(), allocator: A, _: S) !S {
            _ = c.gets.fetchAdd(1, .monotonic);
            // Long enough for the others to come.
            try Io.sleep(t.io, .fromMilliseconds(100), .awake);
            return allocator.dupe(u8, c.bytes);
        }

        fn run(c: *@This()) void {
            var ignored: Io.Writer.Discarding = .init(&.{});
            once(heap.page_allocator, t.io, c.input, "https://host/library", c.to, &ignored.writer, c) catch |err| {
                std.debug.print("fetch: {t}\n", .{err});
                _ = c.failed.fetchAdd(1, .monotonic);
            };
        }
    };
    var command: Command = .{
        .input = packed_.input,
        .bytes = packed_.bytes,
        .to = try path.join(a, &.{ try tmp.dir.realPathFileAlloc(t.io, ".", a), "digest", "library" }),
    };
    var threads: [4]std.Thread = undefined;
    for (&threads) |*thread| thread.* = try .spawn(.{}, Command.run, .{&command});
    for (threads) |thread| thread.join();
    try t.expectEqual(0, command.failed.raw);
    try t.expectEqual(1, command.gets.raw);
    try tmp.dir.access(t.io, "digest/library/core/lib.rs", .{});
}

test "inputs: placing a library twice keeps its files read-only and leaves no staging directory" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const packed_ = try small(a);
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    const to = try path.join(a, &.{ try tmp.dir.realPathFileAlloc(t.io, ".", a), "library" });
    for (0..2) |_| try place(a, t.io, packed_.bytes, packed_.input, to);
    const source = try tmp.dir.statFile(t.io, "library/core/lib.rs", .{});
    const tool = try tmp.dir.statFile(t.io, "library/tool", .{});
    try t.expect(source.permissions.readOnly());
    try t.expectEqual(0, source.permissions.toMode() & 0o111);
    try t.expect(tool.permissions.readOnly());
    try t.expect(tool.permissions.toMode() & 0o100 != 0);
    var it = tmp.dir.iterate();
    try t.expectEqualStrings("library", (try it.next(t.io)).?.name);
    try t.expectEqual(null, try it.next(t.io));
}
