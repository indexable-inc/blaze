//! What blaze builds with and does not hold itself: the source of the standard library, and Zig for the C compiler that
//! build scripts call. store/pins.zig pins both, and the first command that finds one missing fetches it, so every way of
//! installing the program gives the same ones.
const std = @import("std");
const builtin = @import("builtin");
const fetch = @import("../rust/package/fetch.zig");
const stage = @import("../rust/package/gh_fetch.zig").stage;
const pins = @import("../store/pins.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const path = std.fs.path;

/// Null where blaze does not run build scripts yet.
pub const zig: ?pins.Input = if (builtin.os.tag == .macos and builtin.cpu.arch == .aarch64) pins.zig_macos else null;

pub fn zigDir(a: A, home: S) !S {
    return path.join(a, &.{ home, ".blaze", "zig", pins.zig_version });
}

/// Makes `to`, unless it is there. A command that stops half way leaves nothing at `to`.
pub fn need(a: A, io: Io, comptime input: pins.Input, to: S, w: *Io.Writer) !void {
    if (Io.Dir.cwd().access(io, to, .{})) |_| return else |err| if (err != error.FileNotFound) return err;
    try w.print("fetching {s}\n", .{input.says});
    try w.flush();
    var client = fetch.Client.init(a, io);
    defer client.deinit();
    const uri = pins.origin ++ comptime input.file();
    const bytes = client.get(a, uri) catch |err| {
        try w.print("not fetched: {s}: {t}\n", .{ uri, err });
        return err;
    };
    defer a.free(bytes);
    try place(a, io, bytes, input, to);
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
                var xz = try std.compress.xz.Decompress.init(&in, a, &.{});
                defer xz.deinit();
                try std.tar.extract(io, dir, &xz.reader, how);
            },
            .gz => {
                const window = try a.alloc(u8, std.compress.flate.max_window_len);
                defer a.free(window);
                var gzip: std.compress.flate.Decompress = .init(&in, .gzip, window);
                try std.tar.extract(io, dir, &gzip.reader, how);
            },
        }
    }
    Io.Dir.cwd().rename(tmp, Io.Dir.cwd(), to, io) catch |err| {
        // Another command put the same bytes there first.
        if (Io.Dir.cwd().access(io, to, .{})) |_| return else |_| return err;
    };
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
