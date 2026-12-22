//! Registry archives become visible only as complete, verified source trees.
const std = @import("std");
const staging = @import("../../store/gh_fetch.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const fmt = std.fmt.allocPrint;
const flate = std.compress.flate;
const max_expanded = 512 * 1024 * 1024;

pub fn verify(bytes: S, checksum: S) !void {
    if (bytes.len > 64 * 1024 * 1024) return error.CrateArchiveTooLarge;
    var digest: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
    if (!std.mem.eql(u8, &std.fmt.bytesToHex(digest, .lower), checksum)) return error.CrateChecksumMismatch;
}

fn component(part: S) !void {
    if (part.len == 0 or std.mem.eql(u8, part, ".") or std.mem.eql(u8, part, "..") or
        std.mem.findAny(u8, part, "/\\:\x00") != null) return error.InvalidCratePath;
    if (@import("builtin").os.tag == .windows and (part[part.len - 1] == '.' or part[part.len - 1] == ' ')) return error.InvalidCratePath;
}

fn relative(key: S, entry: std.tar.Iterator.File) !S {
    if (entry.kind == .sym_link or entry.link_name.len != 0) return error.CrateLink;
    const name = entry.name;
    const path = if (entry.kind == .directory and std.mem.endsWith(u8, name, "/")) name[0 .. name.len - 1] else name;
    var parts = std.mem.splitScalar(u8, path, '/');
    if (!std.mem.eql(u8, parts.first(), key)) return error.InvalidCratePrefix;
    if (path.len == key.len) {
        if (entry.kind != .directory) return error.InvalidCratePath;
        return "";
    }
    while (parts.next()) |part| try component(part);
    return path[key.len + 1 ..];
}

fn unpack(a: A, io: Io, tmp: S, key: S, bytes: S) !void {
    const dir = try Io.Dir.cwd().openDir(io, tmp, .{});
    defer dir.close(io);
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
                if (path.len != 0) try dir.createDirPath(io, path);
            },
            .sym_link => return error.CrateLink,
            .file => {
                const file = dir.createFile(io, path, .{ .exclusive = true }) catch |err| switch (err) {
                    // On case-folding volumes tar extraction leaves the last spelling’s bytes.
                    // The private staging tree contains only files and directories we created.
                    error.PathAlreadyExists => blk: {
                        std.debug.print("archive path collision {s}/{s}, replacing earlier entry\n", .{ key, path });
                        break :blk try dir.createFile(io, path, .{});
                    },
                    error.FileNotFound => blk: {
                        try dir.createDirPath(io, std.fs.path.dirname(path) orelse return err);
                        break :blk try dir.createFile(io, path, .{ .exclusive = true });
                    },
                    else => return err,
                };
                defer file.close(io);
                var writer = file.writer(io, &output);
                try it.streamRemaining(entry, &writer.interface);
                try writer.interface.flush();
                if (std.mem.eql(u8, path, "Cargo.toml")) manifest = true;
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

pub fn publish(a: A, io: Io, src_dir: S, key: S, bytes: S, checksum: S) !void {
    try verify(bytes, checksum);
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
    for ([_]S{ "/absolute", "sample-1.0.0/../escape", "sample-1.0.0/hidden\\..", "sample-1.0.0//absolute", "sample-1.0.0/link", "sample-1.0.0/src/lib.rs" }, [_]?anyerror{ error.InvalidCratePrefix, error.InvalidCratePath, error.InvalidCratePath, error.InvalidCratePath, error.CrateLink, null }) |path, fault| {
        var encoded: [8192]u8 = undefined;
        var out: Io.Writer = .fixed(&encoded);
        var window: [flate.max_window_len]u8 = undefined;
        var gzip = try flate.Compress.init(&out, &window, .gzip, .default);
        var tar: std.tar.Writer = .{ .underlying_writer = &gzip.writer };
        try tar.writeFileBytes(key ++ "/Cargo.toml", "manifest", .{});
        if (fault != null and fault.? == error.CrateLink) try tar.writeLink(path, "../../escape", .{}) else try tar.writeFileBytes(path, "data", .{});
        try tar.finishPedantically();
        try gzip.finish();
        const bytes = out.buffered();
        var digest: [32]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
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
        }
    }
}
