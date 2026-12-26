//! Only the trusted driver opens the record directory. Bind each transcript
//! to its lookup key so copying a valid record under another name fails.
const std = @import("std");
const cache = @import("cache.zig");
const Io = std.Io;
const fmt = std.fmt;
const mem = std.mem;
const Digest = [32]u8;
const stdout_limit = @import("bridge.zig").most_output;
const stderr_limit = 1 << 20;
const Header = [72]u8;

pub const legacy_version = "host-transcript-v1";
pub const version = "host-transcript-v2";

pub const ExecState = union(enum) {
    /// Legacy v1 transcript recorded before executable dependency mode tracking.
    legacy,
    /// Recorded with no executable dependency grants.
    none,
    /// Recorded with executable dependency grants matching this mode digest.
    modes: Digest,
};

pub const Transcript = struct {
    generated: Digest,
    stdout: []const u8,
    stderr: []const u8,
    exec: ExecState = .none,

    fn checksum(self: Transcript, key: Digest) Digest {
        var h = std.crypto.hash.Blake3.init(.{});
        cache.add(&h, if (self.exec == .legacy) legacy_version else version);
        cache.add(&h, &key);
        cache.add(&h, &self.generated);
        cache.add(&h, self.stdout);
        cache.add(&h, self.stderr);
        switch (self.exec) {
            .legacy => {},
            .none => h.update(&.{0}),
            .modes => |modes| {
                h.update(&.{1});
                cache.add(&h, &modes);
            },
        }
        return cache.finish(&h);
    }

    pub fn publish(self: Transcript, dir: Io.Dir, io: Io, key: Digest) !void {
        if (self.stdout.len > stdout_limit or self.stderr.len > stderr_limit)
            return error.HostTranscriptTooLarge;
        var header: Header = undefined;
        mem.writeInt(u32, header[0..4], @intCast(self.stdout.len), .little);
        mem.writeInt(u32, header[4..8], @intCast(self.stderr.len), .little);
        header[8..40].* = self.generated;
        header[40..72].* = self.checksum(key);
        const path = fmt.bytesToHex(key, .lower);
        var tmp = try dir.createFileAtomic(io, &path, .{ .replace = true });
        defer tmp.deinit(io);
        try tmp.file.writeStreamingAll(io, &header);
        try tmp.file.writeStreamingAll(io, self.stdout);
        try tmp.file.writeStreamingAll(io, self.stderr);
        switch (self.exec) {
            .legacy => {},
            .none => try tmp.file.writeStreamingAll(io, &.{0}),
            .modes => |modes| {
                try tmp.file.writeStreamingAll(io, &.{1});
                try tmp.file.writeStreamingAll(io, &modes);
            },
        }
        try tmp.file.sync(io);
        try tmp.replace(io);
    }

    /// On success the caller owns stdout and stderr separately.
    pub fn load(a: mem.Allocator, dir: Io.Dir, io: Io, key: Digest) !?Transcript {
        const path = fmt.bytesToHex(key, .lower);
        const file = dir.openFile(io, &path, .{ .follow_symlinks = false }) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        defer file.close(io);
        var header: Header = undefined;
        if (try file.readPositionalAll(io, &header, 0) != header.len) return error.CorruptHostTranscript;
        const out_len = mem.readInt(u32, header[0..4], .little);
        const err_len = mem.readInt(u32, header[4..8], .little);
        if (out_len > stdout_limit or err_len > stderr_limit) return error.CorruptHostTranscript;
        const base_size: u64 = header.len + @as(u64, out_len) + @as(u64, err_len);
        const size = (try file.stat(io)).size;
        if (size < base_size) return error.CorruptHostTranscript;
        const tail_len = size - base_size;
        if (tail_len != 0 and tail_len != 1 and tail_len != 33) return error.CorruptHostTranscript;
        const out = try a.alloc(u8, out_len);
        errdefer a.free(out);
        const err_bytes = try a.alloc(u8, err_len);
        errdefer a.free(err_bytes);
        if (try file.readPositionalAll(io, out, header.len) != out.len or
            try file.readPositionalAll(io, err_bytes, header.len + out.len) != err_bytes.len)
            return error.CorruptHostTranscript;
        const exec: ExecState = switch (tail_len) {
            0 => .legacy,
            1 => blk: {
                var tag: [1]u8 = undefined;
                if (try file.readPositionalAll(io, &tag, base_size) != 1 or tag[0] != 0)
                    return error.CorruptHostTranscript;
                break :blk .none;
            },
            33 => blk: {
                var trailer: [33]u8 = undefined;
                if (try file.readPositionalAll(io, &trailer, base_size) != 33 or trailer[0] != 1)
                    return error.CorruptHostTranscript;
                break :blk .{ .modes = trailer[1..33].* };
            },
            else => unreachable,
        };
        const record = Transcript{ .generated = header[8..40].*, .stdout = out, .stderr = err_bytes, .exec = exec };
        if (!mem.eql(u8, &record.checksum(key), header[40..72])) return error.CorruptHostTranscript;
        return record;
    }
};

pub const load = Transcript.load;

test "rust.host transcripts reject every torn prefix, changed byte and wrong key" {
    const t = std.testing;
    var temp = t.tmpDir(.{});
    defer temp.cleanup();
    const dir = temp.dir;
    const key: Digest = @splat(1);
    const other: Digest = @splat(2);
    const path = fmt.bytesToHex(key, .lower);
    const a = t.allocator;
    try t.expect(try load(a, dir, t.io, key) == null);
    const cases = [_]Transcript{
        .{ .generated = @splat(3), .stdout = "cargo::rustc-cfg=test\n", .stderr = "log\x00", .exec = .none },
        .{ .generated = @splat(4), .stdout = "", .stderr = "", .exec = .{ .modes = @splat(9) } },
        .{ .generated = @splat(5), .stdout = "legacy\n", .stderr = "", .exec = .legacy },
    };
    for (cases) |record| {
        try record.publish(dir, t.io, key);
        const bytes = try dir.readFileAlloc(t.io, &path, a, .limited(1024));
        defer a.free(bytes);
        try dir.writeFile(t.io, .{ .sub_path = &fmt.bytesToHex(other, .lower), .data = bytes });
        try t.expectError(error.CorruptHostTranscript, load(a, dir, t.io, other));
        for (0..bytes.len) |i| {
            try dir.writeFile(t.io, .{ .sub_path = &path, .data = bytes[0..i] });
            try t.expectError(error.CorruptHostTranscript, load(a, dir, t.io, key));
            bytes[i] ^= 1;
            try dir.writeFile(t.io, .{ .sub_path = &path, .data = bytes });
            try t.expectError(error.CorruptHostTranscript, load(a, dir, t.io, key));
            bytes[i] ^= 1;
        }
        try record.publish(dir, t.io, key);
        const actual = (try load(a, dir, t.io, key)).?;
        defer a.free(actual.stdout);
        defer a.free(actual.stderr);
        try t.expectEqualDeep(record, actual);
    }
}
