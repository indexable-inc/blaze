//! Replay the fixed world's questions. Neither a harness log nor a saved pass
//! gives the compiler permission to read outside the package.
const std = @import("std");
const Io = std.Io;
const S = []const u8;
const Hash = std.crypto.hash.sha2.Sha256;
const Digest = [64]u8;
pub const Programs = std.StringHashMapUnmanaged(Digest);
const below = @import("../rust/paths.zig").below;

pub const Question = struct { kind: u8, given: S, absolute: S, missing: bool, digest: Digest };

pub const Replay = struct {
    a: std.mem.Allocator,
    io: Io,
    root: ?S = null,
    files: std.StringHashMapUnmanaged(Digest) = .empty,
    programs: Programs = .empty,

    pub fn matches(self: *Replay, q: Question) bool {
        const root = self.root orelse return false;
        const path = q.absolute;
        if (q.kind == 'p') {
            const digest = self.programs.get(path) orelse return false;
            return !q.missing and std.mem.eql(u8, q.given, path) and std.mem.eql(u8, &digest, &q.digest);
        }
        if (q.given.len == 0 or path.len >= Io.Dir.max_path_bytes or std.mem.findScalar(u8, path, 0) != null) return false;
        if (std.fs.path.isAbsolute(q.given)) {
            if (!std.mem.eql(u8, path, q.given)) return false;
        } else if (!std.mem.eql(u8, below(root, path) orelse return false, q.given)) return false;
        if (!self.contains(path)) return false;
        const digest = self.answer(q.kind, path) catch |err| return err == error.Absent and q.missing;
        return !q.missing and std.mem.eql(u8, &digest, &q.digest);
    }

    fn contains(self: *Replay, path: S) bool {
        const root = self.root orelse return false;
        return std.mem.eql(u8, root, path) or below(root, path) != null;
    }

    fn answer(self: *Replay, kind: u8, path: S) !Digest {
        const cwd = Io.Dir.cwd();
        var hash = Hash.init(.{});
        if (kind == 'w') {
            if (!std.mem.eql(u8, path, self.root.?)) return error.InvalidPath;
            return std.fmt.bytesToHex(hash.finalResult(), .lower);
        }
        const follow = switch (kind) {
            'l', 'r', 'N', 'V', 'T' => false,
            'm', 'c', 'f', 'd', 'e', 'n', 'v', 't' => true,
            else => return error.UnknownQuestion,
        };
        // Check parents even for negative answers. A dangling link may look
        // absent to us but forbidden to the sandbox.
        var buf: [Io.Dir.max_path_bytes]u8 = undefined;
        var parent = std.fs.path.dirname(path) orelse return error.InvalidPath;
        if (!std.mem.eql(u8, path, self.root.?)) {
            while (true) {
                _ = cwd.statFile(self.io, parent, .{ .follow_symlinks = false }) catch |err| {
                    if (err != error.FileNotFound) return err;
                    parent = std.fs.path.dirname(parent) orelse return error.InvalidPath;
                    continue;
                };
                const n = cwd.realPathFile(self.io, parent, &buf) catch return error.UnresolvedParent;
                if (!self.contains(buf[0..n])) return error.OutsidePackage;
                break;
            }
        }
        const stat = cwd.statFile(self.io, path, .{ .follow_symlinks = false }) catch |err| {
            if (err == error.FileNotFound) return error.Absent;
            return err;
        };
        if (follow) {
            const n = cwd.realPathFile(self.io, path, &buf) catch return error.UnresolvedPath;
            if (!self.contains(buf[0..n])) return error.OutsidePackage;
            if (kind == 'c') hash.update(buf[0..n]);
            if (kind == 'f') return self.contents(buf[0..n], 16 << 20);
        }
        switch (kind) {
            't', 'T' => {
                const info = if (follow and stat.kind == .sym_link) try cwd.statFile(self.io, path, .{}) else stat;
                var bytes: [16]u8 = undefined;
                std.mem.writeInt(i128, &bytes, info.mtime.nanoseconds, .little);
                hash.update(&bytes);
            },
            'n', 'N', 'v', 'V' => {
                if (comptime @import("builtin").os.tag != .macos) return error.UnknownQuestion;
                var s: std.c.Stat = undefined;
                if (std.c.fstatat(std.c.AT.FDCWD, try self.a.dupeSentinel(u8, path, 0), &s, if (follow) 0 else std.c.AT.SYMLINK_NOFOLLOW) != 0) return error.UnknownFile;
                switch (std.ascii.toLower(kind)) {
                    'n' => hash.update(std.mem.asBytes(&@as(u64, s.ino))),
                    'v' => hash.update(std.mem.asBytes(&@as(u64, @bitCast(@as(i64, s.dev))))),
                    else => unreachable,
                }
            },
            'c', 'e' => {},
            'm', 'l' => {
                const info = if (follow and stat.kind == .sym_link) try cwd.statFile(self.io, path, .{}) else stat;
                var bytes: [12]u8 = undefined;
                std.mem.writeInt(u32, bytes[0..4], @backingInt(info.permissions), .little);
                std.mem.writeInt(u64, bytes[4..], info.size, .little);
                hash.update(&bytes);
            },
            'r' => {
                const len = try cwd.readLink(self.io, path, &buf);
                if (len == buf.len) return error.NameTooLong;
                hash.update(buf[0..len]);
            },
            'd' => try self.listing(path, &hash),
            else => return error.UnknownQuestion,
        }
        return std.fmt.bytesToHex(hash.finalResult(), .lower);
    }

    /// Only paths supplied by the build. A harness cannot authorize a read.
    pub fn program(self: *Replay, path: S) !void {
        if (!self.contains(path)) return error.NotPackageFile;
        const digest = try self.contents(path, std.math.maxInt(u64));
        // Removing execute permission changes a start without changing any bytes.
        const info = try Io.Dir.cwd().statFile(self.io, path, .{ .follow_symlinks = false });
        if (info.kind != .file) return error.NotRegularFile;
        var hash = Hash.init(.{});
        hash.update(&digest);
        hash.update(std.mem.asBytes(&@backingInt(info.permissions)));
        try self.programs.put(self.a, path, std.fmt.bytesToHex(hash.finalResult(), .lower));
    }

    fn contents(self: *Replay, path: S, limit: u64) !Digest {
        if (self.files.get(path)) |digest| return digest;
        const cwd = Io.Dir.cwd();
        if ((try cwd.statFile(self.io, path, .{})).kind != .file) return error.NotRegularFile;
        const file = try cwd.openFile(self.io, path, .{});
        defer file.close(self.io);
        var buf: [32768]u8 = undefined;
        const stat = try file.stat(self.io);
        if (stat.kind != .file or stat.size > limit or !self.contains(buf[0..try file.realPath(self.io, &buf)])) return error.NotPackageFile;
        var hash = Hash.init(.{});
        var offset: u64 = 0;
        while (offset < stat.size) {
            const bytes = buf[0..@min(stat.size - offset, buf.len)];
            if (try file.readPositionalAll(self.io, bytes, offset) != bytes.len) return error.FileChanged;
            hash.update(bytes);
            offset += bytes.len;
        }
        if (try file.readPositionalAll(self.io, buf[0..1], offset) != 0) return error.FileChanged;
        if ((try file.stat(self.io)).size != stat.size) return error.FileChanged;
        const digest = std.fmt.bytesToHex(hash.finalResult(), .lower);
        try self.files.put(self.a, try self.a.dupe(u8, path), digest);
        return digest;
    }

    fn listing(self: *Replay, path: S, hash: *Hash) !void {
        const dir = try Io.Dir.cwd().openDir(self.io, path, .{ .iterate = true });
        defer dir.close(self.io);
        var buf: [Io.Dir.max_path_bytes]u8 = undefined;
        if (!self.contains(buf[0..try dir.realPath(self.io, &buf)])) return error.OutsidePackage;
        var arena = std.heap.ArenaAllocator.init(self.a);
        defer arena.deinit();
        const a = arena.allocator();
        var names: std.ArrayList(S) = .empty;
        var it = dir.iterate();
        while (try it.next(self.io)) |entry| try names.append(a, try a.dupe(u8, entry.name));
        std.mem.sort(S, names.items, {}, less);
        for (names.items) |name| {
            hash.update(name);
            hash.update("\x00");
        }
    }

    fn less(_: void, x: S, y: S) bool {
        return std.mem.lessThan(u8, x, y);
    }
};
