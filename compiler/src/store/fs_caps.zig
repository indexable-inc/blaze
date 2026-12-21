//! Mount preferences are hints. Only a successful operation proves support.
const std = @import("std");
const os = @import("builtin").os.tag;
const L = std.os.linux;
const Io = std.Io;
const H = Io.File.Handle;
const cwd = Io.Dir.cwd;
const t = std.testing;
pub const FsKind = enum { apfs, hfs, btrfs, xfs, zfs, bcachefs, ext4, f2fs, tmpfs, refs, ntfs, other };
pub const CloneMode = enum { copy, apfs_clonefile, ficlone, copy_file_range, duplicate_extents };
pub const FsStrategy = struct {
    clone_mode: CloneMode = .copy,
    supports_dir_clone: bool = false,
    supports_extent_splice: bool = false,
    supports_o_tmpfile: bool = false,
    skip_fsync: bool = false,
    skip_userspace_compression: bool = false,
    preferred_io_align: usize = 4096,
};
pub fn strategyFor(k: FsKind) FsStrategy {
    return switch (k) {
        .apfs => .{ .clone_mode = .apfs_clonefile, .supports_dir_clone = true, .preferred_io_align = 16384 },
        .btrfs, .xfs, .bcachefs => .{ .clone_mode = .ficlone, .supports_extent_splice = true, .supports_o_tmpfile = true, .preferred_io_align = if (k == .btrfs) 65536 else 4096, .skip_userspace_compression = k != .xfs },
        .zfs => .{ .clone_mode = .copy_file_range, .supports_extent_splice = true, .preferred_io_align = 131072, .skip_userspace_compression = true },
        .ext4, .f2fs => .{ .supports_o_tmpfile = true },
        .tmpfs => .{ .supports_o_tmpfile = true, .skip_fsync = true, .skip_userspace_compression = true },
        .refs => .{ .clone_mode = .duplicate_extents, .supports_extent_splice = true, .preferred_io_align = 65536 },
        .ntfs, .hfs, .other => .{},
    };
}
fn magic(n: u32) FsKind {
    return switch (n) {
        0x9123683E => .btrfs,
        0x58465342 => .xfs,
        0x2FC12FC1 => .zfs,
        0xCA451A4E => .bcachefs,
        0xEF53 => .ext4,
        0xF2F52010 => .f2fs,
        0x01021994 => .tmpfs,
        else => .other,
    };
}
fn volume(name: []const u16) FsKind {
    if (std.mem.eql(u16, name, &.{ 'R', 'e', 'F', 'S' })) return .refs;
    if (std.mem.eql(u16, name, &.{ 'N', 'T', 'F', 'S' })) return .ntfs;
    return .other;
}
const Win = struct {
    const W = std.os.windows.HANDLE;
    extern "kernel32" fn CreateFileW([*:0]const u16, u32, u32, ?*anyopaque, u32, u32, ?W) callconv(.winapi) ?W;
    extern "kernel32" fn CloseHandle(W) callconv(.winapi) i32;
    extern "kernel32" fn GetVolumeInformationByHandleW(W, ?[*]u16, u32, ?*u32, ?*u32, ?*u32, [*]u16, u32) callconv(.winapi) i32;
    extern "kernel32" fn DeviceIoControl(W, u32, *const anyopaque, u32, ?*anyopaque, u32, *u32, ?*anyopaque) callconv(.winapi) i32;
};
// Darwin statfs64 has 72 bytes before f_fstypename, Linux starts with
// a native word. Reserve aligned space for either complete structure.
const Stats = extern struct {
    word: usize,
    tail: [4096]u8,
    fn kind(s: *const Stats) FsKind {
        if (os == .linux) return magic(@truncate(s.word));
        const name = std.mem.sliceTo(std.mem.asBytes(s)[72..88], 0);
        inline for (.{ FsKind.apfs, FsKind.hfs, FsKind.tmpfs, FsKind.zfs }) |k| if (std.mem.eql(u8, name, @tagName(k))) return k;
        return .other;
    }
};
extern "c" fn statfs([*:0]const u8, *Stats) c_int;
extern "c" fn fstatfs(c_int, *Stats) c_int;
extern "c" fn clonefile([*:0]const u8, [*:0]const u8, u32) c_int;
pub fn probeHandle(fd: H) FsKind {
    if (os == .windows) {
        var name: [64]u16 = undefined;
        if (Win.GetVolumeInformationByHandleW(fd, null, 0, null, null, null, &name, name.len) == 0) return .other;
        return volume(std.mem.sliceTo(&name, 0));
    }
    if (os != .macos and os != .linux) return .other;
    var st: Stats = undefined;
    return if (fstatfs(fd, &st) == 0) st.kind() else .other;
}
pub fn probePath(path: []const u8) FsKind {
    if (std.mem.findScalar(u8, path, 0) != null) return .other;
    if (os == .windows) {
        var wide: [32768]u16 = undefined;
        if (path.len >= wide.len) return .other;
        const n = std.unicode.wtf8ToWtf16Le(&wide, path) catch return .other;
        wide[n] = 0;
        const fd = Win.CreateFileW(wide[0..n :0], 0, 7, null, 3, 0x02000000, null) orelse return .other;
        if (@intFromPtr(fd) == std.math.maxInt(usize)) return .other;
        defer _ = Win.CloseHandle(fd);
        return probeHandle(fd);
    }
    if (os != .macos and os != .linux) return .other;
    var buf: [4096]u8 = undefined;
    const z = std.fmt.bufPrintSentinel(&buf, "{s}", .{path}, 0) catch return .other;
    var st: Stats = undefined;
    return if (statfs(z, &st) == 0) st.kind() else .other;
}

/// False requires overwriting the entire range. Pre-size ReFS destinations.
pub fn cloneRangeForFs(src: H, so: u64, dst: H, target: u64, len: u64) bool {
    const max = std.math.maxInt(i64);
    if (len == 0 or len > max or so > max - len or target > max - len) return false;
    if (os == .windows) {
        if (probeHandle(dst) != .refs) return false;
        const Range = extern struct { file: H, source: u64, dest: u64, size: u64 };
        const r = Range{ .file = src, .source = so, .dest = target, .size = len };
        var count: u32 = 0;
        return Win.DeviceIoControl(dst, 0x00098344, &r, @sizeOf(Range), null, 0, &count, null) != 0;
    }
    if (os != .linux) return false;
    switch (strategyFor(probeHandle(dst)).clone_mode) {
        .ficlone => {
            const Range = extern struct { fd: i64, source: u64, size: u64, dest: u64 };
            const r = Range{ .fd = src, .source = so, .size = len, .dest = target };
            return L.ioctl(dst, 0x4020940D, @intFromPtr(&r)) == 0;
        },
        .copy_file_range => {
            var from: i64 = @intCast(so);
            var to: i64 = @intCast(target);
            var left = len;
            while (left != 0) {
                const n = L.copy_file_range(src, &from, dst, &to, @intCast(@min(left, 0x7ffff000)), 0);
                if (n == 0 or n > left) return false;
                left -= n;
            }
            return true;
        },
        .copy, .apfs_clonefile, .duplicate_extents => return false,
    }
}
pub fn clonePath(io: Io, src: []const u8, dst: []const u8) !CloneMode {
    return cloneFileForFs(io, probePath(src), src, dst);
}
/// Exclusive creation. Report the actual operation, including byte fallback.
pub fn cloneFileForFs(io: Io, k: FsKind, src: []const u8, dst: []const u8) !CloneMode {
    const mode = strategyFor(k).clone_mode;
    if (os == .macos and mode == .apfs_clonefile) {
        var a: [4096]u8 = undefined;
        var b: [4096]u8 = undefined;
        if (clonefile(try std.fmt.bufPrintSentinel(&a, "{s}", .{src}, 0), try std.fmt.bufPrintSentinel(&b, "{s}", .{dst}, 0), 0) == 0) return mode;
    }
    const input = try cwd().openFile(io, src, .{});
    defer input.close(io);
    const info = try input.stat(io);
    const output = try cwd().createFile(io, dst, .{ .exclusive = true, .permissions = info.permissions });
    errdefer cwd().deleteFile(io, dst) catch |err| std.log.warn("cleanup {s}: {s}", .{ dst, @errorName(err) });
    defer output.close(io);
    if (os == .linux and mode == .ficlone and L.ioctl(output.handle, 0x40049409, @intCast(input.handle)) == 0) return mode;
    if ((os == .windows and mode == .duplicate_extents) or (os == .linux and mode == .copy_file_range)) {
        if (os == .windows) try output.setLength(io, info.size);
        if (cloneRangeForFs(input.handle, 0, output.handle, 0, info.size)) return mode;
    }
    var buf: [65536]u8 = undefined;
    var off: u64 = 0;
    while (off < info.size) {
        const n = try input.readPositionalAll(io, buf[0..@min(buf.len, info.size - off)], off);
        if (n == 0) return error.UnexpectedEof;
        try output.writePositionalAll(io, buf[0..n], off);
        off += n;
    }
    return .copy;
}

/// Exclusive publication. False requests named fallback before publication.
pub fn atomicWriteHint(dir: Io.Dir, name: [:0]const u8, data: []const u8) !bool {
    if (os != .linux) return false;
    if (name.len == 0 or std.mem.findAny(u8, name, "/\x00") != null) return error.InvalidName;
    const fd = dir.handle;
    const policy = strategyFor(probeHandle(fd));
    if (!policy.supports_o_tmpfile) return false;
    const raw = L.openat(fd, ".", .{ .ACCMODE = .RDWR, .CLOEXEC = true, .DIRECTORY = true, .TMPFILE = true }, 0o600);
    if (L.errno(raw) != .SUCCESS) return false;
    const tmp: i32 = @intCast(raw);
    defer _ = L.close(tmp);
    var left = data;
    while (left.len != 0) {
        const n = L.write(tmp, left.ptr, left.len);
        if (n == 0 or n > left.len) return error.WriteFailed;
        left = left[n..];
    }
    if (!policy.skip_fsync and L.fsync(tmp) != 0) return error.SyncFailed;
    if (L.linkat(tmp, "", fd, name, 0x1000) != 0) return false;
    if (!policy.skip_fsync and L.fsync(fd) != 0) return error.PublishedButUnsynced;
    return true;
}

test "main.check filesystem matrix" {
    for ([_]u32{ 0x9123683E, 0x58465342, 0x2FC12FC1, 0xCA451A4E, 0xEF53, 0xF2F52010, 0x01021994, 0 }, [_]FsKind{ .btrfs, .xfs, .zfs, .bcachefs, .ext4, .f2fs, .tmpfs, .other }) |n, k| try t.expectEqual(k, magic(n));
    try t.expectEqual(FsKind.refs, volume(&.{ 'R', 'e', 'F', 'S' }));
    try t.expectEqual(FsKind.ntfs, volume(&.{ 'N', 'T', 'F', 'S' }));
    try t.expectEqual(FsKind.other, volume(&.{}));
    inline for (std.meta.tags(FsKind)) |k| {
        const s = strategyFor(k);
        const reflink = k == .btrfs or k == .xfs or k == .bcachefs;
        const mode: CloneMode = if (reflink) .ficlone else if (k == .refs) .duplicate_extents else if (k == .apfs) .apfs_clonefile else if (k == .zfs) .copy_file_range else .copy;
        try t.expectEqual(mode, s.clone_mode);
        try t.expectEqual(k == .apfs, s.supports_dir_clone);
        try t.expectEqual(reflink or k == .refs or k == .zfs, s.supports_extent_splice);
        try t.expectEqual(reflink or k == .tmpfs or k == .ext4 or k == .f2fs, s.supports_o_tmpfile);
        try t.expectEqual(k == .tmpfs, s.skip_fsync);
        try t.expectEqual(k == .tmpfs or k == .btrfs or k == .bcachefs or k == .zfs, s.skip_userspace_compression);
        try t.expectEqual(@as(usize, if (k == .apfs) 16384 else if (k == .zfs) 131072 else if (k == .refs or k == .btrfs) 65536 else 4096), s.preferred_io_align);
    }
}

test "main.check filesystem clone isolation and exclusive publication" {
    if (os == .macos) try t.expectEqual(FsKind.apfs, probePath("/tmp"));
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const io = t.io;
    const a = t.allocator;
    if (!try atomicWriteHint(tmp.dir, "source", "before")) try tmp.dir.writeFile(io, .{ .sub_path = "source", .data = "before" });
    const src = try tmp.dir.realPathFileAlloc(io, "source", a);
    defer a.free(src);
    const dst = try std.mem.concat(a, u8, &.{ src, ".copy" });
    defer a.free(dst);
    const mode = try clonePath(io, src, dst);
    if (os == .macos) try t.expectEqual(CloneMode.apfs_clonefile, mode);
    try t.expectError(error.PathAlreadyExists, cloneFileForFs(io, .other, src, dst));
    try cwd().writeFile(io, .{ .sub_path = dst, .data = "edited" });
    const bytes = try tmp.dir.readFileAlloc(io, "source", a, .limited(32));
    defer a.free(bytes);
    try t.expectEqualStrings("before", bytes);
}
