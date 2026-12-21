// Executable images are already signed by the Mach-O writer. Never wrap them
// in an extent header, patch them in place or hardlink a writable output.
const std = @import("std");
const os = @import("builtin").os.tag;
const store = @import("item_store.zig");
const hash = @import("extents.zig").hash;
const Io = std.Io;
const Id = store.Hash;

fn publish(io: Io, dir: Io.Dir, path: []const u8, bytes: []const u8, executable: bool) !void {
    var tmp = try dir.createFileAtomic(io, path, .{ .replace = true });
    defer tmp.deinit(io);
    try tmp.file.writeStreamingAll(io, bytes);
    if (os != .windows and executable) try tmp.file.setPermissions(io, .fromMode(0o755));
    try tmp.file.sync(io);
    try tmp.replace(io);
}

// Local immutable APFS store only. The receipt detects accidental changes,
// including replacement and writes with restored mtime. It does not protect
// against a malicious store owner able to forge both files.
fn receipt(id: Id, stat: Io.File.Stat) Id {
    return hash(&(id ++ std.mem.toBytes(stat.inode) ++ std.mem.toBytes(stat.size) ++ std.mem.toBytes(@as(i128, stat.ctime.toNanoseconds())) ++ std.mem.toBytes(@as(i128, stat.mtime.toNanoseconds()))));
}

pub fn stage(io: Io, dir: Io.Dir, bytes: []const u8) !Id {
    if (bytes.len == 0) return error.Corrupt;
    const id = hash(bytes);
    const root = try dir.createDirPathOpen(io, "exec", .{});
    defer root.close(io);
    const name = std.fmt.bytesToHex(id, .lower);
    try publish(io, root, &name, bytes, true);
    if (os == .macos) {
        const file = try root.openFile(io, &name, .{ .follow_symlinks = false });
        defer file.close(io);
        const stat = try file.stat(io);
        if (stat.size != bytes.len) return error.Corrupt;
        const mapping = try store.mapReadOnly(file, io, bytes.len);
        defer store.releaseMapping(mapping);
        if (!std.mem.eql(u8, bytes, mapping)) return error.Corrupt;
        try publish(io, root, name ++ ".seal", &receipt(id, stat), false);
    }
    return id;
}

extern "c" fn fclonefileat(src: c_int, dst_dir: c_int, dst: [*:0]const u8, flags: u32) c_int;

// Pin the verified source via its open descriptor and rename a fresh sibling
// over the destination only once cloning succeeds, including for running apps.
fn clone(io: Io, file: Io.File, path: []const u8) !bool {
    const parent = try Io.Dir.cwd().openDir(io, std.fs.path.dirname(path) orelse ".", .{});
    defer parent.close(io);
    var nonce: [16]u8 = undefined;
    io.random(&nonce);
    const tmp = ".blaze-" ++ std.fmt.bytesToHex(nonce, .lower) ++ "\x00";
    switch (std.posix.errno(fclonefileat(file.handle, parent.handle, tmp[0 .. tmp.len - 1 :0], 0))) {
        .SUCCESS => {},
        .XDEV, .OPNOTSUPP => return false,
        else => |err| return std.posix.unexpectedErrno(err),
    }
    errdefer parent.deleteFile(io, tmp[0 .. tmp.len - 1]) catch |err| std.log.warn("clone cleanup failed: {s}", .{@errorName(err)});
    try parent.rename(tmp[0 .. tmp.len - 1], parent, std.fs.path.basename(path), io);
    return true;
}

pub fn restore(io: Io, dir: Io.Dir, id: Id, path: []const u8) !usize {
    const name = "exec/" ++ std.fmt.bytesToHex(id, .lower);
    const file = try dir.openFile(io, name, .{ .follow_symlinks = false });
    defer file.close(io);
    const stat = try file.stat(io);
    if (stat.kind != .file or stat.size == 0) return error.Corrupt;
    if (os == .macos and stat.permissions.toMode() & 0o7777 == 0o755) {
        var buf: [33]u8 = undefined;
        const seal = dir.readFile(io, (name ++ ".seal"), &buf) catch |err| switch (err) {
            error.FileNotFound => "",
            else => return err,
        };
        if (std.mem.eql(u8, seal, &receipt(id, stat)) and try clone(io, file, path)) return stat.size;
    }
    const mapping = try store.mapReadOnly(file, io, stat.size);
    defer store.releaseMapping(mapping);
    if (!std.mem.eql(u8, &id, &hash(mapping))) return error.Corrupt;
    try publish(io, .cwd(), path, mapping, true);
    return stat.size;
}
