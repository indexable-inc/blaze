//! The log inode owns the lock. Publish only a synced prefix by atomic
//! replacement of its length and chain digest. Ignore unpublished bytes.
const std = @import("std");
const Io = std.Io;
const A = std.mem.Allocator;
const Id = [32]u8;
const Hash = std.crypto.hash.Blake3;
pub const Change = extern struct { key: Id, id: Id };
const log = "manifest.blpd";
const head = "manifest.head";
const magic = "BLPD0100";
const Index = std.AutoHashMapUnmanaged(Id, Id);
const State = struct { torn: bool = false, end: u64 = 0, chain: Id = @splat(0) };

fn digest(x: []const u8, y: []const u8) Id {
    var hash = Hash.init(.{});
    hash.update(x);
    hash.update(y);
    var id: Id = undefined;
    hash.final(&id);
    return id;
}

fn replay(a: A, io: Io, dir: Io.Dir, file: Io.File, index: *Index) !State {
    var h: [81]u8 = undefined;
    const data = dir.readFile(io, head, &h) catch |err| switch (err) {
        error.FileNotFound => return .{},
        else => return err,
    };
    if (data.len != 80 or !std.mem.eql(u8, h[0..8], magic) or !std.mem.eql(u8, h[48..80], &digest(h[0..48], ""))) return error.CorruptLog;
    const end = std.mem.readInt(u64, h[8..16], .little);
    const limit = @min(end, try file.length(io));
    var s: State = .{};
    var f: [80]u8 = undefined;
    while (limit - s.end >= 80) {
        if (try file.readPositionalAll(io, &f, s.end) != 80) return error.CorruptLog;
        const n = std.mem.readInt(u32, f[8..12], .little);
        if (!std.mem.eql(u8, f[0..8], magic) or n == 0 or std.mem.readInt(u32, f[12..16], .little) != ~n or !std.mem.eql(u8, f[16..48], &s.chain)) return error.CorruptLog;
        const size = @as(u64, n) * 64 + 80;
        if (size > limit - s.end) break;
        const rows = try a.alloc(Change, n);
        defer a.free(rows);
        const bytes = std.mem.sliceAsBytes(rows);
        if (try file.readPositionalAll(io, bytes, s.end + 80) != bytes.len) return error.CorruptLog;
        s.chain = digest(f[0..48], bytes);
        if (!std.mem.eql(u8, &s.chain, f[48..80])) return error.CorruptLog;
        for (rows) |row| try index.put(a, row.key, row.id);
        s.end += size;
    }
    if (limit == end and (s.end != end or !std.mem.eql(u8, &s.chain, h[16..48]))) return error.CorruptLog;
    s.torn = limit < end;
    return s;
}

pub fn lookup(a: A, io: Io, dir: Io.Dir, key: Id) !?Id {
    const file = dir.openFile(io, log, .{ .lock = .shared }) catch |err| switch (err) {
        error.FileNotFound => {
            const existing = dir.openFile(io, head, .{}) catch |e| switch (e) {
                error.FileNotFound => return null,
                else => return e,
            };
            existing.close(io);
            return error.CorruptLog;
        },
        else => return err,
    };
    defer file.close(io);
    var index: Index = .empty;
    defer index.deinit(a);
    _ = try replay(a, io, dir, file, &index);
    return index.get(key);
}

pub fn insert(a: A, io: Io, dir: Io.Dir, change: Change) !void {
    _ = try publish(a, io, dir, &.{change}, true);
}

pub fn commit(a: A, io: Io, dir: Io.Dir, changes: []const Change) !usize {
    return publish(a, io, dir, changes, false);
}

fn publish(a: A, io: Io, dir: Io.Dir, changes: []const Change, immutable: bool) !usize {
    const file = try dir.createFile(io, log, .{ .read = true, .truncate = false, .lock = .exclusive });
    defer file.close(io);
    var index: Index = .empty;
    defer index.deinit(a);
    const s = try replay(a, io, dir, file, &index);
    var seen: std.AutoHashMapUnmanaged(Id, void) = .empty;
    defer seen.deinit(a);
    var dirty: std.ArrayList(Change) = .empty;
    defer dirty.deinit(a);
    for (changes) |row| {
        if ((try seen.getOrPut(a, row.key)).found_existing) return error.DuplicateKey;
        if (index.get(row.key)) |old| {
            if (std.mem.eql(u8, &old, &row.id)) continue;
            if (immutable) return error.KeyConflict;
        }
        try dirty.append(a, row);
    }
    if (dirty.items.len == 0) return 0;
    const n = std.math.cast(u32, dirty.items.len) orelse return error.TooManyChanges;
    const bytes = std.mem.sliceAsBytes(dirty.items);
    var f: [80]u8 = undefined;
    f[0..8].* = magic.*;
    std.mem.writeInt(u32, f[8..12], n, .little);
    std.mem.writeInt(u32, f[12..16], ~n, .little);
    f[16..48].* = s.chain;
    f[48..80].* = digest(f[0..48], bytes);
    // Repair a stale head before reusing torn bytes, so a second crash
    // cannot accidentally publish a replacement frame.
    if (s.torn) try writeHead(io, dir, s.end, s.chain);
    if (try file.length(io) != s.end) try file.setLength(io, s.end);
    try file.writePositionalAll(io, &f, s.end);
    try file.writePositionalAll(io, bytes, s.end + 80);
    try file.sync(io);
    try writeHead(io, dir, s.end + 80 + bytes.len, f[48..80].*);
    return n;
}

fn writeHead(io: Io, dir: Io.Dir, end: u64, chain: Id) !void {
    var f: [80]u8 = undefined;
    f[0..8].* = magic.*;
    var temp = try dir.createFileAtomic(io, head, .{ .replace = true });
    defer temp.deinit(io);
    std.mem.writeInt(u64, f[8..16], end, .little);
    f[16..48].* = chain;
    f[48..80].* = digest(f[0..48], "");
    try temp.file.writePositionalAll(io, &f, 0);
    try temp.file.sync(io);
    try temp.replace(io);
    if (@import("builtin").os.tag != .windows) {
        const parent: Io.File = .{ .handle = dir.handle, .flags = .{ .nonblocking = false } };
        try parent.sync(io);
    }
}
