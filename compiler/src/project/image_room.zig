//! Room for the images of libraries and dependencies, which every compiler on the machine shares. Each compiler with
//! other sources writes images of its own, so a rule that counts images lets checkouts that take turns remove each
//! other's. Here the one that has the most gives way first, and what a process has open stays.
const std = @import("std");
const gc = @import("../store/gc.zig");
const dense = @import("../store/dense.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

/// Below the home. The next name is for files that older compilers must not remove or read.
pub const place = ".blaze/store/images-1";
/// For all images together, and never more than a quarter of what the disk has for them.
const usual = 16 << 30;

/// The checkout that this program was built in, or else its folder: whoever builds a compiler again has the same.
pub fn builder(a: A, io: Io) !u64 {
    const exe = try std.process.executablePathAlloc(io, a);
    const own = std.fs.path.dirname(exe) orelse exe;
    var dir: ?S = own;
    while (dir) |d| : (dir = std.fs.path.dirname(d)) {
        Io.Dir.cwd().access(io, try std.fs.path.join(a, &.{ d, ".git" }), .{}) catch |err| if (err == error.FileNotFound or err == error.NotDir) continue else return err;
        return std.hash.Wyhash.hash(0, d);
    }
    return std.hash.Wyhash.hash(0, own);
}

const Note = struct { bytes: [256]u8 = undefined };
fn note(buf: *Note, name: S, end: S) !S {
    return std.fmt.bufPrint(&buf.bytes, "{s}.{s}", .{ name, end }) catch error.NameTooLong;
}

/// Notes that `owner` uses the image `name` now.
pub fn use(io: Io, dir: Io.Dir, name: S, owner: u64) !void {
    var buf: Note = .{};
    try dir.writeFile(io, .{ .sub_path = try note(&buf, name, "used"), .data = dense.one(&owner) });
}

/// The name that `Io.File.Atomic` gives a file until it is whole. A build that is killed leaves it.
pub fn temporary(name: S) bool {
    if (name.len != 16) return false;
    for (name) |c| if (!std.ascii.isDigit(c) and (c < 'a' or c > 'f')) return false;
    return true;
}

const Kept = struct {
    name: S,
    size: u64,
    used: i96,
    owner: u64,
    gone: bool = false,
    fn before(_: void, x: Kept, y: Kept) bool {
        return if (x.used == y.used) std.mem.lessThan(u8, x.name, y.name) else x.used < y.used;
    }
};

/// Makes room after `owner` wrote the image `name`, which stays.
pub fn trim(backing: A, io: Io, dir: Io.Dir, name: S, owner: u64) !void {
    try use(io, dir, name, owner);
    return trimTo(backing, io, dir, name, null);
}

fn trimTo(backing: A, io: Io, dir: Io.Dir, name: S, given: ?u64) !void {
    var arena = std.heap.ArenaAllocator.init(backing);
    defer arena.deinit();
    const a = arena.allocator();
    const today = Io.Clock.real.now(io).nanoseconds;
    var found: std.ArrayList(Kept) = .empty;
    var shares: std.array_hash_map.Auto(u64, u64) = .empty;
    var used: u64 = 0;
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind != .file or std.mem.endsWith(u8, entry.name, ".seal") or std.mem.endsWith(u8, entry.name, ".used")) continue;
        // Another build can remove any of these first.
        const stat = dir.statFile(io, entry.name, .{}) catch |err| if (err == error.FileNotFound) continue else return err;
        if (temporary(entry.name)) {
            // A younger one can belong to a build that still writes it.
            if (today - stat.mtime.nanoseconds > std.time.ns_per_hour) try remove(io, dir, entry.name);
            continue;
        }
        var x: Kept = .{ .name = try a.dupe(u8, entry.name), .size = stat.size, .used = stat.mtime.nanoseconds, .owner = 0 };
        var buf: Note = .{};
        const last = try note(&buf, entry.name, "used");
        if (dir.statFile(io, last, .{})) |s| {
            x.used = @max(x.used, s.mtime.nanoseconds);
            var bytes: [8]u8 = undefined;
            const text = dir.readFile(io, last, &bytes) catch |err| if (err == error.FileNotFound) "" else return err;
            if (text.len == 8) x.owner = @bitCast(bytes);
        } else |err| if (err != error.FileNotFound) return err;
        used += x.size;
        try found.append(a, x);
        const share = try shares.getOrPutValue(a, x.owner, 0);
        share.value_ptr.* += x.size;
    }
    const room = given orelse @min(usual, (used +| (try gc.volume(io, dir)).free) / 4);
    std.mem.sort(Kept, found.items, {}, Kept.before);
    while (used > room) {
        const most = most: {
            var best: ?usize = null;
            for (shares.values(), 0..) |n, i| if (n != 0 and (best == null or n > shares.values()[best.?])) {
                best = i;
            };
            // All that is left is in use.
            break :most best orelse return;
        };
        const freed = for (found.items) |*x| {
            if (x.gone or x.owner != shares.keys()[most] or std.mem.eql(u8, x.name, name)) continue;
            // Whatever comes of it, nobody asks for this one again.
            x.gone = true;
            if (try unused(io, dir, x.name)) break x.size;
        } else {
            shares.values()[most] = 0;
            continue;
        };
        shares.values()[most] -= freed;
        used -= freed;
    }
}

/// Removes an image unless a process has it open.
fn unused(io: Io, dir: Io.Dir, name: S) !bool {
    const file = dir.openFile(io, name, .{ .lock = .exclusive, .lock_nonblocking = true }) catch |err| switch (err) {
        error.FileNotFound => return true,
        error.WouldBlock => return false,
        else => return err,
    };
    defer file.close(io);
    try remove(io, dir, name);
    for ([_]S{ "seal", "used" }) |end| {
        var buf: Note = .{};
        try remove(io, dir, try note(&buf, name, end));
    }
    return true;
}

fn remove(io: Io, dir: Io.Dir, name: S) !void {
    dir.deleteFile(io, name) catch |err| if (err != error.FileNotFound) return err;
}

const t = std.testing;

fn there(dir: Io.Dir, name: S) bool {
    return if (dir.access(t.io, name, .{})) true else |_| false;
}

test "rust.mono two compilers that take turns keep their images" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    const second = std.time.ns_per_s;
    const old = Io.Clock.real.now(t.io).nanoseconds - 7000 * second;
    var buf: [32]u8 = undefined;
    // One is built again and again, and each time it has other sources. The other one stays as it is and rests.
    for ([_]S{ "still.names", "still.library" }) |name| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = "12345678" });
        try use(t.io, tmp.dir, name, 1);
        var other: Note = .{};
        for ([_]S{ name, try note(&other, name, "used") }) |f| try tmp.dir.setTimestamps(t.io, f, .{ .modify_timestamp = .{ .new = .{ .nanoseconds = old } } });
    }
    for (0..12) |i| for ([_]S{ "names", "library" }) |kind| {
        const name = try std.fmt.bufPrint(&buf, "{d}.{s}", .{ i, kind });
        try tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = "12345678" });
        try use(t.io, tmp.dir, name, 2);
        for ([_]S{ "", ".used" }) |end| {
            var other: [40]u8 = undefined;
            try tmp.dir.setTimestamps(t.io, try std.fmt.bufPrint(&other, "{s}{s}", .{ name, end }), .{ .modify_timestamp = .{ .new = .{ .nanoseconds = old + @as(i96, @intCast(i + 1)) * second } } });
        }
        try trimTo(t.allocator, t.io, tmp.dir, name, 48);
        for ([_]S{ "still.names", "still.library", name }) |x| try t.expect(there(tmp.dir, x));
    };
    // The bound holds for all kinds together.
    for (0..12) |i| for ([_]S{ "names", "library" }) |kind| try t.expectEqual(i >= 10, there(tmp.dir, try std.fmt.bufPrint(&buf, "{d}.{s}", .{ i, kind })));
    try t.expect(!there(tmp.dir, "3.names.used"));
}

test "rust.mono an open image and the last one written stay, and what killed builds left goes" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    const today = Io.Clock.real.now(t.io).nanoseconds;
    const rows = [_]struct { S, i96, bool }{
        .{ "a.names", 90, true },           .{ "b.names", 80, false },
        .{ "c.library", 70, false },        .{ "d.dependencies", 60, true },
        .{ "0123456789abcdef", 61, false }, .{ "0123456789abcde0", 59, true },
    };
    for (rows) |x| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = x[0], .data = "1234" });
        try tmp.dir.setTimestamps(t.io, x[0], .{ .modify_timestamp = .{ .new = .{ .nanoseconds = today - x[1] * std.time.ns_per_min } } });
    }
    const open = try tmp.dir.openFile(t.io, "a.names", .{ .lock = .shared });
    try trimTo(t.allocator, t.io, tmp.dir, "d.dependencies", 1);
    for (rows) |x| try t.expectEqual(x[2], there(tmp.dir, x[0]));
    open.close(t.io);
    try trimTo(t.allocator, t.io, tmp.dir, "d.dependencies", 1);
    try t.expect(!there(tmp.dir, "a.names") and there(tmp.dir, "d.dependencies"));
}
