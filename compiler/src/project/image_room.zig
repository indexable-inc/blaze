//! Room for the images of libraries and dependencies, which every compiler on the machine shares. Each compiler with
//! other sources writes images of its own, so a rule that counts images lets checkouts that take turns remove each
//! other's. Here `Kept.Turn` says who gives way first, and what a process has open stays.
const std = @import("std");
const images = @import("../store/image_files.zig");
const gc = @import("../store/gc.zig");
const dense = @import("../store/dense.zig");
const sources = @import("sources");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt;
const mem = std.mem;
const time = std.time;

/// Below the home. The next name is for files that older compilers must not remove or read.
pub const place = ".blaze/store/" ++ images.directory;
/// For all images together, and never more than a quarter of what the disk has for them.
const usual = 16 << 30;
/// Beside the images: which one was removed, when, and for whom. The end keeps older compilers from taking it for an
/// image.
const removals = "removals.used";

/// The checkout that this program was built in, or else its folder: whoever builds a compiler again has the same.
pub fn builder(a: A, io: Io) !u64 {
    const exe = try std.process.executablePathAlloc(io, a);
    const own = std.fs.path.dirname(exe) orelse exe;
    var dir: ?S = own;
    while (dir) |d| : (dir = std.fs.path.dirname(d)) {
        Io.Dir.cwd().access(io, try std.fs.path.join(a, &.{ d, ".git" }), .{}) catch |err|
            if (err == error.FileNotFound or err == error.NotDir) continue else return err;
        return std.hash.Wyhash.hash(0, d);
    }
    return std.hash.Wyhash.hash(0, own);
}

const Note = struct { bytes: [256]u8 = undefined };

fn note(buf: *Note, name: S, end: S) !S {
    return fmt.bufPrint(&buf.bytes, "{s}.{s}", .{ name, end }) catch error.NameTooLong;
}

/// Who used an image last. Older compilers write and read the owner alone.
const User = extern struct { owner: u64 = 0, compiler: u64 = 0 };

/// Notes that `owner` uses the image `name` now.
pub fn use(io: Io, dir: Io.Dir, name: S, owner: u64) !void {
    return useBy(io, dir, name, .{ .owner = owner, .compiler = mem.readInt(u64, sources.library[0..8], .little) });
}

fn useBy(io: Io, dir: Io.Dir, name: S, user: User) !void {
    var buf: Note = .{};
    try dir.writeFile(io, .{ .sub_path = try note(&buf, name, "used"), .data = dense.one(&user) });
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
    made: i96,
    by: User,
    turn: Turn = .shared,
    gone: bool = false,

    /// Who gives way first. In the same turn it is the oldest, and among `shared` that of the builder with the most.
    const Turn = enum {
        /// Its builder used no image for a day.
        gone_quiet,
        /// Its builder has another compiler by now, and that one did not ask for it.
        replaced,
        /// Its builder used no image for an hour.
        resting,
        shared,
        /// Who makes room wrote it within the hour: its next run asks for it.
        own,
    };

    fn before(_: void, x: Kept, y: Kept) bool {
        return if (x.used == y.used) mem.lessThan(u8, x.name, y.name) else x.used < y.used;
    }
};

/// Makes room after `owner` wrote the image `name`, which stays.
pub fn trim(backing: A, io: Io, dir: Io.Dir, name: S, owner: u64) !void {
    try use(io, dir, name, owner);
    return trimTo(backing, io, dir, name, owner, null);
}

fn trimTo(backing: A, io: Io, dir: Io.Dir, name: S, owner: u64, given: ?u64) !void {
    var arena = std.heap.ArenaAllocator.init(backing);
    defer arena.deinit();
    const a = arena.allocator();
    const today = Io.Clock.real.now(io).nanoseconds;
    var found: std.ArrayList(Kept) = .empty;
    var builders: std.array_hash_map.Auto(u64, struct { share: u64 = 0, used: i96 = 0, compiler: u64 = 0 }) = .empty;
    var used: u64 = 0;
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind != .file or mem.endsWith(u8, entry.name, ".seal") or mem.endsWith(u8, entry.name, ".used")) {
            continue;
        }
        // Another build can remove any of these first.
        const stat = dir.statFile(io, entry.name, .{}) catch |err|
            if (err == error.FileNotFound) continue else return err;
        if (temporary(entry.name)) {
            // A younger one can belong to a build that still writes it.
            if (today - stat.mtime.nanoseconds > time.ns_per_hour) try remove(io, dir, entry.name);
            continue;
        }
        var x: Kept = .{
            .name = try a.dupe(u8, entry.name),
            .size = stat.size,
            .used = stat.mtime.nanoseconds,
            .made = stat.mtime.nanoseconds,
            .by = .{},
        };
        var buf: Note = .{};
        const last = try note(&buf, entry.name, "used");
        if (dir.statFile(io, last, .{})) |s| {
            x.used = @max(x.used, s.mtime.nanoseconds);
            // A torn or older note leaves the rest zero.
            _ = dir.readFile(io, last, mem.asBytes(&x.by)) catch |err| if (err != error.FileNotFound) return err;
        } else |err| if (err != error.FileNotFound) return err;
        used += x.size;
        try found.append(a, x);
        const with = try builders.getOrPutValue(a, x.by.owner, .{});
        with.value_ptr.share += x.size;
        if (x.used >= with.value_ptr.used) {
            with.value_ptr.used = x.used;
            with.value_ptr.compiler = x.by.compiler;
        }
    }
    const room = given orelse @min(usual, (used +| (try gc.volume(io, dir)).free) / 4);
    if (used <= room) return;
    mem.sort(Kept, found.items, {}, Kept.before);
    for (found.items) |*x| {
        const by = builders.get(x.by.owner).?;
        const idle = today - by.used;
        x.turn = if (idle > time.ns_per_day)
            .gone_quiet
        else if (x.by.compiler != by.compiler)
            .replaced
        else if (idle > time.ns_per_hour)
            .resting
        else if (x.by.owner == owner and today - x.made < time.ns_per_hour)
            .own
        else
            .shared;
        x.gone = mem.eql(u8, x.name, name);
    }
    for (std.enums.values(Kept.Turn)) |turn| {
        while (used > room) {
            var next: ?*Kept = null;
            for (found.items) |*x| {
                if (x.gone or x.turn != turn) continue;
                if (next == null or
                    (turn == .shared and builders.get(x.by.owner).?.share > builders.get(next.?.by.owner).?.share))
                {
                    next = x;
                }
            }
            // The rest of this turn is in use.
            const x = next orelse break;
            x.gone = true;
            if (!try unused(io, dir, x.name)) continue;
            try noteRemoval(
                io,
                dir,
                try fmt.allocPrint(a, "{d} {s} {d} MB of {x}, {t}, idle {d} min, for {s} of {x}: {d} of {d} MB\n", .{
                    @divFloor(today, time.ns_per_s),
                    x.name,
                    x.size >> 20,
                    x.by.owner,
                    x.turn,
                    @divFloor(today - x.used, time.ns_per_min),
                    name,
                    owner,
                    used >> 20,
                    room >> 20,
                }),
            );
            builders.getPtr(x.by.owner).?.share -= x.size;
            used -= x.size;
        }
    }
}

fn noteRemoval(io: Io, dir: Io.Dir, line: S) !void {
    const file = try dir.createFile(io, removals, .{ .truncate = false, .lock = .exclusive });
    defer file.close(io);
    const at = (try file.stat(io)).size;
    // Some thousand lines are enough to see which builders displace each other.
    const from = if (at > 1 << 20) 0 else at;
    if (from != at) try file.setLength(io, 0);
    try file.writePositionalAll(io, line, from);
}

/// Removes an image unless a process has it open.
fn unused(io: Io, dir: Io.Dir, name: S) !bool {
    const file = images.exclusive(io, dir, name) catch |err| switch (err) {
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
    const second = time.ns_per_s;
    const old = Io.Clock.real.now(t.io).nanoseconds - 7000 * second;
    var buf: [32]u8 = undefined;
    // One is built again and again, and each time it has other sources. The other one stays as it is and rests.
    for ([_]S{ "still.names", "still.library" }) |name| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = "12345678" });
        try use(t.io, tmp.dir, name, 1);
        var other: Note = .{};
        for ([_]S{ name, try note(&other, name, "used") }) |f| {
            try tmp.dir.setTimestamps(t.io, f, .{ .modify_timestamp = .{ .new = .{ .nanoseconds = old } } });
        }
    }
    for (0..12) |i| {
        for ([_]S{ "names", "library" }) |kind| {
            const name = try fmt.bufPrint(&buf, "{d}.{s}", .{ i, kind });
            try tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = "12345678" });
            try useBy(t.io, tmp.dir, name, .{ .owner = 2, .compiler = i });
            for ([_]S{ "", ".used" }) |end| {
                var other: [40]u8 = undefined;
                try tmp.dir.setTimestamps(
                    t.io,
                    try fmt.bufPrint(&other, "{s}{s}", .{ name, end }),
                    .{ .modify_timestamp = .{ .new = .{ .nanoseconds = old + @as(i96, @intCast(i + 1)) * second } } },
                );
            }
            try trimTo(t.allocator, t.io, tmp.dir, name, 2, 48);
            for ([_]S{ "still.names", "still.library", name }) |x| try t.expect(there(tmp.dir, x));
        }
    }
    // The bound holds for all kinds together.
    for (0..12) |i| {
        for ([_]S{ "names", "library" }) |kind| {
            try t.expectEqual(i >= 10, there(tmp.dir, try fmt.bufPrint(&buf, "{d}.{s}", .{ i, kind })));
        }
    }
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
        try tmp.dir.setTimestamps(t.io, x[0], .{ .modify_timestamp = .{ .new = .{
            .nanoseconds = today - x[1] * time.ns_per_min,
        } } });
    }
    const open = try tmp.dir.openFile(t.io, "a.names", .{ .lock = .shared });
    try trimTo(t.allocator, t.io, tmp.dir, "d.dependencies", 0, 1);
    for (rows) |x| try t.expectEqual(x[2], there(tmp.dir, x[0]));
    open.close(t.io);
    try trimTo(t.allocator, t.io, tmp.dir, "d.dependencies", 0, 1);
    try t.expect(!there(tmp.dir, "a.names") and there(tmp.dir, "d.dependencies"));
}

test "rust.mono who gives way when all images do not fit" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const Row = struct { name: S, by: User, made: i96, used: i96 };
    // Builder 1 makes room. Ages are in minutes, and all images have the same size.
    const rows = [_]Row{
        .{ .name = "new.names", .by = .{ .owner = 1, .compiler = 7 }, .made = 0, .used = 0 },
        .{ .name = "hour.library", .by = .{ .owner = 1, .compiler = 7 }, .made = 50, .used = 50 },
        .{ .name = "hour.dependencies", .by = .{ .owner = 1, .compiler = 7 }, .made = 40, .used = 40 },
        .{ .name = "earlier.library", .by = .{ .owner = 1, .compiler = 7 }, .made = 90, .used = 30 },
        .{ .name = "last_compiler.library", .by = .{ .owner = 1, .compiler = 6 }, .made = 4, .used = 3 },
        .{ .name = "other.library", .by = .{ .owner = 2 }, .made = 600, .used = 20 },
        .{ .name = "other.names", .by = .{ .owner = 2 }, .made = 5, .used = 5 },
        .{ .name = "quiet.names", .by = .{ .owner = 3 }, .made = 3000, .used = 1500 },
        .{ .name = "quiet.library", .by = .{ .owner = 3, .compiler = 7 }, .made = 3000, .used = 1460 },
        .{ .name = "morning.names", .by = .{ .owner = 4, .compiler = 2 }, .made = 3000, .used = 1400 },
        .{ .name = "morning.library", .by = .{ .owner = 4, .compiler = 3 }, .made = 3000, .used = 1300 },
    };
    // At `earlier` builder 1 has the most.
    const order = [_]S{
        "quiet.names",     "quiet.library",     "morning.names", "last_compiler.library",
        "morning.library", "earlier.library",   "other.library", "other.names",
        "hour.library",    "hour.dependencies",
    };
    const today = Io.Clock.real.now(t.io).nanoseconds;
    for (0..rows.len) |n| {
        errdefer std.debug.print("{d} of them go\n", .{n});
        var tmp = t.tmpDir(.{ .iterate = true });
        defer tmp.cleanup();
        for (rows) |x| {
            try tmp.dir.writeFile(t.io, .{ .sub_path = x.name, .data = "1234" });
            try useBy(t.io, tmp.dir, x.name, x.by);
            var other: Note = .{};
            for ([_]S{ x.name, try note(&other, x.name, "used") }, [_]i96{ x.made, x.used }) |f, age| {
                try tmp.dir.setTimestamps(t.io, f, .{ .modify_timestamp = .{ .new = .{
                    .nanoseconds = today - age * time.ns_per_min,
                } } });
            }
        }
        // Reads what an older compiler wrote.
        try tmp.dir.writeFile(t.io, .{ .sub_path = "other.names.used", .data = dense.one(&@as(u64, 2)) });
        try tmp.dir.setTimestamps(t.io, "other.names.used", .{ .modify_timestamp = .{ .new = .{
            .nanoseconds = today - 5 * time.ns_per_min,
        } } });
        try trimTo(t.allocator, t.io, tmp.dir, "new.names", 1, 4 * (rows.len - n));
        for (order[0..n]) |x| try t.expect(!there(tmp.dir, x));
        for (order[n..]) |x| try t.expect(there(tmp.dir, x));
        try t.expect(there(tmp.dir, "new.names") and there(tmp.dir, removals) == (n != 0));
    }
}
