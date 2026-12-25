//! Digests of files as an earlier run of the same command read them. One small file per use, with the rows that its
//! last run needed, so nothing has to clean it. Losing it costs one run that reads all files again.
const std = @import("std");
const cache = @import("cache.zig");
const publication = @import("../../store/publication.zig");
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;
const fs = std.fs;
const mem = std.mem;
const Digest = [32]u8;

/// A file cannot change and keep its `ctime`.
pub const Identity = extern struct {
    size: u64,
    inode: u64,
    mtime: [2]u64,
    ctime: [2]u64,

    pub fn of(stat: Io.File.Stat) Identity {
        return .{
            .size = stat.size,
            .inode = @intCast(stat.inode),
            .mtime = @bitCast(@as(i128, stat.mtime.nanoseconds)),
            .ctime = @bitCast(@as(i128, stat.ctime.nanoseconds)),
        };
    }
};
const Row = extern struct { is: Identity, digest: Digest };
/// Some systems count the time of a file in steps of some milliseconds: a second write in one step looks like none.
const step = 100 * std.time.ns_per_ms;

pub const Known = struct {
    a: A,
    io: Io,
    path: S,
    step: i96 = step,
    /// Where the unpacked sources of published packages lie. Those never change, so the directory of one stands for all
    /// in it.
    published: S = "",
    lock: Io.Mutex = .init,
    old: std.AutoHashMapUnmanaged(Identity, Digest) = .empty,
    used: std.AutoArrayHashMapUnmanaged(Identity, Digest) = .empty,
    read: usize = 0,

    /// `a` has to outlive this, and every thread that asks can use it.
    pub fn open(a: A, io: Io, path: S) !Known {
        var out: Known = .{ .a = a, .io = io, .path = path };
        const bytes = try publication.read(io, Io.Dir.cwd(), path, a, .@"1") orelse return out;
        // Half written or damaged: as if there were none.
        if (bytes.len < 32 or (bytes.len - 32) % @sizeOf(Row) != 0 or !mem.eql(u8, bytes[0..32], &sum(bytes[32..]))) {
            return out;
        }
        const rows = (bytes.len - 32) / @sizeOf(Row);
        try out.old.ensureTotalCapacity(a, std.math.cast(u32, rows) orelse return out);
        for (0..rows) |i| {
            const row = mem.bytesToValue(Row, bytes[32 + i * @sizeOf(Row) ..][0..@sizeOf(Row)]);
            out.old.putAssumeCapacity(row.is, row.digest);
        }
        return out;
    }

    /// The digest of a file, or of what it held when an earlier run read it, if it is still that file.
    pub fn file(known: ?*Known, io: Io, dir: Io.Dir, path: S) !Digest {
        const k = known orelse return cache.fileHash(io, dir, path);
        const stat = try dir.statFile(io, path, .{ .follow_symlinks = false });
        if (stat.kind != .file) return cache.fileHash(io, dir, path);
        const is: Identity = .of(stat);
        if (try k.find(is)) |digest| return digest;
        const start = Io.Clock.real.now(io).nanoseconds;
        const digest = try cache.fileHash(io, dir, path);
        const after: Identity = .of(try dir.statFile(io, path, .{ .follow_symlinks = false }));
        try k.lock.lock(io);
        defer k.lock.unlock(io);
        k.read += 1;
        if (std.meta.eql(is, after) and start - stat.ctime.nanoseconds >= k.step) try k.used.put(k.a, is, digest);
        return digest;
    }

    /// The digest of the package in the directory `path`. One that was unpacked again has another identity.
    pub fn tree(k: *Known, a: A, path: S) !Digest {
        if (k.published.len == 0 or !mem.eql(u8, fs.path.dirname(path) orelse "", k.published)) {
            return cache.snapshot(a, k.io, path, .package, k);
        }
        const stat = try Io.Dir.cwd().statFile(k.io, path, .{ .follow_symlinks = false });
        const is: Identity = .of(stat);
        if (try k.find(is)) |digest| return digest;
        const start = Io.Clock.real.now(k.io).nanoseconds;
        const digest = try cache.snapshot(a, k.io, path, .package, k);
        try k.lock.lock(k.io);
        defer k.lock.unlock(k.io);
        k.read += 1;
        if (stat.kind == .directory and start - stat.ctime.nanoseconds >= k.step) try k.used.put(k.a, is, digest);
        return digest;
    }

    fn find(k: *Known, is: Identity) !?Digest {
        try k.lock.lock(k.io);
        defer k.lock.unlock(k.io);
        const digest = k.old.get(is) orelse k.used.get(is) orelse return null;
        try k.used.put(k.a, is, digest);
        return digest;
    }

    /// Leaves the next run what this one needed.
    pub fn keep(k: *Known) !void {
        if (k.read == 0) return;
        const rows = try k.a.alloc(Row, k.used.count());
        defer k.a.free(rows);
        for (rows, k.used.keys(), k.used.values()) |*row, is, digest| row.* = .{ .is = is, .digest = digest };
        const bytes = mem.sliceAsBytes(rows);
        try publication.write(k.io, Io.Dir.cwd(), k.path, &.{ &sum(bytes), bytes }, .{
            .kind = .private,
            .make_path = true,
        });
    }

    fn sum(bytes: S) Digest {
        var out: Digest = undefined;
        std.crypto.hash.Blake3.hash(bytes, &out, .{});
        return out;
    }
};

test "rust.host a file is read once until it changes" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const store = try fs.path.join(a, &.{ root, "store", "known" });
    const tree = try fs.path.join(a, &.{ root, "app" });
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/a", .data = "one" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/b", .data = "two" });
    const Edit = union(enum) { none, write: S, replace: S, damage, delete };
    // How many files each run reads.
    for ([_]struct { Edit, usize }{
        .{ .none, 2 },
        .{ .none, 0 },
        // As long as before, in place and as another file.
        .{ .{ .write = "six" }, 1 },
        .{ .none, 0 },
        .{ .{ .replace = "ten" }, 1 },
        .{ .delete, 0 },
        // The run before did not need it.
        .{ .{ .write = "two" }, 1 },
        .{ .damage, 2 },
        .{ .none, 0 },
    }, 0..) |case, i| {
        errdefer std.debug.print("case {d}\n", .{i});
        switch (case[0]) {
            .none => {},
            .write => |text| {
                // This test turns `step` off, so two writes must not share one step of the clock. Windows counts in 16
                // ms.
                try t.io.sleep(.fromMilliseconds(50), .awake);
                try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/b", .data = text });
            },
            .replace => |text| {
                try tmp.dir.writeFile(t.io, .{ .sub_path = "new", .data = text });
                try tmp.dir.rename("new", tmp.dir, "app/src/b", t.io);
            },
            .delete => try tmp.dir.deleteFile(t.io, "app/src/b"),
            .damage => {
                const text = try tmp.dir.readFileAlloc(t.io, "store/known", a, .unlimited);
                text[40] ^= 1;
                try tmp.dir.writeFile(t.io, .{ .sub_path = "store/known", .data = text });
            },
        }
        var known: Known = try .open(a, t.io, store);
        known.step = 0;
        try t.expectEqual(
            try cache.snapshot(a, t.io, tree, .package, null),
            try cache.snapshot(a, t.io, tree, .package, &known),
        );
        try t.expectEqual(case[1], known.read);
        try known.keep();
    }
    // It can be written again before the clock moves on.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/a", .data = "new" });
    var known: Known = try .open(a, t.io, store);
    known.step = std.time.ns_per_hour;
    for (0..2) |_| _ = try Known.file(&known, t.io, tmp.dir, "app/a");
    try t.expectEqual(2, known.read);
}

test "rust.host a published package is walked once until it is unpacked again" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const store = try fs.path.join(a, &.{ root, "store", "known" });
    const src = try fs.path.join(a, &.{ root, "src" });
    const one = try fs.path.join(a, &.{ src, "one-1.0.0" });
    const own = try fs.path.join(a, &.{ root, "own" });
    for ([_]S{ "src/one-1.0.0", "own" }) |dir| {
        try tmp.dir.createDirPath(t.io, dir);
        try tmp.dir.writeFile(t.io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}/a", .{dir}), .data = "one" });
    }
    var before: ?Digest = null;
    for ([_]struct { again: bool = false, reads: usize }{
        .{ .reads = 3 }, .{ .reads = 0 }, .{ .again = true, .reads = 2 },
        .{ .reads = 0 },
    }) |case| {
        if (case.again) {
            try tmp.dir.deleteTree(t.io, "src/one-1.0.0");
            try tmp.dir.createDirPath(t.io, "src/one-1.0.0");
            try tmp.dir.writeFile(t.io, .{ .sub_path = "src/one-1.0.0/a", .data = "two" });
        }
        var known: Known = try .open(a, t.io, store);
        known.step = 0;
        known.published = src;
        const digest = try known.tree(a, one);
        try t.expectEqual(try cache.snapshot(a, t.io, one, .package, null), digest);
        try t.expectEqual(case.again or before == null, before == null or !mem.eql(u8, &before.?, &digest));
        before = digest;
        try t.expectEqual(try cache.snapshot(a, t.io, own, .package, null), try known.tree(a, own));
        try t.expectEqual(case.reads, known.read);
        try known.keep();
    }
    // The next edit of a file of our own is seen.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "own/a", .data = "two" });
    var known: Known = try .open(a, t.io, store);
    known.published = src;
    try t.expectEqual(try cache.snapshot(a, t.io, own, .package, null), try known.tree(a, own));
}
