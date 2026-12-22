//! The names of the library: its crates as the sources give them, before anybody asks about an item. Most edits of the
//! compiler change nothing here, so they have an image of their own, on which the answers lie; see library_image.zig.
const std = @import("std");
const dense = @import("../store/dense.zig");
const builtin = @import("builtin");
const heap_image = @import("../store/heap_image.zig");
const front = @import("../rust/front.zig");
const names = @import("../rust/names/crate.zig");
const graph = @import("../rust/package/mod.zig");
const files = @import("files.zig");
const Replay = @import("replay.zig").Replay;
const Uses = @import("replay.zig").Uses;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const now = @import("../accel/platform.zig").now;
const Meter = @import("../fast/meter.zig").Meter;
const sources = @import("sources");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

/// Bytes for the images of one kind. Each compiler and target has its own, and every checkout on the machine that is
/// at work has another compiler: with room for two images, ten checkouts remove each other's all day.
pub const room = 6 << 30;

pub const Root = struct {
    symbols: *names.Symbols,
    uses: Uses = .{},
    // The last one is copied first: the others point to parts of crates.
    crates: []const *const names.Crate,
};
/// What a value of the library can hold: every error that its makers name, and those of the standard library's numbers
/// and memory.
pub const usual_errors = A.Error || std.fmt.ParseIntError || error{ Overflow, Underflow, DivisionByZero, NegativeDenominator, UnexpectedRemainder };
pub const Image = heap_image.Image(Root, sources.names_errors || usual_errors, 0);

/// What the library in `dir` is built from. Its missing script outputs are reported, not refused.
pub fn plan(a: A, io: std.Io, dir: S, o: graph.Options) !front.Plan {
    const previous = files.enter(.{ .io = io, .roots = &.{dir} });
    defer _ = files.enter(previous);
    var p = try front.Names.sysroot(a, io, dir, o, files.Reader.read);
    p.scoring = true;
    return p;
}

/// The crates in memory.
pub const Read = struct {
    front: front.Names,
    plan: ?front.Plan,
    /// The outputs of scripts that it was read with.
    uses: Uses = .{},
    graph_ns: u64 = 0,
    graph_instructions: u64 = 0,
    /// Of all crates together.
    instructions: u64 = 0,
};

/// Every crate of the library in `dir` with its names. `home` holds outputs of its build scripts.
pub fn read(a: A, backing: A, io: Io, dir: S, o: graph.Options, home: ?S, pool: ?*WorkPool) !Read {
    const start = now();
    const meter = Meter.start(.thread);
    var units = try plan(a, io, dir, o);
    var roots: []const S = &.{dir};
    var uses: Uses = .{};
    var replay = if (home) |h| try Replay.open(a, io, h, null) else null;
    defer if (replay) |*r| r.close();
    if (replay) |*r| {
        uses = try r.outputs(a, &units);
        roots = try a.dupe(S, &.{ dir, r.store.home });
    }
    const planned = now() - start;
    const instructions = meter.spent();
    var out = try build(a, backing, io, units, roots, pool);
    out.uses = uses;
    out.graph_ns = planned;
    out.graph_instructions = instructions;
    return out;
}

/// The library that `units` describes. The outputs of its scripts are below `roots`, as its sources are.
pub fn build(a: A, backing: A, io: Io, given: front.Plan, roots: []const S, pool: ?*WorkPool) !Read {
    var units = given;
    var made = try front.Names.init(a, &.{});
    made.lane = .init(backing);
    errdefer made.lane.deinit();
    const spent = try files.build(&units, &made, .{ .io = io, .roots = roots }, pool);
    return .{ .front = made, .plan = units, .instructions = spent };
}

/// Where an image lies.
pub const Place = struct {
    io: Io,
    home: S,
    key: heap_image.Key,
    kind: enum { names, library, dependencies } = .names,

    /// `scripts` names what makes the outputs of the library's scripts; which there are is in `Root.uses`. Taken
    /// before the library is read, so what changes meanwhile has another key at the next build.
    pub fn of(a: A, io: Io, home: S, dir: S, o: graph.Options, scripts: S) !Place {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("library names 2");
        // Not the program: another one with the same sources writes the same image.
        h.update(&sources.names);
        text(&h, heap_image.layout_rules);
        for ([_]S{ dir, scripts }) |s| text(&h, s);
        // Whoever adds an option need not know of this key.
        inline for (@typeInfo(graph.Options).@"struct".field_names) |field| {
            const value = @field(o, field);
            switch (@TypeOf(value)) {
                S => text(&h, value),
                bool => h.update(&.{@intFromBool(value)}),
                @TypeOf(o.profile) => text(&h, @tagName(value)),
                []const S => {
                    h.update(dense.one(&@as(u64, value.len)));
                    for (value) |s| text(&h, s);
                },
                else => |T| @compileError("the key of the names cannot hold " ++ @typeName(T)),
            }
        }
        h.update(dense.one(&(try unpacked(io, dir) orelse try tree(a, io, dir))));
        var key: heap_image.Key = undefined;
        h.final(&key);
        return .{ .io = io, .home = home, .key = key };
    }

    fn text(h: *std.crypto.hash.Blake3, s: S) void {
        h.update(dense.one(&@as(u64, s.len)));
        h.update(s);
    }

    pub const Name = struct { bytes: [80]u8 = undefined };
    pub fn name(p: Place, buf: *Name) S {
        return std.fmt.bufPrint(&buf.bytes, "{x}.{t}", .{ p.key, p.kind }) catch unreachable;
    }

    pub fn open(p: Place) !Io.Dir {
        const parent = try Io.Dir.openDirAbsolute(p.io, p.home, .{});
        defer parent.close(p.io);
        return parent.createDirPathOpen(p.io, ".blaze/store/library", .{ .open_options = .{ .iterate = true } });
    }

    /// `a` serves all that the library learns from now on.
    pub fn load(p: Place, a: A) !?Image {
        const dir = try p.open();
        defer dir.close(p.io);
        var buf: Name = .{};
        return Image.open(p.io, dir, p.name(&buf), p.key, a);
    }

    /// `strange` gets the error that a value holds and no source names.
    pub fn save(p: Place, strange: *?anyerror, backing: A, r: *const Read) !void {
        // `load` refuses there too, so that nothing below is part of that compiler.
        if (builtin.os.tag == .windows) return error.GapImageMapping;
        const dir = try p.open();
        defer dir.close(p.io);
        var buf: Name = .{};
        const root: Root = .{ .symbols = r.front.symbols, .uses = r.uses, .crates = r.front.crates.items };
        _ = try Image.save({}, strange, &.{}, backing, p.io, dir, p.name(&buf), p.key, &root, if (builtin.is_test) 0 else 192 << 20);
        try trim(backing, p.io, dir, ".names", room);
    }
};

/// A library that lies below a directory with the digest of its files as its name was unpacked there, and nothing edits
/// it. Then the directory stands for its files: looking at all of them costs a third of a check. Null for any other.
fn unpacked(io: Io, dir: S) !?u128 {
    const digest = std.fs.path.basename(std.fs.path.dirname(dir) orelse return null);
    if (digest.len != 64) return null;
    for (digest) |c| if (!std.ascii.isDigit(c) and (c < 'a' or c > 'f')) return null;
    const stat = try Io.Dir.cwd().statFile(io, dir, .{ .follow_symlinks = false });
    if (stat.kind == .sym_link) return error.LibraryHasLink;
    var h = std.crypto.hash.Blake3.init(.{});
    h.update("unpacked");
    // Another one that is unpacked in its place.
    for ([_]i128{ stat.inode, stat.mtime.nanoseconds, stat.ctime.nanoseconds }) |n| h.update(dense.one(&n));
    var out: [16]u8 = undefined;
    h.final(&out);
    return @bitCast(out);
}

/// Every name, size and time below `dir`. A file cannot change and keep its `ctime`.
fn tree(a: A, io: Io, dir: S) !u128 {
    const root = try Io.Dir.openDirAbsolute(io, dir, .{ .iterate = true });
    defer root.close(io);
    var walk = try root.walk(a);
    defer walk.deinit();
    // The order of a directory is the system's.
    var sum: u128 = 0;
    while (try walk.next(io)) |entry| {
        if (entry.kind == .directory) continue;
        const stat = try entry.dir.statFile(io, entry.basename, .{ .follow_symlinks = false });
        if (stat.kind == .sym_link) return error.LibraryHasLink;
        var h = std.crypto.hash.Blake3.init(.{});
        h.update(entry.path);
        for ([_]i128{ stat.size, stat.inode, stat.mtime.nanoseconds, stat.ctime.nanoseconds }) |n| h.update(dense.one(&n));
        var out: [16]u8 = undefined;
        h.final(&out);
        sum +%= @bitCast(out);
    }
    return sum;
}

/// The name that `Io.File.Atomic` gives a file until it is whole. A build that is killed leaves it.
pub fn temporary(name: S) bool {
    if (name.len != 16) return false;
    for (name) |c| if (!std.ascii.isDigit(c) and (c < 'a' or c > 'f')) return false;
    return true;
}

/// Keeps the newest images of one kind that fit in `bytes`, and at least one, and removes the files that killed builds
/// left.
pub fn trim(backing: A, io: Io, dir: Io.Dir, kind: S, bytes: u64) !void {
    var arena = std.heap.ArenaAllocator.init(backing);
    defer arena.deinit();
    const a = arena.allocator();
    const Old = struct {
        name: S,
        size: u64,
        time: i96,
        fn newer(_: void, x: @This(), y: @This()) bool {
            return x.time > y.time;
        }
    };
    const today = Io.Clock.real.now(io).nanoseconds;
    var found: std.ArrayList(Old) = .empty;
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        const left = temporary(entry.name);
        if (!left and !std.mem.endsWith(u8, entry.name, kind)) continue;
        // Another build can remove it first.
        const stat = dir.statFile(io, entry.name, .{}) catch |err| if (err == error.FileNotFound) continue else return err;
        const time = stat.mtime.nanoseconds;
        if (!left) {
            try found.append(a, .{ .name = try a.dupe(u8, entry.name), .size = stat.size, .time = time });
        } else if (today - time > std.time.ns_per_hour) {
            // A younger one can belong to a build that still writes it.
            dir.deleteFile(io, entry.name) catch |err| if (err != error.FileNotFound) return err;
        }
    }
    std.mem.sort(Old, found.items, {}, Old.newer);
    var used: u64 = 0;
    for (found.items, 0..) |x, i| {
        used +|= x.size;
        if (i == 0 or used <= bytes) continue;
        for ([_]S{ x.name, try std.fmt.allocPrint(a, "{s}.seal", .{x.name}) }) |old| dir.deleteFile(io, old) catch |err| if (err != error.FileNotFound) return err;
    }
}

test "rust.mono the key of the library's names holds every input" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]S{ "one", "two" }) |dir| {
        try tmp.dir.createDirPath(t.io, dir);
        try tmp.dir.writeFile(t.io, .{ .sub_path = try std.fs.path.join(a, &.{ dir, "lib.rs" }), .data = "fn old() {}" });
    }
    const one = try tmp.dir.realPathFileAlloc(t.io, "one", a);
    var seen: std.array_hash_map.Auto(heap_image.Key, void) = .empty;
    const key = struct {
        fn key(mem: A, dir: S, o: graph.Options, scripts: S) !heap_image.Key {
            return (try Place.of(mem, std.testing.io, "/", dir, o, scripts)).key;
        }
    }.key;
    try seen.put(a, try key(a, one, .{}, ""), {});
    try t.expect(seen.contains(try key(a, one, .{}, "")));
    try seen.putNoClobber(a, try key(a, one, .{}, "other"), {});
    try seen.putNoClobber(a, try key(a, try tmp.dir.realPathFileAlloc(t.io, "two", a), .{}, ""), {});
    inline for (@typeInfo(graph.Options).@"struct".field_names) |field| {
        var o: graph.Options = .{};
        const value = &@field(o, field);
        value.* = switch (@TypeOf(value.*)) {
            S => "other",
            bool => !value.*,
            @TypeOf(o.profile) => .release,
            else => &.{"other"},
        };
        try seen.putNoClobber(a, try key(a, one, o, ""), {});
    }
    // A name of the same length, in a file that gets its old time back.
    const time = (try tmp.dir.statFile(t.io, "one/lib.rs", .{})).mtime;
    try tmp.dir.writeFile(t.io, .{ .sub_path = "one/lib.rs", .data = "fn new() {}" });
    try tmp.dir.setTimestamps(t.io, "one/lib.rs", .{ .modify_timestamp = .{ .new = time } });
    try seen.putNoClobber(a, try key(a, one, .{}, ""), {});
    try tmp.dir.writeFile(t.io, .{ .sub_path = "one/more.rs", .data = "" });
    try seen.putNoClobber(a, try key(a, one, .{}, ""), {});
    // An unpacked one is another when its digest is, or when it is unpacked again.
    for ("aba") |c| {
        const digest: [64]u8 = @splat(c);
        const dir = try std.fs.path.join(a, &.{ &digest, "library" });
        try tmp.dir.deleteTree(t.io, &digest);
        try tmp.dir.createDirPath(t.io, dir);
        const path = try tmp.dir.realPathFileAlloc(t.io, dir, a);
        try seen.putNoClobber(a, try key(a, path, .{}, ""), {});
        try t.expect(seen.contains(try key(a, path, .{}, "")));
    }
}

test "rust.mono old images of the library are removed" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    for (0..7) |i| {
        var name: [16]u8 = undefined;
        const file = try std.fmt.bufPrint(&name, "{d}.library", .{i});
        try tmp.dir.writeFile(t.io, .{ .sub_path = file, .data = "1234" });
        try tmp.dir.setTimestamps(t.io, file, .{ .modify_timestamp = .{ .new = .{ .nanoseconds = @as(i96, @intCast((i * 5) % 7)) * std.time.ns_per_s } } });
    }
    const today = Io.Clock.real.now(t.io).nanoseconds;
    const rest = [_]struct { S, i96, bool }{
        .{ "0123456789abcdef", 61, false }, .{ "0123456789abcde0", 59, true },
        .{ "0123456789abcdeg", 61, true },  .{ "0123456789ABCDEF.old", 61, true },
        .{ "other.names", 61, true },
    };
    for (rest) |x| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = x[0], .data = "" });
        try tmp.dir.setTimestamps(t.io, x[0], .{ .modify_timestamp = .{ .new = .{ .nanoseconds = today - x[1] * std.time.ns_per_min } } });
    }
    try trim(t.allocator, t.io, tmp.dir, ".library", 11);
    for (rest) |x| if (x[2]) try tmp.dir.access(t.io, x[0], .{}) else try t.expectError(error.FileNotFound, tmp.dir.access(t.io, x[0], .{}));
    // The times of the images are 0 5 3 1 6 4 2.
    for (0..7) |i| {
        var name: [16]u8 = undefined;
        const file = try std.fmt.bufPrint(&name, "{d}.library", .{i});
        if (i == 1 or i == 4) try tmp.dir.access(t.io, file, .{}) else try t.expectError(error.FileNotFound, tmp.dir.access(t.io, file, .{}));
    }
    // The newest is there even when it alone is too large.
    try trim(t.allocator, t.io, tmp.dir, ".library", 1);
    try tmp.dir.access(t.io, "4.library", .{});
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "1.library", .{}));
}
