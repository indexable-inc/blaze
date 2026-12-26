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
const image_room = @import("image_room.zig");
const Replay = @import("replay.zig").Replay;
const Uses = @import("replay.zig").Uses;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const now = @import("../accel/platform.zig").now;
const Meter = @import("../fast/meter.zig").Meter;
const sources = @import("sources");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const crypto = std.crypto;
const fs = std.fs;

pub const Root = struct {
    symbols: *names.Symbols,
    uses: Uses = .{},
    // The last one is copied first: the others point to parts of crates.
    crates: []const *const names.Crate,
};
/// What a value of the library can hold: every error that its makers name, and those of the standard library's numbers
/// and memory.
pub const usual_errors = A.Error ||
    std.fmt.ParseIntError ||
    error{ Overflow, Underflow, DivisionByZero, NegativeDenominator, UnexpectedRemainder };
pub const Image = heap_image.Image(Root, sources.names_errors || usual_errors, 0);

/// What the library in `dir` is built from. Its missing script outputs are reported, not refused.
pub fn plan(a: A, io: Io, dir: S, o: graph.Options) !front.Plan {
    const previous = files.enter(.{ .io = io, .roots = &.{dir} });
    defer _ = files.enter(previous);
    try present(io, dir);
    var p = try front.Names.sysroot(a, io, dir, o, files.Reader.read);
    p.scoring = true;
    return p;
}

fn present(io: Io, dir: S) !void {
    Io.Dir.cwd().access(io, dir, .{}) catch |err|
        return if (err == error.FileNotFound) error.MissingLibrarySource else err;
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
    return fromReader(a, backing, given, .{ .io = io, .roots = roots }, pool);
}

pub fn fromReader(a: A, backing: A, given: front.Plan, reader: files.Reader, pool: ?*WorkPool) !Read {
    var units = given;
    var made = try front.Names.init(a, &.{});
    made.lane = .init(backing);
    errdefer made.lane.deinit();
    const spent = try files.build(&units, &made, reader, pool);
    return .{ .front = made, .plan = units, .instructions = spent };
}

/// Where an image lies.
pub const Place = struct {
    io: Io,
    home: S,
    key: heap_image.Key,
    /// Who takes the room, `image_room.builder`.
    owner: u64,
    kind: union(enum) { names, library, below, dependencies, program: u16 } = .names,

    /// `scripts` names what makes the outputs of the library's scripts; which there are is in `Root.uses`. Taken
    /// before the library is read, so what changes meanwhile has another key at the next build.
    pub fn of(a: A, io: Io, home: S, dir: S, given: graph.Options, scripts: S) !Place {
        const o = given.library();
        try present(io, dir);
        var h = crypto.hash.Blake3.init(.{});
        h.update("library names 2");
        // Not the program: another one with the same sources writes the same image.
        h.update(&sources.names);
        text(&h, heap_image.layout_rules);
        h.update(dense.one(&@as(u64, @import("../fast/shape.zig").all(&.{Root}))));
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
        return .{ .io = io, .home = home, .key = key, .owner = try image_room.builder(a, io) };
    }

    fn text(h: *crypto.hash.Blake3, s: S) void {
        h.update(dense.one(&@as(u64, s.len)));
        h.update(s);
    }

    pub const Name = struct { bytes: [80]u8 = undefined };

    pub fn name(p: Place, buf: *Name) S {
        // Only the latest plan in a check slot has a record to compare against. Keep the full key in the header.
        var key = p.key;
        if (p.kind == .program) {
            var h = crypto.hash.Blake3.init(.{});
            h.update(&sources.library);
            h.update(dense.one(&p.kind.program));
            h.final(&key);
        }
        return std.fmt.bufPrint(&buf.bytes, "{x}.{t}", .{ key, p.kind }) catch unreachable;
    }

    pub fn open(p: Place) !Io.Dir {
        const parent = try Io.Dir.openDirAbsolute(p.io, p.home, .{});
        defer parent.close(p.io);
        return parent.createDirPathOpen(p.io, image_room.place, .{ .open_options = .{ .iterate = true } });
    }

    /// The image of type `T` that lies here.
    pub fn map(p: Place, comptime T: type, a: A) !?T {
        const dir = try p.open();
        defer dir.close(p.io);
        var buf: Name = .{};
        const image = try T.open(p.io, dir, p.name(&buf), p.key, a) orelse return null;
        errdefer image.close();
        try image_room.use(p.io, dir, p.name(&buf), p.owner);
        return image;
    }

    /// Writes `root` here and returns the size. `below` are the images that it points into, and `strange` gets the
    /// error that a value holds and no source names.
    pub fn save(
        p: Place,
        comptime T: type,
        above: anytype,
        strange: *?anyerror,
        below: []const []const u8,
        backing: A,
        root: *const Root_(T),
        expected: usize,
    ) !usize {
        // `map` refuses there too, so that nothing below is part of that compiler.
        if (builtin.os.tag == .windows) return error.GapImageMapping;
        const dir = try p.open();
        defer dir.close(p.io);
        var buf: Name = .{};
        const size = try T.save(above, strange, below, backing, p.io, dir, p.name(&buf), p.key, root, expected);
        try image_room.trim(backing, p.io, dir, p.name(&buf), p.owner);
        return size;
    }

    fn Root_(comptime T: type) type {
        return @typeInfo(@FieldType(T, "root")).pointer.child;
    }

    /// Writes names that were just read, and maps them. The memory that they were read into can go then. `a` serves all
    /// that they learn from now on.
    pub fn swap(
        p: Place,
        comptime T: type,
        strange: *?anyerror,
        below: []const []const u8,
        a: A,
        backing: A,
        root: *const Root_(T),
        expected: usize,
    ) !T {
        _ = try p.save(T, {}, strange, below, backing, root, expected);
        return try p.map(T, a) orelse error.FileNotFound;
    }
};

/// A library that lies below a directory with the digest of its files as its name was unpacked there, and nothing edits
/// it. Then the directory stands for its files: looking at all of them costs a third of a check. Null for any other.
fn unpacked(io: Io, dir: S) !?u128 {
    const digest = fs.path.basename(fs.path.dirname(dir) orelse return null);
    if (digest.len != 64) return null;
    for (digest) |c| if (!std.ascii.isDigit(c) and (c < 'a' or c > 'f')) return null;
    const stat = try Io.Dir.cwd().statFile(io, dir, .{ .follow_symlinks = false });
    if (stat.kind == .sym_link) return error.LibraryHasLink;
    var h = crypto.hash.Blake3.init(.{});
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
        var h = crypto.hash.Blake3.init(.{});
        h.update(entry.path);
        for ([_]i128{ stat.size, stat.inode, stat.mtime.nanoseconds, stat.ctime.nanoseconds }) |n| {
            h.update(dense.one(&n));
        }
        var out: [16]u8 = undefined;
        h.final(&out);
        sum +%= @bitCast(out);
    }
    return sum;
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
        try tmp.dir.writeFile(t.io, .{ .sub_path = try fs.path.join(a, &.{ dir, "lib.rs" }), .data = "fn old() {}" });
    }
    const one = try tmp.dir.realPathFileAlloc(t.io, "one", a);
    try t.expectError(error.MissingLibrarySource, plan(a, t.io, try fs.path.join(a, &.{ one, "absent" }), .own));
    try t.expectError(
        error.MissingLibrarySource,
        Place.of(a, t.io, "/", try fs.path.join(a, &.{ one, "absent" }), .own, ""),
    );
    var seen: std.array_hash_map.Auto(heap_image.Key, void) = .empty;
    const key = struct {
        fn key(mem: A, dir: S, o: graph.Options, scripts: S) !heap_image.Key {
            return (try Place.of(mem, std.testing.io, "/", dir, o, scripts)).key;
        }
    }.key;
    try seen.put(a, try key(a, one, .own, ""), {});
    try t.expect(seen.contains(try key(a, one, .own, "")));
    try seen.putNoClobber(a, try key(a, one, .own, "other"), {});
    try seen.putNoClobber(a, try key(a, try tmp.dir.realPathFileAlloc(t.io, "two", a), .own, ""), {});
    inline for (@typeInfo(graph.Options).@"struct".field_names) |field| {
        var o: graph.Options = .own;
        const value = &@field(o, field);
        value.* = switch (@TypeOf(value.*)) {
            S => "other",
            bool => !value.*,
            @TypeOf(o.profile) => .release,
            else => &.{"other"},
        };
        // The package's test targets and features do not change the standard library.
        if (comptime std.mem.endsWith(u8, field, "features") or std.mem.eql(u8, field, "testing")) {
            try t.expectEqual(seen.keys()[0], try key(a, one, o, ""));
        } else {
            try seen.putNoClobber(a, try key(a, one, o, ""), {});
        }
    }
    // A name of the same length, in a file that gets its old time back.
    const time = (try tmp.dir.statFile(t.io, "one/lib.rs", .{})).mtime;
    try tmp.dir.writeFile(t.io, .{ .sub_path = "one/lib.rs", .data = "fn new() {}" });
    try tmp.dir.setTimestamps(t.io, "one/lib.rs", .{ .modify_timestamp = .{ .new = time } });
    try seen.putNoClobber(a, try key(a, one, .own, ""), {});
    try tmp.dir.writeFile(t.io, .{ .sub_path = "one/more.rs", .data = "" });
    try seen.putNoClobber(a, try key(a, one, .own, ""), {});
    // An unpacked one is another when its digest is, or when it is unpacked again.
    for ("aba") |c| {
        const digest: [64]u8 = @splat(c);
        const dir = try fs.path.join(a, &.{ &digest, "library" });
        try tmp.dir.deleteTree(t.io, &digest);
        try tmp.dir.createDirPath(t.io, dir);
        const path = try tmp.dir.realPathFileAlloc(t.io, dir, a);
        try seen.putNoClobber(a, try key(a, path, .own, ""), {});
        try t.expect(seen.contains(try key(a, path, .own, "")));
    }
}
