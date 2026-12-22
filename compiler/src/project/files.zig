//! The only way from a source path to its bytes: a file outside the given directories is refused.
const std = @import("std");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const path = std.fs.path;
const now = @import("../accel/platform.zig").now;
const Meter = @import("../fast/meter.zig").Meter;
const Front = @import("../rust/front.zig");
const WorkPool = @import("../fast/work_pool.zig").WorkPool;

pub const Reader = struct {
    io: Io,
    /// Directories that sources may lie in. Files that build scripts generated have one too.
    roots: []const S,
    seen: ?*Seen = null,
    witness: ?*Witness = null,

    /// The files below `dir` that a build read.
    pub const Seen = struct { a: A, dir: S, lock: Io.Mutex = .init, files: std.StringArrayHashMapUnmanaged(void) = .empty };

    pub fn contains(self: Reader, file: []const u8) bool {
        for (self.roots) |dir| {
            if (@import("../rust/paths.zig").below(dir, file) != null) return true;
        }
        return false;
    }

    /// Whether the path says that it is below a root.
    fn named(self: Reader, a: A, file: []const u8) !void {
        if (std.mem.indexOfScalar(u8, file, 0) != null or !path.isAbsolute(file)) return error.InvalidPath;
        const clean = try path.resolveAlloc(a, &.{file});
        defer a.free(clean);
        if (!self.contains(clean)) return error.OutsideSourceRoot;
    }

    pub fn canonical(self: Reader, a: A, file: []const u8) ![]const u8 {
        try self.named(a, file);
        const real = try Io.Dir.cwd().realPathFileAlloc(self.io, file, a);
        if (!self.contains(real)) return error.OutsideSourceRoot;
        return real;
    }

    pub fn read(a: A, file: []const u8) anyerror![]const u8 {
        const self = current orelse return error.NoSourceRoot;
        return self.bytes(a, file) catch |err| {
            if (self.witness) |w| w.refused(file, err);
            return err;
        };
    }

    fn bytes(self: Reader, a: A, file: []const u8) ![]const u8 {
        try self.named(a, file);
        const cwd = Io.Dir.cwd();
        // Opening something else can wait for ever.
        const kind = (try cwd.statFile(self.io, file, .{})).kind;
        if (kind != .file) {
            _ = try self.canonical(a, file);
            return error.NotRegularFile;
        }
        const it = try cwd.openFile(self.io, file, .{});
        defer it.close(self.io);
        const stat = try it.stat(self.io);
        if (stat.kind != .file) return error.NotRegularFile;
        // The system knows where an open file lies, which is far cheaper than following its path. A file with several
        // names can have one of the others there.
        var buf: [Io.Dir.max_path_bytes]u8 = undefined;
        if (self.seen != null or !self.contains(buf[0..try it.realPath(self.io, &buf)])) {
            const real = try self.canonical(a, file);
            if (self.seen) |seen| if (@import("../rust/paths.zig").below(seen.dir, real) != null) {
                try seen.lock.lock(self.io);
                defer seen.lock.unlock(self.io);
                if (!seen.files.contains(real)) try seen.files.put(seen.a, try seen.a.dupe(u8, real), {});
            };
        }
        // Before the bytes, so that what changes meanwhile differs from what is noted.
        if (self.witness) |w| try w.found(file, .of(stat));
        if (stat.size > 64 << 20) return error.StreamTooLong;
        const out = try a.alloc(u8, @intCast(stat.size));
        errdefer a.free(out);
        if (try it.readPositionalAll(self.io, out, 0) != out.len) return error.SourceChanged;
        return out;
    }
};

/// Reads a source once more, to show a part of it. Its crate was built from a file that `Reader.read` had allowed.
pub fn again(a: A, file: S) anyerror!S {
    const self: Reader = .{ .io = Io.Threaded.global_single_threaded.io(), .roots = &.{path.dirname(file) orelse return error.InvalidPath} };
    return self.bytes(a, file);
}

/// Every file that a build read or looked for, as it was then. While `holds` says yes, reading again gives the same.
pub const Witness = struct {
    a: A,
    io: Io,
    lock: Io.Mutex = .init,
    /// By the path that was asked for. Null where nothing was.
    files: std.StringArrayHashMapUnmanaged(?Identity) = .empty,
    /// Something was refused for a reason that a later look cannot confirm.
    unsure: bool = false,

    /// A file cannot change and keep its `ctime`.
    pub const Identity = extern struct {
        size: u64,
        inode: u64,
        mtime: [2]u64,
        ctime: [2]u64,

        fn of(stat: Io.File.Stat) Identity {
            return .{ .size = stat.size, .inode = @intCast(stat.inode), .mtime = @bitCast(@as(i128, stat.mtime.nanoseconds)), .ctime = @bitCast(@as(i128, stat.ctime.nanoseconds)) };
        }
    };

    fn put(w: *Witness, file: S, is: ?Identity) !void {
        try w.lock.lock(w.io);
        defer w.lock.unlock(w.io);
        const slot = try w.files.getOrPut(w.a, file);
        if (!slot.found_existing) {
            slot.key_ptr.* = try w.a.dupe(u8, file);
            slot.value_ptr.* = is;
        } else if (!std.meta.eql(slot.value_ptr.*, is)) w.unsure = true;
    }

    fn found(w: *Witness, file: S, is: Identity) !void {
        return w.put(file, is);
    }

    fn refused(w: *Witness, file: S, err: anyerror) void {
        if (missing(err)) w.put(file, null) catch {
            w.unsure = true;
        } else w.unsure = true;
    }

    fn missing(err: anyerror) bool {
        return err == error.FileNotFound or err == error.NotDir;
    }

    fn look(io: Io, file: S) !?Identity {
        return .of(Io.Dir.cwd().statFile(io, file, .{}) catch |err| return if (missing(err)) null else err);
    }

    /// For a file that something else is going to read.
    pub fn note(w: *Witness, file: S) !void {
        return w.put(file, try look(w.io, file));
    }

    pub fn holds(io: Io, file: S, is: ?Identity) bool {
        return std.meta.eql(look(io, file) catch return false, is);
    }
};

// The file callback has no context parameter. One synchronous build owns
// the callback on a worker, and no result retains it.
threadlocal var current: ?Reader = null;

/// Readies a thread of `Plan.all`.
const Entry = struct {
    reader: Reader,
    pub fn enter(e: Entry) void {
        current = e.reader;
    }
    pub fn leave(_: Entry) void {
        current = null;
    }
};

/// Sets the root for `Reader.read` on this thread and returns the previous one.
pub fn enter(reader: ?Reader) ?Reader {
    defer current = reader;
    return current;
}

/// Builds every crate that the plan needs, in the plan's order when there is no pool.
/// Returns the instructions that took; with a pool, also whatever else the process did meanwhile.
pub fn build(plan: *Front.Plan, front: anytype, reader: Reader, pool: ?*WorkPool) !u64 {
    const total = Meter.start(if (pool == null) .thread else .process);
    const previous = enter(reader);
    defer current = previous;
    if (pool) |p| {
        try plan.all(front, p, Reader.read, Entry{ .reader = reader });
        // This thread took part too, and left with no reader.
        current = reader;
    }
    while (true) {
        const start = now();
        const meter = Meter.start(.thread);
        _ = try plan.next(front, Reader.read) orelse return total.spent();
        const ns = &plan.ns[plan.cursor - 1];
        if (ns.* != 0) continue;
        ns.* = @max(1, now() - start);
        plan.instructions[plan.cursor - 1] = meter.spent();
    }
}

pub fn hasFile(io: Io, file: []const u8) !bool {
    const stat = Io.Dir.cwd().statFile(io, file, .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return stat.kind == .file;
}

/// Published sources, their index and the outputs of their build scripts.
pub fn corpus(a: A) !S {
    const home = std.mem.span(@import("../fast/os_fast.zig").getenv("HOME") orelse return error.MissingHome);
    return path.join(a, &.{ home, ".blaze", "corpus" });
}

test "rust.names reads only below the given roots" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "inside");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "inside/lib.rs", .data = "mod a;" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "outside", .data = "" });
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const base = try tmp.dir.realPathFileAlloc(t.io, "inside", a);
    current = .{ .io = t.io, .roots = &.{base} };
    defer current = null;
    try t.expectEqualStrings("mod a;", try Reader.read(a, try path.join(a, &.{ base, "lib.rs" })));
    try t.expectError(error.OutsideSourceRoot, Reader.read(a, try path.join(a, &.{ base, "..", "outside" })));
    try t.expectError(error.FileNotFound, Reader.read(a, try path.join(a, &.{ base, "missing.rs" })));
}
