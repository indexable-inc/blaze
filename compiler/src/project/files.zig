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
const Team = @import("../fast/team.zig").Team;
const os_fast = @import("../fast/os_fast.zig");
const below = @import("../rust/paths.zig").below;

pub const Reach = @import("../rust/package/reach.zig").Reach;
const StringArrayHashMapUnmanaged = std.StringArrayHashMapUnmanaged;
const heap = std.heap;
const mem = std.mem;

/// What the sources of each unit may name.
pub fn reaches(a: A, io: Io, units: []const @import("../rust/package/units.zig").Unit) ![]const Reach {
    const out = try a.alloc(Reach, units.len);
    for (units, out, 0..) |u, *to, i| {
        if (i != 0 and mem.eql(u8, units[i - 1].package.dir, u.package.dir)) {
            to.* = out[i - 1];
            continue;
        }
        to.* = .{
            .dirs = try a.dupe(S, &.{try Io.Dir.cwd().realPathFileAlloc(io, u.package.dir, a)}),
            .workspace = u.package.workspace,
        };
    }
    return out;
}

pub const Reader = struct {
    io: Io,
    /// Directories that any source may lie in, such as those with what build scripts generated.
    roots: []const S,
    /// By unit of the plan. `build` gives each crate a reader with its own `reach`.
    units: []const Reach = &.{},
    reach: Reach = .{},
    transform: ?*const fn (A, S, S) anyerror!S = null,
    seen: ?*Seen = null,
    witness: ?*Witness = null,

    /// The files below `dir` that a build read.
    pub const Seen = struct { a: A, dir: S, lock: Io.Mutex = .init, files: StringArrayHashMapUnmanaged(void) = .empty };

    pub fn contains(self: Reader, file: []const u8) bool {
        return if (self.around(file)) |_| true else |_| false;
    }

    /// The directory that lets this reader have `file`.
    fn around(self: Reader, file: []const u8) !S {
        for (self.roots) |dir| if (below(dir, file) != null) return dir;
        return self.reach.check(file);
    }

    pub fn of(self: Reader, unit: usize) Reader {
        var out = self;
        if (unit < self.units.len) out.reach = self.units[unit];
        return out;
    }

    /// Whether the path as it is written may be read.
    fn named(self: Reader, a: A, file: []const u8) !void {
        if (mem.indexOfScalar(u8, file, 0) != null or !path.isAbsolute(file)) return error.InvalidPath;
        const clean = try path.resolveAlloc(a, &.{file});
        defer a.free(clean);
        _ = try self.around(clean);
    }

    pub fn canonical(self: Reader, a: A, file: []const u8) ![]const u8 {
        try self.named(a, file);
        const real = try Io.Dir.cwd().realPathFileAlloc(self.io, file, a);
        errdefer a.free(real);
        _ = try self.around(real);
        return real;
    }

    /// Opens a file by its canonical path and follows no link, so that it lies there whatever changes meanwhile.
    fn plain(self: Reader, real: S) !Io.File {
        const root = try self.around(real);
        var dir = try Io.Dir.cwd().openDir(self.io, root, .{ .follow_symlinks = false });
        defer dir.close(self.io);
        var parts = mem.tokenizeScalar(u8, real[root.len..], path.sep);
        while (parts.next()) |name| {
            if (parts.peek() == null) {
                return dir.openFile(self.io, name, .{ .follow_symlinks = false }) catch |err| moved(err);
            }
            const next = dir.openDir(self.io, name, .{ .follow_symlinks = false }) catch |err| return moved(err);
            dir.close(self.io);
            dir = next;
        }
        return error.NotRegularFile;
    }

    fn moved(err: anyerror) anyerror {
        return if (err == error.SymLinkLoop or err == error.NotDir or err == error.FileNotFound)
            error.SourceChanged
        else
            err;
    }

    /// Reads a file of a crate that is not known: the path and the place have to be in the reach of one package.
    pub fn ofAny(self: Reader, a: A, file: S) ![]const u8 {
        if (self.units.len == 0) return self.bytes(a, file);
        var last: anyerror = error.OutsideSourceRoot;
        for (self.units, 0..) |r, i| {
            if (i != 0 and r.dirs.ptr == self.units[i - 1].dirs.ptr) continue;
            return self.of(i).bytes(a, file) catch |err| {
                if (@import("../rust/package/reach.zig").why(err) == null) return err;
                last = err;
                continue;
            };
        }
        return last;
    }

    pub fn read(a: A, file: []const u8) anyerror![]const u8 {
        const self = current orelse return error.NoSourceRoot;
        const source = self.bytes(a, file) catch |err| {
            if (self.witness) |w| w.refused(file, err);
            return err;
        };
        return if (self.transform) |apply| apply(a, file, source) else source;
    }

    pub fn bytes(self: Reader, a: A, file: []const u8) ![]const u8 {
        const timer = @import("../accel/platform.zig").Timer.start();
        defer timer.report("read");
        try self.named(a, file);
        const cwd = Io.Dir.cwd();
        // Opening something else can wait for ever.
        const kind = (try cwd.statFile(self.io, file, .{})).kind;
        if (kind != .file) {
            _ = try self.canonical(a, file);
            return error.NotRegularFile;
        }
        var it = try cwd.openFile(self.io, file, .{});
        defer it.close(self.io);
        // The system knows where an open file lies, which is far cheaper than following its path, and nobody can change
        // it between the check and the read.
        var buf: [Io.Dir.max_path_bytes]u8 = undefined;
        const inside = self.contains(buf[0..try it.realPath(self.io, &buf)]);
        if (self.seen != null or !inside) {
            const real = try self.canonical(a, file);
            // A file with several names can lie at one of the others.
            if (!inside) {
                const found = try self.plain(real);
                it.close(self.io);
                it = found;
            }
            if (self.seen) |seen| {
                if (below(seen.dir, real) != null) {
                    try seen.lock.lock(self.io);
                    defer seen.lock.unlock(self.io);
                    if (!seen.files.contains(real)) try seen.files.put(seen.a, try seen.a.dupe(u8, real), {});
                }
            }
        }
        const stat = try it.stat(self.io);
        if (stat.kind != .file) return error.NotRegularFile;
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
    const io = Io.Threaded.global_single_threaded.io();
    // `#[path = "../x.rs"]` leaves `..` in the path, and a folder on the way can be a link.
    const clean = try path.resolveAlloc(a, &.{file});
    defer a.free(clean);
    const real = try Io.Dir.cwd().realPathFileAlloc(io, file, a);
    defer a.free(real);
    const self: Reader = .{
        .io = io,
        .roots = &.{
            path.dirname(clean) orelse return error.InvalidPath,
            path.dirname(real) orelse return error.InvalidPath,
        },
    };
    return self.bytes(a, file);
}

/// Every file that a build read or looked for, as it was then. While `holds` says yes, reading again gives the same.
pub const Witness = struct {
    a: A,
    io: Io,
    lock: Io.Mutex = .init,
    /// By the path that was asked for. Null where nothing was.
    files: StringArrayHashMapUnmanaged(?Identity) = .empty,
    /// Directories of packages that a macro could read all of, by what was in them. See `host/cache.zig`.
    trees: StringArrayHashMapUnmanaged([32]u8) = .empty,
    /// Something was refused for a reason that a later look cannot confirm.
    unsure: bool = false,

    pub const Identity = @import("../rust/host/known.zig").Identity;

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

    /// The same for one that is only looked for, where one that cannot be read counts as none.
    pub fn sought(w: *Witness, file: S) !void {
        w.note(file) catch |err| {
            if (err == error.OutOfMemory) return err;
            w.unsure = true;
        };
    }

    /// `is` is what the package in `dir` was before a macro could read it.
    pub fn tree(w: *Witness, dir: S, is: [32]u8) !void {
        const slot = try w.trees.getOrPut(w.a, dir);
        if (!slot.found_existing) slot.value_ptr.* = is else if (!mem.eql(u8, slot.value_ptr, &is)) w.unsure = true;
    }

    /// What the macros of a plan could read, after its crates are built.
    pub fn macros(w: *Witness, plan: *const Front.Plan) !void {
        const all = plan.macros orelse return;
        for (plan.units, plan.needed, 0..) |*u, needed, i| {
            if (needed) {
                const read = all.read(i);
                if (read.changed) w.unsure = true;
                if (read.package) |is| try w.tree(u.package.dir, is);
            }
        }
    }

    fn holds(io: Io, file: S, is: ?Identity) bool {
        return std.meta.eql(look(io, file) catch return false, is);
    }

    pub const Known = struct { file: S, is: ?Identity, changed: bool = false };

    /// Marks what changed in `all`. A directory with several of them is read once, instead of a look at each. That also
    /// tells which directories in it are missing, and so all files that were looked for in those.
    pub fn compare(a: A, io: Io, all: []Known, team: Team) !void {
        var dirs: StringArrayHashMapUnmanaged(Dir) = .empty;
        var names: Names = .empty;
        const next = try a.alloc(u32, all.len);
        // Of files, and then of directories.
        const seen = try a.alloc(Seen, 2 * all.len);
        @memset(seen, .not);
        try names.ensureTotalCapacity(a, @intCast(2 * all.len));
        for (all, 0..) |x, i| {
            const at = try dirs.getOrPutValue(a, path.dirname(x.file) orelse ".", .{});
            next[i] = at.value_ptr.first;
            at.value_ptr.first = @intCast(i);
            at.value_ptr.count += 1;
            expect(&names, seen, @intCast(at.index), path.basename(x.file), i);
        }
        for (dirs.keys(), dirs.values(), 0..) |name, *dir, i| {
            const up = dirs.getIndex(path.dirname(name) orelse continue) orelse continue;
            dir.up = @intCast(up);
            dirs.values()[up].count += 1;
            expect(&names, seen, dir.up, path.basename(name), all.len + i);
        }
        const x: Looking = .{
            .io = io,
            .all = all,
            .next = next,
            .seen = seen,
            .dirs = dirs.keys(),
            .lists = dirs.values(),
            .names = &names,
        };
        team.each(dirs.count(), x, Looking.list);
        team.each(dirs.count(), x, Looking.one);
    }

    fn expect(names: *Names, seen: []Seen, dir: u32, name: S, i: usize) void {
        const slot = names.getOrPutAssumeCapacity(.{ .dir = dir, .name = name });
        if (!slot.found_existing) slot.value_ptr.* = @intCast(i);
        // Two names that a file system can take for one.
        if (slot.found_existing) seen[slot.value_ptr.*] = .look;
        if (slot.found_existing or !ascii(name)) seen[i] = .look;
    }

    const none = std.math.maxInt(u32);
    const Dir = struct {
        first: u32 = none,
        /// Files and directories to look for in it.
        count: u32 = 0,
        /// The directory that it is in, if that is asked for a file too.
        up: u32 = none,
        /// Whether a name that was not seen in it is missing.
        read: bool = false,
    };
    const Seen = enum { not, same, look };
    /// By directory and name, where a small letter is the same as a large one: they can name one file.
    const Name = struct { dir: u32, name: S };
    const Names = std.HashMapUnmanaged(Name, u32, struct {
        pub fn hash(_: @This(), x: Name) u64 {
            var h: u64 = x.dir;
            for (x.name) |b| h = (h ^ std.ascii.toLower(b)) *% 0x9e3779b97f4a7c15;
            return h ^ h >> 32;
        }

        pub fn eql(_: @This(), x: Name, y: Name) bool {
            return x.dir == y.dir and std.ascii.eqlIgnoreCase(x.name, y.name);
        }
    }, 80);

    fn ascii(name: S) bool {
        for (name) |b| if (b >= 0x80) return false;
        return true;
    }

    const Looking = struct {
        io: Io,
        all: []Known,
        next: []const u32,
        seen: []Seen,
        dirs: []const S,
        lists: []Dir,
        names: *const Names,

        const Scan = struct {
            x: Looking,
            dir: u32,
            /// A large directory with few of the files costs more than looking at those.
            left: usize,
            /// Another name can be a second spelling of one that is missing.
            strange: bool = false,

            fn visit(s: *Scan, entry: os_fast.Entry) anyerror!void {
                if (s.left == 0) return error.LargeDirectory;
                s.left -= 1;
                if (!ascii(entry.name)) s.strange = true;
                const i = s.x.names.get(.{ .dir = s.dir, .name = entry.name }) orelse return;
                if (s.x.seen[i] == .look) return;
                if (i >= s.x.all.len) {
                    s.x.seen[i] = .look;
                    return;
                }
                const row = s.x.all[i];
                const is: ?Identity = if (entry.kind == .file and mem.eql(u8, entry.name, path.basename(row.file))) .{
                    .size = entry.size,
                    .inode = @intCast(entry.inode orelse 0),
                    .mtime = @bitCast(entry.mtime_ns),
                    .ctime = @bitCast(entry.ctime_ns),
                } else null;
                s.x.seen[i] = if (is != null and std.meta.eql(is, row.is)) .same else .look;
            }
        };

        fn list(x: @This(), _: usize, i: usize) void {
            // Elsewhere a directory says no more than names.
            x.lists[i].read = @import("builtin").os.tag == .macos and x.lists[i].count >= 4 and x.scan(@intCast(i));
        }

        fn one(x: @This(), _: usize, i: usize) void {
            const dir = x.lists[i];
            // It is missing, and so is all in it.
            const gone = dir.up != none and x.lists[dir.up].read and x.seen[x.all.len + i] == .not;
            var at = dir.first;
            while (at != none) : (at = x.next[at]) {
                const row = &x.all[at];
                switch (x.seen[at]) {
                    .same => continue,
                    .not => if ((dir.read or gone) and row.is == null) continue,
                    .look => {},
                }
                row.changed = !holds(x.io, row.file, row.is);
            }
        }

        /// Whether a name that was not seen is missing.
        fn scan(x: @This(), i: u32) bool {
            const opened = Io.Dir.cwd().openDir(x.io, x.dirs[i], .{ .iterate = true }) catch return false;
            defer opened.close(x.io);
            var s: Scan = .{ .x = x, .dir = i, .left = 8 * @as(usize, x.lists[i].count) + 64 };
            // What it saw until then is right.
            _ = os_fast.bulkScanDir(x.io, opened, &s, Scan.visit) catch return false;
            return !s.strange;
        }
    };
};

// The file callback has no context parameter. One synchronous build owns
// the callback on a worker, and no result retains it.
threadlocal var current: ?Reader = null;

/// Readies a thread of `Plan.all`.
const Entry = struct {
    reader: Reader,

    pub fn enter(e: Entry, unit: usize) void {
        current = e.reader.of(unit);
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
        try plan.all(front, p, Reader.read, Entry{ .reader = reader }, null);
    }
    while (true) {
        const start = now();
        const meter = Meter.start(.thread);
        while (plan.cursor < plan.units.len and !plan.needed[plan.cursor]) plan.cursor += 1;
        current = reader.of(plan.cursor);
        _ = try plan.next(front, Reader.read) orelse return total.spent();
        const ns = &plan.ns[plan.cursor - 1];
        if (ns.* != 0) continue;
        ns.* = @max(1, now() - start);
        plan.instructions[plan.cursor - 1] = meter.spent();
    }
}

/// Builds the units that `part` marks, before the others.
pub fn some(plan: *Front.Plan, front: anytype, reader: Reader, pool: *WorkPool, part: []const bool) !void {
    const previous = enter(reader);
    defer current = previous;
    try plan.all(front, pool, Reader.read, Entry{ .reader = reader }, part);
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
    const home = os_fast.home() orelse return error.MissingHome;
    return path.join(a, &.{ home, ".blaze", "corpus" });
}

test "rust.names reads only below the given roots" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "inside");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "inside/lib.rs", .data = "mod a;" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "outside", .data = "" });
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const base = try tmp.dir.realPathFileAlloc(t.io, "inside", a);
    current = .{ .io = t.io, .roots = &.{base} };
    defer current = null;
    try t.expectEqualStrings("mod a;", try Reader.read(a, try path.join(a, &.{ base, "lib.rs" })));
    try t.expectError(error.OutsideSourceRoot, Reader.read(a, try path.join(a, &.{ base, "..", "outside" })));
    try t.expectError(error.FileNotFound, Reader.read(a, try path.join(a, &.{ base, "missing.rs" })));
}

test "rust.names a file that changes between the check and the read is refused" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "ws/app");
    try tmp.dir.createDirPath(t.io, "ws/shared");
    try tmp.dir.createDirPath(t.io, "away");
    for ([_][2]S{ .{ "ws/shared/a", "ours" }, .{ "ws/shared/b", "ours" }, .{ "away/a", "secret" } }) |file| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    }
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const reader: Reader = .{
        .io = t.io,
        .roots = &.{},
        .reach = .{
            .dirs = &.{try path.join(a, &.{ root, "ws", "app" })},
            .workspace = try path.join(a, &.{ root, "ws" }),
        },
    };
    const file = try path.join(a, &.{ root, "ws", "shared", "a" });
    // Where the check ends. What `plain` opens then is where the check said, or nothing.
    const real = try reader.canonical(a, file);
    (try reader.plain(real)).close(t.io);
    try tmp.dir.deleteFile(t.io, "ws/shared/a");
    try t.expectError(error.SourceChanged, reader.plain(real));
    try tmp.dir.symLink(t.io, "../../away/a", "ws/shared/a", .{});
    try t.expectError(error.SourceChanged, reader.plain(real));
    try t.expectError(error.OutsideWorkspace, reader.bytes(a, file));
    try tmp.dir.rename("ws/shared", tmp.dir, "ws/before", t.io);
    try tmp.dir.symLink(t.io, "../away", "ws/shared", .{ .is_directory = true });
    try t.expectError(error.SourceChanged, reader.plain(real));
    try t.expectError(error.OutsideWorkspace, reader.bytes(a, file));
    // The system may name an open file by another of its names.
    try tmp.dir.hardLink("ws/before/b", tmp.dir, "away/b", t.io, .{});
    try t.expectEqualStrings("ours", try reader.bytes(a, try path.join(a, &.{ root, "ws", "before", "b" })));
    try t.expectError(error.OutsideWorkspace, reader.bytes(a, try path.join(a, &.{ root, "away", "b" })));
}

test "rust.names a file read again without its crate has to be in the reach of one package" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]S{ "ws/app", "away" }) |dir| try tmp.dir.createDirPath(t.io, dir);
    for ([_]S{ "ws/a", "ws/app/a", "away/a" }) |file| try tmp.dir.writeFile(t.io, .{ .sub_path = file, .data = file });
    try tmp.dir.symLink(t.io, "../ws/a", "away/link", .{});
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const reader: Reader = .{ .io = t.io, .roots = &.{}, .units = &.{
        .{ .dirs = &.{try path.join(a, &.{ root, "ws", "app" })}, .workspace = try path.join(a, &.{ root, "ws" }) },
        .{ .dirs = &.{try path.join(a, &.{ root, "away" })} },
    } };
    for ([_]S{ "ws/a", "ws/app/a", "away/a" }) |file| {
        try t.expectEqualStrings(file, try reader.ofAny(a, try path.join(a, &.{ root, file })));
    }
    // Its text would be that of a file which this package may not name.
    try t.expectError(error.OutsideSourceRoot, reader.ofAny(a, try path.join(a, &.{ root, "away", "link" })));
}

test "rust.names a source is read again by any path that led to it" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "src/deep");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/x.rs", .data = "mod a;" });
    try tmp.dir.symLink(t.io, "src", "link", .{ .is_directory = true });
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(base);
    for ([_]S{ "src/x.rs", "src/deep/../x.rs", "link/x.rs", "link/deep/../x.rs" }) |file| {
        const full = try path.join(t.allocator, &.{ base, file });
        defer t.allocator.free(full);
        const text = try again(t.allocator, full);
        defer t.allocator.free(text);
        try t.expectEqualStrings("mod a;", text);
    }
}

test "rust.check reading directories tells the same changes as a look at each file" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "many/inner");
    try tmp.dir.createDirPath(t.io, "few");
    try tmp.dir.createDirPath(t.io, "odd");
    const there = [_]S{
        "many/a.rs",     "many/b.rs", "many/c.rs", "many/Large.rs", "few/a.rs", "odd/a.rs",
        "odd/\u{e9}.rs", "odd/b.rs",
    };
    for (there) |f| try tmp.dir.writeFile(t.io, .{ .sub_path = f, .data = f });
    // Where case tells names apart, `LARGE.rs` is a file that nobody asked for.
    const folds = if (tmp.dir.access(t.io, "many/LARGE.rs", .{}))
        true
    else |err| if (err == error.FileNotFound)
        false
    else
        return err;
    const missing = [_]S{
        "many/new.rs",      "many/large.rs",         "many/inner.rs",   "many/inner/mod.rs",
        "gone/a.rs",        "gone/b.rs",             "gone/c.rs",       "gone/d.rs",
        "many/a.rs/x.rs",   "odd/e\u{301}.rs",       "odd/c.rs",        "many/inner",
        "many/lone/mod.rs", "many/lone/deep/mod.rs", "odd/lone/mod.rs", "few/lone/mod.rs",
    };
    var all: std.ArrayList(Witness.Known) = .empty;
    for (there ++ missing) |f| {
        const file = try path.join(a, &.{ root, f });
        try all.append(a, .{ .file = file, .is = try Witness.look(t.io, file) });
    }
    const Step = union(enum) { none, write: S, remove: S, make: S, replace: S };
    for ([_]Step{
        .none,                                 .{ .write = "many/a.rs" },
        .{ .write = "many/new.rs" },           .{ .write = "many/LARGE.rs" },
        .{ .remove = "many/b.rs" },            .{ .write = "few/a.rs" },
        .{ .make = "gone" },                   .{ .write = "gone/c.rs" },
        .{ .write = "gone/d.rs" },             .{ .remove = "odd/\u{e9}.rs" },
        .{ .write = "odd/c.rs" },              .{ .write = "many/inner/mod.rs" },
        .{ .replace = "many/c.rs" },           .{ .make = "many/LONE" },
        .{ .write = "many/LONE/mod.rs" },      .{ .make = "many/lone/deep" },
        .{ .write = "many/lone/deep/mod.rs" }, .{ .make = "odd/lone" },
        .{ .write = "odd/lone/mod.rs" },       .{ .make = "few/lone" },
        .{ .write = "few/lone/mod.rs" },
    }) |step| {
        errdefer std.debug.print("{any}\n", .{step});
        switch (step) {
            .none => {},
            .write => |f| try tmp.dir.writeFile(t.io, .{ .sub_path = f, .data = "another text" }),
            .remove => |f| try tmp.dir.deleteFile(t.io, f),
            .make => |f| try tmp.dir.createDirPath(t.io, f),
            // As long as before, with another file of the same name.
            .replace => |f| {
                try tmp.dir.writeFile(t.io, .{ .sub_path = "other", .data = f });
                try tmp.dir.rename("other", tmp.dir, f, t.io);
            },
        }
        for (all.items) |*x| x.changed = false;
        try Witness.compare(a, t.io, all.items, .{});
        var changed: usize = 0;
        for (all.items) |*x| {
            errdefer std.debug.print("{s}\n", .{x.file});
            try t.expectEqual(!Witness.holds(t.io, x.file, x.is), x.changed);
            changed += @intFromBool(x.changed);
            x.is = try Witness.look(t.io, x.file);
        }
        const asked = switch (step) {
            .none, .make => false,
            .write, .remove, .replace => |f| folds or for (there ++ missing) |name| {
                if (mem.eql(u8, name, f)) break true;
            } else false,
        };
        try t.expectEqual(asked, changed != 0);
    }
}
