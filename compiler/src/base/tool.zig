//! What each program of the base set runs in: its words, its environment, and files by descriptor. A program is one
//! process that ends soon, so nothing is freed but by its arena.
const std = @import("std");
const builtin = @import("builtin");
const c = std.c;
pub const A = std.mem.Allocator;
pub const S = []const u8;
const mem = std.mem;

pub const Env = std.StringArrayHashMapUnmanaged(S);

/// `Unsupported` is no answer that a real program would give: `why` says what was asked, and the script is refused.
pub const Error = @import("regex.zig").Error || error{ Unsupported, WriteFailed, Usage };

pub const Tool = struct {
    a: A,
    name: S,
    args: []const S,
    env: *const Env,
    out: Out = .{ .fd = 1 },
    why: S = "",
    /// Stands for the standard input in tests.
    input: ?S = null,
    /// Runs a command line of the shell and returns its status. `wants` takes what it writes, and `gives` is its input.
    shell: ?*const fn (t: *Tool, line: S, gives: ?S, wants: ?*S) Error!u8 = null,

    pub fn say(t: *Tool, comptime text: S, args: anytype) void {
        t.out.flush() catch {};
        const line = std.fmt.allocPrint(t.a, "{s}: " ++ text ++ "\n", .{t.name} ++ args) catch return;
        put(2, line) catch {};
    }

    pub fn unsupported(t: *Tool, comptime text: S, args: anytype) Error {
        t.why = std.fmt.allocPrint(t.a, "{s}: " ++ text, .{t.name} ++ args) catch return error.OutOfMemory;
        return error.Unsupported;
    }

    pub fn save(t: *Tool, name: S, text: S) error{ OpenFailed, WriteFailed }!void {
        const fd = open(t.a, name, .{ .ACCMODE = .WRONLY, .CREAT = true, .TRUNC = true }) orelse {
            t.say("{s}: {s}", .{ name, reason() });
            return error.OpenFailed;
        };
        defer _ = c.close(fd);
        try put(fd, text);
    }

    /// Null after a message, when it cannot be read.
    pub fn read(t: *Tool, file: S) Error!?S {
        if (mem.eql(u8, file, "-")) {
            if (t.input) |text| return text;
            return slurp(t.a, 0) catch |err| if (err == error.OutOfMemory) error.OutOfMemory else {
                t.say("stdin: cannot read", .{});
                return null;
            };
        }
        const fd = open(t.a, file, .{}) orelse {
            t.say("{s}: {s}", .{ file, reason() });
            return null;
        };
        defer _ = c.close(fd);
        return slurp(t.a, fd) catch |err| if (err == error.OutOfMemory) error.OutOfMemory else {
            t.say("{s}: {s}", .{ file, reason() });
            return null;
        };
    }
};

/// Gathers what a program writes. Without `fd` it only keeps it.
pub const Out = struct {
    fd: ?c.fd_t,
    text: std.ArrayList(u8) = .empty,

    pub fn add(o: *Out, a: A, bytes: S) Error!void {
        try o.text.appendSlice(a, bytes);
        if (o.fd != null and o.text.items.len > 1 << 16) try o.flush();
    }

    pub fn print(o: *Out, a: A, comptime text: S, args: anytype) Error!void {
        try o.add(a, try std.fmt.allocPrint(a, text, args));
    }

    pub fn flush(o: *Out) error{WriteFailed}!void {
        const fd = o.fd orelse return;
        defer o.text.clearRetainingCapacity();
        try put(fd, o.text.items);
    }
};

pub fn put(fd: c.fd_t, bytes: S) error{WriteFailed}!void {
    var rest = bytes;
    while (rest.len != 0) {
        const n = c.write(fd, rest.ptr, rest.len);
        if (n < 0) {
            if (errno() == .INTR) continue;
            return error.WriteFailed;
        }
        rest = rest[@intCast(n)..];
    }
}

pub fn slurp(a: A, fd: c.fd_t) error{ OutOfMemory, ReadFailed }!S {
    var text: std.ArrayList(u8) = .empty;
    while (true) {
        try text.ensureUnusedCapacity(a, 1 << 14);
        const room = text.unusedCapacitySlice();
        const n = c.read(fd, room.ptr, room.len);
        if (n < 0) {
            if (errno() == .INTR) continue;
            return error.ReadFailed;
        }
        if (n == 0) return text.items;
        text.items.len += @intCast(n);
    }
}

pub fn errno() c.E {
    return @fromBackingInt(@intCast(c._errno().*));
}

/// The system's words for the last fault, those that scripts look for.
pub fn reason() S {
    return switch (errno()) {
        .NOENT => "No such file or directory",
        .ACCES => "Permission denied",
        .PERM => "Operation not permitted",
        .EXIST => "File exists",
        .NOTDIR => "Not a directory",
        .ISDIR => "Is a directory",
        .NOTEMPTY => "Directory not empty",
        else => |e| @tagName(e),
    };
}

pub fn z(a: A, text: S) [:0]const u8 {
    return a.dupeSentinel(u8, text, 0) catch @panic("out of memory");
}

pub fn open(a: A, file: S, flags: c.O) ?c.fd_t {
    var f = flags;
    f.CLOEXEC = true;
    const fd = c.open(z(a, file), f, @as(c_int, 0o666));
    return if (fd < 0) null else fd;
}

/// What the system says of a file, the same on each: the `Stat` of Zig's C library is another type on every system, and
/// none on Linux.
pub const Status = struct {
    kind: Kind,
    /// Without its kind.
    mode: c.mode_t,
    size: u64,
    links: u64,
    /// These two together are the file.
    dev: u64,
    ino: u64,
    /// In nanoseconds since 1970.
    mtime: i128,

    pub const Kind = enum { file, dir, link, fifo, char, block, socket, other };

    pub fn same(s: Status, other: Status) bool {
        return s.dev == other.dev and s.ino == other.ino;
    }

    /// As calls that set a time take it.
    pub fn time(s: Status) c.timespec {
        return .{
            .sec = @intCast(@divFloor(s.mtime, std.time.ns_per_s)),
            .nsec = @intCast(@mod(s.mtime, std.time.ns_per_s)),
        };
    }

    fn of(mode: u32, s: struct { size: u64, links: u64, dev: u64, ino: u64, sec: i64, nsec: i64 }) Status {
        const kind: Kind = switch (mode & c.S.IFMT) {
            c.S.IFREG => .file,
            c.S.IFDIR => .dir,
            c.S.IFLNK => .link,
            c.S.IFIFO => .fifo,
            c.S.IFCHR => .char,
            c.S.IFBLK => .block,
            c.S.IFSOCK => .socket,
            else => .other,
        };
        return .{
            .kind = kind,
            .mode = @intCast(mode & 0o7777),
            .size = s.size,
            .links = s.links,
            .dev = s.dev,
            .ino = s.ino,
            .mtime = @as(i128, s.sec) * std.time.ns_per_s + s.nsec,
        };
    }
};

pub fn stat(a: A, file: S) ?Status {
    return ask(c.AT.FDCWD, z(a, file), 0);
}

pub fn lstat(a: A, file: S) ?Status {
    return ask(c.AT.FDCWD, z(a, file), c.AT.SYMLINK_NOFOLLOW);
}

/// Of an open file.
pub fn fstat(fd: c.fd_t) ?Status {
    if (builtin.os.tag == .linux) return ask(fd, "", c.AT.EMPTY_PATH);
    var s: c.Stat = undefined;
    return if (c.fstat(fd, &s) == 0) apple(s) else null;
}

fn ask(dir: c.fd_t, file: [*:0]const u8, flags: u32) ?Status {
    if (builtin.os.tag == .linux) {
        var s: std.os.linux.Statx = undefined;
        if (c.statx(
            dir,
            file,
            flags,
            .{ .TYPE = true, .MODE = true, .NLINK = true, .MTIME = true, .INO = true, .SIZE = true },
            &s,
        ) != 0) {
            return null;
        }
        return .of(s.mode, .{
            .size = s.size,
            .links = s.nlink,
            .dev = @as(u64, s.dev_major) << 32 | s.dev_minor,
            .ino = s.ino,
            .sec = s.mtime.sec,
            .nsec = s.mtime.nsec,
        });
    }
    var s: c.Stat = undefined;
    return if (c.fstatat(dir, file, &s, flags) == 0) apple(s) else null;
}

fn apple(s: c.Stat) Status {
    const m = s.mtime();
    return .of(s.mode, .{
        .size = @intCast(s.size),
        .links = s.nlink,
        .dev = @as(u32, @bitCast(s.dev)),
        .ino = s.ino,
        .sec = m.sec,
        .nsec = m.nsec,
    });
}

test "base: a file has the same status by its name and when it is open" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const name = try join(a, dir, "file");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "file",
        .data = "12345",
        .flags = .{ .permissions = .fromMode(0o640) },
    });
    try tmp.dir.symLink(t.io, "file", "link", .{});
    // Before 1970 too, where whole seconds and the rest have to go the same way.
    for ([_]i128{ 1_700_000_000_123_456_789, -1_500_000_000 }) |when| {
        const wanted: Status = .{ .kind = .file, .mode = 0, .size = 0, .links = 0, .dev = 0, .ino = 0, .mtime = when };
        if (c.utimensat(c.AT.FDCWD, z(a, name), &.{ wanted.time(), wanted.time() }, 0) != 0) return error.TimeNotSet;
        const s = stat(a, name).?;
        try t.expectEqual(when, s.mtime);
        try t.expectEqual(Status.Kind.file, s.kind);
        try t.expectEqual(5, s.size);
        try t.expectEqual(1, s.links);
        try t.expectEqual(0o640, s.mode);
        const fd = open(a, name, .{}).?;
        defer _ = c.close(fd);
        try t.expectEqualDeep(s, fstat(fd).?);
        try t.expectEqualDeep(s, stat(a, try join(a, dir, "link")).?);
    }
    try t.expectEqual(Status.Kind.link, lstat(a, try join(a, dir, "link")).?.kind);
    try t.expectEqual(Status.Kind.dir, stat(a, dir).?.kind);
    try t.expectEqual(null, stat(a, try join(a, dir, "none")));
    try t.expectEqual(c.E.NOENT, errno());
}

/// Sorted, so that every machine sees one order.
pub fn list(a: A, dir: S) error{ OutOfMemory, OpenFailed }![]const S {
    const d = c.opendir(z(a, dir)) orelse return error.OpenFailed;
    defer _ = c.closedir(d);
    var names: std.ArrayList(S) = .empty;
    while (c.readdir(d)) |e| {
        const name = mem.sliceTo(@as([*:0]const u8, @ptrCast(&e.name)), 0);
        if (mem.eql(u8, name, ".") or mem.eql(u8, name, "..")) continue;
        try names.append(a, try a.dupe(u8, name));
    }
    mem.sortUnstable(S, names.items, {}, less);
    return names.items;
}

pub fn less(_: void, x: S, y: S) bool {
    return mem.lessThan(u8, x, y);
}

pub fn eql(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

pub fn join(a: A, dir: S, name: S) error{OutOfMemory}!S {
    return mem.concat(a, u8, &.{ dir, if (mem.endsWith(u8, dir, "/")) "" else "/", name });
}

/// The single letters of an option word: `-rf` is `r` and `f`.
pub const Letters = struct {
    args: []const S,
    at: usize = 0,
    rest: S = "",

    pub fn next(l: *Letters) ?u8 {
        if (l.rest.len == 0) {
            if (l.at == l.args.len) return null;
            const word = l.args[l.at];
            if (word.len < 2 or word[0] != '-') return null;
            l.at += 1;
            if (eql(word, "--")) return null;
            l.rest = word[1..];
        }
        defer l.rest = l.rest[1..];
        return l.rest[0];
    }

    /// What belongs to the last letter: the rest of its word, or the next one.
    pub fn value(l: *Letters) Error!S {
        if (l.rest.len != 0) {
            defer l.rest = "";
            return l.rest;
        }
        if (l.at == l.args.len) return error.Usage;
        defer l.at += 1;
        return l.args[l.at];
    }

    pub fn left(l: *const Letters) []const S {
        return l.args[l.at..];
    }
};
