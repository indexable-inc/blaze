//! What each program of the base set runs in: its words, its environment, and files by descriptor. A program is one
//! process that ends soon, so nothing is freed but by its arena.
const std = @import("std");
const c = std.c;
pub const A = std.mem.Allocator;
pub const S = []const u8;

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

    /// Null after a message, when it cannot be read.
    pub fn read(t: *Tool, file: S) Error!?S {
        if (std.mem.eql(u8, file, "-")) {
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

pub fn stat(a: A, file: S) ?c.Stat {
    var s: c.Stat = undefined;
    return if (c.fstatat(c.AT.FDCWD, z(a, file), &s, 0) == 0) s else null;
}

pub fn lstat(a: A, file: S) ?c.Stat {
    var s: c.Stat = undefined;
    return if (c.fstatat(c.AT.FDCWD, z(a, file), &s, c.AT.SYMLINK_NOFOLLOW) == 0) s else null;
}

pub fn isDir(s: c.Stat) bool {
    return s.mode & c.S.IFMT == c.S.IFDIR;
}

pub fn isFile(s: c.Stat) bool {
    return s.mode & c.S.IFMT == c.S.IFREG;
}

pub fn isLink(s: c.Stat) bool {
    return s.mode & c.S.IFMT == c.S.IFLNK;
}

/// Sorted, so that every machine sees one order.
pub fn list(a: A, dir: S) error{ OutOfMemory, OpenFailed }![]const S {
    const d = c.opendir(z(a, dir)) orelse return error.OpenFailed;
    defer _ = c.closedir(d);
    var names: std.ArrayList(S) = .empty;
    while (c.readdir(d)) |e| {
        const name = std.mem.sliceTo(@as([*:0]const u8, @ptrCast(&e.name)), 0);
        if (std.mem.eql(u8, name, ".") or std.mem.eql(u8, name, "..")) continue;
        try names.append(a, try a.dupe(u8, name));
    }
    std.mem.sortUnstable(S, names.items, {}, less);
    return names.items;
}

pub fn less(_: void, x: S, y: S) bool {
    return std.mem.lessThan(u8, x, y);
}

pub fn eql(x: S, y: S) bool {
    return std.mem.eql(u8, x, y);
}

pub fn join(a: A, dir: S, name: S) error{OutOfMemory}!S {
    return std.mem.concat(a, u8, &.{ dir, if (std.mem.endsWith(u8, dir, "/")) "" else "/", name });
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
