//! The programs that copy, move, make and look at files.
const std = @import("std");
const tool = @import("tool.zig");
const glob = @import("glob.zig");
const c = std.c;
const Tool = tool.Tool;
const S = tool.S;
const Error = tool.Error;
const eql = tool.eql;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const mem = std.mem;

const no_option = "the option -{c}";

fn fault(t: *Tool, file: S) u8 {
    t.say("{s}: {s}", .{ file, tool.reason() });
    return 1;
}

fn base(file: S) S {
    return std.fs.path.basenamePosix(mem.trimEnd(u8, file, "/"));
}

const Copy = struct {
    deep: bool = false,
    times: bool = false,
    force: bool = false,
    links: bool = false,
    mode: ?c.mode_t = null,
};

/// Its own files, or a directory that takes them all.
fn into(t: *Tool, names: []const S, one: anytype, context: anytype) Error!u8 {
    if (names.len < 2) return error.Usage;
    const to = names[names.len - 1];
    const dir = if (tool.stat(t.a, to)) |s| s.kind == .dir else false;
    if (!dir and names.len > 2) {
        t.say("{s} is not a directory", .{to});
        return 1;
    }
    var code: u8 = 0;
    for (names[0 .. names.len - 1]) |from| {
        const at = if (!dir)
            to
        else if (mem.endsWith(u8, from, "/.") or eql(from, "."))
            to
        else
            try tool.join(t.a, to, base(from));
        code |= try one(t, context, from, at);
    }
    return code;
}

fn copy(t: *Tool, o: Copy, from: S, to: S) Error!u8 {
    const a = t.a;
    const s = (if (o.links) tool.lstat(a, from) else tool.stat(a, from)) orelse return fault(t, from);
    if (s.kind == .link) {
        var buffer: [4096]u8 = undefined;
        const n = c.readlink(tool.z(a, from), &buffer, buffer.len);
        if (n < 0) return fault(t, from);
        _ = c.unlink(tool.z(a, to));
        return if (c.symlink(tool.z(a, buffer[0..@intCast(n)]), tool.z(a, to)) == 0) 0 else fault(t, to);
    }
    const there = tool.stat(a, to);
    if (there) |d| {
        if (d.same(s)) {
            t.say("{s} and {s} are identical (not copied).", .{ to, from });
            return 1;
        }
    }
    if (s.kind == .dir) {
        if (!o.deep) {
            t.say("{s} is a directory (not copied).", .{from});
            return 1;
        }
        if (there == null and c.mkdir(tool.z(a, to), 0o700) != 0) return fault(t, to);
        var code: u8 = 0;
        for (tool.list(a, from) catch |err|
            return if (err == error.OutOfMemory) error.OutOfMemory else fault(t, from)) |name|
        {
            code |= try copy(t, o, try tool.join(a, from, name), try tool.join(a, to, name));
        }
        if (there == null) _ = c.chmod(tool.z(a, to), (s.mode & 0o777) | 0o200);
        if (o.times) times(a, to, s);
        return code;
    }
    const in = tool.open(a, from, .{}) orelse return fault(t, from);
    defer _ = c.close(in);
    const flags: c.O = .{ .ACCMODE = .WRONLY, .CREAT = true, .TRUNC = true };
    const out = tool.open(a, to, flags) orelse again: {
        if (!o.force) return fault(t, to);
        _ = c.unlink(tool.z(a, to));
        break :again tool.open(a, to, flags) orelse return fault(t, to);
    };
    defer _ = c.close(out);
    var buffer: [1 << 16]u8 = undefined;
    while (true) {
        const n = c.read(in, &buffer, buffer.len);
        if (n < 0) return fault(t, from);
        if (n == 0) break;
        tool.put(out, buffer[0..@intCast(n)]) catch return fault(t, to);
    }
    if (o.mode) |m| {
        if (c.chmod(tool.z(a, to), m) != 0) return fault(t, to);
    } else if (there == null or o.times) _ = c.chmod(tool.z(a, to), s.mode & 0o777);
    if (o.times) times(a, to, s);
    return 0;
}

fn times(a: tool.A, file: S, s: tool.Status) void {
    _ = c.utimensat(c.AT.FDCWD, tool.z(a, file), &.{ s.time(), s.time() }, 0);
}

pub fn cp(t: *Tool) Error!u8 {
    var o: Copy = .{};
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'r', 'R' => o.deep = true,
        'a' => o = .{ .deep = true, .times = true, .links = true, .force = o.force },
        'p' => o.times = true,
        'f' => o.force = true,
        'P', 'd' => o.links = true,
        'L', 'H' => o.links = false,
        'X', 'c' => {},
        else => return t.unsupported(no_option, .{x}),
    };
    if (o.deep) o.links = !hasLetter(t.args, 'L');
    return into(t, l.left(), copy, o);
}

fn hasLetter(args: []const S, x: u8) bool {
    var l: tool.Letters = .{ .args = args };
    while (l.next()) |y| if (x == y) return true;
    return false;
}

fn move(t: *Tool, _: void, from: S, to: S) Error!u8 {
    if (c.rename(tool.z(t.a, from), tool.z(t.a, to)) == 0) return 0;
    return fault(t, from);
}

pub fn mv(t: *Tool) Error!u8 {
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| if (x != 'f') return t.unsupported(no_option, .{x});
    return into(t, l.left(), move, {});
}

pub fn remove(a: tool.A, file: S, deep: bool) bool {
    const s = tool.lstat(a, file) orelse return false;
    if (s.kind != .dir) return c.unlink(tool.z(a, file)) == 0;
    if (!deep) {
        c._errno().* = @backingInt(c.E.ISDIR);
        return false;
    }
    for (tool.list(a, file) catch return false) |name| {
        if (!remove(a, tool.join(a, file, name) catch return false, true)) return false;
    }
    return c.rmdir(tool.z(a, file)) == 0;
}

pub fn rm(t: *Tool) Error!u8 {
    var deep = false;
    var force = false;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'r', 'R' => deep = true,
        'f' => force = true,
        'd' => {},
        else => return t.unsupported(no_option, .{x}),
    };
    if (l.left().len == 0 and !force) return error.Usage;
    var code: u8 = 0;
    for (l.left()) |file| {
        if (force and tool.lstat(t.a, file) == null) continue;
        if (!remove(t.a, file, deep)) code = fault(t, file);
    }
    return code;
}

fn makeAll(a: tool.A, dir: S, mode: c.mode_t) bool {
    if (tool.stat(a, dir)) |s| return s.kind == .dir or blk: {
        c._errno().* = @backingInt(c.E.EXIST);
        break :blk false;
    };
    if (std.fs.path.dirnamePosix(dir)) |up| if (!makeAll(a, up, 0o777)) return false;
    return c.mkdir(tool.z(a, dir), mode) == 0;
}

pub fn mkdir(t: *Tool) Error!u8 {
    var all = false;
    var mode: ?c.mode_t = null;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'p' => all = true,
        'm' => mode = changed(try l.value(), 0o777) orelse return error.Usage,
        else => return t.unsupported(no_option, .{x}),
    };
    if (l.left().len == 0) return error.Usage;
    var code: u8 = 0;
    for (l.left()) |dir| {
        const good = if (all) makeAll(t.a, dir, 0o777) else c.mkdir(tool.z(t.a, dir), 0o777) == 0;
        if (!good) code = fault(t, dir) else if (mode) |m| _ = c.chmod(tool.z(t.a, dir), m);
    }
    return code;
}

pub fn rmdir(t: *Tool) Error!u8 {
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| return t.unsupported(no_option, .{x});
    var code: u8 = 0;
    for (l.left()) |dir| {
        if (c.rmdir(tool.z(t.a, dir)) != 0) {
            code = fault(t, dir);
        }
    }
    return code;
}

/// `755`, `+x`, `u+w,go-w`, `a=r`. `X` counts as `x` only where one is.
fn changed(how: S, old: c.mode_t) ?c.mode_t {
    if (fmt.parseInt(c.mode_t, how, 8)) |m| return m else |_| {}
    var mode = old & 0o7777;
    var parts = mem.splitScalar(u8, how, ',');
    while (parts.next()) |part| {
        var who: c.mode_t = 0;
        var i: usize = 0;
        while (i < part.len) : (i += 1) who |= switch (part[i]) {
            'u' => 0o700,
            'g' => 0o070,
            'o' => 0o007,
            'a' => 0o777,
            else => break,
        };
        if (who == 0) who = 0o777;
        if (i == part.len) return null;
        while (i < part.len) {
            const op = part[i];
            i += 1;
            var bits: c.mode_t = 0;
            while (i < part.len) : (i += 1) bits |= switch (part[i]) {
                'r' => 0o444,
                'w' => 0o222,
                'x' => 0o111,
                'X' => if (old & 0o111 != 0) 0o111 else 0,
                's', 't' => 0,
                else => break,
            };
            switch (op) {
                '+' => mode |= bits & who,
                '-' => mode &= ~(bits & who),
                '=' => mode = (mode & ~who) | (bits & who),
                else => return null,
            }
        }
    }
    return mode;
}

pub fn chmod(t: *Tool) Error!u8 {
    var args = t.args;
    var deep = false;
    while (args.len != 0 and (eql(args[0], "-R") or eql(args[0], "-f"))) : (args = args[1..]) {
        deep = deep or eql(args[0], "-R");
    }
    if (args.len < 2) return error.Usage;
    var code: u8 = 0;
    for (args[1..]) |file| code |= try chmodAll(t, args[0], file, deep);
    return code;
}

fn chmodAll(t: *Tool, how: S, file: S, deep: bool) Error!u8 {
    const s = tool.stat(t.a, file) orelse return fault(t, file);
    const mode = changed(how, s.mode) orelse return error.Usage;
    if (c.chmod(tool.z(t.a, file), mode) != 0) return fault(t, file);
    var code: u8 = 0;
    if (deep and s.kind == .dir) {
        for (tool.list(t.a, file) catch return fault(t, file)) |name| {
            code |= try chmodAll(t, how, try tool.join(t.a, file, name), true);
        }
    }
    return code;
}

pub fn ln(t: *Tool) Error!u8 {
    var o: struct { soft: bool = false, force: bool = false } = .{};
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        's' => o.soft = true,
        'f' => o.force = true,
        'n', 'h' => {},
        else => return t.unsupported(no_option, .{x}),
    };
    const names = if (l.left().len == 1) try mem.concat(t.a, S, &.{ l.left(), &.{"."} }) else l.left();
    return into(t, names, struct {
        fn one(tt: *Tool, oo: @TypeOf(o), from: S, to: S) Error!u8 {
            if (oo.force) _ = c.unlink(tool.z(tt.a, to));
            const code = if (oo.soft)
                c.symlink(tool.z(tt.a, from), tool.z(tt.a, to))
            else
                c.link(tool.z(tt.a, from), tool.z(tt.a, to));
            return if (code == 0) 0 else fault(tt, to);
        }
    }.one, o);
}

pub fn touch(t: *Tool) Error!u8 {
    var make = true;
    var when: ?c.timespec = null;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'c' => make = false,
        'a', 'm' => {},
        'r' => {
            const file = try l.value();
            when = (tool.stat(t.a, file) orelse return fault(t, file)).time();
        },
        't' => {
            const word = try l.value();
            when = moment(word) orelse return t.unsupported("the time {s}", .{word});
        },
        else => return t.unsupported(no_option, .{x}),
    };
    var code: u8 = 0;
    for (l.left()) |file| {
        if (tool.stat(t.a, file) == null) {
            if (!make) continue;
            const fd = tool.open(t.a, file, .{ .ACCMODE = .WRONLY, .CREAT = true }) orelse {
                code = fault(t, file);
                continue;
            };
            _ = c.close(fd);
            if (when == null) continue;
        }
        const both: ?*const [2]c.timespec = if (when) |at| &.{ at, at } else null;
        if (c.utimensat(c.AT.FDCWD, tool.z(t.a, file), both, 0) != 0) code = fault(t, file);
    }
    return code;
}

/// `CCYYMMDDhhmm` with or without `.SS`, in the only time zone there is, UTC.
fn moment(word: S) ?c.timespec {
    if (word.len != 12 and !(word.len == 15 and word[12] == '.')) return null;
    var n: [6]i64 = @splat(0);
    for (&n, [_][2]usize{ .{ 0, 4 }, .{ 4, 6 }, .{ 6, 8 }, .{ 8, 10 }, .{ 10, 12 }, .{ 13, 15 } }) |*to, at| {
        if (at[1] <= word.len) to.* = fmt.parseInt(u16, word[at[0]..at[1]], 10) catch return null;
    }
    if (n[0] < 1970 or n[1] < 1 or n[1] > 12 or n[2] < 1 or n[2] > 31 or n[3] > 23 or n[4] > 59 or n[5] > 60) {
        return null;
    }
    // Years from March, so that a leap day is the last one.
    const year = if (n[1] <= 2) n[0] - 1 else n[0];
    const month = @mod(n[1] + 9, 12);
    const days = 365 * year + @divFloor(year, 4) - @divFloor(year, 100) + @divFloor(year, 400) + @divFloor(
        153 * month + 2,
        5,
    ) + n[2] - 1 - 719468;
    return .{ .sec = @intCast(days * 86400 + n[3] * 3600 + n[4] * 60 + n[5]), .nsec = 0 };
}

test "base.files a time of touch" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    try std.testing.expectEqual(@as(isize, 1582934399), moment("202002282359.59").?.sec);
    try std.testing.expectEqual(@as(isize, 0), moment("197001010000").?.sec);
    try std.testing.expectEqual(null, moment("01010000"));
}

pub fn install(t: *Tool) Error!u8 {
    var dirs = false;
    var o: Copy = .{ .mode = 0o755, .force = true };
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'c' => {},
        'd' => dirs = true,
        'p' => o.times = true,
        'm' => o.mode = changed(try l.value(), 0) orelse return error.Usage,
        else => return t.unsupported(no_option, .{x}),
    };
    if (!dirs) return into(t, l.left(), copy, o);
    var code: u8 = 0;
    for (l.left()) |dir| {
        if (!makeAll(t.a, dir, 0o777)) {
            code = fault(t, dir);
        } else if (o.mode) |m| {
            _ = c.chmod(tool.z(t.a, dir), m);
        }
    }
    return code;
}

pub fn mktemp(t: *Tool) Error!u8 {
    var dir = false;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'd' => dir = true,
        'q' => {},
        else => return t.unsupported(no_option, .{x}),
    };
    const pattern = if (l.left().len != 0)
        l.left()[0]
    else
        try tool.join(t.a, t.env.get("TMPDIR") orelse "/tmp", "tmp.XXXXXX");
    const stem = mem.trimEnd(u8, pattern, "X");
    // The first free one, so that two runs give the same names.
    for (0..100_000) |i| {
        const name = try fmt.allocPrint(t.a, "{s}{d:0>6}", .{ stem, i });
        const made = if (dir)
            c.mkdir(tool.z(t.a, name), 0o700) == 0
        else if (tool.open(t.a, name, .{ .ACCMODE = .WRONLY, .CREAT = true, .EXCL = true })) |fd|
            c.close(fd) == 0
        else
            false;
        if (made) {
            try t.out.print(t.a, "{s}\n", .{name});
            return 0;
        }
        if (tool.errno() != .EXIST) return fault(t, name);
    }
    return 1;
}

pub fn readlink(t: *Tool) Error!u8 {
    if (t.args.len == 2 and eql(t.args[0], "-f")) {
        const real = resolved(t.a, t.args[1]) orelse return 1;
        try t.out.print(t.a, "{s}\n", .{real});
        return 0;
    }
    if (t.args.len != 1) return error.Usage;
    var buffer: [4096]u8 = undefined;
    const n = c.readlink(tool.z(t.a, t.args[0]), &buffer, buffer.len);
    if (n < 0) return 1;
    try t.out.print(t.a, "{s}\n", .{buffer[0..@intCast(n)]});
    return 0;
}

pub fn resolved(a: tool.A, file: S) ?S {
    var buffer: [4096]u8 = undefined;
    const p = @import("../fast/os_fast.zig").realpath(tool.z(a, file), &buffer) orelse return null;
    return a.dupe(u8, mem.span(p)) catch null;
}

const Seen = struct { name: S, s: tool.Status };

/// One line of `ls -l`. Owner, time and blocks are fixed: they differ from run to run, and a script would keep them.
fn row(t: *Tool, dir: S, f: anytype) Error!void {
    const m = f.s.mode;
    var bits: [9]u8 = "rwxrwxrwx".*;
    for (&bits, 0..) |*b, i| {
        if (m >> @intCast(8 - i) & 1 == 0) {
            b.* = '-';
        }
    }
    const kind: u8 = switch (f.s.kind) {
        .dir => 'd',
        .link => 'l',
        .fifo => 'p',
        .char => 'c',
        .block => 'b',
        .socket => 's',
        .file, .other => '-',
    };
    try t.out.print(t.a, "{c}{s} {d} 501 20 {d} Jan  1  1970 {s}", .{ kind, bits, f.s.links, f.s.size, f.name });
    if (kind == 'l') {
        var buffer: [4096]u8 = undefined;
        const n = c.readlink(
            tool.z(t.a, if (dir.len == 0) f.name else try tool.join(t.a, dir, f.name)),
            &buffer,
            buffer.len,
        );
        if (n >= 0) try t.out.print(t.a, " -> {s}", .{buffer[0..@intCast(n)]});
    }
    try t.out.add(t.a, "\n");
}

pub fn ls(t: *Tool) Error!u8 {
    const a = t.a;
    var all = false;
    var hidden = false;
    var dirs = false;
    var ids = false;
    var newest = false;
    var back = false;
    var deep = false;
    var follow = false;
    var long = false;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'l' => long = true,
        'a' => all = true,
        'A' => hidden = true,
        'd' => dirs = true,
        'i' => ids = true,
        't' => newest = true,
        'r' => back = true,
        'R' => deep = true,
        'L' => follow = true,
        '1', 'C' => {},
        else => return t.unsupported(no_option, .{x}),
    };
    var code: u8 = 0;
    var files: ArrayList(Seen) = .empty;
    var queue: ArrayList(Seen) = .empty;
    const names: []const S = if (l.left().len == 0) &.{"."} else l.left();
    for (names) |name| {
        const s = (if (long and !follow) null else tool.stat(a, name)) orelse tool.lstat(a, name) orelse {
            code = fault(t, name);
            continue;
        };
        try (if (s.kind == .dir and !dirs) &queue else &files).append(a, .{ .name = name, .s = s });
    }
    const Order = struct {
        fn less(newer: bool, x: Seen, y: Seen) bool {
            if (newer and x.s.mtime != y.s.mtime) return x.s.mtime > y.s.mtime;
            return mem.lessThan(u8, x.name, y.name);
        }

        fn show(tt: *Tool, list: []Seen, with: bool, dir: ?S, newer: bool, reverse: bool) Error!void {
            mem.sortUnstable(Seen, list, newer, less);
            if (reverse) mem.reverse(Seen, list);
            for (list) |f| {
                if (with) try tt.out.print(tt.a, "{d} ", .{f.s.ino});
                if (dir) |in| try row(tt, in, f) else try tt.out.print(tt.a, "{s}\n", .{f.name});
            }
        }
    };
    try Order.show(t, files.items, ids, if (long) "" else null, newest, back);
    mem.sortUnstable(Seen, queue.items, newest, Order.less);
    const titles = names.len > 1;
    var at: usize = 0;
    while (at < queue.items.len) : (at += 1) {
        const dir = queue.items[at].name;
        if (titles or at != 0) {
            try t.out.print(a, "{s}{s}:\n", .{ if (at != 0 or files.items.len != 0) "\n" else "", dir });
        }
        var list: ArrayList(Seen) = .empty;
        if (all) {
            for ([_]S{ ".", ".." }) |name| {
                try list.append(a, .{ .name = name, .s = tool.stat(a, try tool.join(a, dir, name)) orelse continue });
            }
        }
        for (tool.list(a, dir) catch {
            code = fault(t, dir);
            continue;
        }) |name| {
            if (name[0] == '.' and !all and !hidden) continue;
            const full = try tool.join(a, dir, name);
            const s = (if (follow) tool.stat(a, full) else tool.lstat(a, full)) orelse continue;
            try list.append(a, .{ .name = name, .s = s });
        }
        if (long) try t.out.add(a, "total 0\n");
        try Order.show(t, list.items, ids, if (long) dir else null, newest, back);
        if (deep) {
            var put = at + 1;
            for (list.items) |f| {
                if (f.s.kind == .dir and !eql(f.name, ".") and !eql(f.name, "..")) {
                    try queue.insert(a, put, .{ .name = try tool.join(a, dir, f.name), .s = f.s });
                    put += 1;
                }
            }
        }
    }
    return code;
}

const Find = union(enum) {
    name: S,
    path: S,
    type: u8,
    newer: tool.Status,
    empty,
    print,
    print0,
    prune,
    delete,
    yes,
    exec: struct { words: []const S, many: bool, files: *ArrayList(S) },
    not: *const Find,
    both: [2]*const Find,
    either: [2]*const Find,

    const Parser = struct {
        t: *Tool,
        args: []const S,
        at: usize = 0,
        acts: bool = false,
        most: usize = std.math.maxInt(usize),
        least: usize = 0,
        first_inside: bool = false,

        fn new(p: *Parser, f: Find) Error!*const Find {
            const to = try p.t.a.create(Find);
            to.* = f;
            return to;
        }

        fn any(p: *Parser) Error!*const Find {
            var l = try p.all();
            while (p.at < p.args.len and (eql(p.args[p.at], "-o") or eql(p.args[p.at], "-or"))) {
                p.at += 1;
                l = try p.new(.{ .either = .{ l, try p.all() } });
            }
            return l;
        }

        fn all(p: *Parser) Error!*const Find {
            var l = try p.one();
            while (p.at < p.args.len and
                !eql(p.args[p.at], "-o") and
                !eql(p.args[p.at], "-or") and
                !eql(p.args[p.at], ")"))
            {
                if (eql(p.args[p.at], "-a") or eql(p.args[p.at], "-and")) p.at += 1;
                l = try p.new(.{ .both = .{ l, try p.one() } });
            }
            return l;
        }

        fn value(p: *Parser) Error!S {
            if (p.at == p.args.len) return error.Usage;
            defer p.at += 1;
            return p.args[p.at];
        }

        fn one(p: *Parser) Error!*const Find {
            const w = try p.value();
            if (eql(w, "!") or eql(w, "-not")) return p.new(.{ .not = try p.one() });
            if (eql(w, "(")) {
                const l = try p.any();
                if (!eql(try p.value(), ")")) return error.Usage;
                return l;
            }
            if (eql(w, "-name")) return p.new(.{ .name = try p.value() });
            if (eql(w, "-path") or eql(w, "-wholename")) return p.new(.{ .path = try p.value() });
            if (eql(w, "-type")) return p.new(.{ .type = (try p.value())[0] });
            if (eql(w, "-empty")) return p.new(.empty);
            if (eql(w, "-prune")) return p.new(.prune);
            if (eql(w, "-depth")) {
                p.first_inside = true;
                return p.new(.yes);
            }
            if (eql(w, "-maxdepth") or eql(w, "-mindepth")) {
                const n = fmt.parseInt(usize, try p.value(), 10) catch return error.Usage;
                if (w[2] == 'a') p.most = n else p.least = n;
                return p.new(.yes);
            }
            if (eql(w, "-newer")) {
                const file = try p.value();
                return p.new(.{ .newer = tool.stat(p.t.a, file) orelse {
                    _ = fault(p.t, file);
                    return error.Usage;
                } });
            }
            if (eql(w, "-print") or eql(w, "-print0") or eql(w, "-delete")) {
                p.acts = true;
                if (w[1] == 'd') p.first_inside = true;
                return p.new(if (w[1] == 'd') .delete else if (w.len == 7) .print0 else .print);
            }
            if (eql(w, "-exec")) {
                p.acts = true;
                const start = p.at;
                while (true) {
                    const x = try p.value();
                    if (!eql(x, ";") and !(eql(x, "+") and eql(p.args[p.at - 2], "{}"))) continue;
                    const list = try p.t.a.create(ArrayList(S));
                    list.* = .empty;
                    return p.new(.{ .exec = .{
                        .words = p.args[start .. p.at - 1],
                        .many = eql(x, "+"),
                        .files = list,
                    } });
                }
            }
            return p.t.unsupported("{s}", .{w});
        }
    };

    const At = struct { t: *Tool, file: S, s: tool.Status, prune: *bool, code: *u8 };

    fn is(f: *const Find, at: At) Error!bool {
        const t = at.t;
        switch (f.*) {
            .yes => return true,
            .name => |p| return glob.match(p, if (at.file.len == 1) at.file else base(at.file)),
            .path => |p| return glob.match(p, at.file),
            .type => |x| return switch (x) {
                'd' => at.s.kind == .dir,
                'f' => at.s.kind == .file,
                'l' => at.s.kind == .link,
                else => t.unsupported("-type {c}", .{x}),
            },
            .newer => |s| return at.s.mtime > s.mtime,
            .empty => return if (at.s.kind == .dir)
                (tool.list(t.a, at.file) catch return false).len == 0
            else
                at.s.size == 0,
            .print => try t.out.print(t.a, "{s}\n", .{at.file}),
            .print0 => try t.out.print(t.a, "{s}\x00", .{at.file}),
            .prune => at.prune.* = true,
            .delete => if (!remove(t.a, at.file, false) and c.rmdir(tool.z(t.a, at.file)) != 0) {
                at.code.* = fault(t, at.file);
            },
            .exec => |e| {
                if (e.many) {
                    try e.files.append(t.a, at.file);
                    return true;
                }
                const words = try t.a.alloc(S, e.words.len);
                for (words, e.words) |*to, w| to.* = try mem.replaceOwned(u8, t.a, w, "{}", at.file);
                return try command(t, words) == 0;
            },
            .not => |x| return !try x.is(at),
            .both => |x| return try x[0].is(at) and try x[1].is(at),
            .either => |x| return try x[0].is(at) or try x[1].is(at),
        }
        return true;
    }

    fn ends(f: *const Find, t: *Tool, code: *u8) Error!void {
        switch (f.*) {
            .exec => |e| if (e.many and e.files.items.len != 0) {
                if (try command(t, try mem.concat(t.a, S, &.{ e.words[0 .. e.words.len - 1], e.files.items })) != 0) {
                    code.* = 1;
                }
            },
            .not => |x| try x.ends(t, code),
            .both, .either => |x| for (x) |one| try one.ends(t, code),
            else => {},
        }
    }

    fn walk(f: *const Find, p: *const Parser, file: S, depth: usize, print: bool, code: *u8) Error!void {
        const t = p.t;
        const s = tool.lstat(t.a, file) orelse {
            code.* = fault(t, file);
            return;
        };
        var prune = false;
        const at: At = .{ .t = t, .file = file, .s = s, .prune = &prune, .code = code };
        for (0..2) |turn| {
            if ((turn == 1) == p.first_inside) {
                if (depth >= p.least and try f.is(at) and print) try t.out.print(t.a, "{s}\n", .{file});
            } else if (s.kind == .dir and !prune and depth < p.most) {
                for (tool.list(t.a, file) catch {
                    code.* = fault(t, file);
                    continue;
                }) |name| try f.walk(p, try tool.join(t.a, file, name), depth + 1, print, code);
            }
        }
    }
};

pub fn find(t: *Tool) Error!u8 {
    var n: usize = 0;
    while (n < t.args.len and
        t.args[n].len != 0 and
        t.args[n][0] != '-' and
        t.args[n][0] != '!' and
        t.args[n][0] != '(')
    {
        n += 1;
    }
    var p: Find.Parser = .{ .t = t, .args = t.args[n..] };
    const f = if (p.args.len == 0) try p.new(.yes) else try p.any();
    if (p.at != p.args.len) return error.Usage;
    var code: u8 = 0;
    const roots: []const S = if (n == 0) &.{"."} else t.args[0..n];
    for (roots) |root| try f.walk(&p, root, 0, !p.acts, &code);
    try f.ends(t, &code);
    return code;
}

pub fn quoted(a: tool.A, words: []const S) Error!S {
    var out: ArrayList(u8) = .empty;
    for (words) |w| {
        try out.append(a, '\'');
        try out.appendSlice(a, try mem.replaceOwned(u8, a, w, "'", "'\\''"));
        try out.appendSlice(a, "' ");
    }
    return out.items;
}

fn command(t: *Tool, words: []const S) Error!u8 {
    const shell = t.shell orelse return t.unsupported("a command", .{});
    try t.out.flush();
    return shell(t, try quoted(t.a, words), null, null);
}

pub fn xargs(t: *Tool) Error!u8 {
    var most: usize = 5000;
    var zero = false;
    var put: ?S = null;
    var empty = true;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'n' => most = fmt.parseInt(usize, try l.value(), 10) catch return error.Usage,
        '0' => zero = true,
        'r' => empty = false,
        'I' => put = try l.value(),
        else => return t.unsupported(no_option, .{x}),
    };
    const text = try t.read("-") orelse return 1;
    var words: ArrayList(S) = .empty;
    if (zero or put != null) {
        var it = mem.tokenizeScalar(u8, text, if (zero) 0 else '\n');
        while (it.next()) |w| try words.append(t.a, w);
    } else {
        var i: usize = 0;
        while (true) {
            while (i < text.len and std.ascii.isWhitespace(text[i])) i += 1;
            if (i == text.len) break;
            var w: ArrayList(u8) = .empty;
            var quote: u8 = 0;
            while (i < text.len and (quote != 0 or !std.ascii.isWhitespace(text[i]))) : (i += 1) {
                const x = text[i];
                if (quote != 0) {
                    if (x == quote) quote = 0 else try w.append(t.a, x);
                } else if (x == '\'' or x == '"') quote = x else {
                    i += @intFromBool(x == '\\' and i + 1 < text.len);
                    try w.append(t.a, text[i]);
                }
            }
            try words.append(t.a, w.items);
        }
    }
    const words_: []const S = if (l.left().len == 0) &.{"echo"} else l.left();
    // As the Mac's and as GNU's `-r`: nothing in, nothing run.
    if (words.items.len == 0) return if (empty and put == null) @intFromBool(try command(t, words_) != 0) else 0;
    var code: u8 = 0;
    if (put) |mark| {
        for (words.items) |w| {
            const line = try t.a.alloc(S, words_.len);
            for (line, words_) |*to, x| to.* = try mem.replaceOwned(u8, t.a, x, mark, w);
            if (try command(t, line) != 0) code = 123;
        }
        return code;
    }
    var at: usize = 0;
    while (at < words.items.len) : (at += most) {
        if (try command(
            t,
            try mem.concat(t.a, S, &.{ words_, words.items[at..@min(at + most, words.items.len)] }),
        ) != 0) {
            code = 123;
        }
    }
    return code;
}
