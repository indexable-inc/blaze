//! The programs that read lines and write lines, and the small ones that only answer.
const std = @import("std");
const tool = @import("tool.zig");
const regex = @import("regex.zig");
const printf_ = @import("printf.zig");
const c = std.c;
const Tool = tool.Tool;
const S = tool.S;
const Error = tool.Error;
const eql = tool.eql;

/// One text of all the files, or of the standard input.
fn whole(t: *Tool, names: []const S, code: *u8) Error!S {
    if (names.len == 0) return try t.read("-") orelse {
        code.* = 1;
        return "";
    };
    var out: std.ArrayList(u8) = .empty;
    for (names) |name| try out.appendSlice(t.a, try t.read(name) orelse {
        code.* = 1;
        continue;
    });
    return out.items;
}

const Lines = struct {
    text: S,
    at: usize = 0,
    fn next(l: *Lines) ?S {
        if (l.at == l.text.len) return null;
        const end = std.mem.findScalarPos(u8, l.text, l.at, '\n') orelse l.text.len;
        defer l.at = @min(end + 1, l.text.len);
        return l.text[l.at..end];
    }
};

fn all(a: tool.A, text: S) Error![]S {
    var out: std.ArrayList(S) = .empty;
    var it: Lines = .{ .text = text };
    while (it.next()) |line| try out.append(a, line);
    return out.items;
}

pub fn cat(t: *Tool) Error!u8 {
    var number = false;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'n' => number = true,
        'u' => {},
        else => return t.unsupported("the option -{c}", .{x}),
    };
    var code: u8 = 0;
    const text = try whole(t, l.left(), &code);
    if (!number) {
        try t.out.add(t.a, text);
        return code;
    }
    for (try all(t.a, text), 1..) |line, i| try t.out.print(t.a, "{d: >6}\t{s}\n", .{ i, line });
    return code;
}

pub fn echo(t: *Tool) Error!u8 {
    var args = t.args;
    const end = args.len == 0 or !eql(args[0], "-n");
    if (!end) args = args[1..];
    for (args, 0..) |arg, i| {
        if (i != 0) try t.out.add(t.a, " ");
        try t.out.add(t.a, arg);
    }
    if (end) try t.out.add(t.a, "\n");
    return 0;
}

pub fn yes(_: *Tool) Error!u8 {
    return 0;
}

pub fn no(_: *Tool) Error!u8 {
    return 1;
}

/// The text of a `printf` format or of `%b`. `\c` ends all output.
pub fn escapes(a: tool.A, text: S, ended: *bool) Error!S {
    var out: std.ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < text.len) : (i += 1) {
        if (text[i] != '\\' or i + 1 == text.len) {
            try out.append(a, text[i]);
            continue;
        }
        i += 1;
        const x = text[i];
        if (x >= '0' and x <= '7') {
            var n: usize = 0;
            const end = @min(i + @as(usize, if (x == '0') 4 else 3), text.len);
            while (i < end and text[i] >= '0' and text[i] <= '7') : (i += 1) n = n * 8 + text[i] - '0';
            i -= 1;
            try out.append(a, @truncate(n));
        } else if (regex.control(x)) |real| try out.append(a, real) else switch (x) {
            '\\', '"', '\'' => try out.append(a, x),
            'b' => try out.append(a, 8),
            'c' => {
                ended.* = true;
                return out.items;
            },
            else => try out.appendSlice(a, &.{ '\\', x }),
        }
    }
    return out.items;
}

pub fn printf(t: *Tool) Error!u8 {
    const a = t.a;
    var words = t.args;
    if (words.len != 0 and eql(words[0], "--")) words = words[1..];
    if (words.len == 0) return error.Usage;
    var ended = false;
    var code: u8 = 0;
    const how = words[0];
    const args = try a.alloc(printf_.Arg, words.len - 1);
    for (args, words[1..]) |*to, w| to.* = .{ .text = w, .number = value(w) };
    var used: usize = 0;
    while (true) {
        const before = used;
        var i: usize = 0;
        while (i < how.len and !ended) {
            // Up to the next directive, so that what an escape gives is no directive.
            const end = std.mem.findScalarPos(u8, how, i, '%') orelse how.len;
            try t.out.add(a, try escapes(a, how[i..end], &ended));
            i = end;
            if (i == how.len or ended) break;
            if (i + 1 < how.len and how[i + 1] == '%') {
                try t.out.add(a, "%");
                i += 2;
                continue;
            }
            const kind = std.mem.findNonePos(u8, how, i + 1, "-+ #0123456789.*");
            if (kind == how.len) return t.unsupported("the format `{s}`", .{how});
            var out: std.ArrayList(u8) = .empty;
            if (how[kind.?] == 'b') {
                const text = if (used < args.len) try escapes(a, args[used].text, &ended) else "";
                used += 1;
                var one: usize = 0;
                const spec = try std.mem.concat(a, u8, &.{ how[i..kind.?], "s" });
                _ = try printf_.one(a, &out, spec, &.{.{ .text = text, .number = 0 }}, &one);
                i = kind.? + 1;
            } else {
                const at = used;
                i += printf_.one(a, &out, how[i..], args, &used) catch |err| return if (err == error.Unsupported) t.unsupported("the format `{s}`", .{how}) else err;
                if (std.mem.findScalar(u8, "sc", how[kind.?]) == null and at < args.len and !good(args[at].text)) {
                    t.say("{s}: expected numeric value", .{args[at].text});
                    code = 1;
                }
            }
            try t.out.add(a, out.items);
        }
        if (ended or used >= args.len or used == before) return code;
    }
}

fn good(w: S) bool {
    if (w.len == 0 or w[0] == '\'' or w[0] == '"') return true;
    _ = std.fmt.parseInt(i64, std.mem.trim(u8, w, " \t"), 0) catch {
        _ = std.fmt.parseFloat(f64, w) catch return false;
    };
    return true;
}

fn value(w: S) f64 {
    if (w.len > 1 and (w[0] == '\'' or w[0] == '"')) return @floatFromInt(w[1]);
    const trimmed = std.mem.trim(u8, w, " \t");
    const octal = trimmed.len > 1 and trimmed[0] == '0' and std.ascii.isDigit(trimmed[1]);
    if (std.fmt.parseInt(i64, trimmed, if (octal) 8 else 0)) |n| return @floatFromInt(n) else |_| {}
    if (std.fmt.parseFloat(f64, trimmed)) |n| return n else |_| {}
    var n: usize = 0;
    while (n < trimmed.len and std.ascii.isDigit(trimmed[n])) n += 1;
    return @floatFromInt(std.fmt.parseInt(i64, trimmed[0..n], 10) catch 0);
}

/// `test` and `[`. Without a fault its answer is a status of 0 or 1.
pub fn condition(t: *Tool) Error!u8 {
    var args = t.args;
    if (eql(t.name, "[")) {
        if (args.len == 0 or !eql(args[args.len - 1], "]")) {
            t.say("missing ]", .{});
            return 2;
        }
        args = args[0 .. args.len - 1];
    }
    var p: Condition = .{ .t = t, .args = args };
    const good_ = p.start() catch |err| {
        if (err != error.Usage) return err;
        t.say("bad expression", .{});
        return 2;
    };
    return @intFromBool(!good_);
}

const Condition = struct {
    t: *Tool,
    args: []const S,
    at: usize = 0,

    const unary = "bcdefghknprstuwxzLS";
    const binary = [_]S{ "=", "==", "!=", "<", ">", "-eq", "-ne", "-lt", "-le", "-gt", "-ge", "-nt", "-ot", "-ef" };

    fn isBinary(w: S) bool {
        for (binary) |b| if (eql(b, w)) return true;
        return false;
    }

    /// POSIX says what up to four words mean. Only more are read as an expression.
    fn start(p: *Condition) Error!bool {
        const w = p.args;
        switch (w.len) {
            0 => return false,
            1 => return w[0].len != 0,
            2 => if (eql(w[0], "!")) return w[1].len == 0,
            3 => {
                if (isBinary(w[1])) return p.two(w[0], w[1], w[2]);
                if (eql(w[0], "!")) return !try p.rest(w[1..]);
                if (eql(w[0], "(") and eql(w[2], ")")) return w[1].len != 0;
            },
            4 => if (eql(w[0], "!")) return !try p.rest(w[1..]),
            else => {},
        }
        const v = try p.either();
        return if (p.at == w.len) v else error.Usage;
    }

    fn rest(p: *Condition, args: []const S) Error!bool {
        var q: Condition = .{ .t = p.t, .args = args };
        return q.start();
    }

    fn either(p: *Condition) Error!bool {
        var v = try p.both();
        while (p.at < p.args.len and eql(p.args[p.at], "-o")) {
            p.at += 1;
            const r = try p.both();
            v = v or r;
        }
        return v;
    }

    fn both(p: *Condition) Error!bool {
        var v = try p.one();
        while (p.at < p.args.len and eql(p.args[p.at], "-a")) {
            p.at += 1;
            const r = try p.one();
            v = v and r;
        }
        return v;
    }

    fn one(p: *Condition) Error!bool {
        const left = p.args[p.at..];
        if (left.len == 0) return error.Usage;
        if (left.len >= 3 and isBinary(left[1])) {
            p.at += 3;
            return p.two(left[0], left[1], left[2]);
        }
        if (eql(left[0], "!")) {
            p.at += 1;
            return !try p.one();
        }
        if (eql(left[0], "(")) {
            p.at += 1;
            const v = try p.either();
            if (p.at == p.args.len or !eql(p.args[p.at], ")")) return error.Usage;
            p.at += 1;
            return v;
        }
        if (left.len >= 2 and left[0].len == 2 and left[0][0] == '-' and std.mem.findScalar(u8, unary, left[0][1]) != null) {
            p.at += 2;
            return p.file(left[0][1], left[1]);
        }
        p.at += 1;
        return left[0].len != 0;
    }

    fn file(p: *Condition, op: u8, w: S) Error!bool {
        const a = p.t.a;
        switch (op) {
            'n' => return w.len != 0,
            'z' => return w.len == 0,
            't' => return c.isatty(std.fmt.parseInt(c_int, w, 10) catch return error.Usage) == 1,
            'h', 'L' => return if (tool.lstat(a, w)) |s| tool.isLink(s) else false,
            'r' => return w.len != 0 and c.access(tool.z(a, w), 4) == 0,
            'w' => return w.len != 0 and c.access(tool.z(a, w), 2) == 0,
            'x' => return w.len != 0 and c.access(tool.z(a, w), 1) == 0,
            else => {},
        }
        const s = tool.stat(a, w) orelse return false;
        const kind = s.mode & c.S.IFMT;
        return switch (op) {
            'e' => true,
            'f' => kind == c.S.IFREG,
            'd' => kind == c.S.IFDIR,
            's' => s.size > 0,
            'p' => kind == c.S.IFIFO,
            'b' => kind == c.S.IFBLK,
            'c' => kind == c.S.IFCHR,
            'S' => kind == c.S.IFSOCK,
            'u' => s.mode & 0o4000 != 0,
            'g' => s.mode & 0o2000 != 0,
            'k' => s.mode & 0o1000 != 0,
            else => error.Usage,
        };
    }

    fn number(p: *Condition, w: S) Error!i64 {
        return std.fmt.parseInt(i64, std.mem.trim(u8, w, " \t\n"), 10) catch {
            p.t.say("{s}: integer expression expected", .{w});
            return error.Usage;
        };
    }

    fn two(p: *Condition, l: S, op: S, r: S) Error!bool {
        if (op[0] == '=') return eql(l, r);
        if (op[0] == '!') return !eql(l, r);
        if (op[0] == '<') return std.mem.lessThan(u8, l, r);
        if (op[0] == '>') return std.mem.lessThan(u8, r, l);
        const kind = op[1..];
        if (eql(kind, "nt") or eql(kind, "ot") or eql(kind, "ef")) {
            const x = tool.stat(p.t.a, l);
            const y = tool.stat(p.t.a, r);
            if (kind[0] == 'e') return x != null and y != null and x.?.ino == y.?.ino and x.?.dev == y.?.dev;
            const newer, const older = if (kind[0] == 'n') .{ x, y } else .{ y, x };
            if (newer == null) return false;
            if (older == null) return true;
            const m = newer.?.mtime();
            const n = older.?.mtime();
            return m.sec > n.sec or m.sec == n.sec and m.nsec > n.nsec;
        }
        const x = try p.number(l);
        const y = try p.number(r);
        return if (eql(kind, "eq")) x == y else if (eql(kind, "ne")) x != y else if (eql(kind, "lt")) x < y else if (eql(kind, "le")) x <= y else if (eql(kind, "gt")) x > y else x >= y;
    }
};

pub fn expr(t: *Tool) Error!u8 {
    var p: Expr = .{ .t = t, .args = if (t.args.len != 0 and eql(t.args[0], "--")) t.args[1..] else t.args };
    const v = p.level(0) catch |err| {
        if (err != error.Usage) return err;
        t.say("syntax error", .{});
        return 2;
    };
    if (p.at != p.args.len) {
        t.say("syntax error", .{});
        return 2;
    }
    try t.out.print(t.a, "{s}\n", .{v});
    return @intFromBool(Expr.zero(v));
}

const Expr = struct {
    t: *Tool,
    args: []const S,
    at: usize = 0,

    const levels = [_][]const S{ &.{"|"}, &.{"&"}, &.{ "=", "==", "!=", "<", "<=", ">", ">=" }, &.{ "+", "-" }, &.{ "*", "/", "%" }, &.{":"} };

    fn zero(v: S) bool {
        return v.len == 0 or (std.fmt.parseInt(i64, v, 10) catch 1) == 0;
    }

    fn level(p: *Expr, n: usize) Error!S {
        if (n == levels.len) return p.one();
        var l = try p.level(n + 1);
        again: while (p.at < p.args.len) {
            const op = p.args[p.at];
            for (levels[n]) |x| {
                if (!eql(x, op)) continue;
                p.at += 1;
                l = try p.apply(n, op, l, try p.level(n + 1));
                continue :again;
            }
            break;
        }
        return l;
    }

    fn one(p: *Expr) Error!S {
        if (p.at == p.args.len) return error.Usage;
        const w = p.args[p.at];
        p.at += 1;
        if (!eql(w, "(")) return w;
        const v = try p.level(0);
        if (p.at == p.args.len or !eql(p.args[p.at], ")")) return error.Usage;
        p.at += 1;
        return v;
    }

    fn apply(p: *Expr, n: usize, op: S, l: S, r: S) Error!S {
        const a = p.t.a;
        if (n == 0) return if (!zero(l)) l else if (r.len != 0) r else "0";
        if (n == 1) return if (zero(l) or zero(r)) "0" else l;
        if (n == 5) {
            const re = regex.compile(a, r, .{}) catch |err| return if (err == error.InvalidRegex) error.Usage else err;
            var caps: [10]?regex.Span = @splat(null);
            // It matches from the start of the text only.
            const found = try re.search(a, l, 0, true, &caps) and caps[0].?.from == 0;
            if (re.groups > 1) return if (found and caps[1] != null) l[caps[1].?.from..caps[1].?.to] else "";
            return std.fmt.allocPrint(a, "{d}", .{if (found) caps[0].?.to else 0});
        }
        const x = std.fmt.parseInt(i64, l, 10) catch null;
        const y = std.fmt.parseInt(i64, r, 10) catch null;
        if (n == 2) {
            const order = if (x != null and y != null) std.math.order(x.?, y.?) else std.mem.order(u8, l, r);
            const good_ = if (op[0] == '=') order == .eq else if (op[0] == '!') order != .eq else if (op[0] == '<') order == .lt or op.len == 2 and order == .eq else order == .gt or op.len == 2 and order == .eq;
            return if (good_) "1" else "0";
        }
        if (x == null or y == null) {
            p.t.say("not a decimal number: '{s}'", .{if (x == null) l else r});
            return error.Usage;
        }
        if ((op[0] == '/' or op[0] == '%') and y.? == 0) return error.Usage;
        return std.fmt.allocPrint(a, "{d}", .{switch (op[0]) {
            '+' => x.? +% y.?,
            '-' => x.? -% y.?,
            '*' => x.? *% y.?,
            '/' => @divTrunc(x.?, y.?),
            else => @rem(x.?, y.?),
        }});
    }
};

pub fn basename(t: *Tool) Error!u8 {
    const args = if (t.args.len != 0 and eql(t.args[0], "--")) t.args[1..] else t.args;
    if (args.len == 0 or args.len > 2) return error.Usage;
    const trimmed = std.mem.trimEnd(u8, args[0], "/");
    var name: S = if (trimmed.len == 0) args[0][0..@min(1, args[0].len)] else trimmed[if (std.mem.findScalarLast(u8, trimmed, '/')) |i| i + 1 else 0..];
    if (args.len == 2 and name.len > args[1].len and std.mem.endsWith(u8, name, args[1])) name = name[0 .. name.len - args[1].len];
    try t.out.print(t.a, "{s}\n", .{name});
    return 0;
}

pub fn dirname(t: *Tool) Error!u8 {
    const args = if (t.args.len != 0 and eql(t.args[0], "--")) t.args[1..] else t.args;
    if (args.len == 0) return error.Usage;
    for (args) |arg| {
        const trimmed = std.mem.trimEnd(u8, arg, "/");
        const dir: S = if (trimmed.len == 0) (if (arg.len == 0) "." else "/") else if (std.mem.findScalarLast(u8, trimmed, '/')) |i| blk: {
            const up = std.mem.trimEnd(u8, trimmed[0..i], "/");
            break :blk if (up.len == 0) "/" else up;
        } else ".";
        try t.out.print(t.a, "{s}\n", .{dir});
    }
    return 0;
}

pub fn pwd(t: *Tool) Error!u8 {
    var buffer: [4096]u8 = undefined;
    const p = c.getcwd(&buffer, buffer.len) orelse return 1;
    try t.out.print(t.a, "{s}\n", .{std.mem.span(@as([*:0]u8, @ptrCast(p)))});
    return 0;
}

const Key = struct { from: usize = 1, from_char: usize = 1, to: ?usize = null, number: bool = false, back: bool = false, fold: bool = false, blanks: bool = false };

const Sort = struct {
    keys: []const Key,
    by: ?u8,
    whole: Key,

    fn part(s: Sort, k: Key, line: S) S {
        const from = @min(s.field(line, k.from) + k.from_char - 1, line.len);
        const to = if (k.to) |n| @max(from, s.end(line, n)) else line.len;
        const text = line[from..to];
        return if (k.blanks) std.mem.trimStart(u8, text, " \t") else text;
    }

    /// Without `-t` a field begins with the blanks before it.
    fn field(s: Sort, line: S, n: usize) usize {
        var i: usize = 0;
        for (1..n) |_| {
            if (s.by) |b| {
                i = (std.mem.findScalarPos(u8, line, i, b) orelse return line.len) + 1;
            } else {
                while (i < line.len and std.ascii.isWhitespace(line[i])) i += 1;
                while (i < line.len and !std.ascii.isWhitespace(line[i])) i += 1;
            }
        }
        return i;
    }

    fn end(s: Sort, line: S, n: usize) usize {
        const start = s.field(line, n + 1);
        return if (s.by != null and start != line.len) start - 1 else if (s.by != null and std.mem.endsWith(u8, line, &.{s.by.?}) and s.field(line, n + 1) == line.len and s.field(line, n) < line.len) line.len - @intFromBool(std.mem.count(u8, line, &.{s.by.?}) >= n) else start;
    }

    fn compare(k: Key, x: S, y: S) std.math.Order {
        const o = if (k.number) std.math.order(leading(x), leading(y)) else if (k.fold) std.ascii.orderIgnoreCase(x, y) else std.mem.order(u8, x, y);
        return if (k.back) o.invert() else o;
    }

    fn leading(text: S) f64 {
        const s = std.mem.trimStart(u8, text, " \t");
        var i: usize = @intFromBool(s.len != 0 and s[0] == '-');
        while (i < s.len and (std.ascii.isDigit(s[i]) or s[i] == '.')) i += 1;
        return std.fmt.parseFloat(f64, s[0..i]) catch 0;
    }

    fn order(s: Sort, x: S, y: S) std.math.Order {
        for (s.keys) |k| {
            const o = compare(k, s.part(k, x), s.part(k, y));
            if (o != .eq) return o;
        }
        return if (s.keys.len == 0) compare(s.whole, x, y) else .eq;
    }

    fn less(s: Sort, x: S, y: S) bool {
        const o = s.order(x, y);
        if (o != .eq) return o == .lt;
        const plain = std.mem.order(u8, x, y);
        return if (s.whole.back) plain == .gt else plain == .lt;
    }
};

pub fn sort(t: *Tool) Error!u8 {
    var s: Sort = .{ .keys = &.{}, .by = null, .whole = .{} };
    var keys: std.ArrayList(Key) = .empty;
    var once = false;
    var check = false;
    var to: ?S = null;
    var files: std.ArrayList(S) = .empty;
    var rest = t.args;
    while (rest.len != 0) {
        var l: tool.Letters = .{ .args = rest };
        while (l.next()) |x| switch (x) {
            'u' => once = true,
            'r' => s.whole.back = true,
            'n', 'g' => s.whole.number = true,
            'f' => s.whole.fold = true,
            'b' => s.whole.blanks = true,
            's', 'm' => {},
            'c' => check = true,
            't' => s.by = (try l.value())[0],
            'o' => to = try l.value(),
            'k' => {
                var k: Key = .{};
                const text = try l.value();
                var i: usize = 0;
                k.from = digits(text, &i) orelse return error.Usage;
                if (i < text.len and text[i] == '.') {
                    i += 1;
                    k.from_char = digits(text, &i) orelse return error.Usage;
                }
                while (i < text.len) : (i += 1) switch (text[i]) {
                    'n', 'g' => k.number = true,
                    'r' => k.back = true,
                    'f' => k.fold = true,
                    'b' => k.blanks = true,
                    ',' => {
                        i += 1;
                        k.to = digits(text, &i) orelse return error.Usage;
                        if (i < text.len and text[i] == '.') return t.unsupported("the key {s}", .{text});
                        i -= 1;
                    },
                    else => return t.unsupported("the key {s}", .{text}),
                };
                try keys.append(t.a, k);
            },
            else => return t.unsupported("the option -{c}", .{x}),
        };
        rest = l.left();
        if (rest.len == 0) break;
        try files.append(t.a, rest[0]);
        rest = rest[1..];
    }
    for (keys.items) |*k| if (!k.number and !k.back and !k.fold) {
        k.number = s.whole.number;
        k.back = s.whole.back;
        k.fold = s.whole.fold;
    };
    s.keys = keys.items;
    var code: u8 = 0;
    // A file without a newline at its end still ends its line.
    var lines: std.ArrayList(S) = .empty;
    if (files.items.len == 0) try files.append(t.a, "-");
    for (files.items) |file| try lines.appendSlice(t.a, try all(t.a, try t.read(file) orelse return 2));
    if (check) {
        for (1..@max(1, lines.items.len)) |i| if (s.less(lines.items[i], lines.items[i - 1])) return 1;
        return 0;
    }
    std.mem.sort(S, lines.items, s, Sort.less);
    var out: tool.Out = .{ .fd = null };
    var last: ?S = null;
    for (lines.items) |line| {
        if (once) if (last) |old| if (s.order(old, line) == .eq) continue;
        last = line;
        try out.add(t.a, line);
        try out.add(t.a, "\n");
    }
    if (to) |name| code = try save(t, name, out.text.items) else try t.out.add(t.a, out.text.items);
    return code;
}

fn save(t: *Tool, name: S, text: S) Error!u8 {
    const fd = tool.open(t.a, name, .{ .ACCMODE = .WRONLY, .CREAT = true, .TRUNC = true }) orelse {
        t.say("{s}: {s}", .{ name, tool.reason() });
        return 1;
    };
    defer _ = c.close(fd);
    try tool.put(fd, text);
    return 0;
}

fn digits(text: S, i: *usize) ?usize {
    const start = i.*;
    while (i.* < text.len and std.ascii.isDigit(text[i.*])) i.* += 1;
    return std.fmt.parseInt(usize, text[start..i.*], 10) catch null;
}

pub fn uniq(t: *Tool) Error!u8 {
    var o: enum { all, twice, single } = .all;
    var count = false;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'c' => count = true,
        'd' => o = .twice,
        'u' => o = .single,
        else => return t.unsupported("the option -{c}", .{x}),
    };
    var code: u8 = 0;
    const lines = try all(t.a, try whole(t, l.left(), &code));
    var i: usize = 0;
    while (i < lines.len) {
        var j = i + 1;
        while (j < lines.len and eql(lines[i], lines[j])) j += 1;
        const show = o == .all or (o == .twice) == (j - i > 1);
        if (show) if (count) try t.out.print(t.a, "{d: >4} {s}\n", .{ j - i, lines[i] }) else try t.out.print(t.a, "{s}\n", .{lines[i]});
        i = j;
    }
    return code;
}

fn ends(t: *Tool, comptime first: bool) Error!u8 {
    var n: usize = 10;
    var bytes = false;
    var from_start = false;
    var quiet = false;
    var args = t.args;
    if (args.len != 0 and args[0].len > 1 and args[0][0] == '-' and std.ascii.isDigit(args[0][1])) {
        n = std.fmt.parseInt(usize, args[0][1..], 10) catch return error.Usage;
        args = args[1..];
    }
    var l: tool.Letters = .{ .args = args };
    while (l.next()) |x| switch (x) {
        'n', 'c' => {
            bytes = x == 'c';
            const v = try l.value();
            from_start = !first and v[0] == '+';
            n = std.fmt.parseInt(usize, std.mem.trimStart(u8, v, "+-"), 10) catch return error.Usage;
            if (first and v[0] == '-') return t.unsupported("a negative count", .{});
        },
        'q' => quiet = true,
        else => return t.unsupported("the option -{c}", .{x}),
    };
    var code: u8 = 0;
    const names: []const S = if (l.left().len == 0) &.{"-"} else l.left();
    for (names, 0..) |name, at| {
        const text = try t.read(name) orelse {
            code = 1;
            continue;
        };
        if (names.len > 1 and !quiet) try t.out.print(t.a, "{s}==> {s} <==\n", .{ if (at == 0) "" else "\n", name });
        if (bytes) {
            try t.out.add(t.a, if (first) text[0..@min(n, text.len)] else if (from_start) text[@min(n -| 1, text.len)..] else text[text.len -| n..]);
            continue;
        }
        const forward = first or from_start;
        if (forward) {
            var i: usize = 0;
            for (0..if (first) n else n -| 1) |_| i = (std.mem.findScalarPos(u8, text, i, '\n') orelse {
                i = text.len;
                break;
            }) + 1;
            try t.out.add(t.a, if (first) text[0..i] else text[i..]);
        } else {
            var i: usize = text.len;
            if (n != 0 and std.mem.endsWith(u8, text, "\n")) i -= 1;
            for (0..n) |_| i = std.mem.findScalarLast(u8, text[0..i], '\n') orelse break else {
                // Behind the newline before the first of them.
                if (n != 0) i += 1;
                try t.out.add(t.a, text[i..]);
                continue;
            }
            i = 0;
            try t.out.add(t.a, text[i..]);
        }
    }
    return code;
}

pub fn head(t: *Tool) Error!u8 {
    return ends(t, true);
}

pub fn tail(t: *Tool) Error!u8 {
    return ends(t, false);
}

pub fn wc(t: *Tool) Error!u8 {
    var which: [3]bool = @splat(false);
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| which[
        switch (x) {
            'l' => 0,
            'w' => 1,
            'c', 'm' => 2,
            else => return t.unsupported("the option -{c}", .{x}),
        }
    ] = true;
    if (!which[0] and !which[1] and !which[2]) which = @splat(true);
    var code: u8 = 0;
    var total: [3]usize = @splat(0);
    const names: []const S = if (l.left().len == 0) &.{""} else l.left();
    for (names) |name| {
        const text = try t.read(if (name.len == 0) "-" else name) orelse {
            code = 1;
            continue;
        };
        var counts: [3]usize = .{ std.mem.count(u8, text, "\n"), 0, text.len };
        var it = std.mem.tokenizeAny(u8, text, " \t\n\r\x0b\x0c");
        while (it.next()) |_| counts[1] += 1;
        for (counts, which, &total) |n, show, *sum| {
            sum.* += n;
            if (show) try t.out.print(t.a, "{d: >8}", .{n});
        }
        try t.out.print(t.a, "{s}{s}\n", .{ if (name.len == 0) "" else " ", name });
    }
    if (names.len > 1) {
        for (total, which) |n, show| if (show) try t.out.print(t.a, "{d: >8}", .{n});
        try t.out.add(t.a, " total\n");
    }
    return code;
}

pub fn cut(t: *Tool) Error!u8 {
    var by: u8 = '\t';
    var list: ?S = null;
    var fields = false;
    var only = false;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'd' => by = (try l.value())[0],
        'f', 'c', 'b' => {
            fields = x == 'f';
            list = try l.value();
        },
        's' => only = true,
        else => return t.unsupported("the option -{c}", .{x}),
    };
    var ranges: std.ArrayList([2]usize) = .empty;
    var it = std.mem.tokenizeAny(u8, list orelse return error.Usage, ", ");
    while (it.next()) |part| {
        const dash = std.mem.findScalar(u8, part, '-');
        const from = if (dash == 0) 1 else std.fmt.parseInt(usize, part[0 .. dash orelse part.len], 10) catch return error.Usage;
        const to = if (dash) |i| (if (i + 1 == part.len) std.math.maxInt(usize) else std.fmt.parseInt(usize, part[i + 1 ..], 10) catch return error.Usage) else from;
        try ranges.append(t.a, .{ from, to });
    }
    const Pick = struct {
        fn has(r: []const [2]usize, n: usize) bool {
            for (r) |one| if (n >= one[0] and n <= one[1]) return true;
            return false;
        }
    };
    var code: u8 = 0;
    for (try all(t.a, try whole(t, l.left(), &code))) |line| {
        if (!fields) {
            for (line, 1..) |x, i| if (Pick.has(ranges.items, i)) try t.out.add(t.a, &.{x});
        } else if (std.mem.findScalar(u8, line, by) == null) {
            if (only) continue;
            try t.out.add(t.a, line);
        } else {
            var parts = std.mem.splitScalar(u8, line, by);
            var n: usize = 1;
            var first = true;
            while (parts.next()) |part| : (n += 1) if (Pick.has(ranges.items, n)) {
                if (!first) try t.out.add(t.a, &.{by});
                first = false;
                try t.out.add(t.a, part);
            };
        }
        try t.out.add(t.a, "\n");
    }
    return code;
}

fn letters(t: *Tool, text: S) Error!S {
    var out: std.ArrayList(u8) = .empty;
    var i: usize = 0;
    while (i < text.len) {
        if (std.mem.startsWith(u8, text[i..], "[:")) if (std.mem.findPos(u8, text, i, ":]")) |end| {
            for (0..256) |x| if (try regex.member(text[i + 2 .. end], @intCast(x))) try out.append(t.a, @intCast(x));
            i = end + 2;
            continue;
        };
        if (std.mem.startsWith(u8, text[i..], "[=")) return t.unsupported("the class in {s}", .{text});
        const from = letter(text, &i);
        if (i + 1 < text.len and text[i] == '-') {
            i += 1;
            const to = letter(text, &i);
            if (to < from) return error.Usage;
            for (from..@as(usize, to) + 1) |x| try out.append(t.a, @intCast(x));
        } else try out.append(t.a, from);
    }
    return out.items;
}

fn letter(text: S, i: *usize) u8 {
    const x = text[i.*];
    i.* += 1;
    if (x != '\\' or i.* == text.len) return x;
    const y = text[i.*];
    if (y >= '0' and y <= '7') {
        var n: usize = 0;
        const end = @min(i.* + 3, text.len);
        while (i.* < end and text[i.*] >= '0' and text[i.*] <= '7') : (i.* += 1) n = n * 8 + text[i.*] - '0';
        return @truncate(n);
    }
    i.* += 1;
    return regex.control(y) orelse if (y == 'b') 8 else y;
}

pub fn tr(t: *Tool) Error!u8 {
    var other = false;
    var drop = false;
    var squeeze = false;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'c', 'C' => other = true,
        'd' => drop = true,
        's' => squeeze = true,
        else => return t.unsupported("the option -{c}", .{x}),
    };
    const sets = l.left();
    if (sets.len == 0 or sets.len > 2 or (sets.len == 1 and !drop and !squeeze)) return error.Usage;
    var from = try letters(t, sets[0]);
    if (other) {
        var out: std.ArrayList(u8) = .empty;
        for (0..256) |x| if (std.mem.findScalar(u8, from, @intCast(x)) == null) try out.append(t.a, @intCast(x));
        from = out.items;
    }
    const to = if (sets.len == 2) try letters(t, sets[1]) else "";
    var map: [256]u8 = undefined;
    var gone: [256]bool = @splat(false);
    for (&map, 0..) |*m, i| m.* = @intCast(i);
    var twice: [256]bool = @splat(false);
    if (drop) {
        for (from) |x| gone[x] = true;
    } else if (to.len != 0) for (from, 0..) |x, i| {
        // The first of two mentions counts.
        if (std.mem.findScalar(u8, from[0..i], x) != null and !other) continue;
        map[x] = to[@min(i, to.len - 1)];
    };
    if (squeeze) for (if (to.len != 0) to else from) |x| {
        twice[x] = true;
    };
    const text = try t.read("-") orelse return 1;
    const out = try t.a.alloc(u8, text.len);
    var n: usize = 0;
    var last: ?u8 = null;
    for (text) |x| {
        if (gone[x]) continue;
        const y = map[x];
        if (twice[y] and last == y) continue;
        last = y;
        out[n] = y;
        n += 1;
    }
    try t.out.add(t.a, out[0..n]);
    return 0;
}

pub fn grep(t: *Tool) Error!u8 {
    const a = t.a;
    var o: struct { fixed: bool = false, extended: bool = false, fold: bool = false, not: bool = false, count: bool = false, quiet: bool = false, number: bool = false, names: bool = false, no_name: bool = false, name: bool = false, word: bool = false, line: bool = false, only: bool = false, silent: bool = false, deep: bool = false, without: bool = false, most: usize = std.math.maxInt(usize) } = .{};
    if (eql(t.name, "egrep")) o.extended = true;
    if (eql(t.name, "fgrep")) o.fixed = true;
    var patterns: std.ArrayList(S) = .empty;
    var files: std.ArrayList(S) = .empty;
    var asked = false;
    var rest = t.args;
    while (rest.len != 0) {
        if (std.mem.startsWith(u8, rest[0], "--") and rest[0].len > 2) return t.unsupported("the option {s}", .{rest[0]});
        const stop = eql(rest[0], "--");
        var l: tool.Letters = .{ .args = rest };
        while (l.next()) |x| switch (x) {
            'e', 'f' => {
                const v = try l.value();
                asked = true;
                const text = if (x == 'e') v else std.mem.trimEnd(u8, try t.read(v) orelse return 2, "\n");
                if (x == 'f' and text.len == 0) continue;
                var it = std.mem.splitScalar(u8, text, '\n');
                while (it.next()) |p| try patterns.append(a, p);
            },
            'E' => o.extended = true,
            'F' => o.fixed = true,
            'G' => {},
            'i', 'y' => o.fold = true,
            'v' => o.not = true,
            'c' => o.count = true,
            'q' => o.quiet = true,
            'n' => o.number = true,
            'l' => o.names = true,
            'L' => o.without = true,
            'h' => o.no_name = true,
            'H' => o.name = true,
            'w' => o.word = true,
            'x' => o.line = true,
            'o' => o.only = true,
            's' => o.silent = true,
            'r', 'R' => o.deep = true,
            'a', 'U' => {},
            'm' => o.most = std.fmt.parseInt(usize, try l.value(), 10) catch return error.Usage,
            else => return t.unsupported("the option -{c}", .{x}),
        };
        rest = l.left();
        if (stop) {
            try files.appendSlice(a, rest);
            break;
        }
        if (rest.len == 0) break;
        try files.append(a, rest[0]);
        rest = rest[1..];
    }
    if (!asked) {
        if (files.items.len == 0) return error.Usage;
        var it = std.mem.splitScalar(u8, files.orderedRemove(0), '\n');
        while (it.next()) |p| try patterns.append(a, p);
    }
    const res = try a.alloc(regex.Regex, if (o.fixed) 0 else patterns.items.len);
    for (res, patterns.items[0..res.len]) |*re, p| re.* = regex.compile(a, p, .{ .extended = o.extended, .fold = o.fold, .escapes = .none }) catch |err| {
        if (err != error.InvalidRegex) return err;
        t.say("bad pattern `{s}`", .{p});
        return 2;
    };
    if (files.items.len == 0) try files.append(a, if (o.deep) "." else "-");
    var many = files.items.len > 1 or o.deep;
    if (o.name) many = true;
    if (o.no_name) many = false;
    if (o.deep) {
        var i: usize = 0;
        while (i < files.items.len) {
            const dir = files.items[i];
            const s = tool.stat(a, dir) orelse {
                i += 1;
                continue;
            };
            if (!tool.isDir(s)) {
                i += 1;
                continue;
            }
            const names = tool.list(a, dir) catch &.{};
            const full = try a.alloc(S, names.len);
            for (full, names) |*to, name| to.* = try tool.join(a, dir, name);
            try files.replaceRange(a, i, 1, full);
        }
    }
    var code: u8 = 1;
    var bad = false;
    for (files.items) |file| {
        const text = (if (o.silent and !eql(file, "-") and tool.stat(a, file) == null) null else try t.read(file)) orelse {
            bad = true;
            continue;
        };
        const name = if (eql(file, "-")) "(standard input)" else file;
        var n: usize = 0;
        for (try all(a, text), 1..) |line, at| {
            if (n == o.most) break;
            var from: usize = 0;
            var some = false;
            while (try find(a, res, patterns.items, line, from, o.fold, o.word, o.line)) |span| {
                some = true;
                if (!o.only or o.not or o.count or o.names or o.quiet) break;
                if (span.to > span.from) {
                    if (many) try t.out.print(a, "{s}:", .{name});
                    if (o.number) try t.out.print(a, "{d}:", .{at});
                    try t.out.print(a, "{s}\n", .{line[span.from..span.to]});
                }
                from = @max(span.to, span.from + 1);
                if (from > line.len) break;
            }
            if (some == o.not) continue;
            n += 1;
            code = 0;
            if (o.quiet) return 0;
            if (o.names or o.without) break;
            if (o.count or o.only) continue;
            if (many) try t.out.print(a, "{s}:", .{name});
            if (o.number) try t.out.print(a, "{d}:", .{at});
            try t.out.print(a, "{s}\n", .{line});
        }
        if (o.count) {
            if (many) try t.out.print(a, "{s}:", .{name});
            try t.out.print(a, "{d}\n", .{n});
        }
        if (o.names and n != 0 or o.without and n == 0) try t.out.print(a, "{s}\n", .{name});
    }
    return if (bad) 2 else code;
}

fn find(a: tool.A, res: []const regex.Regex, texts: []const S, line: S, from: usize, fold: bool, word: bool, all_: bool) Error!?regex.Span {
    var best: ?regex.Span = null;
    for (0..texts.len) |i| {
        var at = from;
        while (at <= line.len) {
            var caps: [1]?regex.Span = undefined;
            const span: regex.Span = if (res.len != 0) blk: {
                if (!try res[i].search(a, line, at, true, &caps)) break;
                break :blk caps[0].?;
            } else blk: {
                const p = texts[i];
                const start = (if (fold) std.ascii.findIgnoreCasePos(line, at, p) else std.mem.findPos(u8, line, at, p)) orelse break;
                break :blk .{ .from = start, .to = start + p.len };
            };
            const good_ = (!all_ or span.from == 0 and span.to == line.len) and
                (!word or (span.from == 0 or !isWord(line[span.from - 1])) and (span.to == line.len or !isWord(line[span.to])));
            if (good_) {
                if (best == null or span.from < best.?.from or span.from == best.?.from and span.to > best.?.to) best = span;
                break;
            }
            at = span.from + 1;
        }
    }
    return best;
}

fn isWord(x: u8) bool {
    return std.ascii.isAlphanumeric(x) or x == '_';
}

pub fn cmp(t: *Tool) Error!u8 {
    var quiet = false;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| if (x == 's') {
        quiet = true;
    } else return t.unsupported("the option -{c}", .{x});
    if (l.left().len != 2) return error.Usage;
    if (quiet) for (l.left()) |name| if (!eql(name, "-") and tool.stat(t.a, name) == null) return 2;
    const x = try t.read(l.left()[0]) orelse return 2;
    const y = try t.read(l.left()[1]) orelse return 2;
    if (eql(x, y)) return 0;
    if (quiet) return 1;
    const n = std.mem.findDiff(u8, x, y).?;
    if (n == @min(x.len, y.len)) {
        try tool.put(2, try std.fmt.allocPrint(t.a, "cmp: EOF on {s}\n", .{l.left()[@intFromBool(y.len < x.len)]}));
    } else try t.out.print(t.a, "{s} {s} differ: char {d}, line {d}\n", .{ l.left()[0], l.left()[1], n + 1, 1 + std.mem.count(u8, x[0..n], "\n") });
    return 1;
}

/// Whether two files differ. How they differ is asked for only by people.
pub fn diff(t: *Tool) Error!u8 {
    var brief = false;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'q' => brief = true,
        'u', 'c', 'N' => {},
        else => return t.unsupported("the option -{c}", .{x}),
    };
    const names = l.left();
    if (names.len != 2) return error.Usage;
    const x = try t.read(names[0]) orelse return 2;
    const y = try t.read(names[1]) orelse return 2;
    if (eql(x, y)) return 0;
    if (brief) {
        try t.out.print(t.a, "Files {s} and {s} differ\n", .{ names[0], names[1] });
        return 1;
    }
    var out: c.Stat = undefined;
    const nowhere = tool.stat(t.a, "/dev/null");
    if (c.fstat(1, &out) == 0 and nowhere != null and out.ino == nowhere.?.ino and out.dev == nowhere.?.dev) return 1;
    return t.unsupported("the differences of two files", .{});
}

pub fn tee(t: *Tool) Error!u8 {
    var more = false;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| if (x == 'a') {
        more = true;
    } else return t.unsupported("the option -{c}", .{x});
    const text = try t.read("-") orelse return 1;
    try t.out.add(t.a, text);
    var code: u8 = 0;
    for (l.left()) |name| {
        const fd = tool.open(t.a, name, .{ .ACCMODE = .WRONLY, .CREAT = true, .TRUNC = !more, .APPEND = more }) orelse {
            t.say("{s}: {s}", .{ name, tool.reason() });
            code = 1;
            continue;
        };
        defer _ = c.close(fd);
        try tool.put(fd, text);
    }
    return code;
}

pub fn seq(t: *Tool) Error!u8 {
    var n: [3]i64 = .{ 1, 1, 1 };
    const args = t.args;
    if (args.len == 0 or args.len > 3) return error.Usage;
    for (args, 0..) |arg, i| n[if (args.len == 1) 2 else if (args.len == 2 and i == 1) 2 else i] = std.fmt.parseInt(i64, arg, 10) catch return t.unsupported("the number {s}", .{arg});
    if (n[1] == 0) return error.Usage;
    var at = n[0];
    while (if (n[1] > 0) at <= n[2] else at >= n[2]) : (at += n[1]) try t.out.print(t.a, "{d}\n", .{at});
    return 0;
}

/// The same answers on every machine (docs/plan/design/base-tools.md). What a script may know of its own is in `HOST`.
pub fn uname(t: *Tool) Error!u8 {
    var which: std.ArrayList(u8) = .empty;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| try which.append(t.a, x);
    const host = t.env.get("HOST") orelse "aarch64-apple-darwin";
    const mac = std.mem.find(u8, host, "-apple-") != null;
    const cpu = host[0 .. std.mem.findScalar(u8, host, '-') orelse host.len];
    const machine: S = if (mac and eql(cpu, "aarch64")) "arm64" else cpu;
    const parts = [_]struct { u8, S }{
        .{ 's', if (mac) "Darwin" else "Linux" },
        .{ 'n', "localhost" },
        .{ 'r', if (mac) "25.0.0" else "6.6.0" },
        .{ 'v', "#1" },
        .{ 'm', machine },
        .{ 'p', if (mac and eql(cpu, "aarch64")) "arm" else cpu },
    };
    if (which.items.len == 0) try which.append(t.a, 's');
    var first = true;
    for (which.items) |x| {
        if (x != 'a' and x != 'o') {
            for (parts) |p| {
                if (p[0] == x) break;
            } else {
                // No uname has it, and config.guess asks for one of an old system.
                t.say("illegal option -- {c}", .{x});
                return 1;
            }
        }
    }
    for (parts) |p| {
        const wanted = for (which.items) |x| {
            if (x == p[0] or x == 'a' and p[0] != 'p' or x == 'o' and p[0] == 's') break true;
        } else false;
        if (!wanted) continue;
        try t.out.print(t.a, "{s}{s}", .{ if (first) "" else " ", p[1] });
        first = false;
    }
    try t.out.add(t.a, "\n");
    return 0;
}

pub fn hostname(t: *Tool) Error!u8 {
    try t.out.add(t.a, "localhost\n");
    return 0;
}

/// `SOURCE_DATE_EPOCH`, or 1970. A clock would give every run another output.
pub fn date(t: *Tool) Error!u8 {
    var how: S = "+%a %b %e %H:%M:%S UTC %Y";
    for (t.args) |arg| if (eql(arg, "-u")) {} else if (arg.len != 0 and arg[0] == '+') {
        how = arg;
    } else return t.unsupported("the argument {s}", .{arg});
    const now: u64 = std.fmt.parseInt(u64, t.env.get("SOURCE_DATE_EPOCH") orelse "0", 10) catch 0;
    const day = std.time.epoch.EpochSeconds{ .secs = now };
    const year = day.getEpochDay().calculateYearDay();
    const month = year.calculateMonthDay();
    const clock = day.getDaySeconds();
    const week: usize = @intCast((day.getEpochDay().day + 4) % 7);
    const months = [_]S{ "January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December" };
    const days = [_]S{ "Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday" };
    const m = month.month.numeric();
    var i: usize = 1;
    while (i < how.len) : (i += 1) {
        if (how[i] != '%' or i + 1 == how.len) {
            try t.out.add(t.a, how[i .. i + 1]);
            continue;
        }
        i += 1;
        switch (how[i]) {
            'Y' => try t.out.print(t.a, "{d}", .{year.year}),
            'y' => try t.out.print(t.a, "{d:0>2}", .{year.year % 100}),
            'm' => try t.out.print(t.a, "{d:0>2}", .{m}),
            'd' => try t.out.print(t.a, "{d:0>2}", .{month.day_index + 1}),
            'e' => try t.out.print(t.a, "{d: >2}", .{month.day_index + 1}),
            'H' => try t.out.print(t.a, "{d:0>2}", .{clock.getHoursIntoDay()}),
            'M' => try t.out.print(t.a, "{d:0>2}", .{clock.getMinutesIntoHour()}),
            'S' => try t.out.print(t.a, "{d:0>2}", .{clock.getSecondsIntoMinute()}),
            'F' => try t.out.print(t.a, "{d}-{d:0>2}-{d:0>2}", .{ year.year, m, month.day_index + 1 }),
            'T' => try t.out.print(t.a, "{d:0>2}:{d:0>2}:{d:0>2}", .{ clock.getHoursIntoDay(), clock.getMinutesIntoHour(), clock.getSecondsIntoMinute() }),
            's' => try t.out.print(t.a, "{d}", .{now}),
            'j' => try t.out.print(t.a, "{d:0>3}", .{year.day + 1}),
            'B' => try t.out.add(t.a, months[m - 1]),
            'b', 'h' => try t.out.add(t.a, months[m - 1][0..3]),
            'A' => try t.out.add(t.a, days[week]),
            'a' => try t.out.add(t.a, days[week][0..3]),
            'Z' => try t.out.add(t.a, "UTC"),
            'z' => try t.out.add(t.a, "+0000"),
            'n' => try t.out.add(t.a, "\n"),
            '%' => try t.out.add(t.a, "%"),
            else => return t.unsupported("the format {s}", .{how}),
        }
    }
    try t.out.add(t.a, "\n");
    return 0;
}

/// Nothing changes while a script waits, but one that waits for a clock tick between two files needs it.
pub fn sleep(t: *Tool) Error!u8 {
    if (t.args.len != 1) return error.Usage;
    const n = std.fmt.parseFloat(f64, t.args[0]) catch return error.Usage;
    if (n < 0 or n > 3600) return error.Usage;
    var left: c.timespec = .{ .sec = @trunc(n), .nsec = @trunc((n - @trunc(n)) * 1e9) };
    while (c.nanosleep(&left, &left) != 0) if (tool.errno() != .INTR) break;
    return 0;
}

test "base.text the small programs give what the Mac's gave" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const recorded = @import("recorded.zig");
    try recorded.check(&recorded.grep, "grep", grep);
    for (recorded.core) |one| {
        const run = for (@import("programs.zig").all) |p| {
            if (eql(p.name, one[0])) break p.run;
        } else return error.NoSuchProgram;
        try recorded.check(one[1], one[0], run);
    }
}
