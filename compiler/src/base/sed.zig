//! `sed`, as POSIX has it, with the few extensions that configure scripts test for or use: `-E`, `-i`, one-line `a`,
//! `i` and `c`, and `I` on an address.
const std = @import("std");
const tool = @import("tool.zig");
const regex = @import("regex.zig");
const Tool = tool.Tool;
const S = tool.S;
const Error = tool.Error;
const eql = tool.eql;
const ArrayList = std.ArrayList;
const ascii = std.ascii;
const mem = std.mem;

const blanks = " \t";

const Address = union(enum) { line: usize, last, re: ?regex.Regex, step: [2]usize, more: usize };

const Command = struct {
    from: ?Address = null,
    to: ?Address = null,
    not: bool = false,
    name: u8,
    /// `a`, `i`, `c`, the name of a label or a file, or the replacement of `s`.
    text: S = "",
    /// Of `}` and of a branch.
    target: usize = 0,
    re: ?regex.Regex = null,
    global: bool = false,
    print: bool = false,
    nth: usize = 1,
    file: ?S = null,
    table: ?*[256]u8 = null,
    /// Of a range that is open: its last line, or none known yet.
    open: bool = false,
    end: usize = 0,
};

const Parser = struct {
    t: *Tool,
    text: S,
    at: usize = 0,
    extended: bool,
    list: ArrayList(Command) = .empty,
    blocks: ArrayList(usize) = .empty,

    fn bad(p: *Parser, comptime what: S) Error {
        p.t.say("{s} at byte {d} of `{s}`", .{ what, p.at, p.text[0..@min(p.text.len, 200)] });
        return error.Usage;
    }

    fn skip(p: *Parser, chars: S) void {
        while (p.at < p.text.len and mem.findScalar(u8, chars, p.text[p.at]) != null) p.at += 1;
    }

    fn peek(p: *const Parser) u8 {
        return if (p.at < p.text.len) p.text[p.at] else 0;
    }

    fn number(p: *Parser) usize {
        const start = p.at;
        while (ascii.isDigit(p.peek())) p.at += 1;
        return std.fmt.parseInt(usize, p.text[start..p.at], 10) catch std.math.maxInt(usize);
    }

    /// Up to the next `end` that neither `\` nor a bracket hides. `\` before it goes.
    fn part(p: *Parser, end: u8, is_regex: bool) Error!S {
        var out: ArrayList(u8) = .empty;
        const a = p.t.a;
        while (p.at < p.text.len) {
            const c = p.text[p.at];
            p.at += 1;
            if (c == end) return out.items;
            if (c == '\\' and p.at < p.text.len) {
                const next = p.text[p.at];
                p.at += 1;
                if (next != end) try out.append(a, '\\');
                try out.append(a, next);
            } else if (is_regex and c == '[') {
                const from = p.at - 1;
                if (bracketEnd(p.text, p.at)) |to| p.at = to;
                try out.appendSlice(a, p.text[from..p.at]);
            } else try out.append(a, c);
        }
        return p.bad("no end of a pattern");
    }

    /// After the `]` of a bracket whose text starts at `from`.
    fn bracketEnd(text: S, from: usize) ?usize {
        var i = from;
        if (i < text.len and text[i] == '^') i += 1;
        if (i < text.len and text[i] == ']') i += 1;
        while (i < text.len and text[i] != '\n') {
            if (text[i] == ']') return i + 1;
            i = if (mem.startsWith(u8, text[i..], "[:"))
                (mem.findPos(u8, text, i, ":]") orelse return null) + 2
            else
                i + 1;
        }
        return null;
    }

    fn pattern(p: *Parser, text: S, fold: bool) Error!?regex.Regex {
        if (text.len == 0) return null;
        return regex.compile(p.t.a, text, .{ .extended = p.extended, .fold = fold }) catch |err| switch (err) {
            error.InvalidRegex => {
                p.t.say("bad pattern `{s}`", .{text});
                return error.Usage;
            },
            else => return err,
        };
    }

    fn address(p: *Parser, second: bool) Error!?Address {
        const c = p.peek();
        if (ascii.isDigit(c)) {
            const n = p.number();
            if (p.peek() != '~') return .{ .line = n };
            p.at += 1;
            return .{ .step = .{ n, p.number() } };
        }
        if (second and c == '+') {
            p.at += 1;
            return .{ .more = p.number() };
        }
        if (c == '$') {
            p.at += 1;
            return .last;
        }
        if (c != '/' and c != '\\') return null;
        p.at += @as(usize, 1) + @intFromBool(c == '\\');
        if (p.at > p.text.len) return p.bad("no pattern");
        const text = try p.part(p.text[p.at - 1], true);
        const fold = p.peek() == 'I';
        p.at += @intFromBool(fold);
        return .{ .re = try p.pattern(text, fold) };
    }

    /// The lines after `a`, `i` and `c`.
    fn lines(p: *Parser) Error!S {
        p.skip(blanks);
        if (p.peek() == '\\') {
            p.at += 1;
            p.skip(blanks);
            if (p.peek() == '\n') p.at += 1;
        }
        var out: ArrayList(u8) = .empty;
        while (p.at < p.text.len) : (p.at += 1) {
            const c = p.text[p.at];
            if (c == '\n') break;
            if (c == '\\' and p.at + 1 < p.text.len) p.at += 1;
            try out.append(p.t.a, p.text[p.at]);
        }
        try out.append(p.t.a, '\n');
        return out.items;
    }

    fn word(p: *Parser, ends: S) S {
        p.skip(blanks);
        const start = p.at;
        while (p.at < p.text.len and mem.findScalar(u8, ends, p.text[p.at]) == null) p.at += 1;
        return mem.trimEnd(u8, p.text[start..p.at], blanks);
    }

    fn all(p: *Parser) Error![]Command {
        const a = p.t.a;
        while (true) {
            p.skip(" \t\n;");
            if (p.at == p.text.len) break;
            var c: Command = .{ .name = undefined };
            c.from = try p.address(false);
            if (c.from != null) {
                p.skip(blanks);
                if (p.peek() == ',') {
                    p.at += 1;
                    p.skip(blanks);
                    c.to = try p.address(true) orelse return p.bad("no second address");
                }
            }
            p.skip(blanks);
            while (p.peek() == '!') {
                c.not = true;
                p.at += 1;
                p.skip(blanks);
            }
            c.name = p.peek();
            p.at += 1;
            switch (c.name) {
                '#' => {
                    while (p.at < p.text.len and p.text[p.at] != '\n') p.at += 1;
                    continue;
                },
                '{' => try p.blocks.append(a, p.list.items.len),
                '}' => {
                    const open = p.blocks.pop() orelse return p.bad("no block to end");
                    p.list.items[open].target = p.list.items.len;
                },
                '=', 'd', 'D', 'g', 'G', 'h', 'H', 'n', 'N', 'p', 'P', 'x', 'l' => {},
                'q' => {
                    p.skip(blanks);
                    c.nth = if (ascii.isDigit(p.peek())) p.number() else 0;
                },
                'a', 'i', 'c' => c.text = try p.lines(),
                ':' => c.text = p.word("\n;"),
                'b', 't' => c.text = p.word("\n;}"),
                'r', 'w' => c.text = p.word("\n"),
                's' => try p.substitute(&c),
                'y' => {
                    const end = p.peek();
                    p.at += 1;
                    const from = try p.plain(try p.part(end, false));
                    const to = try p.plain(try p.part(end, false));
                    if (from.len != to.len) return p.bad("`y` with two lengths");
                    c.table = try a.create([256]u8);
                    for (c.table.?, 0..) |*x, i| x.* = @intCast(i);
                    for (from, to) |x, y| c.table.?[x] = y;
                },
                else => return p.t.unsupported("the command `{c}` in `{s}`", .{
                    c.name,
                    p.text[0..@min(p.text.len, 200)],
                }),
            }
            try p.list.append(a, c);
            p.skip(blanks);
            if (p.at < p.text.len and
                mem.findScalar(u8, "\n;}#", p.peek()) == null and
                mem.findScalar(u8, "{aic:", c.name) == null)
            {
                return p.bad("more after a command");
            }
        }
        if (p.blocks.items.len != 0) return p.bad("a block without an end");
        for (p.list.items) |*c| {
            if (c.name == 'b' or c.name == 't') {
                c.target = p.list.items.len;
                if (c.text.len != 0) c.target = for (p.list.items, 0..) |other, i| {
                    if (other.name == ':' and eql(other.text, c.text)) break i;
                } else return p.bad("no such label");
            }
        }
        return p.list.items;
    }

    fn plain(p: *Parser, text: S) Error!S {
        var out: ArrayList(u8) = .empty;
        var i: usize = 0;
        while (i < text.len) : (i += 1) {
            var c = text[i];
            if (c == '\\' and i + 1 < text.len and (text[i + 1] == '\\' or regex.control(text[i + 1]) != null)) {
                i += 1;
                c = regex.control(text[i]) orelse text[i];
            }
            try out.append(p.t.a, c);
        }
        return out.items;
    }

    fn substitute(p: *Parser, c: *Command) Error!void {
        const end = p.peek();
        if (end == 0 or end == '\n' or end == '\\') return p.bad("no delimiter");
        p.at += 1;
        const text = try p.part(end, true);
        c.text = try p.part(end, false);
        var fold = false;
        while (true) : (p.at += 1) switch (p.peek()) {
            'g' => c.global = true,
            'p' => c.print = true,
            'i', 'I' => fold = true,
            '1'...'9' => {
                c.nth = p.number();
                p.at -= 1;
            },
            'w' => {
                p.at += 1;
                c.file = p.word("\n");
                break;
            },
            'e', 'm', 'M' => return p.t.unsupported("the flag `{c}` of `s`", .{p.peek()}),
            else => break,
        };
        c.re = try p.pattern(text, fold);
    }
};

const Lines = struct {
    text: S,
    at: usize = 0,

    fn next(l: *Lines, ended: *bool) ?S {
        if (l.at == l.text.len) return null;
        const end = mem.findScalarPos(u8, l.text, l.at, '\n');
        defer l.at = if (end) |e| e + 1 else l.text.len;
        ended.* = end != null;
        return l.text[l.at .. end orelse l.text.len];
    }
};

const Run = struct {
    t: *Tool,
    list: []Command,
    quiet: bool,
    in: Lines = .{ .text = "" },
    out: *tool.Out,
    line: usize = 0,
    space: S = "",
    hold: S = "",
    /// Whether the line had a newline. A last line without one stays without.
    ended: bool = true,
    after: ArrayList(S) = .empty,
    last_re: ?regex.Regex = null,
    files: std.StringHashMapUnmanaged(*tool.Out) = .empty,
    /// Lives for one line.
    scratch: std.heap.ArenaAllocator,

    fn put(r: *Run, text: S) Error!void {
        try r.out.add(r.t.a, text);
        // Something follows, so the newline is needed.
        try r.out.add(r.t.a, "\n");
    }

    fn show(r: *Run) Error!void {
        try r.out.add(r.t.a, r.space);
        if (r.ended) try r.out.add(r.t.a, "\n");
    }

    fn next(r: *Run) Error!bool {
        for (r.after.items) |text| try r.out.add(r.t.a, text);
        r.after.clearRetainingCapacity();
        const text = r.in.next(&r.ended) orelse return false;
        r.line += 1;
        r.space = text;
        return true;
    }

    fn matches(r: *Run, re: ?regex.Regex, text: S) Error!bool {
        const real = re orelse r.last_re orelse return error.Usage;
        r.last_re = real;
        var caps: [1]?regex.Span = undefined;
        return real.search(r.t.a, text, 0, true, &caps);
    }

    fn at(r: *Run, address: Address) Error!bool {
        return switch (address) {
            .line => |n| r.line == n,
            .last => r.in.at == r.in.text.len,
            .re => |re| r.matches(re, r.space),
            .step => |s| if (s[1] == 0) r.line == s[0] else r.line >= s[0] and (r.line - s[0]) % s[1] == 0,
            .more => false,
        };
    }

    fn picked(r: *Run, c: *Command) Error!bool {
        const from = c.from orelse return true;
        const to = c.to orelse return r.at(from);
        if (c.open) {
            switch (to) {
                .line, .more => if (r.line >= c.end) {
                    c.open = false;
                    // A last line that is over ends the range at once.
                    return r.line == c.end;
                },
                else => c.open = !try r.at(to),
            }
            return true;
        }
        // `0,/re/` can end on the first line.
        const zero = from == .line and from.line == 0 and r.line == 1;
        if (!zero and !try r.at(from)) return false;
        switch (to) {
            .line => |n| c.end = n,
            .more => |n| c.end = r.line + n,
            else => {
                c.open = if (zero) !try r.at(to) else to != .last or r.in.at != r.in.text.len;
                return true;
            },
        }
        c.open = c.end > r.line;
        return true;
    }

    fn replace(r: *Run, c: *const Command) Error!bool {
        const a = r.t.a;
        const re = c.re orelse r.last_re orelse return error.Usage;
        r.last_re = re;
        var out: ArrayList(u8) = .empty;
        var caps: [10]?regex.Span = @splat(null);
        var from: usize = 0;
        var kept: usize = 0;
        var count: usize = 0;
        var done = false;
        while (from <= r.space.len and try re.search(r.scratch.allocator(), r.space, from, true, &caps)) {
            const m = caps[0].?;
            // An empty match right after the last one does not count.
            if (m.from == m.to and m.from == kept and count != 0) {
                from = m.to + 1;
                continue;
            }
            count += 1;
            if (count >= c.nth) {
                try out.appendSlice(a, r.space[kept..m.from]);
                try expand(a, &out, c.text, r.space, &caps, re.groups);
                kept = m.to;
                done = true;
                if (!c.global) break;
            } else if (c.nth > 1) {
                try out.appendSlice(a, r.space[kept..m.to]);
                kept = m.to;
            }
            from = m.to + @intFromBool(m.from == m.to);
        }
        if (!done) return false;
        try out.appendSlice(a, r.space[kept..]);
        r.space = out.items;
        return true;
    }

    fn file(r: *Run, name: S) Error!*tool.Out {
        const found = try r.files.getOrPut(r.t.a, name);
        if (!found.found_existing) {
            const o = try r.t.a.create(tool.Out);
            o.* = .{
                .fd = if (eql(name, "/dev/stdout"))
                    1
                else if (eql(name, "/dev/stderr"))
                    2
                else
                    tool.open(r.t.a, name, .{ .ACCMODE = .WRONLY, .CREAT = true, .TRUNC = true }) orelse {
                        r.t.say("{s}: {s}", .{ name, tool.reason() });
                        return error.Usage;
                    },
            };
            found.value_ptr.* = o;
        }
        return found.value_ptr.*;
    }

    /// The status, when `q` ends all of it.
    fn whole(r: *Run) Error!?u8 {
        const a = r.t.a;
        const list = r.list;
        var again = false;
        lines: while (true) {
            if (!again and !try r.next()) return null;
            again = false;
            _ = r.scratch.reset(.retain_capacity);
            var replaced = false;
            var i: usize = 0;
            while (i < list.len) : (i += 1) {
                const c = &list[i];
                if (c.name == '}' or c.name == ':') continue;
                if (try r.picked(c) == c.not) {
                    if (c.name == '{') i = c.target;
                    continue;
                }
                switch (c.name) {
                    '{' => {},
                    '=' => try r.out.print(a, "{d}\n", .{r.line}),
                    'a' => try r.after.append(a, c.text),
                    'i' => try r.out.add(a, c.text),
                    'c' => {
                        if (c.to == null or !c.open or c.not) try r.out.add(a, c.text);
                        continue :lines;
                    },
                    'd' => continue :lines,
                    'D' => {
                        const end = mem.findScalar(u8, r.space, '\n') orelse continue :lines;
                        r.space = r.space[end + 1 ..];
                        for (r.after.items) |text| try r.out.add(a, text);
                        r.after.clearRetainingCapacity();
                        again = true;
                        continue :lines;
                    },
                    'g' => r.space = r.hold,
                    'G' => r.space = try mem.concat(a, u8, &.{ r.space, "\n", r.hold }),
                    'h' => r.hold = r.space,
                    'H' => r.hold = try mem.concat(a, u8, &.{ r.hold, "\n", r.space }),
                    'x' => mem.swap(S, &r.space, &r.hold),
                    'l' => try r.literal(),
                    'n' => {
                        if (r.in.at == r.in.text.len) {
                            if (!r.quiet) try r.show();
                            return null;
                        }
                        if (!r.quiet) try r.put(r.space);
                        _ = try r.next();
                    },
                    'N' => {
                        if (r.in.at == r.in.text.len) {
                            if (!r.quiet) try r.show();
                            return null;
                        }
                        const before = r.space;
                        _ = try r.next();
                        r.space = try mem.concat(a, u8, &.{ before, "\n", r.space });
                    },
                    'p' => try r.put(r.space),
                    'P' => try r.put(r.space[0 .. mem.findScalar(u8, r.space, '\n') orelse r.space.len]),
                    'q' => {
                        if (!r.quiet) try r.show();
                        for (r.after.items) |text| try r.out.add(a, text);
                        return @truncate(c.nth);
                    },
                    'r' => if (tool.open(a, c.text, .{})) |fd| {
                        try r.after.append(a, tool.slurp(a, fd) catch "");
                        _ = std.c.close(fd);
                    },
                    'w' => {
                        const to = try r.file(c.text);
                        try to.add(a, r.space);
                        try to.add(a, "\n");
                    },
                    's' => if (try r.replace(c)) {
                        replaced = true;
                        if (c.print) try r.put(r.space);
                        if (c.file) |name| {
                            const to = try r.file(name);
                            try to.add(a, r.space);
                            try to.add(a, "\n");
                        }
                    },
                    'y' => {
                        const text = try a.dupe(u8, r.space);
                        for (text) |*x| x.* = c.table.?[x.*];
                        r.space = text;
                    },
                    'b' => i = c.target,
                    't' => if (replaced) {
                        replaced = false;
                        i = c.target;
                    },
                    else => unreachable,
                }
            }
            if (!r.quiet) try r.show();
        }
    }

    fn literal(r: *Run) Error!void {
        for (r.space) |c| switch (c) {
            '\\' => try r.out.add(r.t.a, "\\\\"),
            '\n' => try r.out.add(r.t.a, "\\n"),
            '\t' => try r.out.add(r.t.a, "\\t"),
            else => if (ascii.isPrint(c)) try r.out.add(r.t.a, &.{c}) else try r.out.print(r.t.a, "\\{o:0>3}", .{c}),
        };
        try r.out.add(r.t.a, "$\n");
    }
};

/// Puts a replacement with its `&` and `\1`.
fn expand(a: tool.A, out: *ArrayList(u8), text: S, space: S, caps: []const ?regex.Span, groups: usize) Error!void {
    var i: usize = 0;
    while (i < text.len) : (i += 1) switch (text[i]) {
        '&' => try out.appendSlice(a, space[caps[0].?.from..caps[0].?.to]),
        '\\' => {
            i += 1;
            if (i == text.len) return error.Usage;
            const c = text[i];
            if (ascii.isDigit(c)) {
                if (c - '0' >= groups) return error.Usage;
                if (caps[c - '0']) |s| try out.appendSlice(a, space[s.from..s.to]);
            } else if (mem.findScalar(u8, "LUElu", c) != null) {
                return error.Unsupported;
            } else {
                try out.append(a, switch (c) {
                    'n', 't', 'r', 'f', 'v', 'a' => regex.control(c).?,
                    else => c,
                });
            }
        },
        else => |c| try out.append(a, c),
    };
}

pub fn run(t: *Tool) Error!u8 {
    const a = t.a;
    var script: ArrayList(u8) = .empty;
    var has = false;
    var quiet = false;
    var extended = false;
    var in_place: ?S = null;
    var files: ArrayList(S) = .empty;
    var rest = t.args;
    while (rest.len != 0) {
        var l: tool.Letters = .{ .args = rest };
        while (l.next()) |c| switch (c) {
            'n' => quiet = true,
            'E', 'r' => extended = true,
            's', 'u' => {},
            'e' => {
                if (has) try script.append(a, '\n');
                try script.appendSlice(a, try l.value());
                has = true;
            },
            'f' => {
                if (has) try script.append(a, '\n');
                try script.appendSlice(a, mem.trimEnd(u8, try t.read(try l.value()) orelse return 1, "\n"));
                has = true;
            },
            // GNU's form: the suffix belongs to the same word.
            'i' => {
                in_place = l.rest;
                l.rest = "";
            },
            else => return t.unsupported("the option -{c}", .{c}),
        };
        rest = l.left();
        if (rest.len == 0) break;
        try files.append(a, rest[0]);
        rest = rest[1..];
    }
    var names: []const S = files.items;
    if (!has) {
        if (names.len == 0) return error.Usage;
        try script.appendSlice(a, names[0]);
        names = names[1..];
    }
    if (mem.startsWith(u8, script.items, "#n\n")) quiet = true;
    var p: Parser = .{ .t = t, .text = script.items, .extended = extended };
    const list = p.all() catch |err| return if (err == error.Usage) 1 else err;
    if (names.len == 0) names = &.{"-"};
    var status: u8 = 0;
    var r: Run = .{ .t = t, .list = list, .quiet = quiet, .out = &t.out, .scratch = .init(a) };
    if (in_place) |suffix| {
        for (names) |name| {
            const text = try t.read(name) orelse return 1;
            var to: tool.Out = .{ .fd = null };
            r.out = &to;
            r.in = .{ .text = text };
            r.line = 0;
            const ended = try r.whole();
            for (r.after.items) |x| try to.add(a, x);
            r.after.clearRetainingCapacity();
            if (suffix.len != 0) try save(t, try mem.concat(a, u8, &.{ name, suffix }), text);
            try save(t, name, to.text.items);
            if (ended) |code| return code;
        }
    } else {
        // All files are one stream.
        var text: ArrayList(u8) = .empty;
        for (names) |name| {
            const one = try t.read(name) orelse {
                status = 1;
                continue;
            };
            if (text.items.len != 0 and text.items[text.items.len - 1] != '\n') try text.append(a, '\n');
            try text.appendSlice(a, one);
        }
        r.in = .{ .text = text.items };
        if (try r.whole()) |code| status = code;
        for (r.after.items) |x| try t.out.add(a, x);
    }
    var it = r.files.valueIterator();
    while (it.next()) |o| try o.*.flush();
    return status;
}

fn save(t: *Tool, name: S, text: S) Error!void {
    t.save(name, text) catch |err| return switch (err) {
        error.OpenFailed => error.Usage,
        error.WriteFailed => error.WriteFailed,
    };
}

test "base.sed gives what the Mac's sed gave" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    try @import("recorded.zig").check(&@import("recorded.zig").sed, "sed", run);
}
