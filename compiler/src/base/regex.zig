//! POSIX regular expressions, basic and extended, for the text tools of build scripts. Bytes, as in the C locale.
//! It backtracks. Without `|` the greedy match is the one that is wanted; with it all are tried for the longest.
const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;

pub const Error = error{ OutOfMemory, InvalidRegex, UnsupportedRegex, RegexTooHard };

const Set = std.StaticBitSet(256);

const Op = union(enum) {
    char: u8,
    any,
    set: u32,
    /// Tries the first, then the second.
    split: [2]u32,
    jump: u32,
    save: u32,
    /// Remembers where a round of a loop starts, and ends a loop whose round took nothing.
    enter: u32,
    moved: u32,
    start,
    end,
    word_start,
    word_end,
    word_edge,
    again: u32,
    done,
};

pub const Options = struct {
    extended: bool = false,
    fold: bool = false,
    escapes: enum { none, newline, all } = .newline,
};

pub const Span = struct { from: usize, to: usize };

pub const Regex = struct {
    ops: []const Op,
    sets: []const Set,
    groups: usize,
    loops: usize,
    longest: bool,
    fold: bool,
    /// Every match starts with it, if there is one.
    first: ?u8,

    /// The leftmost match at or after `from`. `caps[0]` is all of it. `line_start` says that `^` matches at 0.
    pub fn search(re: Regex, a: A, text: S, from: usize, line_start: bool, caps: []?Span) Error!bool {
        var at = from;
        while (at <= text.len) : (at += 1) {
            if (re.first) |c| at = mem.findScalarPos(u8, text, at, c) orelse return false;
            if (try re.here(a, text, at, line_start, caps)) return true;
            if (re.ops[0] == .start) return false;
        }
        return false;
    }

    const Back = union(enum) { state: struct { pc: u32, at: usize }, slot: struct { i: usize, old: usize } };

    fn here(re: Regex, a: A, text: S, from: usize, line_start: bool, caps: []?Span) Error!bool {
        const none = std.math.maxInt(usize);
        const slots = try a.alloc(usize, 2 * re.groups + re.loops);
        defer a.free(slots);
        @memset(slots, none);
        const loops = slots[2 * re.groups ..];
        var stack: ArrayList(Back) = .empty;
        defer stack.deinit(a);
        var pc: u32 = 0;
        var at = from;
        var best: ?usize = null;
        var steps: usize = 0;
        while (true) {
            steps += 1;
            if (steps > 50_000_000) return error.RegexTooHard;
            const ok = switch (re.ops[pc]) {
                .char => |c| at < text.len and
                    (text[at] == c or re.fold and std.ascii.toLower(text[at]) == std.ascii.toLower(c)),
                .any => at < text.len,
                .set => |i| at < text.len and re.sets[i].isSet(text[at]),
                .split => |to| {
                    try stack.append(a, .{ .state = .{ .pc = to[1], .at = at } });
                    pc = to[0];
                    continue;
                },
                .jump => |to| {
                    pc = to;
                    continue;
                },
                .save => |i| {
                    try stack.append(a, .{ .slot = .{ .i = i, .old = slots[i] } });
                    slots[i] = at;
                    pc += 1;
                    continue;
                },
                .enter => |i| {
                    try stack.append(a, .{ .slot = .{ .i = 2 * re.groups + i, .old = loops[i] } });
                    loops[i] = at;
                    pc += 1;
                    continue;
                },
                .moved => |i| loops[i] != at,
                .start => at == 0 and line_start,
                .end => at == text.len,
                .word_start => (at == 0 or !word(text[at - 1])) and at < text.len and word(text[at]),
                .word_end => at != 0 and word(text[at - 1]) and (at == text.len or !word(text[at])),
                .word_edge => (at != 0 and word(text[at - 1])) != (at < text.len and word(text[at])),
                .again => |g| same: {
                    if (slots[2 * g] == none or slots[2 * g + 1] == none) break :same false;
                    const part = text[slots[2 * g]..slots[2 * g + 1]];
                    if (!mem.startsWith(u8, text[at..], part)) break :same false;
                    at += part.len;
                    break :same true;
                },
                .done => {
                    if (best == null or at > best.?) {
                        best = at;
                        for (caps, 0..) |*cap, i| {
                            cap.* = if (i == 0)
                                .{ .from = from, .to = at }
                            else if (i < re.groups and slots[2 * i] != none and slots[2 * i + 1] != none)
                                .{ .from = slots[2 * i], .to = slots[2 * i + 1] }
                            else
                                null;
                        }
                    }
                    if (!re.longest or at == text.len) return true;
                    if (!back(&stack, slots, &pc, &at)) return true;
                    continue;
                },
            };
            if (ok) {
                switch (re.ops[pc]) {
                    .char, .any, .set => at += 1,
                    else => {},
                }
                pc += 1;
            } else if (!back(&stack, slots, &pc, &at)) return best != null;
        }
    }

    fn back(stack: *ArrayList(Back), slots: []usize, pc: *u32, at: *usize) bool {
        while (stack.pop()) |top| switch (top) {
            .slot => |s| slots[s.i] = s.old,
            .state => |s| {
                pc.* = s.pc;
                at.* = s.at;
                return true;
            },
        };
        return false;
    }
};

fn word(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_';
}

const Parser = struct {
    a: A,
    text: S,
    o: Options,
    at: usize = 0,
    ops: ArrayList(Op) = .empty,
    sets: ArrayList(Set) = .empty,
    groups: u32 = 1,
    loops: u32 = 0,
    depth: usize = 0,
    either: bool = false,

    fn looking(p: *const Parser, token: S) bool {
        return mem.startsWith(u8, p.text[p.at..], token);
    }

    fn bar(p: *const Parser) S {
        return if (p.o.extended) "|" else "\\|";
    }

    fn close(p: *const Parser) S {
        return if (p.o.extended) ")" else "\\)";
    }

    fn choices(p: *Parser) Error!void {
        const start: u32 = @intCast(p.ops.items.len);
        try p.sequence();
        while (p.at < p.text.len and p.looking(p.bar())) {
            p.at += p.bar().len;
            p.either = true;
            try p.insert(start, .{ .split = .{ start + 1, @intCast(p.ops.items.len + 2) } });
            const jump = p.ops.items.len;
            try p.ops.append(p.a, .{ .jump = 0 });
            // The rest binds as `a|(b|c)`.
            const rest: u32 = @intCast(p.ops.items.len);
            std.debug.assert(p.ops.items[start].split[1] == rest);
            try p.choices();
            p.ops.items[jump] = .{ .jump = @intCast(p.ops.items.len) };
        }
    }

    /// Everything from `at` on moves by one.
    fn insert(p: *Parser, at: u32, op: Op) !void {
        for (p.ops.items[at..]) |*o| switch (o.*) {
            .split => |*to| for (to) |*t| {
                t.* += @intFromBool(t.* >= at);
            },
            .jump => |*to| to.* += @intFromBool(to.* >= at),
            else => {},
        };
        try p.ops.insert(p.a, at, op);
    }

    fn sequence(p: *Parser) Error!void {
        var first = true;
        while (p.at < p.text.len) {
            if (p.looking(p.bar()) or (p.depth != 0 and p.looking(p.close()))) return;
            const start: u32 = @intCast(p.ops.items.len);
            const groups = p.groups;
            const anchor = try p.atom(first);
            first = false;
            if (!anchor) try p.repeats(start, groups);
        }
    }

    /// True for an anchor, which nothing repeats.
    fn atom(p: *Parser, first: bool) Error!bool {
        const c = p.text[p.at];
        p.at += 1;
        switch (c) {
            '^' => if (first or p.o.extended) {
                try p.ops.append(p.a, .start);
                // `^*` is a literal star.
                if (!p.o.extended and p.looking("*")) {
                    p.at += 1;
                    try p.ops.append(p.a, .{ .char = '*' });
                    return false;
                }
                return true;
            },
            '$' => if (p.o.extended or p.at == p.text.len or p.looking(p.close()) or p.looking(p.bar())) {
                try p.ops.append(p.a, .end);
                return true;
            },
            '.' => {
                try p.ops.append(p.a, .any);
                return false;
            },
            '[' => {
                try p.bracket();
                return false;
            },
            '(' => if (p.o.extended) {
                try p.group();
                return false;
            },
            '*', '+', '?' => if (p.o.extended and !first) return error.InvalidRegex,
            '\\' => return p.escape(),
            else => {},
        }
        try p.ops.append(p.a, .{ .char = c });
        return false;
    }

    fn group(p: *Parser) Error!void {
        const g = p.groups;
        p.groups += 1;
        try p.ops.append(p.a, .{ .save = 2 * g });
        p.depth += 1;
        try p.choices();
        p.depth -= 1;
        if (!p.looking(p.close())) return error.InvalidRegex;
        p.at += p.close().len;
        try p.ops.append(p.a, .{ .save = 2 * g + 1 });
    }

    fn escape(p: *Parser) Error!bool {
        if (p.at == p.text.len) return error.InvalidRegex;
        const c = p.text[p.at];
        p.at += 1;
        switch (c) {
            '(' => if (!p.o.extended) {
                try p.group();
                return false;
            },
            ')', '{' => if (!p.o.extended) return error.InvalidRegex,
            '1'...'9' => {
                if (c - '0' >= p.groups) return error.InvalidRegex;
                try p.ops.append(p.a, .{ .again = c - '0' });
                return false;
            },
            '<', '>', 'b' => {
                try p.ops.append(p.a, switch (c) {
                    '<' => .word_start,
                    '>' => .word_end,
                    else => .word_edge,
                });
                return true;
            },
            'w', 'W', 's', 'S' => {
                var set: Set = .empty;
                for (0..256) |i| {
                    if (if (std.ascii.toLower(c) == 'w') word(@intCast(i)) else std.ascii.isWhitespace(@intCast(i))) {
                        set.set(i);
                    }
                }
                if (std.ascii.isUpper(c)) set.toggleAll();
                try p.setOp(set);
                return false;
            },
            else => {},
        }
        try p.ops.append(p.a, .{ .char = control(c) orelse c });
        return false;
    }

    fn setOp(p: *Parser, set: Set) !void {
        try p.sets.append(p.a, set);
        try p.ops.append(p.a, .{ .set = @intCast(p.sets.items.len - 1) });
    }

    fn bracket(p: *Parser) Error!void {
        var set: Set = .empty;
        const not = p.looking("^");
        p.at += @intFromBool(not);
        var first = true;
        while (true) : (first = false) {
            if (p.at >= p.text.len) return error.InvalidRegex;
            if (p.text[p.at] == ']' and !first) break;
            if (p.looking("[:")) {
                const end = mem.findPos(u8, p.text, p.at, ":]") orelse return error.InvalidRegex;
                const class = p.text[p.at + 2 .. end];
                p.at = end + 2;
                for (0..256) |i| if (try member(class, @intCast(i))) set.set(i);
                continue;
            }
            if (p.looking("[.") or p.looking("[=")) return error.UnsupportedRegex;
            const from = p.one();
            if (p.at + 1 < p.text.len and p.text[p.at] == '-' and p.text[p.at + 1] != ']') {
                p.at += 1;
                const to = p.one();
                if (to < from) return error.InvalidRegex;
                for (from..@as(usize, to) + 1) |i| set.set(i);
            } else set.set(from);
        }
        p.at += 1;
        if (p.o.fold) {
            for ('a'..'z' + 1) |c| {
                if (set.isSet(c) or set.isSet(c - 32)) {
                    set.set(c);
                    set.set(c - 32);
                }
            }
        }
        if (not) set.toggleAll();
        try p.setOp(set);
    }

    fn one(p: *Parser) u8 {
        const c = p.text[p.at];
        p.at += 1;
        if (c != '\\' or p.at == p.text.len or p.o.escapes == .none) return c;
        const next = p.text[p.at];
        if (control(next)) |real| {
            if (p.o.escapes == .newline and next != 'n' and next != 't') return c;
            p.at += 1;
            return real;
        }
        if (p.o.escapes != .all) return c;
        p.at += 1;
        return next;
    }

    fn repeats(p: *Parser, start: u32, groups: u32) Error!void {
        while (p.at < p.text.len) {
            var least: usize = 0;
            var most: ?usize = null;
            const plain = p.o.extended;
            if (p.looking("*")) p.at += 1 else if (p.looking(if (plain) "+" else "\\+")) {
                p.at += if (plain) 1 else 2;
                least = 1;
            } else if (p.looking(if (plain) "?" else "\\?")) {
                p.at += if (plain) 1 else 2;
                most = 1;
            } else if (p.looking(if (plain) "{" else "\\{")) {
                p.at += if (plain) 1 else 2;
                const end = mem.findPos(u8, p.text, p.at, if (plain) "}" else "\\}") orelse return error.InvalidRegex;
                const text = p.text[p.at..end];
                p.at = end + if (plain) @as(usize, 1) else 2;
                const comma = mem.findScalar(u8, text, ',');
                least = std.fmt.parseInt(u8, text[0 .. comma orelse text.len], 10) catch return error.InvalidRegex;
                most = if (comma) |i|
                    (if (i + 1 == text.len)
                        null
                    else
                        std.fmt.parseInt(u8, text[i + 1 ..], 10) catch return error.InvalidRegex)
                else
                    least;
                if (most) |m| if (m < least) return error.InvalidRegex;
            } else return;
            _ = groups;
            const body = try p.a.dupe(Op, p.ops.items[start..]);
            p.ops.shrinkRetainingCapacity(start);
            for (0..least) |_| try p.copy(body, start);
            if (most) |m| {
                // Each further one only after the one before.
                var exits: ArrayList(usize) = .empty;
                for (least..m) |_| {
                    try exits.append(p.a, p.ops.items.len);
                    try p.ops.append(p.a, .{ .split = .{ @intCast(p.ops.items.len + 1), 0 } });
                    try p.copy(body, start);
                }
                for (exits.items) |i| p.ops.items[i].split[1] = @intCast(p.ops.items.len);
            } else {
                const loop = p.loops;
                p.loops += 1;
                const head: u32 = @intCast(p.ops.items.len);
                try p.ops.append(p.a, .{ .split = .{ head + 1, 0 } });
                const simple = body.len == 1;
                if (!simple) try p.ops.append(p.a, .{ .enter = loop });
                try p.copy(body, start);
                if (!simple) try p.ops.append(p.a, .{ .moved = loop });
                try p.ops.append(p.a, .{ .jump = head });
                p.ops.items[head].split[1] = @intCast(p.ops.items.len);
            }
        }
    }

    fn copy(p: *Parser, body: []const Op, from: u32) !void {
        const by = p.ops.items.len - from;
        if (p.ops.items.len + body.len > 1 << 16) return error.UnsupportedRegex;
        for (body) |op| try p.ops.append(p.a, switch (op) {
            .split => |to| .{ .split = .{ @intCast(to[0] + by), @intCast(to[1] + by) } },
            .jump => |to| .{ .jump = @intCast(to + by) },
            else => op,
        });
    }
};

pub fn control(c: u8) ?u8 {
    return switch (c) {
        'n' => '\n',
        't' => '\t',
        'r' => '\r',
        'f' => 0x0c,
        'v' => 0x0b,
        'a' => 0x07,
        else => null,
    };
}

pub fn member(class: S, c: u8) error{InvalidRegex}!bool {
    const ascii = std.ascii;
    const Class = enum { alpha, digit, alnum, upper, lower, space, blank, punct, print, graph, cntrl, xdigit };
    return switch (std.meta.stringToEnum(Class, class) orelse return error.InvalidRegex) {
        .alpha => ascii.isAlphabetic(c),
        .digit => ascii.isDigit(c),
        .alnum => ascii.isAlphanumeric(c),
        .upper => ascii.isUpper(c),
        .lower => ascii.isLower(c),
        .space => ascii.isWhitespace(c),
        .blank => c == ' ' or c == '\t',
        .punct => ascii.isGraphical(c) and !ascii.isAlphanumeric(c),
        .print => ascii.isPrint(c),
        .graph => ascii.isGraphical(c),
        .cntrl => ascii.isControl(c),
        .xdigit => ascii.isHex(c),
    };
}

pub fn compile(a: A, text: S, o: Options) Error!Regex {
    var p: Parser = .{ .a = a, .text = text, .o = o };
    try p.choices();
    if (p.at != text.len) return error.InvalidRegex;
    try p.ops.append(a, .done);
    return .{
        .ops = p.ops.items,
        .sets = p.sets.items,
        .groups = p.groups,
        .loops = p.loops,
        .longest = p.either,
        .fold = o.fold,
        .first = if (o.fold) null else switch (p.ops.items[0]) {
            .char => |c| c,
            else => null,
        },
    };
}

test "base.regex the leftmost match, and what its groups hold" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { u1, S, S, ?S }{
        .{ 0, "a*", "baaa", "[]" },
        .{ 0, "a\\(b*\\)c", "xabbc", "[abbc][bb]" },
        .{ 0, "^X\\(.*[^/]\\)//*[^/][^/]*/*$", "X/usr/lib/x", "[X/usr/lib/x][/usr/lib]" },
        .{ 0, "a+b", "aab a+b", "[a+b]" },
        .{ 0, "*x", "a*x", "[*x]" },
        .{ 0, "a\\{2,3\\}", "a aaaa", "[aaa]" },
        .{ 0, "\\(a\\)\\1", "abaa", "[aa][a]" },
        .{ 0, "[]a]*$", "x]a]", "[]a]]" },
        .{ 0, "[^\\n]*", "ab\ncd", "[ab]" },
        .{ 0, "x$y", "x$y", "[x$y]" },
        .{ 0, "\\(ab\\|a\\)\\(c\\|bcd\\)", "abcd", "[abcd][a][bcd]" },
        .{ 1, "(a|ab)(c|bcd)?", "abcd", "[abcd][a][bcd]" },
        .{ 1, "(a*)*b", "aaab", "[aaab][aaa]" },
        .{ 1, "^[[:space:]]*#[[:blank:]]*(un)?def", "  # undef", "[  # undef][un]" },
        .{ 1, "a{2}|b+", "abbaa", "[bb]" },
        .{ 1, "\\.o$|x", "a.o", "[.o]" },
        .{ 1, "()x", "x", "[x][]" },
        .{ 1, "abc", "ab", null },
        .{ 1, "\\bfoo\\b", "afoo foo", "[foo]" },
    }) |case| {
        errdefer std.debug.print("{s} on {s}\n", .{ case[1], case[2] });
        const re = try compile(a, case[1], .{ .extended = case[0] == 1 });
        var caps: [10]?Span = @splat(null);
        const found = try re.search(a, case[2], 0, true, &caps);
        try t.expectEqual(case[3] != null, found);
        if (case[3]) |want| {
            var got: ArrayList(u8) = .empty;
            for (caps[0..re.groups]) |cap| {
                try got.append(a, '[');
                if (cap) |s| try got.appendSlice(a, case[2][s.from..s.to]);
                try got.append(a, ']');
            }
            try t.expectEqualStrings(want, got.items);
        }
    }
    for ([_]S{ "\\(a", "[a", "a\\{2", "\\2" }) |bad| try t.expectError(error.InvalidRegex, compile(a, bad, .{}));
}
