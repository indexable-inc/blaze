//! Version and requirement borrow their input. Build metadata does not enter precedence.
const std = @import("std");
const mem = std.mem;
const Order = std.math.Order;
const Text = []const u8;
const math = std.math;
const Error = error{ InvalidVersion, InvalidRequirement, TooManyComparators };

pub const Version = struct {
    major: u64,
    minor: u64 = 0,
    patch: u64 = 0,
    pre: Text = "",

    pub fn parse(s: Text) Error!Version {
        var input = s;
        const major = try number(&input);
        if (!take(&input, '.')) return error.InvalidVersion;
        const minor = try number(&input);
        if (!take(&input, '.')) return error.InvalidVersion;
        const patch = try number(&input);
        return .{ .major = major, .minor = minor, .patch = patch, .pre = try suffix(input) };
    }

    pub fn compatible(a: Version, b: Version) bool {
        if (a.major != b.major) return false;
        if (a.major != 0) return true;
        if (a.minor != b.minor) return false;
        return a.minor != 0 or a.patch == b.patch;
    }

    fn numeric(a: Version, b: Version, fields: u2) Order {
        if (a.major != b.major) return math.order(a.major, b.major);
        if (fields < 2) return .eq;
        if (a.minor != b.minor) return math.order(a.minor, b.minor);
        if (fields < 3) return .eq;
        return math.order(a.patch, b.patch);
    }

    pub fn order(a: Version, b: Version) Order {
        const result = a.numeric(b, 3);
        if (result != .eq) return result;
        return preOrder(a.pre, b.pre);
    }
};

fn take(input: *Text, ch: u8) bool {
    if (input.len == 0 or input.*[0] != ch) return false;
    input.* = input.*[1..];
    return true;
}

fn number(input: *Text) Error!u64 {
    var n: u64 = 0;
    var len: usize = 0;
    for (input.*) |c| {
        if (!std.ascii.isDigit(c)) break;
        const d = c - '0';
        if (n > (math.maxInt(u64) - @as(u64, d)) / 10) return error.InvalidVersion;
        n = n * 10 + d;
        len += 1;
    }
    if (len == 0 or (len > 1 and input.*[0] == '0')) return error.InvalidVersion;
    input.* = input.*[len..];
    return n;
}

fn digits(s: Text) bool {
    for (s) |c| if (!std.ascii.isDigit(c)) return false;
    return true;
}

fn validate(s: Text, pre: bool) Error!void {
    var it = mem.splitScalar(u8, s, '.');
    while (it.next()) |id| {
        if (id.len == 0) return error.InvalidVersion;
        for (id) |c| if (c != '-' and !std.ascii.isAlphanumeric(c)) return error.InvalidVersion;
        if (pre and id.len > 1 and id[0] == '0' and digits(id)) return error.InvalidVersion;
    }
}

fn suffix(s: Text) Error!Text {
    if (s.len == 0) return "";
    var rest = s;
    if (mem.cutScalar(u8, s, '+')) |parts| {
        try validate(parts[1], false);
        rest = parts[0];
    }
    if (rest.len == 0) return "";
    if (!take(&rest, '-')) return error.InvalidVersion;
    try validate(rest, true);
    return rest;
}

fn preOrder(a: Text, b: Text) Order {
    if (a.len == 0) return if (b.len == 0) .eq else .gt;
    if (b.len == 0) return .lt;
    var left = mem.splitScalar(u8, a, '.');
    var right = mem.splitScalar(u8, b, '.');
    while (left.next()) |x| {
        const y = right.next() orelse return .gt;
        if (mem.eql(u8, x, y)) continue;
        // Numeric identifiers need not fit any machine integer.
        const dx = digits(x);
        if (dx != digits(y)) return if (dx) .lt else .gt;
        if (dx and x.len != y.len) return math.order(x.len, y.len);
        return mem.order(u8, x, y);
    }
    return if (right.next() == null) .eq else .lt;
}

fn wild(s: Text) bool {
    return s.len == 1 and (s[0] == '*' or s[0] == 'x' or s[0] == 'X');
}

const Op = enum { exact, lt, le, gt, ge, tilde, caret };

const Comparator = struct {
    base: Version,
    fields: u2,
    op: Op,

    fn operator(s: *Text) ?Op {
        if (take(s, '>')) return if (take(s, '=')) .ge else .gt;
        if (take(s, '<')) return if (take(s, '=')) .le else .lt;
        if (take(s, '=')) return .exact;
        if (take(s, '~')) return .tilde;
        if (take(s, '^')) return .caret;
        return null;
    }

    fn parse(text: Text) Error!Comparator {
        var s = mem.trim(u8, text, " ");
        const op = operator(&s);
        s = mem.trimStart(u8, s, " ");
        var c: Comparator = .{ .base = .{ .major = try number(&s) }, .fields = 1, .op = op orelse .caret };
        var wildcard = false;
        for ([_]*u64{ &c.base.minor, &c.base.patch }) |field| {
            if (!take(&s, '.')) break;
            if (s.len != 0 and wild(s[0..1])) {
                wildcard = true;
                s = s[1..];
                if (op == null) c.op = .exact;
            } else {
                if (wildcard) return error.InvalidRequirement;
                field.* = try number(&s);
                c.fields += 1;
            }
        }
        if (c.fields == 3) c.base.pre = try suffix(s) else if (s.len != 0) return error.InvalidRequirement;
        return c;
    }

    fn accepts(c: Comparator, v: Version, admit: *bool) bool {
        const b = c.base;
        const n = v.numeric(b, c.fields);
        if (n == .eq and b.pre.len != 0) admit.* = true;
        const cmp = if (n == .eq and c.fields == 3) preOrder(v.pre, b.pre) else n;
        const exact = cmp == .eq and (c.fields == 3 or v.pre.len == 0);
        return switch (c.op) {
            .lt => cmp == .lt,
            .le => cmp == .lt or exact,
            .gt => cmp == .gt,
            .ge => cmp == .gt or exact,
            .exact => exact,
            .tilde => v.major == b.major and (c.fields == 1 or v.minor == b.minor) and (cmp == .gt or exact),
            .caret => if (c.fields == 3) v.compatible(b) and cmp != .lt else v.major == b.major and
                (c.fields == 1 or (if (b.major == 0) v.minor == b.minor else v.minor >= b.minor)),
        };
    }
};

pub const Req = struct {
    // Keep common ranges allocation-free and avoid reserving space for 32 clauses.
    first: [2]Comparator = undefined,
    count: u8 = 0,
    tail: Text = "",

    pub fn parse(s: Text) Error!Req {
        if (wild(mem.trim(u8, s, " "))) return .{};
        var r: Req = .{};
        var remain = s;
        while (true) {
            if (r.count == 32) return error.TooManyComparators;
            if (r.count == r.first.len) r.tail = remain;
            const parts = mem.cutScalar(u8, remain, ',');
            const clause = try Comparator.parse(if (parts) |p| p[0] else remain);
            if (r.count < r.first.len) r.first[r.count] = clause;
            r.count += 1;
            remain = if (parts) |p| p[1] else break;
        }
        return r;
    }

    pub fn matches(r: *const Req, v: Version) bool {
        // A single clause with a matching numeric triple admits prereleases for
        // the conjunction. No other prerelease passes, even under '*'.
        var admit = v.pre.len == 0;
        for (r.first[0..@min(r.count, r.first.len)]) |c| if (!c.accepts(v, &admit)) return false;
        if (r.tail.len != 0) {
            var it = mem.splitScalar(u8, r.tail, ',');
            while (it.next()) |text| {
                const c = Comparator.parse(text) catch unreachable; // validated in parse
                if (!c.accepts(v, &admit)) return false;
            }
        }
        return admit;
    }
};

test "rust.package requirements and prerelease gates" {
    const t = std.testing;
    const Case = struct { Text, Text, bool };
    for ([_]Case{
        .{ "*", "0.0.1-dev", false },
        .{ "x", "1.0.0", true },
        .{ "1", "2.0.0", false },
        .{ "1.2.3", "1.9.0", true },
        .{ "^0", "0.9.0", true },
        .{ "^0.0", "0.0.9", true },
        .{ "^0.0.1", "0.0.2", false },
        .{ "0.2.1", "0.2.7", true },
        .{ "0.2.1", "0.3.0", false },
        .{ "~1.1", "1.2.0", false },
        .{ "~1.0.1", "1.0.2", true },
        .{ "1.2.*", "1.3.0", false },
        .{ "1.x.X", "1.3.0", true },
        .{ "=1.2", "1.2.9", true },
        .{ "=1.2.0+004", "1.2.0+build", true },
        .{ "> 1.2", "1.2.1", false },
        .{ ">= 1.2.3-alpha.2, < 2", "1.2.3-alpha.10", true },
        .{ ">= 1.2.3-alpha.2, < 2", "1.2.4-alpha.10", false },
        .{ ">= 1.0, <= 1.3, > 1.1", "1.1.1", false },
        .{ "^1.0.0-a", "1.0.0", true },
        .{ "<1.0.0, >=1.0.0-3", "1.0.0-a", true },
    }) |row| {
        const req = try Req.parse(row[0]);
        try t.expectEqual(row[2], req.matches(try Version.parse(row[1])));
    }
    for ([_]Text{ "1", "1.2", "1.2.03", "1.0.0-01", "1.0.0+a..b", "1.0.0-", "18446744073709551616.0.0" }) |s|
        try t.expectError(error.InvalidVersion, Version.parse(s));
    for ([_]Text{ "", "~*", "1.*.2", "1,", "1 || 2", "1.2-pre", "1.x.0", ">=1 <2" }) |s| {
        if (Req.parse(s)) |_| return error.TestUnexpectedResult else |_| {}
    }
}

test "rust.package precedence, compatibility and comparator limits" {
    const t = std.testing;
    const sorted = [_]Text{
        "0.0.0",
        "0.0.1",
        "0.1.0",
        "0.1.1",
        "1.0.0-0",
        "1.0.0-99",
        "1.0.0-100",
        "1.0.0-18446744073709551616",
        "1.0.0-18446744073709551617",
        "1.0.0-A",
        "1.0.0-a",
        "1.0.0-a.1",
        "1.0.0-a.2",
        "1.0.0-a.11",
        "1.0.0-a.b",
        "1.0.0-b",
        "1.0.0",
        "1.0.1",
        "1.1.0",
        "2.0.0",
        "18446744073709551615.0.0",
    };
    var previous = try Version.parse(sorted[0]);
    for (sorted[1..]) |text| {
        const next = try Version.parse(text);
        try t.expectEqual(Order.lt, previous.order(next));
        try t.expectEqual(Order.gt, next.order(previous));
        try t.expectEqual(Order.eq, next.order(next));
        previous = next;
    }
    const Class = struct { Text, Text, bool };
    for ([_]Class{
        .{ "0.0.0", "0.0.1", false },
        .{ "0.0.1", "0.0.1-alpha", true },
        .{ "0.1.1", "0.1.2", true },
        .{ "0.1.1", "0.2.1", false },
        .{ "1.0.0", "1.1.0", true },
        .{ "1.0.0", "2.0.0", false },
    }) |row| {
        const a = try Version.parse(row[0]);
        const b = try Version.parse(row[1]);
        try t.expectEqual(row[2], a.compatible(b));
        try t.expectEqual(row[2], b.compatible(a));
    }
    const repeated = comptime blk: {
        var out: [31 * 4]u8 = undefined;
        for (0..31) |i| @memcpy(out[i * 4 ..][0..4], ">=1,");
        break :blk out;
    };
    const bounded = try Req.parse(&repeated ++ "<2");
    try t.expect(bounded.matches(try Version.parse("1.0.0")));
    try t.expect(!bounded.matches(try Version.parse("2.0.0")));
    try t.expectError(error.TooManyComparators, Req.parse(&repeated ++ ">=1,<2"));
}
