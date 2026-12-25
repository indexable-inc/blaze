//! The formats of `printf`, for the shell's and for awk's.
const std = @import("std");
const tool = @import("tool.zig");
const S = tool.S;
const A = tool.A;
const Error = tool.Error;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const math = std.math;
const mem = std.mem;
const testing = std.testing;

pub const Arg = struct { text: S, number: f64, is_number: bool = false };

const Mode = union(enum) { awk, shell: *bool };

pub fn escapes(a: A, text: S, mode: Mode) Error!S {
    var out: ArrayList(u8) = .empty;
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
            const width: usize = if (mode == .shell and x == '0') 4 else 3;
            const end = i + @min(width, text.len - i);
            while (i < end and text[i] >= '0' and text[i] <= '7') : (i += 1) n = n * 8 + text[i] - '0';
            i -= 1;
            try out.append(a, @truncate(n));
        } else if (@import("regex.zig").control(x)) |byte| {
            try out.append(a, byte);
        } else if (x == '\\' or x == '"') {
            try out.append(a, x);
        } else switch (mode) {
            .awk => switch (x) {
                '\n' => {},
                '/' => try out.append(a, x),
                // Preserve unknown escapes for patterns written as strings.
                else => try out.appendSlice(a, &.{ '\\', x }),
            },
            .shell => |ended| switch (x) {
                '\'' => try out.append(a, x),
                'b' => try out.append(a, 8),
                'c' => {
                    ended.* = true;
                    return out.items;
                },
                else => try out.appendSlice(a, &.{ '\\', x }),
            },
        }
    }
    return out.items;
}

test "base escapes preserve awk patterns and shell output termination" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var ended = false;
    const text = "\\0101\\n\\/\\'\\\n\\b\\cend\\";
    try testing.expectEqualStrings("\x081\n/\\'\\b\\cend\\", try escapes(a, text, .awk));
    try testing.expectEqualStrings("A\n\\/'\\\n\x08", try escapes(a, text, .{ .shell = &ended }));
    try testing.expect(ended);
}

/// One number as `%.6g` and the like.
pub fn number(a: A, how: S, n: f64) Error!S {
    return format(a, how, &.{.{ .text = "", .number = n, .is_number = true }});
}

pub fn format(a: A, how: S, args: []const Arg) Error!S {
    var out: ArrayList(u8) = .empty;
    var used: usize = 0;
    var i: usize = 0;
    while (i < how.len) {
        if (how[i] != '%') {
            try out.append(a, how[i]);
            i += 1;
            continue;
        }
        if (i + 1 < how.len and how[i + 1] == '%') {
            try out.append(a, '%');
            i += 2;
            continue;
        }
        i += try one(a, &out, how[i..], args, &used);
    }
    return out.items;
}

/// Writes what the directive at the start of `how` gives, and returns its length.
pub fn one(a: A, out: *ArrayList(u8), how: S, args: []const Arg, used: *usize) Error!usize {
    var i: usize = 1;
    var left = false;
    var zero = false;
    var plus: S = "";
    var alt = false;
    while (i < how.len) : (i += 1) switch (how[i]) {
        '-' => left = true,
        '0' => zero = true,
        '+' => plus = "+",
        ' ' => if (plus.len == 0) {
            plus = " ";
        },
        '#' => alt = true,
        else => break,
    };
    var width: usize = 0;
    var digits: ?usize = null;
    for (0..2) |part| {
        if (part == 1) {
            if (i >= how.len or how[i] != '.') break;
            i += 1;
        }
        var n: usize = 0;
        if (i < how.len and how[i] == '*') {
            i += 1;
            const arg = next(args, used);
            const v: i64 = whole(arg.number);
            if (v < 0 and part == 0) left = true;
            n = @intCast(@min(@abs(v), 4096));
        } else while (i < how.len and std.ascii.isDigit(how[i])) : (i += 1) n = @min(n * 10 + how[i] - '0', 4096);
        if (part == 0) width = n else digits = n;
    }
    while (i < how.len and mem.findScalar(u8, "hlLqjzt", how[i]) != null) i += 1;
    if (i >= how.len) return error.Unsupported;
    const c = how[i];
    var text: ArrayList(u8) = .empty;
    var sign: S = "";
    var numeric = true;
    switch (c) {
        's', 'c' => {
            numeric = false;
            const arg = next(args, used);
            const s = if (c == 's')
                arg.text
            else if (arg.is_number)
                try a.dupe(u8, &.{@truncate(@as(u64, @bitCast(whole(arg.number))))})
            else
                arg.text[0..@min(1, arg.text.len)];
            try text.appendSlice(a, s[0..@min(s.len, digits orelse s.len)]);
        },
        'd', 'i', 'u', 'x', 'X', 'o' => {
            const v = whole(next(args, used).number);
            const signed = c == 'd' or c == 'i';
            sign = if (signed and v < 0) "-" else if (signed) plus else "";
            const m: u64 = if (signed) @abs(v) else @bitCast(v);
            const body = switch (c) {
                'x' => try fmt.allocPrint(a, "{x}", .{m}),
                'X' => try fmt.allocPrint(a, "{X}", .{m}),
                'o' => try fmt.allocPrint(a, "{o}", .{m}),
                else => try fmt.allocPrint(a, "{d}", .{m}),
            };
            if (alt and m != 0) sign = switch (c) {
                'x' => "0x",
                'X' => "0X",
                'o' => "0",
                else => sign,
            };
            if (digits) |d| {
                zero = false;
                for (body.len..@max(d, body.len)) |_| try text.append(a, '0');
            }
            try text.appendSlice(a, body);
        },
        'f', 'F', 'e', 'E', 'g', 'G' => {
            const v = next(args, used).number;
            sign = if (math.signbit(v)) "-" else plus;
            try real(a, &text, @abs(v), c, digits orelse 6, alt);
        },
        else => return error.Unsupported,
    }
    const size = sign.len + text.items.len;
    const pad = if (width > size) width - size else 0;
    if (!left and !(zero and numeric)) try out.appendNTimes(a, ' ', pad);
    try out.appendSlice(a, sign);
    if (!left and zero and numeric) try out.appendNTimes(a, '0', pad);
    try out.appendSlice(a, text.items);
    if (left) try out.appendNTimes(a, ' ', pad);
    return i + 1;
}

fn next(args: []const Arg, used: *usize) Arg {
    defer used.* += 1;
    return if (used.* < args.len) args[used.*] else .{ .text = "", .number = 0 };
}

fn whole(n: f64) i64 {
    if (n != n) return 0;
    return if (n >= 0x1p63) math.maxInt(i64) else if (n <= -0x1p63) math.minInt(i64) else @trunc(n);
}

fn real(a: A, out: *ArrayList(u8), v: f64, c: u8, digits: usize, alt: bool) Error!void {
    if (!math.isFinite(v)) return out.appendSlice(a, if (v != v) "nan" else "inf");
    switch (std.ascii.toLower(c)) {
        'f' => try out.appendSlice(a, try fmt.allocPrint(a, "{d:.[1]}", .{ v, digits })),
        'e' => {
            const text = try fmt.allocPrint(a, "{e:.[1]}", .{ v, digits });
            const at = mem.findScalar(u8, text, 'e').?;
            const power = fmt.parseInt(i32, text[at + 1 ..], 10) catch 0;
            try out.appendSlice(a, text[0..at]);
            try out.appendSlice(
                a,
                try fmt.allocPrint(a, "{c}{c}{d:0>2}", .{ c, @as(u8, if (power < 0) '-' else '+'), @abs(power) }),
            );
        },
        else => {
            const precise = @max(digits, 1);
            const text = try fmt.allocPrint(a, "{e:.[1]}", .{ v, precise - 1 });
            const power = fmt.parseInt(i32, text[mem.findScalar(u8, text, 'e').? + 1 ..], 10) catch 0;
            const start = out.items.len;
            if (power < -4 or power >= precise) {
                try real(a, out, v, c - 2, precise - 1, false);
                if (!alt) {
                    const at = mem.findScalarPos(u8, out.items, start, c - 2).?;
                    const tail = try a.dupe(u8, out.items[at..]);
                    out.shrinkRetainingCapacity(at);
                    trimZeros(out, start);
                    try out.appendSlice(a, tail);
                }
            } else {
                try real(a, out, v, 'f', @intCast(@as(i32, @intCast(precise)) - 1 - power), false);
                if (!alt) trimZeros(out, start);
            }
        },
    }
}

fn trimZeros(out: *ArrayList(u8), start: usize) void {
    if (mem.findScalarPos(u8, out.items, start, '.') == null) return;
    while (out.items[out.items.len - 1] == '0') out.items.len -= 1;
    if (out.items[out.items.len - 1] == '.') out.items.len -= 1;
}
