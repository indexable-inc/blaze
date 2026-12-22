//! Tuple rows, list helpers of the library, orders, and casts into odd widths.
const std = @import("std");
const mem = std.mem;

const Kind = enum(u8) { none = 0, some = 3, many = 9 };
const Id = packed struct(u32) { index: u31, local: bool };
const Slot = struct { kind: Kind, name: []const u8, at: u32, next: ?u16 = null };

fn kindOf(byte: u8) error{BadKind}!Kind {
    return std.enums.fromInt(Kind, byte) orelse error.BadKind;
}

fn first(text: []const u8) !?[]const u8 {
    return cutAt(text) catch |err| switch (err) {
        error.Missing => null,
        else => return err,
    };
}

fn cutAt(text: []const u8) error{ Missing, Empty }![]const u8 {
    if (text.len == 0) return error.Empty;
    const parts = mem.cutScalar(u8, text, '=') orelse return error.Missing;
    return parts[1];
}

fn weigh(order: std.math.Order) i64 {
    return switch (order) {
        .lt => 1,
        .eq => 20,
        .gt => 300,
    };
}

fn sumTo(n: i64) i64 {
    return n + 1;
}

fn lists(seed: u32) [3]u32 {
    return .{ seed, seed + 1, seed + 2 };
}

pub fn run() i64 {
    var sum: i64 = 0;
    const Row = struct { []const u8, []const u8, i64 };
    for ([_]Row{
        .{ "  a=b ", "a=b", 5 },
        .{ "\t\tlong\n", "long", 70 },
        .{ "", "", 900 },
    }) |row| {
        if (mem.eql(u8, mem.trim(u8, row[0], " \t\n"), row[1])) sum += row[2];
        sum += @intCast(mem.trimStart(u8, row[0], " \t").len + 10 * mem.trimEnd(u8, row[0], " \n").len);
    }
    var it = mem.splitScalar(u8, "one,two,,four", ',');
    while (it.next()) |part| sum = sum * 3 + @as(i64, @intCast(part.len));
    var words = mem.tokenizeAny(u8, " x  yy zzz ", " ");
    while (words.next()) |part| sum = sum * 3 + @as(i64, @intCast(part.len));
    if (mem.find(u8, "needle in hay", "in")) |at| sum += @intCast(at);
    if (mem.find(u8, "hay", "needle") == null) sum += 7;
    sum += weigh(mem.order(u8, "abc", "abd")) + weigh(std.math.order(@as(u32, 4), 4)) + weigh(mem.order(u8, "b", "ab"));
    for ([_]u8{ 0, 1, 3, 9, 10 }) |byte| {
        const kind = kindOf(byte) catch continue;
        sum += @backingInt(kind);
    }
    for (std.enums.values(Kind)) |kind| sum = sum * 2 + @backingInt(kind);
    var slots: [2]Slot = undefined;
    for (&slots, 0..) |*slot, i| slot.* = .{ .kind = .many, .name = "slot", .at = @intCast(i) };
    for (slots) |slot| sum += slot.at;
    for (lists(1), lists(4)) |a, b| sum += a * b;
    if ((first("k=value") catch null)) |v| sum += @intCast(v.len);
    if ((first("nothing") catch null) == null) sum += 13;
    for ([_]u64{ 5, 1 << 31, 1 << 40 }) |wide| {
        const index = std.math.cast(u31, wide) orelse continue;
        const id: Id = .{ .index = index, .local = true };
        if (id == Id{ .index = 5, .local = true }) sum += id.index;
    }
    const near: u31 = @intCast(sumTo(sum) - sum);
    return sum + near;
}
