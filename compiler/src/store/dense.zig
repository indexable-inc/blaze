//! Memory of values as bytes that may be saved, hashed or compared. Padding, unused bits and addresses hold
//! what this process had there, so a type with any of them does not compile here.
//! Every record or key that is made from a value's own memory goes through this file.
const std = @import("std");

pub fn bytes(items: anytype) []const u8 {
    comptime check(std.meta.Child(@TypeOf(items)));
    return std.mem.sliceAsBytes(items);
}

pub fn one(item: anytype) []const u8 {
    comptime check(std.meta.Child(@TypeOf(item)));
    return std.mem.asBytes(item);
}

fn check(comptime T: type) void {
    if (!dense(T)) {
        @compileError(@typeName(T) ++ " has padding, unused bits or an address: its memory differs between runs");
    }
}

pub fn dense(comptime T: type) bool {
    return switch (@typeInfo(T)) {
        // A byte that is 0 or 1.
        .bool => true,
        .int => |x| @sizeOf(T) * 8 == x.bits,
        .@"enum" => |x| dense(x.tag_type),
        .float => |x| @sizeOf(T) * 8 == x.bits,
        .array => |x| dense(x.child),
        .@"struct" => |x| {
            if (x.layout == .@"packed") return @sizeOf(T) * 8 == @bitSizeOf(T);
            var size: usize = 0;
            for (x.field_types, x.field_attrs) |F, attrs| {
                if (attrs.@"comptime") continue;
                if (!dense(F)) return false;
                size += @sizeOf(F);
            }
            return size == @sizeOf(T);
        },
        else => false,
    };
}

test "store.dense refuses every type whose memory is not all value" {
    const t = std.testing;
    inline for (.{
        .{ true, u8 },
        .{ true, enum(u8) { a } },
        .{ true, [3]extern struct { a: u32, b: [4]u8 } },
        .{ true, struct { a: u64, b: bool, c: [7]u8 } },
        .{ true, packed struct(u16) { a: u3, b: u13 } },
        .{ false, u5 },
        .{ false, enum(u3) { a } },
        .{ false, extern struct { a: u8, b: u32 } },
        .{ false, struct { a: u32, b: u8 } },
        .{ false, *u8 },
        .{ false, []const u8 },
        .{ false, ?u32 },
        .{ false, union(enum) { a: u32 } },
    }) |row| try t.expectEqual(row[0], comptime dense(row[1]));
}
