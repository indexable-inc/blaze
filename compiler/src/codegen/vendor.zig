//! The instruction behind an intrinsic that LLVM has for one processor, and the registers that it uses.
const std = @import("std");
const arm = @import("aarch64/vendor.zig");
const x86 = @import("x86_64/vendor.zig");
const Target = @import("../ir/ssa/convention.zig").Target;

/// What the call passes or returns. `size`: bytes of one element; `count`: how many a vector has.
pub const Shape = union(enum) {
    vector: struct { size: u8, count: u8 },
    float: u8,
    int: u8,
    pointer,
    /// The instruction holds the number.
    constant: i128,

    pub fn eql(a: Shape, b: Shape) bool {
        return std.meta.eql(a, b);
    }
};
/// Text for the assembler. `in`: a register for each argument that is no constant; `out`: one for each result.
pub const Call = struct { text: []const u8, in: []const []const u8, out: []const []const u8 };

pub const Row = union(enum) {
    arm: arm.Row,
    x86: x86.Row,

    /// Whether the instruction holds this one of `count` arguments.
    pub fn immediate(row: Row, index: usize, count: usize) bool {
        return switch (row) {
            inline else => |r| r.immediate(index, count),
        };
    }

    pub fn call(row: Row, a: std.mem.Allocator, args: []const Shape, out: []const Shape) !Call {
        return switch (row) {
            inline else => |r| r.call(a, args, out),
        };
    }
};

/// Null for a name that no row covers.
pub fn find(target: Target, link: []const u8) ?Row {
    return switch (target) {
        .apple_arm64, .aapcs64 => .{ .arm = arm.find(link) orelse return null },
        .sysv, .win64 => .{ .x86 = x86.find(link) orelse return null },
    };
}
