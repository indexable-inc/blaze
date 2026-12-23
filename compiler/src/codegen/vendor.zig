//! The instruction behind an intrinsic that LLVM has for one processor, and the registers that it uses.
const std = @import("std");
const arm = @import("aarch64/vendor.zig");
const x86 = @import("x86_64/vendor.zig");
const Target = @import("../ir/ssa/mod.zig").convention.Target;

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

    /// The feature whose processors have an encoding of their own for it, where the name of the intrinsic does not say so.
    pub fn older(row: Row) ?[]const u8 {
        return switch (row) {
            .arm => null,
            .x86 => |r| r.older(),
        };
    }

    /// `vex`: in the encoding that `older` speaks of.
    pub fn call(row: Row, a: std.mem.Allocator, args: []const Shape, out: []const Shape, vex: bool) !Call {
        return switch (row) {
            .arm => |r| r.call(a, args, out),
            .x86 => |r| r.call(a, args, out, vex),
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
