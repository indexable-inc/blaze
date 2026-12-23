//! Missing evidence is null. A search that evaluated no inputs supplies none.
const std = @import("std");

pub const Evidence = union(enum) {
    proven,
    tested: u32,
    broken: []const u8,

    pub fn permitsRewrite(e: Evidence) bool {
        return e == .proven;
    }
};

/// Operations on fixed-width words. Addition and multiplication take place
/// modulo 2^width. Union and intersection of bit sets act independently on
/// each bit. Min and max require a total order with unique representations.
pub const Operation = enum {
    wrapping_add,
    wrapping_mul,
    minimum,
    maximum,
    bit_or,
    bit_and,
    bit_xor,

    pub fn unordered(op: Operation) Evidence {
        return switch (op) {
            .wrapping_add, .wrapping_mul, .minimum, .maximum, .bit_or, .bit_and, .bit_xor => .proven,
        };
    }
};

test "laws only proof permits a rewrite" {
    for ([_]Evidence{ .{ .tested = 256 }, .{ .broken = "f(0)" } }) |e|
        try std.testing.expect(!e.permitsRewrite());
    try std.testing.expect(Operation.wrapping_add.unordered().permitsRewrite());
}
