const std = @import("std");
const lexer = @import("../../front/lexer.zig");
const ty = @import("../typeck/types.zig");
const primitive = @import("../typeck/builtins.zig").primitiveFromName;

pub const Literal = union(enum) {
    concrete: u32,
    integer,
    float,
    string,
    unknown,
};

fn integer(text: []const u8) Literal {
    const radix: u8 = if (text.len >= 2 and text[0] == '0') switch (text[1]) {
        'x' => 16,
        'o' => 8,
        'b' => 2,
        else => 10,
    } else 10;
    const start: usize = if (radix == 10) 0 else 2;
    var digits = false;
    for (text[start..], start..) |c, i| {
        if (c == '_') continue;
        if (c == 'i' or c == 'u') {
            if (!digits) return .unknown;
            return .{ .concrete = primitive(text[i..]) orelse return .unknown };
        }
        if (!std.ascii.isHex(c) or (radix != 16 and c >= '0' + radix)) return .unknown;
        digits = true;
    }
    return if (digits) .integer else .unknown;
}

pub fn classifyToken(tag: lexer.TokenTag, text: []const u8) Literal {
    return switch (tag) {
        .kw_true, .kw_false => .{ .concrete = ty.TY_BOOL },
        .char_lit => .{ .concrete = ty.TY_CHAR },
        .byte_lit => .{ .concrete = ty.TY_U8 },
        .str_lit, .raw_str_lit => .string,
        .int_lit => integer(text),
        .float_lit => blk: {
            for (text, 0..) |c, i| switch (c) {
                '0'...'9', '.', '_', 'e', 'E', '-', '+' => {},
                'f' => break :blk .{ .concrete = primitive(text[i..]) orelse return .unknown },
                else => break :blk .unknown,
            };
            break :blk .float;
        },
        else => .unknown,
    };
}

pub fn intLiteralSuffix(raw: []const u8) ?u32 {
    return switch (integer(raw)) {
        .concrete => |t| t,
        .integer, .float, .string, .unknown => null,
    };
}

pub fn inferIntLitType(raw: []const u8, hint: u32) u32 {
    return intLiteralSuffix(raw) orelse switch (hint) {
        ty.TY_U128, ty.TY_I128, ty.TY_U8...ty.TY_ISIZE => hint,
        // Lowering treats an unconstrained machine word as provisional, so
        // later array uses and range endpoints can still refine its width.
        // Checked literals have already been defaulted by Infer.
        else => ty.TY_U64,
    };
}

test "literal suffixes distinguish hex digits from floats" {
    try std.testing.expect(classifyToken(.int_lit, "0xff32") == .integer);
    try std.testing.expectEqual(ty.TY_U16, classifyToken(.int_lit, "0xff_u16").concrete);
    try std.testing.expectEqual(ty.TY_F32, classifyToken(.float_lit, "1e-3f32").concrete);
    try std.testing.expect(classifyToken(.float_lit, "1f128") == .unknown);
    try std.testing.expect(classifyToken(.int_lit, "42foo") == .unknown);
}
