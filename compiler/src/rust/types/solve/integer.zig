//! The sealed traits of integers of any width. The types alone decide them:
//! no impl exists, and none can be written.
const std = @import("std");
const ty = @import("../ty.zig");
const LangItem = @import("../query.zig").LangItem;
const Status = @import("root.zig").Status;

const Shape = struct {
    signed: bool,
    arbitrary: bool,
    /// The widths on the smallest and the largest target.
    least: u32,
    most: u32,

    fn of(t: ty.Kind) ?Shape {
        return switch (t) {
            .arbitrary_int => |v| .{
                .signed = v.value.signed,
                .arbitrary = true,
                .least = v.value.bits,
                .most = v.value.bits,
            },
            .prim => |p| switch (p) {
                .isize, .usize => .{ .signed = p == .isize, .arbitrary = false, .least = 16, .most = 64 },
                inline .i8, .i16, .i32, .i64, .i128, .u8, .u16, .u32, .u64, .u128 => |k| blk: {
                    const bits = comptime std.fmt.parseInt(u32, @tagName(k)[1..], 10) catch unreachable;
                    break :blk .{ .signed = @tagName(k)[0] == 'i', .arbitrary = false, .least = bits, .most = bits };
                },
                .bool, .char, .str, .never, .f16, .f32, .f64, .f128 => null,
            },
            else => null,
        };
    }

    /// `a` has every value of `b` on every target.
    fn holds(a: Shape, b: Shape) bool {
        if (a.signed == b.signed) return a.least >= b.most;
        return a.signed and a.least > b.most;
    }
};

/// Whether the type can still become an integer. Only a bound, which is asked first, can make a parameter or
/// an opaque type one.
fn open(ts: ty.Types, t: ty.Term) bool {
    return switch (ts.get(t)) {
        .infer => true,
        // Outside its own function, where a variable stands for it, an opaque type has its bounds only.
        .alias => |x| x.kind != .opaque_ and t.isLocal(),
        else => false,
    };
}

/// Null when `lang` is not one of these traits. `args` are shallow.
pub fn decide(ts: ty.Types, lang: ?LangItem, args: []const ty.Term) ?Status {
    const item = lang orelse return null;
    switch (item) {
        .arbitrary_int, .arbitrary_signed => {
            const k = ts.get(args[0]);
            if (k == .infer and k.infer.kind != .general) return .no;
            if (open(ts, args[0])) return .ambiguous;
            const shape = Shape.of(k) orelse return .no;
            return if (shape.arbitrary and (item == .arbitrary_int or shape.signed)) .yes else .no;
        },
        .int_from, .int_try_from => {
            // Both want two different types, so one variable twice fails.
            if (args[0] == args[1]) return .no;
            const keys = [_]ty.Kind{ ts.get(args[0]), ts.get(args[1]) };
            var shapes: [2]?Shape = undefined;
            for (keys, &shapes, args[0..2]) |k, *s, arg| {
                s.* = .of(k);
                if (s.* == null and (!open(ts, arg) or (k == .infer and k.infer.kind == .float))) return .no;
            }
            // A literal has a standard type unless something names another: `let x: u8 = 0.into()` has one
            // impl, that of `T` for `T`.
            for (keys, 0..) |k, i| {
                if (k == .infer and k.infer.kind == .int) if (shapes[1 - i]) |other| if (!other.arbitrary) return .no;
            }
            const to = shapes[0] orelse return .ambiguous;
            const from = shapes[1] orelse return .ambiguous;
            if (!to.arbitrary and !from.arbitrary) return .no;
            return if (to.holds(from) == (item == .int_from)) .yes else .no;
        },
        else => return null,
    }
}

test "rust.types.solve integer traits compare ranges on every target" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    var local: ty.Types.Local = undefined;
    try local.init(t.allocator);
    defer local.deinit();
    const ts: ty.Types = .{ .global = global, .local = &local };
    const wide = struct {
        fn make(types: ty.Types, signed: bool, bits: u7) !ty.Term {
            return types.make(.{ .arbitrary_int = .{ .value = .{ .signed = signed, .bits = bits } } });
        }
    }.make;
    const @"u3" = try wide(ts, false, 3);
    const @"i4" = try wide(ts, true, 4);
    const @"u65" = try wide(ts, false, 65);
    const @"u24" = try wide(ts, false, 24);
    const param = try ts.make(.{ .param = .{ .index = 0, .name = .empty } });
    const fresh = try ts.make(.{ .infer = .{ .id = 0, .kind = .general } });
    const literal = try ts.make(.{ .infer = .{ .id = 1, .kind = .int } });
    const Case = struct { ty.Term, ty.Term, Status, Status };
    for ([_]Case{
        .{ .prim(.u16), @"u3", .yes, .no },
        .{ @"u3", .prim(.u8), .no, .yes },
        .{ @"i4", @"u3", .yes, .no },
        .{ @"u3", @"i4", .no, .yes },
        .{ @"u3", @"u3", .no, .no },
        .{ .prim(.u16), .prim(.u8), .no, .no },
        .{ @"u65", .usize, .yes, .no },
        .{ .usize, @"u24", .no, .yes },
        .{ @"u24", .usize, .no, .yes },
        .{ .prim(.char), param, .no, .no },
        .{ param, param, .no, .no },
        .{ param, @"u3", .no, .no },
        .{ fresh, @"u3", .ambiguous, .ambiguous },
        .{ .prim(.u8), literal, .no, .no },
        .{ .prim(.u8), fresh, .ambiguous, .ambiguous },
        .{ @"u24", literal, .ambiguous, .ambiguous },
    }) |case| {
        try t.expectEqual(case[2], decide(ts, .int_from, &.{ case[0], case[1] }));
        try t.expectEqual(case[3], decide(ts, .int_try_from, &.{ case[0], case[1] }));
    }
    try t.expectEqual(.yes, decide(ts, .arbitrary_signed, &.{@"i4"}));
    try t.expectEqual(.no, decide(ts, .arbitrary_signed, &.{@"u3"}));
    try t.expectEqual(.no, decide(ts, .arbitrary_int, &.{param}));
    try t.expectEqual(null, decide(ts, .copy, &.{@"u3"}));
}
