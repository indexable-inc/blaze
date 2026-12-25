//! The values of an enum's variants: each fits the type of the tag, and no two are the same.
const std = @import("std");
const ids = @import("../ids.zig");
const query = @import("../types/query.zig");
const lower = @import("lower.zig");
const constants = @import("../types/solve/constant.zig");
const Context = @import("context.zig").Context;
const ty = @import("../types/ty.zig");
const propagate = @import("coherence.zig").propagate;
const Def = ids.Def;
const Error = query.Error;

/// The bits of an integer type and its largest value.
const Range = struct {
    mask: u128,
    max: u128,

    fn of(int: ty.Prim) ?Range {
        const width: u7, const signed = switch (int) {
            .i8 => .{ 8, true },
            .i16 => .{ 16, true },
            .i32 => .{ 32, true },
            .i64 => .{ 64, true },
            .i128 => .{ 0, true },
            .u8 => .{ 8, false },
            .u16 => .{ 16, false },
            .u32 => .{ 32, false },
            .u64 => .{ 64, false },
            .u128 => .{ 0, false },
            else => return null,
        };
        const all = @as(u128, std.math.maxInt(u128)) >> (0 -% width);
        return .{ .mask = all, .max = if (signed) all >> 1 else all };
    }
};

pub fn check(q: anytype, d: Def, adt: *const query.Adt) Error!void {
    const declared = for (adt.variants) |v| {
        if (v.discriminant == .explicit) break true;
    } else false;
    // Counting from zero repeats nothing, and needs a named type to end.
    if (!declared and adt.repr.int == null) return;
    const int = adt.repr.int orelse .isize;
    const range = Range.of(q.types.fixed(int)) orelse return q.gap(d, "representation of an enum");
    const a = q.types.allocator();
    const seen = try a.alloc(u128, adt.variants.len);
    defer a.free(seen);
    var next: ?u128 = 0;
    for (adt.variants, seen) |v, *out| {
        if (v.discriminant == .explicit) {
            var c: Context = .{ .regions = 0 };
            const term = try lower.constant(q, v.def, &c, q.node(v.def).variant.discriminant, .prim(int));
            const value = if (q.types.tag(term) == .ct_unevaluated)
                constants.value(q, term, q.types) catch |err| return propagate(q, v.def, err)
            else
                term;
            // Without the parts that evaluate, or where the value waits for an argument that no variant may name.
            const known = value orelse return;
            if (q.types.tag(known) != .ct_int) return q.gap(v.def, "value of a variant");
            const n = q.types.get(known).ct_int;
            next = (@as(u128, n.w3) << 96 | @as(u128, n.w2) << 64 | @as(u128, n.w1) << 32 | n.w0) & range.mask;
        }
        out.* = next orelse return q.fail(v.def, "E0370");
        next = if (out.* == range.max) null else (out.* +% 1) & range.mask;
    }
    if (!declared) return;
    std.mem.sortUnstable(u128, seen, {}, std.sort.asc(u128));
    for (seen[0..seen.len -| 1], seen[@min(1, seen.len)..]) |x, y| if (x == y) return q.fail(d, "E0081");
}
