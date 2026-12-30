//! The values of an enum's variants: each fits the type of the tag, and no two are the same.
const std = @import("std");
const ids = @import("../ids.zig");
const query = @import("../types/query.zig");
const lower = @import("lower.zig");
const constants = @import("../types/solve/constant.zig");
const Context = @import("context.zig").Context;
const numbers = @import("../types/numbers.zig");
const ty = @import("../types/ty.zig");
const propagate = @import("coherence.zig").propagate;
const Def = ids.Def;
const Error = query.Error;

pub fn check(q: anytype, d: Def, adt: *const query.Adt) Error!void {
    const Written = struct {
        q: @TypeOf(q),
        int: ty.Prim,

        pub fn value(w: @This(), v: query.Adt.Variant) Error!?ty.Const {
            var c: Context = .{ .wraps = true };
            const term = try lower.constant(w.q, v.def, &c, w.q.node(v.def).variant.discriminant, .prim(w.int));
            if (w.q.types.tag(term) != .ct_unevaluated) return term;
            // Null without the parts that evaluate, or where the value waits for an argument that no variant may name.
            return constants.value(w.q, term, w.q.types) catch |err| return propagate(w.q, v.def, err);
        }
    };
    return checkValues(q, d, adt, Written{ .q = q, .int = tag(adt) });
}

fn tag(adt: *const query.Adt) ty.Prim {
    return adt.repr.int orelse .isize;
}

/// Refuses a variant after the last number of the type (E0370) and two of one number (E0081).
/// `source.value(v: Adt.Variant) Error!?ty.Const` gives the number that a variant is written with, or null to leave the
/// enum to a later check.
pub fn checkValues(q: anytype, d: Def, adt: *const query.Adt, source: anytype) Error!void {
    const declared = for (adt.variants) |v| {
        if (v.discriminant == .explicit) break true;
    } else false;
    // Counting from zero repeats nothing, and needs a named type to end.
    if (!declared and adt.repr.int == null) return;
    const int = numbers.integer(q.types, .prim(tag(adt))) orelse return q.gap(d, "representation of an enum");
    const last = int.range().end - 1;
    const a = q.types.allocator();
    const seen = try a.alloc(i130, adt.variants.len);
    defer a.free(seen);
    var next: i130 = 0;
    for (adt.variants, seen) |v, *out| {
        if (v.discriminant == .explicit) {
            const known = try source.value(v) orelse return;
            if (q.types.tag(known) != .ct_int) return q.gap(v.def, "value of a variant");
            next = numbers.value(q.types, q.types.get(known).ct_int);
        } else if (next > last) return q.fail(v.def, "E0370");
        out.* = next;
        next += 1;
    }
    if (!declared) return;
    std.mem.sortUnstable(i130, seen, {}, std.sort.asc(i130));
    for (seen[0..seen.len -| 1], seen[@min(1, seen.len)..]) |x, y| if (x == y) return q.fail(d, "E0081");
}
