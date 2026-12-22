//! Coercions between a type and the same type with a witness.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const free = @import("../../types/witness.zig").free;
const Term = ty.Term;

const Bare = struct {
    ts: ty.Types,

    pub fn visit(b: Bare, t: Term) std.mem.Allocator.Error!Term {
        if (!b.ts.flags(t).has_via) return t;
        const k = b.ts.get(t);
        return if (k == .via) b.visit(k.via.ty) else fold.mapChildren(b.ts, t, b);
    }
};

/// A variable may already stand for a witness type.
pub fn mentions(c: anytype, t: Term) !bool {
    const f = c.ts.flags(t);
    return f.has_via or f.has_infer and c.ts.flags(try c.table.resolve(t)).has_via;
}

/// Coerces between types that differ only by freely converting witnesses.
/// Null leaves the pair to the other coercions.
pub fn convert(c: anytype, e: anytype, a: Term, b: Term) anyerror!?Term {
    const eq = @import("../../types/relate.zig").eq;
    const x = c.ts.get(a);
    const y = c.ts.get(b);
    // A literal has a number's own type before it takes a witness.
    if (x == .infer and x.infer.kind != .general and y == .via and try eq(&c.table, a, y.via.ty)) {
        try c.adjust(e, .witness, b);
        return b;
    }
    if (x == .infer or y == .infer or try eq(&c.table, a, b)) return null;
    const from = try c.table.resolve(a);
    const to = try c.table.resolve(b);
    if (x == .ref and y == .ref and (x.ref.mutability == .mut or y.ref.mutability == .not)) {
        const inner = c.ts.field(from, .ref, .ty);
        if (try eq(&c.table, try free(c.ts, inner), try free(c.ts, c.ts.field(to, .ref, .ty)))) {
            const borrow = try c.ts.make(.{ .ref = .{ .ty = inner, .region = .re_erased, .mutability = y.ref.mutability } });
            try c.adjust(e, .{ .deref = null }, inner);
            try c.adjust(e, .{ .borrow = .{ .mutability = y.ref.mutability, .two_phase = false } }, borrow);
            try c.adjust(e, .witness, b);
            return b;
        }
    } else if (try eq(&c.table, try free(c.ts, from), try free(c.ts, to))) {
        try c.adjust(e, .witness, b);
        return b;
    }
    // Only the witnesses differ, inside a type that may depend on them.
    if (try eq(&c.table, try Bare.visit(.{ .ts = c.ts }, from), try Bare.visit(.{ .ts = c.ts }, to))) return c.fault(e, .mismatched_types, a, b);
    return null;
}
