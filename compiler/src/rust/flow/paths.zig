//! The parts of a value that a move can take on their own.
const std = @import("std");
const g = @import("graph.zig");
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");

/// One step below a part, named the same way however a place writes it.
pub const Key = extern struct {
    parent: u32,
    index: u32,
    kind: enum(u32) { field, variant, box, element },

    /// Nothing moves out through a reference, a raw pointer or a computed
    /// index, so such a step has no key. `t` is the type before the step.
    pub fn of(ts: ty.Types, t: ty.Ty, parent: u32, step: g.Projection) ?Key {
        return switch (step) {
            .field => |f| .{ .parent = parent, .index = f.index, .kind = .field },
            .downcast => |v| .{ .parent = parent, .index = v, .kind = .variant },
            .deref => if (ts.tag(t) == .adt) .{ .parent = parent, .index = 0, .kind = .box } else null,
            .constant_index => |c| if (count(ts, t)) |n|
                .{ .parent = parent, .index = if (c.from_end) n - c.offset else c.offset, .kind = .element }
            else
                null,
            .index, .subslice => null,
        };
    }
};

/// The length of an array whose length is known and fits an index.
pub fn count(ts: ty.Types, t: ty.Ty) ?u32 {
    const k = ts.get(t);
    if (k != .array) return null;
    const n = ts.get(k.array.len);
    if (n != .ct_int or n.ct_int.w1 | n.ct_int.w2 | n.ct_int.w3 != 0) return null;
    return n.ct_int.w0;
}

/// The type of a run of elements: a shorter array, or the slice's own type.
pub fn part(ts: ty.Types, t: ty.Ty, sub: @FieldType(g.Projection, "subslice")) !ty.Ty {
    const k = ts.get(t);
    if (k == .slice) return t;
    if (k != .array) return error.InvalidSubslice;
    const n = count(ts, t) orelse return error.GapSymbolicArrayPart;
    if (sub.to > n) return error.InvalidSubslice;
    const end = if (sub.from_end) n - sub.to else sub.to;
    if (sub.from > end) return error.InvalidSubslice;
    const len = try numbers.integerTerm(ts, .usize, end - sub.from);
    return ts.make(.{ .array = .{ .elem = k.array.elem, .len = len } });
}
