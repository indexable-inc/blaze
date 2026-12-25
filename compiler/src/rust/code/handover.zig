//! Which places a call may hand to the function that it calls.
//!
//! A result in memory is made where the caller says. The callee writes there from its first statement on, so the place
//! has to be new: nobody else can reach it, no argument lies in it, and nobody needs what it held before, also when the
//! callee panics half way. A call whose destination is not new gets a place of its own, and its result is copied.
//!
//! An argument in memory belongs to the callee, which may write to it, borrow it and end it. So the caller hands over
//! its own place only for a value that nobody can see again: it moves away, or this is the last time that somebody
//! reads it. Any other argument is a copy, made for this call. No two places that a call hands over are the same: the
//! callee is told so.
const std = @import("std");
const g = @import("../flow/graph.zig");
const Lives = @import("lives.zig").Lives;
const Facts = @import("lives.zig").Facts;
const A = std.mem.Allocator;
const Bits = std.DynamicBitSetUnmanaged;

pub const Handover = struct {
    /// By block: its call makes the result in its destination.
    results: Bits = .{},
    /// By operand: the place itself is the argument.
    arguments: Bits = .{},

    pub fn deinit(h: *Handover, a: A) void {
        h.results.deinit(a);
        h.arguments.deinit(a);
    }
};

/// Whether an operand of the call at the end of a block, other than the one at `but`, lies in `local`.
fn among(operands: []const g.Operand, but: ?usize, local: g.Local) bool {
    for (operands, 0..) |op, i| switch (op) {
        .copy, .move => |p| if (i != but and p.local == local) return true,
        .constant => {},
    };
    return false;
}

/// A part of a local may be less aligned than its type, and a place behind a pointer has others who reach it, so only a
/// whole local is handed over.
pub fn plan(a: A, l: *const Lives) !Handover {
    const b = l.b;
    var out: Handover = .{ .results = try .initEmpty(a, b.blocks.len) };
    errdefer out.deinit(a);
    out.arguments = try .initEmpty(a, b.operands.len);
    // Two calls may have the same operands. Then both must allow it.
    var refused: Bits = try .initEmpty(a, b.operands.len);
    defer refused.deinit(a);
    const facts = try a.alloc(Facts, l.n);
    defer a.free(facts);
    for (b.blocks, 0..) |block, i| {
        if (block.terminator != .call) continue;
        const call = block.terminator.call;
        const args = b.operands[call.args.start..][0..call.args.len];
        const after = l.row(l.after, i);
        try l.atEnd(i, facts);
        if (call.dest.path.len == 0) {
            if (l.name(call.dest.local)) |n| {
                const f = facts[n.word()];
                if (f.occupied(after[n.word()]) & n.bit() == 0 and !among(args, null, call.dest.local)) {
                    out.results.set(i);
                }
            }
        }
        for (args, 0..) |op, k| {
            const from = switch (op) {
                .copy, .move => |p| p,
                .constant => continue,
            };
            if (from.path.len != 0) continue;
            const n = l.name(from.local) orelse continue;
            const f = facts[n.word()];
            // A reference to what is only copied may still be used.
            const lent = if (op == .copy) f.raw | f.loaned else f.raw;
            const seen = n.in(after) or lent & n.bit() != 0 or among(args, k, from.local);
            (if (seen) &refused else &out.arguments).set(call.args.start + k);
        }
    }
    refused.toggleAll();
    out.arguments.setIntersection(refused);
    return out;
}
