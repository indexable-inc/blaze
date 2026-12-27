//! The vector registers of this processor, and which of them an operation takes for itself. The emitter asks here where
//! to put an operand, and `vector_homes` asks the same what is free, so neither has to assume what the other does.
//!
//! v0 and v1 are nobody's: every operation may write to them. A call takes all the others but the low halves of v8 to
//! v15, which belong to the caller of this function too.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");

/// Who gets one gets the first that is free. Floats that live in one block come from v2 up, so the others go first,
/// and those that have to be saved go last.
pub const order = [_]u5{
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15,
};

/// Whether the caller wants the low half of `r` back.
pub fn saved(r: u5) bool {
    return r >= 8 and r < 16;
}

const nobodys = bit(0) | bit(1);

fn bit(r: u5) u32 {
    return @as(u32, 1) << r;
}

/// Where an operation has its operands while it runs.
pub const Hands = struct {
    inputs: [3]u5,
    out: u5,
    /// For what is between two instructions of one operation.
    spare: u5 = 0,
    /// Every register that it writes and that is nobody's home.
    takes: u32,
};

/// `inputs` and `to` are the registers of the homes, or 0 for one that is in memory or is no vector.
pub fn hands(op: ssa.VectorOp, inputs: [3]u5, to: u5) Hands {
    var h: Hands = .{ .inputs = inputs, .out = to, .takes = 0 };
    if (op == .cas128) return h;
    // What is loaded or stored goes to its place at once.
    if (op == .load or op == .vload128 or op == .vstore128) {
        if (h.inputs[0] == 0) h.inputs[0] = if (op == .vstore128) inputs[1] else to;
        h.takes = @intFromBool(h.inputs[0] == 0 or op != .vstore128 and to == 0);
        return h;
    }
    var used: u32 = 0;
    for (inputs) |r| {
        if (r != 0) {
            used |= bit(r);
        }
    }
    // Its result is an input too, so it must be apart from the others.
    if (op.updates()) used |= bit(to);
    const count: usize = if (op == .vcode3) 3 else if (op.binary()) 2 else 1;
    for (h.inputs[0..count], 0..) |*r, j| {
        if (r.* == 0 and !op.scalarInput(j)) {
            r.* = take(&h, &used);
        }
    }
    if (op.shifts() != null or ((op == .vroli or op == .vshuf_u32x4) and h.inputs[0] == to)) h.spare = take(&h, &used);
    if (op == .vmul_u64x2) h.takes |= product;
    if (to == 0) h.takes |= bit(0);
    return h;
}

/// What `enc.mul2D` has in between.
const product = bit(3) | bit(4) | bit(5);

fn take(h: *Hands, used: *u32) u5 {
    const r: u5 = @intCast(@ctz(~used.*));
    std.debug.assert(r < 3);
    used.* |= bit(r);
    h.takes |= bit(r);
    return r;
}

/// A fault that a test plants: calls are said to keep whole registers where they keep a half.
pub threadlocal var planted: bool = false;

/// What an instruction takes of the registers in `order`, wherever its operands are.
pub fn taken(op: ssa.Op, aux: u32) u32 {
    return switch (op) {
        .call, .call_indirect, .syscall, .thread_addr => if (planted) 0xffff_00ff else ~@as(u32, 0),
        // See `emit.emitMemchr`.
        .memchr => 0xff,
        .vector => hands(ssa.VectorOp.decode(aux).?, @splat(0), 0).takes & ~nobodys,
        else => 0,
    };
}

pub const bank: @import("../vector_homes.zig").Bank = .{
    .order = &order,
    .saved = saved,
    .taken = taken,
};

test "an operation has its operands apart, and takes no more than it said before they had registers" {
    const t = std.testing;
    for (std.enums.values(ssa.VectorOp)) |op| {
        const aux = if (op.immediate()) (ssa.VectorOp.Turn{ .width = 16, .by = 3 }).encode(op) else op.encode();
        const most = taken(.vector, aux) | nobodys;
        for ([_]u5{ 0, 16 }) |x| {
            for ([_]u5{ 0, 17 }) |y| {
                for ([_]u5{ 0, 18 }) |z| {
                    for ([_]u5{ 0, 16, 19 }) |to| {
                        const count: usize = if (op == .cas128)
                            0
                        else if (op == .vcode3)
                            3
                        else if (op.binary() and op != .vstore128)
                            2
                        else
                            1;
                        var in: [3]u5 = @splat(0);
                        for (in[0..count], ([_]u5{ x, y, z })[0..count], 0..) |*r, given, j| {
                            r.* = if (op.scalarInput(j)) 0 else given;
                        }
                        if (op.updates() and to != 0 and std.mem.findScalar(u5, &in, to) != null) continue;
                        const h = hands(op, in, if (op.vectorResult()) to else 0);
                        try t.expectEqual(0, h.takes & ~most);
                        for (h.inputs[0..count], in[0..count], 0..) |r, was, j| {
                            if (op.scalarInput(j)) continue;
                            if (was != 0) try t.expectEqual(was, r) else for (h.inputs[0..count], 0..) |other, k| {
                                if (k != j and !op.scalarInput(k)) try t.expect(other != r);
                            }
                            if (op.updates()) try t.expect(r != h.out);
                        }
                        if (op.shifts() != null or (op == .vroli or op == .vshuf_u32x4) and h.inputs[0] == h.out) {
                            for (h.inputs[0..count]) |r| try t.expect(r != h.spare);
                        }
                    }
                }
            }
        }
    }
}
