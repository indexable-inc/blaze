//! Memory that a constant asks for while it is evaluated. A program that runs has the library's bodies of these
//! functions, which do nothing, so only the evaluator comes here.
const std = @import("std");
const g = @import("../flow/graph.zig");
const Ty = @import("../types/ty.zig").Ty;
const eval = @import("eval.zig");

pub const Op = enum { allocate, deallocate, make_global };

pub fn evaluate(f: *eval.Frame, op: Op, dest: eval.Slot, args: []const g.Operand) !void {
    if (args.len != @as(usize, switch (op) {
        .allocate => 2,
        .deallocate => 3,
        .make_global => 1,
    })) return error.CallArity;
    if (op == .allocate) {
        const size, const alignment = try layout(f, args);
        try f.charge(size);
        return f.mem.writePointer(dest.address, dest.by(f.mem.word), try f.mem.heap(f.a, size, alignment));
    }
    const held = try f.pointerOperand(args[0]);
    const p = try f.mem.readPointer(held.address, held.by(f.mem.word));
    try f.consume(args[0], held);
    if (op == .make_global) {
        try f.mem.publish(p);
        return f.mem.writePointer(dest.address, dest.by(f.mem.word), p);
    }
    const size, const alignment = try layout(f, args[1..]);
    _ = try f.mem.offset(p, 0);
    // Another constant made it, and there it stays.
    if (f.loaded.sources.get(p.id)) |id| {
        const image = f.loaded.pool.?.image(id);
        if (image.is != .function and image.is != .vtable and !image.static) return;
    }
    try f.mem.unheap(p, size, alignment);
}

fn layout(f: *eval.Frame, args: []const g.Operand) !struct { u64, u32 } {
    var out: [2]u64 = undefined;
    for (args, &out) |arg, *n| {
        const value = try f.operand(arg);
        if (value.t != Ty.prim(.usize)) return error.InvalidIntrinsic;
        n.* = @intCast(value.bits);
    }
    // As in rustc, none at all is one byte.
    if (out[1] == 0) out[1] = 1;
    if (!std.math.isPowerOfTwo(out[1]) or out[1] > 1 << 29) return error.InvalidHeapLayout;
    return .{ out[0], @intCast(out[1]) };
}
