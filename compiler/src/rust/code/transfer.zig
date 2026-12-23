//! Fills and copies of a counted range through pointers, plain and volatile.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const arrays = @import("arrays.zig");
const values = @import("values.zig");
const eval = @import("eval.zig");
const Table = @import("records.zig").Table;
const C = @import("lower.zig").Context;

pub const Spec = struct {
    /// `move` allows the two ranges to overlap.
    kind: enum { fill, copy, move },
    /// Every access happens, once and in order, in the widest units that the alignment allows.
    @"volatile": bool = false,
    /// The pointers come as source, then destination.
    source_first: bool = false,

    fn check(s: Spec, ts: ty.Types, table: ?*const Table, dest: ty.Ty, second: ty.Ty, count: ty.Ty) !ty.Ty {
        const elem = try arrays.element(ts, table, dest);
        const same = if (s.kind == .fill) second == ty.Ty.prim(.u8) else try arrays.element(ts, table, second) == elem;
        if (!same or ts.get(dest).ptr.mutability != .mut or count != ty.Ty.prim(.usize)) return error.InvalidCopy;
        return elem;
    }
};

pub fn emit(c: *C, s: Spec, args: []const g.Operand) !void {
    if (args.len != 3) return error.CallArity;
    const to = args[@intFromBool(s.source_first)];
    const from = args[@intFromBool(!s.source_first)];
    const elem = try s.check(c.ts, c.records, try c.operandType(to), try c.operandType(from), try c.operandType(args[2]));
    const info = try values.layoutOf(c.ts, c.records, elem);
    if (info.size == 0) return;
    const b = c.b;
    const dest = try c.operand(to);
    const second = try c.operand(from);
    const bytes = try b.mul(try c.operand(args[2]), try b.constU64(info.size));
    const unit: u8 = if (s.@"volatile") @intCast(@min(info.alignment, 8)) else arrays.unitOf(info.size);
    if (s.kind != .fill) return arrays.transferBytes(c, dest, unit, bytes, .{ .copy = second }, .{ .ascending = s.kind == .copy, .empty = true, .each = s.@"volatile" });
    const word: arrays.Source = .{ .fill = try b.mul(second, try b.constU64(0x0101010101010101)) };
    if (s.@"volatile" or unit == 8) return arrays.transferBytes(c, dest, unit, bytes, word, .{ .empty = true, .each = s.@"volatile" });
    const whole = try b.bitAnd(bytes, try b.constU64(~@as(u64, 7)));
    try arrays.transferBytes(c, dest, 8, whole, word, .{ .empty = true });
    try arrays.transferBytes(c, try b.add(dest, whole), unit, try b.sub(bytes, whole), word, .{ .empty = true });
}

pub fn evaluate(f: *eval.Frame, s: Spec, args: []const g.Operand) !void {
    if (args.len != 3) return error.CallArity;
    const to = args[@intFromBool(s.source_first)];
    const from = args[@intFromBool(!s.source_first)];
    const held = try f.pointerOperand(to);
    const dest = try f.mem.readPointer(held.address, held.by(8));
    try f.consume(to, held);
    if (s.kind == .fill) {
        const byte = try f.operand(from);
        const n = try f.operand(args[2]);
        const info = try f.shape(try s.check(f.ts, f.table, held.t, byte.t, n.t));
        const bytes = std.math.mul(u64, info.size, @intCast(n.bits)) catch return error.OutOfBounds;
        try f.charge(bytes);
        return f.mem.fill(dest, bytes, info.alignment, @truncate(byte.bits));
    }
    const src = try f.pointerOperand(from);
    const start = try f.mem.readPointer(src.address, src.by(8));
    try f.consume(from, src);
    const n = try f.operand(args[2]);
    const info = try f.shape(try s.check(f.ts, f.table, held.t, src.t, n.t));
    const bytes = std.math.mul(u64, info.size, @intCast(n.bits)) catch return error.OutOfBounds;
    try f.charge(bytes);
    try f.mem.copy(dest, start, bytes, info.alignment, s.kind == .copy);
}
