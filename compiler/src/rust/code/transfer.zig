//! Fills and copies of a counted range through pointers, plain and volatile.
//! A short range whose length is known here is loads and stores. The C library does the others: its
//! routines are tuned for each machine, and one call is shorter than a loop at every place that copies.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const arrays = @import("arrays.zig");
const values = @import("values.zig");
const calls = @import("calls.zig");
const soft = @import("soft.zig");
const V = @import("../../ir/ssa/mod.zig").ValueId;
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
    /// A fourth argument says how many values have room at the destination. Those behind the copied ones have no value
    /// afterwards, which lets `ir/opt/short_copies.zig` write more than it was asked to.
    room: bool = false,

    /// What a body with this transfer may call, so that it exists before the body is lowered.
    pub fn routine(s: Spec) ?soft.Routine {
        if (s.@"volatile") return null;
        return switch (s.kind) {
            .fill => .memset,
            .copy => .memcpy,
            .move => .memmove,
        };
    }

    fn arity(s: Spec) usize {
        return if (s.room) 4 else 3;
    }

    fn check(s: Spec, ts: ty.Types, table: ?*const Table, dest: ty.Ty, second: ty.Ty, count: ty.Ty) !ty.Ty {
        const elem = try arrays.element(ts, table, dest);
        const same = if (s.kind == .fill) second == ty.Ty.prim(.u8) else try arrays.element(ts, table, second) == elem;
        if (!same or ts.get(dest).ptr.mutability != .mut or count != ty.Ty.prim(.usize)) return error.InvalidCopy;
        return elem;
    }
};

pub fn emit(c: *C, s: Spec, args: []const g.Operand) !void {
    if (args.len != s.arity()) return error.CallArity;
    const to = args[@intFromBool(s.source_first)];
    const from = args[@intFromBool(!s.source_first)];
    const elem = try s.check(
        c.ts,
        c.records,
        try c.operandType(to),
        try c.operandType(from),
        try c.operandType(args[2]),
    );
    const info = try values.layoutOf(c.ts, c.records, elem);
    if (info.size == 0) return;
    const b = c.b;
    const dest = try c.operand(to);
    const second = try c.operand(from);
    const bytes = try b.mul(try c.operand(args[2]), try b.constU64(info.size));
    const room = if (s.room) room: {
        if (try c.operandType(args[3]) != ty.Ty.prim(.usize)) return error.InvalidCopy;
        break :room try b.mul(try c.operand(args[3]), try b.constU64(info.size));
    } else null;
    if (s.routine()) |name| {
        if (!arrays.isShort(b, bytes) and try calledWithin(c, name, dest, second, bytes, room)) return;
    }
    const unit: u8 = if (s.@"volatile") @intCast(@min(info.alignment, 8)) else arrays.unitOf(info.size);
    if (s.kind != .fill) {
        return arrays.transferBytes(c, dest, unit, bytes, .{ .copy = second }, .{
            .ascending = s.kind == .copy,
            .each = s.@"volatile",
        });
    }
    const word: arrays.Source = .{ .fill = try b.mul(second, try b.constU64(0x0101010101010101)) };
    if (s.@"volatile" or unit == 8) return arrays.transferBytes(c, dest, unit, bytes, word, .{ .each = s.@"volatile" });
    const whole = try b.bitAnd(bytes, try b.constU64(~@as(u64, 7)));
    try arrays.transferBytes(c, dest, 8, whole, word, .{});
    try arrays.transferBytes(c, try b.add(dest, whole), unit, try b.sub(bytes, whole), word, .{});
}

/// A target without the C library has no such routine, and its programs copy in a loop.
pub fn called(c: *C, name: soft.Routine, dest: V, second: V, bytes: V) !bool {
    return calledWithin(c, name, dest, second, bytes, null);
}

/// The room goes along as one more argument. The routine does not look at the register, and the optimizer does.
fn calledWithin(c: *C, name: soft.Routine, dest: V, second: V, bytes: V, room: ?V) !bool {
    const routines = c.routines orelse return false;
    const instance = routines.get(name) orelse return false;
    const args = [_]values.Value{ .{ .word = dest }, .{ .word = second }, .{ .word = bytes } };
    // Only this target has the instructions for what the optimizer makes of it.
    const looks = c.target == .apple_arm64 or c.target == .aapcs64;
    if (room == null or !looks or instance.symbol() == null) {
        _ = try calls.routine(c, instance, &args);
        return true;
    }
    _ = try c.b.callIndirect(try c.b.externAddr(instance.symbol().?), .void, &.{ dest, second, bytes, room.? });
    return true;
}

pub fn evaluate(f: *eval.Frame, s: Spec, args: []const g.Operand) !void {
    if (args.len != s.arity()) return error.CallArity;
    const to = args[@intFromBool(s.source_first)];
    const from = args[@intFromBool(!s.source_first)];
    const held = try f.pointerOperand(to);
    const dest = try f.mem.readPointer(held.address, held.by(f.mem.word));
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
    const start = try f.mem.readPointer(src.address, src.by(f.mem.word));
    try f.consume(from, src);
    const n = try f.operand(args[2]);
    const info = try f.shape(try s.check(f.ts, f.table, held.t, src.t, n.t));
    const bytes = std.math.mul(u64, info.size, @intCast(n.bits)) catch return error.OutOfBounds;
    try f.charge(bytes);
    try f.mem.copy(dest, start, bytes, info.alignment, s.kind == .copy);
    if (!s.room) return;
    const room = std.math.mul(u64, info.size, @intCast((try f.operand(args[3])).bits)) catch return error.OutOfBounds;
    // The caller has to have what it says it has, whether this copy would have used it or not.
    if (room < bytes) return error.OutOfBounds;
    try f.mem.uninit(try f.mem.offset(dest, @intCast(bytes)), room - bytes);
}
