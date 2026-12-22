//! The caller resolves intrinsic identities before lowering. Names alone cannot
//! distinguish compiler operations from ordinary functions with the same name.
const std = @import("std");
const g = @import("../flow/graph.zig");
const Ty = @import("../types/ty.zig").Ty;
const ssa = @import("../../ir/ssa/mod.zig");
const C = @import("lower.zig").Context;
const Slot = @import("places.zig").Slot;
const eval = @import("eval.zig");
const wide = @import("wide.zig");
const floats = @import("floats.zig");

pub const Op = enum { va_arg, rotate_left, rotate_right };
pub const Table = std.AutoHashMapUnmanaged(Ty, Op);

pub fn start(c: *C, plan: *const @import("abi.zig").Plan) !void {
    if (!plan.c or plan.target != .sysv) return error.GapVariadicDefinition;
    const b = c.b;
    const saved = try b.sysvSave();
    const cursor = plan.cursor;
    const incoming = try b.argumentArea(.incoming, try std.math.add(u32, cursor.bytes, 8));
    c.va_list = try b.stackAlloc(24, 8);
    try b.store32(c.va_list, try b.constU64(cursor.gp * 8), 0);
    try b.store32(c.va_list, try b.constU64(48 + cursor.fp * 16), 4);
    try b.store64(c.va_list, try b.add(incoming, try b.constU64(cursor.bytes)), 8);
    try b.store64(c.va_list, saved, 16);
}

fn next(c: *C, dest: Slot) !void {
    const b = c.b;
    const list = c.va_list;
    if (list == ssa.NONE) return error.MissingVariadicFrame;
    const fp = dest.t == Ty.prim(.f64);
    const small = dest.t == Ty.prim(.i32) or dest.t == Ty.prim(.u32);
    if (!small and !fp and dest.t != Ty.prim(.i64) and dest.t != Ty.prim(.u64)) return error.GapVariadicType;
    const field: u32 = if (fp) 4 else 0;
    const offset = try b.load32(list, field);
    const stack = try b.load64(list, 8);
    const reg = try b.add(try b.load64(list, 16), offset);
    const fits = try b.cmp(.cmp_ult, offset, try b.constU64(if (fp) 176 else 48));
    const ptr = try b.select(.u64, fits, reg, stack);
    const advance = try b.add(offset, try b.constU64(if (fp) 16 else 8));
    try b.store32(list, try b.select(.u64, fits, advance, offset), field);
    try b.store64(list, try b.select(.u64, fits, stack, try b.add(stack, try b.constU64(8))), 8);
    const v = if (small) try b.load32(ptr, 0) else try b.load64(ptr, 0);
    try dest.put(c, if (fp) try floats.bits(b, v, .f64) else v);
}

fn rotation(result: Ty, x: Ty, n: Ty) !void {
    if (result != x or (x != Ty.prim(.u128) and x != Ty.prim(.i128)) or n != Ty.prim(.u32)) return error.InvalidRotation;
}

pub fn emit(c: *C, op: Op, dest: Slot, args: []const g.Operand) !void {
    switch (op) {
        .va_arg => {
            if (args.len != 0) return error.CallArity;
            try next(c, dest);
        },
        .rotate_left, .rotate_right => {
            if (args.len != 2) return error.CallArity;
            try rotation(dest.t, try c.operandType(args[0]), try c.operandType(args[1]));
            const x = try c.pair(args[0]);
            const n = try c.operand(args[1]);
            const b = c.b;
            const a = try wide.shiftPair(b, x, n, op == .rotate_right, false);
            const d = try wide.shiftPair(b, x, try b.sub(try b.constU64(0), n), op == .rotate_left, false);
            try dest.writePair(c, .{ .lo = try b.bitOr(a.lo, d.lo), .hi = try b.bitOr(a.hi, d.hi) });
        },
    }
}

pub fn evaluate(f: *eval.Frame, op: Op, dest: eval.Slot, args: []const g.Operand) !void {
    switch (op) {
        .va_arg => return error.GapEvalVariadic,
        .rotate_left, .rotate_right => {
            if (args.len != 2) return error.CallArity;
            const x = try f.operand(args[0]);
            const n = try f.operand(args[1]);
            try rotation(dest.t, x.t, n.t);
            const shift: u7 = @truncate(n.bits);
            try f.write(dest, if (op == .rotate_left) std.math.rotl(u128, x.bits, shift) else std.math.rotr(u128, x.bits, shift));
        },
    }
}
