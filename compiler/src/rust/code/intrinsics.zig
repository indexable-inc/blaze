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

pub const Op = enum { va_arg, widen_add_pairs, byte_sign_mask, rotate_left, rotate_right };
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

fn variadicSize(t: Ty) !u8 {
    if (t == Ty.prim(.i32) or t == Ty.prim(.u32)) return 4;
    if (t == Ty.prim(.f64) or t == Ty.prim(.i64) or t == Ty.prim(.u64)) return 8;
    return error.GapVariadicType;
}

fn next(c: *C, dest: Slot) !void {
    const b = c.b;
    const list = c.va_list;
    if (list == ssa.NONE) return error.MissingVariadicFrame;
    const fp = dest.t == Ty.prim(.f64);
    const small = try variadicSize(dest.t) == 4;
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
        .widen_add_pairs, .byte_sign_mask => try lanes(c, op, dest, args),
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
        .widen_add_pairs, .byte_sign_mask => try evalLanes(f, op, dest, args),
        .va_arg => {
            if (args.len != 0) return error.CallArity;
            const values = f.varargs orelse return error.MissingVariadicFrame;
            if (values.len == 0) return error.VariadicExhausted;
            if (values[0].t != dest.t) return error.VariadicTypeMismatch;
            _ = try variadicSize(dest.t);
            try f.write(dest, values[0].bits);
            f.varargs = values[1..];
        },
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

fn source(args: []const g.Operand) !g.Place {
    if (args.len != 1) return error.CallArity;
    return switch (args[0]) {
        .copy, .move => |p| p,
        .constant => error.GapVectorConstant,
    };
}

fn checkLanes(ts: @import("../types/ty.zig").Types, op: Op, input: Ty, result: Ty) !void {
    const length = @import("arrays.zig").length;
    if (ts.tag(input) != .array) return error.InvalidLaneType;
    const arr = ts.get(input).array;
    if (arr.elem != Ty.prim(.u8)) return error.InvalidLaneType;
    const n = try length(ts, arr.len);
    if (op == .byte_sign_mask) {
        if (n != 32 or result != Ty.prim(.u32)) return error.InvalidLaneType;
    } else {
        if (n != 16 or ts.tag(result) != .array) return error.InvalidLaneType;
        const out = ts.get(result).array;
        if (out.elem != Ty.prim(.u16) or try length(ts, out.len) != 8) return error.InvalidLaneType;
    }
}

fn lanes(c: *C, op: Op, dest: Slot, args: []const g.Operand) !void {
    const src = try c.slot(try source(args));
    try checkLanes(c.ts, op, src.t, dest.t);
    const p = try src.address(c);
    const b = c.b;
    if (op == .widen_add_pairs) {
        const mask = try b.constU64(0x00ff00ff00ff00ff);
        const shift = try b.constU64(8);
        var sums: [2]ssa.ValueId = undefined;
        for (&sums, 0..) |*sum, i| {
            const word = try b.load64(p, @intCast(i * 8));
            sum.* = try b.add(try b.bitAnd(word, mask), try b.bitAnd(try b.lsr(word, shift), mask));
        }
        const out = try dest.address(c);
        for (sums, 0..) |sum, i| try b.store64(out, sum, @intCast(i * 8));
    } else {
        // Bits 7+8i land at 56+i. Other products fall outside the top byte.
        const mask = try b.constU64(0x8080808080808080);
        const gather = try b.constU64(0x0002040810204081);
        const shift = try b.constU64(56);
        var result = try b.constU64(0);
        for (0..4) |i| {
            const word = try b.load64(p, @intCast(i * 8));
            const byte = try b.lsr(try b.mul(try b.bitAnd(word, mask), gather), shift);
            result = try b.bitOr(result, try b.shl(byte, try b.constU64(i * 8)));
        }
        try dest.put(c, result);
    }
}

fn evalLanes(f: *eval.Frame, op: Op, dest: eval.Slot, args: []const g.Operand) !void {
    const src = try f.place(try source(args));
    try checkLanes(f.ts, op, src.t, dest.t);
    var bytes: [32]u8 = undefined;
    const n: usize = if (op == .widen_add_pairs) 16 else 32;
    for (bytes[0..n], 0..) |*v, i| v.* = @intCast(try f.mem.read(try f.mem.offset(src.address, @intCast(i)), 1, 1));
    try f.consume(args[0], src);
    if (op == .widen_add_pairs) {
        for (0..8) |i| try f.mem.write(try f.mem.offset(dest.address, @intCast(i * 2)), 2, 2, @as(u16, bytes[2 * i]) + bytes[2 * i + 1]);
    } else {
        var result: u32 = 0;
        for (bytes, 0..) |byte, i| result |= @as(u32, byte >> 7) << @intCast(i);
        try f.write(dest, result);
    }
}
