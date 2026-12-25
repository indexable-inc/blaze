//! Both targets already implement acquire loads, release stores and
//! acquire-release RMWs or stronger. An SC store also needs StoreLoad ordering.
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const lower = @import("lower.zig");
const eval = @import("eval.zig");
const places = @import("places.zig");
const floats = @import("floats.zig");
const wide = @import("wide.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const V = ssa.ValueId;

pub const Order = enum { relaxed, acquire, release, acq_rel, seq_cst };
pub const Kind = enum {
    load,
    store,
    fence,
    compiler_fence,
    add,
    sub,
    exchange,
    bit_and,
    bit_or,
    bit_xor,
    nand,
    min,
    max,
    compare_exchange,
};
pub const Spec = struct {
    kind: Kind,
    order: Order,
    failure: ?Order = null,

    fn check(s: Spec, n: usize, dest: ty.Ty) !void {
        const count: usize = switch (s.kind) {
            .fence, .compiler_fence => 0,
            .load => 1,
            .compare_exchange => 3,
            .store, .add, .sub, .exchange, .bit_and, .bit_or, .bit_xor, .nand, .min, .max => 2,
        };
        if (n != count) return error.CallArity;
        if ((s.kind == .store or s.barrier()) != (dest == ty.Ty.unit)) return error.CallResultType;
        if (s.kind == .load and (s.order == .release or s.order == .acq_rel)) return error.InvalidAtomicOrder;
        if (s.kind == .store and (s.order == .acquire or s.order == .acq_rel)) return error.InvalidAtomicOrder;
        if (s.barrier() and s.order == .relaxed) return error.InvalidAtomicOrder;
        if ((s.kind == .compare_exchange) != (s.failure != null)) return error.InvalidAtomicOrder;
        if (s.failure == .release or s.failure == .acq_rel) return error.InvalidAtomicOrder;
    }

    fn barrier(s: Spec) bool {
        return s.kind == .fence or s.kind == .compiler_fence;
    }

    fn integer(
        s: Spec,
        ts: ty.Types,
        table: ?*const places.records_api.Table,
        elem: ty.Ty,
        dest: ty.Ty,
    ) !lower.Integer {
        if (s.kind == .compare_exchange) {
            if (ts.tag(dest) != .tuple) return error.CallResultType;
            const fields = ts.items(ts.get(dest).tuple.elems);
            if (fields.len != 2 or fields[0].term() != elem or fields[1].term() != ty.Ty.bool) {
                return error.CallResultType;
            }
        } else if (s.kind != .store and elem != dest) return error.CallResultType;
        if (elem == ty.Ty.bool or elem == ty.Ty.prim(.char)) return error.GapAtomicType;
        if (places.pointer(ts, elem)) {
            try places.thinWith(ts, elem, table);
            return .{ .bits = ts.word() * 8 };
        }
        if (@import("soft.zig").within(ts, table, elem)) return error.GapAtomicType;
        const int = try lower.Integer.any(ts, elem);
        // The machine's operation wraps at the storage.
        return if (int.full()) int else error.GapAtomicType;
    }

    /// Arithmetic on a pointer takes its other operand as an address.
    fn operand(s: Spec, ts: ty.Types, elem: ty.Ty) ty.Ty {
        return switch (s.kind) {
            .add, .sub, .bit_and, .bit_or, .bit_xor, .nand => if (places.pointer(ts, elem))
                ty.Ty.prim(.usize)
            else
                elem,
            .load, .store, .fence, .compiler_fence, .exchange, .min, .max, .compare_exchange => elem,
        };
    }
};

fn width(t: lower.Integer) !ssa.IrType {
    return switch (t.bits) {
        8 => .u8,
        16 => .u16,
        32 => .u32,
        64 => .u64,
        else => error.GapAtomicType,
    };
}

/// An access yields a value of its own size. Every other word of a body is 64 bits wide.
pub fn widen(b: *ssa.SsaBuilder, size: ssa.IrType, v: V) !V {
    return switch (size) {
        .u64 => v,
        .u8 => b.bitAnd(v, try b.constU64(0xff)),
        .u16 => b.bitAnd(v, try b.constU64(0xffff)),
        .u32 => b.bitAnd(v, try b.constU64(0xffff_ffff)),
        else => error.GapAtomicType,
    };
}

fn retry(b: *ssa.SsaBuilder, kind: Kind, t: lower.Integer, ptr: V, x: V) !V {
    const size = try width(t);
    const head = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const old = try b.atomicLoad(size, ptr);
    const new = if (kind == .nand)
        try b.bitXor(try b.bitAnd(old, x), try b.constU64(t.mask()))
    else blk: {
        const less = try b.cmp(if (t.signed) .cmp_lt else .cmp_ult, try t.extend(b, old), try t.extend(b, x));
        break :blk try b.select(.u64, less, if (kind == .min) old else x, if (kind == .min) x else old);
    };
    const seen = try b.atomicCas(size, ptr, old, new);
    try b.branch(try b.cmp(.cmp_eq, old, seen), done, head);
    b.switchToBlock(done);
    return old;
}

pub fn emit(c: *lower.Context, s: Spec, dest: places.Slot, args: []const g.Operand) !void {
    try s.check(args.len, dest.t);
    const b = c.b;
    if (s.kind == .fence) return b.atomicFence();
    if (s.kind == .compiler_fence) return b.compilerFence();
    const elem = try places.pointee(c.ts, try c.operandType(args[0]));
    const t = try s.integer(c.ts, c.records, elem, dest.t);
    if (t.bits == 128) return emitWide(c, s, t.signed, elem, dest, args);
    const size = try width(t);
    const ptr = try c.operand(args[0]);
    for (args[1..]) |arg| if (try c.operandType(arg) != s.operand(c.ts, elem)) return error.CallArgumentType;
    const x = if (args.len > 1) try floats.bits(b, try c.operand(args[1]), .u64) else ssa.NONE;
    const result = switch (s.kind) {
        .load => try b.atomicLoad(size, ptr),
        .store => {
            try b.atomicStore(size, ptr, x);
            if (s.order == .seq_cst) try b.atomicFence();
            return;
        },
        .fence, .compiler_fence => return error.InvalidAtomicOrder,
        .add => try b.atomicRmwAdd(size, ptr, x),
        .sub => try b.atomicRmwSub(size, ptr, x),
        .exchange => try b.atomicRmwXchg(size, ptr, x),
        .bit_and => try b.atomicRmwAnd(size, ptr, x),
        .bit_or => try b.atomicRmwOr(size, ptr, x),
        .bit_xor => try b.atomicRmwXor(size, ptr, x),
        .nand, .min, .max => try retry(b, s.kind, t, ptr, x),
        .compare_exchange => {
            if (dest.derefs != 0 or dest.offset != null or dest.index != null) return error.GapNestedPair;
            const old = try widen(
                b,
                size,
                try b.atomicCas(size, ptr, x, try floats.bits(b, try c.operand(args[2]), .u64)),
            );
            return dest.writePair(c, .{ .lo = old, .hi = try b.cmp(.cmp_eq, old, x) });
        },
    };
    try dest.put(c, try widen(b, size, result));
}

const Pair = wide.Pair;

/// Sixteen bytes have one operation, compare and swap. The rest guess the old value from two plain
/// loads, which may be torn, and let the swap decide.
fn emitWide(c: *lower.Context, s: Spec, signed: bool, elem: ty.Ty, dest: places.Slot, args: []const g.Operand) !void {
    const b = c.b;
    const ptr = try c.operand(args[0]);
    for (args[1..]) |arg| if (try c.operandType(arg) != elem) return error.CallArgumentType;
    const words = try b.stackAlloc(32, 16);
    const zero = try b.constU64(0);
    const x: Pair = if (args.len > 1) try c.pair(args[1]) else .{ .lo = zero, .hi = zero };
    if (s.kind == .load) return dest.writePair(c, try swap(b, words, ptr, x, x));
    if (s.kind == .compare_exchange) {
        const old = try swap(b, words, ptr, x, try c.pair(args[2]));
        return wide.flagged(c, dest, old, try wide.compare(b, .eq, old, x, false));
    }
    const head = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const old: Pair = .{ .lo = try b.load64(ptr, 0), .hi = try b.load64(ptr, 8) };
    const new: Pair = switch (s.kind) {
        .load, .compare_exchange, .fence, .compiler_fence => unreachable,
        .store, .exchange => x,
        .add => try wide.plus(b, old, x),
        .sub => try wide.minus(b, old, x),
        .bit_and => .{ .lo = try b.bitAnd(old.lo, x.lo), .hi = try b.bitAnd(old.hi, x.hi) },
        .bit_or => .{ .lo = try b.bitOr(old.lo, x.lo), .hi = try b.bitOr(old.hi, x.hi) },
        .bit_xor => .{ .lo = try b.bitXor(old.lo, x.lo), .hi = try b.bitXor(old.hi, x.hi) },
        .nand => blk: {
            const ones = try b.constU64(std.math.maxInt(u64));
            break :blk .{
                .lo = try b.bitXor(try b.bitAnd(old.lo, x.lo), ones),
                .hi = try b.bitXor(try b.bitAnd(old.hi, x.hi), ones),
            };
        },
        .min, .max => try wide.choose(b, try wide.compare(b, if (s.kind == .min) .lt else .gt, old, x, signed), old, x),
    };
    const seen = try swap(b, words, ptr, old, new);
    try b.branch(try wide.compare(b, .eq, old, seen, false), done, head);
    b.switchToBlock(done);
    if (s.kind != .store) try dest.writePair(c, old) else if (s.order == .seq_cst) try b.atomicFence();
}

fn swap(b: *ssa.SsaBuilder, words: V, ptr: V, expected: Pair, new: Pair) !Pair {
    for ([_]V{ expected.lo, expected.hi, new.lo, new.hi }, 0..) |v, i| try b.store64(words, v, @intCast(8 * i));
    _ = try b.vector(.cas128, words, ptr, ssa.NONE);
    return .{ .lo = try b.load64(words, 0), .hi = try b.load64(words, 8) };
}

pub fn evaluate(f: *eval.Frame, s: Spec, dest: eval.Slot, args: []const g.Operand) !void {
    try s.check(args.len, dest.t);
    // In the single-thread evaluator the program order is a total order.
    if (s.barrier()) return;
    const src = try f.pointerOperand(args[0]);
    const elem = try f.pointee(src.t);
    // Reading the bits as a number would lose what the pointer may reach.
    if (places.pointer(f.ts, elem)) return error.GapAtomicPointer;
    const t = try s.integer(f.ts, f.table, elem, dest.t);
    const bytes = t.bits / 8;
    const address = try f.mem.readPointer(src.address, src.by(f.mem.word));
    try f.consume(args[0], src);
    var values: [2]u128 = .{ 0, 0 };
    for (args[1..], 0..) |arg, i| {
        const v = try f.operand(arg);
        if (v.t != elem) return error.CallArgumentType;
        values[i] = v.bits;
    }
    const x = values[0];
    if (s.kind == .store) return f.mem.write(address, bytes, bytes, x);
    const old: u128 = try f.mem.read(address, bytes, bytes);
    const sign = if (t.signed) @as(u128, 1) << @intCast(t.bits - 1) else 0;
    const new: ?u128 = switch (s.kind) {
        .load => null,
        .store, .fence, .compiler_fence => return error.InvalidAtomicOrder,
        .add => old +% x,
        .sub => old -% x,
        .exchange => x,
        .bit_and => old & x,
        .bit_or => old | x,
        .bit_xor => old ^ x,
        .nand => ~(old & x),
        .min => @min(old ^ sign, x ^ sign) ^ sign,
        .max => @max(old ^ sign, x ^ sign) ^ sign,
        .compare_exchange => if (old == x) values[1] else null,
    };
    if (new) |value| {
        try f.mem.write(
            address,
            bytes,
            bytes,
            value & (@as(u128, std.math.maxInt(u128)) >> @intCast(128 - @as(u32, t.bits))),
        );
    }
    if (s.kind != .compare_exchange) return f.write(dest, old);
    const shape = try f.shape(dest.t);
    try f.write(try dest.part(f.mem, elem, @intCast(shape.offsets[0])), old);
    try f.write(try dest.part(f.mem, ty.Ty.bool, @intCast(shape.offsets[1])), @intFromBool(old == x));
}
