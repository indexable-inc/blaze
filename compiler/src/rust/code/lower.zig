//! Scalar Rust ABI. Registers carry zero extended low bits. Signed
//! operations sign extend at the use, including casts.
const std = @import("std");
const layout = @import("../layout/mod.zig");
const graph = @import("../flow/graph.zig");
pub const eval = @import("eval.zig").eval;
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const V = ssa.ValueId;
const Builder = ssa.SsaBuilder;

const Integer = struct {
    bits: u8,
    signed: bool = false,

    fn of(ts: ty.Types, t: ty.Ty) !Integer {
        if (ts.tag(t) != .prim) return error.GapNonScalar;
        const p = ts.get(t).prim;
        const signed = switch (p) {
            .bool => return .{ .bits = 1 },
            .u8, .u16, .u32, .char, .u64, .usize => false,
            .i8, .i16, .i32, .i64, .isize => true,
            .u128, .i128 => return error.GapWideInteger,
            .f16, .f32, .f64, .f128 => return error.GapFloat,
            .str, .never => return error.GapNonInteger,
        };
        return .{ .bits = @intCast(layout.primitive(p).size * 8), .signed = signed };
    }

    fn mask(t: Integer) u64 {
        return @as(u64, std.math.maxInt(u64)) >> @intCast(64 - t.bits);
    }

    fn narrow(t: Integer, b: *Builder, v: V) !V {
        if (t.bits == 64) return v;
        return b.bitAnd(v, try b.constU64(t.mask()));
    }

    fn extend(t: Integer, b: *Builder, v: V) !V {
        if (!t.signed or t.bits == 64) return v;
        const shift = try b.constU64(64 - t.bits);
        return b.asr(try b.shl(v, shift), shift);
    }
};

pub fn lower(a: std.mem.Allocator, ts: ty.Types, body: *const graph.Body) !ssa.Function {
    if (body.phase != .lowered) return error.GraphNotLowered;
    if (body.spread) return error.GapSpread;
    if (body.blocks.len == 0 or body.locals.len <= body.args) return error.InvalidBody;
    if (body.locals.len > std.math.maxInt(u31)) return error.TooManyLocals;
    if (body.args > ssa.MAX_PARAMS) return error.GapArgumentCount;
    var count = body.args;
    for (body.locals[1..][0..body.args]) |local| count += @intFromBool(wide(local.ty));
    if (count > ssa.MAX_PARAMS) return error.GapArgumentCount;
    const params: [ssa.MAX_PARAMS]ssa.IrType = @splat(.u64);
    const unit = body.locals[0].ty == ty.Ty.unit;
    if (!unit) _ = try Integer.of(ts, body.locals[0].ty);
    var b = try Builder.init(a, "", params[0..count], if (unit) .void else .u64);
    defer b.deinit();
    for (body.blocks) |_| _ = try b.createBlock();
    b.switchToBlock(0);

    // Single blocks need neither a reaching definition map nor phis.
    const direct = if (body.blocks.len == 1) try a.alloc(V, body.locals.len * 2) else null;
    defer if (direct) |d| a.free(d);
    if (direct) |d| @memset(d, ssa.NONE);
    var c: Context = .{ .ts = ts, .body = body, .b = &b, .direct = direct };
    var param: u8 = 0;
    for (0..body.args) |i| {
        defer param += 1;
        if (wide(body.locals[i + 1].ty)) {
            try c.write(@intCast((i + 1) * 2), try b.param(param));
            param += 1;
            try c.write(@intCast((i + 1) * 2 + 1), try b.param(param));
            continue;
        }
        const t = try Integer.of(ts, body.locals[i + 1].ty);
        try c.write(@intCast((i + 1) * 2), try t.narrow(&b, try b.param(param)));
    }
    for (body.blocks, 0..) |block, i| {
        if (block.cleanup) return error.GapCleanup;
        b.switchToBlock(@intCast(i));
        for (try range(graph.Statement, body.statements, block.statements)) |s| switch (s) {
            .assign => |x| try c.assign(x.place, x.value),
            // No addressable locals, so storage markers emit no instructions.
            .storage_dead, .storage_live => {},
            .assume => return error.GapAssume,
            .set_discriminant => return error.GapDiscriminant,
            .copy_nonoverlapping => return error.GapMemoryCopy,
            .fake_read, .ascribe, .mention => return error.BorrowStatementAfterLowering,
        };
        switch (block.terminator) {
            .return_ => try b.ret(if (unit) null else try c.read(0)),
            .goto => |target| try b.jump(try c.blockId(target)),
            .switch_int => |sw| {
                const value = try c.operand(sw.value);
                const t = try Integer.of(ts, sw.ty);
                const targets = try range(graph.Target, body.targets, sw.targets);
                const fallback = try c.blockId(sw.otherwise orelse return error.GapExhaustiveSwitch);
                for (targets, 0..) |target, j| {
                    const next = if (j + 1 == targets.len) fallback else try b.createBlock();
                    const hit = try c.blockId(target.block);
                    const literal = try b.constU64(@as(u64, @truncate(target.value)) & t.mask());
                    try b.branch(try b.cmp(.cmp_eq, value, literal), hit, next);
                    if (j + 1 < targets.len) b.switchToBlock(next);
                }
                if (targets.len == 0) try b.jump(fallback);
            },
            .unwind_resume, .unwind_terminate => return error.GapUnwind,
            .unreachable_ => return error.GapTrap,
            .drop => return error.GapDrop,
            .call, .tail_call => return error.GapCall,
            .assert => return error.GapAssert,
            .yield, .false_edge, .false_unwind => return error.InvalidLoweredTerminator,
            .asm_ => return error.GapAssembly,
        }
    }
    return b.finish();
}

fn range(comptime T: type, items: []const T, r: graph.Range) ![]const T {
    if (r.start > items.len or r.len > items.len - r.start) return error.InvalidRange;
    return items[r.start..][0..r.len];
}

fn wide(t: ty.Ty) bool {
    return t == ty.Ty.prim(.u128) or t == ty.Ty.prim(.i128);
}
const Pair = struct { lo: V, hi: V };
const Context = struct {
    ts: ty.Types,
    body: *const graph.Body,
    b: *Builder,
    direct: ?[]V,

    fn blockId(c: *Context, id: graph.Block) !ssa.BlockId {
        if (id == .entry or @backingInt(id) >= c.body.blocks.len) return error.InvalidTarget;
        return @backingInt(id);
    }

    fn write(c: *Context, id: u32, value: V) !void {
        if (c.direct) |d| d[id] = value else try c.b.writeVar(id, c.b.current_block, value);
    }

    fn read(c: *Context, id: u32) !V {
        if (c.direct) |d| {
            if (d[id] == ssa.NONE) return error.UndefinedLocal;
            return d[id];
        }
        return c.b.readVar(id, c.b.current_block);
    }

    const Slot = struct { id: u32, t: ty.Ty };

    fn slot(c: *Context, p: graph.Place) !Slot {
        const local = @backingInt(p.local);
        if (local >= c.body.locals.len) return error.InvalidLocal;
        const id = local * 2;
        const t = c.body.locals[local].ty;
        if (p.path.len == 0) return .{ .id = id, .t = t };
        if (p.path.len != 1 or c.ts.tag(t) != .tuple) return error.GapProjection;
        const projection = (try range(graph.Projection, c.body.projections, p.path))[0];
        if (projection != .field) return error.GapProjection;
        const fields = c.ts.items(c.ts.get(t).tuple.elems);
        const i = projection.field.index;
        if (fields.len != 2 or i >= 2) return error.GapTupleField;
        return .{ .id = id + i, .t = fields[i].term() };
    }

    fn integer(c: *Context, op: graph.Operand) !Integer {
        return Integer.of(c.ts, try c.operandType(op));
    }
    fn operandType(c: *Context, op: graph.Operand) !ty.Ty {
        return switch (op) {
            .copy, .move => |p| (try c.slot(p)).t,
            .constant => |k| k.ty,
        };
    }

    fn operand(c: *Context, op: graph.Operand) !V {
        return switch (op) {
            .copy, .move => |p| blk: {
                const s = try c.slot(p);
                _ = try Integer.of(c.ts, s.t);
                break :blk c.read(s.id);
            },
            .constant => |k| switch (k.value) {
                .term => |term| blk: {
                    const t = try Integer.of(c.ts, k.ty);
                    if (c.ts.tag(term) != .ct_int) return error.GapConstantTerm;
                    const n = c.ts.get(term).ct_int;
                    break :blk c.b.constU64((@as(u64, n.w1) << 32 | n.w0) & t.mask());
                },
                .zero_sized, .static, .item, .bytes => error.GapConstant,
            },
        };
    }

    fn pair(c: *Context, op: graph.Operand) !Pair {
        if (!wide(try c.operandType(op))) return error.ExpectedWide;
        switch (op) {
            .copy, .move => |p| {
                const slot_id = (try c.slot(p)).id;
                if (p.path.len != 0) return error.GapNestedPair;
                return .{ .lo = try c.read(slot_id), .hi = try c.read(slot_id + 1) };
            },
            .constant => |k| {
                if (k.value != .term or c.ts.tag(k.value.term) != .ct_int) return error.GapConstantTerm;
                const n = c.ts.get(k.value.term).ct_int;
                return .{ .lo = try c.b.constU64(@as(u64, n.w1) << 32 | n.w0), .hi = try c.b.constU64(@as(u64, n.w3) << 32 | n.w2) };
            },
        }
    }
    fn wideValue(c: *Context, r: graph.Rvalue, signed: bool) !Pair {
        const b = c.b;
        switch (r) {
            .use => |x| return c.pair(x),
            .cast => |x| {
                if (x.kind != .int_to_int) return error.GapCast;
                if (wide(try c.operandType(x.value))) return c.pair(x.value);
                const from = try c.integer(x.value);
                const lo = try from.extend(b, try c.operand(x.value));
                return .{ .lo = lo, .hi = if (from.signed) try b.asr(lo, try b.constU64(63)) else try b.constU64(0) };
            },
            inline .binary, .unchecked => |x| {
                const l = try c.pair(x.lhs);
                if (x.op == .shl or x.op == .shr) {
                    const amount = if (wide(try c.operandType(x.rhs))) (try c.pair(x.rhs)).lo else try c.operand(x.rhs);
                    return shiftPair(b, l, amount, x.op == .shr, signed);
                }
                const y = try c.pair(x.rhs);
                switch (x.op) {
                    .add, .sub => {
                        const add = x.op == .add;
                        const lo = if (add) try b.add(l.lo, y.lo) else try b.sub(l.lo, y.lo);
                        const carry = try b.cmp(.cmp_ult, if (add) lo else l.lo, if (add) l.lo else y.lo);
                        const hi = if (add) try b.add(try b.add(l.hi, y.hi), carry) else try b.sub(try b.sub(l.hi, y.hi), carry);
                        return .{ .lo = lo, .hi = hi };
                    },
                    .mul => {
                        const cross = try b.add(try b.mul(l.hi, y.lo), try b.mul(l.lo, y.hi));
                        return .{ .lo = try b.mul(l.lo, y.lo), .hi = try b.add(try b.umulh(l.lo, y.lo), cross) };
                    },
                    .bit_and, .bit_or, .bit_xor => return .{ .lo = try binary(b, .{ .bits = 64 }, x.op, l.lo, y.lo), .hi = try binary(b, .{ .bits = 64 }, x.op, l.hi, y.hi) },
                    .div, .rem => return error.GapWideDivision,
                    .shl, .shr, .lt, .le, .gt, .ge, .eq, .ne, .cmp, .offset => return error.InvalidWideOperation,
                }
            },
            else => return error.GapWideRvalue,
        }
    }
    fn assign(c: *Context, p: graph.Place, r: graph.Rvalue) !void {
        const dest = try c.slot(p);
        const b = c.b;
        if (r == .aggregate and r.aggregate.kind == .tuple and r.aggregate.fields.len == 2) {
            if (p.path.len != 0 or c.ts.tag(dest.t) != .tuple) return error.GapNestedPair;
            const elements = c.ts.items(c.ts.get(dest.t).tuple.elems);
            if (elements.len != 2) return error.InvalidPair;
            const operands = try range(graph.Operand, c.body.operands, r.aggregate.fields);
            // Either source can alias either destination.
            const first = try c.operand(operands[0]);
            const second = try c.operand(operands[1]);
            try c.write(dest.id, first);
            return c.write(dest.id + 1, second);
        }
        if (r == .checked) {
            if (p.path.len != 0) return error.GapNestedPair;
            const fields = if (c.ts.tag(dest.t) == .tuple) c.ts.items(c.ts.get(dest.t).tuple.elems) else return error.InvalidCheckedType;
            if (fields.len != 2 or fields[1].term() != ty.Ty.bool) return error.InvalidCheckedType;
            const x = r.checked;
            const t = try c.integer(x.lhs);
            const a = try c.operand(x.lhs);
            const y = try c.operand(x.rhs);
            const v = try binary(b, t, x.op, a, y);
            const overflow = try checkedOverflow(b, t, x.op, a, y, v);
            try c.write(dest.id, v);
            return c.write(dest.id + 1, overflow);
        }
        if (dest.t == ty.Ty.unit) {
            switch (r) {
                .aggregate => |ag| if (ag.kind == .tuple and ag.fields.len == 0) return,
                .use => |v| if (v == .constant and v.constant.value == .zero_sized and v.constant.ty == ty.Ty.unit) return,
                else => {},
            }
            return error.GapUnitValue;
        }
        if (wide(dest.t)) {
            if (p.path.len != 0) return error.GapNestedPair;
            const pair_value = try c.wideValue(r, dest.t == ty.Ty.prim(.i128));
            try c.write(dest.id, pair_value.lo);
            return c.write(dest.id + 1, pair_value.hi);
        }
        const t = try Integer.of(c.ts, dest.t);
        const value = switch (r) {
            .use => |v| try c.operand(v),
            inline .binary, .unchecked => |x| try binary(b, try c.integer(x.lhs), x.op, try c.operand(x.lhs), try c.operand(x.rhs)),
            .checked => return error.InvalidCheckedType,
            .unary => |x| switch (x.op) {
                .neg => try t.narrow(b, try b.sub(try b.constU64(0), try c.operand(x.value))),
                .not => try b.bitXor(try c.operand(x.value), try b.constU64(t.mask())),
                .ptr_metadata => return error.GapMetadata,
            },
            .cast => |x| blk: {
                if (x.kind != .int_to_int) return error.GapCast;
                if (wide(try c.operandType(x.value))) break :blk try t.narrow(b, (try c.pair(x.value)).lo);
                const from = try c.integer(x.value);
                break :blk try t.narrow(b, try from.extend(b, try c.operand(x.value)));
            },
            .repeat, .aggregate => return error.GapAggregate,
            .ref, .raw_ref => return error.GapAddress,
            .thread_local => return error.GapThreadLocal,
            .discriminant => return error.GapDiscriminant,
            inline .size_of, .align_of => |item, kind| blk: {
                const l: layout.Layout = if (item == ty.Ty.unit) .{} else switch (c.ts.get(item)) {
                    .prim => |prim| layout.primitive(prim),
                    .fn_def => .{},
                    else => return error.GapLayoutQuery,
                };
                if (l.metadata != .none) return error.UnsizedLayoutQuery;
                break :blk try b.constU64(if (kind == .size_of) l.size else l.alignment);
            },
            .runtime_check => return error.GapRuntimeCheck,
        };
        try c.write(dest.id, value);
    }
};

fn binary(b: *Builder, t: Integer, op: graph.BinaryOp, x: V, y: V) !V {
    const value = switch (op) {
        .add => try b.add(x, y),
        .sub => try b.sub(x, y),
        .mul => try b.mul(x, y),
        .div => if (t.signed) try b.sdiv(try t.extend(b, x), try t.extend(b, y)) else try b.udiv(x, y),
        .rem => blk: {
            if (!t.signed) return b.urem(x, y);
            const quotient = try b.sdiv(try t.extend(b, x), try t.extend(b, y));
            break :blk try b.sub(x, try b.mul(quotient, y));
        },
        .bit_xor => return b.bitXor(x, y),
        .bit_or => return b.bitOr(x, y),
        .bit_and => return b.bitAnd(x, y),
        .shl, .shr => blk: {
            const amount = try b.bitAnd(y, try b.constU64(t.bits - 1));
            if (op == .shl) break :blk try b.shl(x, amount);
            if (!t.signed) return b.lsr(x, amount);
            break :blk try b.asr(try t.extend(b, x), amount);
        },
        .eq => return b.cmp(.cmp_eq, x, y),
        .ne => return b.cmp(.cmp_ne, x, y),
        .lt, .le, .gt, .ge => {
            const swap = op == .gt or op == .ge;
            const strict = op == .lt or op == .gt;
            const cmp: ssa.Op = if (t.signed) (if (strict) .cmp_lt else .cmp_le) else (if (strict) .cmp_ult else .cmp_ule);
            return b.cmp(cmp, try t.extend(b, if (swap) y else x), try t.extend(b, if (swap) x else y));
        },
        .cmp => return error.GapThreeWayComparison,
        .offset => return error.GapPointerOffset,
    };
    return t.narrow(b, value);
}

fn checkedOverflow(b: *Builder, t: Integer, op: graph.BinaryOp, x: V, y: V, v: V) !V {
    switch (op) {
        .shl, .shr => return b.cmp(.cmp_ule, try b.constU64(t.bits), y),
        .mul => {
            if (t.bits < 64) {
                const full = try b.mul(try t.extend(b, x), try t.extend(b, y));
                return b.cmp(.cmp_ne, full, try t.extend(b, v));
            }
            if (!t.signed) return b.cmp(.cmp_ne, try b.umulh(x, y), try b.constU64(0));
            return b.cmp(.cmp_ne, try b.smulh(x, y), try b.asr(v, try b.constU64(63)));
        },
        .add, .sub => {
            if (!t.signed) return if (op == .add) b.cmp(.cmp_ult, v, x) else b.cmp(.cmp_ult, x, y);
            // For addition both inputs must differ in sign from the
            // result. For subtraction the input signs must differ.
            const a = try b.bitXor(x, v);
            const d = try b.bitXor(y, if (op == .add) v else x);
            const sign = try b.constU64(@as(u64, 1) << @intCast(t.bits - 1));
            return b.cmp(.cmp_ule, sign, try b.bitAnd(a, d));
        },
        .div, .rem, .bit_xor, .bit_and, .bit_or, .eq, .lt, .le, .ne, .ge, .gt, .cmp, .offset => return error.InvalidCheckedOperation,
    }
}

// Shifting a limb by 64 wraps to zero bits on both targets. Select the
// cross-limb contribution explicitly at multiples of 64.
fn shiftPair(b: *Builder, x: Pair, amount: V, right: bool, signed: bool) !Pair {
    const zero = try b.constU64(0);
    const n = try b.bitAnd(amount, try b.constU64(63));
    const over = try b.cmp(.cmp_ne, try b.bitAnd(amount, try b.constU64(64)), zero);
    const reverse = try b.bitAnd(try b.sub(zero, n), try b.constU64(63));
    const src = if (right) x.hi else x.lo;
    const cross = try b.select(.u64, try b.cmp(.cmp_eq, n, zero), zero, if (right) try b.shl(src, reverse) else try b.lsr(src, reverse));
    if (right) {
        const hi = if (signed) try b.asr(x.hi, n) else try b.lsr(x.hi, n);
        const fill = if (signed) try b.asr(x.hi, try b.constU64(63)) else zero;
        return .{ .lo = try b.select(.u64, over, hi, try b.bitOr(try b.lsr(x.lo, n), cross)), .hi = try b.select(.u64, over, fill, hi) };
    }
    const lo = try b.shl(x.lo, n);
    return .{ .lo = try b.select(.u64, over, zero, lo), .hi = try b.select(.u64, over, lo, try b.bitOr(try b.shl(x.hi, n), cross)) };
}
