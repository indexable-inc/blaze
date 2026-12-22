//! Rust passes scalar bits in machine words. Pair returns cross the call
//! in two registers. Beyond the inline SSA limit the last argument points at
//! the remaining words, so large signatures don't inflate every function.
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const V = ssa.ValueId;
const Builder = ssa.SsaBuilder;
const limit: u32 = ssa.MAX_PARAMS;
const lower = @import("lower.zig");
const floats = @import("floats.zig");
const Integer = lower.Integer;
const Context = lower.Context;

pub const Instance = struct { id: ssa.FnId, signature: ty.Sig };
pub const Instances = std.AutoHashMapUnmanaged(ty.Ty, Instance);
pub const Target = enum { apple_arm64, aapcs64, sysv, win64 };
pub const Options = struct {
    instances: ?*const Instances = null,
    c_abi: ?@import("../ids.zig").Symbol = null,
    export_c: bool = false,
    target: ?Target = null,
};

fn words(ts: ty.Types, t: ty.Ty, c: bool) !u2 {
    if (t == ty.Ty.unit) return 0;
    if (floats.kind(t) != null or ts.tag(t) == .fn_ptr) return 1;
    if (lower.wide(t)) {
        if (c) return error.GapCWideInteger;
        return 2;
    }
    if (ts.tag(t) == .tuple) {
        if (c) return error.GapCAggregate;
        const fields = ts.items(ts.get(t).tuple.elems);
        if (fields.len != 2) return error.GapTupleAbi;
        for (fields) |f| _ = try Integer.of(ts, f.term());
        return 2;
    }
    _ = try Integer.of(ts, t);
    return 1;
}

const Plan = struct {
    count: u32 = 0,
    result: u2,
    c: bool,
    apple: bool,
    output: ssa.IrType,
    stack_end: u16 = 0,
    gp: u8 = 0,
    fp: u8 = 0,
    stack_word: u8 = 0,
    packed_args: u32 = 0,
    logical: u32 = 0,
    positions: [limit]u8 = undefined,
    params: [limit]ssa.IrType = @splat(.u64),

    fn init(ts: ty.Types, output: ty.Ty, c: bool, opts: Options) !Plan {
        const result = try words(ts, output, c);
        if (c and opts.target == null) return error.GapCTarget;
        var plan: Plan = .{ .result = result, .c = c, .apple = c and opts.target == .apple_arm64, .output = if (result != 1) .void else if (c) floats.kind(output) orelse .u64 else .u64 };
        if (result == 2) {
            plan.output = .pair64;
            plan.params[0] = .ptr;
            plan.count = 1;
        }
        return plan;
    }
    fn add(p: *Plan, ts: ty.Types, t: ty.Ty) !void {
        const n = try words(ts, t, p.c);
        if (n == 0 and p.c) return error.GapCUnitArgument;
        if (p.c) {
            if (p.logical == limit) return error.GapCArgumentCount;
            // Darwin packs stack arguments at natural alignment. A word
            // home can hold several arguments, none straddles a word.
            const f = floats.kind(t);
            const used = if (f != null) &p.fp else &p.gp;
            if (p.apple and used.* >= 8) {
                const size: u16 = if (f) |ft| ft.byteWidth() else if (ts.tag(t) == .fn_ptr) 8 else @max(1, (try Integer.of(ts, t)).bits / 8);
                const start = std.mem.alignForward(u16, p.stack_end, size);
                if (start % 8 == 0) {
                    p.stack_word = @intCast(p.count);
                    // The first component selects the exhausted register bank.
                    p.params[p.count] = if (f != null) .f64 else .u64;
                    p.count += 1;
                }
                p.positions[p.logical] = p.stack_word * 8 + @as(u8, @intCast(start % 8));
                p.packed_args |= @as(u32, 1) << @intCast(p.logical);
                p.stack_end = start + size;
            } else {
                p.positions[p.logical] = @intCast(p.count * 8);
                p.params[p.count] = f orelse .u64;
                p.count += 1;
            }
            used.* += 1;
            p.logical += 1;
            return;
        }
        if (p.count > std.math.maxInt(u29) - @as(u32, n)) return error.ArgumentAreaTooLarge;
        p.count += n;
        if (p.count > limit) {
            p.params[limit - 1] = .ptr;
        }
    }
    pub fn signature(p: *const Plan) ssa.Signature {
        return .{ .params = p.params[@intFromBool(p.result == 2)..@min(p.count, limit)], .result = p.output };
    }
    fn offset(p: *const Plan, i: u32) ?u32 {
        if (p.count <= limit or i < limit - 1) return null;
        return (i - (limit - 1)) * 8;
    }
};

pub fn definition(ts: ty.Types, body: *const g.Body, opts: Options) !Plan {
    var plan = try Plan.init(ts, body.locals[0].ty, opts.export_c, opts);
    for (body.locals[1..][0..body.args]) |arg| try plan.add(ts, arg.ty);
    return plan;
}

pub const Entry = struct {
    result: ?V,
    c_abi: bool,
    pub fn finish(e: Entry, c: *Context) !void {
        if (e.result) |ptr| {
            try c.b.store64(ptr, try c.read(0), 0);
            try c.b.store64(ptr, try c.read(1), 8);
            return c.b.ret(ptr);
        }
        if (c.b.ret_type == .void) return c.b.ret(null);
        var v = try c.read(0);
        const t = c.body.locals[0].ty;
        if (floats.kind(t) != null) v = try floats.bits(c.b, v, c.b.ret_type) else if (e.c_abi and c.ts.tag(t) != .fn_ptr) v = try (try Integer.of(c.ts, t)).extend(c.b, v);
        try c.b.ret(v);
    }
};

pub fn parameters(c: *Context, plan: *const Plan) !Entry {
    var args: [limit]V = undefined;
    const first: u32 = @intFromBool(plan.result == 2);
    if (first == 1) args[0] = try c.b.stackAlloc(16, 16);
    for (first..@min(plan.count, limit)) |i| args[i] = try c.b.param(@intCast(i - first));
    var index: u32 = first;
    for (c.body.locals[1..][0..c.body.args], 1..) |local, i| {
        const n = try words(c.ts, local.ty, plan.c);
        for (0..n) |j| {
            defer index += 1;
            const pos = if (plan.c) plan.positions[index] else 0;
            var v = if (plan.c) args[pos / 8] else if (plan.offset(index)) |off| try c.b.load64(args[limit - 1], off) else args[index];
            if (pos % 8 != 0) v = try c.b.lsr(try floats.bits(c.b, v, .u64), try c.b.constU64((pos % 8) * 8));
            if (floats.kind(local.ty)) |ft| v = try floats.bits(c.b, v, ft) else if (n == 1 and c.ts.tag(local.ty) != .fn_ptr) v = try (try Integer.of(c.ts, local.ty)).narrow(c.b, try floats.bits(c.b, v, .u64));
            try c.write(@intCast(i * 2 + j), v);
        }
    }
    return .{ .c_abi = plan.c, .result = if (plan.result == 2) args[0] else null };
}

const Out = struct {
    args: [limit]V = undefined,
    index: u32 = 0,
    plan: *const Plan,
    fn cArgument(o: *Out, c: *Context, item: ty.Ty, operand: g.Operand) !void {
        const pos = o.plan.positions[o.index];
        const packed_arg = o.plan.packed_args & (@as(u32, 1) << @intCast(o.index)) != 0;
        o.index += 1;
        const b = c.b;
        var v = try c.operand(operand);
        if (floats.kind(item) != null) {
            if (packed_arg) v = try floats.bits(b, v, .u64);
        } else if (c.ts.tag(item) != .fn_ptr) {
            const int = try Integer.of(c.ts, item);
            if (!packed_arg) v = try int.extend(b, v);
            if (int.bits == 1) v = try int.narrow(b, v);
        }
        if (pos % 8 == 0) {
            o.args[pos / 8] = try floats.bits(b, v, o.plan.params[pos / 8]);
        } else {
            const shifted = try b.shl(v, try b.constU64((pos % 8) * 8));
            const prev = try floats.bits(b, o.args[pos / 8], .u64);
            o.args[pos / 8] = try floats.bits(b, try b.bitOr(prev, shifted), o.plan.params[pos / 8]);
        }
    }

    fn push(o: *Out, b: *Builder, v: V) !void {
        defer o.index += 1;
        if (o.plan.offset(o.index)) |off| {
            try b.store64(o.args[limit - 1], v, off);
        } else {
            o.args[o.index] = if (b.insts.items(.ty)[v] == .i1) try b.bitAnd(v, try b.constU64(1)) else if (b.insts.items(.ty)[v].isFloat()) try floats.bits(b, v, .u64) else v;
        }
    }
};

pub fn emit(c: *Context, call: @FieldType(g.Terminator, "call"), opts: Options) !void {
    if (call.unwind != .unreachable_) return error.GapCallUnwind;
    const target = try c.blockId(call.target orelse return error.GapDivergingCall);
    const dest = try c.slot(call.dest);
    const t = try c.operandType(call.callee);
    var callee: ssa.Callee = undefined;
    const sig_id = switch (c.ts.get(t)) {
        .fn_def => blk: {
            if (call.callee != .constant or call.callee.constant.value != .zero_sized) return error.GapFunctionItem;
            const instances = opts.instances orelse return error.GapInstance;
            const instance = instances.get(t) orelse return error.GapInstance;
            callee = .{ .direct = instance.id };
            break :blk instance.signature;
        },
        .fn_ptr => |ptr| blk: {
            callee = .{ .indirect = try c.operand(call.callee) };
            break :blk ptr.sig;
        },
        else => return error.GapCallee,
    };
    if (c.ts.tag(sig_id) != .sig) return error.InvalidSignature;
    const sig = c.ts.get(sig_id).sig;
    if (sig.flags.variadic) return error.GapVariadic;
    const is_c = sig.abi != .empty;
    if (is_c and sig.abi != opts.c_abi) return error.GapAbi;
    const types = c.ts.items(sig.tys);
    const operands = try lower.range(g.Operand, c.body.operands, call.args);
    if (types.len != operands.len + 1) return error.CallArity;
    const result = types[operands.len];
    if (result.sort != .ty or result.term() != dest.t) return error.CallResultType;
    var plan = try Plan.init(c.ts, dest.t, is_c, opts);
    if (plan.result == 2 and call.dest.path.len != 0) return error.GapNestedPair;
    for (operands, types[0..operands.len]) |op, arg| {
        if (arg.sort != .ty or arg.term() != try c.operandType(op)) return error.CallArgumentType;
        try plan.add(c.ts, arg.term());
    }
    const b = c.b;
    var out: Out = .{ .plan = &plan };
    if (plan.count > limit) out.args[limit - 1] = try b.stackAlloc((plan.count - (limit - 1)) * 8, 8);
    if (plan.result == 2) try out.push(b, try b.stackAlloc(16, 16));
    for (operands, types[0..operands.len]) |op, arg| {
        const item = arg.term();
        if (is_c) {
            try out.cArgument(c, item, op);
        } else if (item == ty.Ty.unit) {
            if (op == .constant and op.constant.value != .zero_sized) return error.GapConstant;
        } else if (lower.wide(item)) {
            const pair = try c.pair(op);
            try out.push(b, pair.lo);
            try out.push(b, pair.hi);
        } else if (c.ts.tag(item) == .tuple) {
            const place = switch (op) {
                .copy, .move => |p| p,
                .constant => return error.GapConstant,
            };
            if (place.path.len != 0) return error.GapNestedPair;
            const slot = try c.slot(place);
            try out.push(b, try c.read(slot.id));
            try out.push(b, try c.read(slot.id + 1));
        } else try out.push(b, try c.operand(op));
    }
    const signature = plan.signature();
    const v = try b.invoke(callee, signature, out.args[0..@min(plan.count, limit)]);
    if (plan.result == 2) {
        try c.write(dest.id, try b.load64(out.args[0], 0));
        try c.write(dest.id + 1, try b.load64(out.args[0], 8));
    } else if (plan.result == 1) {
        const bits = if (floats.kind(dest.t)) |ft| try floats.bits(b, v, ft) else if (is_c and c.ts.tag(dest.t) != .fn_ptr) try (try Integer.of(c.ts, dest.t)).narrow(b, v) else v;
        try c.write(dest.id, bits);
    }
    try b.jump(target);
}
