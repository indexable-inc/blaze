//! Rust passes scalar bits in machine words. A two-word result lives in
//! caller storage. Beyond the inline SSA limit the last argument points at
//! the remaining words, so large signatures don't inflate every function.
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const V = ssa.ValueId;
const Builder = ssa.SsaBuilder;
const limit: u32 = ssa.MAX_PARAMS;
const lower = @import("lower.zig");
const Integer = lower.Integer;
const Context = lower.Context;

pub const Instance = struct { id: ssa.FnId, signature: ty.Sig };
pub const Instances = std.AutoHashMapUnmanaged(ty.Ty, Instance);
pub const Options = struct {
    instances: ?*const Instances = null,
    c_abi: ?@import("../ids.zig").Symbol = null,
    export_c: bool = false,
};

fn words(ts: ty.Types, t: ty.Ty, c: bool) !u2 {
    if (t == ty.Ty.unit) return 0;
    if (ts.tag(t) == .fn_ptr) return 1;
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
    const integer = try Integer.of(ts, t);
    if (c and integer.bits != 64) return error.GapCNarrowInteger;
    return 1;
}

const Plan = struct {
    count: u32 = 0,
    result: u2,
    c: bool,
    params: [limit]ssa.IrType = @splat(.u64),

    fn init(ts: ty.Types, output: ty.Ty, c: bool) !Plan {
        const result = try words(ts, output, c);
        var plan: Plan = .{ .result = result, .c = c };
        if (result == 2) {
            plan.params[0] = .ptr;
            plan.count = 1;
        }
        return plan;
    }
    fn add(p: *Plan, ts: ty.Types, t: ty.Ty) !void {
        const n = try words(ts, t, p.c);
        if (n == 0 and p.c) return error.GapCUnitArgument;
        if (p.count > std.math.maxInt(u29) - @as(u32, n)) return error.ArgumentAreaTooLarge;
        p.count += n;
        if (p.count > limit) {
            if (p.c) return error.GapCArgumentCount;
            p.params[limit - 1] = .ptr;
        }
    }
    pub fn signature(p: *const Plan) ssa.Signature {
        return .{ .params = p.params[0..@min(p.count, limit)], .result = if (p.result == 1) .u64 else .void };
    }
    fn offset(p: *const Plan, i: u32) ?u32 {
        if (p.count <= limit or i < limit - 1) return null;
        return (i - (limit - 1)) * 8;
    }
};

pub fn definition(ts: ty.Types, body: *const g.Body, c: bool) !Plan {
    var plan = try Plan.init(ts, body.locals[0].ty, c);
    for (body.locals[1..][0..body.args]) |arg| try plan.add(ts, arg.ty);
    return plan;
}

pub const Entry = struct {
    result: ?V,
    pub fn finish(e: Entry, c: *Context) !void {
        if (e.result) |ptr| {
            try c.b.store64(ptr, try c.read(0), 0);
            try c.b.store64(ptr, try c.read(1), 8);
        }
        try c.b.ret(if (c.b.ret_type == .void) null else try c.read(0));
    }
};

pub fn parameters(c: *Context, plan: *const Plan) !Entry {
    var args: [limit]V = undefined;
    for (0..plan.signature().params.len) |i| args[i] = try c.b.param(@intCast(i));
    var index: u32 = @intFromBool(plan.result == 2);
    for (c.body.locals[1..][0..c.body.args], 1..) |local, i| {
        const n = try words(c.ts, local.ty, plan.c);
        for (0..n) |j| {
            defer index += 1;
            var v = if (plan.offset(index)) |off| try c.b.load64(args[limit - 1], off) else args[index];
            if (n == 1 and c.ts.tag(local.ty) != .fn_ptr) v = try (try Integer.of(c.ts, local.ty)).narrow(c.b, v);
            try c.write(@intCast(i * 2 + j), v);
        }
    }
    return .{ .result = if (plan.result == 2) args[0] else null };
}

const Out = struct {
    args: [limit]V = undefined,
    index: u32 = 0,
    plan: *const Plan,
    fn push(o: *Out, b: *Builder, v: V) !void {
        defer o.index += 1;
        if (o.plan.offset(o.index)) |off| {
            try b.store64(o.args[limit - 1], v, off);
        } else {
            o.args[o.index] = if (b.insts.items(.ty)[v] == .i1) try b.bitAnd(v, try b.constU64(1)) else v;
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
    var plan = try Plan.init(c.ts, dest.t, is_c);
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
        if (item == ty.Ty.unit) {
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
    const v = try b.invoke(callee, signature, out.args[0..signature.params.len]);
    if (plan.result == 2) {
        try c.write(dest.id, try b.load64(out.args[0], 0));
        try c.write(dest.id + 1, try b.load64(out.args[0], 8));
    } else if (plan.result == 1) try c.write(dest.id, v);
    try b.jump(target);
}
