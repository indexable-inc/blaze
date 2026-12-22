pub const records_api = @import("records.zig");
const slices = @import("slices.zig");
const virtual = @import("virtual.zig");
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const V = ssa.ValueId;
const Builder = ssa.SsaBuilder;
const limit = abi.limit;
const lower = @import("lower.zig");
const arrays = @import("arrays.zig");
const places = @import("places.zig");
const floats = @import("floats.zig");
const Integer = lower.Integer;
const Context = lower.Context;

const abi = @import("abi.zig");
const words = abi.words;
const Cursor = abi.Cursor;
const Plan = abi.Plan;
pub const Instance = abi.Instance;
pub const Instances = abi.Instances;
pub const Target = abi.Target;
pub const Checks = abi.Checks;
pub const Options = abi.Options;
pub const intrinsics = @import("intrinsics.zig");
pub const definition = abi.definition;

pub const Entry = struct {
    result: ?V,
    c_abi: bool,
    indirect: ?V,
    pub fn finish(e: Entry, c: *Context) !void {
        if (c.body.locals[0].ty == ty.Ty.never) return error.ReturnFromNever;
        const result = c.body.locals[0].ty;
        if (e.c_abi and c.ts.tag(result) == .adt) {
            const rec = try records_api.lookup(c.records, result);
            if (rec.fields.len == 1 and rec.compact()) return c.b.ret(try c.read(0));
            if (rec.compact() and e.result == null) return c.b.ret(try floats.bits(c.b, try rec.combine(c, .{ .lo = try c.read(0), .hi = try c.read(1) }), c.b.ret_type));
        }
        if (e.indirect) |ptr| {
            try arrays.copy(c, c.body.locals[0].ty, ptr, c.homes.?[0].base);
            return c.b.ret(if (c.b.ret_type == .void) null else ptr);
        }
        if (e.result) |ptr| {
            try c.b.store64(ptr, try c.read(0), 0);
            try c.b.store64(ptr, try c.read(1), 8);
            return c.b.ret(ptr);
        }
        if (c.b.ret_type == .void) return c.b.ret(null);
        var v = try c.read(0);
        const t = c.body.locals[0].ty;
        if (floats.kind(t) != null) v = try floats.bits(c.b, v, c.b.ret_type) else if (e.c_abi and !places.pointer(c.ts, t)) v = try (try Integer.of(c.ts, t)).extend(c.b, v);
        try c.b.ret(v);
    }
};

pub fn parameters(c: *Context, plan: *const Plan) !Entry {
    var args: [limit]V = undefined;
    const first: u32 = @intFromBool(plan.output.isPair());
    if (first == 1) args[0] = try c.b.stackAlloc(16, 16);
    for (first..@min(plan.count, limit)) |i| args[i] = try c.b.param(@intCast(i - first));
    const area = if (plan.cursor.bytes != 0) try c.b.argumentArea(.incoming, plan.cursor.bytes) else ssa.NONE;
    var cursor: Cursor = .{ .gp = @intFromBool(plan.win_record or (plan.indirect and plan.output == .u64)) };
    var index: u32 = first + @as(u32, @intFromBool(plan.indirect or plan.win_record));
    for (c.body.locals[1..][0..c.body.args], 1..) |local, i| {
        const n = try words(c.ts, local.ty, plan.c, c.records);
        if (plan.c and n == 1 and c.ts.tag(local.ty) == .adt) {
            const rec = try records_api.lookup(c.records, local.ty);
            if (rec.compact()) {
                const fp = rec.singles() and plan.target != .win64;
                const stack = if (fp) try cursor.singles(plan.target.?) else try cursor.compact(plan.target.?, rec);
                if (fp and stack == null and plan.target != .sysv) {
                    for (0..2) |k| try c.write(@intCast(i * lower.stride + k), try floats.bits(c.b, args[index + k], .u64));
                    index += 2;
                    continue;
                }
                const value = if (stack) |s| try s.load(c.b, area) else blk: {
                    defer index += 1;
                    break :blk args[index];
                };
                try rec.split(c, .{ .id = @intCast(i * lower.stride), .t = local.ty }, try floats.bits(c.b, value, .u64));
                continue;
            }
            const src = if (try cursor.memory(plan.target.?, c.ts, local.ty, c.records)) |slot|
                if (plan.target == .sysv) try c.b.add(area, try c.b.constU64(slot.offset)) else try slot.load(c.b, area)
            else blk: {
                defer index += 1;
                break :blk args[index];
            };
            try arrays.copy(c, local.ty, c.homes.?[i * lower.stride].base, src);
            continue;
        }
        if (plan.c and n == 2) {
            const w = try cursor.wide(plan.target.?, c.ts, local.ty, try records_api.banks(c.ts, c.records, local.ty, plan.target.?));
            const id: u32 = @intCast(i * lower.stride);
            switch (w) {
                .regs => |pad| {
                    const start = index + @as(u32, @intFromBool(pad));
                    try c.write(id, try floats.bits(c.b, args[start], .u64));
                    try c.write(id + 1, try floats.bits(c.b, args[start + 1], .u64));
                },
                .stack => |off| {
                    try c.write(id, try c.b.load64(area, off));
                    try c.write(id + 1, try c.b.load64(area, off + 8));
                },
                .indirect => |slot| {
                    const ptr = if (slot) |s| try s.load(c.b, area) else args[index];
                    try c.write(id, try c.b.load64(ptr, 0));
                    try c.write(id + 1, try c.b.load64(ptr, 8));
                },
            }
            index += w.count();
            continue;
        }
        for (0..n) |j| {
            const stack = if (plan.c) try cursor.next(plan.target.?, c.ts, local.ty) else null;
            var v = if (stack) |slot| try slot.load(c.b, area) else blk: {
                defer index += 1;
                break :blk if (plan.offset(index)) |off| try c.b.load64(args[limit - 1], off) else args[index];
            };
            if (c.ts.tag(local.ty) == .adt and !(try records_api.large(c.ts, c.records, local.ty)) and n == 1) {
                try c.write(@intCast(i * lower.stride + j), v);
                continue;
            }
            if (c.ts.tag(local.ty) == .array or (n == 1 and c.ts.tag(local.ty) == .adt)) {
                try arrays.copy(c, local.ty, c.homes.?[i * lower.stride].base, v);
                continue;
            }
            if (floats.kind(local.ty)) |ft| v = try floats.bits(c.b, v, ft) else if (n == 1 and !places.pointer(c.ts, local.ty)) v = try (try Integer.of(c.ts, local.ty)).narrow(c.b, try floats.bits(c.b, v, .u64));
            try c.write(@intCast(i * lower.stride + j), v);
        }
    }
    return .{ .indirect = if (plan.indirect) args[0] else null, .c_abi = plan.c, .result = if (plan.result == 2) args[0] else null };
}

const Out = struct {
    args: [limit]V = undefined,
    index: u32 = 0,
    plan: *const Plan,
    cursor: Cursor = .{},
    area: V = ssa.NONE,
    fn cArgument(o: *Out, c: *Context, item: ty.Ty, operand: g.Operand) !void {
        const b = c.b;
        if (c.ts.tag(item) == .adt and (try records_api.lookup(c.records, item)).info.size > 16) {
            const src = try records_api.address(c, operand);
            const slot = try o.cursor.memory(o.plan.target.?, c.ts, item, c.records);
            if (o.plan.target == .sysv) {
                return arrays.copy(c, item, try b.add(o.area, try b.constU64(slot.?.offset)), src);
            }
            const temp = try records_api.local(c, item);
            try arrays.copy(c, item, temp, src);
            if (slot) |s| return s.store(b, o.area, temp);
            return o.push(b, try floats.bits(b, temp, .u64));
        }
        if (lower.wide(item) or c.ts.tag(item) == .adt) {
            const pair = if (lower.wide(item)) try c.pair(operand) else try records_api.read(c, operand);
            if (c.ts.tag(item) == .adt) {
                const rec = try records_api.lookup(c.records, item);
                if (rec.compact()) {
                    if (rec.singles() and o.plan.target != .win64) {
                        if (try o.cursor.singles(o.plan.target.?)) |s| return s.store(b, o.area, try rec.combine(c, pair));
                        if (o.plan.target == .sysv) {
                            o.args[o.index] = try floats.bits(b, try rec.combine(c, pair), .f64);
                            o.index += 1;
                        } else {
                            o.args[o.index] = try floats.bits(b, pair.lo, .f32);
                            o.args[o.index + 1] = try floats.bits(b, pair.hi, .f32);
                            o.index += 2;
                        }
                        return;
                    }
                    const value = try rec.combine(c, pair);
                    if (try o.cursor.compact(o.plan.target.?, rec)) |s| return s.store(b, o.area, value);
                    return o.push(b, value);
                }
            }
            const w = try o.cursor.wide(o.plan.target.?, c.ts, item, try records_api.banks(c.ts, c.records, item, o.plan.target.?));
            switch (w) {
                .regs => |pad| {
                    if (pad) o.args[o.index] = try b.constU64(0);
                    const start = o.index + @as(u32, @intFromBool(pad));
                    o.args[start] = try floats.bits(b, pair.lo, o.plan.params[start]);
                    o.args[start + 1] = try floats.bits(b, pair.hi, o.plan.params[start + 1]);
                },
                .stack => |off| {
                    try b.store64(o.area, pair.lo, off);
                    try b.store64(o.area, pair.hi, off + 8);
                },
                .indirect => |slot| {
                    const ptr = try b.stackAlloc(16, 16);
                    try b.store64(ptr, pair.lo, 0);
                    try b.store64(ptr, pair.hi, 8);
                    if (slot) |s| try s.store(b, o.area, ptr) else o.args[o.index] = try b.reinterpret(ptr, .u64);
                },
            }
            o.index += w.count();
            return;
        }
        var v = try c.operand(operand);
        if (try o.cursor.next(o.plan.target.?, c.ts, item)) |slot| return slot.store(b, o.area, try floats.bits(b, v, .u64));
        if (floats.kind(item) == null and !places.pointer(c.ts, item)) v = try (try Integer.of(c.ts, item)).extend(b, v);
        o.args[o.index] = try floats.bits(b, v, o.plan.params[o.index]);
        o.index += 1;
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

// A function item carries its instance in its type, including when flow
// materializes it into a temporary before applying the coercion.
pub fn checkItem(op: g.Operand) !void {
    if (op == .constant and op.constant.value != .zero_sized) return error.GapFunctionItem;
}

pub fn emit(c: *Context, call: @FieldType(g.Terminator, "call"), opts: Options) !void {
    if (call.unwind != .unreachable_) return error.GapCallUnwind;
    const target = if (call.target) |t| try c.blockId(t) else null;
    const dest = try c.slot(call.dest);
    if ((target == null) != (dest.t == ty.Ty.never)) return error.InvalidDivergingCall;
    const t = try c.operandType(call.callee);
    const operands = try lower.range(g.Operand, c.body.operands, call.args);
    if (opts.intrinsics) |table| if (table.get(t)) |op| {
        if (c.ts.tag(t) != .fn_def) return error.GapCallee;
        try checkItem(call.callee);
        try intrinsics.emit(c, op, dest, operands);
        return c.b.jump(target orelse return error.InvalidDivergingCall);
    };
    const method = try virtual.method(c.vtables, t);
    var callee: ssa.Callee = undefined;
    const sig_id = switch (c.ts.get(t)) {
        .fn_def => blk: {
            try checkItem(call.callee);
            if (method) |m| {
                callee = .{ .indirect = try virtual.target(c, m, operands) };
                break :blk m.signature;
            }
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
    if (sig.flags.variadic and sig.abi == .empty) return error.GapVariadicAbi;
    const is_c = sig.abi != .empty;
    if (is_c and sig.abi != opts.c_abi) return error.GapAbi;
    const types = c.ts.items(sig.tys);

    if (types.len == 0) return error.InvalidSignature;
    const fixed = types.len - 1;
    if (fixed > operands.len or (!sig.flags.variadic and fixed != operands.len)) return error.CallArity;
    const result = types[fixed];
    if (result.sort != .ty or result.term() != dest.t) return error.CallResultType;
    var plan = try Plan.init(c.ts, dest.t, is_c, opts);
    const projected_record = if (call.dest.path.len != 0 and c.ts.tag(dest.t) == .adt and !plan.indirect and plan.result != 0) try records_api.pair(c.ts, c.records, dest.t, is_c) else null;
    if (plan.result == 2 and call.dest.path.len != 0 and projected_record == null and !lower.wide(dest.t) and !slices.fat(c.ts, dest.t)) return error.GapNestedPair;
    for (operands, 0..) |op, i| {
        const actual = try c.operandType(op);
        if (i < fixed) {
            if (types[i].sort != .ty or types[i].term() != actual) return error.CallArgumentType;
        } else {
            if (i == fixed) plan.cursor.variadic(plan.target.?);
            if (c.ts.tag(actual) == .prim) switch (c.ts.get(actual).prim) {
                .i8, .i16, .u8, .u16, .bool, .f32 => return error.UnpromotedVariadicArgument,
                .i128, .u128 => return error.GapWideVararg,
                else => {},
            } else if (!places.pointer(c.ts, actual)) return error.GapAggregateVararg;
        }
        try plan.add(c.ts, if (method != null and i == 0) ty.Ty.prim(.u64) else actual);
    }
    const b = c.b;
    var out: Out = .{ .plan = &plan };
    if (plan.cursor.bytes != 0) out.area = try b.argumentArea(.outgoing, plan.cursor.bytes);
    if (plan.count > limit) out.args[limit - 1] = try b.stackAlloc((plan.count - (limit - 1)) * 8, 8);
    if (plan.indirect) {
        if (plan.output == .u64) out.cursor.gp = 1;
        try out.push(b, try floats.bits(b, try dest.address(c), plan.params[0]));
    }
    var result_slot: V = ssa.NONE;
    if (plan.result == 2) {
        result_slot = try b.stackAlloc(16, 16);
        if (plan.win_record) out.cursor.gp = 1;
        try out.push(b, if (plan.win_record) try b.reinterpret(result_slot, .u64) else result_slot);
    }
    for (operands, 0..) |op, i| {
        if (i == fixed) out.cursor.variadic(plan.target.?);
        const item = if (i < fixed) types[i].term() else try c.operandType(op);
        if (method != null and i == 0) {
            const receiver = try slices.source(c, op);
            try out.push(b, (try receiver.readPair(c)).lo);
        } else if (is_c) {
            try out.cArgument(c, item, op);
        } else if (c.ts.tag(item) == .fn_def) {
            try checkItem(op);
        } else if (item == ty.Ty.unit) {
            if (op == .constant and op.constant.value != .zero_sized) return error.GapConstant;
        } else if (c.ts.tag(item) == .array or (c.ts.tag(item) == .adt and (try records_api.lookup(c.records, item)).info.size > 16)) {
            const slot = switch (op) {
                .copy, .move => |p| try c.slot(p),
                .constant => return error.GapArrayConstant,
            };
            try out.push(b, try floats.bits(b, try slot.address(c), .u64));
        } else if (c.ts.tag(item) == .adt) {
            const rec = try records_api.lookup(c.records, item);
            if (rec.emptyRecord()) {
                if (op == .constant and op.constant.value != .zero_sized) return error.GapRecordConstant;
                continue;
            }
            if (rec.enumeration) |e| {
                const src = switch (op) {
                    .copy, .move => |p| try c.slot(p),
                    .constant => return error.GapEnumConstant,
                };
                if (src.derefs != 0) return error.GapNestedEnum;
                try out.push(b, try c.read(src.id));
                if (e.words() == 2) try out.push(b, try c.read(src.id + 1));
                continue;
            }
            const record = try records_api.read(c, op);
            try out.push(b, record.lo);
            if (record.hi != ssa.NONE) try out.push(b, record.hi);
        } else if (slices.fat(c.ts, item)) {
            if (op == .constant) {
                const pair = try lower.constants.literalSlice(c, op.constant);
                try out.push(b, pair.lo);
                try out.push(b, pair.hi);
                continue;
            }
            const src = try slices.source(c, op);
            const parts = try src.readPair(c);
            try out.push(b, parts.lo);
            try out.push(b, parts.hi);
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
    var signature = plan.signature();
    signature.variadic = sig.flags.variadic;
    const v = try b.invoke(callee, signature, out.args[0..@min(plan.count, limit)]);
    if (plan.result == 2) {
        const pair = @import("wide.zig").Pair{ .lo = try b.load64(result_slot, 0), .hi = try b.load64(result_slot, 8) };
        if (projected_record) |rec| try records_api.store(c, dest, rec, pair) else try dest.writePair(c, pair);
    } else if (is_c and !plan.indirect and c.ts.tag(dest.t) == .adt) {
        try (try records_api.lookup(c.records, dest.t)).split(c, dest, try floats.bits(b, v, .u64));
    } else if (projected_record) |rec| {
        try records_api.store(c, dest, rec, .{ .lo = v, .hi = ssa.NONE });
    } else if (plan.result == 1 and !plan.indirect) {
        const bits = if (floats.kind(dest.t)) |ft| try floats.bits(b, v, ft) else if (is_c and !places.pointer(c.ts, dest.t)) try (try Integer.of(c.ts, dest.t)).narrow(b, v) else v;
        try dest.put(c, bits);
    }
    if (target) |next| try b.jump(next) else try b.trap();
}
