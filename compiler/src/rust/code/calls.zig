//! Rust passes scalar bits in machine words. Pair returns cross the call
//! in two registers. Beyond the inline SSA limit the last argument points at
//! the remaining words, so large signatures don't inflate every function.
pub const records_api = @import("records.zig");
const slices = @import("slices.zig");
const virtual = @import("virtual.zig");
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const V = ssa.ValueId;
const Builder = ssa.SsaBuilder;
const limit: u32 = ssa.MAX_PARAMS;
const lower = @import("lower.zig");
const arrays = @import("arrays.zig");
const places = @import("places.zig");
const floats = @import("floats.zig");
const Integer = lower.Integer;
const Context = lower.Context;

pub const Instance = struct { id: ssa.FnId, signature: ty.Sig };
pub const Instances = std.AutoHashMapUnmanaged(ty.Ty, Instance);
pub const Target = enum { apple_arm64, aapcs64, sysv, win64 };
pub const Checks = struct {
    ub: bool,
    contracts: bool,
    overflow: bool,
    pub fn enabled(self: Checks, kind: @FieldType(g.Rvalue, "runtime_check")) bool {
        return switch (kind) {
            .ub => self.ub,
            .contracts => self.contracts,
            .overflow => self.overflow,
        };
    }
};
pub const Options = struct {
    checks: ?Checks = null,
    assertions: ?*const @import("dispatch.zig").Assertions = null,
    vtables: ?*const virtual.Registry = null,
    drops: ?*const @import("dispatch.zig").Table = null,
    pool: ?*const lower.constants.Pool = null,
    records: ?*const records_api.Table = null,
    instances: ?*const Instances = null,
    c_abi: ?@import("../ids.zig").Symbol = null,
    export_c: bool = false,
    target: ?Target = null,
};

fn words(ts: ty.Types, t: ty.Ty, c: bool, records: ?*const records_api.Table) !u2 {
    if (ts.tag(t) == .adt) {
        if ((try records_api.lookup(records, t)).enumeration) |e| {
            if (c) return error.GapCEnum;
            return e.words();
        }
        if (try records_api.large(ts, records, t)) {
            if (c and !(try records_api.lookup(records, t)).c) return error.GapCRepresentation;
            return 1;
        }
        _ = try records_api.pair(ts, records, t, c);
        return 2;
    }
    if (t == ty.Ty.unit) return 0;
    if (slices.fat(ts, t)) return if (c) error.GapCAggregate else 2;
    if (places.pointer(ts, t)) {
        try places.thinWith(ts, t, records);
        return 1;
    }
    if (floats.kind(t) != null) return 1;
    if (ts.tag(t) == .array) {
        if (c) return error.GapCAggregate;
        _ = try arrays.shape(ts, t);
        return 1;
    }
    if (lower.wide(t)) return 2;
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

const Stack = struct {
    offset: u32,
    size: u8,

    fn load(slot: Stack, b: *Builder, base: V) !V {
        return switch (slot.size) {
            1 => b.load8(base, slot.offset),
            2 => b.load16(base, slot.offset),
            4 => b.load32(base, slot.offset),
            8 => b.load64(base, slot.offset),
            else => error.InvalidStackArgument,
        };
    }
    fn store(slot: Stack, b: *Builder, base: V, v: V) !void {
        return switch (slot.size) {
            1 => b.store8(base, v, slot.offset),
            2 => b.store16(base, v, slot.offset),
            4 => b.store32(base, v, slot.offset),
            8 => b.store64(base, v, slot.offset),
            else => error.InvalidStackArgument,
        };
    }
};

// Walk twice so the full signature and frame are known before emitting
// instructions. Only register arguments occupy the fixed SSA header.
const Cursor = struct {
    gp: u8 = 0,
    fp: u8 = 0,
    bytes: u32 = 0,
    apple_varargs: bool = false,

    const Wide = union(enum) {
        regs: bool,
        stack: u32,
        indirect: ?Stack,

        fn count(w: Wide) u32 {
            return switch (w) {
                .regs => |pad| if (pad) @as(u32, 3) else 2,
                .stack => 0,
                .indirect => |slot| @intFromBool(slot == null),
            };
        }
    };

    fn wide(cur: *Cursor, target: Target, ts: ty.Types, t: ty.Ty, bank: ssa.IrType) !Wide {
        if (target == .win64) return .{ .indirect = try cur.next(target, ts, .prim(.u64)) };
        const max: u8 = if (target == .sysv) 6 else 8;
        if (bank != .pair64) {
            const fp: u8 = if (bank == .pair_ff) 2 else 1;
            if (cur.fp + fp <= 8 and cur.gp + 2 - fp <= max) {
                cur.fp += fp;
                cur.gp += 2 - fp;
                return .{ .regs = false };
            }
            if (target != .sysv) cur.fp = 8;
            if (cur.bytes > std.math.maxInt(u24) - 24) return error.ArgumentAreaTooLarge;
            const offset = std.mem.alignForward(u32, cur.bytes, 8);
            cur.bytes = offset + 16;
            return .{ .stack = offset };
        }
        const pad = lower.wide(t) and target == .aapcs64 and cur.gp % 2 != 0;
        if (cur.gp + @as(u8, @intFromBool(pad)) + 2 <= max) {
            cur.gp += 2 + @as(u8, @intFromBool(pad));
            return .{ .regs = pad };
        }
        // SysV rolls back an incomplete assignment. AAPCS closes the bank.
        if (target != .sysv) cur.gp = max;
        if (cur.bytes > std.math.maxInt(u24) - 32) return error.ArgumentAreaTooLarge;
        const offset = std.mem.alignForward(u32, cur.bytes, if (lower.wide(t)) 16 else 8);
        cur.bytes = offset + 16;
        return .{ .stack = offset };
    }

    fn memory(cur: *Cursor, target: Target, ts: ty.Types, t: ty.Ty, records: ?*const records_api.Table) !?Stack {
        if (target != .sysv) return cur.next(target, ts, .prim(.u64));
        const bytes: u32 = @intCast((try records_api.lookup(records, t)).info.size);
        if (cur.bytes > std.math.maxInt(u24) - bytes) return error.ArgumentAreaTooLarge;
        defer cur.bytes += bytes;
        return .{ .offset = cur.bytes, .size = 8 };
    }
    fn variadic(cur: *Cursor, target: Target) void {
        if (target == .apple_arm64) {
            cur.gp = 8;
            cur.fp = 8;
            cur.apple_varargs = true;
        }
    }
    fn next(cur: *Cursor, target: Target, ts: ty.Types, t: ty.Ty) !?Stack {
        const f = floats.kind(t);
        const counter = if (f != null and target != .win64) &cur.fp else &cur.gp;
        const capacity: u8 = switch (target) {
            .win64 => 4,
            .sysv => if (f != null) @as(u8, 8) else 6,
            .apple_arm64, .aapcs64 => 8,
        };
        if (counter.* < capacity) {
            counter.* += 1;
            return null;
        }
        const size: u8 = if (f) |ft| ft.byteWidth() else if (places.pointer(ts, t)) 8 else @max(1, (try Integer.of(ts, t)).bits / 8);
        const stride = if (target == .apple_arm64 and !cur.apple_varargs) size else @as(u8, 8);
        if (cur.bytes > std.math.maxInt(u24) - 16) return error.ArgumentAreaTooLarge;
        const offset = std.mem.alignForward(u32, cur.bytes, stride);
        cur.bytes = offset + stride;
        return .{ .offset = offset, .size = size };
    }
};

const Plan = struct {
    count: u32 = 0,
    result: u2,
    indirect: bool = false,
    win_record: bool = false,
    records: ?*const records_api.Table,
    c: bool,
    target: ?Target,
    output: ssa.IrType,
    cursor: Cursor = .{},
    params: [limit]ssa.IrType = @splat(.u64),

    fn init(ts: ty.Types, output: ty.Ty, c: bool, opts: Options) !Plan {
        const result = if (output == ty.Ty.never) @as(u2, 0) else try words(ts, output, c, opts.records);
        if (c and opts.target == null) return error.GapCTarget;
        var plan: Plan = .{ .records = opts.records, .result = result, .c = c, .target = opts.target, .output = if (result != 1) .void else if (c) floats.kind(output) orelse .u64 else .u64 };
        if (ts.tag(output) == .array or (ts.tag(output) == .adt and result == 1 and (try records_api.lookup(opts.records, output)).enumeration == null)) {
            plan.indirect = true;
            plan.output = .void;
            plan.params[0] = .u64;
            if (c) switch (opts.target.?) {
                .apple_arm64, .aapcs64 => plan.params[0] = .arm_result,
                .win64, .sysv => {
                    plan.cursor.gp = 1;
                    plan.output = .u64;
                },
            };
            plan.count = 1;
        }
        if (c and result == 2 and ts.tag(output) == .adt and opts.target == .win64) {
            plan.win_record = true;
            plan.params[0] = .u64;
            plan.cursor.gp = 1;
            plan.count = 1;
            plan.output = .u64;
        } else if (result == 2) {
            plan.output = if (c) try records_api.banks(ts, opts.records, output, opts.target.?) else .pair64;
            plan.params[0] = .ptr;
            plan.count = 1;
        }
        return plan;
    }
    fn add(p: *Plan, ts: ty.Types, t: ty.Ty) !void {
        const n = try words(ts, t, p.c, p.records);
        if (n == 0 and p.c) return error.GapCUnitArgument;
        if (p.c) {
            if (n == 2) {
                const bank = try records_api.banks(ts, p.records, t, p.target.?);
                const slot = try p.cursor.wide(p.target.?, ts, t, bank);
                if (slot == .regs) {
                    if (bank == .pair_ff or bank == .pair_fi) p.params[p.count] = .f64;
                    if (bank == .pair_ff or bank == .pair_if) p.params[p.count + 1] = .f64;
                }
                p.count += slot.count();
                return;
            }
            if (ts.tag(t) == .adt) {
                if (try p.cursor.memory(p.target.?, ts, t, p.records) == null) p.count += 1;
                return;
            }
            if (try p.cursor.next(p.target.?, ts, t) == null) {
                p.params[p.count] = floats.kind(t) orelse .u64;
                p.count += 1;
            }
            return;
        }
        if (p.count > std.math.maxInt(u29) - @as(u32, n)) return error.ArgumentAreaTooLarge;
        p.count += n;
        if (p.count > limit) {
            p.params[limit - 1] = .ptr;
        }
    }
    pub fn signature(p: *const Plan) ssa.Signature {
        return .{ .params = p.params[@intFromBool(p.output.isPair())..@min(p.count, limit)], .result = p.output };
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
    indirect: ?V,
    pub fn finish(e: Entry, c: *Context) !void {
        if (c.body.locals[0].ty == ty.Ty.never) return error.ReturnFromNever;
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
            if (c.ts.tag(local.ty) == .adt and (try records_api.lookup(c.records, local.ty)).enumeration != null) {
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

pub fn emit(c: *Context, call: @FieldType(g.Terminator, "call"), opts: Options) !void {
    if (call.unwind != .unreachable_) return error.GapCallUnwind;
    const target = if (call.target) |t| try c.blockId(t) else null;
    const dest = try c.slot(call.dest);
    if ((target == null) != (dest.t == ty.Ty.never)) return error.InvalidDivergingCall;
    const t = try c.operandType(call.callee);
    const operands = try lower.range(g.Operand, c.body.operands, call.args);
    const method = try virtual.method(c.vtables, t);
    var callee: ssa.Callee = undefined;
    const sig_id = switch (c.ts.get(t)) {
        .fn_def => blk: {
            if (call.callee != .constant or call.callee.constant.value != .zero_sized) return error.GapFunctionItem;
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
    if (plan.result == 2 and call.dest.path.len != 0 and !lower.wide(dest.t) and !slices.fat(c.ts, dest.t)) return error.GapNestedPair;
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
        } else if (item == ty.Ty.unit) {
            if (op == .constant and op.constant.value != .zero_sized) return error.GapConstant;
        } else if (c.ts.tag(item) == .array or (c.ts.tag(item) == .adt and (try records_api.lookup(c.records, item)).info.size > 16)) {
            const slot = switch (op) {
                .copy, .move => |p| try c.slot(p),
                .constant => return error.GapArrayConstant,
            };
            try out.push(b, try floats.bits(b, try slot.address(c), .u64));
        } else if (c.ts.tag(item) == .adt) {
            if ((try records_api.lookup(c.records, item)).enumeration) |e| {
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
            try out.push(b, record.hi);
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
        try dest.writePair(c, .{ .lo = try b.load64(result_slot, 0), .hi = try b.load64(result_slot, 8) });
    } else if (plan.result == 1 and !plan.indirect) {
        const bits = if (floats.kind(dest.t)) |ft| try floats.bits(b, v, ft) else if (is_c and !places.pointer(c.ts, dest.t)) try (try Integer.of(c.ts, dest.t)).narrow(b, v) else v;
        try dest.put(c, bits);
    }
    if (target) |next| try b.jump(next) else try b.trap();
}
