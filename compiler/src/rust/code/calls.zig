pub const records_api = @import("records.zig");
const virtual = @import("virtual.zig");
const std = @import("std");
const interchangeable = @import("../types/relate.zig").interchangeable;
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const V = ssa.ValueId;
const Builder = ssa.SsaBuilder;
const limit = abi.limit;
const lower = @import("lower.zig");
const arrays = @import("arrays.zig");
const places = @import("places.zig");
const values = @import("values.zig");
const floats = @import("floats.zig");
const Integer = lower.Integer;
const Pair = @import("wide.zig").Pair;
const Context = lower.Context;

const constants = @import("constants.zig");
const abi = @import("abi.zig");
const aggregate = @import("aggregate.zig");
const words = abi.words;
const Cursor = abi.Cursor;
const Plan = abi.Plan;
pub const Instance = abi.Instance;
pub const Instances = abi.Instances;
pub const Target = abi.Target;
pub const Checks = abi.Checks;
pub const Foreign = abi.Foreign;
pub const Options = abi.Options;
pub const intrinsics = @import("intrinsics.zig");
pub const definition = abi.definition;

pub const Entry = struct {
    result: ?V,
    c_abi: bool,
    registers: abi.Registers,
    indirect: ?V,
    location: V,

    pub fn finish(e: Entry, c: *Context) !void {
        // `fn f<T>(t: T) -> T { t }` returns in the instance for `!` too, where nothing gets that far.
        if (c.body.locals[0].ty == ty.Ty.never) return c.b.trap();
        const result = c.body.locals[0].ty;
        const as = try abi.carrier(c.ts, c.records, result, e.c_abi);
        if (as != result) return e.pass(c, as, try values.load(c, as, c.homes.?[0].base));
        const spread = e.c_abi and try abi.spread(c.ts, c.records, result);
        if (spread or e.registers.len != 0 and try values.inMemory(c.ts, c.records, result)) {
            const size = (try values.layoutOf(c.ts, c.records, result)).size;
            const base = if (spread)
                try spill(c, result, try values.read(c, .{ .copy = .of(.ret) }))
            else
                c.homes.?[0].base;
            if (e.indirect) |ptr| {
                try arrays.copyBytes(c, ptr, base, size);
                return c.b.ret(if (c.b.ret_type == .void) null else ptr);
            }
            const slot = e.result orelse
                return c.b.ret(try floats.bits(c.b, try aggregate.load(c.b, e.registers, 0, size, base), c.b.ret_type));
            for (0..e.registers.len) |i| {
                try c.b.store64(slot, try aggregate.load(c.b, e.registers, @intCast(i), size, base), @intCast(8 * i));
            }
            return c.b.ret(slot);
        }
        if (e.c_abi and records_api.nominal(c.ts, result)) {
            const rec = try records_api.lookup(c.records, result);
            if (rec.fields.len == 1 and rec.compact()) return c.b.ret(try c.read(0));
            if (rec.number() != null) return c.b.ret(try rec.combine(c, .{ .lo = try c.read(0), .hi = ssa.NONE }));
            if (rec.compact() and e.result == null) {
                return c.b.ret(try floats.bits(
                    c.b,
                    try rec.combine(c, .{ .lo = try c.read(0), .hi = try c.read(1) }),
                    c.b.ret_type,
                ));
            }
        }
        if (e.indirect) |ptr| {
            if (ptr != c.homes.?[0].base) try values.store(c, result, ptr, 0, .{ .memory = c.homes.?[0].base });
            return c.b.ret(if (c.b.ret_type == .void) null else ptr);
        }
        if (e.result) |ptr| {
            try c.b.store64(ptr, try c.read(0), 0);
            try c.b.store64(ptr, try c.read(1), 8);
            return c.b.ret(ptr);
        }
        if (c.b.ret_type == .void) return c.b.ret(null);
        try e.word(c, result, try c.read(0));
    }

    fn pass(e: Entry, c: *Context, as: ty.Ty, value: values.Value) !void {
        switch (value) {
            .word => |v| try e.word(c, as, v),
            .pair => |p| {
                try c.b.store64(e.result.?, p.lo, 0);
                try c.b.store64(e.result.?, p.hi, 8);
                try c.b.ret(e.result.?);
            },
            .none, .memory => return error.InvalidCarrier,
        }
    }

    fn word(e: Entry, c: *Context, t: ty.Ty, whole: V) !void {
        var v = whole;
        if (floats.kind(t) != null) {
            v = try floats.bits(c.b, v, c.b.ret_type);
        } else if (e.c_abi and !places.pointer(c.ts, t)) {
            v = try floats.bits(c.b, try (try Integer.of(c.ts, t)).extend(c.b, v), c.b.ret_type);
        }
        try c.b.ret(v);
    }
};

/// Its bytes, in memory of their own.
fn spill(c: *Context, t: ty.Ty, value: values.Value) !V {
    const temp = try values.reserve(c, try values.layoutOf(c.ts, c.records, t));
    try values.store(c, t, temp, 0, value);
    return temp;
}

/// Puts one register or stack slot of a C value into its local.
fn receive(c: *Context, dest: places.Slot, v: V) !void {
    if (records_api.nominal(c.ts, dest.t)) {
        return (try records_api.lookup(c.records, dest.t)).split(c, dest, try floats.bits(c.b, v, .u64));
    }
    if (floats.kind(dest.t)) |f| return c.write(dest.id, try floats.bits(c.b, v, f));
    // The upper bits of a narrow argument are the caller's garbage.
    const word = try floats.bits(c.b, v, .u64);
    try c.write(
        dest.id,
        if (places.pointer(c.ts, dest.t)) word else try (try Integer.of(c.ts, dest.t)).narrow(c.b, word),
    );
}

fn receivePair(c: *Context, dest: places.Slot, base: V, offset: u32) !void {
    try c.write(dest.id, try c.b.load64(base, offset));
    try c.write(dest.id + 1, try c.b.load64(base, offset + 8));
}

fn cParameter(c: *Context, dest: places.Slot, passed: abi.Passed, args: []const V, area: V) !void {
    if (try abi.empty(c.ts, c.records, dest.t)) return;
    const info = try values.layoutOf(c.ts, c.records, dest.t);
    if (try abi.spread(c.ts, c.records, dest.t)) {
        const temp = try values.reserve(c, info);
        try land(c, temp, info.size, passed, args, area);
        return values.put(c, dest, try values.load(c, dest.t, temp));
    }
    if (try values.inMemory(c.ts, c.records, dest.t)) {
        return land(c, c.homes.?[dest.id].base, info.size, passed, args, area);
    }
    switch (passed) {
        .registers => |r| {
            const regs = args[@intFromBool(r.pad)..][0..r.len];
            if (r.len == 1) return receive(c, dest, regs[0]);
            for (regs, 0..) |v, k| try c.write(@intCast(dest.id + k), try floats.bits(c.b, v, .u64));
        },
        .stack => |s| {
            if (s.size <= 8) return receive(c, dest, try s.load(c.b, area));
            return receivePair(c, dest, area, s.offset);
        },
        .pointer => |slot| return receivePair(c, dest, if (slot) |s| try s.load(c.b, area) else args[0], 0),
    }
}

/// Writes the bytes of a C value to `base`.
fn land(c: *Context, base: V, size: u64, passed: abi.Passed, args: []const V, area: V) !void {
    switch (passed) {
        .registers => |r| for (args[@intFromBool(r.pad)..][0..r.len], 0..) |v, k|
            try aggregate.store(c.b, r, @intCast(k), size, base, v),
        .stack => |s| try arrays.copyBytes(c, base, try c.b.add(area, try c.b.constU64(s.offset)), size),
        .pointer => |slot| try arrays.copyBytes(c, base, if (slot) |s| try s.load(c.b, area) else args[0], size),
    }
}

/// Physical word `i` of a Rust call, read by the function that receives it.
fn wordAt(b: *Builder, plan: *const Plan, args: []const V, i: u32) !V {
    return if (plan.offset(i)) |off| b.load64(args[limit - 1], off) else args[i];
}

/// What a function pointer to an `Instance.location` function calls: the same words, and `site` as the last one.
pub fn shim(a: std.mem.Allocator, ts: ty.Types, instance: Instance, site: constants.Site, opts: Options) !ssa.Function {
    if (!instance.location()) return error.InvalidSignature;
    const sig = instance.signature.get(ts);
    if (sig.abi != .empty or sig.flags.variadic) return error.GapLocationAbi;
    const types = ts.items(sig.tys);
    const result = types[types.len - 1].term();
    var from = try Plan.init(ts, result, null, opts);
    for (types[0 .. types.len - 1]) |t| try from.add(ts, t.term());
    var to = from;
    try to.addLocation();
    const outer = from.signature();
    var b = try Builder.define(a, "", outer);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    var args: [limit]V = undefined;
    const pair = from.output.isPair();
    if (pair) args[0] = try b.stackAlloc(16, 16);
    for (@intFromBool(pair)..@min(from.count, limit)) |i| args[i] = try b.param(@intCast(i - @intFromBool(pair)));
    var out: Out = .{ .plan = &to };
    if (to.count > limit) out.args[limit - 1] = try b.stackAlloc((to.count - (limit - 1)) * 8, 8);
    for (0..from.count) |i| try out.push(&b, try wordAt(&b, &from, &args, @intCast(i)));
    try out.push(&b, try constants.located(opts.pool, &b, site));
    const v = try b.invoke(.{ .direct = instance.id }, to.signature(), out.args[0..@min(to.count, limit)]);
    if (result == ty.Ty.never) {
        try b.trap();
    } else {
        try b.ret(if (outer.result == .void) null else if (pair) args[0] else v);
    }
    return b.finish();
}

/// Writes the words of a `carrier` over the wrapper's bytes.
fn hold(c: *Context, dest: places.Slot, as: ty.Ty, parts: [2]V, n: u2) !void {
    const kind: ssa.IrType = floats.kind(as) orelse .u64;
    try values.store(
        c,
        as,
        try dest.address(c),
        0,
        if (n == 2)
            .{ .pair = .{ .lo = parts[0], .hi = parts[1] } }
        else
            .{ .word = try floats.bits(c.b, parts[0], kind) },
    );
}

fn reference(c: *Context, t: ty.Ty, input: u5, frozen: bool) ssa.Borrow {
    const ref = c.ts.get(t).ref;
    const elem: ty.Ty = switch (c.ts.get(ref.ty)) {
        .array => |array| array.elem,
        .slice => |slice| slice.elem,
        .prim => |p| if (p == .str) .prim(.u8) else ref.ty,
        else => ref.ty,
    };
    var proof = ssa.Borrow{ .input = input, .alignment = 1 };
    const info = if (c.ts.tag(elem) == .prim)
        @import("../layout/mod.zig").known(c.ts.get(elem).prim, c.ts.word())
    else blk: {
        const table = c.records orelse return proof;
        const record = table.get(elem) orelse return proof;
        if (record.refused != null) return proof;
        break :blk record.info;
    };
    proof.alignment = @intCast(@min(info.alignment, 64));
    proof.frozen = ref.mutability == .not and (frozen or c.ts.tag(elem) == .prim);
    // Nothing says so of a length on the stack.
    if (elem != ref.ty and c.ts.tag(ref.ty) != .array and info.size != 0 and info.size <= 255) {
        proof.counted = true;
        proof.bytes = @intCast(info.size);
    }
    // A slice may be empty. Only a statically covered prefix is stable.
    if (elem == ref.ty and info.metadata == .none) proof.bytes = @intCast(@min(info.size, 255));
    if (c.ts.tag(ref.ty) == .array) {
        const n = arrays.length(c.ts, c.ts.get(ref.ty).array.len) catch return proof;
        proof.bytes = @intCast(@min(n *| info.size, 255));
    }
    return proof;
}

/// Rust validity requires a non-null, aligned data word. A raw pointer or slice length never receives this certificate.
/// `t` is the reference that argument `i` is, or that is all of it.
fn promise(c: *Context, v: V, t: ty.Ty, i: usize, input: u5, opts: Options) void {
    const frozen = i <= ssa.MAX_PARAMS and opts.frozen_inputs & (@as(u32, 1) << @intCast(i - 1)) != 0;
    var proof = reference(c, t, input, frozen);
    // The function carries this in its mask, which `Function.borrow` reads.
    proof.exclusive = opts.alone(i);
    c.b.insts.items(.rhs)[v] = @bitCast(proof);
}

/// The caller gives a new place for a result in memory, so it is made there, and an argument in memory comes in a place
/// that is the callee's own from now on. See `handover.zig`. C promises neither.
fn takePlaces(c: *Context, plan: *const Plan, args: []const V) !void {
    const first: u32 = @intFromBool(plan.output.isPair());
    if (plan.indirect) {
        try places.given(c, 0, args[0]);
        alone(c, args[0], first, try values.layoutOf(c.ts, c.records, c.body.locals[0].ty), true);
    }
    var index: u32 = @intFromBool(plan.hidden());
    for (c.body.locals[1..][0..plan.fixed], 1..) |local, i| {
        const as = try abi.carrier(c.ts, c.records, local.ty, false);
        defer index += words(c.ts, as, false, c.records) catch unreachable;
        if (as != local.ty or !try values.inMemory(c.ts, c.records, as)) continue;
        const at = try wordAt(c.b, plan, args, index);
        if (plan.offset(index) == null) alone(c, at, index - first, try values.layoutOf(c.ts, c.records, as), false);
        try places.given(c, i, at);
    }
}

/// Nobody but this function uses the bytes behind an input while it runs.
fn alone(c: *Context, v: V, input: u32, info: @import("../layout/mod.zig").Extent, made: bool) void {
    if (input >= ssa.MAX_PARAMS) return;
    c.b.insts.items(.rhs)[v] = @bitCast(ssa.Borrow{
        .input = @intCast(input),
        .exclusive = true,
        .made = made,
        .alignment = @intCast(@min(info.alignment, 64)),
        .bytes = @intCast(@min(info.size, 255)),
    });
}

pub fn parameters(c: *Context, plan: *const Plan, opts: Options) !Entry {
    var args: [limit]V = undefined;
    const first: u32 = @intFromBool(plan.output.isPair());
    if (first == 1) args[0] = try c.b.stackAlloc(plan.slot(), 16);
    for (first..@min(plan.count, limit)) |i| args[i] = try c.b.param(@intCast(i - first));
    if (opts.slots.len != 0) {
        if (plan.hidden() or plan.count == 0 or plan.fixed == 0) return error.InvalidBody;
        try places.bindSlots(c, args[0], opts.slots);
    }
    if (plan.c == null) try takePlaces(c, plan, &args);
    try places.reserve(c, c.b.allocator, opts.drops);
    const area = if (plan.bytes() != 0) try c.b.argumentArea(.incoming, plan.bytes(), plan.convention) else ssa.NONE;
    var cursor = if (plan.c) |p| p.start else null;
    var index: u32 = @intFromBool(plan.hidden());
    for (c.body.locals[1..][0..plan.fixed], 1..) |local, i| {
        const dest: places.Slot = .{ .id = @intCast(i * lower.stride), .t = local.ty };
        const as = try abi.carrier(c.ts, c.records, local.ty, cursor != null);
        if (as != local.ty) {
            const n = try words(c.ts, as, false, c.records);
            var parts: [2]V = @splat(ssa.NONE);
            if (cursor) |*cur| {
                const passed = try cur.next(c.ts, c.records, as);
                defer index += passed.count();
                parts[0] = switch (passed) {
                    .registers => args[index],
                    .stack => |s| try s.load(c.b, area),
                    .pointer => return error.InvalidCarrier,
                };
            } else {
                // A union or an enum around a reference comes as the same word and may hold none.
                if (plan.offset(index) == null and opts.alone(i)) {
                    promise(c, args[index], as, i, @intCast(index - first), opts);
                }
                for (parts[0..n]) |*part| {
                    part.* = try wordAt(c.b, plan, &args, index);
                    index += 1;
                }
            }
            try hold(c, dest, as, parts, n);
            continue;
        }
        if (cursor) |*cur| {
            const passed = try cur.next(c.ts, c.records, local.ty);
            defer index += passed.count();
            try cParameter(c, dest, passed, args[index..], area);
            continue;
        }
        const n = try words(c.ts, local.ty, false, c.records);
        // See `takePlaces`.
        if (try values.inMemory(c.ts, c.records, local.ty)) {
            index += n;
            continue;
        }
        for (0..n) |j| {
            defer index += 1;
            var v = try wordAt(c.b, plan, &args, index);
            if (j == 0 and plan.offset(index) == null) {
                const t = if (opts.alone(i)) try abi.unwrapped(c.ts, c.records, local.ty) else local.ty;
                if (c.ts.tag(t) == .ref) promise(c, v, t, i, @intCast(index - first), opts);
            }
            if (!records_api.nominal(c.ts, local.ty) or n != 1) {
                if (floats.kind(local.ty)) |ft| {
                    v = try floats.bits(c.b, v, ft);
                } else if (n == 1 and !places.pointer(c.ts, local.ty)) {
                    v = try (try Integer.of(c.ts, local.ty)).narrow(c.b, try floats.bits(c.b, v, .u64));
                }
            }
            try c.write(@intCast(dest.id + j), v);
        }
    }
    return .{
        .location = if (plan.location) try wordAt(c.b, plan, &args, index) else ssa.NONE,
        .indirect = if (plan.indirect) args[0] else null,
        .c_abi = plan.c != null,
        .registers = plan.registers,
        .result = if (plan.result == 2) args[0] else null,
    };
}

const Out = struct {
    args: [limit]V = undefined,
    index: u32 = 0,
    plan: *const Plan,
    area: V = ssa.NONE,

    fn cArgument(o: *Out, c: *Context, cursor: *Cursor, item: ty.Ty, held: values.Value) !void {
        const b = c.b;
        const passed = try cursor.next(c.ts, c.records, item);
        defer o.index += passed.count();
        const args = o.args[o.index..];
        if (try abi.empty(c.ts, c.records, item)) return;
        const value: values.Value = if (try abi.spread(c.ts, c.records, item))
            .{ .memory = try spill(c, item, held) }
        else
            held;
        if (value == .memory) {
            const info = try values.layoutOf(c.ts, c.records, item);
            if (passed == .stack) {
                return arrays.copyBytes(
                    c,
                    try b.add(o.area, try b.constU64(passed.stack.offset)),
                    value.memory,
                    info.size,
                );
            }
            if (passed == .registers) {
                const r = passed.registers;
                if (r.pad) args[0] = try b.constU64(0);
                for (args[@intFromBool(r.pad)..][0..r.len], r.types[0..r.len], 0..) |*arg, kind, k| {
                    arg.* = try floats.bits(b, try aggregate.load(b, r, @intCast(k), info.size, value.memory), kind);
                }
                return;
            }
            const temp = try values.reserve(c, info);
            try arrays.copyBytes(c, temp, value.memory, info.size);
            return o.address(b, passed.pointer, temp);
        }
        const adt = records_api.nominal(c.ts, item);
        const pair: Pair = switch (value) {
            .pair => |p| p,
            .word => |v| .{ .lo = v, .hi = ssa.NONE },
            .none, .memory => unreachable,
        };
        switch (passed) {
            .registers => |r| {
                if (r.pad) args[0] = try b.constU64(0);
                const regs = args[@intFromBool(r.pad)..][0..r.len];
                if (r.len == 2) {
                    regs[0] = try floats.bits(b, pair.lo, r.types[0]);
                    regs[1] = try floats.bits(b, pair.hi, r.types[1]);
                    return;
                }
                const word = if (adt)
                    try (try records_api.lookup(c.records, item)).combine(c, pair)
                else if (floats.kind(item) != null or places.pointer(c.ts, item))
                    pair.lo
                else
                    try (try Integer.of(c.ts, item)).extend(b, pair.lo);
                regs[0] = try floats.bits(b, word, r.types[0]);
            },
            .stack => |s| {
                if (s.size > 8) {
                    try b.store64(o.area, pair.lo, s.offset);
                    return b.store64(o.area, pair.hi, s.offset + 8);
                }
                const word = if (adt)
                    try (try records_api.lookup(c.records, item)).combine(c, pair)
                else
                    try floats.bits(b, pair.lo, .u64);
                try s.store(b, o.area, word);
            },
            .pointer => |slot| {
                const temp = try b.stackAlloc(16, 16);
                try b.store64(temp, pair.lo, 0);
                try b.store64(temp, pair.hi, 8);
                try o.address(b, slot, temp);
            },
        }
    }

    fn address(o: *Out, b: *Builder, slot: anytype, ptr: V) !void {
        if (slot) |s| return s.store(b, o.area, ptr);
        o.args[o.index] = try b.reinterpret(ptr, .u64);
    }

    fn push(o: *Out, b: *Builder, v: V) !void {
        defer o.index += 1;
        if (o.plan.offset(o.index)) |off| {
            try b.store64(o.args[limit - 1], v, off);
        } else {
            o.args[o.index] = try register(b, v);
        }
    }
};

/// A value in a whole register. A comparison is one bit, also after a cast to an integer.
pub fn register(b: *Builder, v: V) !V {
    const t = b.insts.items(.ty)[v];
    return if (t == .i1) b.bitAnd(v, try b.constU64(1)) else if (t.isFloat()) floats.bits(b, v, .u64) else v;
}

// A function item carries its instance in its type, including when flow
// materializes it into a temporary before applying the coercion.
pub fn checkItem(op: g.Operand) !void {
    if (op == .constant and op.constant.value != .zero_sized) return error.GapFunctionItem;
}

/// Whether this block passes on or reads the location of its own terminator, so `Pool.locate` must know it.
/// A body that is `Instance.location` itself passes on the one it was given.
pub fn needsLocation(ts: ty.Types, body: *const g.Body, opts: Options, block: g.Block) !bool {
    if (opts.location) return false;
    const item = switch (body.blocks[@backingInt(block)].terminator) {
        .call => |call| try g.operandType(ts, body.locals, body.projections, call.callee),
        .assert => (opts.assertions orelse return false).get(block) orelse return false,
        else => return false,
    };
    if (ts.tag(item) != .fn_def) return false;
    if (opts.intrinsics) |table| if (table.native(item)) |op| return op == .simple and op.simple == .caller_location;
    if (opts.vtables) |reg| if (reg.methods.get(item)) |method| return method.location;
    return if (opts.instances) |table| if (table.get(item)) |instance| instance.location() else false else false;
}

pub fn emit(c: *Context, call: @FieldType(g.Terminator, "call"), opts: Options) !void {
    const target = if (call.target) |t| try c.blockId(t) else null;
    const dest = try c.slot(call.dest);
    const t = try c.operandType(call.callee);
    const operands = try lower.range(g.Operand, c.body.operands, call.args);
    if (opts.intrinsics) |table| {
        if (table.native(t)) |op| {
            if (c.ts.tag(t) != .fn_def) return error.GapCallee;
            try checkItem(call.callee);
            try intrinsics.emit(c, op, dest, operands);
            return if (target) |to| c.b.jump(to) else c.b.trap();
        }
    }
    const method = try virtual.method(c.vtables, t);
    var callee: ssa.Callee = undefined;
    var location = false;
    const sig = switch (c.ts.get(t)) {
        .fn_def => blk: {
            try checkItem(call.callee);
            if (method) |m| {
                callee = .{ .indirect = try virtual.target(c, t, m, operands) };
                location = m.location;
                break :blk m.signature.get(c.ts);
            }
            const instances = opts.instances orelse return error.GapInstance;
            const instance = instances.get(t) orelse return error.GapInstance;
            callee = try instance.callee(c.b);
            location = instance.location();
            break :blk instance.signature.get(c.ts);
        },
        .fn_ptr => blk: {
            callee = .{ .indirect = try c.operand(call.callee) };
            break :blk c.ts.get(try @import("../types/fold.zig").called(c.ts, t)).sig;
        },
        else => return error.GapCallee,
    };
    if (sig.flags.variadic and sig.abi == .empty) return error.GapVariadicAbi;
    const foreign = try opts.follows(sig.abi);
    const is_c = foreign != null;
    const types = c.ts.items(sig.tys);

    if (types.len == 0) return error.InvalidSignature;
    const fixed = types.len - 1;
    if (fixed > operands.len or (!sig.flags.variadic and fixed != operands.len)) return error.CallArity;
    const result = types[fixed];
    if (result.sort != .ty or !try interchangeable(c.ts, result.term(), dest.t)) return error.CallResultType;
    var plan = try Plan.init(c.ts, dest.t, foreign, opts);
    for (operands, 0..) |op, i| {
        const actual = try c.operandType(op);
        if (i < fixed) {
            const owned = i == 0 and method != null and method.?.owned;
            if (types[i].sort != .ty or
                !try interchangeable(
                    c.ts,
                    if (owned) try places.pointee(c.ts, types[i].term()) else types[i].term(),
                    actual,
                ))
            {
                return error.CallArgumentType;
            }
        } else {
            if (i == fixed) plan.c.?.cursor.variadic();
            if (c.ts.tag(actual) == .prim) switch (c.ts.get(actual).prim) {
                .i8, .i16, .u8, .u16, .bool, .f16, .f32 => return error.UnpromotedVariadicArgument,
                .i128, .u128, .f128 => return error.GapWideVararg,
                else => {},
            } else if (!places.pointer(c.ts, actual) and !records_api.nominal(c.ts, actual)) {
                return error.GapAggregateVararg;
            }
        }
        try plan.add(c.ts, if (method != null and i == 0) ty.Ty.prim(.u64) else actual);
    }
    if (location) try plan.addLocation();
    const b = c.b;
    var out: Out = .{ .plan = &plan };
    if (plan.bytes() != 0) out.area = try b.argumentArea(.outgoing, plan.bytes(), plan.convention);
    if (plan.count > limit) out.args[limit - 1] = try b.stackAlloc((plan.count - (limit - 1)) * 8, 8);
    const spread = is_c and dest.t != ty.Ty.never and try abi.spread(c.ts, c.records, dest.t);
    const landing = if (spread or plan.indirect and !c.makesInPlace())
        try values.reserve(c, try values.layoutOf(c.ts, c.records, dest.t))
    else
        null;
    // Before the call, which can change what leads to the destination.
    const in_words = !spread and plan.registers.len != 0 and try values.inMemory(c.ts, c.records, dest.t);
    const place = if (in_words or plan.indirect and !spread) try dest.address(c) else ssa.NONE;
    if (plan.indirect) try out.push(b, try floats.bits(b, landing orelse place, plan.params[0]));
    const pair_slot = if (plan.output.isPair() or plan.indirect_pair) try b.stackAlloc(plan.slot(), 16) else ssa.NONE;
    if (pair_slot != ssa.NONE) try out.push(b, try floats.bits(b, pair_slot, plan.params[0]));
    var cursor = if (plan.c) |p| p.start else null;
    const bounds = for (opts.returns) |r| {
        if (r.callee == t and method == null and !is_c) break r.bounds;
    } else &.{};
    var held: [8]values.Value = @splat(.none);
    for (operands, 0..) |op, i| {
        if (i == fixed) cursor.?.variadic();
        const whole = if (i < fixed) types[i].term() else try c.operandType(op);
        const item = try abi.carrier(c.ts, c.records, whole, is_c);
        if (method != null and i == 0) {
            try out.push(b, (try virtual.receiver(c, method.?, op)).lo);
        } else if (is_c) {
            try out.cArgument(c, &cursor.?, item, try carried(c, op, whole, item));
        } else switch (value: {
            var value = try carried(c, op, whole, item);
            if (value == .memory and !c.givesAway(call.args.start + i)) {
                value = .{ .memory = try spill(c, item, value) };
            }
            if (i < held.len) held[i] = value;
            break :value value;
        }) {
            .none => {},
            .word => |v| try out.push(b, v),
            .memory => |v| try out.push(b, try floats.bits(b, v, .u64)),
            .pair => |p| {
                try out.push(b, p.lo);
                try out.push(b, p.hi);
            },
        }
    }
    if (location) try out.push(b, try c.callerLocation());
    var signature = plan.signature();
    signature.variadic = sig.flags.variadic;
    const v = try b.invoke(callee, signature, out.args[0..@min(plan.count, limit)]);
    try @import("unwind.zig").leave(c, call.unwind);
    const as = try abi.carrier(c.ts, c.records, dest.t, is_c);
    if (as != dest.t) {
        const parts: [2]V = if (pair_slot != ssa.NONE)
            .{ try b.load64(pair_slot, 0), try b.load64(pair_slot, 8) }
        else
            .{ v, ssa.NONE };
        try hold(c, dest, as, parts, plan.result);
    } else if (landing != null or in_words) {
        const size = (try values.layoutOf(c.ts, c.records, dest.t)).size;
        const base = landing orelse place;
        for (0..plan.registers.len) |i| {
            try aggregate.store(
                b,
                plan.registers,
                @intCast(i),
                size,
                base,
                if (pair_slot != ssa.NONE) try b.load64(pair_slot, @intCast(8 * i)) else v,
            );
        }
        if (landing) |from| {
            if (place != ssa.NONE) {
                try values.store(c, dest.t, place, 0, .{ .memory = from });
            } else {
                try values.put(c, dest, try values.load(c, dest.t, from));
            }
        }
    } else if (pair_slot != ssa.NONE) {
        const pair = Pair{ .lo = try b.load64(pair_slot, 0), .hi = try b.load64(pair_slot, 8) };
        try values.put(c, dest, .{ .pair = pair });
    } else if (is_c and !plan.indirect and plan.result != 0 and records_api.nominal(c.ts, dest.t)) {
        try (try records_api.lookup(c.records, dest.t)).split(c, dest, try floats.bits(b, v, .u64));
    } else if (plan.result == 1 and !plan.indirect and records_api.nominal(c.ts, dest.t)) {
        try values.put(c, dest, .{ .word = v });
    } else if (plan.result == 1 and !plan.indirect) {
        const bits = if (floats.kind(dest.t)) |ft|
            try floats.bits(b, v, ft)
        else if (is_c and !places.pointer(c.ts, dest.t))
            try (try Integer.of(c.ts, dest.t)).narrow(b, try floats.bits(b, v, .u64))
        else
            v;
        try dest.put(c, bits);
        if (target != null) for (bounds) |bound| try know(c, dest.t, bits, bound, types[0..fixed], &held);
    }
    if (target) |to| try b.jump(to) else try b.trap();
}

/// `become`: the call ends the function, and its caller gets what the callee gives. The two signatures are the same
/// down to their registers, and nothing that the call takes lies in this frame, so the backend turns the call and
/// the `ret` after it into a jump that reuses the frame.
pub fn tail(c: *Context, call: @FieldType(g.Terminator, "tail_call"), own: *const Plan, opts: Options) !void {
    const t = try c.operandType(call.callee);
    const operands = try lower.range(g.Operand, c.body.operands, call.args);
    if (opts.intrinsics) |table| if (table.native(t) != null) return error.GapTailCallIntrinsic;
    if (try virtual.method(c.vtables, t) != null) return error.GapTailCallMethod;
    var callee: ssa.Callee = undefined;
    const sig = switch (c.ts.get(t)) {
        .fn_def => blk: {
            try checkItem(call.callee);
            const instances = opts.instances orelse return error.GapInstance;
            const instance = instances.get(t) orelse return error.GapInstance;
            if (instance.location()) return error.GapTailCallLocation;
            callee = try instance.callee(c.b);
            break :blk instance.signature.get(c.ts);
        },
        .fn_ptr => blk: {
            callee = .{ .indirect = try c.operand(call.callee) };
            break :blk c.ts.get(try @import("../types/fold.zig").called(c.ts, t)).sig;
        },
        else => return error.GapCallee,
    };
    // Monomorphization left Rust's own convention empty, as it is for the function itself.
    if (sig.abi != .empty or sig.flags.variadic) return error.GapTailCallAbi;
    const types = c.ts.items(sig.tys);
    if (types.len == 0) return error.InvalidSignature;
    const fixed = types.len - 1;
    const result = c.body.locals[0].ty;
    if (fixed != c.body.args or fixed != operands.len or types[fixed].sort != .ty or types[fixed].term() != result) {
        return error.GapTailCallSignature;
    }
    var plan = try Plan.init(c.ts, result, null, opts);
    for (operands, types[0..fixed], c.body.locals[1..][0..fixed]) |op, want, have| {
        if (want.sort != .ty or want.term() != have.ty) return error.GapTailCallSignature;
        if (!try interchangeable(c.ts, want.term(), try c.operandType(op))) return error.CallArgumentType;
        try plan.add(c.ts, want.term());
    }
    // A result in memory, an argument on the stack or a caller's location would lie in the frame that the jump frees.
    if (plan.indirect or
        plan.indirect_pair or
        plan.output.isPair() or
        plan.bytes() != 0 or
        plan.count > limit or
        own.location)
    {
        return error.GapTailCallFrame;
    }
    const mine = own.signature();
    const theirs = plan.signature();
    if (mine.result != theirs.result or
        mine.convention != theirs.convention or
        !std.mem.eql(ssa.IrType, mine.params, theirs.params))
    {
        return error.GapTailCallSignature;
    }
    const b = c.b;
    var out: Out = .{ .plan = &plan };
    for (operands, types[0..fixed]) |op, want| {
        const whole = want.term();
        switch (try carried(c, op, whole, try abi.carrier(c.ts, c.records, whole, false))) {
            .none => {},
            .word => |v| try out.push(b, v),
            // Its copy lies in this frame.
            .memory => return error.GapTailCallFrame,
            .pair => |p| {
                try out.push(b, p.lo);
                try out.push(b, p.hi);
            },
        }
    }
    const v = try b.invoke(callee, theirs, out.args[0..plan.count]);
    try b.tailRet(if (theirs.result == .void) null else v);
}

/// Tells the optimizer one thing that the callee's body proves of its result.
fn know(
    c: *Context,
    t: ty.Ty,
    result: V,
    bound: @import("../body/contracts.zig").Bound,
    types: []const ty.Arg,
    held: []const values.Value,
) !void {
    const int = Integer.of(c.ts, t) catch return;
    // Registers hold a signed number zero extended.
    if (int.signed or int.bits > 64) return;
    const b = c.b;
    const other = if (bound.input) |i| other: {
        if (i >= held.len or i >= types.len) return;
        if (bound.length) break :other if (held[i] == .pair) held[i].pair.hi else return;
        break :other if (types[i].term() == t and held[i] == .word) held[i].word else return;
    } else try b.constU64(std.math.cast(u64, bound.number) orelse return);
    const holds = switch (bound.op) {
        .eq => try b.cmp(.cmp_eq, result, other),
        .lt => try b.cmp(.cmp_ult, result, other),
        .le => try b.cmp(.cmp_ule, result, other),
        .gt => try b.cmp(.cmp_ult, other, result),
        .ge => try b.cmp(.cmp_ule, other, result),
        else => return,
    };
    const next = try b.createBlock();
    try b.branch(holds, next, try c.never());
    b.switchToBlock(next);
}

/// Whether a call passes the address of the value, not its bits.
pub fn inMemory(ts: ty.Types, t: ty.Ty, c: bool, opts: Options) !bool {
    const as = try abi.carrier(ts, opts.records, t, c);
    return try values.inMemory(ts, opts.records, as) or c and try abi.spread(ts, opts.records, as);
}

/// The operand as its `carrier` holds it.
pub fn carried(c: *Context, op: g.Operand, whole: ty.Ty, as: ty.Ty) !values.Value {
    const value = try values.read(c, op);
    return if (as == whole) value else values.load(c, as, value.memory);
}

/// Calls a library routine that takes and returns primitives.
pub fn routine(c: *Context, instance: Instance, args: []const values.Value) !values.Value {
    const b = c.b;
    const types = instance.signature.items(c.ts);
    if (types.len != args.len + 1 or instance.location()) return error.InvalidSignature;
    const result = types[args.len].term();
    var plan = try Plan.init(c.ts, result, c.target orelse return error.GapCTarget, .{
        .records = c.records,
        .target = c.target,
    });
    for (types[0..args.len]) |t| try plan.add(c.ts, t.term());
    var out: Out = .{ .plan = &plan };
    if (plan.bytes() != 0) out.area = try b.argumentArea(.outgoing, plan.bytes(), plan.convention);
    const slot = if (plan.output.isPair() or plan.indirect_pair) try b.stackAlloc(16, 16) else ssa.NONE;
    if (slot != ssa.NONE) try out.push(b, try floats.bits(b, slot, plan.params[0]));
    var cursor = plan.c.?.start;
    for (types[0..args.len], args) |t, arg| try out.cArgument(c, &cursor, t.term(), arg);
    const v = try b.invoke(try instance.callee(b), plan.signature(), out.args[0..plan.count]);
    if (slot != ssa.NONE) return .{ .pair = .{ .lo = try b.load64(slot, 0), .hi = try b.load64(slot, 8) } };
    if (floats.kind(result)) |f| return .{ .word = try floats.bits(b, v, f) };
    return .{ .word = try (try Integer.of(c.ts, result)).narrow(b, try floats.bits(b, v, .u64)) };
}
