//! 16-bit and 128-bit floats. The first travels as its bits in a word, the second as two words
//! like u128. The machine has few or no instructions for them, so routines of the library compute.
//! Copies and fills of a length that only the running program knows take the same way, see `transfer.zig`.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const lower = @import("lower.zig");
const floats = @import("floats.zig");
const limbs = @import("wide.zig");
const values = @import("values.zig");
const abi = @import("abi.zig");
const calls = @import("calls.zig");
const places = @import("places.zig");
const records = @import("records.zig");
const V = ssa.ValueId;
const T = ty.Ty;
const Value = values.Value;
const Row = ssa.convention.Convention;

/// Symbols that every Rust program links, from `compiler_builtins` or the system's own copy.
/// The conversions to integers saturate in both. Only the first gives 0 for a NaN.
pub const Routine = enum {
    __extendhfsf2,
    __truncsfhf2,
    __truncdfhf2,
    __trunctfhf2,
    __extendsftf2,
    __extenddftf2,
    __trunctfsf2,
    __trunctfdf2,
    __addtf3,
    __subtf3,
    __multf3,
    __divtf3,
    fmodf128,
    __eqtf2,
    __netf2,
    __lttf2,
    __letf2,
    __gttf2,
    __getf2,
    __floatditf,
    __floatunditf,
    __floattitf,
    __floatuntitf,
    __fixtfdi,
    __fixunstfdi,
    __fixtfti,
    __fixunstfti,
    memcpy,
    memmove,
    memset,

    pub const Signature = struct { args: []const ty.Prim, result: ty.Prim };

    /// A comparison returns an integer whose sign is the answer. The library may make it wider than `i32`.
    pub fn signature(r: Routine) Signature {
        return switch (r) {
            .__extendhfsf2 => .{ .args = &.{.f16}, .result = .f32 },
            .__truncsfhf2 => .{ .args = &.{.f32}, .result = .f16 },
            .__truncdfhf2 => .{ .args = &.{.f64}, .result = .f16 },
            .__trunctfhf2 => .{ .args = &.{.f128}, .result = .f16 },
            .__extendsftf2 => .{ .args = &.{.f32}, .result = .f128 },
            .__extenddftf2 => .{ .args = &.{.f64}, .result = .f128 },
            .__trunctfsf2 => .{ .args = &.{.f128}, .result = .f32 },
            .__trunctfdf2 => .{ .args = &.{.f128}, .result = .f64 },
            .__addtf3, .__subtf3, .__multf3, .__divtf3, .fmodf128 => .{ .args = &.{ .f128, .f128 }, .result = .f128 },
            .__eqtf2, .__netf2, .__lttf2, .__letf2, .__gttf2, .__getf2 => .{
                .args = &.{ .f128, .f128 },
                .result = .i32,
            },
            .__floatditf => .{ .args = &.{.i64}, .result = .f128 },
            .__floatunditf => .{ .args = &.{.u64}, .result = .f128 },
            .__floattitf => .{ .args = &.{.i128}, .result = .f128 },
            .__floatuntitf => .{ .args = &.{.u128}, .result = .f128 },
            .__fixtfdi => .{ .args = &.{.f128}, .result = .i64 },
            .__fixunstfdi => .{ .args = &.{.f128}, .result = .u64 },
            .__fixtfti => .{ .args = &.{.f128}, .result = .i128 },
            .__fixunstfti => .{ .args = &.{.f128}, .result = .u128 },
            // Pointers travel as words. Each returns its first argument.
            .memcpy, .memmove => .{ .args = &.{ .usize, .usize, .usize }, .result = .usize },
            .memset => .{ .args = &.{ .usize, .i32, .usize }, .result = .usize },
        };
    }

    pub fn @"type"(r: Routine, ts: ty.Types, c_abi: @import("../ids.zig").Symbol) !ty.FnShape {
        const s = r.signature();
        var tys: [4]ty.Arg = undefined;
        for (s.args, tys[0..s.args.len]) |arg, *slot| slot.* = .of(.ty, .prim(arg));
        tys[s.args.len] = .of(.ty, .prim(s.result));
        return .of(ts, .{ .tys = try ts.list(tys[0 .. s.args.len + 1]), .abi = c_abi, .flags = .{} });
    }

    pub fn compares(r: Routine) bool {
        return switch (r) {
            .__eqtf2, .__netf2, .__lttf2, .__letf2, .__gttf2, .__getf2 => true,
            else => false,
        };
    }
};
pub const Set = std.EnumSet(Routine);
pub const Routines = std.EnumMap(Routine, abi.Instance);

const Format = enum {
    half,
    single,
    double,
    quad,

    fn of(t: T) ?Format {
        if (t == T.prim(.f16)) return .half;
        if (t == T.prim(.f32)) return .single;
        if (t == T.prim(.f64)) return .double;
        if (t == T.prim(.f128)) return .quad;
        return null;
    }

    fn soft(f: Format) bool {
        return f == .half or f == .quad;
    }
};

pub fn within(ts: ty.Types, table: ?*const records.Table, t: T) bool {
    if (Format.of(t)) |f| return f.soft();
    switch (ts.tag(t)) {
        .array => return within(ts, table, ts.get(t).array.elem),
        .tuple => {
            for (ts.items(ts.get(t).tuple.elems)) |elem| if (within(ts, table, elem.term())) return true;
        },
        .adt, .closure, .coroutine, .coroutine_closure => {
            const rec = records.lookup(table, t) catch return false;
            for (rec.fields) |field| if (within(ts, table, field)) return true;
        },
        else => {},
    }
    return false;
}

/// How a value changes format, one step after another. A null routine is an instruction.
const Hop = struct { to: Format, routine: ?Routine = null };

fn path(row: *const Row, from: Format, to: Format, buf: *[2]Hop) []const Hop {
    const machine = row.half == .instruction;
    if (from == to) return buf[0..0];
    if (from == .half) {
        // Every half is a single, so the way through it is exact.
        buf[0] = .{ .to = .single, .routine = if (machine) null else .__extendhfsf2 };
        if (to == .single) return buf[0..1];
        buf[1] = .{ .to = to, .routine = if (to == .quad) .__extendsftf2 else null };
        return buf[0..2];
    }
    buf[0] = .{ .to = to, .routine = switch (to) {
        .half => switch (from) {
            .single => if (machine) null else .__truncsfhf2,
            .double => if (machine) null else .__truncdfhf2,
            .quad, .half => .__trunctfhf2,
        },
        .single => if (from == .quad) .__trunctfsf2 else null,
        .double => if (from == .quad) .__trunctfdf2 else null,
        .quad => if (from == .double) .__extenddftf2 else .__extendsftf2,
    } };
    return buf[0..1];
}

fn arithmetic(op: g.BinaryOp) !Routine {
    return switch (op) {
        .add => .__addtf3,
        .sub => .__subtf3,
        .mul => .__multf3,
        .div => .__divtf3,
        .rem => .fmodf128,
        .eq => .__eqtf2,
        .ne => .__netf2,
        .lt => .__lttf2,
        .le => .__letf2,
        .gt => .__gttf2,
        .ge => .__getf2,
        .cmp => error.GapThreeWayComparison,
        .bit_xor, .bit_or, .bit_and, .shl, .shr, .offset => error.InvalidFloatOperation,
    };
}

fn fromInteger(wide: bool, signed: bool) Routine {
    if (wide) return if (signed) .__floattitf else .__floatuntitf;
    return if (signed) .__floatditf else .__floatunditf;
}

fn toInteger(wide: bool, signed: bool) Routine {
    if (wide) return if (signed) .__fixtfti else .__fixunstfti;
    return if (signed) .__fixtfdi else .__fixunstfdi;
}

const Shape = struct { wide: bool, int: lower.Integer };

fn integer(ts: ty.Types, t: T) !Shape {
    if (t == T.bool or t == T.prim(.char)) return error.InvalidCastTarget;
    return .{ .wide = lower.wideInteger(ts, t), .int = try .any(ts, t) };
}

/// Every routine that `assign` calls for a binary operation or cast of `source`.
/// A function is instantiated before it is lowered.
pub fn needs(ts: ty.Types, row: *const Row, source: T, r: g.Rvalue, set: *Set) !void {
    const from = Format.of(source);
    var ends: [2][2]Format = undefined;
    var n: usize = 0;
    switch (r) {
        .binary => |x| {
            if (from == .quad) return set.insert(try arithmetic(x.op));
            if (from != .half) return;
            ends = .{ .{ .half, .single }, .{ .single, .half } };
            n = if ((try arithmetic(x.op)).compares()) 1 else 2;
        },
        .cast => |x| switch (x.kind) {
            .float_to_float => {
                ends[0] = .{
                    from orelse return error.InvalidFloatType,
                    Format.of(x.ty) orelse return error.InvalidFloatType,
                };
                n = 1;
            },
            .int_to_float => {
                const to = Format.of(x.ty);
                if (to == .quad) {
                    const shape = try integer(ts, source);
                    return set.insert(fromInteger(shape.wide, shape.int.signed));
                }
                if (to != .half) return;
                ends[0] = .{ .single, .half };
                n = 1;
            },
            .float_to_int => {
                if (from == .quad) {
                    const shape = try integer(ts, x.ty);
                    return set.insert(toInteger(shape.wide, shape.int.signed));
                }
                if (from != .half) return;
                ends[0] = .{ .half, .single };
                n = 1;
            },
            else => return,
        },
        else => return,
    }
    for (ends[0..n]) |end| step(row, end[0], end[1], set);
}

fn call(c: *lower.Context, routine: Routine, args: []const Value) !Value {
    const table = c.routines orelse return error.GapFloatRoutine;
    return calls.routine(c, table.get(routine) orelse return error.GapFloatRoutine, args);
}

fn convert(c: *lower.Context, value: Value, from: Format, to: Format) !Value {
    const row = ssa.convention.of(c.target orelse return error.GapCTarget);
    var buf: [2]Hop = undefined;
    var v = value;
    var at = from;
    for (path(row, from, to, &buf)) |hop| {
        v = if (hop.routine) |r| try call(c, r, &.{v}) else .{ .word = try resize(c.b, v.word, at, hop.to) };
        at = hop.to;
    }
    return v;
}

/// The bits of the square root of the half `v`, from the root of a single: `rooted` names what it calls.
pub fn root(c: *lower.Context, v: V) !V {
    const single = (try convert(c, .{ .word = v }, .half, .single)).word;
    return (try convert(c, .{ .word = try c.b.fsqrt(single) }, .single, .half)).word;
}

pub fn rooted(row: *const Row, set: *Set) void {
    step(row, .half, .single, set);
    step(row, .single, .half, set);
}

fn step(row: *const Row, from: Format, to: Format, set: *Set) void {
    var buf: [2]Hop = undefined;
    for (path(row, from, to, &buf)) |hop| if (hop.routine) |routine| set.insert(routine);
}

fn resize(b: *ssa.SsaBuilder, v: V, from: Format, to: Format) !V {
    if (to == .half) return floats.bits(b, try b.resizeHalf(v, .u16), .u64);
    const ssa_type: ssa.IrType = if (to == .single) .f32 else .f64;
    return if (from == .half)
        b.resizeHalf(try floats.bits(b, v, .u16), ssa_type)
    else
        b.convertFloat(v, ssa_type, false);
}

/// Whether the statement computes with one of these floats. Copies are left to the integers of their size.
pub fn assign(c: *lower.Context, dest: places.Slot, r: g.Rvalue) !bool {
    const to = Format.of(dest.t);
    const value: Value = switch (r) {
        .binary => |x| blk: {
            const t = try c.operandType(x.lhs);
            const from = Format.of(t) orelse return false;
            if (!from.soft()) return false;
            if (try c.operandType(x.rhs) != t) return error.FloatOperandMismatch;
            break :blk try binary(c, from, x.op, try values.read(c, x.lhs), try values.read(c, x.rhs));
        },
        .unary => |x| blk: {
            if (to == null or !to.?.soft()) return false;
            if (x.op != .neg) return error.InvalidFloatOperation;
            const b = c.b;
            const v = try values.read(c, x.value);
            if (to.? == .half) break :blk .{ .word = try b.bitXor(v.word, try b.constU64(0x8000)) };
            break :blk .{ .pair = .{ .lo = v.pair.lo, .hi = try b.bitXor(v.pair.hi, try b.constU64(1 << 63)) } };
        },
        .cast => |x| blk: {
            const source = try c.operandType(x.value);
            const from = Format.of(source);
            if ((to == null or !to.?.soft()) and (from == null or !from.?.soft())) return false;
            break :blk switch (x.kind) {
                .float_to_float => try convert(
                    c,
                    try values.read(c, x.value),
                    from orelse return error.InvalidFloatType,
                    to orelse return error.InvalidFloatType,
                ),
                .int_to_float => try fromInt(
                    c,
                    source,
                    try values.read(c, x.value),
                    to orelse return error.InvalidFloatType,
                ),
                .float_to_int => try toInt(
                    c,
                    try values.read(c, x.value),
                    from orelse return error.InvalidFloatType,
                    dest.t,
                ),
                else => return error.GapFloatCast,
            };
        },
        .use => return false,
        else => if (to != null and to.?.soft()) return error.GapFloatRvalue else return false,
    };
    try values.put(c, dest, value);
    return true;
}

fn binary(c: *lower.Context, format: Format, op: g.BinaryOp, x: Value, y: Value) !Value {
    const b = c.b;
    if (format == .half) {
        // A single has more than twice the bits of a half, so rounding twice gives what rounding once would.
        const v = try floats.binary(
            c,
            op,
            (try convert(c, x, .half, .single)).word,
            (try convert(c, y, .half, .single)).word,
        );
        return if (b.insts.items(.ty)[v] == .f32) convert(c, .{ .word = v }, .single, .half) else .{ .word = v };
    }
    const routine = try arithmetic(op);
    const v = try call(c, routine, &.{ x, y });
    if (!routine.compares()) return v;
    const zero = try b.constU64(0);
    const sig = c.routines.?.getAssertContains(routine).signature.get(c.ts);
    const sign = try (try lower.Integer.of(c.ts, c.ts.items(sig.tys)[2].term())).extend(b, v.word);
    return .{ .word = switch (op) {
        .eq => try b.cmp(.cmp_eq, sign, zero),
        .ne => try b.cmp(.cmp_ne, sign, zero),
        .lt => try b.cmp(.cmp_lt, sign, zero),
        .le => try b.cmp(.cmp_le, sign, zero),
        .gt => try b.cmp(.cmp_lt, zero, sign),
        .ge => try b.cmp(.cmp_le, zero, sign),
        else => return error.InvalidFloatOperation,
    } };
}

fn fromInt(c: *lower.Context, source: T, v: Value, to: Format) !Value {
    // An integer that a single cannot hold exactly is too large for a half, or rounds to the same one.
    if (to != .quad) return convert(c, .{ .word = try floats.fromInt(c, source, v, .f32) }, .single, to);
    const shape = try integer(c.ts, source);
    const arg: Value = if (shape.wide) v else .{ .word = try shape.int.extend(c.b, v.word) };
    return call(c, fromInteger(shape.wide, shape.int.signed), &.{arg});
}

fn toInt(c: *lower.Context, v: Value, from: Format, dest: T) !Value {
    if (from != .quad) return floats.toInt(c, (try convert(c, v, from, .single)).word, dest);
    const shape = try integer(c.ts, dest);
    const whole = try call(c, toInteger(shape.wide, shape.int.signed), &.{v});
    const b = c.b;
    const top = try b.bitAnd(v.pair.hi, try b.constU64(std.math.maxInt(i64)));
    const inf = try b.constU64(0x7fff << 48);
    const zero = try b.constU64(0);
    const nan = try b.bitOr(
        try b.cmp(.cmp_ult, inf, top),
        try b.bitAnd(try b.cmp(.cmp_eq, inf, top), try b.cmp(.cmp_ne, v.pair.lo, zero)),
    );
    if (shape.wide) {
        return .{ .pair = try limbs.clamp(b, shape.int, .{
            .lo = try b.select(.u64, nan, zero, whole.pair.lo),
            .hi = try b.select(.u64, nan, zero, whole.pair.hi),
        }) };
    }
    return .{ .word = try b.select(.u64, nan, zero, try floats.clamp(b, shape.int, whole.word)) };
}
