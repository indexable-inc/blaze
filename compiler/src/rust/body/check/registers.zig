//! What a value of an `asm!` operand is, and which values each register class takes: the table of rustc.
//! That a class exists on the target, and takes the size there, is known where registers are chosen.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const ops = @import("ops.zig");
const T = ty.Term;

/// Pointers are integers here. Equal values can share the register of an `inout`.
pub const Value = struct {
    kind: enum { int, float },
    /// Of the scalar, or of one lane.
    bits: u16,
    /// Null for a scalar.
    lanes: ?u32 = null,

    fn vector(v: Value) ?u64 {
        return @as(u64, v.lanes orelse return null) * v.bits;
    }
};

const word = 64;

/// The value of a type, or why it can be no operand.
pub fn value(c: anytype, t: T) anyerror!Value {
    if (c.ts.tag(t) != .adt) return scalar(c, t);
    const adt = c.ts.get(t).adt;
    const def = try c.q.adt(adt.def);
    if (!def.repr.simd) {
        if (c.q.lang(.maybe_uninit) != adt.def) return error.AssemblyOperandType;
        const inner = c.ts.items(adt.args)[0].term();
        if (c.ts.tag(inner) != .adt) return scalar(c, inner);
        if (!(try c.q.adt(c.ts.field(inner, .adt, .def))).repr.simd) return error.AssemblyOperandType;
        return value(c, inner);
    }
    if (def.repr.scalable) return error.GapScalableVector;
    try duplicable(c, t);
    if (def.kind != .struct_ or def.variants[0].fields.len != 1) return error.InvalidVector;
    const field = try @import("mod.zig").fieldType(c, def.variants[0].fields[0], adt.args);
    if (c.ts.tag(field) != .array) return error.InvalidVector;
    const array = c.ts.get(field).array;
    const len = c.ts.get(array.len);
    if (len != .ct_int) return error.AssemblyOperandType;
    var v = try scalar(c, array.elem);
    v.lanes = std.math.cast(u32, len.ct_int.w0) orelse return error.InvalidVector;
    return v;
}

fn scalar(c: anytype, t: T) !Value {
    return switch (c.ts.get(t)) {
        .prim => |p| switch (p) {
            .i8, .u8 => .{ .kind = .int, .bits = 8 },
            .i16, .u16 => .{ .kind = .int, .bits = 16 },
            .i32, .u32 => .{ .kind = .int, .bits = 32 },
            .i64, .u64 => .{ .kind = .int, .bits = 64 },
            .i128, .u128 => .{ .kind = .int, .bits = 128 },
            .isize, .usize => .{ .kind = .int, .bits = word },
            .f16 => .{ .kind = .float, .bits = 16 },
            .f32 => .{ .kind = .float, .bits = 32 },
            .f64 => .{ .kind = .float, .bits = 64 },
            .f128 => .{ .kind = .float, .bits = 128 },
            .bool, .char, .str, .never => error.InvalidAssemblyOperand,
        },
        .fn_ptr => .{ .kind = .int, .bits = word },
        .ptr => |p| if (try ops.knownThin(c, p.ty)) .{ .kind = .int, .bits = word } else error.AssemblyPointerMetadata,
        else => error.AssemblyOperandType,
    };
}

fn duplicable(c: anytype, t: T) !void {
    const tr = c.q.lang(.copy) orelse return error.MissingLangItem;
    const solver = @import("../../types/solve/root.zig");
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try @import("calls.zig").environment(c));
    if ((try s.require(tr, t)).status != .yes) return error.AssemblyOperandNotCopy;
}

const Class = enum { reg, reg_byte, vreg, xmm_reg, ymm_reg, zmm_reg, kreg };

/// Of a class, or of a register that is named. Null: this table does not know it.
fn class(name: []const u8, explicit: bool) ?Class {
    const eql = std.mem.eql;
    if (!explicit) {
        if (eql(u8, name, "reg_abcd")) return .reg;
        if (eql(u8, name, "vreg_low16")) return .vreg;
        return std.meta.stringToEnum(Class, name);
    }
    for ([_]struct { []const u8, Class }{ .{ "xmm", .xmm_reg }, .{ "ymm", .ymm_reg }, .{ "zmm", .zmm_reg } }) |row| {
        if (std.mem.startsWith(u8, name, row[0])) return row[1];
    }
    if (name.len < 2) return null;
    const digits = for (name[1..]) |ch| {
        if (!std.ascii.isDigit(ch)) break false;
    } else true;
    if (digits) return switch (name[0]) {
        'x', 'w', 'r' => .reg,
        'v', 'b', 'h', 's', 'd', 'q' => .vreg,
        'k' => .kreg,
        else => null,
    };
    if (eql(u8, name, "lr")) return .reg;
    // x86: al, ah, sil, r8b; the wider names end in x, i, p, d or w.
    return switch (name[name.len - 1]) {
        'l', 'h', 'b' => .reg_byte,
        'x', 'i', 'p', 'd', 'w' => .reg,
        else => null,
    };
}

pub fn takes(name: []const u8, explicit: bool, v: Value) !void {
    const ok = ok: switch (class(name, explicit) orelse return) {
        // x86 has no byte in `reg`; the choice of registers refuses it.
        .reg => v.lanes == null and v.bits <= 64,
        .reg_byte => v.lanes == null and v.kind == .int and v.bits == 8,
        .vreg => if (v.vector()) |n| lane(v) and (n == 64 or n == 128) else v.kind == .float or v.bits <= 64,
        .xmm_reg => if (v.vector()) |n| lane(v) and n == 128 else wide(v),
        inline .ymm_reg, .zmm_reg => |k| if (v.vector()) |n| {
            const most = if (k == .ymm_reg) 256 else 512;
            break :ok lane(v) and n >= 128 and n <= most and std.math.isPowerOfTwo(n);
        } else wide(v),
        .kreg => v.lanes == null and v.kind == .int and v.bits <= 64,
    };
    if (!ok) return error.AssemblyRegisterClass;
}

/// What the processor needs for `v` in such a register, beyond the baseline of its architecture.
pub fn feature(name: []const u8, explicit: bool, v: Value) ?[]const u8 {
    return switch (class(name, explicit) orelse return null) {
        .reg, .reg_byte, .vreg, .xmm_reg => null,
        .ymm_reg => "avx",
        .zmm_reg => "avx512f",
        .kreg => if (v.bits <= 16) "avx512f" else "avx512bw",
    };
}

fn lane(v: Value) bool {
    return v.bits <= 64 and std.math.isPowerOfTwo(v.lanes.?);
}

fn wide(v: Value) bool {
    return v.kind == .float or v.bits >= 32;
}

test "rust.body the values that a register class takes" {
    const t = std.testing;
    const V = Value;
    const int = struct {
        fn of(bits: u16, lanes: ?u32) V {
            return .{ .kind = .int, .bits = bits, .lanes = lanes };
        }
    }.of;
    const half: V = .{ .kind = .float, .bits = 16 };
    const quad: V = .{ .kind = .float, .bits = 128 };
    const halves: V = .{ .kind = .float, .bits = 16, .lanes = 4 };
    const Row = struct { []const u8, bool, []const V, []const V };
    for ([_]Row{
        .{ "reg", false, &.{ int(8, null), int(64, null), half }, &.{ int(128, null), quad, int(8, 8) } },
        .{ "x0", true, &.{int(32, null)}, &.{int(8, 8)} },
        .{ "reg_byte", false, &.{int(8, null)}, &.{ int(16, null), int(8, 8) } },
        .{ "r8b", true, &.{int(8, null)}, &.{int(64, null)} },
        .{ "r8", true, &.{int(64, null)}, &.{int(128, null)} },
        .{ "ebx", true, &.{int(32, null)}, &.{int(8, 4)} },
        .{
            "vreg",
            false,
            &.{ int(8, null), half, quad, int(8, 8), int(8, 16), int(64, 1), halves },
            &.{ int(128, null), int(128, 1), int(8, 3), int(8, 4), int(8, 32) },
        },
        .{ "v3", true, &.{int(32, 4)}, &.{int(32, 8)} },
        .{
            "xmm_reg",
            false,
            &.{ int(32, null), int(128, null), half, int(32, 4) },
            &.{ int(8, null), int(16, null), int(32, 2), int(32, 8), int(128, 1) },
        },
        .{ "xmm15", true, &.{int(8, 16)}, &.{int(8, 8)} },
        .{ "ymm_reg", false, &.{ int(32, 8), int(32, 4) }, &.{ int(32, 16), int(8, 8) } },
        .{ "zmm_reg", false, &.{ int(32, 16), int(64, 2) }, &.{int(32, 32)} },
        .{ "kreg", false, &.{ int(8, null), int(64, null) }, &.{ half, int(8, 8) } },
    }) |row| {
        for (row[2]) |v| try takes(row[0], row[1], v);
        for (row[3]) |v| try t.expectError(error.AssemblyRegisterClass, takes(row[0], row[1], v));
    }
    try t.expectEqualStrings("avx", feature("ymm3", true, int(32, 8)).?);
    try t.expectEqualStrings("avx512bw", feature("kreg", false, int(32, null)).?);
}
