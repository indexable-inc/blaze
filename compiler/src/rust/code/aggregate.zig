//! Which registers the bytes of a C record travel in. Only the scalars at each offset count, however
//! deep records, arrays, unions and enums nest around them.
const std = @import("std");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const convention = ssa.convention;
const records = @import("records.zig");
const values = @import("values.zig");
const floats = @import("floats.zig");
const abi = @import("abi.zig");
const V = ssa.ValueId;
const Table = ?*const records.Table;

/// More bytes than this take no register under any convention here: four doubles.
const most = 32;

const Class = enum { none, float, int };
const Shape = struct {
    ts: ty.Types,
    table: Table,
    /// Of each 8 bytes.
    words: [most / 8]Class = @splat(.none),
    /// The one type of every scalar so far, `void` before the first, null once two differ.
    float: ?ssa.IrType = .void,
    /// Which places of `float`'s size hold one.
    lanes: u32 = 0,
    natural: u32 = 0,
    /// A packed field lies where its type may not.
    skewed: bool = false,

    fn leaf(s: *Shape, at: u64, size: u64, alignment: u64, float: ?ssa.IrType) void {
        s.natural = @max(s.natural, @as(u32, @intCast(alignment)));
        if (at % alignment != 0) {
            s.skewed = true;
            return;
        }
        for (at / 8..(at + size - 1) / 8 + 1) |i| {
            s.words[i] = if (float == null) .int else if (s.words[i] == .none) .float else s.words[i];
        }
        const known = s.float orelse return;
        if (float == null or (known != .void and known != float.?)) {
            s.float = null;
            return;
        }
        s.float = float;
        s.lanes |= @as(u32, 1) << @intCast(at / size);
    }

    fn walk(s: *Shape, whole: ty.Ty, at: u64) anyerror!void {
        const t = s.ts.bare(whole);
        const info = try values.layoutOf(s.ts, s.table, t);
        if (info.metadata != .none) return error.GapCAggregate;
        if (info.size == 0) return;
        switch (s.ts.get(t)) {
            .array => |x| {
                const size = (try values.layoutOf(s.ts, s.table, x.elem)).size;
                for (0..@intCast(info.size / size)) |i| try s.walk(x.elem, at + i * size);
            },
            .tuple, .adt, .closure, .coroutine, .coroutine_closure => {
                const rec = try records.lookup(s.table, t);
                if (rec.info.class == .vector) return error.GapCAggregate;
                if (rec.enumeration == null) {
                    for (rec.fields, rec.info.offsets) |field, offset| try s.walk(field, at + offset);
                } else if (rec.number() != null) {
                    s.leaf(at, info.size, info.alignment, null);
                } else if (try abi.wrapped(s.ts, s.table, rec)) |field| try s.walk(field, at) else {
                    // Every variant counts at once, as the members of a union do.
                    const e = rec.enumeration.?;
                    if (e.tagBytes()) |tag| s.leaf(at + tag.offset, tag.size, tag.size, null);
                    for (e.variants, e.info.variants) |fields, variant| {
                        for (fields, variant.offsets) |field, offset| try s.walk(field, at + offset);
                    }
                }
            },
            .prim => |p| {
                if (p == .f16 or p == .f128) return error.GapCAggregate;
                s.leaf(at, info.size, info.alignment, floats.kind(t));
            },
            .ref, .ptr, .fn_ptr => s.leaf(at, info.size, info.alignment, null),
            else => return error.GapCAggregate,
        }
    }
};

/// No registers if the convention passes the record in memory.
pub fn registers(row: *const convention.Convention, ts: ty.Types, table: Table, t: ty.Ty) !abi.Registers {
    const info = try values.layoutOf(ts, table, t);
    const none: abi.Registers = .{ .len = 0 };
    if (info.size > most) return none;
    var s: Shape = .{ .ts = ts, .table = table };
    try s.walk(t, 0);
    const words: u3 = @intCast((info.size + 7) / 8);
    switch (row.records) {
        .integer => return if (std.math.isPowerOfTwo(info.size) and info.size <= 8) .one(.u64) else none,
        .homogeneous => {
            if (s.float) |float| {
                if (float != .void and !s.skewed) {
                    const n = info.size / float.byteWidth();
                    if (n <= 4 and s.lanes == (@as(u32, 1) << @intCast(n)) - 1) {
                        return .{ .len = @intCast(n), .types = @splat(float), .natural = s.natural };
                    }
                }
            }
            return if (words <= 2) .{ .len = words, .natural = s.natural } else none;
        },
        .eightbytes => {
            if (words > 2 or s.skewed) return none;
            var out: abi.Registers = .{ .len = words, .natural = s.natural };
            for (s.words[0..words], out.types[0..words], 0..) |class, *part, i| switch (class) {
                .float => part.* = .f64,
                .int => {},
                // Padding alone takes no register. Only alignment puts it at the end.
                .none => {
                    if (i == 0) return error.GapCAggregate;
                    out.len = 1;
                },
            };
            return out;
        },
    }
}

const Piece = struct { size: u8, at: u32 };

/// The loads and stores that touch `left` bytes at `at` and none after them.
fn pieces(at: u32, left: u64, buf: *[3]Piece) []const Piece {
    if (left >= 8) {
        buf[0] = .{ .size = 8, .at = at };
        return buf[0..1];
    }
    var n: usize = 0;
    var from = at;
    for ([_]u8{ 4, 2, 1 }) |size| {
        if (left & size != 0) {
            buf[n] = .{ .size = size, .at = from };
            from += size;
            n += 1;
        }
    }
    return buf[0..n];
}

/// Register `i` of the record of `size` bytes at `base`, as the integer that has its bits.
pub fn load(b: *ssa.SsaBuilder, r: abi.Registers, i: u32, size: u64, base: V) !V {
    const step = r.step();
    var buf: [3]Piece = undefined;
    var out: V = ssa.NONE;
    for (pieces(i * step, @min(step, size - i * step), &buf)) |p| {
        const part = try (abi.Stack{ .offset = p.at, .size = p.size }).load(b, base);
        out = if (out == ssa.NONE) part else try b.bitOr(out, try b.shl(part, try b.constU64((p.at - i * step) * 8)));
    }
    return out;
}

pub fn store(b: *ssa.SsaBuilder, r: abi.Registers, i: u32, size: u64, base: V, value: V) !void {
    const step = r.step();
    const bits = try floats.bits(b, value, .u64);
    var buf: [3]Piece = undefined;
    for (pieces(i * step, @min(step, size - i * step), &buf)) |p| {
        const shift = (p.at - i * step) * 8;
        try (abi.Stack{ .offset = p.at, .size = p.size }).store(
            b,
            base,
            if (shift == 0) bits else try b.lsr(bits, try b.constU64(shift)),
        );
    }
}
