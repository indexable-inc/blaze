//! Size and alignment of the value behind a wide pointer: from its length, from its vtable,
//! or from the head of a record and its last field.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const lower = @import("lower.zig");
const slices = @import("slices.zig");
const places = @import("places.zig");
const records = @import("records.zig");
const values = @import("values.zig");
const virtual = @import("virtual.zig");
const eval = @import("eval.zig");
const V = @import("../../ir/ssa/mod.zig").ValueId;

pub const Fact = enum { size, alignment };

fn Measured(comptime N: type) type {
    return struct { size: N, alignment: N };
}

/// `m` holds the word beside the pointer and does the arithmetic, on SSA values or on numbers.
fn measure(m: anytype, ts: ty.Types, table: ?*const records.Table, t: ty.Ty) !Measured(@TypeOf(m).Number) {
    const elem: ?ty.Ty = switch (ts.get(t)) {
        .dynamic => return .{ .size = try m.header(.size), .alignment = try m.header(.alignment) },
        .slice => |s| s.elem,
        .prim => |p| if (p == .str) ty.Ty.prim(.u8) else null,
        .adt, .tuple, .closure, .coroutine, .coroutine_closure => {
            const rec = try records.lookup(table, t);
            if (rec.info.metadata != .none) {
                const last = rec.fields.len - 1;
                var tail = try measure(m, ts, table, rec.fields[last]);
                if (rec.pack) |most| tail.alignment = try m.min(tail.alignment, try m.number(most));
                // The layout of the record already counts a tail whose alignment is in its type.
                const known = rec.info.metadata == .length;
                const head = try m.number(rec.info.offsets[last]);
                const alignment = if (known)
                    try m.number(rec.info.alignment)
                else
                    try m.max(try m.number(rec.info.alignment), tail.alignment);
                const start = if (known) head else try m.round(head, tail.alignment);
                return .{ .size = try m.round(try m.add(start, tail.size), alignment), .alignment = alignment };
            }
            return error.InvalidIntrinsic;
        },
        else => null,
    };
    const info = try values.layoutOf(ts, table, elem orelse return error.InvalidIntrinsic);
    // The size of a value that exists fits in isize.
    return .{ .size = try m.times(info.size), .alignment = try m.number(info.alignment) };
}

const Native = struct {
    const Number = V;
    b: *@import("../../ir/ssa/mod.zig").SsaBuilder,
    beside: V,

    fn number(m: Native, n: u64) !V {
        return m.b.constU64(n);
    }

    fn header(m: Native, fact: Fact) !V {
        return if (fact == .size) m.b.load64(m.beside, virtual.size_at) else m.b.load32(m.beside, virtual.alignment_at);
    }

    fn times(m: Native, n: u64) !V {
        return m.b.mul(m.beside, try m.number(n));
    }

    fn add(m: Native, x: V, y: V) !V {
        return m.b.add(x, y);
    }

    fn max(m: Native, x: V, y: V) !V {
        return m.b.select(.u64, try m.b.cmp(.cmp_ult, x, y), y, x);
    }

    fn min(m: Native, x: V, y: V) !V {
        return m.b.select(.u64, try m.b.cmp(.cmp_ult, x, y), x, y);
    }

    fn round(m: Native, x: V, alignment: V) !V {
        const up = try m.b.sub(try m.b.add(x, alignment), try m.number(1));
        return m.b.bitAnd(up, try m.b.sub(try m.number(0), alignment));
    }
};

/// Where the object at the end of `rec` starts. `vtable` is its table.
pub fn nativeTail(c: *lower.Context, rec: *const records.Record, start: u64, vtable: V) !V {
    return begin(Native{ .b = c.b, .beside = vtable }, c.ts, c.records, rec, start);
}

pub fn evaluateTail(
    f: *eval.Frame,
    rec: *const records.Record,
    start: u64,
    vtable: @import("memory.zig").Pointer,
) !u64 {
    return begin(Evaluated{ .frame = f, .vtable = vtable }, f.ts, f.table, rec, start);
}

fn begin(
    m: anytype,
    ts: ty.Types,
    table: ?*const records.Table,
    rec: *const records.Record,
    start: u64,
) !@TypeOf(m).Number {
    var alignment = (try measure(m, ts, table, rec.fields[rec.fields.len - 1])).alignment;
    if (rec.pack) |most| alignment = try m.min(alignment, try m.number(most));
    return m.round(try m.number(start), alignment);
}

pub fn emit(c: *lower.Context, fact: Fact, dest: places.Slot, args: []const g.Operand) !void {
    if (args.len != 1) return error.CallArity;
    if (dest.t != ty.Ty.prim(.usize)) return error.InvalidIntrinsic;
    const m = try measure(
        Native{ .b = c.b, .beside = (try slices.pair(c, args[0])).hi },
        c.ts,
        c.records,
        try places.pointee(c.ts, try c.operandType(args[0])),
    );
    try dest.put(c, if (fact == .size) m.size else m.alignment);
}

const Evaluated = struct {
    const Number = u64;
    frame: *eval.Frame,
    /// The pointer to the measured value, or the vtable when that is known.
    held: ?eval.Slot = null,
    vtable: ?@import("memory.zig").Pointer = null,

    fn number(_: Evaluated, n: u64) !u64 {
        return n;
    }

    fn header(m: Evaluated, fact: Fact) !u64 {
        const info = (try m.frame.vtables.of(m.vtable orelse vtable: {
            const held = m.held orelse return error.InvalidVtable;
            break :vtable try m.frame.mem.readPointer(
                try m.frame.mem.offset(held.address, m.frame.mem.word),
                held.by(m.frame.mem.word),
            );
        })).table.info;
        return if (fact == .size) info.size else info.alignment;
    }

    fn times(m: Evaluated, n: u64) !u64 {
        const held = m.held orelse return error.InvalidSlice;
        return std.math.mul(
            u64,
            @intCast(try m.frame.mem.read(
                try m.frame.mem.offset(held.address, m.frame.mem.word),
                m.frame.mem.word,
                held.by(m.frame.mem.word),
            )),
            n,
        );
    }

    fn add(_: Evaluated, x: u64, y: u64) !u64 {
        return std.math.add(u64, x, y);
    }

    fn max(_: Evaluated, x: u64, y: u64) !u64 {
        return @max(x, y);
    }

    fn min(_: Evaluated, x: u64, y: u64) !u64 {
        return @min(x, y);
    }

    fn round(_: Evaluated, x: u64, alignment: u64) !u64 {
        return std.mem.alignForward(u64, x, alignment);
    }
};

pub fn evaluate(f: *eval.Frame, fact: Fact, dest: eval.Slot, args: []const g.Operand) !void {
    if (args.len != 1) return error.CallArity;
    const src = try f.pointerOperand(args[0]);
    const m = try measure(Evaluated{ .frame = f, .held = src }, f.ts, f.table, try f.pointee(src.t));
    try f.consume(args[0], src);
    try f.write(dest, if (fact == .size) m.size else m.alignment);
}

/// The same facts from a vtable's own address.
pub fn emitTable(c: *lower.Context, fact: Fact, dest: places.Slot, args: []const g.Operand) !void {
    if (args.len != 1) return error.CallArity;
    if (dest.t != ty.Ty.prim(.usize) or try c.operandType(args[0]) != try slices.vtableWord(c.ts)) {
        return error.InvalidIntrinsic;
    }
    try dest.put(c, try (Native{ .b = c.b, .beside = try c.operand(args[0]) }).header(fact));
}

pub fn evaluateTable(f: *eval.Frame, fact: Fact, dest: eval.Slot, args: []const g.Operand) !void {
    if (args.len != 1) return error.CallArity;
    const src = try f.pointerOperand(args[0]);
    if (src.t != try slices.vtableWord(f.ts)) return error.InvalidIntrinsic;
    const vtable = try f.mem.readPointer(src.address, src.by(f.mem.word));
    try f.consume(args[0], src);
    try f.write(dest, try (Evaluated{ .frame = f, .vtable = vtable }).header(fact));
}
