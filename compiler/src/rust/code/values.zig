//! How a value of a type travels: in no register, one, two, or behind an address.
//! Locals, stores, arguments and results all ask `classify`, so they cannot disagree.
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig");
const records = @import("records.zig");
const enums = @import("enums.zig");
const places = @import("places.zig");
const slices = @import("slices.zig");
const floats = @import("floats.zig");
const arrays = @import("arrays.zig");
const layout = @import("../layout/mod.zig");
pub const Pair = @import("wide.zig").Pair;
const C = lower.Context;
const V = ssa.ValueId;

pub const Class = enum { none, word, pair, memory };

/// Words hold a float only when the type itself is a float. Record and
/// tuple words are integer bits.
pub const Value = union(Class) { none, word: V, pair: Pair, memory: V };

/// No bytes: `()`, and `!`, which has no value that could be read or written.
pub fn empty(t: ty.Ty) bool {
    return t == ty.Ty.unit or t == ty.Ty.never;
}

pub fn classify(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) !Class {
    if (empty(t)) return .none;
    switch (ts.tag(t)) {
        .fn_def => return .none,
        .array => {
            _ = try arrays.shape(ts, table, t);
            return .memory;
        },
        .tuple => {
            return if (registerTuple(ts, table, t)) .pair else .memory;
        },
        .adt, .closure => {
            const rec = try records.lookup(table, t);
            if (rec.emptyRecord()) return .none;
            if (rec.enumeration) |e| return if (e.memory) .memory else if (e.words() == 2) .pair else .word;
            if (!rec.scalars(ts)) return .memory;
            return if (rec.fields.len == 1) .word else .pair;
        },
        else => {},
    }
    if (slices.fat(ts, table, t) or lower.wide(t)) return .pair;
    _ = try places.width(ts, t, table);
    return .word;
}

pub fn inMemory(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) !bool {
    return switch (ts.tag(t)) {
        .array, .tuple, .adt, .closure => try classify(ts, table, t) == .memory,
        else => false,
    };
}

/// Two integers or thin pointers, or the result of a checked wide operation.
pub fn registerTuple(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) bool {
    const fields = ts.items(ts.get(t).tuple.elems);
    if (fields.len != 2) return false;
    if (lower.wide(fields[0].term())) return fields[1].term() == ty.Ty.bool;
    for (fields) |field| {
        const elem = field.term();
        if (places.pointer(ts, elem)) places.thinWith(ts, elem, table) catch return false;
        if (!registerField(ts, elem, 8)) return false;
    }
    return true;
}
/// A pointer that takes 8 bytes has no metadata.
pub fn registerField(ts: ty.Types, t: ty.Ty, size: u64) bool {
    if (places.pointer(ts, t)) return size == 8;
    return if (lower.Integer.of(ts, t)) |_| true else |_| false;
}
fn threeWords(ts: ty.Types, t: ty.Ty) bool {
    return ts.tag(t) == .tuple and lower.wide(ts.items(ts.get(t).tuple.elems)[0].term());
}

pub fn read(c: *C, op: g.Operand) !Value {
    const t = try c.operandType(op);
    const class = try classify(c.ts, c.records, t);
    if (class == .none) {
        if (op == .constant and op.constant.value != .zero_sized and try lower.constants.find(c.pool, op.constant) == null) return error.GapConstant;
        return .none;
    }
    if (!composite(c.ts, t)) {
        if (class == .word) return .{ .word = try c.operand(op) };
        if (lower.wide(t)) return .{ .pair = try c.pair(op) };
        if (op == .constant) return .{ .pair = try lower.constants.literalSlice(c, op.constant) };
        return .{ .pair = try (try slices.source(c, op)).readPair(c) };
    }
    const s = switch (op) {
        .copy, .move => |p| try c.slot(p),
        .constant => |k| {
            if (class != .memory and threeWords(c.ts, t)) return error.GapWideTuple;
            const base = try lower.constants.composite(c, k);
            return if (class == .memory) .{ .memory = base } else load(c, t, base);
        },
    };
    if (class == .memory) return .{ .memory = try s.address(c) };
    if (threeWords(c.ts, t)) return error.GapWideTuple;
    if (s.projected()) return load(c, t, try s.address(c));
    const lo = try c.read(s.id);
    return if (class == .word) .{ .word = lo } else .{ .pair = .{ .lo = lo, .hi = try c.read(s.id + 1) } };
}

fn composite(ts: ty.Types, t: ty.Ty) bool {
    return switch (ts.tag(t)) {
        .adt, .closure, .tuple, .array => true,
        else => false,
    };
}

fn load(c: *C, t: ty.Ty, base: V) !Value {
    if (!composite(c.ts, t)) {
        if (slices.fat(c.ts, c.records, t) or lower.wide(t)) return .{ .pair = .{ .lo = try c.b.load64(base, 0), .hi = try c.b.load64(base, 8) } };
        return .{ .word = try (try places.Home.init(c, t, base, 0)).load(c.b) };
    }
    if (c.ts.tag(t) == .tuple) {
        const info = (try records.lookup(c.records, t)).info;
        const fields = c.ts.items(c.ts.get(t).tuple.elems);
        var parts: [2]V = undefined;
        for (fields, info.offsets, &parts) |f, off, *v| v.* = try (try places.Home.init(c, f.term(), base, @intCast(off))).load(c.b);
        return .{ .pair = .{ .lo = parts[0], .hi = parts[1] } };
    }
    const rec = try records.lookup(c.records, t);
    if (rec.enumeration) |e| {
        const v = try enums.load(c, e, base);
        return if (e.words() == 2) .{ .pair = v } else .{ .word = v.lo };
    }
    const lo = try (try records.fieldHome(c, rec, base, 0)).load(c.b);
    if (rec.fields.len == 1) return .{ .word = lo };
    return .{ .pair = .{ .lo = lo, .hi = try (try records.fieldHome(c, rec, base, 1)).load(c.b) } };
}

pub fn put(c: *C, dest: places.Slot, value: Value) !void {
    if (dest.projected() or value == .memory) return store(c, dest.t, try dest.address(c), 0, value);
    switch (value) {
        .none => {},
        .word => |v| if (records.nominal(c.ts, dest.t)) try c.write(dest.id, v) else try dest.put(c, v),
        .pair => |p| {
            try c.write(dest.id, p.lo);
            try c.write(dest.id + 1, p.hi);
        },
        .memory => unreachable,
    }
}

pub fn store(c: *C, t: ty.Ty, at: V, offset: u64, value: Value) !void {
    if (value == .none) return;
    const base = if (offset == 0) at else try c.b.add(at, try c.b.constU64(offset));
    const tag = c.ts.tag(t);
    switch (value) {
        .none => unreachable,
        .memory => |src| {
            const info = if (tag == .array) try arrays.shape(c.ts, c.records, t) else (try records.lookup(c.records, t)).info;
            if (info.class == .vector) return @import("vectors.zig").copy(c, base, src, info.size);
            return arrays.copyBytes(c, base, src, info.size);
        },
        .word => |v| {
            if (tag != .adt and tag != .closure) return (try places.Home.init(c, t, base, 0)).store(c.b, v);
            const rec = try records.lookup(c.records, t);
            if (rec.enumeration) |e| return enums.store(c, e, base, .{ .lo = v, .hi = ssa.NONE });
            return (try records.fieldHome(c, rec, base, 0)).store(c.b, v);
        },
        .pair => |p| {
            const rec = switch (tag) {
                .adt, .closure, .tuple => try records.lookup(c.records, t),
                else => {
                    try c.b.store64(base, p.lo, 0);
                    return c.b.store64(base, p.hi, 8);
                },
            };
            if (threeWords(c.ts, t)) return error.GapWideTuple;
            if (rec.enumeration) |e| return enums.store(c, e, base, p);
            for ([_]V{ p.lo, p.hi }, 0..) |v, i| {
                const home = if (tag == .tuple) try places.Home.init(c, rec.fields[i], base, @intCast(rec.info.offsets[i])) else try records.fieldHome(c, rec, base, i);
                try home.store(c.b, v);
            }
        },
    }
}

/// Fill the fields of a memory record, tuple or enum variant. Every operand is read before the first store,
/// and an operand that may overlap the destination is copied out first.
pub fn aggregate(c: *C, dest: places.Slot, ops: []const g.Operand, fields: []const ty.Ty, offsets: []const u64) !void {
    if (ops.len != fields.len or offsets.len != fields.len) return error.InvalidRecord;
    const held = try c.b.allocator.alloc(Value, ops.len);
    defer c.b.allocator.free(held);
    for (ops, fields, held) |op, t, *v| {
        if (try c.operandType(op) != t) return error.InvalidField;
        v.* = try read(c, op);
        if (v.* != .memory) continue;
        const src = switch (op) {
            .copy, .move => |p| try c.slot(p),
            .constant => continue,
        };
        if (dest.derefs == 0 and src.derefs == 0 and src.id / lower.stride != dest.id / lower.stride) continue;
        const info = if (c.ts.tag(t) == .array) try arrays.shape(c.ts, c.records, t) else (try records.lookup(c.records, t)).info;
        const temp = try reserve(c, info);
        try arrays.copyBytes(c, temp, v.memory, info.size);
        v.* = .{ .memory = temp };
    }
    const base = try dest.address(c);
    for (held, fields, offsets) |v, t, off| try store(c, t, base, off, v);
}

pub fn layoutOf(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) !layout.Layout {
    if (empty(t)) return .{};
    return switch (ts.get(t)) {
        .prim => |p| layout.primitive(p),
        .fn_def => .{},
        .array => arrays.shape(ts, table, t),
        .adt, .closure => (try records.lookup(table, t)).info,
        .tuple => (try records.lookup(table, t)).info,
        else => if (slices.fat(ts, table, t)) .{ .size = 16, .alignment = 8 } else blk: {
            const n = try places.width(ts, t, table);
            break :blk .{ .size = n, .alignment = n };
        },
    };
}

/// Read one type's bytes as another type of the same size.
pub fn transmute(c: *C, dest: places.Slot, op: g.Operand) !void {
    const t = try c.operandType(op);
    const from = try layoutOf(c.ts, c.records, t);
    const to = try layoutOf(c.ts, c.records, dest.t);
    if (from.size != to.size) return error.InvalidTransmuteSize;
    const value = try read(c, op);
    const class = try classify(c.ts, c.records, dest.t);
    if (class == .none or value == .none) return;
    if (!composite(c.ts, t) and !composite(c.ts, dest.t) and value == class) return switch (value) {
        .word => |v| dest.put(c, try floats.bits(c.b, v, floats.kind(dest.t) orelse .u64)),
        else => put(c, dest, value),
    };
    const base = if (value == .memory) value.memory else blk: {
        const temp = try reserve(c, .{ .size = from.size, .alignment = @max(from.alignment, to.alignment) });
        try store(c, t, temp, 0, value);
        break :blk temp;
    };
    try put(c, dest, if (class == .memory) .{ .memory = base } else try load(c, dest.t, base));
}

pub fn reserve(c: *C, info: layout.Layout) !V {
    if (info.metadata != .none) return error.GapUnsizedLocal;
    if (info.size > std.math.maxInt(u24)) return error.FrameTooLarge;
    // A borrow of a zero-sized value still needs an address.
    if (info.alignment <= 16) return c.b.stackAlloc(@intCast(@max(1, info.size)), info.alignment);
    // The frame itself is only 16-byte aligned.
    const spare: u64 = info.alignment - 16;
    if (info.size + spare > std.math.maxInt(u24)) return error.FrameTooLarge;
    const raw = try c.b.stackAlloc(@intCast(@max(1, info.size) + spare), 16);
    return c.b.bitAnd(try c.b.add(raw, try c.b.constU64(info.alignment - 1)), try c.b.constU64(~@as(u64, info.alignment - 1)));
}
