//! How a value of a type travels: in no register, one, two, or behind an address.
//! Locals, stores, arguments and results all ask `classify`, so they cannot disagree.
const std = @import("std");
const interchangeable = @import("../types/relate.zig").interchangeable;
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
const atomic = @import("atomic.zig");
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
        .adt, .closure, .coroutine, .coroutine_closure => {
            const rec = try records.lookup(table, t);
            if (rec.emptyRecord()) return .none;
            if (rec.enumeration) |e| return if (e.memory) .memory else if (e.words() == 2) .pair else .word;
            if (!rec.scalars(ts)) return .memory;
            return if (rec.fields.len == 1) .word else .pair;
        },
        else => {},
    }
    if (slices.fat(ts, table, t) or lower.wide(ts, t)) return .pair;
    _ = try places.width(ts, t, table);
    return .word;
}

pub fn inMemory(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) !bool {
    return switch (ts.tag(t)) {
        .array, .tuple, .adt, .closure, .coroutine, .coroutine_closure => try classify(ts, table, t) == .memory,
        else => false,
    };
}

/// Two integers of at most a word, or thin pointers.
pub fn registerTuple(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) bool {
    const fields = ts.items(ts.get(t).tuple.elems);
    if (fields.len != 2) return false;
    for (fields) |field| {
        const elem = field.term();
        if (places.pointer(ts, elem)) places.thinWith(ts, elem, table) catch return false;
        if (!registerField(ts, elem, ts.word())) return false;
    }
    return true;
}

/// A pointer that takes one word has no metadata.
pub fn registerField(ts: ty.Types, t: ty.Ty, size: u64) bool {
    if (places.pointer(ts, t)) return size == ts.word();
    return if (lower.Integer.of(ts, t)) |_| true else |_| false;
}

pub fn read(c: *C, op: g.Operand) !Value {
    const t = try c.operandType(op);
    const class = try classify(c.ts, c.records, t);
    if (class == .none) {
        if (op == .constant and
            op.constant.value != .zero_sized and
            try lower.constants.find(c.pool, op.constant) == null)
        {
            return error.GapConstant;
        }
        return .none;
    }
    if (!composite(c.ts, t)) {
        if (class == .word) return .{ .word = try c.operand(op) };
        if (lower.wide(c.ts, t)) return .{ .pair = try c.pair(op) };
        return .{ .pair = try slices.pair(c, op) };
    }
    const s = switch (op) {
        .copy, .move => |p| try c.slot(p),
        .constant => |k| {
            const base = try lower.constants.composite(c, k);
            return if (class == .memory) .{ .memory = base } else load(c, t, base);
        },
    };
    if (class == .memory) return .{ .memory = try s.address(c) };
    if (s.projected()) return load(c, t, try s.address(c));
    const lo = try c.read(s.id);
    return if (class == .word) .{ .word = lo } else .{ .pair = .{ .lo = lo, .hi = try c.read(s.id + 1) } };
}

fn composite(ts: ty.Types, t: ty.Ty) bool {
    return switch (ts.tag(t)) {
        .adt, .closure, .coroutine, .coroutine_closure, .tuple, .array => true,
        else => false,
    };
}

pub fn load(c: *C, t: ty.Ty, base: V) !Value {
    if (!composite(c.ts, t)) {
        if (slices.fat(c.ts, c.records, t) or lower.wide(c.ts, t)) {
            return .{ .pair = try places.loadPair(c.b, base, 0, places.half(c, t)) };
        }
        return .{ .word = try (try places.Home.init(c, t, base, 0)).load(c.b) };
    }
    if (c.ts.tag(t) == .tuple) {
        const info = (try records.lookup(c.records, t)).info;
        const fields = c.ts.items(c.ts.get(t).tuple.elems);
        var parts: [2]V = undefined;
        for (fields, info.offsets, &parts) |f, off, *v| {
            v.* = try (try places.Home.init(c, f.term(), base, @intCast(off))).load(c.b);
        }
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

/// Keep small packed runs of 32-bit fields visible to scalar replacement.
/// Wide byte copies would merge neighboring stores and split their uses.
fn wordFields(ts: ty.Types, rec: *const records.Record) bool {
    if (rec.overlay or rec.enumeration != null or rec.fields.len < 2 or rec.fields.len > 4) return false;
    if (rec.info.size != rec.fields.len * 4 or rec.info.offsets.len != rec.fields.len) return false;
    for (rec.fields, rec.info.offsets, 0..) |field, offset, i| {
        if (offset != i * 4 or ts.tag(field) != .prim or layout.known(ts.get(field).prim, ts.word()).size != 4) {
            return false;
        }
    }
    return true;
}

pub fn store(c: *C, t: ty.Ty, at: V, offset: u64, value: Value) !void {
    if (value == .none) return;
    if (value == .word and !records.nominal(c.ts, t)) {
        return (try places.Home.displaced(c, t, at, offset)).store(c.b, value.word);
    }
    const base = if (offset == 0) at else try c.b.add(at, try c.b.constU64(offset));
    const tag = c.ts.tag(t);
    switch (value) {
        .none => unreachable,
        .memory => |src| {
            // Two locals with one place: see `frame.zig`.
            if (src == base) return;
            const record = if (tag == .array) null else try records.lookup(c.records, t);
            const info = if (record) |rec| rec.info.extent() else try arrays.shape(c.ts, c.records, t);
            if (info.class == .vector) return @import("vectors.zig").copy(c, base, src, info.size);
            if (record) |rec| {
                if (wordFields(c.ts, rec)) {
                    for (rec.info.offsets) |off| {
                        const disp: u32 = @intCast(off);
                        try c.b.store32(base, try c.b.load32(src, disp), disp);
                    }
                    return;
                }
            }
            return arrays.copyBytes(c, base, src, info.size);
        },
        .word => |v| {
            const rec = try records.lookup(c.records, t);
            if (rec.enumeration) |e| return enums.store(c, e, base, .{ .lo = v, .hi = ssa.NONE });
            return (try records.fieldHome(c, rec, base, 0)).store(c.b, v);
        },
        .pair => |p| {
            const rec = switch (tag) {
                .adt, .closure, .coroutine, .coroutine_closure, .tuple => try records.lookup(c.records, t),
                else => return places.storePair(c.b, base, 0, places.half(c, t), p),
            };
            if (rec.enumeration) |e| return enums.store(c, e, base, p);
            for ([_]V{ p.lo, p.hi }, 0..) |v, i| {
                const home = if (tag == .tuple)
                    try places.Home.init(c, rec.fields[i], base, @intCast(rec.info.offsets[i]))
                else
                    try records.fieldHome(c, rec, base, i);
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
        if (!try interchangeable(c.ts, try c.operandType(op), t)) return error.InvalidField;
        v.* = try read(c, op);
        if (v.* != .memory) continue;
        const src = switch (op) {
            .copy, .move => |p| try c.slot(p),
            .constant => continue,
        };
        if (dest.derefs == 0 and src.derefs == 0 and src.id / lower.stride != dest.id / lower.stride) continue;
        const info = if (c.ts.tag(t) == .array)
            try arrays.shape(c.ts, c.records, t)
        else
            (try records.lookup(c.records, t)).info.extent();
        const temp = try reserve(c, info);
        try arrays.copyBytes(c, temp, v.memory, info.size);
        v.* = .{ .memory = temp };
    }
    const base = try dest.address(c);
    for (held, fields, offsets) |v, t, off| try store(c, t, base, off, v);
}

pub fn layoutOf(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) !layout.Extent {
    if (empty(t)) return .{};
    return switch (ts.get(ts.bare(t))) {
        .prim => |p| layout.known(p, ts.word()).extent(),
        .arbitrary_int => (try layout.widths.scalar(ts, t)).extent(),
        .fn_def => .{},
        .array => arrays.shape(ts, table, t),
        .adt, .closure, .coroutine, .coroutine_closure, .tuple => (try records.lookup(table, t)).info.extent(),
        else => if (slices.fat(ts, table, t)) .{ .size = 2 * ts.word(), .alignment = ts.word() } else blk: {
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

pub fn unitType(size: u64) !ssa.IrType {
    return switch (size) {
        1 => .u8,
        2 => .u16,
        4 => .u32,
        8 => .u64,
        else => error.InvalidScalarWidth,
    };
}

/// Whether one access moves the whole value.
fn single(c: *C, t: ty.Ty, info: layout.Extent, aligned: bool) !bool {
    return (aligned or info.size == 1) and
        !composite(c.ts, t) and
        try classify(c.ts, c.records, t) == .word and
        info.size <= info.alignment;
}

/// Moves a volatile value in the widest units that its address allows.
fn moveVolatile(c: *C, to: V, from: V, info: layout.Extent, aligned: bool) !void {
    const b = c.b;
    const unit: u8 = if (aligned) @intCast(@min(info.alignment, 8)) else 1;
    if (info.size / unit > 16) {
        return arrays.transferBytes(c, to, unit, try b.constU64(info.size), .{ .copy = from }, .{
            .ascending = true,
            .each = true,
        });
    }
    const t = try unitType(unit);
    var i: u64 = 0;
    while (i < info.size) : (i += unit) {
        const at = try b.constU64(i);
        try b.atomicStore(t, try b.add(to, at), try b.atomicLoad(t, try b.add(from, at)));
    }
}

/// An ordered access is the one kind that no pass removes, repeats, splits or merges.
pub fn readVolatile(c: *C, dest: places.Slot, ptr: V, aligned: bool) !void {
    const info = try layoutOf(c.ts, c.records, dest.t);
    if (info.size == 0) return;
    const b = c.b;
    if (try single(c, dest.t, info, aligned)) {
        const unit = try unitType(info.size);
        const v = try atomic.widen(b, unit, try b.atomicLoad(unit, ptr));
        return dest.put(c, try floats.bits(b, v, floats.kind(dest.t) orelse .u64));
    }
    const temp = try reserve(c, info);
    try moveVolatile(c, temp, ptr, info, aligned);
    try put(
        c,
        dest,
        if (try classify(c.ts, c.records, dest.t) == .memory) .{ .memory = temp } else try load(c, dest.t, temp),
    );
}

pub fn writeVolatile(c: *C, t: ty.Ty, ptr: V, op: g.Operand, aligned: bool) !void {
    const info = try layoutOf(c.ts, c.records, t);
    const value = try read(c, op);
    if (info.size == 0) return;
    const b = c.b;
    if (try single(c, t, info, aligned)) {
        return b.atomicStore(
            try unitType(info.size),
            ptr,
            if (floats.kind(t) != null) try floats.bits(b, value.word, .u64) else value.word,
        );
    }
    const base = if (value == .memory) value.memory else blk: {
        const temp = try reserve(c, info);
        try store(c, t, temp, 0, value);
        break :blk temp;
    };
    try moveVolatile(c, ptr, base, info, aligned);
}

pub fn reserve(c: *C, info: layout.Extent) !V {
    if (info.metadata != .none) return error.GapUnsizedLocal;
    if (info.size > std.math.maxInt(u24)) return error.FrameTooLarge;
    // A borrow of a zero-sized value still needs an address.
    if (info.alignment <= 16) return c.b.stackAlloc(@intCast(@max(1, info.size)), info.alignment);
    // The frame itself is only 16-byte aligned.
    const spare: u64 = info.alignment - 16;
    if (info.size + spare > std.math.maxInt(u24)) return error.FrameTooLarge;
    const raw = try c.b.stackAlloc(@intCast(@max(1, info.size) + spare), 16);
    return c.b.bitAnd(
        try c.b.add(raw, try c.b.constU64(info.alignment - 1)),
        try c.b.constU64(~@as(u64, info.alignment - 1)),
    );
}
