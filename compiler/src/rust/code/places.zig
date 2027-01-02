//! Reserve a home only when a borrow can observe the address. Every use
//! then goes through that same home, including uses before a backedge.
pub const records_api = @import("records.zig");
const slices = @import("slices.zig");
const enums = @import("enums.zig");
const std = @import("std");
const interchangeable = @import("../types/relate.zig").interchangeable;
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const arrays = @import("arrays.zig");
const lower = @import("lower.zig");
const floats = @import("floats.zig");
const values = @import("values.zig");
const measure = @import("measure.zig");
const C = lower.Context;
const V = ssa.ValueId;
const B = ssa.SsaBuilder;
const wide = @import("wide.zig");
const dispatch = @import("dispatch.zig");
const math = std.math;
const testing = std.testing;

pub fn pointer(ts: ty.Types, t: ty.Ty) bool {
    return switch (ts.tag(ts.bare(t))) {
        .ref, .ptr, .fn_ptr => true,
        else => false,
    };
}

pub fn pointee(ts: ty.Types, t: ty.Ty) !ty.Ty {
    return switch (ts.get(ts.bare(t))) {
        inline .ref, .ptr => |p| p.ty,
        else => error.InvalidDeref,
    };
}

pub fn thinWith(ts: ty.Types, t: ty.Ty, table: ?*const records_api.Table) !void {
    if (ts.tag(t) == .fn_ptr) return;
    _ = try pointee(ts, t);
    return switch (try slices.meta(ts, table, t)) {
        .none, .foreign => {},
        .length, .vtable => error.GapMetadata,
    };
}

pub fn width(ts: ty.Types, t: ty.Ty, table: ?*const records_api.Table) !u8 {
    if (pointer(ts, t)) {
        try thinWith(ts, t, table);
        return ts.word();
    }
    if (floats.kind(t)) |f| return f.byteWidth();
    const int = try lower.Integer.of(ts, t);
    return int.bytes();
}

pub const Home = struct {
    base: V = ssa.NONE,
    offset: u32 = 0,
    size: u8 = 0,
    float: ?ssa.IrType = null,

    pub fn init(c: *C, t: ty.Ty, base: V, offset: u32) !Home {
        return .{ .base = base, .offset = offset, .size = try width(c.ts, t, c.records), .float = floats.kind(t) };
    }

    pub fn displaced(c: *C, t: ty.Ty, base: V, offset: u64) !Home {
        var home = try far(c.b, base, offset, try width(c.ts, t, c.records));
        home.float = floats.kind(t);
        return home;
    }

    /// `size` bytes at any offset.
    pub fn far(b: *B, base: V, offset: u64, size: u8) !Home {
        // Keep larger offsets in pointer arithmetic outside the signed disp32 range.
        if (offset <= math.maxInt(i32)) return .{ .base = base, .offset = @intCast(offset), .size = size };
        return .{ .base = try b.add(base, try b.constU64(offset)), .size = size };
    }

    fn address(h: Home, b: *B) !V {
        if (h.offset == 0) return h.base;
        return b.add(h.base, try b.constU64(h.offset));
    }

    pub fn load(h: Home, b: *B) !V {
        const v = switch (h.size) {
            1 => try b.load8(h.base, h.offset),
            2 => try b.load16(h.base, h.offset),
            4 => try b.load32(h.base, h.offset),
            8 => try b.load64(h.base, h.offset),
            else => return error.InvalidScalarWidth,
        };
        return if (h.float) |f| floats.bits(b, v, f) else v;
    }

    pub fn store(h: Home, b: *B, v: V) !void {
        return switch (h.size) {
            1 => b.store8(h.base, v, h.offset),
            2 => b.store16(h.base, v, h.offset),
            4 => b.store32(h.base, v, h.offset),
            8 => b.store64(h.base, v, h.offset),
            else => error.InvalidScalarWidth,
        };
    }
};

/// Both words of a wide pointer, or both halves of an integer that is two registers. Each has `size` bytes.
pub fn loadPair(b: *B, base: V, at: u32, size: u8) !wide.Pair {
    return .{ .lo = try loadWord(b, base, at, size), .hi = try loadWord(b, base, at + size, size) };
}

pub fn storePair(b: *B, base: V, at: u32, size: u8, pair: wide.Pair) !void {
    try (Home{ .base = base, .offset = at, .size = size }).store(b, pair.lo);
    try (Home{ .base = base, .offset = at + size, .size = size }).store(b, pair.hi);
}

pub fn loadWord(b: *B, base: V, at: u32, size: u8) !V {
    return (Home{ .base = base, .offset = at, .size = size }).load(b);
}

/// The bytes of one word of `t`, which has two.
pub fn half(c: *const C, t: ty.Ty) u8 {
    return if (slices.fat(c.ts, c.records, t)) c.ts.word() else 8;
}

fn partOffset(c: *C, t: ty.Ty, sub: @FieldType(g.Projection, "subslice")) !u32 {
    const size = (try values.layoutOf(c.ts, c.records, c.ts.get(t).array.elem)).size;
    return math.cast(u32, try math.mul(u64, sub.from, size)) orelse error.FieldOffsetOverflow;
}

pub const Slot = struct {
    id: u32,
    t: ty.Ty,
    derefs: u32 = 0,
    // Slot construction also runs during frame planning. Keep the original
    // path so pointer loads occur at the use, after the field offset.
    indirect: ?struct { root: ty.Ty, path: g.Range, before: u32 } = null,
    record_float: bool = false,
    /// One field of a value in registers. Its home may start before or after the whole value's.
    part: bool = false,
    /// Path of a slice pointer that itself lives in memory: its length is beside it.
    fat: ?g.Range = null,
    variant: ?u32 = null,
    offset: ?u32 = null,
    index: ?arrays.Index = null,
    trim: ?@FieldType(g.Projection, "subslice") = null,

    pub fn of(c: *C, p: g.Place) !Slot {
        const local = @backingInt(p.local);
        if (local >= c.body.locals.len) return error.InvalidLocal;
        var s = Slot{ .id = local * lower.stride, .t = c.body.locals[local].ty };
        for (try lower.range(g.Projection, c.body.projections, p.path), 0..) |proj, i| switch (proj) {
            .deref => {
                const at = p.path.start + @as(u32, @intCast(i));
                if (slices.fat(c.ts, c.records, s.t)) {
                    if (s.projected()) {
                        if (s.indirect == null) {
                            s.indirect = .{ .root = s.t, .path = .{ .start = at, .len = 0 }, .before = s.derefs };
                        }
                        const start = s.indirect.?.path.start;
                        s.fat = .{ .start = start, .len = at - start };
                    }
                } else try thinWith(c.ts, s.t, c.records);
                if (s.indirect) |*chain| {
                    chain.path.len = at + 1 - chain.path.start;
                    s.offset = null;
                    s.index = null;
                    s.trim = null;
                }
                s.t = try pointee(c.ts, s.t);
                s.derefs += 1;
            },
            .field => |field| {
                const in_memory = s.projected();
                s.fold(p.path.start + @as(u32, @intCast(i)));
                if (in_memory or try values.inMemory(c.ts, c.records, s.t)) {
                    const start = try fieldOffset(c, s.t, s.variant, field);
                    // The path a later deref replays includes the downcast that names the variant.
                    if (s.indirect == null) {
                        s.indirect = .{
                            .root = s.t,
                            .path = .{
                                .start = p.path.start + @as(u32, @intCast(i)) - @intFromBool(s.variant != null),
                                .len = 0,
                            },
                            .before = s.derefs,
                        };
                    }
                    if (start.dynamic) {
                        const chain = &s.indirect.?;
                        chain.path.len = p.path.start + @as(u32, @intCast(i)) + 1 - chain.path.start;
                        s.offset = null;
                    } else s.offset = math.add(u32, s.offset orelse 0, start.at) catch return error.FieldOffsetOverflow;
                    s.t = field.ty;
                    s.variant = null;
                    continue;
                }
                s.part = true;
                if (records_api.nominal(c.ts, s.t)) {
                    const record = try records_api.lookup(c.records, s.t);
                    if (record.enumeration) |e| {
                        s.id += try e.field(s.variant, field);
                        s.t = field.ty;
                        s.variant = null;
                        continue;
                    }
                    if (field.index >= record.fields.len or record.fields[field.index] != field.ty) {
                        return error.InvalidField;
                    }
                    s.id += field.index;
                    s.t = field.ty;
                    s.record_float = floats.kind(s.t) != null;
                    continue;
                }
                if (c.ts.tag(s.t) != .tuple) return error.GapProjection;
                const fields = c.ts.items(c.ts.get(s.t).tuple.elems);
                if (fields.len != 2 or field.index >= 2) return error.GapTupleField;
                s.t = fields[field.index].term();
                if (s.t != field.ty) return error.InvalidField;
                if (lower.wide(c.ts, fields[0].term())) {
                    if (fields[1].term() != ty.Ty.bool) return error.GapNestedPair;
                    s.id += field.index * 2;
                } else {
                    _ = try width(c.ts, s.t, c.records);
                    s.id += field.index;
                }
            },
            .index, .constant_index => {
                const at = p.path.start + @as(u32, @intCast(i));
                if (s.index != null) s.fold(at);
                if (s.indirect == null) {
                    s.indirect = .{
                        .root = s.t,
                        .path = .{ .start = at - @intFromBool(s.trim != null), .len = 0 },
                        .before = s.derefs,
                    };
                }
                s.index = try arrays.Index.of(c, s.t, proj);
                s.t = switch (c.ts.get(s.t)) {
                    inline .array, .slice => |a| a.elem,
                    else => return error.GapIndexProjection,
                };
            },
            // The part of an array is a place at a known offset, as a field is.
            .subslice => |sub| if (c.ts.tag(s.t) == .array) {
                const at = p.path.start + @as(u32, @intCast(i));
                s.fold(at);
                if (!s.projected() and !try values.inMemory(c.ts, c.records, s.t)) return error.GapSubslice;
                const off = try partOffset(c, s.t, sub);
                if (s.indirect == null) {
                    s.indirect = .{ .root = s.t, .path = .{ .start = at, .len = 0 }, .before = s.derefs };
                }
                s.offset = math.add(u32, s.offset orelse 0, off) catch return error.FieldOffsetOverflow;
                s.t = try g.stepType(c.ts, s.t, proj);
            } else {
                if (c.ts.tag(s.t) != .slice or s.trim != null or s.derefs == 0) return error.GapSubslice;
                if (!sub.from_end and sub.to < sub.from) return error.InvalidSubslice;
                s.trim = sub;
            },
            .downcast => |index| {
                const e = try enums.get(c.records, s.t);
                if (s.variant != null or index >= e.count) return error.InvalidVariant;
                s.variant = index;
            },
        };
        return s;
    }

    /// Make the steps before `at` part of the path, so one more step can follow an index.
    fn fold(s: *Slot, at: u32) void {
        if (s.index == null) return;
        const chain = &s.indirect.?;
        chain.path.len = at - chain.path.start;
        s.offset = null;
        s.index = null;
        s.trim = null;
    }

    /// The place is reached through memory, so its value is not in a local's registers.
    pub fn projected(s: Slot) bool {
        return s.derefs != 0 or s.index != null or s.offset != null;
    }

    const Length = struct {
        word: u32 = 0,
        /// The address of the wide pointer in memory.
        beside: ?V = null,
        trim: ?@FieldType(g.Projection, "subslice") = null,

        pub fn length(l: Length, c: *C) !V {
            if (l.trim) |sub| if (!sub.from_end) return c.b.constU64(sub.to - sub.from);
            const len = if (l.beside) |ptr| try loadWord(c.b, ptr, c.ts.word(), c.ts.word()) else try c.read(l.word);
            return if (l.trim) |sub| c.b.sub(len, try c.b.constU64(@as(u64, sub.from) + sub.to)) else len;
        }
    };

    pub fn length(s: Slot, c: *C) !V {
        const constant = s.trim != null and !s.trim.?.from_end;
        return (Length{
            .word = s.id + 1,
            .beside = if (s.fat != null and !constant) try s.walk(c, s.fat.?) else null,
            .trim = s.trim,
        }).length(c);
    }

    pub fn address(s: Slot, c: *C) !V {
        var base = try s.baseAddress(c);
        if (s.offset) |off| {
            if (off != 0) {
                base = try c.b.add(base, try c.b.constU64(off));
            }
        }
        if (s.trim) |sub| {
            const elem = if (s.index == null) c.ts.get(s.t).slice.elem else s.t;
            base = try c.b.add(
                base,
                try c.b.constU64(@as(u64, sub.from) * (try values.layoutOf(c.ts, c.records, elem)).size),
            );
        }
        return if (s.index) |idx| idx.address(c, base, s.t, s) else base;
    }

    fn baseAddress(s: Slot, c: *C) !V {
        const chain = s.indirect orelse return s.rootAddress(c, s.derefs);
        return s.walk(c, chain.path);
    }

    fn walk(s: Slot, c: *C, path: g.Range) !V {
        const chain = s.indirect.?;
        var ptr = try s.rootAddress(c, chain.before);
        var t = chain.root;
        var variant: ?u32 = null;
        // A slice reached without a load has its length in the local's second word.
        var len: Length = .{ .word = s.id + 1 };
        for (try lower.range(g.Projection, c.body.projections, path)) |proj| switch (proj) {
            .field => |field| {
                const start = try fieldOffset(c, t, variant, field);
                variant = null;
                if (start.dynamic) {
                    ptr = try c.b.add(
                        ptr,
                        try measure.nativeTail(c, try records_api.lookup(c.records, t), start.at, try len.length(c)),
                    );
                } else if (start.at != 0) ptr = try c.b.add(ptr, try c.b.constU64(start.at));
                t = field.ty;
            },
            .deref => {
                len = .{ .beside = ptr };
                ptr = try loadWord(c.b, ptr, 0, c.ts.word());
                t = try pointee(c.ts, t);
            },
            .downcast => |index| variant = index,
            .index, .constant_index => {
                const index = try arrays.Index.of(c, t, proj);
                t = switch (c.ts.get(t)) {
                    inline .array, .slice => |x| x.elem,
                    else => return error.GapIndexProjection,
                };
                ptr = try index.address(c, ptr, t, len);
            },
            .subslice => |sub| if (c.ts.tag(t) == .array) {
                ptr = try c.b.add(ptr, try c.b.constU64(try partOffset(c, t, sub)));
                t = try g.stepType(c.ts, t, proj);
            } else {
                if (len.trim != null) return error.GapSubslice;
                len.trim = sub;
                ptr = try c.b.add(
                    ptr,
                    try c.b.constU64(@as(u64, sub.from) * (try values.layoutOf(
                        c.ts,
                        c.records,
                        c.ts.get(t).slice.elem,
                    )).size),
                );
            },
        };
        return ptr;
    }

    fn rootAddress(s: Slot, c: *C, depth: u32) !V {
        if (depth == 0) {
            if (c.homes) |homes| {
                if (homes[s.id].base != ssa.NONE) return if (s.part) homes[s.id].address(c.b) else homes[s.id].base;
            }
            // A local without bytes has a home only when it is borrowed. An array in it still goes by address, and
            // any aligned one does for a copy of nothing.
            const t = c.body.locals[s.id / lower.stride].ty;
            if (try values.classify(c.ts, c.records, t) != .none) return error.MissingHome;
            return c.b.constU64((try values.layoutOf(c.ts, c.records, t)).alignment);
        }
        var ptr = try c.read(s.id);
        for (1..depth) |_| ptr = try loadWord(c.b, ptr, 0, c.ts.word());
        return ptr;
    }

    pub fn readPair(s: Slot, c: *C) !wide.Pair {
        if (!s.projected()) return .{ .lo = try c.read(s.id), .hi = try c.read(s.id + 1) };
        return loadPair(c.b, try s.address(c), 0, half(c, s.t));
    }

    pub fn writePair(s: Slot, c: *C, pair: wide.Pair) !void {
        if (!s.projected()) {
            try c.write(s.id, pair.lo);
            return c.write(s.id + 1, pair.hi);
        }
        return storePair(c.b, try s.address(c), 0, half(c, s.t), pair);
    }

    fn scalarHome(s: Slot, c: *C) !Home {
        // Only a final static projection can move into the load/store displacement.
        // An index or trim still needs the full address of its containing field.
        if (s.index == null and s.trim == null) {
            return Home.displaced(c, s.t, try s.baseAddress(c), s.offset orelse 0);
        }
        return Home.init(c, s.t, try s.address(c), 0);
    }

    pub fn get(s: Slot, c: *C) !V {
        if (s.record_float) return floats.bits(c.b, try c.read(s.id), floats.kind(s.t).?);
        if (!s.projected()) return c.read(s.id);
        return (try s.scalarHome(c)).load(c.b);
    }

    pub fn put(s: Slot, c: *C, v: V) !void {
        if (s.record_float) return c.write(s.id, try floats.bits(c.b, v, .u64));
        if (!s.projected()) return c.write(s.id, v);
        return (try s.scalarHome(c)).store(c.b, v);
    }
};

fn fieldOffset(
    c: *C,
    t: ty.Ty,
    variant: ?u32,
    field: @FieldType(g.Projection, "field"),
) !struct { at: u32, dynamic: bool } {
    if (!records_api.nominal(c.ts, t) and c.ts.tag(t) != .tuple) return error.GapProjection;
    const record = try records_api.lookup(c.records, t);
    const start: records_api.Record.Start = if (record.enumeration) |e|
        .{ .at = try e.fieldOffset(variant, field), .dynamic = false }
    else
        try record.offset(field);
    return .{ .at = math.cast(u32, start.at) orelse return error.FieldOffsetOverflow, .dynamic = start.dynamic };
}

fn ensureHomes(c: *C, a: std.mem.Allocator) ![]Home {
    if (c.homes == null) {
        const homes = try a.alloc(Home, c.body.locals.len * lower.stride);
        @memset(homes, .{});
        c.homes = homes;
    }
    return c.homes.?;
}

/// Load addresses once in the prologue. A borrow may survive this frame, so even a
/// scalar or a zero-sized binding needs the host's address from its first use.
pub fn bindSlots(c: *C, table: V, slots: []const ?u32) !void {
    if (slots.len != c.body.locals.len) return error.InvalidBody;
    const homes = try ensureHomes(c, c.b.allocator);
    for (slots, c.body.locals, 0..) |slot, local, i| {
        const index = slot orelse continue;
        if (i <= c.body.args) return error.InvalidLocal;
        const ptr = try c.b.add(table, try c.b.constU64(@as(u64, index) * 8));
        const base = try c.b.load64(ptr, 0);
        const id: u32 = @intCast(i * lower.stride);
        if (try values.inMemory(c.ts, c.records, local.ty)) {
            homes[id].base = base;
        } else try scalarHomes(c, homes, id, local.ty, base);
    }
}

/// The result or an argument lies in memory that the caller made for it.
pub fn given(c: *C, local: usize, at: V) !void {
    std.debug.assert(local <= c.body.args);
    (try ensureHomes(c, c.b.allocator))[local * lower.stride].base = at;
}

/// Gives each other local that needs an address its home.
pub fn reserve(c: *C, a: std.mem.Allocator, glue: ?*const dispatch.Table) !void {
    for (c.body.locals, 0..) |local, i| {
        if (!try values.inMemory(c.ts, c.records, local.ty)) continue;
        const homes = try ensureHomes(c, a);
        if (homes[i * lower.stride].base != ssa.NONE) continue;
        const root = if (c.sharing) |roots| roots[i] else i;
        // The first local with a place is the one that the others have it from.
        std.debug.assert(root <= i);
        const base = if (root == i)
            try values.reserve(c, try values.layoutOf(c.ts, c.records, local.ty))
        else
            homes[root * lower.stride].base;
        std.debug.assert(base != ssa.NONE);
        homes[i * lower.stride].base = base;
    }
    for (c.body.statements) |stmt| {
        if (stmt != .assign) continue;
        const p = switch (stmt.assign.value) {
            inline .raw_ref, .ref => |r| r.place,
            else => continue,
        };
        try reservePlace(c, a, p);
    }
    for (c.body.blocks) |block| {
        if (block.terminator == .drop) {
            const p = block.terminator.drop.place;
            const s = try Slot.of(c, p);
            if (try dispatch.resolve(glue, s.t, block.terminator.drop) != .trivial) try reservePlace(c, a, p);
        }
    }
}

fn reservePlace(c: *C, a: std.mem.Allocator, p: g.Place) !void {
    const s = try Slot.of(c, p);
    if (s.derefs != 0) return;
    const homes = try ensureHomes(c, a);

    const id = @backingInt(p.local) * lower.stride;
    if (homes[id].base != ssa.NONE) return;
    const t = c.body.locals[@backingInt(p.local)].ty;
    try scalarHomes(c, homes, id, t, null);
}

fn scalarHomes(c: *C, homes: []Home, id: u32, t: ty.Ty, supplied: ?V) !void {
    if (c.ts.tag(t) == .fn_def or values.empty(t)) {
        // Even a zero-sized borrow requires a non-null address.
        homes[id].base = supplied orelse try c.b.stackAlloc(1, 1);
    } else if (lower.wide(c.ts, t) or slices.fat(c.ts, c.records, t)) {
        const size = half(c, t);
        const base = supplied orelse try c.b.stackAlloc(2 * size, if (lower.wide(c.ts, t)) 16 else size);
        homes[id] = .{ .base = base, .size = size };
        homes[id + 1] = .{ .base = base, .size = size, .offset = size };
    } else if (records_api.nominal(c.ts, t)) {
        const info = try records_api.lookup(c.records, t);
        if (info.emptyRecord()) {
            homes[id].base = supplied orelse try c.b.stackAlloc(1, info.info.alignment);
            return;
        }
        if (info.enumeration) |e| {
            const base = supplied orelse try values.reserve(c, e.info.extent());
            homes[id] = e.wordHome(base, 0);
            if (e.words() == 2) homes[id + 1] = e.wordHome(base, 1);
            return;
        }
        const rec = try records_api.pair(c.ts, c.records, t);
        const base = supplied orelse try c.b.stackAlloc(@intCast(rec.info.size), rec.info.alignment);
        for (0..rec.fields.len) |i| homes[id + i] = try records_api.fieldHome(c, rec, base, i);
    } else if (c.ts.tag(t) == .tuple) {
        const fields = c.ts.items(c.ts.get(t).tuple.elems);
        if (fields.len != 2) return error.GapTupleHome;
        // Only the record knows the order of the fields in memory: one with a niche goes first.
        const info = (try records_api.lookup(c.records, t)).info;
        const ptr = supplied orelse try c.b.stackAlloc(@intCast(info.size), info.alignment);
        for (fields, info.offsets, homes[id..][0..2]) |field, offset, *home| {
            home.* = try Home.init(c, field.term(), ptr, @intCast(offset));
        }
    } else {
        const size = try width(c.ts, t, c.records);
        homes[id] = try Home.init(c, t, supplied orelse try c.b.stackAlloc(size, size), 0);
    }
}

/// The address that `tag` makes of a place. A reference points somewhere, a raw pointer need not.
pub fn pointing(c: *C, tag: std.meta.Tag(g.Rvalue), address: V) !V {
    return if (tag == .ref) c.b.know(address, .{ .nonzero = true }) else address;
}

pub fn assign(c: *C, dest: Slot, r: g.Rvalue) !void {
    try thinWith(c.ts, dest.t, c.records);
    const v = switch (r) {
        .thread_local => |def| try lower.constants.threadAddress(c, dest.t, def),
        inline .binary, .unchecked => |op| if (op.op == .offset)
            try arrays.offsetPointer(c, dest.t, op.lhs, op.rhs)
        else
            return error.GapPointerRvalue,
        // The word of an object beside its address is a pointer too.
        .unary => |x| if (x.op == .ptr_metadata)
            try slices.metadata(c, dest.t, x.value)
        else
            return error.GapPointerRvalue,
        .use => |op| blk: {
            if (!try interchangeable(c.ts, try c.operandType(op), dest.t)) return error.PointerTypeMismatch;
            break :blk try c.operand(op);
        },
        inline .ref, .raw_ref => |x, tag| blk: {
            const src = try Slot.of(c, x.place);
            if (try pointee(c.ts, dest.t) != src.t) return error.PointerTypeMismatch;
            break :blk try pointing(c, tag, try src.address(c));
        },
        .cast => |x| blk: {
            const src = try c.operandType(x.value);
            if (x.kind == .reify_fn) {
                if (c.ts.tag(src) != .fn_def or c.ts.tag(dest.t) != .fn_ptr) return error.GapFunctionItem;
                try lower.calls.checkItem(x.value);
                const instance = (c.instances orelse return error.GapInstance).get(src) orelse return error.GapInstance;
                // A foreign declaration is unsafe, and the function that defines its symbol need not be.
                const to = c.ts.get(try @import("../types/fold.zig").called(c.ts, dest.t)).sig;
                const from = instance.signature.get(c.ts);
                if (!try interchangeable(c.ts, to.tys, from.tys) or
                    to.abi != from.abi or
                    to.flags.variadic != from.flags.variadic)
                {
                    return error.CallSignatureMismatch;
                }
                break :blk try dispatch.pointer(c, src);
            }
            if (x.kind == .with_exposed_provenance) {
                const n = if (lower.wide(c.ts, src))
                    (try c.pair(x.value)).lo
                else
                    try (try c.integer(x.value)).extend(c.b, try c.operand(x.value));
                break :blk if (c.ts.word() == 4) try c.b.bitAnd(n, try c.b.constU64(math.maxInt(u32))) else n;
            }
            if (x.kind != .ptr_to_ptr and x.kind != .fn_ptr_to_ptr and x.kind != .unsafe_fn) {
                return error.GapPointerCast;
            }
            if (x.kind == .ptr_to_ptr and slices.fat(c.ts, c.records, src)) break :blk (try slices.pair(c, x.value)).lo;
            try thinWith(c.ts, src, c.records);
            break :blk try c.operand(x.value);
        },
        else => return error.GapPointerRvalue,
    };
    try dest.put(c, try floats.bits(c.b, v, .u64));
}

test "rust.code stores through mutable borrows update the original scalar" {
    const native = @import("native_test.zig");
    const global = try testing.allocator.create(ty.Global);
    defer testing.allocator.destroy(global);
    try global.init(testing.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]ty.Prim{ .u8, .u16, .u32, .u64, .f32, .f64 }) |p| {
        var body = try native.parse(a, "2 u64 u64 u64 u64; 3 copy 1; 3 copy 2; 0 copy 1; ret");
        const locals = try a.dupe(g.LocalInfo, body.locals);
        for (locals[0..3]) |*l| l.ty = ty.Ty.prim(p);
        locals[3].ty = try ts.make(.{ .ref = .{ .ty = locals[1].ty, .region = .re_erased, .mutability = .mut } });
        body.locals = locals;
        const statements = try a.dupe(g.Statement, body.statements);
        body.statements = statements;
        statements[0].assign.value = .{ .ref = .{
            .kind = .mutable,
            .region = .erased,
            .place = .of(@fromBackingInt(1)),
        } };
        statements[1].assign.place.path.len = 1;
        body.projections = &.{.deref};
        try native.runCases(ts, &body, false);
        statements[2].assign.value.use.copy = statements[1].assign.place;
        try native.runCases(ts, &body, false);
    }
}

test "rust.code addressable wide limbs alias through load and store" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    for ([_][]const u8{ "i128", "u128" }) |wide_name| {
        const text = try std.fmt.allocPrint(
            a,
            "2 u64 u64 u64 {s} {s} u64; 3 cast 1; 4 cast 2; 5 copy 3; 5 mul 5 4; 3 shr 3 2; 0 cast 3; ret",
            .{ wide_name, wide_name },
        );
        var body = try native.parse(a, text);
        const locals = try a.dupe(g.LocalInfo, body.locals);
        body.locals = locals;
        locals[5].ty = try ts.make(.{ .ptr = .{ .mutability = .mut, .ty = locals[3].ty } });
        const st = try a.dupe(g.Statement, body.statements);
        body.statements = st;
        st[2].assign.value = .{ .raw_ref = .{ .mutability = .mut, .place = .of(@fromBackingInt(3)) } };
        body.projections = &.{.deref};
        st[3].assign.place.path.len = 1;
        st[3].assign.value.binary.lhs.copy.path.len = 1;
        try native.runCases(ts, &body, false);
    }
}

test "rust.code scalar fields retain static displacements without truncating large offsets" {
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    var b = try B.init(a, "displacement", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const base = try b.param(0);
    var homes = [_]Home{.{ .base = base }};
    const body = try @import("native_test.zig").parse(a, "0 u64; ret");
    var c: C = .{
        .ts = .{ .global = global },
        .body = &body,
        .b = &b,
        .direct = null,
        .homes = &homes,
        .exception = 0,
        .next_var = 1,
    };
    for ([_]u64{ 0, 1, 4, 8, math.maxInt(i32), 1 << 31, 1 << 32 }) |off| {
        const home = if (math.cast(u32, off)) |small|
            try (Slot{ .id = 0, .t = .prim(.f32), .offset = small }).scalarHome(&c)
        else
            try Home.displaced(&c, .prim(.f32), base, off);
        if (off <= math.maxInt(i32)) {
            try t.expectEqual(base, home.base);
            try t.expectEqual(off, home.offset);
        } else {
            const add = b.insts.get(home.base);
            try t.expectEqual(.add, add.op);
            try t.expectEqual(base, add.lhs);
            try t.expectEqual(off, b.constantOf(add.rhs).?);
            try t.expectEqual(0, home.offset);
        }
    }
}
