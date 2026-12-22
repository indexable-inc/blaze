//! Reserve a home only when a borrow can observe the address. Every use
//! then goes through that same home, including uses before a backedge.
pub const records_api = @import("records.zig");
const slices = @import("slices.zig");
const enums = @import("enums.zig");
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const layout = @import("../layout/mod.zig");
const arrays = @import("arrays.zig");
const lower = @import("lower.zig");
const floats = @import("floats.zig");
const C = lower.Context;
const V = ssa.ValueId;
const B = ssa.SsaBuilder;

pub fn pointer(ts: ty.Types, t: ty.Ty) bool {
    return switch (ts.tag(t)) {
        .ref, .ptr, .fn_ptr => true,
        else => false,
    };
}

pub fn pointee(ts: ty.Types, t: ty.Ty) !ty.Ty {
    return switch (ts.get(t)) {
        inline .ref, .ptr => |p| p.ty,
        else => error.InvalidDeref,
    };
}

pub fn thin(ts: ty.Types, t: ty.Ty) !void {
    return thinWith(ts, t, null);
}
pub fn thinWith(ts: ty.Types, t: ty.Ty, table: ?*const records_api.Table) !void {
    if (ts.tag(t) == .fn_ptr) return;
    const elem = try pointee(ts, t);
    switch (ts.tag(elem)) {
        .prim => if (elem == ty.Ty.prim(.str)) return error.GapMetadata,
        .array, .ptr, .ref, .fn_ptr, .fn_def => {},
        .adt => if ((try records_api.lookup(table, elem)).info.metadata != .none) return error.GapMetadata,
        .tuple => if (elem != ty.Ty.unit) return error.GapTupleMetadata,
        else => return error.GapMetadata,
    }
}

pub fn width(ts: ty.Types, t: ty.Ty) !u8 {
    if (pointer(ts, t)) {
        try thin(ts, t);
        return 8;
    }
    if (floats.kind(t)) |f| return f.byteWidth();
    const int = try lower.Integer.of(ts, t);
    return @max(1, int.bits / 8);
}

pub const Home = struct {
    base: V = ssa.NONE,
    offset: u32 = 0,
    size: u8 = 0,
    float: ?ssa.IrType = null,

    pub fn init(ts: ty.Types, t: ty.Ty, base: V, offset: u32) !Home {
        return .{ .base = base, .offset = offset, .size = try width(ts, t), .float = floats.kind(t) };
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

pub const Slot = struct {
    id: u32,
    t: ty.Ty,
    derefs: u32 = 0,
    // Slot construction also runs during frame planning. Keep the original
    // path so pointer loads occur at the use, after the field offset.
    indirect: ?struct { root: ty.Ty, path: g.Range, before: u32 } = null,
    record_float: bool = false,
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
                if (s.index != null or s.trim != null) return error.GapNestedDeref;
                if (s.indirect) |*chain| {
                    chain.path.len = p.path.start + @as(u32, @intCast(i)) + 1 - chain.path.start;
                    s.offset = null;
                }
                if (slices.fat(c.ts, s.t)) {
                    if (s.derefs != 0) return error.GapNestedSlice;
                } else try thinWith(c.ts, s.t, c.records);
                s.t = try pointee(c.ts, s.t);
                s.derefs += 1;
            },
            .field => |field| {
                if (c.ts.tag(s.t) == .adt) {
                    const record = try records_api.lookup(c.records, s.t);
                    if (record.enumeration) |e| {
                        if (s.derefs != 0) return error.GapNestedEnum;
                        s.id += try e.field(s.variant, field);
                        s.t = field.ty;
                        s.variant = null;
                        continue;
                    }
                    if (record.info.size > 16 or s.derefs != 0) {
                        if (field.index >= record.fields.len or record.fields[field.index] != field.ty) return error.InvalidField;
                        if (s.indirect == null) s.indirect = .{ .root = s.t, .path = .{ .start = p.path.start + @as(u32, @intCast(i)), .len = 0 }, .before = s.derefs };
                        const off = std.math.cast(u32, record.info.offsets[field.index]) orelse return error.FieldOffsetOverflow;
                        s.offset = std.math.add(u32, s.offset orelse 0, off) catch return error.FieldOffsetOverflow;
                        s.t = field.ty;
                        continue;
                    }
                    if (!record.emptyRecord()) _ = try records_api.pair(c.ts, c.records, s.t, false);
                    if (field.index >= record.fields.len or record.fields[field.index] != field.ty) return error.InvalidField;
                    if (!record.emptyRecord()) s.id += field.index;
                    s.t = field.ty;
                    s.record_float = floats.kind(s.t) != null;
                    continue;
                }
                if (s.derefs != 0 or c.ts.tag(s.t) != .tuple) return error.GapProjection;
                const fields = c.ts.items(c.ts.get(s.t).tuple.elems);
                if (fields.len != 2 or field.index >= 2) return error.GapTupleField;
                s.t = fields[field.index].term();
                if (s.t != field.ty) return error.InvalidField;
                if (lower.wide(fields[0].term())) {
                    if (fields[1].term() != ty.Ty.bool) return error.GapNestedPair;
                    s.id += field.index * 2;
                } else {
                    _ = try width(c.ts, s.t);
                    s.id += field.index;
                }
            },
            .index, .constant_index => {
                s.index = try arrays.Index.of(c, s.t, proj);
                s.t = switch (c.ts.get(s.t)) {
                    inline .array, .slice => |a| a.elem,
                    else => return error.GapIndexProjection,
                };
            },
            .subslice => |sub| {
                if (c.ts.tag(s.t) != .slice or s.trim != null or s.derefs != 1) return error.GapSubslice;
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
    pub fn length(s: Slot, c: *C) !V {
        const len = try c.read(s.id + 1);
        if (s.trim) |sub| {
            if (!sub.from_end) return c.b.constU64(sub.to - sub.from);
            return c.b.sub(len, try c.b.constU64(@as(u64, sub.from) + sub.to));
        }
        return len;
    }
    pub fn address(s: Slot, c: *C) !V {
        var base = try s.baseAddress(c);
        if (s.offset) |off| return c.b.add(base, try c.b.constU64(off));
        if (s.trim) |sub| {
            const elem = if (s.index == null) c.ts.get(s.t).slice.elem else s.t;
            base = try c.b.add(base, try c.b.constU64(@as(u64, sub.from) * try width(c.ts, elem)));
        }
        return if (s.index) |idx| idx.address(c, base, s) else base;
    }
    fn baseAddress(s: Slot, c: *C) !V {
        const chain = s.indirect orelse return s.rootAddress(c, s.derefs);
        var ptr = try s.rootAddress(c, chain.before);
        var t = chain.root;
        for (try lower.range(g.Projection, c.body.projections, chain.path)) |proj| switch (proj) {
            .field => |field| {
                const record = try records_api.lookup(c.records, t);
                const off = std.math.cast(u32, record.info.offsets[field.index]) orelse return error.FieldOffsetOverflow;
                if (off != 0) ptr = try c.b.add(ptr, try c.b.constU64(off));
                t = field.ty;
            },
            .deref => {
                ptr = try c.b.load64(ptr, 0);
                t = try pointee(c.ts, t);
            },
            .index, .constant_index, .subslice, .downcast => return error.GapNestedDeref,
        };
        return ptr;
    }
    fn rootAddress(s: Slot, c: *C, depth: u32) !V {
        if (depth == 0) {
            const homes = c.homes orelse return error.MissingHome;
            if (homes[s.id].base == ssa.NONE) return error.MissingHome;
            return homes[s.id].address(c.b);
        }
        var ptr = try c.read(s.id);
        for (1..depth) |_| ptr = try c.b.load64(ptr, 0);
        return ptr;
    }
    pub fn readPair(s: Slot, c: *C) !@import("wide.zig").Pair {
        if (s.derefs == 0 and s.index == null and s.offset == null) return .{ .lo = try c.read(s.id), .hi = try c.read(s.id + 1) };
        const base = try s.address(c);
        return .{ .lo = try c.b.load64(base, 0), .hi = try c.b.load64(base, 8) };
    }
    pub fn writePair(s: Slot, c: *C, pair: @import("wide.zig").Pair) !void {
        if (s.derefs == 0 and s.index == null and s.offset == null) {
            try c.write(s.id, pair.lo);
            return c.write(s.id + 1, pair.hi);
        }
        const base = try s.address(c);
        try c.b.store64(base, pair.lo, 0);
        return c.b.store64(base, pair.hi, 8);
    }
    pub fn get(s: Slot, c: *C) !V {
        if (s.record_float) return floats.bits(c.b, try c.read(s.id), floats.kind(s.t).?);
        if (s.derefs == 0 and s.index == null and s.offset == null) return c.read(s.id);
        return (try Home.init(c.ts, s.t, try s.address(c), 0)).load(c.b);
    }
    pub fn put(s: Slot, c: *C, v: V) !void {
        if (s.record_float) return c.write(s.id, try floats.bits(c.b, v, .u64));
        if (s.derefs == 0 and s.index == null and s.offset == null) return c.write(s.id, v);
        return (try Home.init(c.ts, s.t, try s.address(c), 0)).store(c.b, v);
    }
};

fn ensureHomes(c: *C, a: std.mem.Allocator) ![]Home {
    if (c.homes == null) {
        const homes = try a.alloc(Home, c.body.locals.len * lower.stride);
        @memset(homes, .{});
        c.homes = homes;
    }
    return c.homes.?;
}

pub fn reserve(c: *C, a: std.mem.Allocator, glue: ?*const @import("dispatch.zig").Table) !void {
    for (c.body.locals, 0..) |local, i| {
        if (try records_api.large(c.ts, c.records, local.ty)) {
            const homes = try ensureHomes(c, a);
            homes[i * lower.stride].base = try records_api.local(c, local.ty);
            continue;
        }
        if (c.ts.tag(local.ty) != .array) continue;
        const info = try arrays.shape(c.ts, local.ty);
        if (info.size > std.math.maxInt(u24)) return error.FrameTooLarge;
        const homes = try ensureHomes(c, a);
        homes[i * lower.stride].base = try c.b.stackAlloc(@intCast(info.size), info.alignment);
    }
    for (c.body.statements) |stmt| {
        if (stmt != .assign) continue;
        const p = switch (stmt.assign.value) {
            inline .raw_ref, .ref => |r| r.place,
            else => continue,
        };
        try reservePlace(c, a, p);
    }
    for (c.body.blocks) |block| if (block.terminator == .drop) {
        const p = block.terminator.drop.place;
        const s = try Slot.of(c, p);
        if (try @import("dispatch.zig").resolve(glue, s.t) != .trivial) try reservePlace(c, a, p);
    };
}

fn reservePlace(c: *C, a: std.mem.Allocator, p: g.Place) !void {
    const s = try Slot.of(c, p);
    if (s.derefs != 0) return;
    const homes = try ensureHomes(c, a);

    const id = @backingInt(p.local) * lower.stride;
    if (homes[id].base != ssa.NONE) return;
    const t = c.body.locals[@backingInt(p.local)].ty;
    if (c.ts.tag(t) == .fn_def or t == ty.Ty.unit) {
        // Even a zero-sized borrow requires a non-null address.
        homes[id].base = try c.b.stackAlloc(1, 1);
    } else if (lower.wide(t) or slices.fat(c.ts, t)) {
        const base = try c.b.stackAlloc(16, if (lower.wide(t)) 16 else 8);
        homes[id] = .{ .base = base, .size = 8 };
        homes[id + 1] = .{ .base = base, .size = 8, .offset = 8 };
    } else if (c.ts.tag(t) == .adt) {
        const info = try records_api.lookup(c.records, t);
        if (info.emptyRecord()) {
            homes[id].base = try c.b.stackAlloc(1, info.info.alignment);
            return;
        }
        const rec = try records_api.pair(c.ts, c.records, t, false);
        const base = try c.b.stackAlloc(@intCast(rec.info.size), rec.info.alignment);
        for (0..rec.fields.len) |i| homes[id + i] = try records_api.fieldHome(c, rec, base, i);
    } else if (c.ts.tag(t) == .tuple) {
        const fields = c.ts.items(c.ts.get(t).tuple.elems);
        if (fields.len != 2) return error.GapTupleHome;
        var info: [2]layout.Layout = undefined;
        for (fields, 0..) |field, i| {
            const size = try width(c.ts, field.term());
            info[i] = if (c.ts.tag(field.term()) == .prim) layout.primitive(c.ts.get(field.term()).prim) else .{ .size = size, .alignment = size, .class = .scalar };
        }
        var buf: [256]u8 align(16) = undefined;
        var fixed = std.heap.FixedBufferAllocator.init(&buf);
        const record = try layout.record(fixed.allocator(), &info, .{});
        const ptr = try c.b.stackAlloc(@intCast(record.size), record.alignment);
        for (fields, 0..) |field, i| homes[id + i] = try Home.init(c.ts, field.term(), ptr, @intCast(record.offsets[i]));
    } else {
        const size = try width(c.ts, t);
        homes[id] = try Home.init(c.ts, t, try c.b.stackAlloc(size, size), 0);
    }
}

pub fn assign(c: *C, dest: Slot, r: g.Rvalue) !void {
    try thinWith(c.ts, dest.t, c.records);
    const v = switch (r) {
        .thread_local => |def| try lower.constants.threadAddress(c, dest.t, def),
        inline .binary, .unchecked => |op| if (op.op == .offset) try arrays.offsetPointer(c, dest.t, op.lhs, op.rhs) else return error.GapPointerRvalue,
        .use => |op| blk: {
            if (try c.operandType(op) != dest.t) return error.PointerTypeMismatch;
            break :blk try c.operand(op);
        },
        inline .ref, .raw_ref => |x| blk: {
            const src = try Slot.of(c, x.place);
            if (try pointee(c.ts, dest.t) != src.t) return error.PointerTypeMismatch;
            break :blk try src.address(c);
        },
        .cast => |x| blk: {
            const src = try c.operandType(x.value);
            if (x.kind == .reify_fn) {
                if (c.ts.tag(src) != .fn_def or c.ts.tag(dest.t) != .fn_ptr) return error.GapFunctionItem;
                try lower.calls.checkItem(x.value);
                const map = c.instances orelse return error.GapInstance;
                const instance = map.get(src) orelse return error.GapInstance;
                if (c.ts.get(dest.t).fn_ptr.sig != instance.signature) return error.CallSignatureMismatch;
                break :blk try c.b.fnPtr(instance.id);
            }
            if (x.kind != .ptr_to_ptr and x.kind != .fn_ptr_to_ptr and x.kind != .unsafe_fn) return error.GapPointerCast;
            if (x.kind == .ptr_to_ptr and slices.fat(c.ts, src)) break :blk (try (try slices.source(c, x.value)).readPair(c)).lo;
            try thinWith(c.ts, src, c.records);
            break :blk try c.operand(x.value);
        },
        else => return error.GapPointerRvalue,
    };
    try dest.put(c, try floats.bits(c.b, v, .u64));
}

const native = @import("native_test.zig");
test "rust.code stores through mutable borrows update the original scalar" {
    const global = try std.testing.allocator.create(ty.Global);
    defer std.testing.allocator.destroy(global);
    try global.init(std.testing.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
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
        statements[0].assign.value = .{ .ref = .{ .kind = .mutable, .region = .erased, .place = .of(@fromBackingInt(1)) } };
        statements[1].assign.place.path.len = 1;
        body.projections = &.{.deref};
        try native.runCases(ts, &body, false);
        statements[2].assign.value.use.copy = statements[1].assign.place;
        try native.runCases(ts, &body, false);
    }
}

test "rust.code addressable wide limbs alias through load and store" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    for ([_][]const u8{ "i128", "u128" }) |wide_name| {
        const text = try std.fmt.allocPrint(a, "2 u64 u64 u64 {s} {s} u64; 3 cast 1; 4 cast 2; 5 copy 3; 5 mul 5 4; 3 shr 3 2; 0 cast 3; ret", .{ wide_name, wide_name });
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
