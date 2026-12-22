//! Bind relocatable addresses once per module. Offsets survive growth of
//! the rodata column and both native back ends already relocate str_ptr.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig");
const places = @import("places.zig");
const slices = @import("slices.zig");
const floats = @import("floats.zig");
const eval = @import("eval.zig");
const memory = @import("memory.zig");
const A = std.mem.Allocator;
const Data = struct { offset: u32, len: u32, alignment: u32 };
const Literal = @FieldType(@FieldType(g.Constant, "value"), "bytes");
const Item = @FieldType(@FieldType(g.Constant, "value"), "item");
const Scalar = struct { t: ty.Ty, bits: u128 };

pub const Pool = struct {
    module: *ssa.Module,
    allocator: A,
    statics: std.AutoHashMapUnmanaged(ids.Def, Data) = .empty,
    literals: std.AutoHashMapUnmanaged(Literal, Data) = .empty,
    items: std.AutoHashMapUnmanaged(Item, Scalar) = .empty,

    pub fn deinit(pool: *Pool) void {
        pool.statics.deinit(pool.allocator);
        pool.literals.deinit(pool.allocator);
        pool.items.deinit(pool.allocator);
    }
    fn append(pool: *Pool, bytes: []const u8, alignment: u32) !Data {
        if (!std.math.isPowerOfTwo(alignment) or alignment > 16) return error.GapStaticAlignment;
        const start = std.mem.alignForward(u64, pool.module.rodata.items.len, alignment);
        if (start > std.math.maxInt(u32) or @max(bytes.len, 1) > std.math.maxInt(u32) - start) return error.RodataTooLarge;
        const off = try pool.module.addAlignedRodata(pool.allocator, if (bytes.len == 0) &.{0} else bytes, alignment);
        return .{ .offset = off, .len = @intCast(bytes.len), .alignment = alignment };
    }
    pub fn immutable(pool: *Pool, def: ids.Def, bytes: []const u8, alignment: u32) !void {
        if (pool.statics.contains(def)) return error.DuplicateStatic;
        try pool.statics.ensureUnusedCapacity(pool.allocator, 1);
        pool.statics.putAssumeCapacity(def, try pool.append(bytes, alignment));
    }
    pub fn literal(pool: *Pool, key: Literal, bytes: []const u8) !void {
        if (pool.literals.contains(key)) return error.DuplicateLiteral;
        if (key.kind == .str and !std.unicode.utf8ValidateSlice(bytes)) return error.InvalidUtf8;
        if (key.kind == .c_str and (bytes.len == 0 or bytes[bytes.len - 1] != 0 or std.mem.indexOfScalar(u8, bytes[0 .. bytes.len - 1], 0) != null)) return error.InvalidCString;
        try pool.literals.ensureUnusedCapacity(pool.allocator, 1);
        pool.literals.putAssumeCapacity(key, try pool.append(bytes, 1));
    }
    pub fn scalar(pool: *Pool, key: Item, t: ty.Ty, value: u128) !void {
        if (pool.items.contains(key)) return error.DuplicateConstant;
        try pool.items.put(pool.allocator, key, .{ .t = t, .bits = value });
    }
};

fn data(pool: ?*const Pool, k: g.Constant) !Data {
    const p = pool orelse return error.GapConstantPool;
    return switch (k.value) {
        .static => |def| p.statics.get(def) orelse error.GapStatic,
        .bytes => |key| p.literals.get(key) orelse error.GapLiteral,
        else => error.GapAddressConstant,
    };
}

pub fn bits(ts: ty.Types, pool: ?*const Pool, k: g.Constant) !u128 {
    switch (k.value) {
        .term => |term| {
            if (ts.tag(term) != .ct_int) return error.GapConstantTerm;
            const n = ts.get(term).ct_int;
            if (floats.kind(k.ty) != null) return error.GapFloatConstant;
            return @as(u128, n.w0) | @as(u128, n.w1) << 32 | @as(u128, n.w2) << 64 | @as(u128, n.w3) << 96;
        },
        .item => |key| {
            const p = pool orelse return error.GapConstantPool;
            const v = p.items.get(key) orelse return error.GapConstantItem;
            if (v.t != k.ty) return error.ConstantTypeMismatch;
            return v.bits;
        },
        else => return error.GapConstant,
    }
}

pub fn operand(c: *lower.Context, k: g.Constant) !ssa.ValueId {
    if (places.pointer(c.ts, k.ty)) {
        try places.thin(c.ts, k.ty);
        const d = try data(c.pool, k);
        return c.b.reinterpret(try c.b.strPtr(d.offset, d.len), .u64);
    }
    const v = try bits(c.ts, c.pool, k);
    if (floats.kind(k.ty)) |f| return c.b.reinterpret(try c.b.constU64(@truncate(v)), f);
    const int = try lower.Integer.of(c.ts, k.ty);
    return c.b.constU64(@as(u64, @truncate(v)) & int.mask());
}

pub fn literalSlice(c: *lower.Context, k: g.Constant) !@import("wide.zig").Pair {
    if (k.value != .bytes or k.value.bytes.kind != .str or try places.pointee(c.ts, k.ty) != ty.Ty.prim(.str)) return error.GapSliceConstant;
    const d = try data(c.pool, k);
    return .{ .lo = try c.b.reinterpret(try c.b.strPtr(d.offset, d.len), .u64), .hi = try c.b.constU64(d.len) };
}

pub const Loaded = struct {
    pool: ?*const Pool,
    pointers: std.AutoHashMapUnmanaged(u32, memory.Pointer) = .empty,

    pub fn assign(state: *Loaded, frame: *eval.Frame, dst: eval.Slot, k: g.Constant) !void {
        if (dst.t != k.ty) return error.ConstantTypeMismatch;
        const d = try data(state.pool, k);
        const entry = try state.pointers.getOrPut(frame.a, d.offset);
        if (!entry.found_existing) {
            const bytes = state.pool.?.module.rodata.items[d.offset..][0..d.len];
            entry.value_ptr.* = try frame.mem.immutable(frame.a, bytes, d.alignment);
        }
        try frame.mem.writePointer(dst.address, 8, entry.value_ptr.*);
        if (slices.fat(frame.ts, k.ty)) {
            if (k.value != .bytes or k.value.bytes.kind != .str or try places.pointee(frame.ts, k.ty) != ty.Ty.prim(.str)) return error.GapSliceConstant;
            try frame.mem.write(try frame.mem.offset(dst.address, 8), 8, 8, d.len);
        }
    }
};

test "rust.code immutable static and string addresses relocate with the image" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var module: ssa.Module = .{};
    var pool = Pool{ .allocator = a, .module = &module };
    defer pool.deinit();
    const def = ids.Def.fromRaw(3);
    const key: Literal = .{ .text = @fromBackingInt(1), .kind = .str };
    const item: Item = .{ .def = .fromRaw(1), .args = .no_args };
    const word = ty.Ty.prim(.u64);
    const text = "three";
    const initial: u64 = 0xabcde992b303c6e0;
    try pool.literal(key, text);
    try pool.immutable(def, std.mem.asBytes(&initial), 8);
    try pool.scalar(item, word, 0xbce1);
    var body = try native.parse(a, "1 u64 u64 u64 u64 usize u64; 2 copy 1; 3 copy 1; 4 copy 3; 5 cast 4; 0 add 1 2; 0 add 0 5; 0 bit_xor 0 1; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[2].ty = try ts.make(.{ .ref = .{ .ty = word, .region = .re_erased, .mutability = .not } });
    locals[3].ty = try ts.make(.{ .ref = .{ .ty = .prim(.str), .region = .re_erased, .mutability = .not } });
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    stmts[0].assign.value.use = .{ .constant = .{ .ty = locals[2].ty, .value = .{ .static = def } } };
    stmts[1].assign.value.use = .{ .constant = .{ .ty = locals[3].ty, .value = .{ .bytes = key } } };
    stmts[2].assign.value = .{ .unary = .{ .op = .ptr_metadata, .value = .{ .copy = .of(@fromBackingInt(3)) } } };
    stmts[4].assign.value.binary.rhs.copy.path.len = 1;
    stmts[6].assign.value.binary.rhs = .{ .constant = .{ .ty = word, .value = .{ .item = item } } };
    body.projections = &.{.deref};
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .pool = &pool }));
    var code = try native.publish(a, &module);
    defer code.deinit();
    const run = try code.getFn(*const fn (u64) callconv(.c) u64, id);
    var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer scratch.deinit();
    var random = std.Random.DefaultPrng.init(9203);
    const rng = random.random();
    for (0..2048) |_| {
        defer _ = scratch.reset(.retain_capacity);
        const x = rng.int(u64);
        const expected = try eval.program(scratch.allocator(), ts, &body, &.{x}, &.{}, 100, .{ .pool = &pool });
        try std.testing.expectEqual(@as(u128, (x +% initial +% text.len) ^ 0xbce1), expected);
        try std.testing.expectEqual(expected, @as(u128, run(x)));
    }
}
