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
pub const Data = struct { offset: u32, len: u32, alignment: u32, writable: bool = false };
const Literal = @FieldType(@FieldType(g.Constant, "value"), "bytes");
const Item = @FieldType(@FieldType(g.Constant, "value"), "item");
const Scalar = struct { t: ty.Ty, bits: u128 };

/// What a caller location points at. An origin does not name its crate.
pub const Site = struct { crate: u32, origin: @FieldType(g.BlockInfo, "origin") };

const ThreadLocal = struct { resolver: ssa.FnId, t: ty.Ty, initial: u128 };

pub const Pool = struct {
    threads: std.AutoHashMapUnmanaged(ids.Def, ThreadLocal) = .empty,
    module: *ssa.Module,
    allocator: A,
    statics: std.AutoHashMapUnmanaged(ids.Def, Data) = .empty,
    literals: std.AutoHashMapUnmanaged(Literal, Data) = .empty,
    items: std.AutoHashMapUnmanaged(Item, Scalar) = .empty,
    locations: std.AutoHashMapUnmanaged(Site, Data) = .empty,

    pub fn deinit(pool: *Pool) void {
        pool.threads.deinit(pool.allocator);
        pool.statics.deinit(pool.allocator);
        pool.literals.deinit(pool.allocator);
        pool.items.deinit(pool.allocator);
        pool.locations.deinit(pool.allocator);
    }
    pub fn append(pool: *Pool, bytes: []const u8, alignment: u32) !Data {
        if (alignment == 0 or !std.math.isPowerOfTwo(alignment) or alignment > 16) return error.GapStaticAlignment;
        const start = std.mem.alignForward(u64, pool.module.rodata.items.len, alignment);
        if (start > std.math.maxInt(u32) or @max(bytes.len, 1) > std.math.maxInt(u32) - start) return error.RodataTooLarge;
        const off = try pool.module.addAlignedRodata(pool.allocator, if (bytes.len == 0) &.{0} else bytes, alignment);
        return .{ .offset = off, .len = @intCast(bytes.len), .alignment = alignment };
    }
    pub fn mutable(pool: *Pool, def: ids.Def, bytes: []const u8, alignment: u32) !void {
        if (pool.statics.contains(def) or pool.threads.contains(def)) return error.DuplicateStatic;
        try pool.statics.ensureUnusedCapacity(pool.allocator, 1);
        const offset = try pool.module.addGlobal(pool.allocator, if (bytes.len == 0) &.{0} else bytes, alignment);
        pool.statics.putAssumeCapacity(def, .{ .offset = offset, .len = @intCast(bytes.len), .alignment = alignment, .writable = true });
    }
    /// Bytes that hold addresses. The slots ascend.
    pub fn linked(pool: *Pool, bytes: []const u8, alignment: u32, slots: []const ssa.DataPointer) !Data {
        const offset = try pool.module.addGlobal(pool.allocator, bytes, @max(alignment, 8));
        for (slots) |slot| {
            if (slot.at > bytes.len) return error.InvalidDataPointer;
            try pool.module.addDataPointer(pool.allocator, .{ .at = offset + slot.at, .target = slot.target });
        }
        return .{ .offset = offset, .len = @intCast(bytes.len), .alignment = alignment, .writable = true };
    }
    pub fn immutable(pool: *Pool, def: ids.Def, bytes: []const u8, alignment: u32) !void {
        if (pool.statics.contains(def) or pool.threads.contains(def)) return error.DuplicateStatic;
        try pool.statics.ensureUnusedCapacity(pool.allocator, 1);
        pool.statics.putAssumeCapacity(def, try pool.append(bytes, alignment));
    }
    // The resolver runs at every access. Its address result must never
    // be folded into shared module data, even after the first lookup.
    pub fn threadLocal(pool: *Pool, def: ids.Def, t: ty.Ty, initial: u128, resolver: ssa.FnId) !void {
        if (pool.statics.contains(def) or pool.threads.contains(def)) return error.DuplicateStatic;
        if (resolver >= pool.module.functions.items.len) return error.InvalidTlsResolver;
        const sig = pool.module.functions.items[resolver].signature();
        if (sig.params.len != 0 or sig.result != .ptr) return error.InvalidTlsResolver;
        try pool.threads.put(pool.allocator, def, .{ .resolver = resolver, .t = t, .initial = initial });
    }
    pub fn literal(pool: *Pool, key: Literal, bytes: []const u8) !void {
        if (pool.literals.contains(key)) return error.DuplicateLiteral;
        if (key.kind == .str and !std.unicode.utf8ValidateSlice(bytes)) return error.InvalidUtf8;
        if (key.kind == .c_str and (bytes.len == 0 or bytes[bytes.len - 1] != 0 or std.mem.indexOfScalar(u8, bytes[0 .. bytes.len - 1], 0) != null)) return error.InvalidCString;
        try pool.literals.ensureUnusedCapacity(pool.allocator, 1);
        pool.literals.putAssumeCapacity(key, try pool.append(bytes, 1));
    }
    /// Sites may share data. The data is a whole `core::panic::Location`.
    pub fn locate(pool: *Pool, site: Site, at: Data) !void {
        const slot = try pool.locations.getOrPut(pool.allocator, site);
        if (slot.found_existing and !std.meta.eql(slot.value_ptr.*, at)) return error.DuplicateLocation;
        slot.value_ptr.* = at;
    }
    pub fn scalar(pool: *Pool, key: Item, t: ty.Ty, value: u128) !void {
        if (pool.items.contains(key)) return error.DuplicateConstant;
        try pool.items.put(pool.allocator, key, .{ .t = t, .bits = value });
    }
};

pub fn located(pool: ?*const Pool, site: Site) !Data {
    return (pool orelse return error.GapCallerLocation).locations.get(site) orelse error.GapCallerLocation;
}

pub fn address(b: *ssa.SsaBuilder, d: Data) !ssa.ValueId {
    return b.reinterpret(if (d.writable) try b.globalAddr(d.offset) else try b.strPtr(d.offset, d.len), .u64);
}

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
        try places.thinWith(c.ts, k.ty, c.records);
        return address(c.b, try data(c.pool, k));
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

fn threadInfo(pool: ?*const Pool, ts: ty.Types, t: ty.Ty, def: ids.Def) !ThreadLocal {
    const p = pool orelse return error.GapThreadLocal;
    const info = p.threads.get(def) orelse return error.GapThreadLocal;
    if (try places.pointee(ts, t) != info.t) return error.PointerTypeMismatch;
    if (ts.tag(info.t) != .prim) return error.GapThreadLocalType;
    const size = @import("../layout/mod.zig").primitive(ts.get(info.t).prim).size;
    if (size == 0 or size > 16 or info.t == ty.Ty.prim(.str)) return error.GapThreadLocalType;
    if (size < 16 and info.initial >> @intCast(size * 8) != 0) return error.InvalidThreadInitializer;
    return info;
}

pub fn threadAddress(c: *lower.Context, t: ty.Ty, def: ids.Def) !ssa.ValueId {
    const info = try threadInfo(c.pool, c.ts, t, def);
    return c.b.invoke(.{ .direct = info.resolver }, .{ .params = &.{}, .result = .ptr }, &.{});
}

pub const Loaded = struct {
    threads: std.AutoHashMapUnmanaged(ids.Def, memory.Pointer) = .empty,

    pool: ?*const Pool,
    pointers: std.AutoHashMapUnmanaged(u64, memory.Pointer) = .empty,

    pub fn threadAddressEval(state: *Loaded, frame: *eval.Frame, dst: eval.Slot, def: ids.Def) !void {
        const info = try threadInfo(state.pool, frame.ts, dst.t, def);
        const addr = try state.threads.getOrPut(frame.a, def);
        if (!addr.found_existing) {
            const shape = try frame.shape(info.t);
            addr.value_ptr.* = try frame.mem.alloc(frame.a, shape.size, shape.alignment);
            try frame.write(.{ .t = info.t, .address = addr.value_ptr.* }, info.initial);
        }
        try frame.mem.writePointer(dst.address, 8, addr.value_ptr.*);
    }

    pub fn assign(state: *Loaded, frame: *eval.Frame, dst: eval.Slot, k: g.Constant) !void {
        if (dst.t != k.ty) return error.ConstantTypeMismatch;
        const d = try data(state.pool, k);
        const entry = try state.pointers.getOrPut(frame.a, @as(u64, @intFromBool(d.writable)) << 32 | d.offset);
        if (!entry.found_existing) {
            const module = state.pool.?.module;
            const section = if (d.writable) module.globals.items else module.rodata.items;
            entry.value_ptr.* = try frame.mem.initialized(frame.a, section[d.offset..][0..d.len], d.alignment);
            if (!d.writable) try frame.mem.freeze(entry.value_ptr.*);
        }
        try frame.mem.writePointer(dst.address, 8, entry.value_ptr.*);
        if (slices.fat(frame.ts, frame.table, k.ty)) {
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

test "rust.code thread local addresses are stable per thread and per evaluator run" {
    const native = @import("native_test.zig");
    const Lane = struct {
        threadlocal var value: u64 = 17;
        fn resolve() callconv(.c) *u64 {
            return &value;
        }
        const Entry = *const fn (u64) callconv(.c) u64;
        fn worker(run: Entry, out: *[2]u64) void {
            out.* = .{ run(11), run(21) };
        }
    };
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
    var b = try ssa.SsaBuilder.init(a, "resolver", &.{}, .ptr);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    try b.ret(try b.invoke(.{ .indirect = try b.constU64(@intFromPtr(&Lane.resolve)) }, .{ .params = &.{}, .result = .ptr }, &.{}));
    const resolver = try module.addFunction(a, try b.finish());
    const def = ids.Def.fromRaw(3);
    const word = ty.Ty.prim(.u64);
    var body = try native.parse(a, "1 u64 u64 u64 u64; 2 copy 1; 2 add 2 1; 3 copy 1; 0 copy 3; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[2].ty = try ts.make(.{ .ptr = .{ .mutability = .mut, .ty = word } });
    locals[3].ty = locals[2].ty;
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    body.projections = &.{.deref};
    stmts[0].assign.value = .{ .thread_local = def };
    stmts[1].assign.place.path.len = 1;
    stmts[1].assign.value.binary.lhs.copy.path.len = 1;
    stmts[2].assign.value = .{ .thread_local = def };
    stmts[3].assign.value.use.copy.path.len = 1;
    try std.testing.expectError(error.GapThreadLocal, lower.lowerWith(a, ts, &body, .{ .pool = &pool }));
    try pool.threadLocal(def, word, 17, resolver);
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .pool = &pool }));
    var code = try native.publish(a, &module);
    defer code.deinit();
    const run = try code.getFn(Lane.Entry, id);
    Lane.value = 17;
    try std.testing.expectEqual(@as(u64, 22), run(5));
    var result: [2]u64 = undefined;
    const thread = try std.Thread.spawn(.{}, Lane.worker, .{ run, &result });
    thread.join();
    try std.testing.expectEqualSlices(u64, &.{ 28, 49 }, &result);
    try std.testing.expectEqual(@as(u64, 23), run(1));
    var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer scratch.deinit();
    for (0..2048) |i| {
        defer _ = scratch.reset(.retain_capacity);
        Lane.value = 17;
        const expected = try eval.program(scratch.allocator(), ts, &body, &.{i}, &.{}, 64, .{ .pool = &pool });
        try std.testing.expectEqual(expected, @as(u128, run(i)));
    }
}

test "rust.code mutable static aliases share writes within one image" {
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
    const word = ty.Ty.i32;
    var body = try native.parse(a, "1 i32 i32 u64 u64; 2 copy 1; 2 add 2 1; 3 copy 1; 0 copy 3; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[2].ty = try ts.make(.{ .ptr = .{ .mutability = .mut, .ty = word } });
    locals[3].ty = locals[2].ty;
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    body.projections = &.{.deref};
    stmts[0].assign.value = .{ .use = .{ .constant = .{ .ty = locals[2].ty, .value = .{ .static = def } } } };
    stmts[1].assign.place.path.len = 1;
    stmts[1].assign.value.binary.lhs.copy.path.len = 1;
    stmts[2].assign.value = .{ .use = .{ .constant = .{ .ty = locals[2].ty, .value = .{ .static = def } } } };
    stmts[3].assign.value.use.copy.path.len = 1;
    const initial: i32 = 2;
    try pool.mutable(def, std.mem.asBytes(&initial), 4);
    try std.testing.expectError(error.DuplicateStatic, pool.immutable(def, &.{1}, 1));
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .pool = &pool }));
    for (0..2) |_| {
        var code = try native.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64) callconv(.c) u64, id);
        try std.testing.expectEqual(@as(u64, 4), run(2));
        try std.testing.expectEqual(@as(u64, 7), run(3));
        try std.testing.expectEqual(@as(u128, 4), try eval.program(a, ts, &body, &.{2}, &.{}, 64, .{ .pool = &pool }));
    }
}
