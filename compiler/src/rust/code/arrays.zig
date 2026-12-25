const std = @import("std");
const interchangeable = @import("../types/relate.zig").interchangeable;
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const layout = @import("../layout/mod.zig");
const lower = @import("lower.zig");
const places = @import("places.zig");
const values = @import("values.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const C = lower.Context;
const V = ssa.ValueId;
pub const length = @import("../layout/query.zig").length;
const heap = std.heap;
const math = std.math;
const testing = std.testing;

pub fn shape(ts: ty.Types, table: ?*const places.records_api.Table, t: ty.Ty) anyerror!layout.Extent {
    const arr = ts.get(t).array;
    return (try values.layoutOf(ts, table, arr.elem)).times(try length(ts, arr.len));
}

/// The widest load whose multiples fill `size`.
pub fn unitOf(size: u64) u8 {
    return if (size % 8 == 0) 8 else if (size % 4 == 0) 4 else if (size % 2 == 0) 2 else 1;
}

pub const Index = union(enum) {
    dynamic: g.Local,
    from_end: u32,
    fixed: u64,

    pub fn of(c: *C, t: ty.Ty, p: g.Projection) !Index {
        if (c.ts.tag(t) == .slice) {
            if (p == .constant_index) {
                const ci = p.constant_index;
                if (ci.from_end and ci.offset == 0) return error.InvalidIndex;
                return if (ci.from_end) .{ .from_end = ci.offset } else .{ .fixed = ci.offset };
            }
        } else if (c.ts.tag(t) != .array) return error.GapIndexProjection;
        switch (p) {
            .index => |local| {
                if (@backingInt(local) >= c.body.locals.len or
                    c.body.locals[@backingInt(local)].ty != ty.Ty.prim(.usize))
                {
                    return error.InvalidIndex;
                }
                return .{ .dynamic = local };
            },
            .constant_index => |idx| {
                const n = try length(c.ts, c.ts.get(t).array.len);
                if (idx.min_len > n or idx.offset > n) return error.InvalidIndex;
                const off = if (idx.from_end) n - idx.offset else idx.offset;
                if (off >= n) return error.InvalidIndex;
                return .{ .fixed = off };
            },
            else => return error.InvalidIndex,
        }
    }

    /// `len` is the length of the slice, which only an index from its end reads.
    pub fn address(index: Index, c: *C, base: V, elem: ty.Ty, len: anytype) !V {
        const i = switch (index) {
            .from_end => |n| try c.b.sub(try len.length(c), try c.b.constU64(n)),
            .fixed => |i| try c.b.constU64(i),
            .dynamic => |l| try c.read(@backingInt(l) * lower.stride),
        };
        const size = (try values.layoutOf(c.ts, c.records, elem)).size;
        return c.b.add(base, if (size == 1) i else try c.b.mul(i, try c.b.constU64(size)));
    }
};

/// Assignment evaluates the RHS into a fresh local before computing the
/// destination. Forward its only use when the local dies in this block.
pub fn forward(c: *C, tmp: g.Local, rest: []const g.Statement) !bool {
    if (rest.len < 3 or rest[0] != .assign or rest[1] != .assign) return false;
    const first = rest[0].assign;
    const last = rest[1].assign;
    if (first.place.local != tmp or first.place.path.len != 0 or first.value != .use or last.value != .use) {
        return false;
    }
    const local = @backingInt(tmp);
    if (local <= c.body.args or local >= c.body.locals.len) return false;
    const t = c.body.locals[local].ty;
    if (c.ts.tag(t) != .array) return false;
    const from = switch (first.value.use) {
        .copy, .move => |p| p,
        .constant => return false,
    };
    if (from.local == tmp or last.place.local == tmp) return false;
    switch (last.value.use) {
        .copy, .move => |p| if (p.local != tmp or p.path.len != 0) return false,
        .constant => return false,
    }
    // The assignment expression can also produce () before storage_dead.
    var death: usize = 2;
    if (rest[death] == .assign) {
        const unit = rest[death].assign;
        if (unit.place.path.len != 0 or
            unit.place.local == tmp or
            unit.value != .use or
            unit.value.use != .constant or
            unit.value.use.constant.ty != ty.Ty.unit)
        {
            return false;
        }
        death += 1;
    }
    if (death == rest.len or rest[death] != .storage_dead or rest[death].storage_dead != tmp) return false;

    const src = try c.slot(from);
    const dest = try c.slot(last.place);
    if (src.t != t or dest.t != t or src.part or dest.part) return false;
    const size = (try shape(c.ts, c.records, t)).size;
    // The temporary was also a snapshot. Only bypass it for separate
    // locals or static byte ranges relative to the same base.
    if (from.local == last.place.local) {
        for ([_]places.Slot{ src, dest }) |s| {
            if (s.index != null or s.trim != null) return false;
            if (s.indirect) |chain| if (chain.path.len != 0) return false;
        }
        if (src.derefs != dest.derefs) return false;
        const x = src.offset orelse 0;
        const y = dest.offset orelse 0;
        if (x == y) {
            _ = try src.address(c);
            return true;
        }
        if (@max(x, y) - @min(x, y) < size) return false;
    } else if (src.derefs != 0 or dest.derefs != 0) return false;
    try copyBytes(c, try dest.address(c), try src.address(c), size);
    return true;
}

pub fn assign(c: *C, dest: places.Slot, r: g.Rvalue) !void {
    const arr = c.ts.get(dest.t).array;
    const n = try length(c.ts, arr.len);
    const shape_info = try shape(c.ts, c.records, dest.t);
    const base = try dest.address(c);
    const b = c.b;
    switch (r) {
        .aggregate => |ag| {
            if (ag.kind != .array or !try interchangeable(c.ts, ag.kind.array, arr.elem) or ag.fields.len != n) {
                return error.InvalidArrayAggregate;
            }
            const fields = try lower.range(g.Operand, c.body.operands, ag.fields);
            const size = (try values.layoutOf(c.ts, c.records, arr.elem)).size;
            const types = try b.allocator.alloc(ty.Ty, fields.len);
            defer b.allocator.free(types);
            const offsets = try b.allocator.alloc(u64, fields.len);
            defer b.allocator.free(offsets);
            for (types, offsets, 0..) |*t, *off, i| {
                t.* = arr.elem;
                off.* = i * size;
            }
            if (shape_info.size > math.maxInt(u24)) return error.ArrayOffsetTooLarge;
            try values.aggregate(c, dest, fields, types, offsets);
        },
        .repeat => |rep| {
            if (!try interchangeable(c.ts, try c.operandType(rep.value), arr.elem) or try length(c.ts, rep.len) != n) {
                return error.InvalidRepeat;
            }
            const size = (try values.layoutOf(c.ts, c.records, arr.elem)).size;
            const v = try values.read(c, rep.value);
            if (n == 0 or size == 0) return;
            if (v == .word and size <= 8 and !places.records_api.nominal(c.ts, arr.elem))
                return transferBytes(
                    c,
                    base,
                    @intCast(size),
                    try b.constU64(n * size),
                    .{ .fill = try @import("floats.zig").bits(b, v.word, .u64) },
                    .{},
                );
            // Let the normal store encode the first element, including any tag.
            try values.store(c, arr.elem, base, 0, v);
            if (n * size <= short) {
                for (1..n) |i| try moveBytes(c, try b.add(base, try b.constU64(i * size)), base, size);
                return;
            }
            // Hold a whole element in a register if it fits. Otherwise the
            // overlapping copy must read what earlier iterations wrote.
            const unit = unitOf(size);
            const source: Source = if (unit == size)
                .{ .fill = try places.loadWord(b, base, 0, unit) }
            else
                .{ .copy = base };
            try loopBytes(c, try b.add(
                base,
                try b.constU64(size),
            ), unit, try b.constU64((n - 1) * size), source, .{ .ascending = true });
        },
        .use => |op| {
            const src = switch (op) {
                .copy, .move => |p| try c.slot(p),
                .constant => |k| {
                    if (!try interchangeable(c.ts, k.ty, dest.t)) return error.InvalidArrayAssignment;
                    return copyBytes(c, base, try lower.constants.composite(c, k), shape_info.size);
                },
            };
            if (!try interchangeable(c.ts, src.t, dest.t)) return error.InvalidArrayAssignment;
            try copyBytes(c, base, try src.address(c), shape_info.size);
        },
        else => return error.GapArrayValue,
    }
}

/// Copy a whole value. The source is the destination itself or disjoint from it.
pub fn copyBytes(c: *C, dest: V, src: V, size: u64) !void {
    // Two locals with one place: see `frame.zig`.
    if (dest == src) return;
    const b = c.b;
    var at: u64 = 0;
    if (size > 128) {
        at = size & ~@as(u64, 7);
        try transferBytes(c, dest, 8, try b.constU64(at), .{ .copy = src }, .{ .ascending = true });
    }
    while (at < size) {
        const unit: u8 = if (size - at >= 8) 8 else if (size - at >= 4) 4 else if (size - at >= 2) 2 else 1;
        const home: places.Home = .{ .base = src, .offset = @intCast(at), .size = unit };
        try (places.Home{ .base = dest, .offset = @intCast(at), .size = unit }).store(b, try home.load(b));
        at += unit;
    }
}

pub const Source = union(enum) { fill: V, copy: V };

pub const Manner = struct {
    /// Otherwise a copy picks the direction that overlapping ranges need.
    ascending: bool = false,
    /// No access is merged, dropped or moved over another.
    each: bool = false,
};

/// Up to here a length that is known makes no loop.
const short = 128;

pub fn isShort(b: *ssa.SsaBuilder, bytes: V) bool {
    return if (known(b, bytes)) |size| size <= short else false;
}

/// `unit` divides `bytes`. The ranges are the same, apart, or overlap in the way that `how` says.
pub fn transferBytes(c: *C, dest: V, unit: u8, bytes: V, source: Source, how: Manner) !void {
    const b = c.b;
    if (!how.each) if (known(b, bytes)) |size| if (size <= short) return switch (source) {
        .copy => |from| moveBytes(c, dest, from, size),
        // The builder writes a run of constant bytes in words.
        .fill => |value| if (size / unit > 16 and !(unit == 1 and known(b, value) != null))
            loopBytes(c, dest, unit, bytes, source, how)
        else {
            var at: u32 = 0;
            while (at < size) : (at += unit) {
                try (places.Home{ .base = dest, .offset = at, .size = unit }).store(b, value);
            }
        },
    };
    return loopBytes(c, dest, unit, bytes, source, how);
}

fn known(b: *ssa.SsaBuilder, v: V) ?u64 {
    const id = b.resolve(v);
    return if (b.insts.items(.op)[id] == .const_u64) b.insts.get(id).constVal() else null;
}

/// At most `short` bytes, in the widest units, whichever way the ranges overlap: every load comes first.
fn moveBytes(c: *C, dest: V, src: V, size: u64) !void {
    var held: [short / 8 + 3]V = undefined;
    for ([_]bool{ true, false }) |loads| {
        var at: u32 = 0;
        var n: usize = 0;
        while (at < size) : (n += 1) {
            const unit: u8 = @intCast(@min(8, math.floorPowerOfTwo(u64, size - at)));
            if (loads) {
                held[n] = try (places.Home{ .base = src, .offset = at, .size = unit }).load(c.b);
            } else try (places.Home{ .base = dest, .offset = at, .size = unit }).store(c.b, held[n]);
            at += unit;
        }
    }
}

fn loopBytes(c: *C, dest: V, unit: u8, bytes: V, source: Source, how: Manner) !void {
    const b = c.b;
    if (known(b, bytes) == 0) return;
    const exit = try b.createBlock();
    // The loop makes a turn before it asks.
    if (known(b, bytes) == null) {
        const some = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, bytes, try b.constU64(0)), exit, some);
        b.switchToBlock(some);
    }
    if (!how.ascending and source == .copy) {
        // Each way is a loop of its own, so neither asks in its turns which one it is.
        const down = try b.createBlock();
        const up = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, source.copy, dest), down, up);
        b.switchToBlock(down);
        try runBytes(c, dest, unit, bytes, source, how, true, exit);
        b.switchToBlock(up);
    }
    try runBytes(c, dest, unit, bytes, source, how, false, exit);
    b.switchToBlock(exit);
}

fn runBytes(c: *C, dest: V, unit: u8, bytes: V, source: Source, how: Manner, down: bool, exit: ssa.BlockId) !void {
    const b = c.b;
    const step = try b.constU64(unit);
    const head = try b.createBlock();
    const var_id: u32 = @intCast(c.body.locals.len * lower.stride);
    try b.writeVar(var_id, b.current_block, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(var_id, head);
    const next = try b.add(i, step);
    const offset = if (down) try b.sub(bytes, next) else i;
    const v = switch (source) {
        .fill => |value| value,
        .copy => |base| if (how.each)
            try b.atomicLoad(try values.unitType(unit), try b.add(base, offset))
        else
            try (places.Home{ .base = try b.add(base, offset), .size = unit }).load(b),
    };
    const to = try b.add(dest, offset);
    if (how.each) {
        try b.atomicStore(try values.unitType(unit), to, v);
    } else {
        try (places.Home{ .base = to, .size = unit }).store(b, v);
    }
    try b.writeVar(var_id, head, next);
    try b.branch(try b.cmp(.cmp_ult, next, bytes), head, exit);
}

/// Whether `size` bytes at `x` and at `y` are the same.
pub fn equalBytes(c: *C, x: V, y: V, size: u64) !V {
    const b = c.b;
    const word: u64 = 8;
    if (size <= 8 * word) {
        var differ = try b.constU64(0);
        var at: u64 = 0;
        while (at < size) {
            const unit = @min(word, math.floorPowerOfTwo(u64, size - at));
            differ = try b.bitOr(
                differ,
                try b.bitXor(try unitAt(c, x, try b.constU64(at), unit), try unitAt(c, y, try b.constU64(at), unit)),
            );
            at += unit;
        }
        return b.cmp(.cmp_eq, differ, try b.constU64(0));
    }
    // The last word overlaps the one before it when the size is no multiple of a word.
    const last = try b.constU64(size - word);
    const tail = try b.cmp(.cmp_eq, try unitAt(c, x, last, word), try unitAt(c, y, last, word));
    const head = try b.createBlock();
    const exit = try b.createBlock();
    const var_id: u32 = @intCast(c.body.locals.len * lower.stride);
    try b.writeVar(var_id, b.current_block, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(var_id, head);
    const same = try b.cmp(.cmp_eq, try unitAt(c, x, i, word), try unitAt(c, y, i, word));
    const next = try b.add(i, try b.constU64(word));
    try b.writeVar(var_id, head, next);
    try b.branch(try b.bitAnd(same, try b.cmp(.cmp_ult, next, last)), head, exit);
    b.switchToBlock(exit);
    return b.bitAnd(same, tail);
}

fn unitAt(c: *C, base: V, offset: V, size: u64) !V {
    return (places.Home{ .base = try c.b.add(base, offset), .size = @intCast(size) }).load(c.b);
}

test "rust.code array aggregate repeat indexed mutation and copy" {
    const native = @import("native_test.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 2, .w1 = 0, .w2 = 0, .w3 = 0 } });
    for ([_]ty.Prim{ .u8, .u16, .u32, .u64, .f32, .f64 }) |prim| {
        const elem = ty.Ty.prim(prim);
        const arr = try ts.make(.{ .array = .{ .elem = elem, .len = len } });
        var body = try native.parse(
            a,
            "2 u64 u64 u64 bool usize u64 u64; 3 lt 1 2; 4 cast 3; 5 copy 1; 5 copy 2; 6 copy 5; 0 copy 6; ret",
        );
        const locals = try a.dupe(g.LocalInfo, body.locals);
        body.locals = locals;
        for (locals[0..3]) |*l| l.ty = elem;
        locals[5].ty = arr;
        locals[6].ty = arr;
        const statements = try a.dupe(g.Statement, body.statements);
        body.statements = statements;
        body.projections = &.{
            .{ .constant_index = .{ .min_len = 2, .offset = 1, .from_end = true } },
            .{ .index = @fromBackingInt(4) },
        };
        statements[2].assign.value = .{ .repeat = .{ .value = .{ .copy = .of(@fromBackingInt(1)) }, .len = len } };
        statements[3].assign.place.path.len = 1;
        statements[5].assign.value.use.copy.path = .{ .start = 1, .len = 1 };
        try native.runCases(ts, &body, false);
        body.operands = &.{ .{ .copy = .of(@fromBackingInt(2)) }, .{ .copy = .of(@fromBackingInt(1)) } };
        statements[2].assign.value = .{ .aggregate = .{ .kind = .{ .array = elem }, .fields = .{ .len = 2 } } };
        statements[3].assign.value.use.copy.local = @fromBackingInt(1);
        try native.runCases(ts, &body, false);
    }
}

test "rust.code by-value array parameters and indirect returns share no writable storage" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(1), .args = .no_args } });
    const word = ty.Ty.prim(.u64);
    for ([_]u32{ 1, 2, 3, 31, 129 }) |n| {
        const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } });
        const arr = try ts.make(.{ .array = .{ .elem = word, .len = len } });
        const sig = try ts.make(.{ .sig = .{
            .tys = try ts.list(&.{ .of(.ty, arr), .of(.ty, word), .of(.ty, arr) }),
            .abi = .empty,
            .flags = .{},
        } });
        var caller = try native.parse(a, "2 u64 u64 u64 u64 u64; 3 copy 1; goto 1; 0 sub 3 4; ret");
        var callee = try native.parse(a, "2 u64 u64 u64; 1 copy 2; 0 copy 1; ret");
        const locals = try a.dupe(g.LocalInfo, caller.locals);
        caller.locals = locals;
        locals[3].ty = arr;
        locals[4].ty = arr;
        const params = try a.dupe(g.LocalInfo, callee.locals);
        callee.locals = params;
        params[0].ty = arr;
        params[1].ty = arr;
        const projection = &[_]g.Projection{.{ .constant_index = .{ .min_len = 1, .offset = 1, .from_end = true } }};
        caller.projections = projection;
        callee.projections = projection;
        const cs = try a.dupe(g.Statement, callee.statements);
        callee.statements = cs;
        cs[0].assign.place.path.len = 1;
        const stmts = try a.dupe(g.Statement, caller.statements);
        caller.statements = stmts;
        stmts[0].assign.value = .{ .repeat = .{ .value = .{ .copy = .of(@fromBackingInt(1)) }, .len = len } };
        stmts[1].assign.value.binary.lhs.copy.path.len = 1;
        stmts[1].assign.value.binary.rhs.copy.path.len = 1;
        const blocks = try a.dupe(g.BlockInfo, caller.blocks);
        caller.blocks = blocks;
        caller.operands = &.{ .{ .copy = .of(@fromBackingInt(3)) }, .{ .copy = .of(@fromBackingInt(2)) } };
        blocks[0].terminator = .{ .call = .{
            .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
            .args = .{ .len = 2 },
            .dest = .of(@fromBackingInt(4)),
            .target = @fromBackingInt(1),
            .unwind = .unreachable_,
        } };
        var module: ssa.Module = .{};
        const id = try module.addFunction(a, try lower.lower(a, ts, &callee));
        var instances: lower.calls.Instances = .{};
        try instances.put(a, item, .{ .id = id, .signature = try .ofSig(ts, sig) });
        const entry = try module.addFunction(a, try lower.lowerWith(a, ts, &caller, .{ .instances = &instances }));
        var code = try calling.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, entry);
        var bodies: lower.evaluator.Bodies = .{};
        try bodies.put(a, item, &callee);
        var scratch = heap.ArenaAllocator.init(testing.allocator);
        defer scratch.deinit();
        var random = std.Random.DefaultPrng.init(n);
        const rng = random.random();
        for (0..2048) |_| {
            defer _ = scratch.reset(.retain_capacity);
            const x = rng.int(u64);
            const y = rng.int(u64);
            const expected = try lower.evaluator.evalProgram(
                scratch.allocator(),
                ts,
                &caller,
                &.{ x, y },
                &bodies,
                4096,
            );
            try testing.expectEqual(@as(u128, x -% y), expected);
            try testing.expectEqual(expected, @as(u128, run(x, y)));
        }
    }
}

const eval = @import("eval.zig");
const Copy = @FieldType(g.Statement, "copy_nonoverlapping");

pub fn element(ts: ty.Types, table: ?*const places.records_api.Table, t: ty.Ty) !ty.Ty {
    if (ts.tag(t) != .ptr) return error.ExpectedRawPointer;
    const elem = try places.pointee(ts, t);
    if (@import("slices.zig").fat(ts, table, t)) return error.GapUnsizedElement;
    return elem;
}

fn counts(t: ty.Ty) bool {
    return t == ty.Ty.prim(.isize) or t == ty.Ty.prim(.usize);
}

pub fn offsetPointer(c: *C, t: ty.Ty, lhs: g.Operand, rhs: g.Operand) !V {
    const elem = try element(c.ts, c.records, t);
    if (try c.operandType(lhs) != t or !counts(try c.operandType(rhs))) return error.PointerTypeMismatch;
    const size = try c.b.constU64((try values.layoutOf(c.ts, c.records, elem)).size);
    const int = try c.integer(rhs);
    const to = try c.b.add(try c.operand(lhs), try c.b.mul(size, try int.extend(c.b, try c.operand(rhs))));
    // `arith_offset` may wrap around the end of a memory of four gigabytes.
    return if (c.ts.word() == 4) c.b.bitAnd(to, try c.b.constU64(math.maxInt(u32))) else to;
}

pub fn evalOffset(frame: *eval.Frame, dst: eval.Slot, lhs: g.Operand, rhs: g.Operand, inside: bool) !void {
    const elem = try element(frame.ts, frame.table, dst.t);
    const src = try frame.pointerOperand(lhs);
    if (src.t != dst.t) return error.PointerTypeMismatch;
    const base = try frame.mem.readPointer(src.address, src.by(frame.mem.word));
    try frame.consume(lhs, src);
    const index = try frame.operand(rhs);
    if (!counts(index.t)) return error.PointerTypeMismatch;
    const word: u64 = @truncate(index.bits);
    const n: i128 = if (index.t != ty.Ty.prim(.isize))
        word
    else if (frame.mem.word == 4)
        @as(i32, @bitCast(@as(u32, @truncate(word))))
    else
        @as(i64, @bitCast(word));
    const bytes = n * (try frame.shape(elem)).size;
    const to = if (inside and bytes != 0)
        try frame.mem.offset(base, math.cast(i64, bytes) orelse return error.OutOfBounds)
    else
        base.wrapping(@truncate(bytes));
    try frame.mem.writePointer(dst.address, dst.by(frame.mem.word), to);
}

fn copyType(ts: ty.Types, table: ?*const places.records_api.Table, from: ty.Ty, to: ty.Ty, count: ty.Ty) !ty.Ty {
    const elem = try element(ts, table, from);
    if (try element(ts, table, to) != elem or ts.get(to).ptr.mutability != .mut or count != ty.Ty.prim(.usize)) {
        return error.InvalidCopy;
    }
    return elem;
}

pub fn copyNonoverlapping(c: *C, op: Copy) !void {
    const elem = try copyType(
        c.ts,
        c.records,
        try c.operandType(op.from),
        try c.operandType(op.to),
        try c.operandType(op.count),
    );
    const size = (try values.layoutOf(c.ts, c.records, elem)).size;
    const b = c.b;
    const src = try c.operand(op.from);
    const dst = try c.operand(op.to);
    const n = try c.operand(op.count);
    if (size == 0) return;
    const transfer = @import("transfer.zig");
    const bytes = try b.mul(n, try b.constU64(size));
    if (!isShort(b, bytes) and try transfer.called(c, .memcpy, dst, src, bytes)) return;
    try transferBytes(c, dst, unitOf(size), bytes, .{ .copy = src }, .{ .ascending = true });
}

pub fn evalCopy(frame: *eval.Frame, op: Copy) !void {
    const src = try frame.pointerOperand(op.from);
    const from = try frame.mem.readPointer(src.address, src.by(frame.mem.word));
    try frame.consume(op.from, src);
    const dst = try frame.pointerOperand(op.to);
    const to = try frame.mem.readPointer(dst.address, dst.by(frame.mem.word));
    try frame.consume(op.to, dst);
    const n = try frame.operand(op.count);
    const elem = try copyType(frame.ts, frame.table, src.t, dst.t, n.t);
    const info = try frame.shape(elem);
    const bytes = math.mul(u64, info.size, @intCast(n.bits)) catch return error.OutOfBounds;
    try frame.charge(bytes);
    try frame.mem.copy(to, from, bytes, info.alignment, true);
}

test "rust.code scaled offsets and zero or one element nonoverlapping copies" {
    const native = @import("native_test.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 2, .w1 = 0, .w2 = 0, .w3 = 0 } });
    for ([_]ty.Prim{ .u8, .u16, .u32, .u64 }) |prim| {
        const elem = ty.Ty.prim(prim);
        const ptr = try ts.make(.{ .ptr = .{ .ty = elem, .mutability = .mut } });
        var body = try native.parse(
            a,
            "2 u64 u64 u64 bool usize isize u64 u64 u64; 3 lt 1 2; 4 cast 3; 5 cast 3; 6 copy 1; 7 copy 6; 8 copy 2; 7 add 7 5; 0 copy 1; 0 copy 6; ret",
        );
        const locals = try a.dupe(g.LocalInfo, body.locals);
        body.locals = locals;
        for (locals[0..3]) |*l| l.ty = elem;
        locals[6].ty = try ts.make(.{ .array = .{ .elem = elem, .len = len } });
        locals[7].ty = ptr;
        locals[8].ty = ptr;
        const st = try a.dupe(g.Statement, body.statements);
        body.statements = st;
        body.projections = &.{ .{ .constant_index = .{ .min_len = 2, .offset = 0, .from_end = false } }, .deref };
        st[3].assign.value = .{ .repeat = .{ .value = .{ .copy = .of(@fromBackingInt(1)) }, .len = len } };
        for (st[4..6]) |*s| {
            const place = s.assign.value.use.copy;
            s.assign.value = .{ .raw_ref = .{ .mutability = .mut, .place = place } };
        }
        st[4].assign.value.raw_ref.place.path.len = 1;
        st[6].assign.value.binary.op = .offset;
        st[7] = .{ .copy_nonoverlapping = .{
            .from = .{ .copy = .of(@fromBackingInt(8)) },
            .to = .{ .copy = .of(@fromBackingInt(7)) },
            .count = .{ .copy = .of(@fromBackingInt(4)) },
        } };
        st[8].assign.value.use.copy = .{ .local = @fromBackingInt(7), .path = .{ .start = 1, .len = 1 } };
        try native.runCases(ts, &body, false);
        st[7].copy_nonoverlapping.from = st[7].copy_nonoverlapping.to;
        try testing.expectError(error.OverlappingCopy, eval.eval(a, ts, &body, &.{ 1, 2 }));
    }
}
