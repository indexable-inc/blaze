const enums = @import("enums.zig");
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const layout = @import("../layout/mod.zig");
const lower = @import("lower.zig");
const C = lower.Context;
const Slot = @import("places.zig").Slot;
const ssa = @import("../../ir/ssa/mod.zig");
const floats = @import("floats.zig");
const Pair = @import("wide.zig").Pair;

pub const Table = std.AutoHashMapUnmanaged(ty.Ty, Record);
pub const Record = struct {
    fields: []const ty.Ty,
    info: layout.Layout,
    c: bool,
    enumeration: ?enums.Enum = null,

    /// Its fields, if any, hold no bytes either.
    pub fn emptyRecord(rec: Record) bool {
        return rec.enumeration == null and rec.info.size == 0 and rec.info.metadata == .none;
    }
    pub fn compact(rec: Record) bool {
        return rec.enumeration == null and (rec.fields.len == 1 or rec.fields.len == 2) and (rec.info.size == 1 or rec.info.size == 2 or rec.info.size == 4 or rec.info.size == 8);
    }
    pub fn singles(rec: Record) bool {
        return rec.compact() and rec.fields.len == 2 and rec.fields[0] == ty.Ty.prim(.f32) and rec.fields[1] == ty.Ty.prim(.f32);
    }
    pub fn combine(rec: Record, c: *C, pair_value: Pair) !V {
        if (rec.fields.len == 1) return pair_value.lo;
        const shift = try c.b.constU64(rec.info.offsets[1] * 8);
        const low = if (rec.singles()) try c.b.bitAnd(pair_value.lo, try c.b.constU64(0xffffffff)) else pair_value.lo;
        return c.b.bitOr(low, try c.b.shl(pair_value.hi, shift));
    }
    pub fn split(rec: Record, c: *C, dest: Slot, v: V) !void {
        var parts: [2]V = @splat(ssa.NONE);
        for (rec.fields, rec.info.offsets, 0..) |field, off, i| {
            const int = if (field == ty.Ty.prim(.f32)) lower.Integer{ .bits = 32 } else try lower.Integer.of(c.ts, field);
            parts[i] = try int.narrow(c.b, try c.b.lsr(v, try c.b.constU64(off * 8)));
        }
        try store(c, dest, rec, .{ .lo = parts[0], .hi = parts[1] });
    }
    pub fn query(cache: anytype, t: ty.Ty) !Record {
        if (cache.types.tag(t) != .adt) return error.ExpectedRecord;
        const a = cache.types.get(t).adt;
        const adt = try cache.items.adt(a.def);
        if (adt.kind == .enum_) {
            const e = try enums.Enum.query(cache, t);
            return .{ .fields = &.{}, .info = e.info, .c = adt.repr.c, .enumeration = e };
        }
        if (adt.kind != .struct_ or adt.variants.len != 1 or adt.repr.simd) return error.GapRecordKind;
        const ids = adt.variants[0].fields;
        const fields = try cache.arena.alloc(ty.Ty, ids.len);
        for (ids, fields) |id, *field| field.* = try cache.fieldType(id, a.args);
        return .{ .fields = fields, .info = try cache.get(t), .c = adt.repr.c };
    }
};

pub fn pair(ts: ty.Types, table: ?*const Table, t: ty.Ty, c: bool) !Record {
    const record = (table orelse return error.GapRecordLayout).get(t) orelse return error.GapRecordLayout;
    if (c and !record.c) return error.GapCRepresentation;
    const info = record.info;
    if (record.compact()) {
        if (info.offsets.len != record.fields.len or info.offsets[0] != 0 or info.metadata != .none) return error.GapRecordLayout;
        for (record.fields, info.offsets) |field, offset| {
            const size = if (record.singles()) @as(u8, 4) else if (@import("places.zig").pointer(ts, field)) try @import("places.zig").width(ts, field) else @max(1, (try lower.Integer.of(ts, field)).bits / 8);
            if ((size > 4 and record.fields.len != 1) or size > info.size or offset > info.size - size or offset % size != 0 or info.alignment < size) return error.GapRecordField;
        }
        return record;
    }
    if (info.metadata != .none or info.size != 16 or info.alignment != 8 or record.fields.len != 2 or info.offsets.len != 2 or info.offsets[0] != 0 or info.offsets[1] != 8) return error.GapRecordLayout;
    for (record.fields) |field| {
        if (@import("places.zig").pointer(ts, field)) {
            try @import("places.zig").thinWith(ts, field, table);
        } else if (field != ty.Ty.prim(.f64) and (try lower.Integer.of(ts, field)).bits != 64) return error.GapRecordField;
    }
    return record;
}

pub fn banks(ts: ty.Types, table: ?*const Table, t: ty.Ty, target: lower.calls.Target) !ssa.IrType {
    if (ts.tag(t) != .adt or target == .win64) return .pair64;
    const rec = try pair(ts, table, t, true);
    if (rec.singles()) return .pair_ff;
    const fields = rec.fields;
    const f = ty.Ty.prim(.f64);
    if (fields[0] == f and fields[1] == f) return .pair_ff;
    if (target != .sysv) return .pair64;
    if (fields[0] == f) return .pair_fi;
    if (fields[1] == f) return .pair_if;
    return .pair64;
}
pub fn read(c: *C, op: g.Operand) !Pair {
    const p = switch (op) {
        .copy, .move => |p| p,
        .constant => return error.GapRecordConstant,
    };
    const s = try c.slot(p);
    const rec = try pair(c.ts, c.records, s.t, false);
    if (s.derefs == 0 and s.offset == null and s.index == null) return .{ .lo = try c.read(s.id), .hi = if (rec.fields.len == 1) ssa.NONE else try c.read(s.id + 1) };
    const base = try s.address(c);
    return .{ .lo = try (try fieldHome(c, rec, base, 0)).load(c.b), .hi = if (rec.fields.len == 1) ssa.NONE else try (try fieldHome(c, rec, base, 1)).load(c.b) };
}

pub fn fieldHome(c: *C, rec: Record, base: V, index: usize) !@import("places.zig").Home {
    return .{ .base = base, .offset = @intCast(rec.info.offsets[index]), .size = if (rec.compact()) try @import("places.zig").width(c.ts, rec.fields[index]) else 8 };
}

pub fn store(c: *C, dest: Slot, rec: Record, parts: Pair) !void {
    if (dest.derefs == 0 and dest.offset == null and dest.index == null) {
        try c.write(dest.id, parts.lo);
        if (rec.fields.len == 2) try c.write(dest.id + 1, parts.hi);
        return;
    }
    const base = try dest.address(c);
    try (try fieldHome(c, rec, base, 0)).store(c.b, parts.lo);
    if (rec.fields.len == 2) try (try fieldHome(c, rec, base, 1)).store(c.b, parts.hi);
}

pub fn assign(c: *C, dest: Slot, r: g.Rvalue) !void {
    const desc = try lookup(c.records, dest.t);
    if (desc.enumeration) |e| return enums.assign(c, dest, e, r);
    if (desc.emptyRecord()) {
        switch (r) {
            .use => |op| {
                if (try c.operandType(op) != dest.t or (op == .constant and op.constant.value != .zero_sized)) return error.InvalidRecord;
            },
            .aggregate => |ag| {
                if (ag.kind != .adt or ag.fields.len != desc.fields.len) return error.InvalidRecord;
                for (try lower.range(g.Operand, c.body.operands, ag.fields), desc.fields) |op, t| if (try c.operandType(op) != t) return error.InvalidField;
                const adt = ag.kind.adt;
                const def = c.ts.get(dest.t).adt;
                if (adt.def != def.def or adt.args != def.args or adt.variant != 0 or adt.active_field != null) return error.InvalidRecord;
            },
            else => return error.GapRecordRvalue,
        }
        return;
    }
    if ((try lookup(c.records, dest.t)).info.size > 16) return assignLarge(c, dest, r);
    const rec = try pair(c.ts, c.records, dest.t, false);
    const parts: Pair = switch (r) {
        .use => |op| blk: {
            if (try c.operandType(op) != dest.t) return error.InvalidAssignment;
            break :blk try read(c, op);
        },
        .aggregate => |ag| blk: {
            if (ag.kind != .adt or ag.fields.len != rec.fields.len) return error.InvalidRecord;
            const adt = ag.kind.adt;
            const def = c.ts.get(dest.t).adt;
            if (adt.def != def.def or adt.args != def.args or adt.variant != 0 or adt.active_field != null) return error.InvalidRecord;
            const fields = try lower.range(g.Operand, c.body.operands, ag.fields);
            for (fields, rec.fields) |op, t| if (try c.operandType(op) != t) return error.InvalidField;
            break :blk .{ .lo = try c.operand(fields[0]), .hi = if (fields.len == 1) ssa.NONE else try c.operand(fields[1]) };
        },
        else => return error.GapRecordRvalue,
    };
    try store(c, dest, rec, .{ .lo = try floats.bits(c.b, parts.lo, .u64), .hi = if (rec.fields.len == 2) try floats.bits(c.b, parts.hi, .u64) else ssa.NONE });
}

const Def = @import("../ids.zig").Def;
const items = @import("../items/query.zig");
const Database = struct {
    definition: items.Adt,
    fields: [2]ty.Ty,
    pub fn adt(self: *const Database, _: Def) !*const items.Adt {
        return &self.definition;
    }
    pub fn typeOf(db: *const Database, id: Def) !ty.Ty {
        return db.fields[id.index];
    }
    pub fn callable(_: *const Database, _: Def) !items.Callable {
        return error.NotCallable;
    }
};

fn sample(a: std.mem.Allocator, ts: ty.Types, table: *Table, fields: [2]ty.Ty) !ty.Ty {
    const def = Def.fromRaw(3);
    const t = try ts.make(.{ .adt = .{ .def = def, .args = .no_args } });
    const db: Database = .{ .fields = fields, .definition = .{ .kind = .struct_, .repr = .{ .c = true }, .variants = &.{.{ .def = def, .constructor = null, .shape = .record, .fields = &.{ .fromRaw(0), .fromRaw(1) }, .discriminant = .previous_plus_one }} } };
    var cache: layout.Cache(*const Database) = .{ .arena = a, .types = ts, .items = &db };
    try table.put(a, t, try Record.query(&cache, t));
    return t;
}

pub fn check(comptime abi: lower.calls.Target, ts: ty.Types, target_address: usize, n: u32, kinds: [2]ty.Prim) !void {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: Table = .{};
    const fields = [_]ty.Ty{ .prim(kinds[0]), .prim(kinds[1]) };
    const rec = try sample(a, ts, &table, fields);
    const single = kinds[0] == .f32;
    const word = ty.Ty.prim(if (single) .u32 else .u64);
    const symbol: @import("../ids.zig").Symbol = @fromBackingInt(1);
    var body = try native.parse(a, "3 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64; 6 copy 2; 7 copy 3; 4 copy 2; goto 1; 8 copy 5; 9 copy 5; 0 sub 8 9; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    for ([_]usize{ 0, 2, 3, 8, 9 }) |i| locals[i].ty = word;
    locals[4].ty = rec;
    locals[5].ty = rec;
    const types = try a.alloc(ty.Arg, n + 3);
    @memset(types, .of(.ty, word));
    if (single) @memset(types[0..n], .of(.ty, .prim(.f32)));
    types[n] = .of(.ty, rec);
    types[n + 2] = .of(.ty, rec);
    const sig = try ts.make(.{ .sig = .{ .abi = symbol, .tys = try ts.list(types), .flags = .{} } });
    locals[1].ty = try ts.make(.{ .fn_ptr = .{ .sig = sig, .regions = 0 } });
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    stmts[2].assign.value = .{ .aggregate = .{ .kind = .{ .adt = .{ .def = ts.get(rec).adt.def, .variant = 0, .args = .no_args } }, .fields = .{ .len = 2 } } };
    for (fields, 0..) |field, k| {
        locals[6 + k].ty = field;
        const path: g.Range = .{ .start = @intCast(k), .len = 1 };
        stmts[3 + k].assign.value.use.copy.path = path;
        if (field != word) {
            const conversion: g.CastKind = if (!single and (try lookup(&table, rec)).compact()) .int_to_int else .transmute;
            const input = stmts[k].assign.value.use;
            const output = stmts[3 + k].assign.value.use;
            stmts[k].assign.value = .{ .cast = .{ .value = input, .ty = field, .kind = conversion } };
            stmts[3 + k].assign.value = .{ .cast = .{ .value = output, .ty = word, .kind = conversion } };
        }
    }
    body.projections = &.{ .{ .field = .{ .index = 0, .ty = fields[0] } }, .{ .field = .{ .index = 1, .ty = fields[1] } } };
    const operands = try a.alloc(g.Operand, n + 4);
    body.operands = operands;
    @memset(operands, .{ .copy = .of(@fromBackingInt(2)) });
    operands[0] = .{ .copy = .of(@fromBackingInt(6)) };
    operands[1] = .{ .copy = .of(@fromBackingInt(7)) };
    if (single) @memset(operands[2 .. n + 2], operands[0]);
    operands[n + 2] = .{ .copy = .of(@fromBackingInt(4)) };
    operands[n + 3] = .{ .copy = .of(@fromBackingInt(3)) };
    const blocks = try a.dupe(g.BlockInfo, body.blocks);
    body.blocks = blocks;
    blocks[0].terminator = .{ .call = .{ .callee = .{ .copy = .of(@fromBackingInt(1)) }, .args = .{ .start = 2, .len = n + 2 }, .dest = .of(@fromBackingInt(5)), .target = @fromBackingInt(1), .unwind = .unreachable_ } };
    var module: @import("../../ir/ssa/mod.zig").Module = .{};
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table, .c_abi = symbol, .target = abi }));
    var code = try native.publishAbi(a, &module, abi);
    defer code.deinit();
    const cc = comptime native.callerConvention(abi);
    const run = try code.getFn(*const fn (usize, u64, u64) callconv(cc) u64, id);
    var random = std.Random.DefaultPrng.init(n);
    const rng = random.random();
    for (0..2048) |_| {
        const x = rng.int(u64);
        const y = rng.int(u64);
        errdefer std.debug.print("struct {s} {d} {x} {x}\n", .{ @tagName(abi), n, x, y });
        var total: u64 = 1;
        for (0..n) |_| total = total *% 31 +% x;
        if (single) {
            try std.testing.expectEqual(@as(u64, @as(u32, @truncate((x +% total) -% (y *% 4)))), run(target_address, x, y));
            continue;
        }
        const left = if (floats.kind(fields[0]) != null) std.math.maxInt(u64) else (try lower.Integer.of(ts, fields[0])).mask();
        const right = if (floats.kind(fields[1]) != null) std.math.maxInt(u64) else (try lower.Integer.of(ts, fields[1])).mask();
        try std.testing.expectEqual(((x +% total) & left) -% ((y *% 3 +% y) & right), run(target_address, x, y));
    }
}

const eval = @import("eval.zig");
pub fn evalAggregate(self: *eval.Frame, dst: eval.Slot, ag: @FieldType(g.Rvalue, "aggregate")) !void {
    const rec = try lookup(self.table, dst.t);
    if (rec.enumeration) |e| return enums.evalAggregate(self, dst, e, ag);
    if (ag.fields.len != rec.fields.len) return error.InvalidRecord;
    const adt = ag.kind.adt;
    const def = self.ts.get(dst.t).adt;
    if (adt.def != def.def or adt.args != def.args or adt.variant != 0 or adt.active_field != null) return error.InvalidRecord;
    const fields = try lower.range(g.Operand, self.body.operands, ag.fields);
    try self.elements.resize(self.a, rec.fields.len);
    const bits = self.elements.items;
    var pointers: [2]?@import("memory.zig").Pointer = @splat(null);
    for (fields, rec.fields, bits, 0..) |op, t, *v, i| {
        if (@import("places.zig").pointer(self.ts, t)) {
            if (i >= pointers.len) return error.GapRecordField;
            const src = try self.pointerOperand(op);
            if (src.t != t) return error.InvalidField;
            pointers[i] = try self.mem.readPointer(src.address, 8);
            try self.consume(op, src);
            continue;
        }
        const val = try self.operand(op);
        if (val.t != t) return error.InvalidField;
        v.* = val.bits;
    }
    for (rec.fields, rec.info.offsets, 0..) |t, offset, i| {
        const addr = try self.mem.offset(dst.address, @intCast(offset));
        if (i < pointers.len and pointers[i] != null) try self.mem.writePointer(addr, 8, pointers[i].?) else try self.write(.{ .address = addr, .t = t }, bits[i]);
    }
}

test "rust.code record field projections preserve both words" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var table: Table = .{};
    const rec = try sample(a, ts, &table, @splat(.prim(.u64)));
    for (1..3) |arity| {
        if (arity == 1) {
            const fields = &[_]ty.Ty{.prim(.u64)};
            try table.put(a, rec, .{ .fields = fields, .c = true, .info = try layout.record(a, &.{layout.primitive(.u64)}, .{ .c = true }) });
        } else _ = try sample(a, ts, &table, @splat(.prim(.u64)));
        var body = try native.parse(a, "2 u64 u64 u64 u64; 3 copy 1; 0 sub 3 3; ret");
        const locals = try a.dupe(g.LocalInfo, body.locals);
        body.locals = locals;
        locals[3].ty = rec;
        const stmts = try a.dupe(g.Statement, body.statements);
        body.statements = stmts;
        stmts[0].assign.value = .{ .aggregate = .{ .kind = .{ .adt = .{ .def = ts.get(rec).adt.def, .variant = 0, .args = .no_args } }, .fields = .{ .len = @intCast(arity) } } };
        stmts[1].assign.value.binary.lhs.copy.path.len = 1;
        if (arity == 1) stmts[1].assign.value.binary.rhs.copy = .of(@fromBackingInt(2)) else stmts[1].assign.value.binary.rhs.copy.path = .{ .start = 1, .len = 1 };
        body.operands = &.{ .{ .copy = .of(@fromBackingInt(1)) }, .{ .copy = .of(@fromBackingInt(2)) } };
        body.projections = &.{ .{ .field = .{ .index = 0, .ty = .prim(.u64) } }, .{ .field = .{ .index = 1, .ty = .prim(.u64) } } };
        var module: @import("../../ir/ssa/mod.zig").Module = .{};
        const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table }));
        var code = try native.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, id);
        var random = std.Random.DefaultPrng.init(144);
        const rng = random.random();
        var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer scratch.deinit();
        for (0..2048) |_| {
            defer _ = scratch.reset(.retain_capacity);
            const x = rng.int(u64);
            const y = rng.int(u64);
            const expected = try eval.program(scratch.allocator(), ts, &body, &.{ x, y }, &.{}, 100, .{ .table = &table });
            try std.testing.expectEqual(@as(u128, x -% y), expected);
            try std.testing.expectEqual(expected, @as(u128, run(x, y)));
        }
    }
}

pub fn lookup(table: ?*const Table, t: ty.Ty) !Record {
    return (table orelse return error.GapRecordLayout).get(t) orelse error.GapRecordLayout;
}

pub fn large(ts: ty.Types, table: ?*const Table, t: ty.Ty) !bool {
    if (ts.tag(t) != .adt) return false;
    const rec = try lookup(table, t);
    const info = rec.info;
    if (rec.enumeration != null or info.size <= 16) return false;
    if (info.metadata != .none or info.alignment != 8 or info.size != rec.fields.len * 8 or info.size > std.math.maxInt(u24) or rec.fields.len != info.offsets.len) return error.GapRecordLayout;
    for (rec.fields, info.offsets, 0..) |field, offset, i| {
        if (offset != 8 * i or (try lower.Integer.of(ts, field)).bits != 64) return error.GapRecordField;
    }
    return true;
}

pub fn local(c: *C, t: ty.Ty) !V {
    const info = (try lookup(c.records, t)).info;
    return c.b.stackAlloc(@intCast(info.size), info.alignment);
}
const V = ssa.ValueId;
pub fn address(c: *C, op: g.Operand) !V {
    const p = switch (op) {
        .copy, .move => |p| p,
        .constant => return error.GapRecordConstant,
    };
    return (try c.slot(p)).address(c);
}

pub fn assignLarge(c: *C, dest: Slot, r: g.Rvalue) !void {
    const rec = try lookup(c.records, dest.t);
    const base = try dest.address(c);
    switch (r) {
        .use => |op| {
            if (try c.operandType(op) != dest.t) return error.InvalidAssignment;
            try @import("arrays.zig").copy(c, dest.t, base, try address(c, op));
        },
        .aggregate => |ag| {
            if (ag.kind != .adt or ag.fields.len != rec.fields.len) return error.InvalidRecord;
            const adt = ag.kind.adt;
            const def = c.ts.get(dest.t).adt;
            if (adt.def != def.def or adt.args != def.args or adt.variant != 0 or adt.active_field != null) return error.InvalidRecord;
            const fields = try lower.range(g.Operand, c.body.operands, ag.fields);
            try c.scratch.resize(c.b.allocator, fields.len);
            for (fields, rec.fields, c.scratch.items) |op, t, *v| {
                if (try c.operandType(op) != t) return error.InvalidField;
                v.* = try c.operand(op);
            }
            for (c.scratch.items, rec.info.offsets) |v, off| try c.b.store64(base, v, @intCast(off));
        },
        else => return error.GapRecordRvalue,
    }
}
test {
    _ = @import("large_oracle.zig");
}

test "rust.code C small records enter through registers and stack" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    inline for (.{ false, true }) |fp| {
        const Small = if (fp) extern struct { a: f32, b: f32 } else extern struct { a: u8, b: u32 };
        const Fill = if (fp) f64 else u64;
        const first: ty.Ty = .prim(if (fp) .f32 else .u8);
        const second: ty.Ty = .prim(if (fp) .f32 else .u32);
        var table: Table = .{};
        const small = try sample(a, ts, &table, .{ first, second });
        var body = try native.parse(a, "9 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64; 0 copy 1; ret");
        const locals = try a.dupe(g.LocalInfo, body.locals);
        body.locals = locals;
        locals[0].ty = small;
        locals[1].ty = small;
        locals[9].ty = small;
        if (fp) {
            for (locals[2..9]) |*l| l.ty = .prim(.f64);
        }
        body.projections = &.{ .{ .field = .{ .index = 0, .ty = first } }, .{ .field = .{ .index = 1, .ty = second } } };
        body.operands = &.{ .{ .copy = .{ .local = @fromBackingInt(9), .path = .{ .len = 1 } } }, .{ .copy = .{ .local = @fromBackingInt(1), .path = .{ .start = 1, .len = 1 } } } };
        const st = try a.dupe(g.Statement, body.statements);
        body.statements = st;
        st[0].assign.value = .{ .aggregate = .{ .kind = .{ .adt = .{ .def = ts.get(small).adt.def, .variant = 0, .args = .no_args } }, .fields = .{ .len = 2 } } };
        // Eight words precede the last record. Any host can check where x86 code looks for it.
        if (!fp) for ([_]lower.calls.Target{ .sysv, .win64 }, [_]u8{ 0, 32 }, [_]u8{ 2, 4 }) |target, shadow, word| {
            var module: ssa.Module = .{};
            const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table, .export_c = true, .target = target }));
            const image = try @import("../../codegen/x86_64.zig").compileModule(a, &module, if (target == .win64) .native_win64 else .native);
            const code = image.functionBytes(id);
            const sub = std.mem.find(u8, code, "\x48\x83\xec") orelse return error.MissingFrame;
            const lea = "\x4c\x8d\x54\x24"; // lea r10, [rsp + disp8]
            const args = std.mem.findLast(u8, code, lea) orelse return error.MissingStackArguments;
            // The return address and the saved frame pointer sit between the frame and the arguments.
            try std.testing.expectEqual(code[sub + 3] + 16 + shadow, code[args + lea.len]);
            try std.testing.expectEqualSlices(u8, &.{ 0x49, 0x8b, 0x42, 8 * word }, code[args + lea.len + 1 ..][0..4]);
        };
        inline for (comptime native.callable) |target| {
            var module: ssa.Module = .{};
            const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table, .export_c = true, .target = target }));
            var code = try native.publishAbi(a, &module, target);
            defer code.deinit();
            const cc = comptime native.callerConvention(target);
            const run = try code.getFn(*const fn (Small, Fill, Fill, Fill, Fill, Fill, Fill, Fill, Small) callconv(cc) Small, id);
            var random = std.Random.DefaultPrng.init(100);
            const rng = random.random();
            for (0..2048) |_| {
                const x = if (fp) Small{ .a = rng.float(f32), .b = rng.float(f32) } else Small{ .a = rng.int(u8), .b = rng.int(u32) };
                const y = if (fp) Small{ .a = rng.float(f32), .b = rng.float(f32) } else Small{ .a = rng.int(u8), .b = rng.int(u32) };
                const actual = run(x, 0, 1, 2, 3, 4, 5, 6, y);
                try std.testing.expectEqual(y.a, actual.a);
                try std.testing.expectEqual(x.b, actual.b);
            }
        }
    }
}

test "rust.code scalar record arguments and returns preserve the field" {
    const traits = "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} ";
    inline for (.{
        "struct Number { value:i32 } fn pass(n:Number)->Number { n } fn f()->i32{ pass(Number { value: 37 }).value }",
        "struct Number { value:i32 } fn put(n:&mut Number,v:Number){*n=v;} fn f()->i32{let mut x=Number{value:0}; put(&mut x,Number{value:37});x.value}",
        "struct Number { value:i32 } fn make()->Number{Number{value:37}} fn put(n:&mut Number){*n=make();} fn f()->i32{let mut x=Number{value:0}; put(&mut x);x.value}",
        "struct Empty {} fn pass(e:Empty)->Empty { e } fn take(e:Empty,n:i32)->i32{n} fn f()->i32{ take(pass(Empty {}),37) }",
    }) |source| try @import("dispatch.zig").expectSource(traits ++ source, 37);
}

pub fn evalTuple(frame: *eval.Frame, dst: eval.Slot, fields: g.Range) !void {
    if (frame.ts.tag(dst.t) != .tuple) return error.InvalidAssignment;
    const args = try lower.range(g.Operand, frame.body.operands, fields);
    const types = frame.ts.items(frame.ts.get(dst.t).tuple.elems);
    if (args.len != types.len) return error.InvalidAssignment;
    if (dst.t == ty.Ty.unit) return;
    const info = try frame.shape(dst.t);
    var bits: [2]u128 = undefined;
    for (args, types, 0..) |op, t, i| {
        const v = try frame.operand(op);
        if (v.t != t.term()) return error.InvalidField;
        bits[i] = v.bits;
    }
    for (types, info.offsets, bits) |t, off, v| try frame.write(.{ .address = try frame.mem.offset(dst.address, off), .t = t.term() }, v);
}

test "rust.code tuple assignments read aliased fields before writing" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const word = ty.Ty.prim(.u64);
    const pair_t = try ts.make(.{ .tuple = .{ .elems = try ts.list(&.{ .of(.ty, word), .of(.ty, word) }) } });
    var body = try native.parse(a, "2 u64 u64 u64 u64 u64; 3 copy 1; 3 copy 2; 4 copy 3; 0 sub 4 4; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[3].ty = pair_t;
    locals[4].ty = pair_t;
    const st = try a.dupe(g.Statement, body.statements);
    body.statements = st;
    body.projections = &.{ .{ .field = .{ .index = 0, .ty = word } }, .{ .field = .{ .index = 1, .ty = word } } };
    body.operands = &.{ .{ .copy = .of(@fromBackingInt(1)) }, .{ .copy = .of(@fromBackingInt(2)) }, .{ .copy = .{ .local = @fromBackingInt(3), .path = .{ .start = 1, .len = 1 } } }, .{ .copy = .{ .local = @fromBackingInt(3), .path = .{ .len = 1 } } } };
    for (st[0..2], 0..) |*s, i| s.assign.value = .{ .aggregate = .{ .kind = .tuple, .fields = .{ .start = @intCast(2 * i), .len = 2 } } };
    st[3].assign.value.binary.lhs.copy.path.len = 1;
    st[3].assign.value.binary.rhs.copy.path = .{ .start = 1, .len = 1 };
    try native.runCases(ts, &body, false);
}

test "rust.code borrowed captures dereference the projected pointer field" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const ptr = try ts.make(.{ .ptr = .{ .ty = .i32, .mutability = .not } });
    var table: Table = .{};
    const rec = try sample(a, ts, &table, @splat(ptr));
    var body = try native.parse(a, "2 i32 i32 i32 u64 u64 u64 u64; 3 copy 1; 4 copy 2; 5 copy 3; 6 copy 5; 0 add 6 6; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[3].ty = ptr;
    locals[4].ty = ptr;
    locals[5].ty = rec;
    locals[6].ty = try ts.make(.{ .ptr = .{ .ty = rec, .mutability = .not } });
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    for ([_]u32{ 1, 2, 5 }, [_]usize{ 0, 1, 3 }) |id, i| stmts[i].assign.value = .{ .raw_ref = .{ .mutability = .not, .place = .of(@fromBackingInt(id)) } };
    stmts[2].assign.value = .{ .aggregate = .{ .kind = .{ .adt = .{ .def = ts.get(rec).adt.def, .variant = 0, .args = .no_args } }, .fields = .{ .len = 2 } } };
    body.operands = &.{ .{ .copy = .of(@fromBackingInt(3)) }, .{ .copy = .of(@fromBackingInt(4)) } };
    body.projections = &.{ .deref, .{ .field = .{ .index = 0, .ty = ptr } }, .deref, .deref, .{ .field = .{ .index = 1, .ty = ptr } }, .deref };
    stmts[4].assign.value.binary.lhs.copy.path.len = 3;
    stmts[4].assign.value.binary.rhs.copy.path = .{ .start = 3, .len = 3 };
    var module: @import("../../ir/ssa/mod.zig").Module = .{};
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table }));
    var code = try native.publish(a, &module);
    defer code.deinit();
    const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, id);
    try std.testing.expectEqual(@as(u64, 37), run(34, 3));
    try std.testing.expectEqual(@as(u128, 37), try lower.evaluator.program(a, ts, &body, &.{ 34, 3 }, &.{}, 100, .{ .table = &table }));
}
