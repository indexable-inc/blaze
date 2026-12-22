const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const layout = @import("../layout/mod.zig");
const lower = @import("lower.zig");
const C = lower.Context;
const Slot = @import("places.zig").Slot;
const Pair = @import("wide.zig").Pair;

pub const Table = std.AutoHashMapUnmanaged(ty.Ty, Record);
pub const Record = struct {
    fields: []const ty.Ty,
    info: layout.Layout,
    c: bool,

    pub fn query(cache: anytype, t: ty.Ty) !Record {
        if (cache.types.tag(t) != .adt) return error.ExpectedRecord;
        const a = cache.types.get(t).adt;
        const adt = try cache.items.adt(a.def);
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
    if (info.metadata != .none or info.size != 16 or info.alignment != 8 or record.fields.len != 2 or info.offsets.len != 2 or info.offsets[0] != 0 or info.offsets[1] != 8) return error.GapRecordLayout;
    for (record.fields) |field| if ((try lower.Integer.of(ts, field)).bits != 64) return error.GapRecordField;
    return record;
}

pub fn read(c: *C, op: g.Operand) !Pair {
    const p = switch (op) {
        .copy, .move => |p| p,
        .constant => return error.GapRecordConstant,
    };
    if (p.path.len != 0) return error.GapNestedRecord;
    const s = try c.slot(p);
    _ = try pair(c.ts, c.records, s.t, false);
    return .{ .lo = try c.read(s.id), .hi = try c.read(s.id + 1) };
}

pub fn assign(c: *C, dest: Slot, r: g.Rvalue) !void {
    const rec = try pair(c.ts, c.records, dest.t, false);
    if (dest.derefs != 0) return error.GapNestedRecord;
    const parts: Pair = switch (r) {
        .use => |op| blk: {
            if (try c.operandType(op) != dest.t) return error.InvalidAssignment;
            break :blk try read(c, op);
        },
        .aggregate => |ag| blk: {
            if (ag.kind != .adt or ag.fields.len != 2) return error.InvalidRecord;
            const adt = ag.kind.adt;
            const def = c.ts.get(dest.t).adt;
            if (adt.def != def.def or adt.args != def.args or adt.variant != 0 or adt.active_field != null) return error.InvalidRecord;
            const fields = try lower.range(g.Operand, c.body.operands, ag.fields);
            for (fields, rec.fields) |op, t| if (try c.operandType(op) != t) return error.InvalidField;
            break :blk .{ .lo = try c.operand(fields[0]), .hi = try c.operand(fields[1]) };
        },
        else => return error.GapRecordRvalue,
    };
    try c.write(dest.id, parts.lo);
    try c.write(dest.id + 1, parts.hi);
}

const Def = @import("../ids.zig").Def;
const items = @import("../items/query.zig");
const Database = struct {
    definition: items.Adt,
    pub fn adt(self: *const Database, _: Def) !*const items.Adt {
        return &self.definition;
    }
    pub fn typeOf(_: *const Database, _: Def) !ty.Ty {
        return .prim(.u64);
    }
    pub fn callable(_: *const Database, _: Def) !items.Callable {
        return error.NotCallable;
    }
};

fn sample(a: std.mem.Allocator, ts: ty.Types, table: *Table) !ty.Ty {
    const def = Def.fromRaw(3);
    const t = try ts.make(.{ .adt = .{ .def = def, .args = .no_args } });
    const db: Database = .{ .definition = .{ .kind = .struct_, .repr = .{ .c = true }, .variants = &.{.{ .def = def, .constructor = null, .shape = .record, .fields = &.{ .fromRaw(0), .fromRaw(1) }, .discriminant = .previous_plus_one }} } };
    var cache: layout.Cache(*const Database) = .{ .arena = a, .types = ts, .items = &db };
    try table.put(a, t, try Record.query(&cache, t));
    return t;
}

pub fn check(comptime abi: lower.calls.Target, ts: ty.Types, address: usize, n: u32) !void {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: Table = .{};
    const rec = try sample(a, ts, &table);
    const word = ty.Ty.prim(.u64);
    const symbol: @import("../ids.zig").Symbol = @fromBackingInt(1);
    var body = try native.parse(a, "3 u64 u64 u64 u64 u64 u64; 4 copy 2; goto 1; 0 sub 5 5; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[4].ty = rec;
    locals[5].ty = rec;
    const types = try a.alloc(ty.Arg, n + 3);
    @memset(types, .of(.ty, word));
    types[n] = .of(.ty, rec);
    types[n + 2] = .of(.ty, rec);
    const sig = try ts.make(.{ .sig = .{ .abi = symbol, .tys = try ts.list(types), .flags = .{} } });
    locals[1].ty = try ts.make(.{ .fn_ptr = .{ .sig = sig, .regions = 0 } });
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    stmts[0].assign.value = .{ .aggregate = .{ .kind = .{ .adt = .{ .def = ts.get(rec).adt.def, .variant = 0, .args = .no_args } }, .fields = .{ .len = 2 } } };
    stmts[1].assign.value.binary.lhs.copy.path.len = 1;
    stmts[1].assign.value.binary.rhs.copy.path = .{ .start = 1, .len = 1 };
    body.projections = &.{ .{ .field = .{ .index = 0, .ty = word } }, .{ .field = .{ .index = 1, .ty = word } } };
    const operands = try a.alloc(g.Operand, n + 4);
    body.operands = operands;
    @memset(operands, .{ .copy = .of(@fromBackingInt(2)) });
    operands[1] = .{ .copy = .of(@fromBackingInt(3)) };
    operands[n + 2] = .{ .copy = .of(@fromBackingInt(4)) };
    operands[n + 3] = operands[1];
    const blocks = try a.dupe(g.BlockInfo, body.blocks);
    body.blocks = blocks;
    blocks[0].terminator = .{ .call = .{ .callee = .{ .copy = .of(@fromBackingInt(1)) }, .args = .{ .start = 2, .len = n + 2 }, .dest = .of(@fromBackingInt(5)), .target = @fromBackingInt(1), .unwind = .unreachable_ } };
    var module: @import("../../ir/ssa/mod.zig").Module = .{};
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table, .c_abi = symbol, .target = abi }));
    var code = try native.publishAbi(a, &module, abi);
    defer code.deinit();
    const cc: std.lang.CallingConvention = if (abi == .win64) .{ .x86_64_win = .{} } else .c;
    const run = try code.getFn(*const fn (usize, u64, u64) callconv(cc) u64, id);
    var random = std.Random.DefaultPrng.init(n);
    const rng = random.random();
    for (0..2048) |_| {
        const x = rng.int(u64);
        const y = rng.int(u64);
        errdefer std.debug.print("struct {s} {d} {x} {x}\n", .{ @tagName(abi), n, x, y });
        var total: u64 = 1;
        for (0..n) |_| total = total *% 31 +% x;
        try std.testing.expectEqual((x +% total) -% (y *% 3 +% y), run(address, x, y));
    }
}

const eval = @import("eval.zig");
pub fn evalAggregate(self: *eval.Frame, dst: eval.Slot, ag: @FieldType(g.Rvalue, "aggregate")) !void {
    const rec = try pair(self.ts, self.table, dst.t, false);
    if (ag.fields.len != 2) return error.InvalidRecord;
    const adt = ag.kind.adt;
    const def = self.ts.get(dst.t).adt;
    if (adt.def != def.def or adt.args != def.args or adt.variant != 0 or adt.active_field != null) return error.InvalidRecord;
    const fields = try lower.range(g.Operand, self.body.operands, ag.fields);
    var bits: [2]u128 = undefined;
    for (fields, rec.fields, &bits) |op, t, *v| {
        const val = try self.operand(op);
        if (val.t != t) return error.InvalidField;
        v.* = val.bits;
    }
    for (rec.fields, rec.info.offsets, bits) |t, offset, v| try self.write(.{ .address = try self.mem.offset(dst.address, @intCast(offset)), .t = t }, v);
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
    const rec = try sample(a, ts, &table);
    var body = try native.parse(a, "2 u64 u64 u64 u64; 3 copy 1; 0 sub 3 3; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[3].ty = rec;
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    stmts[0].assign.value = .{ .aggregate = .{ .kind = .{ .adt = .{ .def = ts.get(rec).adt.def, .variant = 0, .args = .no_args } }, .fields = .{ .len = 2 } } };
    stmts[1].assign.value.binary.lhs.copy.path.len = 1;
    stmts[1].assign.value.binary.rhs.copy.path = .{ .start = 1, .len = 1 };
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
        const expected = try eval.evalRecords(scratch.allocator(), ts, &body, &.{ x, y }, &.{}, 100, &table);
        try std.testing.expectEqual(@as(u128, x -% y), expected);
        try std.testing.expectEqual(expected, @as(u128, run(x, y)));
    }
}
