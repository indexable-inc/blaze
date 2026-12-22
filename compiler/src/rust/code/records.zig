const enums = @import("enums.zig");
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const layout = @import("../layout/mod.zig");
const lower = @import("lower.zig");
const C = lower.Context;
const Slot = @import("places.zig").Slot;
const ssa = @import("../../ir/ssa/mod.zig");
const floats = @import("floats.zig");
const Refusal = @import("../types/cache.zig").Fault;
const Pair = @import("wide.zig").Pair;

const values = @import("values.zig");
fn registerWidth(ts: ty.Types, t: ty.Ty) u8 {
    const int = lower.Integer.of(ts, t) catch return 8;
    return int.bytes();
}
fn wordField(ts: ty.Types, t: ty.Ty) bool {
    return values.registerField(ts, t, 8) and registerWidth(ts, t) == 8;
}

/// A type of its own whose fields its declaration gives: a struct, union, enum, closure or coroutine.
pub fn nominal(ts: ty.Types, t: ty.Ty) bool {
    return switch (ts.tag(t)) {
        .adt, .closure, .coroutine => true,
        else => false,
    };
}

pub const Table = IdMap(ty.Ty, Record);
pub const Record = struct {
    fields: []const ty.Ty,
    info: layout.Layout,
    c: bool,
    enumeration: ?enums.Enum = null,
    /// A union: every field starts at the first byte.
    overlay: bool = false,
    pack: ?u32 = null,
    /// Why this type has no record. Only a use of the layout reports it.
    fault: ?anyerror = null,
    /// The refused item behind `fault`, when that is `error.Reported` and the item is known.
    why: ?Refusal = null,

    /// Its fields, if any, hold no bytes either.
    pub fn emptyRecord(rec: Record) bool {
        if (rec.enumeration) |e| return e.info.size == 0 and e.payload == null and !e.memory;
        return rec.info.size == 0 and rec.info.metadata == .none;
    }
    /// One or two scalar fields that fill registers without a memory copy.
    pub fn scalars(rec: Record, ts: ty.Types) bool {
        const info = rec.info;
        if (rec.enumeration != null or rec.overlay or info.metadata != .none or info.offsets.len != rec.fields.len) return false;
        if (!rec.compact()) {
            if (info.size != 16 or info.alignment != 8 or rec.fields.len != 2 or info.offsets[0] != 0 or info.offsets[1] != 8) return false;
            for (rec.fields) |field| if (field != ty.Ty.prim(.f64) and !wordField(ts, field)) return false;
            return true;
        }
        if (info.offsets[0] != 0) return false;
        for (rec.fields, info.offsets) |field, at| {
            const size = if (rec.singles()) @as(u8, 4) else if (values.registerField(ts, field, info.size)) registerWidth(ts, field) else return false;
            if ((size > 4 and rec.fields.len != 1) or size > info.size or at > info.size - size or at % size != 0 or info.alignment < size) return false;
        }
        return true;
    }
    /// Only the vtable knows the alignment of an object, so one starts at the next multiple of it.
    pub const Start = struct { at: u64, dynamic: bool };
    pub fn offset(rec: Record, field: @FieldType(g.Projection, "field")) !Start {
        if (field.index >= rec.fields.len or rec.fields[field.index] != field.ty) return error.InvalidField;
        return .{ .at = rec.info.offsets[field.index], .dynamic = rec.info.metadata == .vtable and field.index + 1 == rec.fields.len };
    }
    /// The fields an aggregate fills: all of a struct's, one of a union's.
    fn written(rec: Record, ts: ty.Types, t: ty.Ty, kind: g.Aggregate) !g.Range {
        if (kind == .closure) {
            const known = ts.get(t);
            if (known != .closure or !std.meta.eql(known.closure, .{ .def = kind.closure.def, .args = kind.closure.args })) return error.InvalidRecord;
            return .{ .len = @intCast(rec.fields.len) };
        }
        if (kind != .adt or ts.tag(t) != .adt) return error.InvalidRecord;
        const adt = kind.adt;
        const def = ts.get(t).adt;
        if (adt.def != def.def or adt.args != def.args or adt.variant != 0 or (adt.active_field != null) != rec.overlay) return error.InvalidRecord;
        const active = adt.active_field orelse return .{ .len = @intCast(rec.fields.len) };
        if (active >= rec.fields.len) return error.InvalidRecord;
        return .{ .start = active, .len = 1 };
    }
    pub fn compact(rec: Record) bool {
        return rec.enumeration == null and !rec.overlay and rec.info.class != .vector and (rec.fields.len == 1 or rec.fields.len == 2) and (rec.info.size == 1 or rec.info.size == 2 or rec.info.size == 4 or rec.info.size == 8);
    }
    /// A C function sees such an enum as an integer of its size.
    pub fn number(rec: Record) ?lower.Integer {
        const e = rec.enumeration orelse return null;
        return if (e.scalar()) .{ .bits = @intCast(rec.info.size * 8), .signed = e.signed() } else null;
    }
    pub fn singles(rec: Record) bool {
        return rec.compact() and rec.fields.len == 2 and rec.fields[0] == ty.Ty.prim(.f32) and rec.fields[1] == ty.Ty.prim(.f32);
    }
    pub fn combine(rec: Record, c: *C, pair_value: Pair) !V {
        if (rec.number()) |int| return int.extend(c.b, pair_value.lo);
        if (rec.fields.len == 1) return pair_value.lo;
        const shift = try c.b.constU64(rec.info.offsets[1] * 8);
        const low = if (rec.singles()) try c.b.bitAnd(pair_value.lo, try c.b.constU64(0xffffffff)) else pair_value.lo;
        return c.b.bitOr(low, try c.b.shl(pair_value.hi, shift));
    }
    pub fn split(rec: Record, c: *C, dest: Slot, v: V) !void {
        if (rec.number()) |int| return values.put(c, dest, .{ .word = try int.narrow(c.b, v) });
        var parts: [2]V = @splat(ssa.NONE);
        for (rec.fields, rec.info.offsets, 0..) |field, off, i| {
            const int: lower.Integer = if (field == ty.Ty.prim(.f32)) .{ .bits = 32 } else if (@import("places.zig").pointer(c.ts, field)) .{ .bits = 64 } else try lower.Integer.of(c.ts, field);
            parts[i] = try int.narrow(c.b, try c.b.lsr(v, try c.b.constU64(off * 8)));
        }
        try values.put(c, dest, if (rec.fields.len == 1) .{ .word = parts[0] } else .{ .pair = .{ .lo = parts[0], .hi = parts[1] } });
    }
    pub fn query(cache: anytype, t: ty.Ty) !Record {
        const ts: ty.Types = cache.types;
        if (ts.tag(t) == .tuple) {
            const elems = ts.items(ts.get(t).tuple.elems);
            const fields = try cache.arena.alloc(ty.Ty, elems.len);
            for (elems, fields) |elem, *field| field.* = elem.term();
            return .{ .fields = fields, .info = try cache.get(t), .c = false };
        }
        if (ts.tag(t) == .closure) return .{ .fields = try cache.captures(t), .info = try cache.get(t), .c = false };
        if (ts.tag(t) == .coroutine) return .{ .fields = (try cache.frame(t)).fields, .info = try cache.get(t), .c = false };
        if (ts.tag(t) != .adt) return error.ExpectedRecord;
        const a = cache.types.get(t).adt;
        const adt = try cache.items.adt(a.def);
        if (adt.kind == .enum_) {
            const e = try enums.Enum.query(cache, t);
            return .{ .fields = &.{}, .info = e.info, .c = adt.repr.c, .enumeration = e };
        }
        if (adt.variants.len != 1) return error.InvalidRecord;
        const ids = adt.variants[0].fields;
        const fields = try cache.arena.alloc(ty.Ty, ids.len);
        for (ids, fields) |id, *field| field.* = try @import("../types/fold.zig").eraseAll(ts, try cache.fieldType(id, a.args));
        var info = try cache.get(t);
        const overlay = adt.kind == .union_;
        // Neither layout lists offsets, and in both every field is at zero.
        if (overlay or adt.repr.simd) {
            const offsets = try cache.arena.alloc(u64, fields.len);
            @memset(offsets, 0);
            info.offsets = offsets;
        }
        return .{ .fields = fields, .info = info, .c = adt.repr.c, .overlay = overlay, .pack = adt.repr.pack };
    }
};

/// Record the layouts that code using a value of type `t` can ask for: its own, those of the
/// fields inside it, and those of all that a place reaches from it by pointers and elements alone:
/// such a step names no type, so nothing else asks for them.
/// The pointee of a field needs only whether the pointer is thin, or types that grow would never end.
pub fn remember(table: *Table, gpa: std.mem.Allocator, cache: anytype, whole: ty.Ty) !void {
    const ts: ty.Types = cache.types;
    const t = ts.bare(whole);
    try inside(table, gpa, cache, t);
    switch (ts.tag(t)) {
        .adt, .closure, .coroutine, .tuple => if (table.get(t)) |rec| if (rec.fault) |err| {
            if (comptime explains(@TypeOf(cache))) cache.items.why = rec.why;
            return err;
        },
        else => {},
    }
    var at = t;
    while (true) : (try inside(table, gpa, cache, at)) at = ts.bare(switch (ts.get(at)) {
        inline .ref, .ptr => |p| p.ty,
        inline .array, .slice => |s| s.elem,
        else => return,
    });
}
fn inside(table: *Table, gpa: std.mem.Allocator, cache: anytype, whole: ty.Ty) !void {
    const ts: ty.Types = cache.types;
    const t = ts.bare(whole);
    switch (ts.get(t)) {
        inline .array, .slice => |s| return inside(table, gpa, cache, s.elem),
        inline .ref, .ptr => |p| {
            const tag = ts.tag(p.ty);
            if ((tag != .adt and tag != .closure and tag != .coroutine and tag != .tuple) or table.contains(t)) return;
            const known = if (table.get(p.ty)) |pointee| if (pointee.fault == null) pointee.info.metadata else null else null;
            const metadata = if (known) |m| m else cache.metadata(p.ty);
            const rec: Record = if (metadata) |m| .{ .fields = &.{}, .info = .{ .metadata = m }, .c = false } else |err| try failed(cache, err);
            return table.put(gpa, t, rec);
        },
        .adt, .closure, .coroutine, .tuple => {
            if (t == ty.Ty.unit or table.contains(t)) return;
            const rec = Record.query(cache, t) catch |err| try failed(cache, err);
            try table.put(gpa, t, rec);
            for (rec.fields) |field| try inside(table, gpa, cache, field);
            if (rec.enumeration) |e| for (e.variants) |types| for (types) |field| try inside(table, gpa, cache, field);
        },
        else => {},
    }
}
fn failed(cache: anytype, err: anyerror) !Record {
    if (err == error.OutOfMemory) return error.OutOfMemory;
    const why = if (comptime explains(@TypeOf(cache))) if (err == error.Reported) cache.items.why else null else null;
    return .{ .fields = &.{}, .info = .{}, .c = false, .fault = err, .why = why };
}
/// Whether the items behind a layout cache say which refused item an answer met.
fn explains(comptime Cache: type) bool {
    const Items = @FieldType(@typeInfo(Cache).pointer.child, "items");
    return @typeInfo(Items) == .pointer and @hasField(@typeInfo(Items).pointer.child, "why");
}

/// The refused item behind the first record without a layout that `whole` reaches as `remember` walks it.
/// Code reads records after the queries ran, so its error can only say that there is one.
pub fn refusal(table: *const Table, ts: ty.Types, whole: ty.Ty, seen: *IdMap(ty.Ty, void), a: std.mem.Allocator) error{OutOfMemory}!?Refusal {
    const t = ts.bare(whole);
    switch (ts.get(t)) {
        inline .array, .slice => |s| return refusal(table, ts, s.elem, seen, a),
        else => {},
    }
    if ((try seen.getOrPut(a, t)).found_existing) return null;
    if (table.getPtr(t)) |rec| {
        if (rec.why) |why| return why;
        for (rec.fields) |field| if (try refusal(table, ts, field, seen, a)) |why| return why;
        if (rec.enumeration) |e| for (e.variants) |types| for (types) |field| if (try refusal(table, ts, field, seen, a)) |why| return why;
    }
    return switch (ts.get(t)) {
        inline .ref, .ptr => |p| refusal(table, ts, p.ty, seen, a),
        else => null,
    };
}

/// A record whose fields travel as scalar words.
pub fn pair(ts: ty.Types, table: ?*const Table, t: ty.Ty) !Record {
    const record = try lookup(table, t);
    return if (record.scalars(ts)) record else error.ExpectedScalarRecord;
}

pub fn fieldHome(c: *C, rec: Record, base: V, index: usize) !@import("places.zig").Home {
    return .{ .base = base, .offset = @intCast(rec.info.offsets[index]), .size = if (rec.compact()) try @import("places.zig").width(c.ts, rec.fields[index], c.records) else 8 };
}

/// What makes a coroutine writes: the state in which nothing ran, and each capture in the tuple of them.
fn started(a: std.mem.Allocator, ts: ty.Types, table: ?*const Table, t: ty.Ty, ag: @FieldType(g.Rvalue, "aggregate"), pool: []const g.Operand) !struct { operands: []const g.Operand, fields: []const ty.Ty, offsets: []const u64 } {
    const made = ag.kind.coroutine;
    if (ts.tag(t) != .coroutine or !std.meta.eql(ts.get(t).coroutine, .{ .def = made.def, .args = made.args })) return error.InvalidRecord;
    const rec = try lookup(table, t);
    const own = try lower.range(g.Operand, pool, ag.fields);
    const held: Record = if (rec.fields[1] == ty.Ty.unit) .{ .fields = &.{}, .info = .{}, .c = false } else try lookup(table, rec.fields[1]);
    if (own.len != held.fields.len) return error.InvalidRecord;
    const operands = try a.alloc(g.Operand, own.len + 1);
    const fields = try a.alloc(ty.Ty, own.len + 1);
    const offsets = try a.alloc(u64, own.len + 1);
    @memcpy(operands[1..], own);
    @memcpy(fields[1..], held.fields);
    for (offsets[1..], 0..) |*at, i| at.* = rec.info.offsets[1] + held.info.offsets[i];
    fields[0] = rec.fields[0];
    offsets[0] = rec.info.offsets[0];
    operands[0] = .{ .constant = .{ .ty = fields[0], .value = .{ .term = try ts.make(.{ .ct_int = .{ .ty = fields[0], .w0 = 0, .w1 = 0, .w2 = 0, .w3 = 0 } }) } } };
    return .{ .operands = operands, .fields = fields, .offsets = offsets };
}

pub fn assign(c: *C, dest: Slot, r: g.Rvalue) !void {
    const rec = try lookup(c.records, dest.t);
    if (rec.enumeration) |e| return enums.assign(c, dest, e, r);
    switch (r) {
        .use => |op| {
            if (try c.operandType(op) != dest.t) return error.InvalidAssignment;
            try values.put(c, dest, try values.read(c, op));
        },
        .aggregate => |ag| {
            if (ag.kind == .coroutine) {
                const s = try started(c.b.allocator, c.ts, c.records, dest.t, ag, c.body.operands);
                return values.aggregate(c, dest, s.operands, s.fields, s.offsets);
            }
            const part = try rec.written(c.ts, dest.t, ag.kind);
            if (ag.fields.len != part.len) return error.InvalidRecord;
            const fields = try lower.range(g.Operand, c.body.operands, ag.fields);
            if (rec.emptyRecord()) return;
            if (!rec.scalars(c.ts)) return values.aggregate(c, dest, fields, rec.fields[part.start..][0..part.len], rec.info.offsets[part.start..][0..part.len]);
            var parts: [2]V = @splat(ssa.NONE);
            for (fields, rec.fields, parts[0..fields.len]) |op, t, *v| {
                if (try c.operandType(op) != t) return error.InvalidField;
                v.* = try floats.bits(c.b, try c.operand(op), .u64);
            }
            try values.put(c, dest, if (fields.len == 1) .{ .word = parts[0] } else .{ .pair = .{ .lo = parts[0], .hi = parts[1] } });
        },
        else => return error.GapRecordRvalue,
    }
}

const Def = @import("../ids.zig").Def;
const items = @import("../types/query.zig");
const Database = struct {
    definition: items.Adt,
    fields: [2]ty.Ty,
    pub fn adt(self: *const Database, _: Def) !*const items.Adt {
        return &self.definition;
    }
    pub fn unsizedTail(_: *const Database, _: Def) !bool {
        return false;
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
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table, .c_abi = .only(symbol, "C"), .target = abi }));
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
    if (ag.kind == .coroutine) {
        const s = try started(self.a, self.ts, self.table, dst.t, ag, self.body.operands);
        return evalEach(self, dst, s.operands, s.fields, s.offsets);
    }
    const part = try rec.written(self.ts, dst.t, ag.kind);
    try evalFields(self, dst, ag.fields, rec.fields[part.start..][0..part.len], rec.info.offsets[part.start..][0..part.len]);
}
pub fn evalFields(self: *eval.Frame, dst: eval.Slot, ops: g.Range, fields: []const ty.Ty, offsets: []const u64) !void {
    return evalEach(self, dst, try lower.range(g.Operand, self.body.operands, ops), fields, offsets);
}
/// An operand may read the destination, so build the value beside it.
fn evalEach(self: *eval.Frame, dst: eval.Slot, operands: []const g.Operand, fields: []const ty.Ty, offsets: []const u64) !void {
    if (operands.len != fields.len) return error.InvalidRecord;
    const info = try self.shape(dst.t);
    var temp: eval.Slot = .{ .t = dst.t, .address = try self.mem.alloc(self.a, info.size, info.alignment) };
    if (nominal(self.ts, dst.t)) if ((try lookup(self.table, dst.t)).pack) |most| {
        temp.most = temp.by(most);
    };
    for (operands, fields, offsets) |op, t, off| {
        if (op == .constant and op.constant.ty != t) return error.InvalidField;
        try self.assign(try temp.part(self.mem, t, off), .{ .use = op });
    }
    try self.mem.copy(dst.address, temp.address, info.size, dst.by(info.alignment), true);
    try self.mem.free(temp.address);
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
    return (try find(table, t)).*;
}
/// The record in its table, until the table grows.
pub fn find(table: ?*const Table, t: ty.Ty) !*const Record {
    const rec = (table orelse return error.GapRecordLayout).getPtr(t) orelse return error.GapRecordLayout;
    if (rec.fault) |err| return err;
    return rec;
}

/// Behind a pointer that becomes wide, structs differ in their last field alone. This is
/// that field, down to the array or value on one side and the slice or object on the other.
pub const Unsized = struct { from: ty.Ty, to: ty.Ty };
pub fn unsized(ts: ty.Types, table: ?*const Table, from: ty.Ty, to: ty.Ty) !Unsized {
    var at: Unsized = .{ .from = from, .to = to };
    while (at.from != at.to and ts.tag(at.from) == .adt and ts.tag(at.to) == .adt) {
        if (ts.get(at.from).adt.def != ts.get(at.to).adt.def) return error.InvalidUnsize;
        at = .{ .from = try last(table, at.from), .to = try last(table, at.to) };
    }
    return at;
}
/// The slice, `str` or object that decides what a pointer to `t` carries.
pub fn tail(ts: ty.Types, table: ?*const Table, t: ty.Ty) !ty.Ty {
    var at = t;
    while (ts.tag(at) == .adt or ts.tag(at) == .tuple) at = try last(table, at);
    return at;
}
fn last(table: ?*const Table, t: ty.Ty) !ty.Ty {
    const rec = try lookup(table, t);
    if (rec.enumeration != null or rec.overlay or rec.fields.len == 0) return error.InvalidUnsize;
    return rec.fields[rec.fields.len - 1];
}

/// Some byte belongs to an integer or a pointer. Every C convention here passes such a record in memory once it is
/// larger than two words: only floats and vectors alone can take registers then.
pub fn holdsInteger(ts: ty.Types, records: ?*const Table, t: ty.Ty) bool {
    return switch (ts.tag(t)) {
        .ref, .ptr, .fn_ptr => true,
        .prim => if (lower.Integer.of(ts, t)) |_| true else |_| false,
        .array => if (values.layoutOf(ts, records, t)) |info| info.size != 0 and holdsInteger(ts, records, ts.get(t).array.elem) else |_| false,
        .tuple => for (ts.items(ts.get(t).tuple.elems)) |elem| {
            if (holdsInteger(ts, records, elem.term())) break true;
        } else false,
        .adt, .closure, .coroutine => fields: {
            const rec = lookup(records, t) catch break :fields false;
            if (rec.info.class == .vector) break :fields false;
            break :fields for (rec.fields) |field| {
                if (holdsInteger(ts, records, field)) break true;
            } else false;
        },
        else => false,
    };
}

const V = ssa.ValueId;
test {
    _ = @import("large_oracle.zig");
}

test "rust.code only a large C record without integers can take registers" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var table: Table = .{};
    const double = ty.Ty.prim(.f64);
    const flag = ty.Ty.prim(.bool);
    const cases = [_]struct { []const ty.Ty, bool }{
        .{ &.{ double, double, double }, false },
        .{ &.{ double, double, flag }, true },
        .{ &.{ ty.Ty.unit, double, double, double }, false },
    };
    for (cases, 40..) |case, i| for ([_]bool{ false, true }) |nested| {
        const inner = try ts.make(.{ .adt = .{ .def = .fromRaw(@intCast(i)), .args = .no_args } });
        const outer = try ts.make(.{ .adt = .{ .def = .fromRaw(@intCast(i + 40)), .args = .no_args } });
        for ([_]struct { ty.Ty, []const ty.Ty }{ .{ inner, case[0] }, .{ outer, try a.dupe(ty.Ty, &.{inner}) } }) |row| {
            const infos = try a.alloc(layout.Layout, row[1].len);
            for (infos, row[1]) |*info, field| info.* = try values.layoutOf(ts, &table, field);
            try table.put(a, row[0], .{ .fields = row[1], .info = try layout.record(a, infos, .{ .c = true }), .c = true });
        }
        try t.expectEqual(case[1], holdsInteger(ts, &table, if (nested) outer else inner));
    };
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
            const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table, .export_c = target, .target = target }));
            const image = try @import("../../codegen/x86_64.zig").compileModule(a, &module, if (target == .win64) .native_windows else .native);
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
            const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table, .export_c = target, .target = target }));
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

pub fn evalTuple(frame: *eval.Frame, dst: eval.Slot, fields: g.Range) !void {
    if (frame.ts.tag(dst.t) != .tuple) return error.InvalidAssignment;
    if (dst.t == ty.Ty.unit) return if (fields.len == 0) {} else error.InvalidAssignment;
    const elems = frame.ts.items(frame.ts.get(dst.t).tuple.elems);
    if (frame.table) |table| if (table.get(dst.t)) |rec| return evalFields(frame, dst, fields, rec.fields, rec.info.offsets);
    if (elems.len != 2) return error.GapTupleLayout;
    const info = try frame.shape(dst.t);
    try evalFields(frame, dst, fields, &.{ elems[0].term(), elems[1].term() }, &.{ @intCast(info.offsets[0]), @intCast(info.offsets[1]) });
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
