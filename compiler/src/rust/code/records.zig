const enums = @import("enums.zig");
const std = @import("std");
const reads = @import("../types/reads.zig");
const interchangeable = @import("../types/relate.zig").interchangeable;
const IdMap = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");
const g = @import("../flow/graph.zig");
const layout = @import("../layout/mod.zig");
const lower = @import("lower.zig");
const C = lower.Context;
const Slot = places.Slot;
const ssa = @import("../../ir/ssa/mod.zig");
const floats = @import("floats.zig");
const Refusal = @import("../types/cache.zig").Fault;
const Pair = @import("wide.zig").Pair;

const values = @import("values.zig");
const places = @import("places.zig");
const heap = std.heap;
const mem = std.mem;
const Allocator = std.mem.Allocator;
const testing = std.testing;

fn registerWidth(ts: ty.Types, t: ty.Ty) u8 {
    if (places.pointer(ts, t)) return ts.word();
    const int = lower.Integer.of(ts, t) catch return 8;
    return int.bytes();
}

fn wordField(ts: ty.Types, t: ty.Ty) bool {
    return values.registerField(ts, t, 8) and registerWidth(ts, t) == 8;
}

/// A type of its own whose fields its declaration gives: a struct, union, enum, closure or coroutine.
pub fn nominal(ts: ty.Types, t: ty.Ty) bool {
    return switch (ts.tag(t)) {
        .adt, .closure, .coroutine, .coroutine_closure => true,
        else => false,
    };
}

/// Each record is written once and stays where it is.
pub const Table = struct {
    at: IdMap(ty.Ty, *const Record) = .empty,
    origins: reads.Origins(ty.Ty) = .{},

    pub const empty: Table = .{};
    /// Pointers that work, by how wide they are.
    const pointers = widths: {
        const all = std.enums.values(layout.Metadata);
        var out: [all.len]Record = undefined;
        for (all) |m| out[@backingInt(m)] = .{ .fields = &.{}, .info = &.{ .metadata = m }, .c = false };
        break :widths out;
    };

    pub fn get(table: *const Table, t: ty.Ty) ?*const Record {
        return table.at.get(t);
    }

    pub fn contains(table: *const Table, t: ty.Ty) bool {
        return table.at.contains(t);
    }

    pub fn put(table: *Table, a: Allocator, t: ty.Ty, rec: Record) !void {
        const own = try a.create(Record);
        own.* = rec;
        try table.at.put(a, t, own);
    }
};
pub const Record = struct {
    fields: []const ty.Ty,
    info: *const layout.Layout,
    c: bool,
    enumeration: ?*const enums.Enum = null,
    /// A union: every field starts at the first byte.
    overlay: bool = false,
    pack: ?u32 = null,
    /// This type has no record. Only a use of the layout reports it.
    refused: ?*const Refused = null,

    /// `why`: the refused item behind `err`, when that is `error.Reported` and the item is known.
    const Refused = struct { err: anyerror, why: ?Refusal };

    /// Its fields, if any, hold no bytes either.
    pub fn emptyRecord(rec: *const Record) bool {
        if (rec.enumeration) |e| return e.info.size == 0 and e.payload == null and !e.memory;
        return rec.info.size == 0 and rec.info.metadata == .none;
    }

    /// One or two scalar fields that fill registers without a memory copy.
    pub fn scalars(rec: *const Record, ts: ty.Types) bool {
        const info = rec.info;
        if (rec.enumeration != null or rec.overlay or info.metadata != .none or info.offsets.len != rec.fields.len) {
            return false;
        }
        if (!rec.compact()) {
            if (info.size != 16 or
                info.alignment != 8 or
                rec.fields.len != 2 or
                info.offsets[0] != 0 or
                info.offsets[1] != 8)
            {
                return false;
            }
            for (rec.fields) |field| if (field != ty.Ty.prim(.f64) and !wordField(ts, field)) return false;
            return true;
        }
        if (info.offsets[0] != 0) return false;
        for (rec.fields, info.offsets) |field, at| {
            const size = if (rec.singles())
                @as(u8, 4)
            else if (values.registerField(ts, field, info.size))
                registerWidth(ts, field)
            else
                return false;
            if ((size > 4 and rec.fields.len != 1) or
                size > info.size or
                at > info.size - size or
                at % size != 0 or
                info.alignment < size)
            {
                return false;
            }
        }
        return true;
    }

    /// Only the vtable knows the alignment of an object, so one starts at the next multiple of it.
    pub const Start = struct { at: u64, dynamic: bool };

    pub fn offset(rec: *const Record, field: @FieldType(g.Projection, "field")) !Start {
        if (field.index >= rec.fields.len or rec.fields[field.index] != field.ty) return error.InvalidField;
        return .{
            .at = rec.info.offsets[field.index],
            .dynamic = rec.info.metadata == .vtable and field.index + 1 == rec.fields.len,
        };
    }

    /// The fields an aggregate fills: all of a struct's, one of a union's.
    fn written(rec: *const Record, ts: ty.Types, t: ty.Ty, kind: g.Aggregate) !g.Range {
        if (kind == .closure) {
            switch (ts.get(t)) {
                inline .closure, .coroutine_closure => |known| if (known.def != kind.closure.def or
                    known.args != kind.closure.args) return error.InvalidRecord,
                else => return error.InvalidRecord,
            }
            return .{ .len = @intCast(rec.fields.len) };
        }
        if (kind != .adt or ts.tag(t) != .adt) return error.InvalidRecord;
        const adt = kind.adt;
        const def = ts.get(t).adt;
        if (adt.def != def.def or
            !try interchangeable(ts, adt.args, def.args) or
            adt.variant != 0 or
            (adt.active_field != null) != rec.overlay)
        {
            return error.InvalidRecord;
        }
        const active = adt.active_field orelse return .{ .len = @intCast(rec.fields.len) };
        if (active >= rec.fields.len) return error.InvalidRecord;
        return .{ .start = active, .len = 1 };
    }

    pub fn compact(rec: *const Record) bool {
        return rec.enumeration == null and
            !rec.overlay and
            rec.info.class != .vector and
            (rec.fields.len == 1 or rec.fields.len == 2) and
            (rec.info.size == 1 or rec.info.size == 2 or rec.info.size == 4 or rec.info.size == 8);
    }

    /// A C function sees such an enum as an integer of its size.
    pub fn number(rec: *const Record) ?lower.Integer {
        const e = rec.enumeration orelse return null;
        return if (e.scalar()) .{ .bits = @intCast(rec.info.size * 8), .signed = e.signed() } else null;
    }

    pub fn singles(rec: *const Record) bool {
        return rec.compact() and
            rec.fields.len == 2 and
            rec.fields[0] == ty.Ty.prim(.f32) and
            rec.fields[1] == ty.Ty.prim(.f32);
    }

    pub fn combine(rec: *const Record, c: *C, pair_value: Pair) !V {
        if (rec.number()) |int| return int.extend(c.b, pair_value.lo);
        if (rec.fields.len == 1) return pair_value.lo;
        const shift = try c.b.constU64(rec.info.offsets[1] * 8);
        const low = if (rec.singles()) try c.b.bitAnd(pair_value.lo, try c.b.constU64(0xffffffff)) else pair_value.lo;
        return c.b.bitOr(low, try c.b.shl(pair_value.hi, shift));
    }

    pub fn split(rec: *const Record, c: *C, dest: Slot, v: V) !void {
        if (rec.number()) |int| return values.put(c, dest, .{ .word = try int.narrow(c.b, v) });
        var parts: [2]V = @splat(ssa.NONE);
        for (rec.fields, rec.info.offsets, 0..) |field, off, i| {
            const int: lower.Integer = if (field == ty.Ty.prim(.f32))
                .{ .bits = 32 }
            else if (places.pointer(c.ts, field))
                .{ .bits = c.ts.word() * 8 }
            else
                try lower.Integer.of(c.ts, field);
            parts[i] = try int.narrow(c.b, try c.b.lsr(v, try c.b.constU64(off * 8)));
        }
        try values.put(
            c,
            dest,
            if (rec.fields.len == 1) .{ .word = parts[0] } else .{ .pair = .{ .lo = parts[0], .hi = parts[1] } },
        );
    }

    pub fn query(cache: anytype, t: ty.Ty) !Record {
        const ts: ty.Types = cache.types;
        if (ts.tag(t) == .tuple) {
            const elems = ts.items(ts.get(t).tuple.elems);
            const fields = try cache.arena.alloc(ty.Ty, elems.len);
            for (elems, fields) |elem, *field| field.* = elem.term();
            return .{ .fields = fields, .info = try cache.get(t), .c = false };
        }
        if (ts.tag(t) == .closure or ts.tag(t) == .coroutine_closure) {
            return .{ .fields = try cache.captures(t), .info = try cache.get(t), .c = false };
        }
        if (ts.tag(t) == .coroutine) {
            return .{ .fields = (try cache.frame(t)).fields, .info = try cache.get(t), .c = false };
        }
        if (ts.tag(t) != .adt) return error.ExpectedRecord;
        const a = cache.types.get(t).adt;
        const adt = try cache.items.adt(a.def);
        if (adt.kind == .enum_) {
            const e = try cache.arena.create(enums.Enum);
            e.* = try .query(cache, t);
            return .{ .fields = &.{}, .info = e.info, .c = adt.repr.c, .enumeration = e };
        }
        if (adt.variants.len != 1) return error.InvalidRecord;
        const ids = adt.variants[0].fields;
        const fields = try cache.arena.alloc(ty.Ty, ids.len);
        for (ids, fields) |id, *field| {
            field.* = try @import("../types/fold.zig").forCode(ts, try cache.fieldType(id, a.args));
        }
        var info = try cache.get(t);
        const overlay = adt.kind == .union_;
        // Neither layout lists offsets, and in both every field is at zero.
        if (overlay or adt.repr.simd) info = try cache.overlaid(info, fields.len);
        return .{ .fields = fields, .info = info, .c = adt.repr.c, .overlay = overlay, .pack = adt.repr.pack };
    }
};

/// Record the layouts that code using a value of type `t` can ask for: its own, those of the
/// fields inside it, and those of all that a place reaches from it by pointers and elements alone:
/// such a step names no type, so nothing else asks for them.
/// The pointee of a field needs only whether the pointer is thin, or types that grow would never end.
pub fn remember(table: *Table, gpa: Allocator, cache: anytype, whole: ty.Ty) !void {
    const ts: ty.Types = cache.types;
    const t = ts.bare(whole);
    try inside(table, gpa, cache, t);
    switch (ts.tag(t)) {
        .adt, .closure, .coroutine, .coroutine_closure, .tuple => if (table.get(t)) |rec| if (rec.refused) |r| {
            if (comptime explains(@TypeOf(cache))) cache.items.why = r.why;
            return r.err;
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

fn inside(table: *Table, gpa: Allocator, cache: anytype, whole: ty.Ty) !void {
    const ts: ty.Types = cache.types;
    const t = ts.bare(whole);
    const r = reads.from(cache.items);
    switch (ts.get(t)) {
        inline .array, .slice => |s| return inside(table, gpa, cache, s.elem),
        inline .ref, .ptr => |p| {
            const tag = ts.tag(p.ty);
            if (tag != .adt and tag != .closure and tag != .coroutine and tag != .coroutine_closure and tag != .tuple) {
                return;
            }
            if (table.contains(t)) return table.origins.met(r, t);
            if (r) |x| x.open();
            defer table.origins.close(r, t);
            if (table.contains(p.ty)) table.origins.met(r, p.ty);
            const known = if (table.get(p.ty)) |pointee|
                if (pointee.refused == null) pointee.info.metadata else null
            else
                null;
            const metadata = if (known) |m| m else cache.metadata(p.ty);
            return if (metadata) |m|
                table.at.put(gpa, t, &Table.pointers[@backingInt(m)])
            else |err|
                table.put(gpa, t, try failed(cache, err));
        },
        .adt, .closure, .coroutine, .coroutine_closure, .tuple => {
            if (t == ty.Ty.unit) return;
            if (table.contains(t)) return table.origins.met(r, t);
            if (r) |x| x.open();
            defer if (r) |x| x.touch(x.close());
            // A field can lead back to it.
            table.origins.made(r, t);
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
    const refused = try cache.arena.create(Record.Refused);
    refused.* = .{ .err = err, .why = why };
    return .{ .fields = &.{}, .info = &.{}, .c = false, .refused = refused };
}

/// Whether the items behind a layout cache say which refused item an answer met.
fn explains(comptime Cache: type) bool {
    const Items = @FieldType(@typeInfo(Cache).pointer.child, "items");
    return @typeInfo(Items) == .pointer and @hasField(@typeInfo(Items).pointer.child, "why");
}

/// The refused item behind the first record without a layout that `whole` reaches as `remember` walks it.
/// Code reads records after the queries ran, so its error can only say that there is one.
pub fn refusal(
    table: *const Table,
    ts: ty.Types,
    whole: ty.Ty,
    seen: *IdMap(ty.Ty, void),
    a: Allocator,
) error{OutOfMemory}!?Refusal {
    const t = ts.bare(whole);
    switch (ts.get(t)) {
        inline .array, .slice => |s| return refusal(table, ts, s.elem, seen, a),
        else => {},
    }
    if ((try seen.getOrPut(a, t)).found_existing) return null;
    if (table.get(t)) |rec| {
        if (rec.refused) |r| if (r.why) |why| return why;
        for (rec.fields) |field| if (try refusal(table, ts, field, seen, a)) |why| return why;
        if (rec.enumeration) |e| {
            for (e.variants) |types| for (types) |field| if (try refusal(table, ts, field, seen, a)) |why| return why;
        }
    }
    return switch (ts.get(t)) {
        inline .ref, .ptr => |p| refusal(table, ts, p.ty, seen, a),
        else => null,
    };
}

/// A record whose fields travel as scalar words.
pub fn pair(ts: ty.Types, table: ?*const Table, t: ty.Ty) !*const Record {
    const record = try lookup(table, t);
    return if (record.scalars(ts)) record else error.ExpectedScalarRecord;
}

pub fn fieldHome(c: *C, rec: *const Record, base: V, index: usize) !places.Home {
    return .{
        .base = base,
        .offset = @intCast(rec.info.offsets[index]),
        .size = if (rec.compact()) try places.width(c.ts, rec.fields[index], c.records) else 8,
    };
}

/// What makes a coroutine writes: the state in which nothing ran, and each capture in the tuple of them.
fn started(
    a: Allocator,
    ts: ty.Types,
    table: ?*const Table,
    t: ty.Ty,
    ag: @FieldType(g.Rvalue, "aggregate"),
    pool: []const g.Operand,
) !struct { operands: []const g.Operand, fields: []const ty.Ty, offsets: []const u64 } {
    const made = ag.kind.coroutine;
    if (ts.tag(t) != .coroutine or !std.meta.eql(ts.get(t).coroutine, .{ .def = made.def, .args = made.args })) {
        return error.InvalidRecord;
    }
    const rec = try lookup(table, t);
    const own = try lower.range(g.Operand, pool, ag.fields);
    const held: *const Record = if (rec.fields[1] == ty.Ty.unit)
        &.{ .fields = &.{}, .info = &.{}, .c = false }
    else
        try lookup(table, rec.fields[1]);
    if (own.len != held.fields.len) return error.InvalidRecord;
    const operands = try a.alloc(g.Operand, own.len + 1);
    const fields = try a.alloc(ty.Ty, own.len + 1);
    const offsets = try a.alloc(u64, own.len + 1);
    @memcpy(operands[1..], own);
    @memcpy(fields[1..], held.fields);
    for (offsets[1..], 0..) |*at, i| at.* = rec.info.offsets[1] + held.info.offsets[i];
    fields[0] = rec.fields[0];
    offsets[0] = rec.info.offsets[0];
    operands[0] = .{ .constant = .{
        .ty = fields[0],
        .value = .{ .term = try numbers.integerTerm(ts, fields[0], 0) },
    } };
    return .{ .operands = operands, .fields = fields, .offsets = offsets };
}

pub fn assign(c: *C, dest: Slot, r: g.Rvalue) !void {
    const rec = try lookup(c.records, dest.t);
    if (rec.enumeration) |e| return enums.assign(c, dest, e, r);
    switch (r) {
        .use => |op| {
            if (!try interchangeable(c.ts, try c.operandType(op), dest.t)) return error.InvalidAssignment;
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
            if (!rec.scalars(c.ts)) {
                return values.aggregate(
                    c,
                    dest,
                    fields,
                    rec.fields[part.start..][0..part.len],
                    rec.info.offsets[part.start..][0..part.len],
                );
            }
            var parts: [2]V = @splat(ssa.NONE);
            for (fields, rec.fields, parts[0..fields.len]) |op, t, *v| {
                if (!try interchangeable(c.ts, try c.operandType(op), t)) return error.InvalidField;
                v.* = try floats.bits(c.b, try c.operand(op), .u64);
            }
            try values.put(
                c,
                dest,
                if (fields.len == 1) .{ .word = parts[0] } else .{ .pair = .{ .lo = parts[0], .hi = parts[1] } },
            );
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

pub fn sample(a: Allocator, ts: ty.Types, table: *Table, fields: [2]ty.Ty) !ty.Ty {
    const def = Def.fromRaw(3);
    const t = try ts.make(.{ .adt = .{ .def = def, .args = .no_args } });
    const db: Database = .{
        .fields = fields,
        .definition = .{
            .kind = .struct_,
            .repr = .{ .c = true },
            .variants = &.{.{
                .def = def,
                .constructor = null,
                .shape = .record,
                .fields = &.{ .fromRaw(0), .fromRaw(1) },
                .discriminant = .previous_plus_one,
            }},
        },
    };
    var cache: layout.Cache(*const Database) = .{ .arena = a, .types = ts, .items = &db };
    try table.put(a, t, try Record.query(&cache, t));
    return t;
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
    try evalFields(
        self,
        dst,
        ag.fields,
        rec.fields[part.start..][0..part.len],
        rec.info.offsets[part.start..][0..part.len],
    );
}

pub fn evalFields(self: *eval.Frame, dst: eval.Slot, ops: g.Range, fields: []const ty.Ty, offsets: []const u64) !void {
    return evalEach(self, dst, try lower.range(g.Operand, self.body.operands, ops), fields, offsets);
}

/// An operand may read the destination, so build the value beside it.
fn evalEach(
    self: *eval.Frame,
    dst: eval.Slot,
    operands: []const g.Operand,
    fields: []const ty.Ty,
    offsets: []const u64,
) !void {
    if (operands.len != fields.len) return error.InvalidRecord;
    const info = try self.shape(dst.t);
    var temp: eval.Slot = .{ .t = dst.t, .address = try self.mem.alloc(self.a, info.size, info.alignment) };
    if (nominal(self.ts, dst.t)) {
        if ((try lookup(self.table, dst.t)).pack) |most| {
            temp.most = temp.by(most);
        }
    }
    for (operands, fields, offsets) |op, t, off| {
        if (op == .constant and !try interchangeable(self.ts, op.constant.ty, t)) return error.InvalidField;
        try self.assign(try temp.part(self.mem, t, off), .{ .use = op });
    }
    try self.mem.copy(dst.address, temp.address, info.size, dst.by(info.alignment), true);
    try self.mem.free(temp.address);
}

test "rust.code record field projections preserve both words" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
            try table.put(a, rec, .{
                .fields = fields,
                .c = true,
                .info = try layout.held(a, try layout.record(a, &.{layout.primitive(.u64, 8)}, .{ .c = true })),
            });
        } else _ = try sample(a, ts, &table, @splat(.prim(.u64)));
        var body = try native.parse(a, "2 u64 u64 u64 u64; 3 copy 1; 0 sub 3 3; ret");
        const locals = try a.dupe(g.LocalInfo, body.locals);
        body.locals = locals;
        locals[3].ty = rec;
        const stmts = try a.dupe(g.Statement, body.statements);
        body.statements = stmts;
        stmts[0].assign.value = .{ .aggregate = .{
            .kind = .{ .adt = .{ .def = ts.get(rec).adt.def, .variant = 0, .args = .no_args } },
            .fields = .{ .len = @intCast(arity) },
        } };
        stmts[1].assign.value.binary.lhs.copy.path.len = 1;
        if (arity == 1) {
            stmts[1].assign.value.binary.rhs.copy = .of(@fromBackingInt(2));
        } else {
            stmts[1].assign.value.binary.rhs.copy.path = .{ .start = 1, .len = 1 };
        }
        body.operands = &.{ .{ .copy = .of(@fromBackingInt(1)) }, .{ .copy = .of(@fromBackingInt(2)) } };
        body.projections = &.{
            .{ .field = .{ .index = 0, .ty = .prim(.u64) } },
            .{ .field = .{ .index = 1, .ty = .prim(.u64) } },
        };
        var module: ssa.Module = .{};
        const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table }));
        var code = try calling.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, id);
        var random = std.Random.DefaultPrng.init(144);
        const rng = random.random();
        var scratch = heap.ArenaAllocator.init(testing.allocator);
        defer scratch.deinit();
        for (0..2048) |_| {
            defer _ = scratch.reset(.retain_capacity);
            const x = rng.int(u64);
            const y = rng.int(u64);
            const expected = try eval.program(scratch.allocator(), ts, &body, &.{ x, y }, &.{}, 100, .{
                .table = &table,
            });
            try testing.expectEqual(@as(u128, x -% y), expected);
            try testing.expectEqual(expected, @as(u128, run(x, y)));
        }
    }
}

pub fn lookup(table: ?*const Table, t: ty.Ty) !*const Record {
    const rec = (table orelse return error.GapRecordLayout).get(t) orelse return error.GapRecordLayout;
    if (rec.refused) |r| return r.err;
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

const V = ssa.ValueId;

test {
    _ = @import("large_oracle.zig");
}

test "rust.code C small records enter through registers and stack" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
        body.projections = &.{
            .{ .field = .{ .index = 0, .ty = first } },
            .{ .field = .{ .index = 1, .ty = second } },
        };
        body.operands = &.{
            .{ .copy = .{ .local = @fromBackingInt(9), .path = .{ .len = 1 } } },
            .{ .copy = .{ .local = @fromBackingInt(1), .path = .{ .start = 1, .len = 1 } } },
        };
        const st = try a.dupe(g.Statement, body.statements);
        body.statements = st;
        st[0].assign.value = .{ .aggregate = .{
            .kind = .{ .adt = .{ .def = ts.get(small).adt.def, .variant = 0, .args = .no_args } },
            .fields = .{ .len = 2 },
        } };
        // Eight words precede the last record. Any host can check where x86 code looks for it.
        if (!fp) {
            for ([_]lower.calls.Target{ .sysv, .win64 }, [_]u8{ 0, 32 }, [_]u8{ 2, 4 }) |target, shadow, word| {
                var module: ssa.Module = .{};
                const id = try module.addFunction(
                    a,
                    try lower.lowerWith(a, ts, &body, .{ .records = &table, .export_c = target, .target = target }),
                );
                const image = try @import("../../codegen/x86_64.zig").compileModule(
                    a,
                    &module,
                    if (target == .win64) .native_windows else .native,
                );
                const code = image.functionBytes(id);
                const lea = "\x4c\x8d\x54\x24"; // lea r10, [rsp + disp8]
                const args = mem.findLast(u8, code, lea) orelse return error.MissingStackArguments;
                // Walk prologue stack adjustments (`push` and `sub rsp, imm`) before `lea r10, [rsp + disp8]`:
                // incoming stack arguments start at `entry_rsp + 8 + shadow`.
                const decode = @import("../../codegen/x86_64/regalloc_decode.zig");
                const check = @import("../../codegen/regalloc_check.zig");
                const dec = decode.Decoder{ .code = code };
                var sp_below_entry: i64 = 0;
                var pos: u32 = 0;
                while (pos < args) {
                    const step = dec.decode(pos) orelse return error.MissingFrame;
                    switch (step.kind) {
                        .push => sp_below_entry += 8,
                        .pop => sp_below_entry -= 8,
                        .sp_set => if (step.a == check.SP) {
                            sp_below_entry -= step.disp;
                        },
                        else => {},
                    }
                    pos = step.next;
                }
                try testing.expect(sp_below_entry > 0);
                try testing.expectEqual(@as(i64, @intCast(code[args + lea.len])), sp_below_entry + 8 + shadow);
                // Direct-register lowering loads [r10 + 8*word] straight into the allocated GP register.
                const maybe_load = dec.decode(@intCast(args + lea.len + 1));
                try testing.expect(maybe_load != null);
                const load = maybe_load.?;
                try testing.expectEqual(.load, load.kind);
                try testing.expectEqual(@as(u8, 8), load.width);
                try testing.expectEqual(@as(u8, 10), load.base);
                try testing.expectEqual(@as(i64, 8 * word), load.disp);
                try testing.expect(load.rd < 16);
            }
        }
        inline for (comptime calling.callable) |target| {
            var module: ssa.Module = .{};
            const id = try module.addFunction(
                a,
                try lower.lowerWith(a, ts, &body, .{ .records = &table, .export_c = target, .target = target }),
            );
            var code = try calling.publishAbi(a, &module, target);
            defer code.deinit();
            const cc = comptime calling.callerConvention(target);
            const run = try code.getFn(
                *const fn (Small, Fill, Fill, Fill, Fill, Fill, Fill, Fill, Small) callconv(cc) Small,
                id,
            );
            var random = std.Random.DefaultPrng.init(100);
            const rng = random.random();
            for (0..2048) |_| {
                const x = if (fp)
                    Small{ .a = rng.float(f32), .b = rng.float(f32) }
                else
                    Small{ .a = rng.int(u8), .b = rng.int(u32) };
                const y = if (fp)
                    Small{ .a = rng.float(f32), .b = rng.float(f32) }
                else
                    Small{ .a = rng.int(u8), .b = rng.int(u32) };
                const actual = run(x, 0, 1, 2, 3, 4, 5, 6, y);
                try testing.expectEqual(y.a, actual.a);
                try testing.expectEqual(x.b, actual.b);
            }
        }
    }
}

pub fn evalTuple(frame: *eval.Frame, dst: eval.Slot, fields: g.Range) !void {
    if (frame.ts.tag(dst.t) != .tuple) return error.InvalidAssignment;
    if (dst.t == ty.Ty.unit) return if (fields.len == 0) {} else error.InvalidAssignment;
    const elems = frame.ts.items(frame.ts.get(dst.t).tuple.elems);
    if (frame.table) |table| {
        if (table.get(dst.t)) |rec| return evalFields(frame, dst, fields, rec.fields, rec.info.offsets);
    }
    if (elems.len != 2) return error.GapTupleLayout;
    const info = try frame.shape(dst.t);
    try evalFields(
        frame,
        dst,
        fields,
        &.{ elems[0].term(), elems[1].term() },
        &.{ @intCast(info.offsets[0]), @intCast(info.offsets[1]) },
    );
}

test "rust.code tuple assignments read aliased fields before writing" {
    const native = @import("native_test.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
    body.operands = &.{
        .{ .copy = .of(@fromBackingInt(1)) },
        .{ .copy = .of(@fromBackingInt(2)) },
        .{ .copy = .{ .local = @fromBackingInt(3), .path = .{ .start = 1, .len = 1 } } },
        .{ .copy = .{ .local = @fromBackingInt(3), .path = .{ .len = 1 } } },
    };
    for (st[0..2], 0..) |*s, i| {
        s.assign.value = .{ .aggregate = .{ .kind = .tuple, .fields = .{ .start = @intCast(2 * i), .len = 2 } } };
    }
    st[3].assign.value.binary.lhs.copy.path.len = 1;
    st[3].assign.value.binary.rhs.copy.path = .{ .start = 1, .len = 1 };
    try native.runCases(ts, &body, false);
}

test "rust.code borrowed captures dereference the projected pointer field" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const ptr = try ts.make(.{ .ptr = .{ .ty = .i32, .mutability = .not } });
    var table: Table = .{};
    const rec = try sample(a, ts, &table, @splat(ptr));
    var body = try native.parse(
        a,
        "2 i32 i32 i32 u64 u64 u64 u64; 3 copy 1; 4 copy 2; 5 copy 3; 6 copy 5; 0 add 6 6; ret",
    );
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[3].ty = ptr;
    locals[4].ty = ptr;
    locals[5].ty = rec;
    locals[6].ty = try ts.make(.{ .ptr = .{ .ty = rec, .mutability = .not } });
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    for ([_]u32{ 1, 2, 5 }, [_]usize{ 0, 1, 3 }) |id, i| {
        stmts[i].assign.value = .{ .raw_ref = .{ .mutability = .not, .place = .of(@fromBackingInt(id)) } };
    }
    stmts[2].assign.value = .{ .aggregate = .{
        .kind = .{ .adt = .{ .def = ts.get(rec).adt.def, .variant = 0, .args = .no_args } },
        .fields = .{ .len = 2 },
    } };
    body.operands = &.{ .{ .copy = .of(@fromBackingInt(3)) }, .{ .copy = .of(@fromBackingInt(4)) } };
    body.projections = &.{
        .deref,                                   .{ .field = .{ .index = 0, .ty = ptr } },
        .deref,                                   .deref,
        .{ .field = .{ .index = 1, .ty = ptr } }, .deref,
    };
    stmts[4].assign.value.binary.lhs.copy.path.len = 3;
    stmts[4].assign.value.binary.rhs.copy.path = .{ .start = 3, .len = 3 };
    var module: ssa.Module = .{};
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table }));
    var code = try calling.publish(a, &module);
    defer code.deinit();
    const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, id);
    try testing.expectEqual(@as(u64, 37), run(34, 3));
    try testing.expectEqual(
        @as(u128, 37),
        try lower.evaluator.program(a, ts, &body, &.{ 34, 3 }, &.{}, 100, .{ .table = &table }),
    );
}

test "rust.code aggregate constructor reads overlapping inputs before filling the caller slot" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const word = ty.Ty.prim(.u64);
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 1, .w1 = 0, .w2 = 0, .w3 = 0 } });
    const array = try ts.make(.{ .array = .{ .elem = word, .len = len } });
    // The array has identical layout but its operand still names memory.
    for ([_]ty.Ty{ word, array }) |field| {
        const ptr = try ts.make(.{ .ptr = .{ .ty = field, .mutability = .not } });
        const def = Def.fromRaw(3);
        const t = try ts.make(.{ .adt = .{ .def = def, .args = .no_args } });
        var table: Table = .{};
        const info = try layout.record(a, &@as([3]layout.Layout, @splat(layout.primitive(.u64, 8))), .{ .c = true });
        try table.put(a, t, .{ .fields = &.{ field, field, field }, .c = true, .info = try layout.held(a, info) });
        var body = try native.parse(a, "3 u64 u64 u64 u64; 0 copy 1; ret");
        const locals = try a.dupe(g.LocalInfo, body.locals);
        body.locals = locals;
        locals[0].ty = t;
        var operands: [3]g.Operand = undefined;
        for (locals[1..], &operands, 1..) |*local, *op, i| {
            local.ty = ptr;
            op.* = .{ .copy = .{ .local = @fromBackingInt(@as(u32, @intCast(i))), .path = .{ .len = 1 } } };
        }
        body.projections = &.{.deref};
        body.operands = &operands;
        body.statements = &.{.{ .assign = .{ .place = .of(.ret), .value = .{ .aggregate = .{
            .kind = .{ .adt = .{ .def = def, .variant = 0, .args = .no_args } },
            .fields = .{ .len = 3 },
        } } } }};
        var module: ssa.Module = .{};
        const f = try lower.lowerWith(a, ts, &body, .{ .records = &table });
        if (field == word) try testing.expect(mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc) == null);
        const id = try module.addFunction(a, f);
        var code = try calling.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (*[3]u64, *const u64, *const u64, *const u64) callconv(.c) void, id);
        var data = [_]u64{ 11, 22, 33 };
        run(&data, &data[2], &data[0], &data[1]);
        try testing.expectEqualSlices(u64, &.{ 33, 11, 22 }, &data);
    }
}

test "rust.code copies of a record keep every bit of its fields through the internal ABI" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const t = try ts.make(.{ .adt = .{ .def = Def.fromRaw(3), .args = .no_args } });
    var table: Table = .{};
    const info = try layout.record(a, &@as([5]layout.Layout, @splat(layout.primitive(.f32, 8))), .{ .c = true });
    try table.put(a, t, .{
        .fields = &.{ .prim(.f32), .prim(.i32), .prim(.u32), .prim(.f32), .prim(.u32) },
        .c = true,
        .info = try layout.held(a, info),
    });
    var body = try native.parse(a, "1 u64 u64; 0 copy 1; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    for (locals) |*local| local.ty = t;
    const f = try lower.lowerWith(a, ts, &body, .{ .records = &table });
    const ops = f.insts.items(.op);
    // From memory to memory no field matters: 20 bytes are two words and a half.
    try testing.expectEqual(3, mem.countScalar(ssa.Op, ops, .load32) + mem.countScalar(ssa.Op, ops, .load64));
    var module: ssa.Module = .{};
    const id = try module.addFunction(a, f);
    var code = try calling.publish(a, &module);
    defer code.deinit();
    const run = try code.getFn(*const fn (*[5]u32, *const [5]u32) callconv(.c) void, id);
    const input = [_]u32{ 0x7fc01234, 0x80000000, 42, 0xff800001, 7 };
    var out: [5]u32 = undefined;
    run(&out, &input);
    try testing.expectEqualSlices(u32, &input, &out);
}
