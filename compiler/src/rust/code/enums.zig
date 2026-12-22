const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const layout = @import("../layout/mod.zig");
const records = @import("records.zig");
const values = @import("values.zig");
const lower = @import("lower.zig");
const eval = @import("eval.zig");
const places = @import("places.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const C = lower.Context;
const V = ssa.ValueId;

// The layout cache accepts implicit discriminants. A single nonempty
// variant needs only its index and type even for thousands of unit cases.
pub const Enum = struct {
    count: u32,
    payload: ?u32 = null,
    elem: ?ty.Ty = null,
    elem_width: u8 = 0,
    info: layout.Layout,

    pub fn query(cache: anytype, t: ty.Ty) !Enum {
        const a = cache.types.get(t).adt;
        const adt = try cache.items.adt(a.def);
        if (adt.kind != .enum_ or adt.variants.len == 0 or adt.variants.len > std.math.maxInt(u32)) return error.GapEnum;
        var result: Enum = .{ .count = @intCast(adt.variants.len), .info = try cache.get(t) };
        for (adt.variants, 0..) |variant, i| {
            if (variant.discriminant == .explicit) return error.GapExplicitDiscriminant;
            if (variant.fields.len == 0) continue;
            if (variant.fields.len != 1 or result.payload != null) return error.GapEnumPayload;
            result.payload = @intCast(i);
            const elem = try @import("../types/fold.zig").erase(cache.types, try cache.fieldType(variant.fields[0], a.args));
            if (!values.registerField(cache.types, elem) or (try cache.get(elem)).size > 8) return error.GapEnumPayload;
            result.elem = elem;
            result.elem_width = @intCast((try cache.get(elem)).size);
        }
        switch (result.info.tag) {
            .direct => |width| if (width > 8) return error.GapEnumTag,
            // The payload register doubles as the tag, so both must be the same bytes.
            .niche => |n| if (n.offset != 0 or n.width != result.elem_width or result.offset() != 0) return error.GapEnumNiche,
            .single => if (result.count != 1) return error.GapEnumTag,
            .none => return error.GapEnumTag,
        }
        return result;
    }
    pub fn words(e: Enum) u2 {
        return if (e.info.tag == .direct and e.elem != null) 2 else 1;
    }
    pub fn field(e: Enum, variant: ?u32, f: @FieldType(g.Projection, "field")) !u32 {
        const index = variant orelse return error.MissingDowncast;
        if (index != e.payload or f.index != 0 or f.ty != e.elem) return error.InvalidField;
        return e.words() - 1;
    }
    pub fn offset(e: Enum) u64 {
        return e.info.variants[e.payload.?].offsets[0];
    }
    fn tagWidth(e: Enum) u8 {
        return switch (e.info.tag) {
            .direct => |w| w,
            .niche => |n| n.width,
            .none, .single => 0,
        };
    }
    /// Where a register word lives in memory: the tag first, then the payload.
    /// An untagged enum has only its payload.
    pub fn wordHome(e: Enum, base: V, word: u1) places.Home {
        const tag = e.tagWidth();
        if (word == 0 and tag != 0) return .{ .base = base, .size = tag };
        return .{ .base = base, .offset = if (e.elem == null) 0 else @intCast(e.offset()), .size = e.elem_width };
    }
    fn encoded(e: Enum, index: u32) !?u64 {
        if (index >= e.count) return error.InvalidVariant;
        return switch (e.info.tag) {
            .direct => index,
            .none, .single => null,
            .niche => |n| if (index == n.payload) null else @truncate((n.value +% (index - n.first)) & layout.mask(n.width)),
        };
    }
    fn fields(e: Enum, ts: ty.Types, t: ty.Ty, body: *const g.Body, ag: @FieldType(g.Rvalue, "aggregate")) !?g.Operand {
        if (ag.kind != .adt) return error.InvalidEnum;
        const a = ag.kind.adt;
        const def = ts.get(t).adt;
        if (def.def != a.def or def.args != a.args or a.active_field != null or a.variant >= e.count) return error.InvalidEnum;
        const ops = try lower.range(g.Operand, body.operands, ag.fields);
        if (ops.len != @intFromBool(e.payload == a.variant)) return error.InvalidEnum;
        return if (ops.len == 0) null else ops[0];
    }
};

pub fn get(table: ?*const records.Table, t: ty.Ty) !Enum {
    return (try records.lookup(table, t)).enumeration orelse error.ExpectedEnum;
}
pub fn load(c: *C, e: Enum, base: V) !values.Pair {
    if (e.info.size == 0) return .{ .lo = try c.b.constU64(0), .hi = ssa.NONE };
    return .{ .lo = try e.wordHome(base, 0).load(c.b), .hi = if (e.words() == 2) try e.wordHome(base, 1).load(c.b) else ssa.NONE };
}
pub fn store(c: *C, e: Enum, base: V, parts: values.Pair) !void {
    if (e.info.size == 0) return;
    try e.wordHome(base, 0).store(c.b, parts.lo);
    if (e.words() == 2) try e.wordHome(base, 1).store(c.b, parts.hi);
}
pub fn set(c: *C, dest: places.Slot, index: u32) !void {
    const e = try get(c.records, dest.t);
    const v = try c.b.constU64(try e.encoded(index) orelse return);
    if (dest.projected()) return (places.Home{ .base = try dest.address(c), .size = e.tagWidth() }).store(c.b, v);
    try c.write(dest.id, v);
}
pub fn assign(c: *C, dest: places.Slot, e: Enum, r: g.Rvalue) !void {
    switch (r) {
        .aggregate => |ag| {
            const op = try e.fields(c.ts, dest.t, c.body, ag);
            // The payload word of a unit variant has no Rust value.
            var payload = ssa.NONE;
            if (op) |v| {
                if (try c.operandType(v) != e.elem) return error.InvalidField;
                payload = try @import("floats.zig").bits(c.b, try c.operand(v), .u64);
            }
            const tag = try e.encoded(ag.kind.adt.variant);
            if (e.words() == 2) {
                if (payload == ssa.NONE) payload = try c.b.constU64(0);
                return values.put(c, dest, .{ .pair = .{ .lo = try c.b.constU64(tag.?), .hi = payload } });
            }
            const word = if (tag) |n| try c.b.constU64(n) else if (payload != ssa.NONE) payload else try c.b.constU64(0);
            try values.put(c, dest, .{ .word = word });
        },
        .use => |op| {
            if (try c.operandType(op) != dest.t) return error.InvalidEnum;
            try values.put(c, dest, try values.read(c, op));
        },
        else => return error.GapEnumRvalue,
    }
}
pub fn discriminant(c: *C, p: g.Place) !V {
    const s = try c.slot(p);
    const e = try get(c.records, s.t);
    const b = c.b;
    if (e.info.tag == .none or e.info.tag == .single) return b.constU64(0);
    const raw = if (s.projected()) try (places.Home{ .base = try s.address(c), .size = e.tagWidth() }).load(b) else try c.read(s.id);
    switch (e.info.tag) {
        .none, .single => unreachable,
        .direct => return raw,
        .niche => |n| {
            const delta = try b.bitAnd(try b.sub(raw, try b.constU64(@truncate(n.value))), try b.constU64(@truncate(layout.mask(n.width))));
            const other = try b.cmp(.cmp_ule, delta, try b.constU64(n.last - n.first));
            return b.select(.u64, other, try b.add(delta, try b.constU64(n.first)), try b.constU64(n.payload));
        },
    }
}

pub fn evalSet(frame: *eval.Frame, dest: eval.Slot, index: u32) !void {
    const e = try get(frame.table, dest.t);
    const bits = try e.encoded(index) orelse return;
    const width = switch (e.info.tag) {
        .direct => |w| w,
        .niche => |n| n.width,
        .none, .single => return error.InvalidEnum,
    };
    try frame.mem.write(dest.address, width, width, bits);
}
pub fn evalAggregate(frame: *eval.Frame, dest: eval.Slot, e: Enum, ag: @FieldType(g.Rvalue, "aggregate")) !void {
    if (try e.fields(frame.ts, dest.t, frame.body, ag)) |op| {
        if (op == .constant and op.constant.ty != e.elem) return error.InvalidField;
        try frame.assign(.{ .t = e.elem.?, .address = try frame.mem.offset(dest.address, @intCast(e.offset())) }, .{ .use = op });
    }
    try evalSet(frame, dest, ag.kind.adt.variant);
}
pub fn evalDiscriminant(frame: *eval.Frame, s: eval.Slot) !u128 {
    const e = try get(frame.table, s.t);
    switch (e.info.tag) {
        .none, .single => return 0,
        .direct => |width| {
            const v = try frame.mem.read(s.address, width, width);
            if (v >= e.count) return error.InvalidDiscriminant;
            return v;
        },
        .niche => |n| {
            const bits = frame.mem.read(s.address, n.width, n.width) catch |err| {
                // Only the payload can hold an address.
                if (err != error.PointerAsInteger) return err;
                return n.payload;
            };
            const delta = (bits -% n.value) & layout.mask(n.width);
            return if (delta <= n.last - n.first) delta + n.first else n.payload;
        },
    }
}

const Def = @import("../ids.zig").Def;
const items = @import("../items/query.zig");
const Database = struct {
    def: items.Adt,
    elem: ty.Ty,
    pub fn adt(db: *const Database, _: Def) !*const items.Adt {
        return &db.def;
    }
    pub fn typeOf(db: *const Database, _: Def) !ty.Ty {
        return db.elem;
    }
    pub fn callable(_: *const Database, _: Def) !items.Callable {
        return error.NotCallable;
    }
};

test "rust.code implicit discriminants and niche variants round trip through projections" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const def = Def.fromRaw(2);
    const t = try ts.make(.{ .adt = .{ .def = def, .args = .no_args } });
    const unit: items.Adt.Variant = .{ .def = .fromRaw(3), .constructor = null, .shape = .unit, .fields = &.{}, .discriminant = .previous_plus_one };
    const data: items.Adt.Variant = .{ .def = .fromRaw(4), .constructor = null, .shape = .tuple, .fields = &.{.fromRaw(6)}, .discriminant = .previous_plus_one };
    var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer scratch.deinit();
    var random = std.Random.DefaultPrng.init(109);
    const rng = random.random();
    for ([_]ty.Prim{ .u64, .bool, .char }) |prim| {
        const elem = ty.Ty.prim(prim);
        const db: Database = .{ .def = .{ .kind = .enum_, .variants = &.{ unit, data, unit }, .repr = .{} }, .elem = elem };
        var cache: layout.Cache(*const Database) = .{ .arena = a, .types = ts, .items = &db };
        var table: records.Table = .{};
        const rec = try records.Record.query(&cache, t);
        try std.testing.expectEqual(prim != .u64, rec.info.tag == .niche);
        try table.put(a, t, rec);
        for (0..4) |test_case| {
            const index = if (test_case == 3) 1 else test_case;
            var body = try native.parse(a, if (test_case == 1) "1 u64 u64 u64 u64 u64; 2 copy 1; 3 copy 2; 4 cast 3; 0 add 4 0; ret" else "1 u64 u64 u64 u64; 2 copy 1; 3 copy 2; 0 cast 3; ret");
            const locals = try a.dupe(g.LocalInfo, body.locals);
            body.locals = locals;
            locals[1].ty = elem;
            locals[2].ty = t;
            locals[3].ty = t;
            const stmts = try a.dupe(g.Statement, body.statements);
            body.statements = stmts;
            body.operands = &.{.{ .copy = .of(@fromBackingInt(1)) }};
            stmts[0].assign.value = .{ .aggregate = .{ .kind = .{ .adt = .{ .def = def, .args = .no_args, .variant = @intCast(index) } }, .fields = .{ .len = @intFromBool(index == 1) } } };
            if (test_case == 1) {
                body.projections = &.{ .{ .downcast = 1 }, .{ .field = .{ .index = 0, .ty = elem } } };
                stmts[2].assign.value.cast.value.copy.path.len = 2;
                stmts[3].assign.value = .{ .use = .{ .copy = .of(@fromBackingInt(4)) } };
            } else stmts[2].assign.value = .{ .discriminant = .of(@fromBackingInt(3)) };
            var module: ssa.Module = .{};
            const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table }));
            var code = try native.publish(a, &module);
            defer code.deinit();
            const run = try code.getFn(*const fn (u64) callconv(.c) u64, id);
            for (0..2048) |_| {
                defer _ = scratch.reset(.retain_capacity);
                const x: u64 = if (prim == .bool) rng.int(u1) else if (prim == .char) rng.int(u15) else rng.int(u64);
                const expected = try eval.program(scratch.allocator(), ts, &body, &.{x}, &.{}, 64, .{ .table = &table });
                try std.testing.expectEqual(@as(u128, if (test_case == 1) x else index), expected);
                try std.testing.expectEqual(expected, @as(u128, run(x)));
            }
        }
    }
}
