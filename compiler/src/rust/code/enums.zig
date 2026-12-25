const std = @import("std");
const interchangeable = @import("../types/relate.zig").interchangeable;
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const layout = @import("../layout/mod.zig");
const records = @import("records.zig");
const values = @import("values.zig");
const lower = @import("lower.zig");
const eval = @import("eval.zig");
const places = @import("places.zig");
const wide = @import("wide.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const C = lower.Context;
const V = ssa.ValueId;
const testing = std.testing;

/// An enum whose only data is
/// one scalar in one variant travels in registers; any other lives in memory.
pub const Enum = struct {
    count: u32,
    /// Field types of each variant, erased, in declaration order.
    variants: []const []const ty.Ty = &.{},
    /// Declared values, or empty when each variant's value is its index.
    values: []const i128 = &.{},
    /// The variant with data, when the enum travels in registers.
    payload: ?u32 = null,
    elem_width: u8 = 0,
    memory: bool = false,
    info: *const layout.Layout,

    pub fn query(cache: anytype, t: ty.Ty) !Enum {
        const ts: ty.Types = cache.types;
        const a = ts.get(t).adt;
        const adt = try cache.items.adt(a.def);
        if (adt.kind != .enum_ or adt.variants.len > std.math.maxInt(u32)) return error.GapEnum;
        var explicit = false;
        const variants = try cache.arena.alloc([]const ty.Ty, adt.variants.len);
        for (adt.variants, variants) |variant, *types| {
            if (variant.discriminant == .explicit) explicit = true;
            const elems = try cache.arena.alloc(ty.Ty, variant.fields.len);
            for (variant.fields, elems) |id, *out| {
                out.* = try @import("../types/fold.zig").forCode(ts, try cache.fieldType(id, a.args));
            }
            types.* = elems;
        }
        var result: Enum = .{ .count = @intCast(variants.len), .variants = variants, .info = try cache.get(t) };
        if (explicit) result.values = try cache.discriminants(cache.arena, adt);
        switch (result.info.tag) {
            // Its tag is no register word.
            .direct => |width| result.memory = width > 8,
            // E0732: a declared value beside fields needs a fixed representation, which has no niche.
            .niche => if (explicit) return error.InvalidEnum,
            .single, .none => {},
        }
        if (!result.memory) {
            for (variants, 0..) |types, i| {
                if (types.len == 0) continue;
                if (types.len != 1 or
                    result.payload != null or
                    !values.registerField(ts, types[0], (try cache.get(types[0])).size))
                {
                    result.memory = true;
                    break;
                }
                result.payload = @intCast(i);
                result.elem_width = @intCast((try cache.get(types[0])).size);
            }
        }
        // The payload register doubles as a niche tag, so both must be the same bytes.
        switch (result.info.tag) {
            .direct => {},
            .niche => |n| if (n.offset != 0 or
                n.width != result.elem_width or
                result.offset(result.payload.?, 0) != 0)
            {
                result.memory = true;
            },
            .single, .none => if (result.count > 1) {
                result.memory = true;
            },
        }
        if (result.memory) result.payload = null;
        return result;
    }

    pub fn words(e: *const Enum) u2 {
        return if (e.info.tag == .direct and e.payload != null) 2 else 1;
    }

    /// All its bytes are one integer or pointer: the tag of an enum without fields, or a payload with a niche.
    pub fn scalar(e: *const Enum) bool {
        return !e.memory and e.info.size != 0 and switch (e.info.tag) {
            .direct => e.payload == null,
            .niche => e.payload != null,
            .none, .single => false,
        };
    }

    pub fn elem(e: *const Enum) ty.Ty {
        return e.variants[e.payload.?][0];
    }

    /// Register word of a field, for an enum in registers.
    pub fn field(e: *const Enum, variant: ?u32, f: @FieldType(g.Projection, "field")) !u32 {
        _ = try e.fieldOffset(variant, f);
        if (variant.? != e.payload) return error.InvalidField;
        return e.words() - 1;
    }

    pub fn fieldOffset(e: *const Enum, variant: ?u32, f: @FieldType(g.Projection, "field")) !u64 {
        const index = variant orelse return error.MissingDowncast;
        if (index >= e.count or f.index >= e.variants[index].len or e.variants[index][f.index] != f.ty) {
            return error.InvalidField;
        }
        return e.offset(index, f.index);
    }

    fn offset(e: *const Enum, variant: u32, index: u32) u64 {
        return e.info.variants[variant].offsets[index];
    }

    /// The declared value of a variant, as a sign-extended bit pattern.
    pub fn value(e: *const Enum, index: u128) !u128 {
        if (index >= e.count) return error.InvalidVariant;
        return if (e.values.len == 0) index else @bitCast(e.values[@intCast(index)]);
    }

    /// The variant that `value` gives these bits.
    pub fn variantOf(e: *const Enum, bits: u128) !u32 {
        if (e.values.len == 0) return if (bits < e.count) @intCast(bits) else error.InvalidDiscriminant;
        for (e.values, 0..) |v, i| if (@as(u128, @bitCast(v)) == bits) return @intCast(i);
        return error.InvalidDiscriminant;
    }

    /// Whether the tag's bytes sign-extend to the declared values.
    pub fn signed(e: *const Enum) bool {
        for (e.values) |v| if (v < 0) return true;
        return false;
    }

    /// What every tag is less than, where that says more than the width of the tag and fits `Known`.
    fn limit(e: *const Enum) ?@FieldType(ssa.Known, "below") {
        var most: u128 = e.count - 1;
        if (e.values.len != 0) {
            most = 0;
            for (e.values) |v| most = @max(most, @as(u128, @intCast(v)));
        }
        if (most >= layout.mask(e.tagWidth())) return null;
        return std.math.cast(@FieldType(ssa.Known, "below"), most + 1);
    }

    /// The tag's bytes. An enum with one possible variant has none.
    pub fn tagBytes(e: *const Enum) ?struct { offset: u32, size: u8 } {
        return switch (e.info.tag) {
            .direct => |w| .{ .offset = 0, .size = w },
            .niche => |n| .{ .offset = @intCast(n.offset), .size = n.width },
            .none, .single => null,
        };
    }

    fn tagHome(e: *const Enum, base: V) places.Home {
        const at = e.tagBytes();
        return .{ .base = base, .offset = if (at) |x| x.offset else 0, .size = if (at) |x| x.size else 0 };
    }

    /// The halves of a tag of sixteen bytes. Such an enum is always in memory: its payload is no register word.
    fn wideTag(e: *const Enum, base: V) [2]places.Home {
        const at = e.tagHome(base);
        return .{
            .{ .base = base, .offset = at.offset, .size = 8 },
            .{ .base = base, .offset = at.offset + 8, .size = 8 },
        };
    }

    fn tagWidth(e: *const Enum) u8 {
        return if (e.tagBytes()) |at| at.size else 0;
    }

    /// Where a register word lives in memory: the tag first, then the payload.
    /// An untagged enum has only its payload.
    pub fn wordHome(e: *const Enum, base: V, word: u1) places.Home {
        const tag = e.tagWidth();
        if (word == 0 and tag != 0) return .{ .base = base, .size = tag };
        return .{ .base = base, .offset = if (e.payload) |p| @intCast(e.offset(p, 0)) else 0, .size = e.elem_width };
    }

    /// The tag's bits, or null when the variant has none: it holds the niche, or no value of it can exist
    /// and the layout left it out. Code that builds the latter is never reached.
    fn encoded(e: *const Enum, index: u32) !?u128 {
        if (index >= e.count) return error.InvalidVariant;
        return switch (e.info.tag) {
            .direct => |w| try e.value(index) & layout.mask(w),
            .none, .single => null,
            .niche => |n| if (index == n.payload or index < n.first or index > n.last)
                null
            else
                (n.value +% (index - n.first)) & layout.mask(n.width),
        };
    }

    fn fields(
        e: *const Enum,
        ts: ty.Types,
        t: ty.Ty,
        body: *const g.Body,
        ag: @FieldType(g.Rvalue, "aggregate"),
    ) ![]const g.Operand {
        if (ag.kind != .adt) return error.InvalidEnum;
        const a = ag.kind.adt;
        const def = ts.get(t).adt;
        if (def.def != a.def or
            !try interchangeable(ts, def.args, a.args) or
            a.active_field != null or
            a.variant >= e.count)
        {
            return error.InvalidEnum;
        }
        const ops = try lower.range(g.Operand, body.operands, ag.fields);
        if (ops.len != e.variants[a.variant].len) return error.InvalidEnum;
        return ops;
    }
};

pub fn get(table: ?*const records.Table, t: ty.Ty) !*const Enum {
    return if ((try records.lookup(table, t)).enumeration) |e| e else error.ExpectedEnum;
}

/// The place whose discriminant a switch over variants compares.
pub fn subject(body: *const g.Body, block: g.BlockInfo, tag: g.Operand) !g.Place {
    const p = switch (tag) {
        .copy, .move => |p| p,
        .constant => return error.InvalidVariantSwitch,
    };
    const stmts = try lower.range(g.Statement, body.statements, block.statements);
    var i = stmts.len;
    while (i != 0) {
        i -= 1;
        if (stmts[i] == .assign and std.meta.eql(stmts[i].assign.place, p))
            return if (stmts[i].assign.value == .discriminant)
                stmts[i].assign.value.discriminant
            else
                error.InvalidVariantSwitch;
    }
    return error.InvalidVariantSwitch;
}

pub fn load(c: *C, e: *const Enum, base: V) !values.Pair {
    if (e.info.size == 0) return .{ .lo = try c.b.constU64(0), .hi = ssa.NONE };
    return .{
        .lo = try e.wordHome(base, 0).load(c.b),
        .hi = if (e.words() == 2) try e.wordHome(base, 1).load(c.b) else ssa.NONE,
    };
}

pub fn store(c: *C, e: *const Enum, base: V, parts: values.Pair) !void {
    if (e.info.size == 0) return;
    try e.wordHome(base, 0).store(c.b, parts.lo);
    if (e.words() == 2) try e.wordHome(base, 1).store(c.b, parts.hi);
}

pub fn set(c: *C, dest: places.Slot, index: u32) !void {
    const e = try get(c.records, dest.t);
    const tag = try e.encoded(index) orelse return;
    if (e.tagWidth() == 16) {
        const halves = e.wideTag(try dest.address(c));
        for (halves, [2]u64{ @truncate(tag), @intCast(tag >> 64) }) |half, bits| {
            try half.store(c.b, try c.b.constU64(bits));
        }
        return;
    }
    const v = try c.b.constU64(@intCast(tag));
    if (e.memory or dest.projected()) return e.tagHome(try dest.address(c)).store(c.b, v);
    try c.write(dest.id, v);
}

pub fn assign(c: *C, dest: places.Slot, e: *const Enum, r: g.Rvalue) !void {
    switch (r) {
        .aggregate => |ag| {
            const ops = try e.fields(c.ts, dest.t, c.body, ag);
            const variant = ag.kind.adt.variant;
            if (e.memory) {
                try values.aggregate(c, dest, ops, e.variants[variant], e.info.variants[variant].offsets);
                return set(c, dest, variant);
            }
            if (e.info.size == 0) return;
            // The payload word of a unit variant has no Rust value.
            var payload = ssa.NONE;
            if (ops.len == 1) {
                const v = ops[0];
                if (!try interchangeable(c.ts, try c.operandType(v), e.elem())) return error.InvalidField;
                payload = try @import("floats.zig").bits(c.b, try c.operand(v), .u64);
            }
            const tag = try e.encoded(variant);
            if (e.words() == 2) {
                if (payload == ssa.NONE) payload = try c.b.constU64(0);
                return values.put(c, dest, .{ .pair = .{ .lo = try c.b.constU64(@intCast(tag.?)), .hi = payload } });
            }
            // Zero as the tag of another variant is no value of this one.
            if (tag == null and payload != ssa.NONE and e.info.tag == .niche) {
                const n = e.info.tag.niche;
                if ((0 -% n.value) & layout.mask(n.width) <= n.last - n.first) {
                    payload = try c.b.know(payload, .{ .nonzero = true });
                }
            }
            const word = if (tag) |n|
                try c.b.constU64(@intCast(n))
            else if (payload != ssa.NONE)
                payload
            else
                try c.b.constU64(0);
            try values.put(c, dest, .{ .word = word });
        },
        .use => |op| {
            if (!try interchangeable(c.ts, try c.operandType(op), dest.t)) return error.InvalidEnum;
            try values.put(c, dest, try values.read(c, op));
        },
        else => return error.GapEnumRvalue,
    }
}

const NicheTag = @FieldType(layout.Tag, "niche");

/// The truth value of a single comparison is the discriminant in either variant order.
fn binaryTag(n: NicheTag) bool {
    return n.first == n.last and n.first + n.payload == 1;
}

fn wideNiche(b: *ssa.SsaBuilder, tag: wide.Pair, n: NicheTag) !wide.Pair {
    if (binaryTag(n)) {
        const index = try wide.compare(b, if (n.first == 1) .eq else .ne, tag, try wide.constant(b, n.value), false);
        return .{ .lo = index, .hi = try b.constU64(0) };
    }
    const delta = try wide.minus(b, tag, try wide.constant(b, n.value));
    const other = try wide.compare(b, .le, delta, try wide.constant(b, n.last - n.first), false);
    return .{
        .lo = try b.select(.u64, other, try b.add(delta.lo, try b.constU64(n.first)), try b.constU64(n.payload)),
        .hi = try b.constU64(0),
    };
}

/// Both words of the declared value. The upper one counts only for a type of sixteen bytes.
pub fn discriminant(c: *C, p: g.Place) !wide.Pair {
    const s = try c.slot(p);
    const e = try get(c.records, s.t);
    const b = c.b;
    switch (e.info.tag) {
        .none => return wide.constant(b, if (e.count == 0) 0 else try e.value(0)),
        .single => |only| return wide.constant(b, try e.value(only)),
        .direct, .niche => {},
    }
    if (e.tagWidth() == 16) {
        const halves = e.wideTag(try s.address(c));
        const tag: wide.Pair = .{ .lo = try halves[0].load(b), .hi = try halves[1].load(b) };
        if (e.info.tag == .direct) return tag;
        return wideNiche(b, tag, e.info.tag.niche);
    }
    const raw = if (e.memory or s.projected()) try e.tagHome(try s.address(c)).load(b) else try c.read(s.id);
    const zero = try b.constU64(0);
    switch (e.info.tag) {
        .none, .single => unreachable,
        .direct => |w| {
            // The tag is that of a variant, whose number may index a table or be all that a match asks for.
            if (!e.signed()) return .{ .lo = if (e.limit()) |n| try b.know(raw, .{ .below = n }) else raw, .hi = zero };
            const lo = try (lower.Integer{ .bits = @intCast(@as(u16, w) * 8), .signed = true }).extend(b, raw);
            return .{ .lo = lo, .hi = try b.asr(lo, try b.constU64(63)) };
        },
        .niche => |n| {
            if (binaryTag(n)) {
                const mask: u64 = @truncate(layout.mask(n.width));
                const word = if (n.width == e.info.size or e.memory or s.projected())
                    raw
                else
                    try b.bitAnd(raw, try b.constU64(mask));
                const bits = try b.constU64(@as(u64, @truncate(n.value)) & mask);
                return .{ .lo = try b.cmp(if (n.first == 1) .cmp_eq else .cmp_ne, word, bits), .hi = zero };
            }
            const delta = try b.bitAnd(
                try b.sub(raw, try b.constU64(@truncate(n.value))),
                try b.constU64(@truncate(layout.mask(n.width))),
            );
            const other = try b.cmp(.cmp_ule, delta, try b.constU64(n.last - n.first));
            return .{
                .lo = try b.select(.u64, other, try b.add(delta, try b.constU64(n.first)), try b.constU64(n.payload)),
                .hi = zero,
            };
        },
    }
}

pub fn evalSet(frame: *eval.Frame, dest: eval.Slot, index: u32) !void {
    const e = try get(frame.table, dest.t);
    const bits = try e.encoded(index) orelse return;
    const home = e.tagHome(ssa.NONE);
    try frame.mem.write(try frame.mem.offset(dest.address, home.offset), home.size, dest.by(home.size), bits);
}

pub fn evalAggregate(frame: *eval.Frame, dest: eval.Slot, e: *const Enum, ag: @FieldType(g.Rvalue, "aggregate")) !void {
    _ = try e.fields(frame.ts, dest.t, frame.body, ag);
    const variant = ag.kind.adt.variant;
    if (e.info.size != 0) {
        try records.evalFields(frame, dest, ag.fields, e.variants[variant], e.info.variants[variant].offsets);
    }
    try evalSet(frame, dest, variant);
}

pub fn evalDiscriminant(frame: *eval.Frame, s: eval.Slot) !u128 {
    const e = try get(frame.table, s.t);
    switch (e.info.tag) {
        .none => return if (e.count == 0) 0 else e.value(0),
        .single => |only| return e.value(only),
        .direct => |width| {
            const v = try frame.mem.read(s.address, width, s.by(width));
            if (e.values.len == 0) return if (v < e.count) v else error.InvalidDiscriminant;
            for (e.values) |declared| {
                const bits: u128 = @bitCast(declared);
                if (bits & layout.mask(width) == v) return bits;
            }
            return error.InvalidDiscriminant;
        },
        .niche => |n| {
            const bits = frame.mem.read(
                try frame.mem.offset(s.address, @intCast(n.offset)),
                n.width,
                s.by(n.width),
            ) catch |err| {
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
const items = @import("../types/query.zig");
const Database = struct {
    def: items.Adt,
    elem: ty.Ty,

    pub fn adt(db: *const Database, _: Def) !*const items.Adt {
        return &db.def;
    }

    pub fn unsizedTail(_: *const Database, _: Def) !bool {
        return false;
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
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const def = Def.fromRaw(2);
    const t = try ts.make(.{ .adt = .{ .def = def, .args = .no_args } });
    const unit: items.Adt.Variant = .{
        .def = .fromRaw(3),
        .constructor = null,
        .shape = .unit,
        .fields = &.{},
        .discriminant = .previous_plus_one,
    };
    const data: items.Adt.Variant = .{
        .def = .fromRaw(4),
        .constructor = null,
        .shape = .tuple,
        .fields = &.{.fromRaw(6)},
        .discriminant = .previous_plus_one,
    };
    var scratch = std.heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    var random = std.Random.DefaultPrng.init(109);
    const rng = random.random();
    for ([_]ty.Prim{ .u64, .bool, .char }) |prim| {
        const elem = ty.Ty.prim(prim);
        const db: Database = .{
            .def = .{ .kind = .enum_, .variants = &.{ unit, data, unit }, .repr = .{} },
            .elem = elem,
        };
        var cache: layout.Cache(*const Database) = .{ .arena = a, .types = ts, .items = &db };
        var table: records.Table = .{};
        const rec = try records.Record.query(&cache, t);
        try testing.expectEqual(prim != .u64, rec.info.tag == .niche);
        try table.put(a, t, rec);
        for (0..4) |test_case| {
            const index = if (test_case == 3) 1 else test_case;
            var body = try native.parse(
                a,
                if (test_case == 1)
                    "1 u64 u64 u64 u64 u64; 2 copy 1; 3 copy 2; 4 cast 3; 0 add 4 0; ret"
                else
                    "1 u64 u64 u64 u64; 2 copy 1; 3 copy 2; 0 cast 3; ret",
            );
            const locals = try a.dupe(g.LocalInfo, body.locals);
            body.locals = locals;
            locals[1].ty = elem;
            locals[2].ty = t;
            locals[3].ty = t;
            const stmts = try a.dupe(g.Statement, body.statements);
            body.statements = stmts;
            body.operands = &.{.{ .copy = .of(@fromBackingInt(1)) }};
            stmts[0].assign.value = .{ .aggregate = .{
                .kind = .{ .adt = .{ .def = def, .args = .no_args, .variant = @intCast(index) } },
                .fields = .{ .len = @intFromBool(index == 1) },
            } };
            if (test_case == 1) {
                body.projections = &.{ .{ .downcast = 1 }, .{ .field = .{ .index = 0, .ty = elem } } };
                stmts[2].assign.value.cast.value.copy.path.len = 2;
                stmts[3].assign.value = .{ .use = .{ .copy = .of(@fromBackingInt(4)) } };
            } else stmts[2].assign.value = .{ .discriminant = .of(@fromBackingInt(3)) };
            var module: ssa.Module = .{};
            const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .records = &table }));
            var code = try calling.publish(a, &module);
            defer code.deinit();
            const run = try code.getFn(*const fn (u64) callconv(.c) u64, id);
            for (0..2048) |_| {
                defer _ = scratch.reset(.retain_capacity);
                const x: u64 = if (prim == .bool) rng.int(u1) else if (prim == .char) rng.int(u15) else rng.int(u64);
                const expected = try eval.program(scratch.allocator(), ts, &body, &.{x}, &.{}, 64, .{
                    .table = &table,
                });
                try testing.expectEqual(@as(u128, if (test_case == 1) x else index), expected);
                try testing.expectEqual(expected, @as(u128, run(x)));
            }
        }
    }
}

test "rust.code a wide niche with two variants needs only equality" {
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const boundary = @as(u128, 1) << 64;
    for ([_]NicheTag{
        .{ .width = 16, .offset = 0, .first = 0, .last = 0, .payload = 1, .value = 0 },
        .{ .width = 16, .offset = 0, .first = 1, .last = 1, .payload = 0, .value = boundary + 7 },
        .{ .width = 16, .offset = 0, .first = 1, .last = 2, .payload = 0, .value = boundary - 1 },
    }) |n| {
        var b = try ssa.SsaBuilder.init(a, "tag", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const result = try wideNiche(&b, .{ .lo = try b.param(0), .hi = try b.param(1) }, n);
        try b.ret(result.lo);
        const func = try b.finish();
        var module: ssa.Module = .{};
        const id = try module.addFunction(a, func);
        var code = try calling.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, id);
        for ([_]u128{ n.value, n.value + 1, n.value -% 1, n.value ^ boundary, n.value ^ 1, 0 }) |x| {
            const diff = x -% n.value;
            const expected = if (diff <= n.last - n.first) n.first + diff else n.payload;
            try testing.expectEqual(expected, @as(u128, run(@truncate(x), @truncate(x >> 64))));
        }
        if (n.first == n.last) {
            const ops = func.insts.items(.op);
            try testing.expect(std.mem.findScalar(ssa.Op, ops, .select) == null);
            try testing.expect(std.mem.findScalar(ssa.Op, ops, .sub) == null);
        }
    }
}
