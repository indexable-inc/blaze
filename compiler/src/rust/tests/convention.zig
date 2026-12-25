//! One set of signatures, both directions, on every convention this host can call. Zig's own
//! compiler is the oracle: it builds the callees that our code calls, and calls the ones we build.
const std = @import("std");
const host = @import("builtin");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const layout = @import("../layout/mod.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const ids = @import("../ids.zig");
const abi = @import("../code/abi.zig");
const lower = @import("../code/lower.zig");
const native = @import("../../codegen/tests/calling.zig");
const Table = lower.calls.records_api.Table;
const Target = abi.Target;
const A = std.mem.Allocator;
const t = std.testing;
const native_test = @import("../code/native_test.zig");
const Random = std.Random;
const debug = std.debug;

const Kind = enum {
    u8,
    i8,
    u16,
    i16,
    u32,
    i32,
    u64,
    i64,
    u128,
    f16,
    f32,
    f64,
    f128,
    Bytes,
    Small,
    Singles,
    Words,
    Doubles,
    WordDouble,
    DoubleWord,
    Large,
    Huge,
    Lone,
    Three,
    Plane,
    Trio,
    Rect,
    Nested,
    Odd,
    Twelve,
    Mixed,
    Slice,
    Floats,
    Pairs,
    Twin,
    Row,
    Wide,
    Empty,
};

const Bytes = extern struct { a: u8, b: u8 };
const Small = extern struct { a: u8, b: u32 };
const Singles = extern struct { a: f32, b: f32 };
const Words = extern struct { a: u64, b: u64 };
const Doubles = extern struct { a: f64, b: f64 };
const WordDouble = extern struct { a: u64, b: f64 };
const DoubleWord = extern struct { a: f64, b: u64 };
const Large = extern struct { a: u64, b: u64, c: u64 };
const Lone = extern struct { a: f64 };
const Three = extern struct { a: f32, b: f32, c: f32 };
const Plane = extern struct { a: f32, b: f32, c: f32, d: f32 };
const Trio = extern struct { a: f64, b: Doubles };
const Rect = extern struct { a: Doubles, b: Doubles };
const Nested = extern struct { a: u32, b: extern struct { a: u32 } };
const Odd = extern struct { a: [3]u8 };
const Twelve = extern struct { a: [3]u32 };
const Mixed = extern struct { a: f32, b: u32, c: Lone };
/// On our side the floats are in arrays, `ArrayOf`. A C convention sees no difference, but Zig 0.17.1 passes such an
/// array in integer registers on arm64, so its side names each float.
const Floats = Plane;
const Pairs = Rect;

fn ArrayOf(comptime kind: Kind) type {
    return switch (kind) {
        .Floats => extern struct { a: [4]f32 },
        .Pairs => extern struct { a: [2]Doubles },
        .Row => [3]f32,
        else => Zig(kind),
    };
}

const Wide = extern struct { a: u128 };
/// `&[u8]` on our side.
const Slice = extern struct { a: u64, b: u64 };
/// `(u32, u64)` on our side: its bytes start with the second field.
const Twin = extern struct { a: u64, b: u32 };
/// `[f32; 3]` itself on our side.
const Row = Three;
const Empty = extern struct {};
const Huge = extern struct { a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64 };

fn Zig(comptime kind: Kind) type {
    return switch (kind) {
        .u8 => u8,
        .i8 => i8,
        .u16 => u16,
        .i16 => i16,
        .u32 => u32,
        .i32 => i32,
        .u64 => u64,
        .i64 => i64,
        .u128 => u128,
        .f16 => f16,
        .f32 => f32,
        .f64 => f64,
        .f128 => f128,
        inline else => |k| @field(@This(), @tagName(k)),
    };
}

const arity = 12;
const Signature = struct { args: [arity]Kind, result: Kind };

fn all(comptime kind: Kind) Signature {
    return .{ .args = @splat(kind), .result = kind };
}

// Every kind fills all registers and spills. The rest mix classes so that one bank runs out first.
const signatures = blk: {
    // On arm64 Zig 0.17.1 aligns a record of a u128 to 8 on the stack. Clang does as the rows below say, so that
    // kind is only there, as is the empty record, which win64 refuses.
    const every = std.enums.values(Kind);
    const kinds = every[0 .. every.len - 2];
    debug.assert(every[kinds.len] == .Wide and every[kinds.len + 1] == .Empty);
    var out: [kinds.len + 24]Signature = undefined;
    for (kinds, out[0..kinds.len]) |kind, *s| s.* = all(kind);
    var state: u32 = 0x1221;
    for (out[kinds.len..], 0..) |*s, i| {
        for (&s.args) |*arg| {
            state = state *% 1664525 +% 1013904223;
            arg.* = kinds[(state >> 16) % kinds.len];
        }
        s.result = kinds[i % kinds.len];
    }
    break :blk out;
};

/// Zig aligns an f128 to 8 on ARM Darwin. Rust aligns it to 16 everywhere.
fn alignment(comptime T: type) usize {
    return if (T == f128) 16 else @alignOf(T);
}

fn Frame(comptime s: Signature) type {
    const k = s.args;
    return extern struct {
        a0: Zig(k[0]) align(alignment(Zig(k[0]))),
        a1: Zig(k[1]) align(alignment(Zig(k[1]))),
        a2: Zig(k[2]) align(alignment(Zig(k[2]))),
        a3: Zig(k[3]) align(alignment(Zig(k[3]))),
        a4: Zig(k[4]) align(alignment(Zig(k[4]))),
        a5: Zig(k[5]) align(alignment(Zig(k[5]))),
        a6: Zig(k[6]) align(alignment(Zig(k[6]))),
        a7: Zig(k[7]) align(alignment(Zig(k[7]))),
        a8: Zig(k[8]) align(alignment(Zig(k[8]))),
        a9: Zig(k[9]) align(alignment(Zig(k[9]))),
        a10: Zig(k[10]) align(alignment(Zig(k[10]))),
        a11: Zig(k[11]) align(alignment(Zig(k[11]))),
        /// What the callee returns, and what its caller received.
        returned: Zig(s.result) align(alignment(Zig(s.result))),
        received: Zig(s.result) align(alignment(Zig(s.result))),
        /// Where the callee puts its arguments.
        seen: *@This(),
    };
}

fn Callee(comptime s: Signature, comptime target: Target) type {
    const k = s.args;
    const cc = native.callerConvention(target);
    const Result = native.Returned(Zig(s.result), target);
    return struct {
        fn run(
            p: *Frame(s),
            a0: native.Passed(Zig(k[0])),
            a1: native.Passed(Zig(k[1])),
            a2: native.Passed(Zig(k[2])),
            a3: native.Passed(Zig(k[3])),
            a4: native.Passed(Zig(k[4])),
            a5: native.Passed(Zig(k[5])),
            a6: native.Passed(Zig(k[6])),
            a7: native.Passed(Zig(k[7])),
            a8: native.Passed(Zig(k[8])),
            a9: native.Passed(Zig(k[9])),
            a10: native.Passed(Zig(k[10])),
            a11: native.Passed(Zig(k[11])),
        ) callconv(cc) Result {
            const out = p.seen;
            inline for (0..arity) |i| {
                @field(out, name(i)) = native.as(Zig(k[i]), .{ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11 }[i]);
            }
            return native.as(Result, p.returned);
        }
    };
}

fn name(comptime i: usize) []const u8 {
    return ([_][]const u8{ "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7", "a8", "a9", "a10", "a11" })[i];
}

const c_symbol: ids.Symbol = @fromBackingInt(1);

const Types = struct {
    a: A,
    ts: ty.Types,
    table: Table = .{},

    fn record(self: *Types, def: u32, fields: []const ty.Ty) !ty.Ty {
        const term = try self.ts.make(.{ .adt = .{ .def = .fromRaw(def), .args = .no_args } });
        if (self.table.contains(term)) return term;
        const infos = try self.a.alloc(layout.Layout, fields.len);
        for (fields, infos) |field, *info| {
            const e = if (self.ts.tag(field) == .ptr)
                layout.known(.u64, 8).extent()
            else
                try @import("../code/values.zig").layoutOf(self.ts, &self.table, field);
            info.* = .{ .size = e.size, .alignment = e.alignment, .class = e.class, .metadata = e.metadata };
        }
        try self.table.put(self.a, term, .{
            .fields = try self.a.dupe(ty.Ty, fields),
            .info = try layout.held(self.a, try layout.record(self.a, infos, .{ .c = true })),
            .c = true,
        });
        return term;
    }

    fn of(self: *Types, comptime kind: Kind) !ty.Ty {
        if (kind == .Slice) {
            return self.ts.make(.{ .ref = .{
                .region = .re_erased,
                .ty = try self.ts.make(.{ .slice = .{ .elem = .prim(.u8) } }),
                .mutability = .not,
            } });
        }
        if (kind == .Twin) {
            const term = try self.ts.make(.{ .tuple = .{ .elems = try self.ts.list(&.{
                .of(.ty, .prim(.u32)),
                .of(.ty, .prim(.u64)),
            }) } });
            const infos = [_]layout.Layout{ layout.known(.u32, 8).*, layout.known(.u64, 8).* };
            if (!self.table.contains(term)) {
                try self.table.put(self.a, term, .{
                    .fields = try self.a.dupe(ty.Ty, &.{ .prim(.u32), .prim(.u64) }),
                    .info = try layout.held(self.a, try layout.record(self.a, &infos, .{})),
                    .c = false,
                });
            }
            return term;
        }
        return self.zig(ArrayOf(kind), @as(u32, 100) + 100 * @as(u32, @backingInt(kind)));
    }

    /// `def` and the numbers after it name the record and the records in it.
    fn zig(self: *Types, comptime T: type, def: u32) !ty.Ty {
        switch (@typeInfo(T)) {
            .@"struct" => |info| {
                var fields: [info.field_types.len]ty.Ty = undefined;
                inline for (info.field_types, &fields, 1..) |F, *field, i| {
                    field.* = try self.zig(F, def + 10 * @as(u32, i));
                }
                return self.record(def, &fields);
            },
            .array => |info| return self.ts.make(.{ .array = .{
                .elem = try self.zig(info.child, def),
                .len = try self.ts.make(.{ .ct_int = .{
                    .ty = .prim(.usize),
                    .w0 = info.len,
                    .w1 = 0,
                    .w2 = 0,
                    .w3 = 0,
                } }),
            } }),
            else => return .prim(@field(ty.Prim, @typeName(T))),
        }
    }
};

const Built = struct { sig: ty.Sig, caller: g.Body, callee: g.Body };

fn local(index: usize) g.Place {
    return .of(@fromBackingInt(@as(u32, @intCast(index))));
}

/// `caller(target, p)` calls `target(p, p.a0, ..)` and keeps the result in `p.received`.
/// `callee(p, a0, ..)` writes `p.seen` and returns `p.returned`.
fn build(types: *Types, comptime s: Signature, def: u32) !Built {
    const a = types.a;
    const ts = types.ts;
    const word = ty.Ty.prim(.u64);
    var fields: [arity + 3]ty.Ty = undefined;
    inline for (s.args, fields[0..arity]) |kind, *field| field.* = try types.of(kind);
    const result = try types.of(s.result);
    fields[arity] = result;
    fields[arity + 1] = result;
    const ptr = try ts.make(.{ .ptr = .{
        .ty = try ts.make(.{ .adt = .{ .def = .fromRaw(def), .args = .no_args } }),
        .mutability = .mut,
    } });
    fields[arity + 2] = ptr;
    _ = try types.record(def, &fields);
    var tys: [arity + 2]ty.Arg = undefined;
    tys[0] = .of(.ty, ptr);
    for (fields[0..arity], tys[1..][0..arity]) |field, *arg| arg.* = .of(.ty, field);
    tys[arity + 1] = .of(.ty, result);
    const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(&tys), .abi = c_symbol, .flags = .{} } });

    const projections = try a.alloc(g.Projection, 2 * fields.len);
    for (fields, 0..) |field, i| {
        projections[2 * i] = .deref;
        projections[2 * i + 1] = .{ .field = .{ .index = @intCast(i), .ty = field } };
    }
    const Path = struct {
        fn member(base: usize, i: usize) g.Place {
            var p = local(base);
            p.path = .{ .start = @intCast(2 * i), .len = 2 };
            return p;
        }
    };
    const origin = (try native_test.parse(a, "0 u64; ret")).locals[0].origin;
    const origins = try a.alloc(@TypeOf(origin), arity + 2);
    @memset(origins, origin);

    // Locals: result, target, p, then a copy of every argument and the received value.
    var caller = try native_test.parse(a, "2 u64 u64 u64; goto 1; ret");
    const cl = try a.alloc(g.LocalInfo, 3 + arity + 1);
    @memset(cl, .{ .ty = word, .mutable = true, .origin = origin });
    cl[0].ty = .unit;
    cl[1].ty = try ts.make(.{ .fn_ptr = .{ .regions = 0, .sig = sig } });
    cl[2].ty = ptr;
    for (fields[0 .. arity + 1], cl[3..]) |field, *l| l.ty = field;
    caller.locals = cl;
    caller.projections = projections;
    const cs = try a.alloc(g.Statement, arity + 1);
    const operands = try a.alloc(g.Operand, arity + 1);
    operands[0] = .{ .copy = local(2) };
    for (0..arity) |i| {
        cs[i] = .{ .assign = .{ .place = local(3 + i), .value = .{ .use = .{ .copy = Path.member(2, i) } } } };
        operands[1 + i] = .{ .copy = local(3 + i) };
    }
    cs[arity] = .{ .assign = .{
        .place = Path.member(2, arity + 1),
        .value = .{ .use = .{ .copy = local(3 + arity) } },
    } };
    caller.statements = cs;
    caller.statement_origins = origins[0..cs.len];
    caller.operands = operands;
    caller.blocks = try a.dupe(g.BlockInfo, &.{
        .{ .origin = origin, .statements = .{ .len = arity }, .terminator = .{ .call = .{
            .callee = .{ .copy = local(1) },
            .args = .{ .len = arity + 1 },
            .dest = local(3 + arity),
            .target = @fromBackingInt(1),
            .unwind = .unreachable_,
        } } },
        .{ .origin = origin, .statements = .{ .start = arity, .len = 1 }, .terminator = .return_ },
    });

    // Locals: result, p, the arguments, then `p.seen`.
    var callee = try native_test.parse(a, "1 u64 u64; ret");
    const el = try a.alloc(g.LocalInfo, 2 + arity + 1);
    @memset(el, .{ .ty = word, .mutable = true, .origin = origin });
    el[0].ty = result;
    el[1].ty = ptr;
    for (fields[0..arity], el[2..][0..arity]) |field, *l| l.ty = field;
    el[2 + arity].ty = ptr;
    callee.args = arity + 1;
    callee.locals = el;
    callee.projections = projections;
    const es = try a.alloc(g.Statement, arity + 2);
    es[0] = .{ .assign = .{ .place = local(2 + arity), .value = .{ .use = .{ .copy = Path.member(1, arity + 2) } } } };
    for (0..arity) |i| {
        es[1 + i] = .{ .assign = .{
            .place = Path.member(2 + arity, i),
            .value = .{ .use = .{ .copy = local(2 + i) } },
        } };
    }
    es[arity + 1] = .{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .copy = Path.member(1, arity) } } } };
    callee.statements = es;
    callee.statement_origins = origins;
    callee.blocks = try a.dupe(
        g.BlockInfo,
        &.{.{ .origin = origin, .statements = .{ .len = arity + 2 }, .terminator = .return_ }},
    );
    return .{ .sig = sig, .caller = caller, .callee = callee };
}

fn fill(rng: Random, value: anytype) void {
    switch (@typeInfo(@TypeOf(value.*))) {
        .int => value.* = rng.int(@TypeOf(value.*)),
        // Every bit but one that no infinity or NaN is without.
        .float => |f| {
            const Bits = @Int(.unsigned, f.bits);
            value.* = @bitCast(rng.int(Bits) & ~(@as(Bits, 1) << (f.bits - 2)));
        },
        .array => for (value) |*elem| fill(rng, elem),
        .@"struct" => |info| inline for (info.field_names) |field| fill(rng, &@field(value, field)),
        else => comptime unreachable,
    }
}

/// `target` is what the signature names, and `system` is what the code around the call is for.
fn Convention(comptime target: Target, comptime system: Target, comptime s: Signature) type {
    return struct {
        const cc = native.callerConvention(target);
        const F = Frame(s);
        const Caller = *const fn (usize, *F) callconv(native.callerConvention(system)) void;

        fn call(p: *F, callee: usize) void {
            const run: *const @TypeOf(Callee(s, target).run) = @ptrFromInt(callee);
            p.received = native.as(
                Zig(s.result),
                run(
                    p,
                    native.pass(p.a0),
                    native.pass(p.a1),
                    native.pass(p.a2),
                    native.pass(p.a3),
                    native.pass(p.a4),
                    native.pass(p.a5),
                    native.pass(p.a6),
                    native.pass(p.a7),
                    native.pass(p.a8),
                    native.pass(p.a9),
                    native.pass(p.a10),
                    native.pass(p.a11),
                ),
            );
        }

        fn check(comptime what: []const u8, rng: Random, caller: ?Caller, callee: usize) !void {
            errdefer debug.print("{s} {s} args {any} result {t}\n", .{ @tagName(target), what, s.args, s.result });
            for (0..32) |_| {
                var in: F = undefined;
                var seen: F = undefined;
                @memset(std.mem.asBytes(&seen), 0xa5);
                inline for (0..arity) |i| fill(rng, &@field(in, name(i)));
                fill(rng, &in.returned);
                @memset(std.mem.asBytes(&in.received), 0xa5);
                in.seen = &seen;
                if (caller) |run| run(callee, &in) else call(&in, callee);
                inline for (0..arity) |i| {
                    errdefer debug.print("argument {d}\n", .{i});
                    try t.expectEqual(@field(in, name(i)), @field(seen, name(i)));
                }
                try t.expectEqual(in.returned, in.received);
            }
        }
    };
}

/// Where each argument goes: `g` and `v` are the nth registers of `Convention.gp` and `.fp`,
/// `[offset:size]` is a stack slot above the shadow space, `*` an address.
fn describe(a: A, ts: ty.Types, table: *const Table, target: Target, args: []const ty.Ty, named: usize) ![]const u8 {
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    var cursor: abi.Cursor = .{ .target = target };
    const positional = abi.convention.of(target).positional;
    for (args, 0..) |arg, i| {
        if (i == named) cursor.variadic();
        if (i != 0) try w.writeByte(' ');
        var gp = cursor.gp;
        var fp = if (positional) cursor.gp else cursor.fp;
        switch (cursor.next(ts, table, arg) catch |err| {
            try w.writeAll(@errorName(err));
            continue;
        }) {
            .registers => |r| {
                gp += @intFromBool(r.pad);
                for (r.types[0..r.len], 0..) |part, k| {
                    if (k != 0) try w.writeByte('+');
                    const n = if (part.isFloat()) &fp else &gp;
                    try w.print("{c}{d}", .{ @as(u8, if (part.isFloat()) 'v' else 'g'), n.* });
                    n.* += 1;
                }
            },
            .stack => |slot| try w.print("[{d}:{d}]", .{ slot.offset, slot.size }),
            .pointer => |slot| if (slot) |p| try w.print("*[{d}]", .{p.offset}) else try w.print("*g{d}", .{gp}),
        }
    }
    return out.written();
}

fn setup(a: A) !Types {
    const global = try a.create(ty.Global);
    try global.init(a);
    return .{ .a = a, .ts = .{ .global = global } };
}

test "rust.code convention rows place arguments and results as their documents say" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var types = try setup(a);
    defer types.ts.global.deinit();
    const Placed = struct { args: []const Kind, named: usize = 99, expected: std.EnumArray(Target, []const u8) };
    inline for ([_]Placed{
        .{ .args = &@as([10]Kind, @splat(.i8)), .expected = .init(.{
            .apple_arm64 = "g0 g1 g2 g3 g4 g5 g6 g7 [0:1] [1:1]",
            .aapcs64 = "g0 g1 g2 g3 g4 g5 g6 g7 [0:1] [8:1]",
            .sysv = "g0 g1 g2 g3 g4 g5 [0:1] [8:1] [16:1] [24:1]",
            .win64 = "g0 g1 g2 g3 [0:1] [8:1] [16:1] [24:1] [32:1] [40:1]",
            .wasm32 = "g0 g1 g2 g3 g4 g5 g6 g7 g8 g9",
        }) },
        .{ .args = &.{ .u64, .u128, .f64, .f32, .u64, .u64, .u64, .u128, .u64 }, .expected = .init(.{
            .apple_arm64 = "g0 g1+g2 v0 v1 g3 g4 g5 g6+g7 [0:8]",
            .aapcs64 = "g0 g2+g3 v0 v1 g4 g5 g6 [0:16] [16:8]",
            .sysv = "g0 g1+g2 v0 v1 g3 g4 g5 [0:16] [16:8]",
            .win64 = "g0 *g1 v2 v3 [0:8] [8:8] [16:8] *[24] [32:8]",
            .wasm32 = "g0 *g1 v0 v1 g2 g3 g4 *g5 g6",
        }) },
        // A register left by an argument that did not fit is reused only by SysV.
        .{ .args = &.{ .u64, .u64, .u64, .u64, .u64, .u128, .u64 }, .expected = .init(.{
            .apple_arm64 = "g0 g1 g2 g3 g4 g5+g6 g7",
            .aapcs64 = "g0 g1 g2 g3 g4 g6+g7 [0:8]",
            .sysv = "g0 g1 g2 g3 g4 [0:16] g5",
            .win64 = "g0 g1 g2 g3 [0:8] *[8] [16:8]",
            .wasm32 = "g0 g1 g2 g3 g4 *g5 g6",
        }) },
        .{ .args = &.{ .Singles, .Small, .WordDouble, .DoubleWord, .Doubles, .Large, .f64 }, .expected = .init(.{
            .apple_arm64 = "v0+v1 g0 g1+g2 g3+g4 v2+v3 *g5 v4",
            .aapcs64 = "v0+v1 g0 g1+g2 g3+g4 v2+v3 *g5 v4",
            .sysv = "v0 g0 g1+v1 v2+g2 v3+v4 [0:24] v5",
            .win64 = "g0 g1 *g2 *g3 *[0] *[8] [16:8]",
            .wasm32 = "g0 g1 *g2 *g3 *g4 *g5 v0",
        }) },
        .{
            .args = &.{ .f64, .f64, .f64, .f64, .f64, .f64, .f64, .Doubles, .f64, .Singles, .f32, .u8 },
            .expected = .init(.{
                .apple_arm64 = "v0 v1 v2 v3 v4 v5 v6 [0:16] [16:8] [24:8] [32:4] g0",
                .aapcs64 = "v0 v1 v2 v3 v4 v5 v6 [0:16] [16:8] [24:8] [32:4] g0",
                .sysv = "v0 v1 v2 v3 v4 v5 v6 [0:16] v7 [16:8] [24:4] g0",
                .win64 = "v0 v1 v2 v3 [0:8] [8:8] [16:8] *[24] [32:8] [40:8] [48:4] [56:1]",
                .wasm32 = "v0 v1 v2 v3 v4 v5 v6 *g0 v7 g1 v8 g2",
            }),
        },
        // Checked against clang: Apple packs scalars and float records, never other records.
        .{ .args = &.{ .Words, .Words, .Words, .Words, .u8, .Bytes, .Bytes, .u8 }, .expected = .init(.{
            .apple_arm64 = "g0+g1 g2+g3 g4+g5 g6+g7 [0:1] [8:2] [16:2] [24:1]",
            .aapcs64 = "g0+g1 g2+g3 g4+g5 g6+g7 [0:1] [8:2] [16:2] [24:1]",
            .sysv = "g0+g1 g2+g3 g4+g5 [0:16] [16:1] [24:2] [32:2] [40:1]",
            .win64 = "*g0 *g1 *g2 *g3 [0:1] [8:2] [16:2] [24:1]",
            .wasm32 = "*g0 *g1 *g2 *g3 g4 g5 g6 g7",
        }) },
        .{ .args = &.{ .Doubles, .Doubles, .Doubles, .Doubles, .Singles, .Singles, .f32 }, .expected = .init(.{
            .apple_arm64 = "v0+v1 v2+v3 v4+v5 v6+v7 [0:8] [8:8] [16:4]",
            .aapcs64 = "v0+v1 v2+v3 v4+v5 v6+v7 [0:8] [8:8] [16:4]",
            .sysv = "v0+v1 v2+v3 v4+v5 v6+v7 [0:8] [8:8] [16:4]",
            .win64 = "*g0 *g1 *g2 *g3 [0:8] [8:8] [16:4]",
            .wasm32 = "*g0 *g1 *g2 *g3 g4 g5 v0",
        }) },
        .{ .args = &.{ .Three, .Rect, .Floats, .Lone, .Nested, .Twelve, .Mixed }, .expected = .init(.{
            .apple_arm64 = "v0+v1+v2 v3+v4+v5+v6 [0:16] [16:8] g0 g1+g2 g3+g4",
            .aapcs64 = "v0+v1+v2 v3+v4+v5+v6 [0:16] [16:8] g0 g1+g2 g3+g4",
            .sysv = "v0+v1 [0:32] v2+v3 v4 g0 g1+g2 g3+v5",
            .win64 = "*g0 *g1 *g2 g3 [0:8] *[8] *[16]",
            .wasm32 = "*g0 *g1 *g2 g3 g4 *g5 *g6",
        }) },
        // A group of floats is never split, and closes the registers that it does not fit in.
        .{ .args = &.{ .u32, .f64, .f32, .f64, .f64, .f64, .Pairs, .f64, .Three, .u32 }, .expected = .init(.{
            .apple_arm64 = "g0 v0 v1 v2 v3 v4 [0:32] [32:8] [40:12] g1",
            .aapcs64 = "g0 v0 v1 v2 v3 v4 [0:32] [32:8] [40:12] g1",
            .sysv = "g0 v0 v1 v2 v3 v4 [0:32] v5 v6+v7 g1",
            .win64 = "g0 v1 v2 v3 [0:8] [8:8] *[16] [24:8] *[32] [40:4]",
            .wasm32 = "g0 v0 v1 v2 v3 v4 *g1 v5 *g2 g3",
        }) },
        .{ .args = &.{ .Twin, .Row, .u64, .u64, .u64, .u64, .u64, .Twin, .Row, .Row }, .expected = .init(.{
            .apple_arm64 = "g0+g1 v0+v1+v2 g2 g3 g4 g5 g6 [0:16] v3+v4+v5 [16:12]",
            .aapcs64 = "g0+g1 v0+v1+v2 g2 g3 g4 g5 g6 [0:16] v3+v4+v5 [16:12]",
            .sysv = "g0+g1 v0+v1 g2 g3 g4 g5 [0:8] [8:16] v2+v3 v4+v5",
            .win64 = "*g0 *g1 g2 g3 [0:8] [8:8] [16:8] *[24] *[32] *[40]",
            .wasm32 = "*g0 *g1 g2 g3 g4 g5 g6 *g7 *g8 *g9",
        }) },
        .{ .args = &.{ .u64, .Wide, .u64, .Trio, .Odd }, .expected = .init(.{
            .apple_arm64 = "g0 g1+g2 g3 v0+v1+v2 g4",
            .aapcs64 = "g0 g2+g3 g4 v0+v1+v2 g5",
            .sysv = "g0 g1+g2 g3 [0:24] g4",
            .win64 = "g0 *g1 g2 *g3 *[0]",
            .wasm32 = "g0 *g1 g2 *g3 *g4",
        }) },
        .{ .args = &.{ .Words, .Words, .Words, .Words, .u64, .Wide }, .expected = .init(.{
            .apple_arm64 = "g0+g1 g2+g3 g4+g5 g6+g7 [0:8] [16:16]",
            .aapcs64 = "g0+g1 g2+g3 g4+g5 g6+g7 [0:8] [16:16]",
            .sysv = "g0+g1 g2+g3 g4+g5 [0:16] [16:8] [32:16]",
            .win64 = "*g0 *g1 *g2 *g3 [0:8] *[8]",
            .wasm32 = "*g0 *g1 *g2 *g3 g4 *g5",
        }) },
        // As rustc 1.102 passes them.
        .{ .args = &.{ .i32, .Slice, .Empty, .u64, .u64, .u64, .Slice, .i32, .Slice }, .expected = .init(.{
            .apple_arm64 = "g0 g1+g2  g3 g4 g5 g6+g7 [0:4] [8:16]",
            .aapcs64 = "g0 g1+g2  g3 g4 g5 g6+g7 [0:4] [8:16]",
            .sysv = "g0 g1+g2  g3 g4 g5 [0:16] [16:4] [24:16]",
            .win64 = "g0 *g1 GapCEmptyArgument g2 g3 [0:8] *[8] [16:4] *[24]",
            .wasm32 = "g0 *g1 GapCEmptyArgument g2 g3 g4 *g5 g6 *g7",
        }) },
        .{ .args = &.{ .u64, .i32, .f64, .i64 }, .named = 1, .expected = .init(.{
            .apple_arm64 = "g0 [0:4] [8:8] [16:8]",
            .aapcs64 = "g0 g1 v0 g2",
            .sysv = "g0 g1 v0 g2",
            .win64 = "g0 g1 v2 g3",
            .wasm32 = "g0 [0:4] [8:8] [16:8]",
        }) },
    }) |row| {
        var buffer: [arity]ty.Ty = undefined;
        const args = buffer[0..row.args.len];
        for (row.args, args) |kind, *arg| arg.* = switch (kind) {
            inline else => |k| try types.of(k),
        };
        for (std.enums.values(Target)) |target| {
            errdefer debug.print("{t}\n", .{target});
            try t.expectEqualStrings(
                row.expected.get(target),
                try describe(a, types.ts, &types.table, target, args, row.named),
            );
        }
    }
    // `*` marks a result in memory, before the type that the call itself returns.
    inline for ([_]struct { Kind, []const u8 }{
        .{ .u128, "pair64 pair64 pair64 pair64 pair64" },
        .{ .f32, "f32 f32 f32 f32 f32" },
        .{ .f128, "pair_quad pair_quad pair_quad *u64 *u64" },
        .{ .Small, "u64 u64 u64 u64 u64" },
        .{ .Singles, "pair_ff pair_ff f64 u64 u64" },
        .{ .Words, "pair64 pair64 pair64 *u64 *u64" },
        .{ .Slice, "pair64 pair64 pair64 *u64 *u64" },
        .{ .Empty, "void void void void void" },
        .{ .Doubles, "pair_ff pair_ff pair_ff *u64 *u64" },
        .{ .WordDouble, "pair64 pair64 pair_if *u64 *u64" },
        .{ .DoubleWord, "pair64 pair64 pair_fi *u64 *u64" },
        .{ .Large, "*void *void *u64 *u64 *u64" },
        .{ .Three, "floats3 floats3 pair_ff *u64 *u64" },
        .{ .Floats, "floats4 floats4 pair_ff *u64 *u64" },
        .{ .Rect, "floats4 floats4 *u64 *u64 *u64" },
        .{ .Pairs, "floats4 floats4 *u64 *u64 *u64" },
        .{ .Twin, "pair64 pair64 pair64 *u64 *u64" },
        .{ .Row, "floats3 floats3 pair_ff *u64 *u64" },
        .{ .Lone, "f64 f64 f64 u64 u64" },
        .{ .Mixed, "pair64 pair64 pair_if *u64 *u64" },
        .{ .Odd, "u64 u64 u64 *u64 *u64" },
    }) |row| {
        var out: std.Io.Writer.Allocating = .init(a);
        for (std.enums.values(Target), 0..) |target, i| {
            const plan = try abi.Plan.init(types.ts, try types.of(row[0]), target, .{
                .records = &types.table,
                .target = target,
            });
            if (i != 0) try out.writer.writeByte(' ');
            try out.writer.print("{s}{t}", .{ if (plan.indirect or plan.indirect_pair) "*" else "", plan.output });
        }
        errdefer debug.print("{t}\n", .{row[0]});
        try t.expectEqualStrings(row[1], out.written());
    }
}

fn agree(
    comptime target: Target,
    comptime system: Target,
    comptime s: Signature,
    a: A,
    types: *Types,
    built: *const Built,
    rng: Random,
) !bool {
    const ts = types.ts;
    if (target == .sysv and host.zig_backend == .stage2_llvm) {
        // Zig 0.17.1 through LLVM gives two floats on the stack 16 bytes. Clang and Zig's own x86
        // backend give them 8, as the rows above do. Debug builds use LLVM on Windows, not on Linux.
        var cursor: abi.Cursor = .{ .target = target, .gp = if (switch (s.result) {
            .Large, .Huge, .Trio, .Rect, .Pairs => true,
            else => false,
        }) 2 else 1 };
        inline for (s.args) |kind| {
            const passed = try cursor.next(ts, &types.table, try types.of(kind));
            if (kind == .Singles and passed == .stack) return false;
        }
    }
    if (target == .aapcs64 and host.os.tag.isDarwin()) {
        // Zig cannot call AAPCS code here, so run what Apple places alike.
        var args: [arity + 1]ty.Ty = undefined;
        for (&args, ts.items(ts.get(built.sig).sig.tys)[0 .. arity + 1]) |*arg, item| arg.* = item.term();
        if (!std.mem.eql(
            u8,
            try describe(a, ts, &types.table, .aapcs64, &args, 99),
            try describe(a, ts, &types.table, .apple_arm64, &args, 99),
        )) {
            return false;
        }
    }
    errdefer debug.print("{t} on {t} args {any} result {t}\n", .{ target, system, s.args, s.result });
    const C = Convention(target, system, s);
    const zig_callee = @intFromPtr(&Callee(s, target).run);
    const opts: abi.Options = .{
        .records = &types.table,
        .c_abi = .only(c_symbol, if (target == system) "C" else if (target == .sysv) "sysv64" else "win64"),
        .target = system,
    };
    var exported = opts;
    exported.export_c = target;
    var module: ssa.Module = .{};
    const caller = try module.addFunction(a, try lower.lowerWith(a, ts, &built.caller, opts));
    const callee = try module.addFunction(a, try lower.lowerWith(a, ts, &built.callee, exported));
    var forward = try @import("../mono/dispatch.zig").thunk(a, ts, try .ofSig(ts, built.sig), 0, opts);
    // The linker's part: the foreign symbol is a function of this test.
    for (forward.insts.items(.op), forward.insts.items(.lhs), forward.insts.items(.rhs)) |*op, *lo, *hi| {
        if (op.* == .extern_addr) {
            op.* = .const_u64;
            lo.* = @truncate(zig_callee);
            hi.* = @truncate(zig_callee >> 32);
        }
    }
    const thunk = try module.addFunction(a, forward);
    for (module.functions.items) |*f| try ssa.validateFunc(a, f, &module);
    var code = try native.publishAbi(a, &module, system);
    defer code.deinit();
    const run = try code.getFn(C.Caller, caller);
    const exported_at = @intFromPtr(try code.getFn(*const fn () callconv(.c) void, callee));
    const thunk_at = @intFromPtr(try code.getFn(*const fn () callconv(.c) void, thunk));
    try C.check("our call", rng, run, zig_callee);
    try C.check("our export", rng, null, exported_at);
    try C.check("thunk", rng, null, thunk_at);
    try C.check("our call through our thunk", rng, run, thunk_at);
    return true;
}

test "rust.code convention calls, exports and thunks agree with Zig in both directions" {
    if (native.callable.len == 0) return error.SkipZigTest;
    var random = Random.DefaultPrng.init(0x1221);
    const rng = random.random();
    var ran: usize = 0;
    inline for (signatures) |s| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var types = try setup(a);
        defer types.ts.global.deinit();
        const built = try build(&types, s, 1);
        inline for (native.callable) |target| {
            inline for (native.callable) |system| {
                // Only x86-64 code can name the convention of another system.
                if (target == system or host.cpu.arch == .x86_64) {
                    ran += @intFromBool(try agree(target, system, s, a, &types, &built, rng));
                }
            }
        }
    }
    try t.expect(ran >= signatures.len);
}
