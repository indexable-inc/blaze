const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const native = @import("native_test.zig");
const calling = @import("../../codegen/tests/calling.zig");
const lower = @import("lower.zig");
const intrin = @import("intrinsics.zig");
const Atomic = intrin.atomic.Spec;
const testing = std.testing;
const Kind = @FieldType(Atomic, "kind");
const Order = @FieldType(Atomic, "order");
const A = std.mem.Allocator;

fn barrier(kind: Kind) bool {
    return kind == .fence or kind == .compiler_fence;
}

fn legal(kind: Kind, order: Order) bool {
    return switch (kind) {
        .load => order == .relaxed or order == .acquire or order == .seq_cst,
        .store => order == .relaxed or order == .release or order == .seq_cst,
        .fence, .compiler_fence => order != .relaxed,
        .add, .sub, .exchange, .bit_and, .bit_or, .bit_xor, .nand, .min, .max, .compare_exchange => true,
    };
}

fn graph(a: A, ts: ty.Types, word: ty.Ty, item: ty.Ty, kind: Kind) !g.Body {
    const unit = kind == .store or barrier(kind);
    const setup = "3 u64 u64 u64 u64 u64 u64 u64 u64 u64; 4 cast 1; 5 cast 2; 6 copy 4; goto 1";
    const cas = kind == .compare_exchange;
    var body = try native.parse(
        a,
        if (cas)
            "3 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64; 4 cast 1; 5 cast 2; 6 copy 4; 9 cast 3; goto 1; 8 cast 7; 0 cast 4; 8 mul 8 3; 0 add 0 8; 8 cast 7; 0 add 0 8; ret"
        else if (unit)
            setup ++ "; 0 cast 4; ret"
        else
            setup ++ "; 8 cast 7; 0 cast 4; 8 mul 8 3; 0 add 0 8; ret",
    );
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[4].ty = word;
    locals[5].ty = word;
    locals[6].ty = try ts.make(.{ .ptr = .{ .mutability = .mut, .ty = word } });
    locals[7].ty = if (unit) ty.Ty.unit else word;
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    stmts[0].assign.value.cast.ty = word;
    stmts[1].assign.value.cast.ty = word;
    stmts[2].assign.value = .{ .raw_ref = .{ .mutability = .mut, .place = .of(@fromBackingInt(4)) } };
    if (cas) {
        locals[7].ty = try ts.make(.{ .tuple = .{ .elems = try ts.list(&.{ .of(.ty, word), .of(.ty, .bool) }) } });
        locals[9].ty = word;
        stmts[3].assign.value.cast.ty = word;
        body.projections = try a.dupe(
            g.Projection,
            &.{ .{ .field = .{ .index = 0, .ty = word } }, .{ .field = .{ .index = 1, .ty = .bool } } },
        );
        stmts[4].assign.value.cast.value.copy.path.len = 1;
        stmts[8].assign.value.cast.value.copy.path = .{ .start = 1, .len = 1 };
    }
    const args = [_]g.Operand{
        .{ .copy = .of(@fromBackingInt(6)) }, .{ .copy = .of(@fromBackingInt(5)) },
        .{ .copy = .of(@fromBackingInt(9)) },
    };
    const count: usize = if (barrier(kind)) 0 else if (kind == .load) 1 else if (cas) 3 else 2;
    body.operands = try a.dupe(g.Operand, args[0..count]);
    const blocks = try a.dupe(g.BlockInfo, body.blocks);
    body.blocks = blocks;
    blocks[0].terminator = .{ .call = .{
        .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
        .args = .{ .len = @intCast(count) },
        .dest = .of(@fromBackingInt(7)),
        .target = @fromBackingInt(1),
        .unwind = .unreachable_,
    } };
    return body;
}

fn reference(kind: Kind, int: lower.Integer, x: u64, y: u64, factor: u64) u64 {
    const mask = @as(u128, std.math.maxInt(u128)) >> @intCast(128 - @as(u32, int.bits));
    const high = if (int.signed) @as(u128, 1) << @intCast(int.bits - 1) else 0;
    const old = @as(u128, x) & mask;
    const arg = @as(u128, y) & mask;
    const less = (old ^ high) < (arg ^ high);
    const updated = switch (kind) {
        .compare_exchange => if (old == arg) factor else old,
        .load, .fence, .compiler_fence => old,
        .store, .exchange => arg,
        .add => old +% arg,
        .sub => old -% arg,
        .bit_and => old & arg,
        .bit_or => old | arg,
        .bit_xor => old ^ arg,
        .nand => ~(old & arg),
        .min => if (less) old else arg,
        .max => if (less) arg else old,
    };
    const final = ((updated & mask) ^ high) -% high;
    if (kind == .store or barrier(kind)) return @truncate(final);
    return @truncate(final +% @as(
        u128,
        @intFromBool(kind == .compare_exchange and old == arg),
    ) +% ((old ^ high) -% high) *% factor);
}

const Case = struct { atom: Atomic, id: ssa.FnId, body: g.Body };

/// Every order and width of one operation returns the old bits and updates an addressable local.
fn ordered(kind: Kind) !void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const global = try arena.allocator().create(ty.Global);
    try global.init(arena.allocator());
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var scratch = std.heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    var random = std.Random.DefaultPrng.init(19268);
    const rng = random.random();
    for ([_]ty.Prim{ .u8, .i8, .u16, .i16, .u32, .i32, .u64, .i64, .u128, .i128 }) |prim| {
        var batch = std.heap.ArenaAllocator.init(testing.allocator);
        defer batch.deinit();
        const a = batch.allocator();
        const word = ty.Ty.prim(prim);
        const int: lower.Integer = if (lower.wide(ts, word))
            .{ .bits = 128, .signed = prim == .i128 }
        else
            try lower.Integer.of(ts, word);
        var module: ssa.Module = .{};
        var cases: std.ArrayList(Case) = .empty;
        var table: intrin.Table = .{};
        var records: lower.calls.records_api.Table = .{};
        if (lower.wide(ts, word)) {
            try records.put(
                a,
                try ts.make(.{ .tuple = .{ .elems = try ts.list(&.{ .of(.ty, word), .of(.ty, .bool) }) } }),
                .{
                    .fields = &.{ word, .bool },
                    .info = &.{ .size = 32, .alignment = 16, .offsets = &.{ 0, 16 } },
                    .c = false,
                },
            );
        }
        if (barrier(kind) and prim != .u8) continue;
        for (std.enums.values(Order)) |order| {
            if (!legal(kind, order)) continue;
            errdefer std.debug.print("lower {s} {s} {s}\n", .{ @tagName(prim), @tagName(kind), @tagName(order) });
            const atom: Atomic = .{
                .kind = kind,
                .order = order,
                .failure = if (kind == .compare_exchange) .relaxed else null,
            };
            const item = try ts.make(.{ .fn_def = .{
                .def = .fromRaw(@intCast(cases.items.len + 1)),
                .args = .no_args,
            } });
            try table.putAtomic(a, item, atom);
            const body = try graph(a, ts, word, item, kind);
            const id = try module.addFunction(
                a,
                try lower.lowerWith(a, ts, &body, .{ .intrinsics = &table, .records = &records }),
            );
            try ssa.validateFunc(a, &module.functions.items[id], &module);
            try cases.append(a, .{ .atom = atom, .id = id, .body = body });
        }
        var code = try calling.publish(a, &module);
        defer code.deinit();
        for (cases.items) |case| {
            const run = try code.getFn(*const fn (u64, u64, u64) callconv(.c) u64, case.id);
            for (0..512) |_| {
                defer _ = scratch.reset(.retain_capacity);
                const x = rng.int(u64);
                const y = if (case.atom.kind == .compare_exchange and rng.boolean()) x else rng.int(u64);
                const factor = rng.int(u64);
                errdefer std.debug.print("{s} {s} {s} x={x} y={x} factor={x}\n", .{
                    @tagName(prim), @tagName(case.atom.kind), @tagName(case.atom.order),
                    x,              y,                        factor,
                });
                const expected = reference(case.atom.kind, int, x, y, factor);
                const result = try lower.evaluator.program(
                    scratch.allocator(),
                    ts,
                    &case.body,
                    &.{ x, y, factor },
                    &.{},
                    512,
                    .{ .intrinsics = &table, .table = &records },
                );
                try testing.expectEqual(@as(u128, expected), result);
                try testing.expectEqual(expected, run(x, y, factor));
            }
        }
    }
}

// One test per operation, so that the suite's workers share them.
comptime {
    std.debug.assert(std.enums.values(Kind).len == 14);
}

test "rust.code atomic load graphs" {
    try ordered(.load);
}

test "rust.code atomic store graphs" {
    try ordered(.store);
}

test "rust.code atomic fence graphs" {
    try ordered(.fence);
}

test "rust.code atomic compiler_fence graphs" {
    try ordered(.compiler_fence);
}

test "rust.code atomic add graphs" {
    try ordered(.add);
}

test "rust.code atomic sub graphs" {
    try ordered(.sub);
}

test "rust.code atomic exchange graphs" {
    try ordered(.exchange);
}

test "rust.code atomic bit_and graphs" {
    try ordered(.bit_and);
}

test "rust.code atomic bit_or graphs" {
    try ordered(.bit_or);
}

test "rust.code atomic bit_xor graphs" {
    try ordered(.bit_xor);
}

test "rust.code atomic nand graphs" {
    try ordered(.nand);
}

test "rust.code atomic min graphs" {
    try ordered(.min);
}

test "rust.code atomic max graphs" {
    try ordered(.max);
}

test "rust.code atomic compare_exchange graphs" {
    try ordered(.compare_exchange);
}
