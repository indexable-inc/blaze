const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig");
const calls = lower.calls;
const places = @import("places.zig");
const eval = @import("eval.zig");
const memory = @import("memory.zig");
const Drop = @FieldType(g.Terminator, "drop");

// Only the owner of the monomorphic instance graph knows which drops
// have been proved trivial. An absent entry is never that proof.
pub const Glue = union(enum) { trivial, item: ty.Ty };
pub const Table = std.AutoHashMapUnmanaged(ty.Ty, Glue);

pub fn resolve(table: ?*const Table, t: ty.Ty) !Glue {
    const map = table orelse return error.GapDrop;
    return map.get(t) orelse error.GapDropGlue;
}

pub fn emit(c: *lower.Context, d: Drop, opts: calls.Options) !void {
    const s = try c.slot(d.place);
    const glue = try resolve(opts.drops, s.t);
    const target = try c.blockId(d.target);
    if (glue == .item) {
        if (d.unwind != .unreachable_) return error.GapDropUnwind;
        const instances = opts.instances orelse return error.GapInstance;
        const instance = instances.get(glue.item) orelse return error.GapInstance;
        if (c.ts.tag(instance.signature) != .sig) return error.InvalidSignature;
        const sig = c.ts.get(instance.signature).sig;
        const types = c.ts.items(sig.tys);
        if (sig.abi != .empty or sig.flags.variadic or types.len != 2 or types[0].sort != .ty or types[1].sort != .ty or types[1].term() != ty.Ty.unit) return error.InvalidDropSignature;
        try checkReceiver(c.ts, s.t, types[0].term());
        try places.thinWith(c.ts, types[0].term(), c.records);
        const b = c.b;
        const ptr = try @import("floats.zig").bits(b, try s.address(c), .u64);
        _ = try b.invoke(.{ .direct = instance.id }, .{ .params = &.{.u64}, .result = .void }, &.{ptr});
    }
    try c.b.jump(target);
}

pub fn checkReceiver(ts: ty.Types, t: ty.Ty, receiver: ty.Ty) !void {
    if (ts.tag(receiver) != .ptr) return error.InvalidDropSignature;
    const ptr = ts.get(receiver).ptr;
    if (ptr.ty != t or ptr.mutability != .mut) return error.InvalidDropSignature;
}

pub const Functions = struct {
    by_type: std.AutoHashMapUnmanaged(ty.Ty, memory.Pointer) = .empty,
    by_address: std.AutoHashMapUnmanaged(u32, ty.Ty) = .empty,

    pub fn deinit(f: *Functions, a: std.mem.Allocator) void {
        f.by_type.deinit(a);
        f.by_address.deinit(a);
    }
    pub fn reify(f: *Functions, frame: *eval.Frame, dst: eval.Slot, op: g.Operand) !void {
        if (op != .constant or op.constant.value != .zero_sized or frame.ts.tag(op.constant.ty) != .fn_def or frame.ts.tag(dst.t) != .fn_ptr) return error.GapFunctionItem;
        const item = op.constant.ty;
        const slot = try f.by_type.getOrPut(frame.a, item);
        if (!slot.found_existing) {
            const p = try frame.mem.alloc(frame.a, 0, 1);
            try frame.mem.freeze(p);
            slot.value_ptr.* = p;
            try f.by_address.put(frame.a, p.id, item);
        }
        try frame.mem.writePointer(dst.address, 8, slot.value_ptr.*);
    }
    pub fn callee(f: *Functions, frame: *eval.Frame, op: g.Operand) !ty.Ty {
        const src = switch (op) {
            .constant => |k| {
                if (k.value != .zero_sized) return error.GapFunctionItem;
                return k.ty;
            },
            .copy, .move => |p| try frame.place(p),
        };
        if (frame.ts.tag(src.t) != .fn_ptr) return error.GapCallee;
        const ptr = try frame.mem.readPointer(src.address, 8);
        if (ptr.offset != 0) return error.InvalidFunctionAddress;
        try frame.consume(op, src);
        return f.by_address.get(ptr.id) orelse error.InvalidFunctionAddress;
    }
};

test "rust.code drop glue observes fields and mutates the original pointee" {
    const native = @import("native_test.zig");
    const layout = @import("../layout/mod.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const word = ty.Ty.prim(.u64);
    const ptr = try ts.make(.{ .ptr = .{ .ty = word, .mutability = .mut } });
    const record = try ts.make(.{ .adt = .{ .def = .fromRaw(4), .args = .no_args } });
    const receiver = try ts.make(.{ .ptr = .{ .ty = record, .mutability = .mut } });
    const item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(6), .args = .no_args } });
    const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(&.{ .of(.ty, receiver), .of(.ty, .unit) }), .abi = .empty, .flags = .{} } });
    var records: calls.records_api.Table = .{};
    try records.put(a, record, .{ .info = try layout.record(a, &.{ layout.pointer(false, .none), layout.primitive(.u64) }, .{ .c = true }), .fields = &.{ ptr, word }, .c = true });
    var caller = try native.parse(a, "2 u64 u64 u64 u64 u64; 3 copy 1; 4 copy 2; goto 1; 0 copy 1; ret");
    const locals = try a.dupe(g.LocalInfo, caller.locals);
    caller.locals = locals;
    locals[3].ty = ptr;
    locals[4].ty = record;
    const stmts = try a.dupe(g.Statement, caller.statements);
    caller.statements = stmts;
    stmts[0].assign.value = .{ .raw_ref = .{ .mutability = .mut, .place = .of(@fromBackingInt(1)) } };
    stmts[1].assign.value = .{ .aggregate = .{ .kind = .{ .adt = .{ .def = .fromRaw(4), .variant = 0, .args = .no_args } }, .fields = .{ .len = 2 } } };
    caller.operands = &.{ .{ .copy = .of(@fromBackingInt(3)) }, .{ .copy = .of(@fromBackingInt(2)) } };
    const blocks = try a.dupe(g.BlockInfo, caller.blocks);
    caller.blocks = blocks;
    blocks[0].terminator = .{ .drop = .{ .place = .of(@fromBackingInt(4)), .target = @fromBackingInt(1), .unwind = .unreachable_ } };
    var glue = try native.parse(a, "1 u64 u64 u64; 2 copy 1; 2 sub 2 1; ret");
    const args = try a.dupe(g.LocalInfo, glue.locals);
    glue.locals = args;
    args[0].ty = .unit;
    args[1].ty = receiver;
    args[2].ty = ptr;
    const update = try a.dupe(g.Statement, glue.statements);
    glue.statements = update;
    glue.projections = &.{ .deref, .{ .field = .{ .index = 0, .ty = ptr } }, .deref, .{ .field = .{ .index = 1, .ty = word } } };
    update[0].assign.value.use.copy.path.len = 2;
    update[1].assign.place.path.len = 1;
    update[1].assign.value.binary.lhs.copy.path.len = 1;
    update[1].assign.value.binary.rhs.copy.path = .{ .start = 2, .len = 2 };
    var table: Table = .{};
    var instances: calls.Instances = .{};
    var module: ssa.Module = .{};
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &glue, .{ .records = &records }));
    try instances.put(a, item, .{ .id = id, .signature = sig });
    try std.testing.expectError(error.GapDropGlue, lower.lowerWith(a, ts, &caller, .{ .records = &records, .drops = &table }));
    try table.put(a, record, .{ .item = item });
    const entry = try module.addFunction(a, try lower.lowerWith(a, ts, &caller, .{ .instances = &instances, .records = &records, .drops = &table }));
    var code = try native.publish(a, &module);
    defer code.deinit();
    const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, entry);
    var bodies: eval.Bodies = .{};
    try bodies.put(a, item, &glue);
    var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer scratch.deinit();
    var random = std.Random.DefaultPrng.init(322);
    const rng = random.random();
    for (0..2048) |_| {
        defer _ = scratch.reset(.retain_capacity);
        const x = rng.int(u64);
        const y = rng.int(u64);
        const result = try eval.program(scratch.allocator(), ts, &caller, &.{ x, y }, &bodies, 100, .{ .table = &records, .drops = &table });
        try std.testing.expectEqual(@as(u128, x -% y), result);
        try std.testing.expectEqual(result, @as(u128, run(x, y)));
    }
}
