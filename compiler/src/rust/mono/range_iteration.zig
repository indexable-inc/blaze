//! The trusted unsigned Range iterator has no user-defined Step or comparison.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const Queue = @import("mod.zig").Queue;
const Term = @import("../types/ty.zig").Term;
const Home = @import("../code/places.zig").Home;

fn width(t: Term, word: u8) ?u8 {
    if (t == Term.prim(.u8)) return 1;
    if (t == Term.prim(.u16)) return 2;
    if (t == Term.prim(.u32)) return 4;
    if (t == Term.prim(.u64)) return 8;
    if (t == Term.prim(.usize)) return word;
    return null;
}

pub fn lower(queue: *Queue, index: u32, f: *ssa.Function) !void {
    if (f.ret_type != .pair64 or f.param_count != 1 or f.param_types[0] != .u64 or
        f.machine != null or f.convention != .system or queue.root == null or index >= queue.jobs.items.len) return;
    const inst = queue.ids.get(queue.jobs.items[index].key) orelse return;
    const sig = inst.signature.items(queue.ts);
    if (sig.len != 2) return;
    const input = queue.ts.get(sig[0].term());
    if (input != .ref or input.ref.mutability != .mut) return;
    const receiver = input.ref.ty;
    const range = queue.ts.get(receiver);
    if (range != .adt or range.adt.def != queue.q.lang(.Range)) return;
    const result = sig[1].term();
    const opt = queue.ts.get(result);
    if (opt != .adt or opt.adt.def != queue.q.lang(.Option)) return;
    if (!try queue.libraryMethod(index, .next)) return;
    const owner = queue.out.owners[index];
    if (range.adt.def.crate != owner.crate or opt.adt.def.crate != owner.crate) return;
    const args = queue.ts.items(range.adt.args);
    if (args.len != 1) return;
    const elem = args[0].term();
    const size = width(elem, queue.ts.word()) orelse return;

    // A cached body can arrive without either layout in this queue.
    for ([_]Term{ receiver, result }) |t| {
        try @import("../code/records.zig").remember(&queue.records, queue.a, &queue.layout, t);
    }
    const rec = queue.records.get(receiver) orelse return;
    if (rec.fields.len != 2 or rec.fields[0] != elem or rec.fields[1] != elem or
        rec.info.offsets.len != 2 or rec.info.offsets[0] != 0 or rec.info.offsets[1] !=
        size or rec.info.size != 2 * size)
    {
        return;
    }
    const option = (queue.records.get(result) orelse return).enumeration orelse return;
    if (option.memory or option.words() != 2 or option.count != 2 or option.values.len != 0 or
        option.payload != 1 or option.elem() != elem) return;
    f.* = try build(queue.a, f, size);
}

fn build(a: std.mem.Allocator, f: *const ssa.Function, size: u8) !ssa.Function {
    var b = try ssa.SsaBuilder.define(a, f.name, f.signature());
    defer b.deinit();
    b.attrs = f.attrs;
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const base = try b.param(0);
    const start: Home = .{ .base = base, .size = size };
    const end: Home = .{ .base = base, .offset = size, .size = size };
    const value = try start.load(&b);
    const more = try b.cmp(.cmp_ult, value, try end.load(&b));
    const zero = try b.constU64(0);
    const tag = try b.select(.u64, more, try b.constU64(1), zero);
    const payload = try b.select(.u64, more, value, zero);
    // Exclusive access permits writing start unchanged on exhaustion.
    // A nonzero increment implies start < end, so it always fits.
    try start.store(&b, try b.add(value, tag));
    const pair = try b.stackAlloc(16, 16);
    try b.store64(pair, tag, 0);
    try b.store64(pair, payload, 8);
    try b.ret(pair);
    var out = try b.finish();
    out.inheritInputs(f);
    return out;
}

test "rust.mono unsigned range next preserves exhausted state at integer limits" {
    const t = std.testing;
    try t.expect(width(Term.prim(.char), 8) == null);
    try t.expect(width(Term.prim(.i32), 8) == null);
    try t.expect(width(Term.prim(.u128), 8) == null);
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    inline for (.{ u8, u16, u32, u64 }) |T| {
        var module: ssa.Module = .{};
        var signature: ssa.Function = .{ .name = "next", .param_count = 1, .ret_type = .pair64 };
        signature.param_types[0] = .u64;
        const next = try build(a, &signature, @sizeOf(T));
        try t.expect(std.mem.findScalar(ssa.Op, next.insts.items(.op), .call) == null);
        const id = try module.addFunction(a, next);
        var b = try ssa.SsaBuilder.init(a, "read", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const it = try b.param(0);
        const output = try b.param(1);
        const slot = try b.stackAlloc(16, 16);
        _ = try b.call(id, .pair64, &.{ slot, it });
        try b.store64(output, try b.load64(slot, 8), 0);
        try b.ret(try b.load64(slot, 0));
        const run_id = try module.addFunction(a, try b.finish());
        var code = try @import("../../codegen/tests/calling.zig").publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (*[2]T, *u64) callconv(.c) u64, run_id);
        const max = std.math.maxInt(T);
        var state = [2]T{ 0, max };
        var value: u64 = undefined;
        try t.expectEqual(@as(u64, 1), run(&state, &value));
        try t.expectEqual(@as(u64, 0), value);
        try t.expectEqualSlices(T, &.{ 1, max }, &state);
        state = .{ max - 1, max };
        try t.expectEqual(@as(u64, 1), run(&state, &value));
        try t.expectEqual(@as(u64, max - 1), value);
        try t.expectEqualSlices(T, &.{ max, max }, &state);
        try t.expectEqual(@as(u64, 0), run(&state, &value));
        try t.expectEqualSlices(T, &.{ max, max }, &state);
        state = .{ max, 0 };
        try t.expectEqual(@as(u64, 0), run(&state, &value));
        try t.expectEqualSlices(T, &.{ max, 0 }, &state);
    }
}
