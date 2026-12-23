//! Lower an exclusive slice traversal to the same counted loop as indexing.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const Builder = @import("../../ir/ssa/builder.zig").SsaBuilder;
const F = ssa.Function;

pub fn counted(a: std.mem.Allocator, f: *const F, op: ssa.Op) !F {
    var b = try Builder.define(a, f.name, f.signature());
    defer b.deinit();
    b.attrs = f.attrs;
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const base = try b.param(0);
    const len = try b.param(1);
    const mask = try b.bitAnd(try b.param(2), try b.constU64(255));
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.writeVar(0, entry, zero);
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(0, header);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, exit);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const p = try b.gep(base, i, 1);
    const v = try b.binop(op, .u64, try b.load8(p, 0), mask);
    try b.store8(p, v, 0);
    try b.writeVar(0, body, try b.add(i, one));
    try b.jump(header);
    try b.sealBlock(header);
    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(null);
    var result = try b.finish();
    result.param_noalias_mask = f.param_noalias_mask;
    return result;
}

const Queue = @import("mod.zig").Queue;
const Term = @import("../types/ty.zig").Term;
const Lang = @import("../types/query.zig").LangItem;

fn provides(queue: *Queue, index: u32, comptime item: Lang) !bool {
    const q = queue.q;
    const method = q.lang(item) orelse return false;
    const owner = queue.out.owners[index];
    if (owner.isMade() or owner.crate != method.crate or q.kind(owner) != .assoc_fn) return false;
    // Lang items supplied by a program or any of its dependencies can have
    // unrelated semantics. Only the bottom standard library image is trusted.
    var library = q.db.base orelse return false;
    while (library.base) |below| library = below;
    if (library.langs.get(item) != method) return false;
    const parent = q.parent(owner) orelse return false;
    if (q.kind(parent) != .impl) return false;
    const impl = try q.impl(parent);
    const tr = impl.trait orelse return false;
    return tr.def == q.parent(method) and impl.provides(q, method) == owner;
}

fn slice(queue: *Queue, ty: Term) bool {
    const ref = queue.ts.get(ty);
    if (ref != .ref or ref.ref.mutability != .mut) return false;
    const inner = queue.ts.get(ref.ref.ty);
    return inner == .slice and inner.slice.elem == Term.prim(.u8);
}

fn trusted(queue: *Queue, init: u32, step: u32) !bool {
    if (queue.root == null or init >= queue.jobs.items.len or step >= queue.jobs.items.len) return false;
    const first = queue.ids.get(queue.jobs.items[init].key) orelse return false;
    const next = queue.ids.get(queue.jobs.items[step].key) orelse return false;
    const from = first.signature.items(queue.ts);
    const to = next.signature.items(queue.ts);
    if (from.len != 2 or to.len != 2 or !slice(queue, from[0].term())) return false;
    const receiver = queue.ts.get(to[0].term());
    if (receiver != .ref or receiver.ref.mutability != .mut or receiver.ref.ty != from[1].term()) return false;
    return try provides(queue, init, .into_iter) and try provides(queue, step, .next);
}

const Miss = error{Mismatch};
const Cursor = struct {
    f: *const F,
    pos: u32 = 0,

    fn take(c: *Cursor, op: ssa.Op, lhs: ?u32, rhs: ?u32, aux: ?u32) Miss!u32 {
        const id = c.pos;
        if (id >= c.f.insts.len) return error.Mismatch;
        const x = c.f.insts.get(id);
        if (x.op != op or x.lhs != (lhs orelse x.lhs) or x.rhs != (rhs orelse x.rhs) or x.aux != (aux orelse x.aux)) return error.Mismatch;
        c.pos += 1;
        return id;
    }

    fn literal(c: *Cursor, value: u64) Miss!u32 {
        return c.take(.const_u64, @truncate(value), @truncate(value >> 32), null);
    }

    fn block(c: *Cursor, id: u32) Miss!void {
        _ = try c.take(.block, null, null, id);
    }

    fn jump(c: *Cursor, id: u32) Miss!void {
        _ = try c.take(.jump, null, null, id);
    }

    fn call(c: *Cursor, args: []const u32) Miss!u32 {
        const id = try c.take(.call, null, null, null);
        if (!std.mem.eql(u32, c.f.callArgsOf(id), args)) return error.Mismatch;
        return id;
    }

    // Rust niche discriminant: values in [0,0] encode None, all others Some.
    fn option(c: *Cursor, ptr: u32, tag: u64, yes: u32, no: u32) Miss!void {
        _ = try c.literal(0);
        const offset = try c.take(.sub, ptr, try c.literal(0), null);
        const bits = try c.take(.bit_and, offset, try c.literal(~@as(u64, 0)), null);
        const empty = try c.take(.cmp_ule, bits, try c.literal(0), null);
        const niche = try c.take(.add, bits, try c.literal(0), null);
        const discr = try c.take(.select, empty, niche, try c.literal(1));
        const cond = try c.take(.cmp_eq, discr, try c.literal(tag), null);
        _ = try c.take(.branch, cond, yes, no);
    }
};

const Map = struct { init: u32, step: u32, op: ssa.Op };

// Consume every instruction. In particular neither iterator slot escapes,
// the pointer is used only for this byte, and neither arm has extra effects.
pub fn match(f: *const F) Miss!Map {
    var c = Cursor{ .f = f };
    try c.block(0);
    const tmp = try c.take(.stack_alloc, 16, 8, null);
    const iter = try c.take(.stack_alloc, 16, 8, null);
    const base = try c.take(.param, null, null, 0);
    const len = try c.take(.param, null, null, 1);
    const byte = try c.take(.param, null, null, 2);
    const mask = try c.take(.bit_and, byte, try c.literal(255), null);
    const out = try c.take(.reinterpret, tmp, null, null);
    const init = try c.call(&.{ out, base, len });
    try c.jump(1);
    try c.block(1);
    for ([_]u32{ 0, 8 }) |offset| {
        const word = try c.take(.load64, tmp, offset, null);
        _ = try c.take(.store64, iter, word, offset);
    }
    try c.jump(2);
    try c.block(2);
    const receiver = try c.take(.reinterpret, iter, null, null);
    const step = try c.call(&.{receiver});
    try c.jump(3);
    try c.block(3);
    try c.option(step, 1, 4, 5);
    try c.block(4);
    const load = try c.take(.load8, step, 0, null);
    if (c.pos >= f.insts.len) return error.Mismatch;
    const op = f.insts.items(.op)[c.pos];
    if (op != .bit_and and op != .bit_or and op != .bit_xor) return error.Mismatch;
    const value = try c.take(op, load, mask, null);
    _ = try c.take(.store8, step, value, 0);
    try c.jump(2);
    try c.block(5);
    try c.option(step, 0, 6, 7);
    try c.block(6);
    _ = try c.take(.ret, ssa.NONE, null, null);
    try c.block(7);
    _ = try c.take(.trap, null, null, null);
    if (c.pos != f.insts.len) return error.Mismatch;
    return .{ .init = f.insts.items(.aux)[init], .step = f.insts.items(.aux)[step], .op = op };
}

pub fn lower(queue: *Queue, f: *F) !void {
    if (f.blocks.items.len != 8 or f.param_count != 3 or f.ret_type != .void or f.call_args.items.len != 4) return;
    const m = match(f) catch return;
    if (try trusted(queue, m.init, m.step)) f.* = try counted(queue.a, f, m.op);
}
