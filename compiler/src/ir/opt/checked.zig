//! Joins the checks of several turns of a loop. A loop that may stop in every turn, because an addition overflows, an
//! index is too large or two bytes differ, takes a branch for each of these questions. Here four turns run at once,
//! and one branch asks whether any of them would have stopped.
//!
//! What the program can see stays the same. The turns of a group only compute: they write nothing and call nothing.
//! If all of them go on, their results are what four turns of the old loop leave. If one of them would have stopped,
//! or fewer than four are left, the results are thrown away and the old loop runs from the values that the group
//! started with. So the old loop is the one that finds the first failure, in the order in which the program asks, and
//! everything that was written before the loop was written before the panic as well.
//!
//! A turn may read an element that the old loop never came to. It reads only what the type of an input says is there.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cost = @import("cost.zig");
const scev = @import("scev.zig");
const loops = @import("loops.zig");
const Place = @import("memory_ssa.zig").Place;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

const Checked = @This();

h: Block,
loop: scev.Loop,
/// The blocks of one turn from the last to the first, and the header behind them.
path: [max_path]Block = undefined,
count: usize = 0,
/// Values that the position stays below in every turn that does not stop: the bound of the loop, the lengths that the
/// position is compared with, and the lengths of what is read.
limits: [8]Id = undefined,
limit_count: usize = 0,
/// The same as a constant.
room: u64 = std.math.maxInt(u64),
/// The phis of the header.
vars: [8]Id = undefined,
var_count: usize = 0,

const max_path = 8;

pub fn run(a: A, f: *F, scratch: A) !bool {
    if (f.blocks.items.len < 4 or f.phi_incomings.items.len < 2) return false;
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const s = arena.allocator();
    // The shape is cheap to see. Only a function that has it is asked for more.
    const any = for (1..f.blocks.items.len) |h| {
        if (shape(f, @intCast(h)) != null) break true;
    } else false;
    if (!any) return false;
    const facts = try loops.Facts.init(s, f);
    var found: std.ArrayList(Checked) = .empty;
    for (1..f.blocks.items.len) |h| if (match(f, &facts, @intCast(h))) |k| {
        try found.append(s, k);
        if (found.items.len == cost.checked_loops) break;
    };
    if (found.items.len == 0) return false;
    var out = try f.clone(a);
    errdefer out.deinit(a);
    var e: loops.Emitter = .{ .a = a, .f = &out };
    // What a value of the old loop is in the turn that is being written. Outside of the loop it is itself.
    const ids = try s.alloc(Id, f.insts.len);
    for (ids, 0..) |*id, i| id.* = @intCast(i);
    // No two of these loops share a block, and each changes only the edge into its header.
    for (found.items) |*k| {
        try k.emit(&e, f, ids);
        for (k.path[0 .. k.count + 1]) |b| {
            const info = f.blocks.items[b];
            for (info.inst_start..info.inst_end) |i| ids[i] = @intCast(i);
        }
    }
    try @import("cfg.zig").rebuildPreds(a, &out);
    f.deinit(a);
    f.* = out;
    return true;
}

/// A loop that counts up from zero by one, below a bound, and has more than one block in a turn.
fn shape(f: *const F, h: Block) ?scev.Loop {
    const l = scev.analyze(f, h) orelse return null;
    if (l.stride != 1 or l.predicate != .cmp_ult or l.body == l.latch or !constant(f, l.init, 0)) return null;
    return l;
}

fn constant(f: *const F, id: Id, n: u64) bool {
    const x = f.insts.get(id);
    return x.op == .const_u64 and x.constVal() == n;
}

fn match(f: *const F, facts: *const loops.Facts, h: Block) ?Checked {
    const l = shape(f, h) orelse return null;
    if (facts.doms.rpo_num[h] == NONE) return null;
    const enter = f.terminator(l.pre);
    switch (enter.op) {
        .jump => {},
        .branch => if (enter.rhs == enter.aux) return null,
        else => return null,
    }
    var k: Checked = .{ .h = h, .loop = l };
    // Each block of a turn has one way in, so the loop is these blocks and no more, and whoever is in the last one
    // went through all of them. Where the other ways out lead does not matter: a group never takes them.
    var at = l.latch;
    while (at != h) {
        if (at == 0 or k.count == max_path - 1) return null;
        const preds = f.predsOf(at);
        if (preds.len != 1) return null;
        if (k.count != 0) {
            const br = f.terminator(at);
            if (br.op != .branch or br.rhs == br.aux) return null;
        }
        k.path[k.count] = at;
        k.count += 1;
        at = preds[0];
    }
    k.path[k.count] = h;
    if (k.path[k.count - 1] != l.body) return null;
    if (!k.below(f, facts, l.bound)) return null;
    const header = f.blocks.items[h];
    var first = header.inst_start + 1;
    while (f.insts.items(.op)[first] == .phi) : (first += 1) {
        if (k.var_count == k.vars.len or f.insts.items(.rhs)[first] != 2) return null;
        k.vars[k.var_count] = first;
        k.var_count += 1;
    }
    var size: usize = 0;
    var loads: usize = 0;
    var bytes: usize = 0;
    for (k.path[0 .. k.count + 1], 0..) |b, n| {
        const info = f.blocks.items[b];
        const start = if (b == h) first else info.inst_start + 1;
        size += info.inst_end - 1 - start;
        if (size > cost.checked_insts) return null;
        for (start..info.inst_end - 1) |i| {
            const x = f.insts.get(i);
            if (!k.total(f, facts, b, x)) return null;
            loads += @intFromBool(x.op.isLoad());
            bytes += @intFromBool(x.op == .load8);
        }
        if (n != 0 and b != h) if (k.upper(f, n)) |length| {
            _ = k.below(f, facts, length);
        };
    }
    // It only looks for a byte. Four turns at once take as many instructions, and `byte_search` would not know it again.
    if (k.var_count == 1 and loads == 1 and bytes == 1) return null;
    return if (k.room < cost.checked_turns) null else k;
}

/// Adds a limit. It must be the same in every turn, and known before the first.
fn below(k: *Checked, f: *const F, facts: *const loops.Facts, id: Id) bool {
    if (!k.invariant(facts, id) or f.insts.items(.ty)[id] != .u64) return false;
    if (std.mem.findScalar(Id, k.limits[0..k.limit_count], id) != null) return true;
    if (k.limit_count == k.limits.len) return false;
    k.limits[k.limit_count] = id;
    k.limit_count += 1;
    return true;
}

fn invariant(k: *const Checked, facts: *const loops.Facts, id: Id) bool {
    return facts.doms.dominates(facts.defs[id], k.loop.pre);
}

/// Whether an instruction can run although the old loop would not come to it. A copy can, once it says nothing.
fn total(k: *Checked, f: *const F, facts: *const loops.Facts, block: Block, x: ssa.Inst) bool {
    switch (x.op) {
        .nop, .copy => return true,
        .udiv, .urem => return k.guardedDivisor(f, block, x),
        // It traps on zero, and on the least number divided by minus one.
        .sdiv => return false,
        else => {},
    }
    if (x.op.isLoad()) return k.readable(f, facts, x);
    return x.op.isPureValue();
}

/// A division by what the branch before it found not to be zero. In a group the branch comes later, so the division
/// takes one where the divisor is zero, and its result is thrown away with the group.
fn guardedDivisor(k: *const Checked, f: *const F, block: Block, x: ssa.Inst) bool {
    if (block == k.h or x.ty != .u64 or f.insts.items(.ty)[x.rhs] != .u64) return false;
    const before = f.predsOf(block)[0];
    if (before == k.h) return false;
    const br = f.terminator(before);
    const cmp = f.insts.get(br.lhs);
    if (cmp.op != (if (br.rhs == block) ssa.Op.cmp_ne else ssa.Op.cmp_eq)) return false;
    return cmp.lhs == x.rhs and constant(f, cmp.rhs, 0);
}

const Element = struct { base: Id, scale: u32 };

/// An address that moves with the position.
fn element(k: *const Checked, f: *const F, ptr: Id) ?Element {
    const x = f.insts.get(ptr);
    return switch (x.op) {
        .gep => if (x.rhs == k.loop.iv) .{ .base = x.lhs, .scale = x.aux } else null,
        .add => if (x.rhs == k.loop.iv) .{ .base = x.lhs, .scale = 1 } else if (x.lhs == k.loop.iv) .{ .base = x.rhs, .scale = 1 } else null,
        else => null,
    };
}

/// Whether the memory is there in every turn below the limits, which may get smaller here. `&T` and `&mut T` say so
/// for as long as the function runs. Bytes that another thread changes meanwhile cannot decide anything: the old loop
/// would have read them too, or it stops at an earlier turn, which the group sees from bytes that nobody changes.
fn readable(k: *Checked, f: *const F, facts: *const loops.Facts, load: ssa.Inst) bool {
    const e = k.element(f, load.lhs) orelse return false;
    if (!k.invariant(facts, e.base) or e.scale == 0 or @as(u64, load.rhs) + load.op.accessWidth() > e.scale) return false;
    const place = Place.of(f, e.base, true);
    if (!place.known) return false;
    const root = f.insts.get(place.from);
    const bytes: u64 = switch (root.op) {
        .str_ptr => root.rhs,
        .param => blk: {
            const proof = f.borrow(place.from) orelse return false;
            if (!proof.frozen and !proof.exclusive) return false;
            if (!proof.counted) break :blk proof.bytes;
            if (place.at != 0 or e.scale != proof.bytes) return false;
            const start = f.blocks.items[0];
            for (start.inst_start + 1..start.inst_end) |i| {
                const x = f.insts.get(i);
                if (x.op == .param and x.aux == @as(u32, proof.input) + 1) return k.below(f, facts, @intCast(i));
            }
            return false;
        },
        else => return false,
    };
    k.room = @min(k.room, (bytes -| place.at) / e.scale);
    return true;
}

/// The length that block `path[n]` compares the position with before it goes on. All turns of a group pass this check
/// if the last one does, so the group asks once, before it starts.
fn upper(k: *const Checked, f: *const F, n: usize) ?Id {
    const br = f.terminator(k.path[n]);
    const cmp = f.insts.get(br.lhs);
    if (cmp.op == .cmp_ult and cmp.lhs == k.loop.iv and br.rhs == k.path[n - 1]) return cmp.rhs;
    if (cmp.op == .cmp_ule and cmp.rhs == k.loop.iv and br.aux == k.path[n - 1]) return cmp.lhs;
    return null;
}

/// Whether that length is one of the limits. A check with any other one is asked in each turn.
fn limited(k: *const Checked, f: *const F, n: usize) bool {
    return std.mem.findScalar(Id, k.limits[0..k.limit_count], k.upper(f, n) orelse return false) != null;
}

fn edge(k: *const Checked, f: *const F, phi: Id, back: bool) *ssa.PhiIncoming {
    const args = f.phi_incomings.items[f.insts.items(.lhs)[phi]..][0..2];
    const from = if (back) k.loop.latch else k.loop.pre;
    const arg = &args[@intFromBool(args[0].block != from)];
    std.debug.assert(arg.block == from);
    return arg;
}

/// Turns that only look for the first pair of bytes that differ. Sixteen of them are one comparison: a byte of the
/// exclusive or is zero where the pair is equal, and the sum of all is at most 4080, so it is zero only if they all are.
const Compare = struct {
    loads: [2]ssa.Inst,

    fn plan(k: *const Checked, f: *const F) ?Compare {
        if (k.var_count != 1 or k.room < 16) return null;
        var at: ?usize = null;
        for (1..k.count) |n| {
            if (k.limited(f, n)) continue;
            if (at != null) return null;
            at = n;
        }
        const n = at orelse return null;
        const br = f.terminator(k.path[n]);
        const cmp = f.insts.get(br.lhs);
        if (cmp.op != (if (br.rhs == k.path[n - 1]) ssa.Op.cmp_eq else ssa.Op.cmp_ne)) return null;
        var c: Compare = undefined;
        for ([_]Id{ cmp.lhs, cmp.rhs }, &c.loads) |id, *load| {
            load.* = f.insts.get(id);
            // `match` proved that what the loop loads is there. Of a load before the loop it knows nothing.
            if (load.op != .load8 or !inside(k, f, id)) return null;
            if ((k.element(f, load.lhs) orelse return null).scale != 1) return null;
        }
        return c;
    }

    fn inside(k: *const Checked, f: *const F, id: Id) bool {
        return for (k.path[0 .. k.count + 1]) |b| {
            const info = f.blocks.items[b];
            if (id >= info.inst_start and id < info.inst_end) break true;
        } else false;
    }

    fn emit(c: Compare, e: *loops.Emitter, k: *const Checked, f: *const F, ids: []Id) !Id {
        const i = ids[k.loop.iv];
        var sides: [2]Id = undefined;
        for (c.loads, &sides) |load, *side| {
            const ptr = try e.gep(k.element(f, load.lhs).?.base, i, 1);
            side.* = try e.append(.{ .op = .load128, .ty = .u8x16, .lhs = ptr, .rhs = load.rhs });
        }
        const differ = try e.append(.{ .op = .v128, .ty = .u8x16, .lhs = sides[0], .rhs = sides[1], .aux = ssa.VectorOp.vxor128.encode() });
        const sum = try e.append(.{ .op = .v128, .ty = .u64, .lhs = differ, .rhs = differ, .aux = ssa.VectorOp.vsum_u8x16.encode() });
        ids[k.loop.iv] = try e.binop(.add, .u64, i, try e.constU64(16));
        return e.binop(.cmp_ne, .i1, sum, try e.constU64(0));
    }
};

/// Writes the turns of a group one after another. Returns whether one of them would have stopped, or NONE if the
/// limits decide it.
fn group(k: *const Checked, e: *loops.Emitter, f: *const F, ids: []Id) !Id {
    const start = ids[k.loop.iv];
    var failed: Id = NONE;
    for (0..cost.checked_turns) |turn| {
        var n = k.count + 1;
        while (n != 0) {
            n -= 1;
            const block = k.path[n];
            const info = f.blocks.items[block];
            for (info.inst_start + 1..info.inst_end - 1) |i| {
                var x = f.insts.get(i);
                if (x.op == .phi or x.op == .nop) continue;
                if (x.op.isLoad()) {
                    // The same address as from the position of this turn. One pointer serves the whole group.
                    const to = k.element(f, x.lhs).?;
                    x.lhs = try e.gep(to.base, start, to.scale);
                    x.rhs += @as(u32, @intCast(turn)) * to.scale;
                } else {
                    var inputs = x.directOperands();
                    while (inputs.next()) |use| use.setDirect(&x, ids[use.value]);
                }
                if (x.op == .udiv or x.op == .urem) {
                    const zero = try e.binop(.cmp_eq, .i1, x.rhs, try e.constU64(0));
                    x.rhs = try e.select(zero, try e.constU64(1), x.rhs);
                }
                ids[i] = try e.append(x);
                // The question whether the old loop comes this far is asked after the group, so what a copy says of
                // its word need not hold here.
                ssa.unsay(e.f, ids[i]);
            }
            // The last block asks nothing, and what the header asks is one of the limits.
            if (n == 0 or n == k.count or k.limited(f, n)) continue;
            const br = f.terminator(block);
            const stops: ssa.Op = if (br.aux == k.path[n - 1]) .cmp_ne else .cmp_eq;
            const flag = if (stops == .cmp_ne and f.insts.items(.ty)[br.lhs] == .i1) ids[br.lhs] else try e.binop(stops, .i1, ids[br.lhs], try e.constU64(0));
            failed = if (failed == NONE) flag else try e.binop(.bit_or, .i1, failed, flag);
        }
        // Each of these reads what the turn before left, so none may see another's new value.
        var next: [8]Id = undefined;
        for (k.vars[0..k.var_count], next[0..k.var_count]) |phi, *value| value.* = ids[k.edge(f, phi, true).value];
        for (k.vars[0..k.var_count], next[0..k.var_count]) |phi, value| ids[phi] = value;
    }
    return failed;
}

fn emit(k: *const Checked, e: *loops.Emitter, f: *const F, ids: []Id) !void {
    const out = e.f;
    const setup: Block = @intCast(out.blocks.items.len);
    const head = setup + 1;
    const body = setup + 2;
    const replay = setup + 3;
    const compare = Compare.plan(k, f);
    const width: u64 = if (compare != null) 16 else cost.checked_turns;

    // Every turn of a group is below all limits: the position is a multiple of the width, and so is the end.
    const start = try e.beginBlock(setup);
    var end = k.limits[0];
    for (k.limits[1..k.limit_count]) |limit| end = try e.select(try e.binop(.cmp_ult, .i1, end, limit), end, limit);
    if (k.room != std.math.maxInt(u64)) {
        const most = try e.constU64(k.room);
        end = try e.select(try e.binop(.cmp_ult, .i1, end, most), end, most);
    }
    end = try e.binop(.bit_and, .u64, end, try e.constU64(~(width - 1)));
    _ = try e.append(.{ .op = .jump, .ty = .void, .aux = head });
    try e.finishBlock(start);

    const top = try e.beginBlock(head);
    var slots: [8]u32 = undefined;
    for (k.vars[0..k.var_count], slots[0..k.var_count]) |phi, *slot| {
        const p = try e.phi2(head, f.insts.items(.ty)[phi], setup, k.edge(f, phi, false).value);
        slot.* = p.back_slot;
        ids[phi] = p.id;
        // The old loop goes on from here.
        k.edge(out, phi, false).* = .{ .block = replay, .value = p.id };
    }
    const more = try e.binop(.cmp_ult, .i1, ids[k.loop.iv], end);
    _ = try e.append(.{ .op = .branch, .ty = .void, .lhs = more, .rhs = body, .aux = replay });
    try e.finishBlock(top);

    const work = try e.beginBlock(body);
    const failed = if (compare) |c| try c.emit(e, k, f, ids) else try k.group(e, f, ids);
    for (k.vars[0..k.var_count], slots[0..k.var_count]) |phi, slot| out.phi_incomings.items[slot] = .{ .block = body, .value = ids[phi] };
    _ = try e.append(if (failed == NONE) .{ .op = .jump, .ty = .void, .aux = head } else .{ .op = .branch, .ty = .void, .lhs = failed, .rhs = replay, .aux = head });
    try e.finishBlock(work);

    const tail = try e.beginBlock(replay);
    _ = try e.append(.{ .op = .jump, .ty = .void, .aux = k.h });
    try e.finishBlock(tail);

    const enter = out.blocks.items[k.loop.pre].inst_end - 1;
    const op = out.insts.items(.op)[enter];
    if (op == .branch and out.insts.items(.rhs)[enter] == k.h) out.insts.items(.rhs)[enter] = setup else out.insts.items(.aux)[enter] = setup;
}

const Probe = enum { sum, difference, product, quotient, known, pair, mismatch };

/// `fn f(xs: &[T], ys: &[T], n: usize) -> u64`, with a loop over the first n elements that checks both lengths.
/// A loop that stops early returns something else for each check and each position.
fn probe(a: A, mode: Probe, proved: bool) !F {
    var b = try ssa.SsaBuilder.init(a, "checked", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    var blocks: [9]Block = undefined;
    for (&blocks) |*x| x.* = try b.createBlock();
    const entry, const head, const first, const second, const body, const latch, const long, const failure, const done = blocks;
    b.switchToBlock(entry);
    const xs = try b.param(0);
    const xn = try b.param(1);
    const ys = try b.param(2);
    const yn = try b.param(3);
    const n = try b.param(4);
    const size: u32 = if (mode == .mismatch) 1 else 8;
    if (proved) for ([_]Id{ xs, ys }, [_]u5{ 0, 2 }) |p, input| {
        b.insts.items(.rhs)[p] = @bitCast(ssa.Borrow{ .input = input, .alignment = @intCast(size), .bytes = @intCast(size), .counted = true, .frozen = true });
    };
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, try b.constU64(if (mode == .difference) 100 else 2));
    try b.writeVar(2, entry, one);
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const acc = if (mode == .mismatch) zero else try b.readVar(1, head);
    const other = if (mode == .pair) try b.readVar(2, head) else zero;
    try b.branch(try b.cmp(.cmp_ult, i, n), first, done);
    b.switchToBlock(first);
    try b.branch(try b.cmp(.cmp_ult, i, xn), second, long);
    b.switchToBlock(second);
    // The other way to ask the same.
    try b.branch(try b.cmp(.cmp_ule, yn, i), long, body);
    b.switchToBlock(body);
    const x = if (mode == .mismatch) try b.load8(try b.gep(xs, i, 1), 0) else try b.load64(try b.gep(xs, i, 8), 0);
    const y = if (mode == .mismatch) try b.load8(try b.gep(ys, i, 1), 0) else try b.load64(try b.gep(ys, i, 8), 0);
    const next = switch (mode) {
        .sum, .pair => try b.add(acc, x),
        .difference => try b.sub(acc, x),
        .product => try b.mul(acc, x),
        .quotient, .known, .mismatch => acc,
    };
    const stop = switch (mode) {
        .sum, .pair => try b.cmp(.cmp_ult, next, acc),
        .difference => try b.cmp(.cmp_ult, acc, x),
        .product => try b.cmp(.cmp_ne, try b.umulh(acc, x), zero),
        .quotient, .known => try b.cmp(.cmp_eq, x, zero),
        .mismatch => try b.cmp(.cmp_ne, x, y),
    };
    try b.branch(stop, failure, latch);
    b.switchToBlock(latch);
    try b.writeVar(0, latch, try b.add(i, one));
    if (mode != .mismatch) try b.writeVar(1, latch, switch (mode) {
        .quotient => try b.binop(.udiv, .u64, acc, x),
        // As a reference made from a pointer that was tested.
        .known => try b.add(acc, try b.know(x, .{ .nonzero = true })),
        // The two change places in every turn, so the order in which a turn sets them would show.
        .pair => try b.bitXor(other, y),
        else => next,
    });
    if (mode == .pair) try b.writeVar(2, latch, next);
    try b.jump(head);
    b.switchToBlock(long);
    try b.ret(try b.add(i, try b.constU64(1000)));
    b.switchToBlock(failure);
    try b.ret(try b.add(try b.add(i, acc), try b.constU64(2000)));
    b.switchToBlock(done);
    try b.ret(try b.add(acc, other));
    return b.finish();
}

/// What `f` returns for `n` turns over two slices of `xn` and `yn` elements of `size` bytes. Reading beyond one of
/// them is an error.
fn outcome(a: A, f: *const F, data: *const [2][40]u64, size: u32, xn: usize, yn: usize, n: usize) !u64 {
    const module: ssa.Module = .{};
    var m = ssa.Interp.init(a, &module, .{});
    var args: [5]ssa.Interp.Value = undefined;
    for (data, [_]usize{ xn, yn }, 0..) |*side, len, k| {
        const slot = try m.allocate(@intCast(@max(1, len * size)), 8);
        for (side[0..len], 0..) |v, j| try m.store(.{ .slot = slot }, @intCast(j * size), size, .{ .word = v });
        args[2 * k] = .{ .slot = slot };
        args[2 * k + 1] = .{ .word = len };
    }
    args[4] = .{ .word = n };
    return (try m.run(f, &args)).bits();
}

test "joined checks stop at the same turn, for the same reason, and read nothing beyond a slice" {
    const t = std.testing;
    const a = t.allocator;
    var random = std.Random.DefaultPrng.init(8976);
    for (std.enums.values(Probe)) |mode| {
        var scalar = try probe(a, mode, true);
        defer scalar.deinit(a);
        var wide = try scalar.clone(a);
        defer wide.deinit(a);
        try t.expect(try run(a, &wide, a));
        try ssa.validateFunc(a, &wide, null);
        // One question for the whole group, and none for the lengths.
        const work = wide.blocks.items[wide.blocks.items.len - 2];
        const ops = wide.insts.items(.op)[work.inst_start..work.inst_end];
        try t.expectEqual(1, std.mem.countScalar(ssa.Op, ops, .branch));
        try t.expectEqual(@as(usize, if (mode == .mismatch) 0 else cost.checked_turns - 1), std.mem.countScalar(ssa.Op, ops, .bit_or));
        try t.expectEqual(@as(usize, if (mode == .mismatch) 2 else 0), std.mem.countScalar(ssa.Op, ops, .load128));
        // The loop that is left has no constant start, so a second run finds nothing.
        try t.expect(!try run(a, &wide, a));
        const size: u32 = if (mode == .mismatch) 1 else 8;
        for (0..36) |n| for (0..38) |bad| {
            var data: [2][40]u64 = @splat(@splat(1));
            if (bad < 37) data[0][bad] = switch (mode) {
                .quotient, .known => 0,
                .mismatch => 7,
                else => std.math.maxInt(u64),
            };
            // What comes behind the first failure may look like anything.
            if (bad < 36) for (data[0][bad + 1 ..]) |*v| {
                v.* = if (mode == .mismatch) random.random().int(u8) else random.random().int(u64);
            };
            for ([_][2]usize{ .{ 40, 40 }, .{ n, n }, .{ 18, 40 }, .{ 40, 21 }, .{ 0, 5 } }) |lens| {
                const old = try outcome(a, &scalar, &data, size, lens[0], lens[1], n);
                try t.expectEqual(old, try outcome(a, &wide, &data, size, lens[0], lens[1], n));
            }
        };
    }
}

test "checks are joined only where the memory is known to be there and a turn writes nothing" {
    const t = std.testing;
    const a = t.allocator;
    var unknown = try probe(a, .sum, false);
    defer unknown.deinit(a);
    try t.expect(!try run(a, &unknown, a));

    var writes = try probe(a, .sum, true);
    defer writes.deinit(a);
    const load = std.mem.findScalarLast(ssa.Op, writes.insts.items(.op), .load64).?;
    writes.insts.set(load, .{ .op = .store64, .ty = .void, .lhs = writes.insts.items(.lhs)[load], .rhs = 0 });
    try t.expect(!try run(a, &writes, a));

    // The size of an element that is not the step from one to the next proves nothing.
    var other = try probe(a, .sum, true);
    defer other.deinit(a);
    for (0..other.insts.len) |i| if (other.insts.items(.op)[i] == .param) if (ssa.Borrow.decode(other.insts.get(i))) |p| {
        var proof = p;
        proof.bytes = 4;
        other.insts.items(.rhs)[i] = @bitCast(proof);
    };
    try t.expect(!try run(a, &other, a));
}

test "a loop that only looks for a byte is left to the search" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |single| {
        var f = try probe(a, .mismatch, true);
        defer f.deinit(a);
        const load = std.mem.findScalarLast(ssa.Op, f.insts.items(.op), .load8).?;
        if (single) f.insts.set(load, ssa.Inst.makeConst(.u64, 7));
        try t.expectEqual(!single, try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
    }
}
