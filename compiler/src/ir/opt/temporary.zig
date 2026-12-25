//! A copy between locals with disjoint lives can use one slot throughout.
//! A fresh heap copy that only lends out its bytes until it is freed can lend the original bytes instead.
//! Both heap operations must come from the default allocator. Take no extra stack space, change no
//! cleanup order and never pass the old address to a call. A recoverable allocation failure stays.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const loops = @import("loop_form.zig");
const derived = @import("derived.zig");
const assert = std.debug.assert;
const testing = std.testing;

/// A whole transfer of one stack slot to another. Both addresses start
/// at zero offset and advance one access width at a time. The unsigned
/// test is on the next offset. The exact size fits in u32, so it cannot
/// wrap the u64 counter. The last turn writes the last word and leaves.
pub const Move = struct {
    head: Block,
    exit: Block,
    source: Id,
    dest: Id,

    fn slot(f: *const F, access: loops.Access) ?Id {
        const p = access.place;
        if (p.len != 1 or p.parts[0].times != 1 or p.at != 0) return null;
        if (p.turn.by != null or p.turn.at != access.width) return null;
        const v = p.parts[0].value;
        const x = f.insts.get(v);
        if (x.op != .stack_alloc or x.aux != ssa.NONE or x.lhs == 0 or x.lhs % access.width != 0) return null;
        return v;
    }

    pub fn whole(f: *const F, form: *const loops.Form) ?Move {
        if (form.refused != null or form.blocks.len != 1 or form.exits.len != 1 or form.accesses.len != 2) return null;
        const read = form.accesses[0];
        const write = form.accesses[1];
        if (read.write or !write.write or write.width != read.width or f.insts.items(.rhs)[write.inst] != read.inst) {
            return null;
        }
        const src = slot(f, read) orelse return null;
        const dst = slot(f, write) orelse return null;
        const size = f.insts.items(.lhs)[src];
        if (src == dst or size != f.insts.items(.lhs)[dst] or f.insts.items(.rhs)[src] != f.insts.items(.rhs)[dst]) {
            return null;
        }
        const exit = form.exits[0];
        const cmp = f.insts.get(exit.cond);
        if (!exit.stays or !exit.asks.onlyCount() or cmp.op != .cmp_ult) return null;
        const next = form.sums.get(cmp.lhs) orelse return null;
        if (next.len != 0 or next.at != read.width or next.turn.by != null or next.turn.at != read.width) return null;
        const limit = f.insts.get(cmp.rhs);
        if (limit.op != .const_u64 or limit.constVal() != size) return null;
        const block = f.blocks.items[form.head];
        for (f.insts.items(.op)[block.inst_start + 1 .. block.inst_end]) |op| switch (op) {
            .phi, .copy, .const_u64, .reinterpret, .add, .gep, .cmp_ult, .branch => {},
            else => if (!derived.accesses(op)) return null,
        };
        return .{ .head = form.head, .exit = exit.to, .source = src, .dest = dst };
    }

    const Life = struct {
        after: bool = false,
        source: bool = false,
        dest: bool = false,
    };

    // Only the destination may be passed to a call, and only after the
    // move. Nothing outside the loop can use a value made inside it.
    fn uses(m: Move, f: *const F, r: *const loops.Reader, from: []const derived.Mask, life: []Life) bool {
        for (f.blocks.items, 0..) |block, b| {
            if (b == m.head) continue;
            for (block.inst_start + 1..block.inst_end) |i| {
                const x = f.insts.get(i);
                var mask: derived.Mask = 0;
                var inputs = f.operands(i);
                while (inputs.next()) |input| {
                    if (r.store.home[input.value] == m.head) return false;
                    mask |= from[input.value];
                }
                if (mask == 0) continue;
                switch (x.op) {
                    .copy, .reinterpret => continue,
                    .add, .gep => if (from[x.rhs] == 0) continue,
                    else => {},
                }
                if (mask == 3) return false;
                if (x.op == .call) {
                    if (mask == 1 or !r.tree.dominates(m.head, @intCast(b))) return false;
                } else {
                    if (!derived.accesses(x.op)) return false;
                    if (x.op.isStore() and from[x.rhs] != 0) return false;
                }
                if (mask == 1) life[b].source = true else life[b].dest = true;
            }
        }
        return true;
    }

    // No source access or return to the copy is reachable from its exit.
    // Going backwards from each destination use as far as the copy, there
    // must be no source access even on a path that bypasses it altogether.
    fn apart(m: Move, f: *const F, life: []Life, work: []Block) bool {
        assert(work.len == life.len);
        assert(m.exit != m.head);
        var n: usize = 1;
        work[0] = m.exit;
        life[m.exit].after = true;
        var i: usize = 0;
        while (i < n) : (i += 1) {
            const b = work[i];
            if (b == m.head or life[b].source) return false;
            for (f.terminator(b).edges()) |next| {
                if (next == ssa.NONE or life[next].after) continue;
                life[next].after = true;
                work[n] = next;
                n += 1;
            }
        }
        n = 0;
        for (life, 0..) |l, b| {
            if (l.dest) {
                work[n] = @intCast(b);
                n += 1;
            }
        }
        i = 0;
        while (i < n) : (i += 1) {
            const b = work[i];
            if (life[b].source) return false;
            for (f.predsOf(b)) |prev| {
                if (prev == m.head or life[prev].dest) continue;
                life[prev].dest = true;
                work[n] = prev;
                n += 1;
            }
        }
        return true;
    }

    // Recompute aliases after each success, including the newly shared
    // slot. Dropping a self edge changes neither dominance nor block homes.
    pub fn apply(a: std.mem.Allocator, f: *F, r: *const loops.Reader, moves: []const Move) !bool {
        const from = try a.alloc(derived.Mask, f.insts.len);
        const life = try a.alloc(Life, f.blocks.items.len);
        const work = try a.alloc(Block, f.blocks.items.len);
        var changed = false;
        for (moves) |m| {
            if (f.insts.items(.op)[m.source] != .stack_alloc or f.insts.items(.op)[m.dest] != .stack_alloc) continue;
            @memset(from, 0);
            from[m.source] = 1;
            from[m.dest] = 2;
            derived.spread(f, null, from);
            @memset(life, .{});
            if (!m.uses(f, r, from, life) or !m.apart(f, life, work)) continue;
            const first = @min(m.source, m.dest);
            const second = @max(m.source, m.dest);
            if (!r.tree.dominates(r.store.home[first], r.store.home[second])) continue;
            assert(first < second);
            assert(from[first] != from[second]);
            f.insts.set(second, .{ .op = .copy, .ty = .ptr, .lhs = first });
            const block = f.blocks.items[m.head];
            for (block.inst_start + 1..block.inst_end - 1) |i| f.insts.set(i, .{ .op = .nop, .ty = .void });
            f.insts.set(block.inst_end - 1, .{ .op = .jump, .ty = .void, .aux = m.exit });
            changed = true;
        }
        return changed;
    }
};

fn heap(f: *const F, i: Id, role: ssa.SystemHeap) bool {
    const x = f.insts.get(i);
    if (x.op != .call_indirect or x.rhs != 1 or x.aux >= f.insts.len) return false;
    const to = f.insts.get(x.aux);
    return to.op == .extern_addr and to.rhs == @backingInt(role);
}

/// A read consumes one use of p, directly or through an address used only by that read.
/// An address used twice, stored, compared, returned, or carried around a loop fails the count.
fn reads(f: *const F, uses: []const u32, p: Id, first: Id, end: Id) ?Id {
    var accounted: u32 = 3; // null test, copy destination, release
    for (first..end) |i| {
        const x = f.insts.get(i);
        if (x.op == .call_indirect) {
            if (!heap(f, @intCast(i), .release) or f.callArgsOf(i)[0] != p) return null;
            if (uses[i] != 0 or f.unwinds(i) or f.tailCall(i)) return null;
            return if (accounted > 3 and accounted == uses[p]) @intCast(i) else null;
        }
        if (x.op.isLoad()) {
            if (x.lhs == p) {
                accounted += 1;
            } else if (x.lhs >= first and x.lhs < i and uses[x.lhs] == 1) {
                const addr = f.insts.get(x.lhs);
                if (addr.op == .add and (addr.lhs == p or addr.rhs == p)) accounted += 1;
            }
        } else if (!x.op.isPureValue()) return null;
    }
    return null;
}

fn local(f: *const F, v: Id) bool {
    const x = f.insts.get(v);
    return x.op == .stack_alloc or
        (x.op == .reinterpret and x.ty == .u64 and f.insts.items(.op)[x.lhs] == .stack_alloc);
}

/// A nonreturning failure handler can have a cleanup pad when the caller owns other data.
/// Its ordinary continuation must still end immediately, and a catch is observable.
fn fatal(f: *const F, block: ssa.BlockInfo) bool {
    const term = f.insts.get(block.inst_end - 1);
    if (term.op == .trap) return true;
    if (term.op != .unwind) return false;
    const normal = f.blocks.items[term.aux];
    if (normal.inst_end != normal.inst_start + 2 or f.insts.items(.op)[normal.inst_start + 1] != .trap) return false;
    const pad = f.insts.get(f.blocks.items[term.rhs].inst_start + 1);
    return pad.op == .caught and pad.aux == @backingInt(ssa.Op.Landing.cleanup);
}

fn borrow(m: *const ssa.Module, f: *F, uses: []const u32, p: Id, branch: ssa.Inst) bool {
    if (branch.op != .branch or branch.lhs != p + 1 or uses[p + 1] != 1) return false;
    const cmp = f.insts.get(p + 1);
    if (cmp.op != .cmp_ne and cmp.op != .cmp_eq) return false;
    const zero = f.insts.get(if (cmp.lhs == p) cmp.rhs else if (cmp.rhs == p) cmp.lhs else return false);
    if (zero.op != .const_u64 or zero.constVal() != 0) return false;
    const ok = f.blocks.items[if (cmp.op == .cmp_ne) branch.rhs else branch.aux];
    const failure = f.blocks.items[if (cmp.op == .cmp_ne) branch.aux else branch.rhs];
    if (ok.preds_len != 1 or ok.inst_start == 0 or !fatal(f, failure)) return false;
    var copy = ok.inst_start + 1;
    while (f.insts.items(.op)[copy] == .extern_addr) copy += 1;
    if (uses[copy] != 0 or @import("derived.zig").library(m, f, copy) != .memcpy) return false;
    const args = f.callArgsOf(copy);
    if (args.len != 3 or args[0] != p or args[2] != f.callArgsOf(p)[0]) return false;
    // The original must remain available as an ordinary local for every read.
    const source = f.insts.get(args[1]);
    if (!local(f, args[1]) and !(source.op == .add and (local(f, source.lhs) or local(f, source.rhs)))) return false;
    const release = reads(f, uses, p, copy + 1, ok.inst_end - 1) orelse return false;
    assert(uses[p] >= 4);
    f.insts.set(p, .{ .op = .copy, .ty = f.insts.items(.ty)[p], .lhs = args[1] });
    f.insts.set(p + 1, ssa.Inst.makeConst(.i1, @intFromBool(cmp.op == .cmp_ne)));
    for ([_]Id{ copy, release }) |dead| f.insts.set(dead, .{ .op = .nop, .ty = .void });
    return true;
}

pub fn run(a: std.mem.Allocator, m: *const ssa.Module, f: *F) !bool {
    var changed = false;
    var uses: ?[]u32 = null;
    for (f.blocks.items) |block| {
        if (block.inst_end - block.inst_start < 4) continue;
        const p = block.inst_end - 3;
        if (!heap(f, p, .allocate)) continue;
        if (uses == null) {
            const counts = try a.alloc(u32, f.insts.len);
            @memset(counts, 0);
            for (0..f.insts.len) |user| {
                var inputs = f.operands(user);
                while (inputs.next()) |input| counts[input.value] +|= 1;
            }
            uses = counts;
        }
        if (borrow(m, f, uses.?, p, f.insts.get(p + 2))) changed = true;
    }
    return changed;
}

test "ir.opt.borrow a read-only temporary from its source without escaping" {
    const Case = enum {
        plain,
        reverse,
        cleanup,
        caught,
        custom,
        other_free,
        changed,
        size,
        identity,
        outlive,
        used_copy,
        modified,
        address,
        swapped,
        recover,
        tail,
    };
    for (std.enums.values(Case)) |case| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        var b = try ssa.SsaBuilder.init(a, "read", &.{ .u64, .u64 }, if (case == .tail) .void else .u64);
        const entry = try b.createBlock();
        const ok = try b.createBlock();
        const bad = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const index = try b.param(1);
        const zero = try b.constU64(0);
        const buffer = try b.stackAlloc(64, 1);
        try b.store8(buffer, try b.constU64(17), 3);
        try b.store8(buffer, try b.constU64(25), 6);
        const source = try b.add(if (case == .plain) try b.reinterpret(buffer, .u64) else buffer, index);
        const get = try b.externAddr(try m.internExternSym(a, "malloc"));
        const drop = try b.externAddr(try m.internExternSym(a, "free"));
        const copy = try b.externAddr(try m.internExternSym(a, "memcpy"));
        const p = try b.callIndirect(get, .u64, &.{n});
        if (case == .reverse) {
            try b.branch(try b.cmp(.cmp_eq, zero, p), bad, ok);
        } else {
            try b.branch(try b.cmp(.cmp_ne, p, zero), ok, bad);
        }
        b.switchToBlock(bad);
        const unwinds = case == .cleanup or case == .caught;
        if (unwinds) {
            const normal = try b.createBlock();
            const pad = try b.createBlock();
            _ = try b.callIndirect(try b.externAddr(try m.internExternSym(a, "fail")), .void, &.{});
            try b.unwind(normal, pad);
            b.switchToBlock(pad);
            _ = try b.caught(if (case == .cleanup) .cleanup else .catch_all);
            try b.trap();
            b.switchToBlock(normal);
        }
        if (case == .recover) try b.ret(zero) else try b.trap();
        b.switchToBlock(ok);
        const result = try b.callIndirect(copy, .u64, &.{ p, source, if (case == .size) index else n });
        if (case == .changed) try b.store8(source, n, 0);
        if (case == .modified) try b.store8(p, n, 0);
        const address = try b.add(p, index);
        const first = try b.load8(p, 0);
        const last = try b.load8(address, 0);
        _ = try b.callIndirect(drop, .void, &.{if (case == .swapped) source else p});
        if (case == .tail) try b.tailRet(null) else try b.ret(switch (case) {
            .identity => p,
            .outlive => try b.load8(p, 0),
            .used_copy => result,
            .address => address,
            else => try b.add(first, last),
        });
        var f = try b.finish();
        for (0..f.insts.len) |i| {
            var x = f.insts.get(i);
            if (case != .custom) @import("cfg.zig").heapOrigin(&m, .allocate, (&x)[0..1]);
            if (case != .other_free) @import("cfg.zig").heapOrigin(&m, .release, (&x)[0..1]);
            f.insts.set(i, x);
        }
        const should = case == .plain or case == .reverse or case == .cleanup;
        const before = @import("honest.zig").Before.of(&f);
        const changed = try run(a, &m, &f);
        try before.check(&f, "temporary", changed);
        try testing.expectEqual(should, changed);
        if (should) {
            var interp = ssa.Interp.init(a, &m, .{});
            const value = try interp.run(&f, &.{ .{ .word = 4 }, .{ .word = 3 } });
            try testing.expectEqual(42, try value.bits());
        }
        const live: usize = if (should) 0 else 3;
        try testing.expectEqual(
            live + @intFromBool(unwinds),
            std.mem.countScalar(ssa.Op, f.insts.items(.op), .call_indirect),
        );
    }
}
