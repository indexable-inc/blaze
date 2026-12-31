//! Liveness-based stack-slot coloring for SSA functions.
//!
//! Coalesces provably non-overlapping `stack_alloc` instructions into shared slots after all alias-based
//! IR optimizations have finished and before codegen lays out the stack frame.
//!
//! Soundness invariants:
//! - Every `stack_alloc` with `aux != NONE` (target register-save area) is never touched.
//! - Forward provenance propagation (`spread`) tracks every SSA value transitively derived from each slot.
//! - A slot is marked escaped (`kept`) if any derived value is stored into memory, returned, passed to a
//!   non-`.lent` direct call, passed to a non-library indirect call, or consumed by any unclassified op.
//! - For non-escaping slots, memory liveness is `(fwd_before & bwd_after) | touch`, where `touch` covers
//!   every memory access, `.lent` call, known library call, and comparison on any derived pointer, and
//!   re-executing the slot's own `stack_alloc` kills prior contents (matching `ssa/interp.zig`).
//! - For escaping slots, liveness begins at the first use of any derived value and persists forever along
//!   all forward CFG paths (`fwd_before | any_use`), so escaped slots may only coalesce when they lie in
//!   strictly mutually exclusive acyclic branches (no CFG path between their uses in either direction).
//! - Coalesced representatives always dominate every merged use: if the earliest member is in block 0 it
//!   remains in place with `max(size)` and `max(align)`; otherwise a fresh slot is hoisted to block 0.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const derived = @import("derived.zig");
const loop_tree = @import("loop_tree.zig");
const Trace = @import("../explain.zig").Trace;
const Allocator = std.mem.Allocator;
const Function = ssa.Function;
const Module = ssa.Module;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const Op = ssa.Op;
const NONE = ssa.NONE;
const assert = std.debug.assert;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const testing = std.testing;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const DynamicBitSetUnmanaged = std.DynamicBitSetUnmanaged;

/// Upper bound on slots colored per function (8 x 64-bit words per bitset).
const max_slots: usize = 512;
const max_words: usize = max_slots / 64;
/// Upper bound on total per-function bitset words (`from` + `dataflow` + `events` + `conflicts` <= 8 MiB).
const max_total_words: usize = 1 << 20;
const max_spread_rounds: usize = 64;
const max_dataflow_steps: usize = 1 << 20;
const no_slot: u16 = math.maxInt(u16);

comptime {
    assert(max_slots % 64 == 0);
    assert(max_words == 8);
    assert(max_slots < no_slot);
}

const Mask = [max_words]u64;

fn isPureForward(op: Op) bool {
    return derived.forwards(op) and op != .udiv and op != .sdiv and op != .urem;
}

/// Native memory loads/stores whose `lhs` is a pointer address (never SFI sandbox offsets).
fn isMemoryAccess(op: Op) bool {
    return switch (op) {
        .load8,
        .load16,
        .load32,
        .load64,
        .load128,
        .peek128,
        .atomic_load,
        .store8,
        .store16,
        .store32,
        .store64,
        .store128,
        .atomic_store,
        => true,
        else => false,
    };
}

fn isStoreAccess(op: Op) bool {
    return op.isStore() or op == .atomic_store;
}

fn maskAny(m: []const u64) bool {
    var acc: u64 = 0;
    for (m) |w| acc |= w;
    return acc != 0;
}

fn maskOr(dst: []u64, src: []const u64) void {
    assert(dst.len == src.len);
    for (dst, src) |*d, s| d.* |= s;
}

fn maskOrChanged(dst: []u64, src: []const u64) bool {
    assert(dst.len == src.len);
    var changed = false;
    for (dst, src) |*d, s| {
        const next = d.* | s;
        if (next != d.*) {
            d.* = next;
            changed = true;
        }
    }
    return changed;
}

fn maskSetBit(m: []u64, bit: usize) void {
    m[bit / 64] |= @as(u64, 1) << @intCast(bit % 64);
}

fn maskClearBit(m: []u64, bit: usize) void {
    m[bit / 64] &= ~(@as(u64, 1) << @intCast(bit % 64));
}

fn maskGetBit(m: []const u64, bit: usize) bool {
    return (m[bit / 64] >> @intCast(bit % 64)) & 1 != 0;
}

/// Returns whether `f` has at least two eligible `stack_alloc` instructions.
pub fn hasCandidates(f: *const Function) bool {
    if (f.absent() or f.machine != null or f.blocks.items.len == 0) return false;
    var count: usize = 0;
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);
    for (ops, tys, lhss, rhss, auxs) |op, ty, size, alignment, aux| {
        if (op == .stack_alloc and ty == .ptr and aux == NONE and validSlot(size, alignment)) {
            count += 1;
            if (count >= 2) return true;
        }
    }
    return false;
}

fn validSlot(size: u32, alignment: u32) bool {
    return size <= math.maxInt(u24) and alignment != 0 and alignment <= math.maxInt(u24) and
        math.isPowerOfTwo(alignment);
}

const SlotInfo = struct {
    inst: ValueId,
    block: BlockId,
    loop_id: u32,
    size: u32,
    alignment: u32,
};

/// Returns the innermost loop identifier for every reachable block:
/// - Natural loop header `h` (or `nodes[b].parent`) when inside a natural loop.
/// - `NONE` when outside all cycles.
/// - Distinct per-block sentinel (`0x8000_0000 | b`) when inside an irreducible cycle.
fn loopIds(
    scratch: Allocator,
    f: *const Function,
    dom: *const ssa.DomInfo,
    in_cycle: *const DynamicBitSetUnmanaged,
) ![]u32 {
    const nb = f.blocks.items.len;
    const nodes = try loop_tree.build(scratch, f, dom);
    const ids = try scratch.alloc(u32, nb);
    for (nodes, ids, 0..) |node, *id, b| {
        if (node.header) {
            id.* = @intCast(b);
        } else if (node.parent != NONE) {
            id.* = node.parent;
        } else if (in_cycle.isSet(b)) {
            id.* = 0x8000_0000 | @as(u32, @intCast(b));
        } else {
            id.* = NONE;
        }
    }
    return ids;
}

/// Computes the lowest common dominator of reachable blocks `a` and `b`.
fn lowestCommonDom(dom: *const ssa.DomInfo, a_in: BlockId, b_in: BlockId) BlockId {
    var a = a_in;
    var b = b_in;
    var steps: usize = 0;
    while (a != b) : (steps += 1) {
        assert(steps < dom.idom.len * 2 + 2);
        while (dom.rpo_num[a] > dom.rpo_num[b]) a = dom.idom[a];
        while (dom.rpo_num[b] > dom.rpo_num[a]) b = dom.idom[b];
    }
    return a;
}

/// Marks blocks that can reach themselves via a non-empty CFG path (i.e. inside any cycle/loop).
fn cycleBlocks(scratch: Allocator, f: *const Function, dom: *const ssa.DomInfo) !DynamicBitSetUnmanaged {
    const nb = f.blocks.items.len;
    var in_cycle = try DynamicBitSetUnmanaged.initEmpty(scratch, nb);
    var work = try scratch.alloc(BlockId, nb);
    var seen = try DynamicBitSetUnmanaged.initEmpty(scratch, nb);
    var fseen = try DynamicBitSetUnmanaged.initEmpty(scratch, nb);
    // Find back-edges and general cycle members by marking blocks that can reach a header dominating them
    // or any predecessor that reaches a node with smaller/equal RPO number.
    for (0..nb) |b| {
        if (dom.rpo_num[b] == NONE) continue;
        for (f.terminator(@intCast(b)).edges()) |succ| {
            if (succ == NONE or dom.rpo_num[succ] == NONE) continue;
            if (dom.rpo_num[succ] > dom.rpo_num[b]) continue;
            // `b -> succ` is a back/retreating edge; mark every block reachable backwards from `b` up to `succ`
            // (and conservatively any block reachable from `succ` that can reach `b`).
            seen.unsetAll();
            var sp: usize = 0;
            if (b == succ) {
                in_cycle.set(b);
                continue;
            }
            seen.set(b);
            work[sp] = @intCast(b);
            sp += 1;
            while (sp != 0) {
                sp -= 1;
                const cur = work[sp];
                for (f.predsOf(cur)) |pred| {
                    if (dom.rpo_num[pred] == NONE or seen.isSet(pred)) continue;
                    seen.set(pred);
                    if (pred != succ) {
                        work[sp] = pred;
                        sp += 1;
                    }
                }
            }
            if (!seen.isSet(succ)) continue;
            // Forward BFS from `succ` restricted to `seen` gives the exact blocks on paths `succ ->* b`.
            in_cycle.set(succ);
            in_cycle.set(b);
            fseen.unsetAll();
            fseen.set(succ);
            work[0] = succ;
            sp = 1;
            while (sp != 0) {
                sp -= 1;
                const cur = work[sp];
                for (f.terminator(cur).edges()) |next| {
                    if (next == NONE or !seen.isSet(next) or fseen.isSet(next)) continue;
                    fseen.set(next);
                    in_cycle.set(next);
                    work[sp] = next;
                    sp += 1;
                }
            }
        }
    }
    return in_cycle;
}

/// Collects up to `cap` eligible `stack_alloc` slots (largest first when truncated), skipping vector-home slots.
fn collectSlots(
    scratch: Allocator,
    f: *const Function,
    dom: *const ssa.DomInfo,
    loop_ids: []const u32,
) ![]SlotInfo {
    const n = f.insts.len;
    const nb = f.blocks.items.len;
    assert(n > 0);
    assert(nb > 0);
    const words_per_bit = 3 * n + 8 * nb + max_slots;
    if (words_per_bit > max_total_words) return &.{};
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);

    // Protect stack_allocs directly referenced by lowered `.vector` or `.encoded` instructions.
    var vector_slot = try DynamicBitSetUnmanaged.initEmpty(scratch, n);
    for (ops, 0..) |op, i| {
        if (op != .vector and op != .encoded) continue;
        for (f.callArgsOf(i)) |arg| {
            if (arg < n and ops[arg] == .stack_alloc) vector_slot.set(arg);
        }
    }

    var list: ArrayListUnmanaged(SlotInfo) = .empty;
    for (f.blocks.items, 0..) |blk, b| {
        if (dom.rpo_num[b] == NONE) continue;
        const lid = loop_ids[b];
        for (blk.inst_start..blk.inst_end) |i| {
            if (ops[i] != .stack_alloc or tys[i] != .ptr or auxs[i] != NONE or vector_slot.isSet(i)) continue;
            if (!validSlot(lhss[i], rhss[i])) continue;
            try list.append(scratch, .{
                .inst = @intCast(i),
                .block = @intCast(b),
                .loop_id = lid,
                .size = lhss[i],
                .alignment = rhss[i],
            });
        }
    }
    if (list.items.len < 2) return &.{};

    const max_words_for_fn: usize = @max(@as(usize, 1), @min(max_words, max_total_words / words_per_bit));
    const cap = @min(max_slots, max_words_for_fn * 64);
    if (list.items.len > cap) {
        mem.sortUnstable(SlotInfo, list.items, {}, struct {
            fn less(_: void, a: SlotInfo, b: SlotInfo) bool {
                if (a.size != b.size) return a.size > b.size;
                if (a.alignment != b.alignment) return a.alignment > b.alignment;
                return a.inst < b.inst;
            }
        }.less);
        list.items.len = cap;
    }
    return list.items;
}

const Analysis = struct {
    f: *const Function,
    module: ?*const Module,
    callees: ssa.CalleeFacts,
    slots: []const SlotInfo,
    slot_of_inst: []const u16,
    words: usize,
    from: []u64,
    escaped: Mask = @splat(0),

    fn fromOf(self: *const Analysis, v: ValueId) []const u64 {
        return self.from[@as(usize, v) * self.words ..][0..self.words];
    }

    fn fromMut(self: *Analysis, v: ValueId) []u64 {
        return self.from[@as(usize, v) * self.words ..][0..self.words];
    }

    fn spread(self: *Analysis) bool {
        const n = self.f.insts.len;
        const ops = self.f.insts.items(.op);
        assert(self.words >= 1 and self.words <= max_words);
        var round: usize = 0;
        while (round < max_spread_rounds) : (round += 1) {
            var changed = false;
            for (ops, 0..) |op, i| {
                const dst = self.fromMut(@intCast(i));
                if (derived.forwards(op)) {
                    var inputs = self.f.operands(i);
                    while (inputs.next()) |input| {
                        if (input.value < n) changed = maskOrChanged(dst, self.fromOf(input.value)) or changed;
                    }
                } else if (op == .call_indirect) {
                    if (derived.library(self.module, self.f, i)) |kind| {
                        if (kind.returnsDst()) {
                            const args = self.f.callArgsOf(i);
                            if (args.len != 0 and args[0] < n) {
                                changed = maskOrChanged(dst, self.fromOf(args[0])) or changed;
                            }
                        }
                    }
                }
            }
            if (!changed) return true;
        }
        return false;
    }

    fn computeEscapes(self: *Analysis) void {
        const n = self.f.insts.len;
        const ops = self.f.insts.items(.op);
        const rhss = self.f.insts.items(.rhs);
        const esc = self.escaped[0..self.words];
        for (ops, 0..) |op, i| {
            if (derived.forwards(op) or derived.compares(op)) continue;
            if (isMemoryAccess(op)) {
                if (isStoreAccess(op) and rhss[i] < n) maskOr(esc, self.fromOf(rhss[i]));
                continue;
            }
            if (op == .call_indirect) {
                if (derived.library(self.module, self.f, i)) |kind| {
                    const args = self.f.callArgsOf(i);
                    for (args, 0..) |arg, k| {
                        if (arg >= n) continue;
                        const safe_arg = k == 0 or (k == 1 and kind.readsSrc());
                        if (!safe_arg) maskOr(esc, self.fromOf(arg));
                    }
                    continue;
                }
            }
            if (op == .call) {
                for (self.f.callArgsOf(i), 0..) |arg, k| {
                    if (arg < n and !ssa.Attributes.takes(self.callees, .lent, self.f, i, k)) {
                        maskOr(esc, self.fromOf(arg));
                    }
                }
                continue;
            }
            var inputs = self.f.operands(i);
            while (inputs.next()) |input| {
                if (input.value < n) maskOr(esc, self.fromOf(input.value));
            }
        }
    }

    /// Computes `active` (slots live-touched at `i`) and `bwd_touch` (non-escaping slots touched at `i`).
    fn instUses(self: *const Analysis, i: usize, active: []u64, bwd_touch: []u64) void {
        const n = self.f.insts.len;
        const w = self.words;
        assert(active.len == w and bwd_touch.len == w);
        @memset(active, 0);
        @memset(bwd_touch, 0);
        const op = self.f.insts.items(.op)[i];
        if (op == .stack_alloc) return;
        const is_fwd = isPureForward(op);
        var inputs = self.f.operands(i);
        while (inputs.next()) |input| {
            if (input.value >= n) continue;
            const src = self.fromOf(input.value);
            if (is_fwd) {
                for (active, src, self.escaped[0..w]) |*a, s, e| a.* |= s & e;
            } else {
                for (active, bwd_touch, src, self.escaped[0..w]) |*a, *b, s, e| {
                    a.* |= s;
                    b.* |= s & ~e;
                }
            }
        }
    }
};

const Dataflow = struct {
    fwd_in: []u64,
    fwd_out: []u64,
    fwd_gen: []u64,
    fwd_kill: []u64,
    bwd_in: []u64,
    bwd_out: []u64,
    bwd_gen: []u64,
    bwd_kill: []u64,
    words: usize,

    fn slice(buf: []u64, b: usize, w: usize) []u64 {
        return buf[b * w ..][0..w];
    }

    fn init(scratch: Allocator, an: *const Analysis) !?Dataflow {
        const nb = an.f.blocks.items.len;
        const w = an.words;
        assert(nb > 0);
        const total = nb * w;
        var df: Dataflow = .{
            .fwd_in = try scratch.alloc(u64, total),
            .fwd_out = try scratch.alloc(u64, total),
            .fwd_gen = try scratch.alloc(u64, total),
            .fwd_kill = try scratch.alloc(u64, total),
            .bwd_in = try scratch.alloc(u64, total),
            .bwd_out = try scratch.alloc(u64, total),
            .bwd_gen = try scratch.alloc(u64, total),
            .bwd_kill = try scratch.alloc(u64, total),
            .words = w,
        };
        @memset(df.fwd_in, 0);
        @memset(df.fwd_out, 0);
        @memset(df.fwd_gen, 0);
        @memset(df.fwd_kill, 0);
        @memset(df.bwd_in, 0);
        @memset(df.bwd_out, 0);
        @memset(df.bwd_gen, 0);
        @memset(df.bwd_kill, 0);

        var act_buf: Mask = @splat(0);
        var bwd_buf: Mask = @splat(0);
        for (an.f.blocks.items, 0..) |blk, b| {
            const fg = slice(df.fwd_gen, b, w);
            const fk = slice(df.fwd_kill, b, w);
            for (blk.inst_start..blk.inst_end) |i| {
                const s = an.slot_of_inst[i];
                if (s != no_slot and !maskGetBit(an.escaped[0..w], s)) {
                    maskSetBit(fk, s);
                    maskClearBit(fg, s);
                    continue;
                }
                an.instUses(i, act_buf[0..w], bwd_buf[0..w]);
                maskOr(fg, act_buf[0..w]);
            }
            @memcpy(slice(df.fwd_out, b, w), fg);

            const bg = slice(df.bwd_gen, b, w);
            const bk = slice(df.bwd_kill, b, w);
            var i = blk.inst_end;
            while (i > blk.inst_start) {
                i -= 1;
                const s = an.slot_of_inst[i];
                if (s != no_slot and !maskGetBit(an.escaped[0..w], s)) {
                    maskSetBit(bk, s);
                    maskClearBit(bg, s);
                    continue;
                }
                an.instUses(i, act_buf[0..w], bwd_buf[0..w]);
                maskOr(bg, bwd_buf[0..w]);
            }
            @memcpy(slice(df.bwd_in, b, w), bg);
        }

        if (!try df.solveForward(scratch, an.f)) return null;
        if (!try df.solveBackward(scratch, an.f)) return null;
        return df;
    }

    fn solveForward(df: *Dataflow, scratch: Allocator, f: *const Function) !bool {
        const nb = f.blocks.items.len;
        const w = df.words;
        assert(nb > 0);
        const queue = try scratch.alloc(BlockId, nb);
        var in_q = try DynamicBitSetUnmanaged.initEmpty(scratch, nb);
        var head: usize = 0;
        var tail: usize = 0;
        var count: usize = 0;
        for (0..nb) |b| {
            if (maskAny(slice(df.fwd_out, b, w))) {
                queue[tail] = @intCast(b);
                tail = (tail + 1) % nb;
                count += 1;
                in_q.set(b);
            }
        }
        var steps: usize = 0;
        while (count != 0) {
            steps += 1;
            if (steps > max_dataflow_steps) return false;
            const b = queue[head];
            head = (head + 1) % nb;
            count -= 1;
            in_q.unset(b);
            const out_b = slice(df.fwd_out, b, w);
            for (f.terminator(b).edges()) |succ| {
                if (succ == NONE) continue;
                const in_s = slice(df.fwd_in, succ, w);
                if (!maskOrChanged(in_s, out_b)) continue;
                const out_s = slice(df.fwd_out, succ, w);
                const kill_s = slice(df.fwd_kill, succ, w);
                const gen_s = slice(df.fwd_gen, succ, w);
                var out_changed = false;
                for (out_s, in_s, kill_s, gen_s) |*o, iv, kv, gv| {
                    const next = (iv & ~kv) | gv;
                    if (next != o.*) {
                        o.* = next;
                        out_changed = true;
                    }
                }
                if (out_changed and !in_q.isSet(succ)) {
                    assert(count < nb);
                    queue[tail] = succ;
                    tail = (tail + 1) % nb;
                    count += 1;
                    in_q.set(succ);
                }
            }
        }
        return true;
    }

    fn solveBackward(df: *Dataflow, scratch: Allocator, f: *const Function) !bool {
        const nb = f.blocks.items.len;
        const w = df.words;
        assert(nb > 0);
        const queue = try scratch.alloc(BlockId, nb);
        var in_q = try DynamicBitSetUnmanaged.initEmpty(scratch, nb);
        var head: usize = 0;
        var tail: usize = 0;
        var count: usize = 0;
        for (0..nb) |b| {
            if (maskAny(slice(df.bwd_in, b, w))) {
                queue[tail] = @intCast(b);
                tail = (tail + 1) % nb;
                count += 1;
                in_q.set(b);
            }
        }
        var steps: usize = 0;
        while (count != 0) {
            steps += 1;
            if (steps > max_dataflow_steps) return false;
            const b = queue[head];
            head = (head + 1) % nb;
            count -= 1;
            in_q.unset(b);
            const in_b = slice(df.bwd_in, b, w);
            for (f.predsOf(b)) |pred| {
                const out_p = slice(df.bwd_out, pred, w);
                if (!maskOrChanged(out_p, in_b)) continue;
                const in_p = slice(df.bwd_in, pred, w);
                const kill_p = slice(df.bwd_kill, pred, w);
                const gen_p = slice(df.bwd_gen, pred, w);
                var in_changed = false;
                for (in_p, out_p, kill_p, gen_p) |*iv, ov, kv, gv| {
                    const next = (ov & ~kv) | gv;
                    if (next != iv.*) {
                        iv.* = next;
                        in_changed = true;
                    }
                }
                if (in_changed and !in_q.isSet(pred)) {
                    assert(count < nb);
                    queue[tail] = pred;
                    tail = (tail + 1) % nb;
                    count += 1;
                    in_q.set(pred);
                }
            }
        }
        return true;
    }
};

fn buildConflicts(scratch: Allocator, an: *const Analysis, df: *const Dataflow) ![]u64 {
    const m = an.slots.len;
    const w = an.words;
    const conflicts = try scratch.alloc(u64, m * w);
    @memset(conflicts, 0);

    var ev_inst: ArrayListUnmanaged(u32) = .empty;
    var ev_act: ArrayListUnmanaged(u64) = .empty;
    var ev_fwd: ArrayListUnmanaged(u64) = .empty;
    var cur_fwd: Mask = @splat(0);
    var cur_bwd: Mask = @splat(0);
    var act_buf: Mask = @splat(0);
    var bwd_buf: Mask = @splat(0);
    var live_buf: Mask = @splat(0);

    for (an.f.blocks.items, 0..) |blk, b| {
        if (!maskAny(Dataflow.slice(df.fwd_gen, b, w))) continue;
        ev_inst.clearRetainingCapacity();
        ev_act.clearRetainingCapacity();
        ev_fwd.clearRetainingCapacity();
        @memcpy(cur_fwd[0..w], Dataflow.slice(df.fwd_in, b, w));

        for (blk.inst_start..blk.inst_end) |i| {
            const s = an.slot_of_inst[i];
            if (s != no_slot and !maskGetBit(an.escaped[0..w], s)) {
                maskClearBit(cur_fwd[0..w], s);
                continue;
            }
            an.instUses(i, act_buf[0..w], bwd_buf[0..w]);
            if (!maskAny(act_buf[0..w])) continue;
            try ev_inst.append(scratch, @intCast(i));
            try ev_act.appendSlice(scratch, act_buf[0..w]);
            try ev_fwd.appendSlice(scratch, cur_fwd[0..w]);
            maskOr(cur_fwd[0..w], act_buf[0..w]);
        }

        @memcpy(cur_bwd[0..w], Dataflow.slice(df.bwd_out, b, w));
        var ev_idx = ev_inst.items.len;
        var i = blk.inst_end;
        while (i > blk.inst_start) {
            i -= 1;
            if (ev_idx != 0 and ev_inst.items[ev_idx - 1] == i) {
                ev_idx -= 1;
                const ea = ev_act.items[ev_idx * w ..][0..w];
                const ef = ev_fwd.items[ev_idx * w ..][0..w];
                for (live_buf[0..w], ea, ef, cur_bwd[0..w], an.escaped[0..w]) |*lv, a, fv, bv, esc| {
                    lv.* = a | (fv & (bv | esc));
                }
                for (ea, 0..) |word, wi| {
                    var bits = word;
                    while (bits != 0) : (bits &= bits - 1) {
                        const x = wi * 64 + @ctz(bits);
                        maskOr(conflicts[x * w ..][0..w], live_buf[0..w]);
                    }
                }
                if (!isPureForward(an.f.insts.items(.op)[i])) {
                    for (cur_bwd[0..w], ea, an.escaped[0..w]) |*bv, a, esc| bv.* |= a & ~esc;
                }
            } else {
                const s = an.slot_of_inst[i];
                if (s != no_slot and !maskGetBit(an.escaped[0..w], s)) maskClearBit(cur_bwd[0..w], s);
            }
        }
        assert(ev_idx == 0);
    }

    // Symmetrize conflict matrix and clear self-loops.
    for (0..m) |x| {
        const row = conflicts[x * w ..][0..w];
        maskClearBit(row, x);
        for (row, 0..) |word, wi| {
            var bits = word;
            while (bits != 0) : (bits &= bits - 1) {
                const y = wi * 64 + @ctz(bits);
                if (y < m) maskSetBit(conflicts[y * w ..][0..w], x);
            }
        }
    }
    return conflicts;
}

const Color = struct {
    conflicts: Mask = @splat(0),
    max_size: u32 = 0,
    max_align: u32 = 0,
    min_inst: ValueId = NONE,
    min_block: BlockId = NONE,
    cdom: BlockId = NONE,
    loop_id: u32 = NONE,
    count: u32 = 0,
};

const Coloring = struct {
    colors: []Color,
    slot_color: []u16,
};

fn colorSlots(
    scratch: Allocator,
    dom: *const ssa.DomInfo,
    loop_ids: []const u32,
    slots: []const SlotInfo,
    conflicts: []const u64,
    w: usize,
) !Coloring {
    const m = slots.len;
    assert(m >= 2);
    const order = try scratch.alloc(u16, m);
    for (order, 0..) |*o, k| o.* = @intCast(k);
    const Ctx = struct { slots: []const SlotInfo };
    mem.sortUnstable(u16, order, Ctx{ .slots = slots }, struct {
        fn less(ctx: Ctx, a: u16, b: u16) bool {
            const sa = ctx.slots[a];
            const sb = ctx.slots[b];
            if (sa.size != sb.size) return sa.size > sb.size;
            if (sa.alignment != sb.alignment) return sa.alignment > sb.alignment;
            return sa.inst < sb.inst;
        }
    }.less);

    var colors: ArrayListUnmanaged(Color) = .empty;
    try colors.ensureTotalCapacity(scratch, m);
    const slot_color = try scratch.alloc(u16, m);

    for (order) |k| {
        const s = slots[k];
        const kw = k / 64;
        const kbit = @as(u64, 1) << @intCast(k % 64);
        var best: ?usize = null;
        var best_aligned = false;
        for (colors.items, 0..) |*c, ci| {
            if ((c.conflicts[kw] & kbit) != 0) continue;
            // Keep merged allocations in the same innermost loop so loop re-execution still clears the slot
            // identically to `ssa/interp.zig` instead of hoisting out of a loop.
            if (c.loop_id != s.loop_id) continue;
            const next_cdom = lowestCommonDom(dom, c.cdom, s.block);
            if (loop_ids[next_cdom] != s.loop_id) continue;
            const fits_align = c.max_align >= s.alignment;
            if (best == null or (fits_align and !best_aligned)) {
                best = ci;
                best_aligned = fits_align;
                if (best_aligned) break;
            }
        }
        if (best) |ci| {
            const c = &colors.items[ci];
            maskOr(c.conflicts[0..w], conflicts[@as(usize, k) * w ..][0..w]);
            c.max_size = @max(c.max_size, s.size);
            c.max_align = @max(c.max_align, s.alignment);
            if (s.inst < c.min_inst) {
                c.min_inst = s.inst;
                c.min_block = s.block;
            }
            c.cdom = lowestCommonDom(dom, c.cdom, s.block);
            c.count += 1;
            slot_color[k] = @intCast(ci);
        } else {
            var c: Color = .{
                .max_size = s.size,
                .max_align = s.alignment,
                .min_inst = s.inst,
                .min_block = s.block,
                .cdom = s.block,
                .loop_id = s.loop_id,
                .count = 1,
            };
            @memcpy(c.conflicts[0..w], conflicts[@as(usize, k) * w ..][0..w]);
            slot_color[k] = @intCast(colors.items.len);
            colors.appendAssumeCapacity(c);
        }
    }
    return .{ .colors = colors.items, .slot_color = slot_color };
}

fn applyColors(
    allocator: Allocator,
    scratch: Allocator,
    f: *Function,
    dom: *const ssa.DomInfo,
    slots: []const SlotInfo,
    coloring: Coloring,
) !bool {
    const colors = coloring.colors;
    if (colors.len == slots.len) return false;
    const n = f.insts.len;
    const nb = f.blocks.items.len;
    assert(f.blocks.items[0].inst_start == 0);
    assert(f.blocks.items[0].inst_end > 1);

    // Check whether each multi-slot color's earliest member already dominates every merged member's block.
    const dominates_all = try scratch.alloc(bool, colors.len);
    @memset(dominates_all, true);
    for (slots, coloring.slot_color) |s, ci| {
        const c = colors[ci];
        if (c.count < 2) continue;
        if (!dom.dominates(c.min_block, s.block)) dominates_all[ci] = false;
    }

    const hoist_per_block = try scratch.alloc(u32, nb);
    @memset(hoist_per_block, 0);
    var hoist_total: u32 = 0;
    for (colors, dominates_all) |c, dom_ok| {
        if (c.count < 2 or dom_ok) continue;
        hoist_per_block[c.cdom] += 1;
        hoist_total += 1;
    }
    if (n + hoist_total >= NONE) return false;

    const remap = try scratch.alloc(ValueId, n);
    if (hoist_total == 0) {
        for (remap, 0..) |*r, i| r.* = @intCast(i);
        const lhss = f.insts.items(.lhs);
        const rhss = f.insts.items(.rhs);
        for (colors, dominates_all) |c, dom_ok| {
            if (c.count < 2) continue;
            assert(dom_ok);
            lhss[c.min_inst] = c.max_size;
            rhss[c.min_inst] = c.max_align;
        }
        for (slots, coloring.slot_color) |s, ci| {
            const c = colors[ci];
            if (c.count < 2 or s.inst == c.min_inst) continue;
            remap[s.inst] = c.min_inst;
            f.insts.set(s.inst, .{ .op = .nop, .ty = .void });
        }
        ssa.remap.values(f, remap);
        return true;
    }

    const hoist_offsets = try scratch.alloc(u32, nb + 1);
    hoist_offsets[0] = 0;
    for (hoist_per_block, 0..) |cnt, b| hoist_offsets[b + 1] = hoist_offsets[b] + cnt;
    const hoist_colors = try scratch.alloc(u32, hoist_total);
    const hoist_cursor = try scratch.dupe(u32, hoist_offsets[0..nb]);
    for (colors, dominates_all, 0..) |c, dom_ok, ci| {
        if (c.count < 2 or dom_ok) continue;
        hoist_colors[hoist_cursor[c.cdom]] = @intCast(ci);
        hoist_cursor[c.cdom] += 1;
    }

    const hoisted_new_id = try scratch.alloc(ValueId, colors.len);
    @memset(hoisted_new_id, NONE);

    var new_insts: std.MultiArrayList(ssa.Inst) = .{};
    errdefer new_insts.deinit(allocator);
    try new_insts.ensureTotalCapacity(allocator, n + hoist_total);
    const ops = f.insts.items(.op);

    for (f.blocks.items, 0..) |*blk, b| {
        const old_start = blk.inst_start;
        const old_end = blk.inst_end;
        const new_start: u32 = @intCast(new_insts.len);
        const h_start = hoist_offsets[b];
        const h_end = hoist_offsets[b + 1];
        if (h_start == h_end) {
            for (old_start..old_end) |i| {
                remap[i] = @intCast(new_insts.len);
                new_insts.appendAssumeCapacity(f.insts.get(i));
            }
        } else {
            var pos = old_start + 1;
            while (pos < old_end - 1 and
                (ops[pos] == .phi or ops[pos] == .caught or (b == 0 and ops[pos] == .param))) : (pos += 1)
            {}
            assert(pos < old_end);
            for (old_start..pos) |i| {
                remap[i] = @intCast(new_insts.len);
                new_insts.appendAssumeCapacity(f.insts.get(i));
            }
            for (hoist_colors[h_start..h_end]) |ci| {
                const c = colors[ci];
                hoisted_new_id[ci] = @intCast(new_insts.len);
                new_insts.appendAssumeCapacity(.{
                    .op = .stack_alloc,
                    .ty = .ptr,
                    .lhs = c.max_size,
                    .rhs = c.max_align,
                    .aux = NONE,
                });
            }
            for (pos..old_end) |i| {
                remap[i] = @intCast(new_insts.len);
                new_insts.appendAssumeCapacity(f.insts.get(i));
            }
        }
        blk.inst_start = new_start;
        blk.inst_end = @intCast(new_insts.len);
    }
    assert(new_insts.len == n + hoist_total);

    const rep_new = try scratch.alloc(ValueId, colors.len);
    const new_lhss = new_insts.items(.lhs);
    const new_rhss = new_insts.items(.rhs);
    for (colors, dominates_all, hoisted_new_id, 0..) |c, dom_ok, hid, ci| {
        if (c.count < 2) continue;
        const target = if (dom_ok) remap[c.min_inst] else hid;
        rep_new[ci] = target;
        if (dom_ok) {
            new_lhss[target] = c.max_size;
            new_rhss[target] = c.max_align;
        }
    }
    for (slots, coloring.slot_color) |s, ci| {
        const c = colors[ci];
        if (c.count < 2) continue;
        const old_shifted = remap[s.inst];
        if (hoisted_new_id[ci] != NONE or s.inst != c.min_inst) {
            remap[s.inst] = rep_new[ci];
            new_insts.set(old_shifted, .{ .op = .nop, .ty = .void });
        }
    }

    f.insts.deinit(allocator);
    f.insts = new_insts;
    ssa.remap.values(f, remap);
    return true;
}

/// Colors non-overlapping `stack_alloc` slots in a single function.
pub fn runFunc(
    allocator: Allocator,
    f: *Function,
    module: ?*const Module,
    callees: ssa.CalleeFacts,
    scratch: Allocator,
) !bool {
    if (!hasCandidates(f)) return false;
    const dom = try ssa.computeDominators(scratch, f);
    const in_cycle = try cycleBlocks(scratch, f, &dom);
    const loop_ids = try loopIds(scratch, f, &dom, &in_cycle);
    const slots = try collectSlots(scratch, f, &dom, loop_ids);
    if (slots.len < 2) return false;

    const n = f.insts.len;
    const w = (slots.len + 63) / 64;
    assert(w >= 1 and w <= max_words);
    const slot_of_inst = try scratch.alloc(u16, n);
    @memset(slot_of_inst, no_slot);
    const from = try scratch.alloc(u64, n * w);
    @memset(from, 0);
    for (slots, 0..) |s, k| {
        slot_of_inst[s.inst] = @intCast(k);
        maskSetBit(from[@as(usize, s.inst) * w ..][0..w], k);
    }

    var an: Analysis = .{
        .f = f,
        .module = module,
        .callees = callees,
        .slots = slots,
        .slot_of_inst = slot_of_inst,
        .words = w,
        .from = from,
    };
    if (!an.spread()) return false;
    an.computeEscapes();

    const df = try Dataflow.init(scratch, &an) orelse return false;
    const conflicts = try buildConflicts(scratch, &an, &df);
    const coloring = try colorSlots(scratch, &dom, loop_ids, slots, conflicts, w);
    return applyColors(allocator, scratch, f, &dom, slots, coloring);
}

/// Runs stack-slot coloring across all candidate functions in `module`.
pub fn runModule(
    allocator: Allocator,
    module: *Module,
    callees: ssa.CalleeFacts,
    borrowed: bool,
    team: ?*ssa.jobs.Team,
) !u32 {
    return runModuleRestricted(allocator, module, callees, borrowed, null, team);
}

/// Runs stack-slot coloring across candidate functions marked in `restrict` (or all when null).
pub fn runModuleRestricted(
    allocator: Allocator,
    module: *Module,
    callees: ssa.CalleeFacts,
    borrowed: bool,
    restrict: ?[]const bool,
    team: ?*ssa.jobs.Team,
) !u32 {
    if (!@import("../passes.zig").runs(.stack_coloring)) return 0;
    const n_fns = module.functions.items.len;
    if (n_fns == 0) return 0;

    var arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const order = try a.alloc(usize, n_fns);
    var count: usize = 0;
    for (module.functions.items, 0..) |*f, id| {
        if (restrict) |r| if (id >= r.len or !r[id]) continue;
        if (hasCandidates(f)) {
            order[count] = id;
            count += 1;
        }
    }
    if (count == 0) return 0;

    const workers = if (count < ssa.jobs.team_min) null else team;
    const lane_count = ssa.jobs.lanes(workers);
    const changed = try a.alloc(u32, lane_count);
    @memset(changed, 0);

    const Batch = struct {
        module: *Module,
        callees: ssa.CalleeFacts,
        borrowed: bool,
        output: ssa.jobs.Output,
        changed: []u32,
        failed: ssa.jobs.First(anyerror),

        fn work(self: *@This(), id: usize, lane: usize, core: *ssa.jobs.Scratch) void {
            if (self.failed.skips(id)) return;
            self.one(id, lane, core.allocator()) catch |err| self.failed.put(lane, id, err);
        }

        fn one(self: *@This(), id: usize, lane: usize, scratch: Allocator) !void {
            const out_a = self.output.lane(lane);
            const f = &self.module.functions.items[id];
            if (self.borrowed) {
                var copy = try f.clone(scratch);
                if (!try runFunc(scratch, &copy, self.module, self.callees, scratch)) return;
                f.* = try copy.clone(out_a);
            } else if (!try runFunc(out_a, f, self.module, self.callees, scratch)) return;

            if (Trace.at(self.module.traces, id)) |t| try t.record(f, "stack_coloring");
            self.changed[lane] += 1;
        }
    };

    var batch: Batch = .{
        .module = module,
        .callees = callees,
        .borrowed = borrowed,
        .output = .{ .child = allocator },
        .changed = changed,
        .failed = try .init(a, workers),
    };
    try ssa.jobs.each(workers, module, order[0..count], &batch, Batch.work);
    try batch.failed.check();

    var total: u32 = 0;
    for (changed) |c| total += c;
    return total;
}

fn countSlots(f: *const Function) usize {
    var n: usize = 0;
    for (f.insts.items(.op)) |op| {
        if (op == .stack_alloc) n += 1;
    }
    return n;
}

test "stack_coloring coalesces sequential non-overlapping slots and preserves max size and align" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var b = try ssa.SsaBuilder.init(a, "seq", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const s1 = try b.stackAlloc(4096, 8);
    const s2 = try b.stackAlloc(2048, 16);
    const s3 = try b.stackAlloc(1024, 4);
    try b.store64(s1, x, 0);
    const v1 = try b.load64(s1, 0);
    try b.store64(s2, v1, 0);
    const v2 = try b.load64(s2, 0);
    try b.store64(s3, v2, 0);
    const v3 = try b.load64(s3, 0);
    try b.ret(v3);
    var f = try b.finish();
    defer f.deinit(a);
    try testing.expectEqual(3, countSlots(&f));
    try testing.expect(try runFunc(a, &f, null, &.{}, arena.allocator()));
    try ssa.validateFunc(a, &f, null);
    try testing.expectEqual(1, countSlots(&f));
    const idx = mem.findScalar(Op, f.insts.items(.op), .stack_alloc).?;
    try testing.expectEqual(4096, f.insts.items(.lhs)[idx]);
    try testing.expectEqual(16, f.insts.items(.rhs)[idx]);
}

test "stack_coloring coalesces sequential slots passed to lent calls and keeps capturing calls disjoint" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    for ([_]bool{ true, false }) |is_lent| {
        var b = try ssa.SsaBuilder.init(a, "call_seq", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const s1 = try b.stackAlloc(4096, 8);
        const s2 = try b.stackAlloc(4096, 8);
        try b.store64(s1, x, 0);
        const r1 = try b.call(0, .u64, &.{s1});
        try b.store64(s2, r1, 0);
        const r2 = try b.call(0, .u64, &.{s2});
        try b.ret(r2);
        var f = try b.finish();
        defer f.deinit(a);
        const facts = [_]ssa.Attributes{.{ .lent = if (is_lent) 1 else 0 }};
        const changed = try runFunc(a, &f, null, &facts, arena.allocator());
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(is_lent, changed);
        try testing.expectEqual(if (is_lent) @as(usize, 1) else 2, countSlots(&f));
    }
}

test "stack_coloring never coalesces overlapping or memory-escaped or pointer-compared slots" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Interleaved live ranges.
    {
        var b = try ssa.SsaBuilder.init(a, "overlap", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const s1 = try b.stackAlloc(4096, 8);
        const s2 = try b.stackAlloc(4096, 8);
        try b.store64(s1, x, 0);
        try b.store64(s2, x, 0);
        const v1 = try b.load64(s1, 0);
        const v2 = try b.load64(s2, 0);
        try b.ret(try b.add(v1, v2));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try runFunc(a, &f, null, &.{}, arena.allocator()));
        try testing.expectEqual(2, countSlots(&f));
    }

    // 2. Slot address stored into memory escapes and cannot share with a later slot.
    {
        var b = try ssa.SsaBuilder.init(a, "escaped_store", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const out = try b.param(0);
        const x = try b.param(1);
        const s1 = try b.stackAlloc(4096, 8);
        const s2 = try b.stackAlloc(4096, 8);
        try b.store64(s1, x, 0);
        try b.store64(out, s1, 0);
        try b.store64(s2, x, 0);
        const v = try b.load64(s2, 0);
        try b.ret(v);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try runFunc(a, &f, null, &.{}, arena.allocator()));
        try testing.expectEqual(2, countSlots(&f));
    }

    // 3. Derived pointer address compared later extends s1 live range across s2.
    {
        var b = try ssa.SsaBuilder.init(a, "addr_cmp", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const s1 = try b.stackAlloc(4096, 8);
        const s2 = try b.stackAlloc(4096, 8);
        try b.store64(s1, x, 0);
        const p1 = try b.reinterpret(s1, .u64);
        try b.store64(s2, x, 0);
        const p2 = try b.reinterpret(s2, .u64);
        const eq = try b.cmp(.cmp_eq, p1, p2);
        try b.ret(try b.select(.u64, eq, try b.constU64(1), try b.constU64(0)));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try runFunc(a, &f, null, &.{}, arena.allocator()));
        try testing.expectEqual(2, countSlots(&f));
    }
}

test "stack_coloring coalesces mutually exclusive branches even when escaped, but rejects inside loops" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Acyclic mutually exclusive branches with opaque capturing calls: safe to coalesce!
    {
        var b = try ssa.SsaBuilder.init(a, "match_escaped", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const tag = try b.param(0);
        const s1 = try b.stackAlloc(4096, 8);
        const s2 = try b.stackAlloc(4096, 16);
        try b.branch(tag, left, right);
        b.switchToBlock(left);
        const r1 = try b.call(0, .u64, &.{s1});
        try b.writeVar(0, left, r1);
        try b.jump(join);
        b.switchToBlock(right);
        const r2 = try b.call(0, .u64, &.{s2});
        try b.writeVar(0, right, r2);
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.readVar(0, join));
        for (0..4) |bi| try b.sealBlock(@intCast(bi));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(try runFunc(a, &f, null, &.{}, arena.allocator()));
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(1, countSlots(&f));
    }

    // 2. Entry-block slots used in different arms inside a loop may persist across iterations: MUST NOT coalesce!
    {
        var b = try ssa.SsaBuilder.init(a, "loop_match", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const latch = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const s1 = try b.stackAlloc(4096, 8);
        const s2 = try b.stackAlloc(4096, 8);
        try b.writeVar(0, entry, n);
        try b.jump(loop);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        try b.branch(try b.bitAnd(i, try b.constU64(1)), left, right);
        b.switchToBlock(left);
        try b.store64(s1, i, 0);
        const v1 = try b.load64(s1, 0);
        try b.writeVar(1, left, v1);
        try b.jump(latch);
        b.switchToBlock(right);
        try b.store64(s2, i, 0);
        const v2 = try b.load64(s2, 0);
        try b.writeVar(1, right, v2);
        try b.jump(latch);
        b.switchToBlock(latch);
        const next_i = try b.sub(i, try b.constU64(1));
        try b.writeVar(0, latch, next_i);
        try b.branch(next_i, loop, exit);
        b.switchToBlock(exit);
        try b.ret(try b.readVar(1, exit));
        for (0..6) |bi| try b.sealBlock(@intCast(bi));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try runFunc(a, &f, null, &.{}, arena.allocator()));
        try testing.expectEqual(2, countSlots(&f));
    }

    // 3. Loop-local slots defined in the same loop block coalesce IN PLACE (keeping loop re-execution semantics).
    {
        var b = try ssa.SsaBuilder.init(a, "loop_inlined", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        try b.writeVar(0, entry, n);
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(loop);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const acc = try b.readVar(1, loop);
        const s1 = try b.stackAlloc(4096, 8);
        try b.store64(s1, i, 0);
        const v1 = try b.load64(s1, 0);
        const s2 = try b.stackAlloc(4096, 16);
        try b.store64(s2, v1, 0);
        const v2 = try b.load64(s2, 0);
        const next_acc = try b.add(acc, v2);
        const next_i = try b.sub(i, try b.constU64(1));
        try b.writeVar(0, loop, next_i);
        try b.writeVar(1, loop, next_acc);
        try b.branch(next_i, loop, exit);
        b.switchToBlock(exit);
        try b.ret(next_acc);
        for (0..3) |bi| try b.sealBlock(@intCast(bi));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(try runFunc(a, &f, null, &.{}, arena.allocator()));
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(1, countSlots(&f));
        const idx = mem.findScalar(Op, f.insts.items(.op), .stack_alloc).?;
        const loop_blk = f.blocks.items[loop];
        try testing.expect(idx >= loop_blk.inst_start and idx < loop_blk.inst_end);
        try testing.expectEqual(16, f.insts.items(.rhs)[idx]);
    }
}

test "stack_coloring treats SFI ops as escaping and ignores non-pointer stack_allocs" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. SFI load/store treats lhs as a sandbox offset and rhs as stored value: both must escape.
    {
        var b = try ssa.SsaBuilder.init(a, "sfi_escape", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const s1 = try b.stackAlloc(4096, 8);
        const s2 = try b.stackAlloc(4096, 8);
        try b.sfiStore64(x, s1);
        try b.store64(s2, x, 0);
        try b.ret(try b.load64(s2, 0));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try runFunc(a, &f, null, &.{}, arena.allocator()));
        try testing.expectEqual(2, countSlots(&f));
    }

    // 2. SFI offset operand derived from s1 must not coalesce with s2.
    {
        var b = try ssa.SsaBuilder.init(a, "sfi_offset", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const s1 = try b.stackAlloc(4096, 8);
        const s2 = try b.stackAlloc(4096, 8);
        const v1 = try b.sfiLoad64(s1);
        const v2 = try b.sfiLoad64(s2);
        try b.ret(try b.add(try b.add(v1, v2), x));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try runFunc(a, &f, null, &.{}, arena.allocator()));
        try testing.expectEqual(2, countSlots(&f));
    }

    // 3. Non-pointer stack_alloc (malformed/hand-built) is skipped safely.
    {
        var b = try ssa.SsaBuilder.init(a, "non_ptr", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const s1 = try b.stackAlloc(4096, 8);
        const s2 = try b.stackAlloc(4096, 8);
        try b.store64(s1, x, 0);
        const v1 = try b.load64(s1, 0);
        try b.store64(s2, v1, 0);
        try b.ret(try b.load64(s2, 0));
        var f = try b.finish();
        defer f.deinit(a);
        const first = mem.findScalar(Op, f.insts.items(.op), .stack_alloc).?;
        f.insts.items(.ty)[first] = .u64;
        try testing.expect(!try runFunc(a, &f, null, &.{}, arena.allocator()));
        try testing.expectEqual(2, countSlots(&f));
    }
}

test "stack_coloring hoists merged non-entry-block slots to block 0 and preserves dominance" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var b = try ssa.SsaBuilder.init(a, "hoist_arms", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const tag = try b.param(0);
    try b.branch(tag, left, right);
    b.switchToBlock(left);
    const s1 = try b.stackAlloc(4096, 8);
    try b.store64(s1, tag, 0);
    try b.writeVar(0, left, try b.load64(s1, 0));
    try b.jump(join);
    b.switchToBlock(right);
    const s2 = try b.stackAlloc(8192, 16);
    try b.store64(s2, tag, 0);
    try b.writeVar(0, right, try b.load64(s2, 0));
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    for (0..4) |bi| try b.sealBlock(@intCast(bi));
    var f = try b.finish();
    defer f.deinit(a);
    try testing.expect(try runFunc(a, &f, null, &.{}, arena.allocator()));
    try ssa.validateFunc(a, &f, null);
    try testing.expectEqual(1, countSlots(&f));
    const idx = mem.findScalar(Op, f.insts.items(.op), .stack_alloc).?;
    try testing.expect(idx < f.blocks.items[0].inst_end);
    try testing.expectEqual(8192, f.insts.items(.lhs)[idx]);
    try testing.expectEqual(16, f.insts.items(.rhs)[idx]);
}

test "stack_coloring hoists loop-arm slots to the loop header cdom while keeping loop re-execution semantics" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var b = try ssa.SsaBuilder.init(a, "loop_arms", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const arm1 = try b.createBlock();
    const arm2 = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(loop);
    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const acc = try b.readVar(1, loop);
    try b.branch(try b.bitAnd(i, try b.constU64(1)), arm1, arm2);
    b.switchToBlock(arm1);
    const s1 = try b.stackAlloc(4096, 8);
    try b.store64(s1, i, 0);
    try b.writeVar(2, arm1, try b.load64(s1, 0));
    try b.jump(latch);
    b.switchToBlock(arm2);
    const s2 = try b.stackAlloc(4096, 16);
    try b.store64(s2, i, 0);
    try b.writeVar(2, arm2, try b.load64(s2, 0));
    try b.jump(latch);
    b.switchToBlock(latch);
    const v = try b.readVar(2, latch);
    const next_acc = try b.add(acc, v);
    const next_i = try b.sub(i, try b.constU64(1));
    try b.writeVar(0, latch, next_i);
    try b.writeVar(1, latch, next_acc);
    try b.branch(next_i, loop, exit);
    b.switchToBlock(exit);
    try b.ret(next_acc);
    for (0..6) |bi| try b.sealBlock(@intCast(bi));
    var f = try b.finish();
    defer f.deinit(a);
    try testing.expect(try runFunc(a, &f, null, &.{}, arena.allocator()));
    try ssa.validateFunc(a, &f, null);
    try testing.expectEqual(1, countSlots(&f));
    const idx = mem.findScalar(Op, f.insts.items(.op), .stack_alloc).?;
    const loop_blk = f.blocks.items[loop];
    try testing.expect(idx >= loop_blk.inst_start and idx < loop_blk.inst_end);
    try testing.expectEqual(16, f.insts.items(.rhs)[idx]);
}

test "stack_coloring inserts hoisted slots after caught in landing pad blocks" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var b = try ssa.SsaBuilder.init(a, "pad_hoist", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const normal = try b.createBlock();
    const pad = try b.createBlock();
    const arm1 = try b.createBlock();
    const arm2 = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const call_res = try b.call(0, .u64, &.{x});
    try b.unwind(normal, pad);
    b.switchToBlock(normal);
    try b.ret(call_res);
    b.switchToBlock(pad);
    _ = try b.caught(.cleanup);
    try b.branch(x, arm1, arm2);
    b.switchToBlock(arm1);
    const s1 = try b.stackAlloc(4096, 8);
    try b.store64(s1, x, 0);
    try b.writeVar(0, arm1, try b.load64(s1, 0));
    try b.jump(done);
    b.switchToBlock(arm2);
    const s2 = try b.stackAlloc(4096, 16);
    try b.store64(s2, x, 0);
    try b.writeVar(0, arm2, try b.load64(s2, 0));
    try b.jump(done);
    b.switchToBlock(done);
    try b.ret(try b.readVar(0, done));
    for (0..6) |bi| try b.sealBlock(@intCast(bi));
    var f = try b.finish();
    defer f.deinit(a);
    try testing.expect(try runFunc(a, &f, null, &.{}, arena.allocator()));
    try ssa.validateFunc(a, &f, null);
    try testing.expectEqual(1, countSlots(&f));
    const pad_blk = f.blocks.items[pad];
    try testing.expectEqual(Op.caught, f.insts.items(.op)[pad_blk.inst_start + 1]);
    try testing.expectEqual(Op.stack_alloc, f.insts.items(.op)[pad_blk.inst_start + 2]);
}
