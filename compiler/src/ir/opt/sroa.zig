//! Byte-precise forwarding for disjoint memory on little-endian targets.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bits = @import("../../fast/bitset.zig").Bitset;
const Memory = @import("memory_ssa.zig");
const Allocator = std.mem.Allocator;
const Inst = ssa.Inst;
const Function = ssa.Function;
const NONE = ssa.NONE;
const Id = ssa.ValueId;

pub fn runSroa(a: Allocator, f: *Function) !bool {
    return runSroaWithScratch(a, f, a);
}

// Exclusivity separates arguments but doesn't identify derived addresses.
// Require a single SSA base per argument, direct writes and no opaque effects.
fn seedArguments(f: *Function, tracked: Bits) void {
    if (f.param_noalias_mask == 0) return;
    const ops = f.insts.items(.op);
    const aux = f.insts.items(.aux);
    const lhs = f.insts.items(.lhs);
    var bases: [ssa.MAX_PARAMS]Id = @splat(NONE);
    var written: u32 = 0;
    for (ops, 0..) |op, i| {
        if (op == .param) {
            const p = aux[i];
            if (p >= bases.len or bases[p] != NONE) return;
            bases[p] = @intCast(i);
        } else if (op.isStore()) {
            const ptr = lhs[i];
            if (ops[ptr] == .stack_alloc and @as(u64, aux[i]) + op.accessWidth() <= lhs[ptr]) continue;
            if (ops[ptr] != .param or aux[ptr] >= bases.len) return;
            written |= @as(u32, 1) << @intCast(aux[ptr]);
        } else if (op.isSideEffecting() and op != .block and op != .jump and op != .branch and op != .ret and op != .trap) {
            // Includes volatile accesses (lowered as atomics), calls and unwind.
            return;
        }
    }
    var mask = written & f.param_noalias_mask;
    while (mask != 0) : (mask &= mask - 1) {
        const base = bases[@ctz(mask)];
        if (base != NONE) tracked.set(base);
    }
}

fn directSlots(a: Allocator, f: *Function) !Bits {
    var tracked = try Bits.init(a, f.insts.len);
    errdefer tracked.deinit(a);
    seedArguments(f, tracked);
    @import("store_forward.zig").EscapeScan.direct(f, tracked);
    const lhs = f.insts.items(.lhs);
    const ops = f.insts.items(.op);
    for (ops, 0..) |op, i| {
        const width = accessWidth(op);
        if (width == 0 or !tracked.get(lhs[i])) continue;
        const off = if (isStore(op)) f.insts.items(.aux)[i] else f.insts.items(.rhs)[i];
        const limit = if (ops[lhs[i]] == .stack_alloc) lhs[lhs[i]] else std.math.maxInt(u32);
        if (@as(u64, off) + width > limit) tracked.clear(lhs[i]);
    }
    return tracked;
}

const accessWidth = ssa.Op.accessWidth;
const isStore = ssa.Op.isStore;

fn smallConst(f: *Function, id: Id) bool {
    return f.insts.items(.op)[id] == .const_u64 and f.constValueAt(id) <= 255;
}

pub fn byteFacts(a: Allocator, f: *Function) !Bits {
    const bytes = try Bits.init(a, f.insts.len);
    for (f.insts.items(.op), 0..) |op, i| {
        const inst = f.insts.get(i);
        if (switch (op) {
            .load8 => true,
            .const_u64 => inst.constVal() <= 255,
            .bit_and => smallConst(f, inst.lhs) or smallConst(f, inst.rhs),
            .select => bytes.get(inst.rhs) and bytes.get(inst.aux),
            else => false,
        }) bytes.set(i);
    }
    return bytes;
}

const Plan = @import("rewrite.zig");
const halves = @import("halves.zig");
const runs = @import("../passes.zig").runs;

pub fn runSroaWithScratch(a: Allocator, f: *Function, scratch: Allocator) !bool {
    return runTracked(a, f, scratch, null);
}

const Trace = @import("../explain.zig").Trace;
pub fn runTracked(a: Allocator, f: *Function, scratch: Allocator, trace: ?*Trace) !bool {
    const settled = runs(.aligned_slots) and try @import("aligned_slots.zig").run(f, scratch);
    var forwarded = try forwardSlots(a, f, scratch, trace) or settled;
    if (runs(.slot_words) and try wordsOf(a, f, scratch)) {
        // A word that was a load is a phi now, and what stood in the way of another slot is gone.
        _ = try forwardSlots(a, f, scratch, null);
        forwarded = true;
    }
    forwarded = runs(.halves) and try halves.join(a, f, scratch) or forwarded;
    if (trace) |t| try t.record(f, "sroa");
    return try runSwarPacks(a, f, scratch) or forwarded;
}

fn wordsOf(a: Allocator, f: *Function, scratch: Allocator) !bool {
    if (std.mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc) == null) return false;
    var tracked = try directSlots(scratch, f);
    defer tracked.deinit(scratch);
    return @import("slot_words.zig").run(a, f, tracked, scratch);
}

/// Narrows loads from tracked local stack slots whose sole use is a low-bit mask
/// (`load64(slot, off) & 0xff -> load8(slot, off)`), enabling per-field mem2reg
/// when adjacent bytes hold distinct enum fields or unwritten padding.
fn narrowMaskedLoads(f: *Function, tracked: Bits, scratch: Allocator) !bool {
    const n = f.insts.len;
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);

    var any_wide = false;
    for (ops, lhss) |op, ptr| {
        if ((op == .load64 or op == .load32 or op == .load16) and ptr < n and tracked.get(ptr) and ops[ptr] == .stack_alloc) {
            any_wide = true;
            break;
        }
    }
    if (!any_wide) return false;

    const uses = try scratch.alloc(u32, n);
    defer scratch.free(uses);
    @memset(uses, 0);
    for (0..n) |i| {
        var inputs = f.operands(i);
        while (inputs.next()) |u| {
            if (u.value < n) uses[u.value] +|= 1;
        }
    }

    var changed = false;
    for (0..n) |i| {
        if (ops[i] != .bit_and or tys[i] != .u64) continue;
        const l = lhss[i];
        const r = rhss[i];
        if (l >= n or r >= n or ops[r] != .const_u64 or uses[l] != 1) continue;
        const lop = ops[l];
        const w = accessWidth(lop);
        if (w <= 1 or isStore(lop)) continue;
        const ptr = lhss[l];
        if (ptr >= n or !tracked.get(ptr) or ops[ptr] != .stack_alloc) continue;
        const mask = f.constValueAt(r);
        const new_op: ssa.Op = if (mask <= 0xff)
            .load8
        else if (mask <= 0xffff and w > 2)
            .load16
        else if (mask <= 0xffffffff and w > 4)
            .load32
        else
            continue;
        ops[l] = new_op;
        changed = true;
    }
    return changed;
}

pub fn forwardSlots(a: Allocator, f: *Function, scratch: Allocator, trace: ?*Trace) !bool {
    if (f.param_noalias_mask == 0 and std.mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc) == null) return false;
    var tracked = try directSlots(scratch, f);
    defer tracked.deinit(scratch);
    const widened = runs(.halves) and try halves.widen(a, f, tracked, scratch);
    if (widened) {
        const fresh = try directSlots(scratch, f);
        tracked.deinit(scratch);
        tracked = fresh;
    }
    const narrowed = try narrowMaskedLoads(f, tracked, scratch) or widened;
    const promoted = try @import("mem2reg.zig").run(a, f, tracked, scratch) or narrowed;
    if (trace) |t| try t.record(f, "mem2reg");
    if (promoted) {
        const fresh = try directSlots(scratch, f);
        tracked.deinit(scratch);
        tracked = fresh;
    }
    const ops = f.insts.items(.op);
    for (ops, f.insts.items(.lhs)) |op, ptr| {
        if (op.accessWidth() != 0 and !op.isStore() and tracked.get(ptr)) break;
    } else return Memory.sweep(f, tracked, null) or promoted;
    var memory = try Memory.init(scratch, f, tracked);
    defer memory.deinit();
    var bytes = try byteFacts(scratch, f);
    defer bytes.deinit(scratch);
    const src = try scratch.alloc(ByteSource, ops.len);
    defer scratch.free(src);
    @memset(src, .{});
    var plan: Plan = .{ .a = scratch, .base = ops.len };
    defer plan.deinit();

    for (f.blocks.items, 0..) |blk, b| {
        const block: Id = @intCast(b);
        var i = blk.inst_start;
        while (i < blk.inst_end) : (i += 1) {
            const width = accessWidth(ops[i]);
            if (width == 0 or !tracked.get(f.insts.items(.lhs)[i])) continue;
            const inst = f.insts.get(i);
            if (isStore(inst.op)) {
                try memory.record(i, block, false);
                continue;
            }
            const writers = memory.read(inst, block);
            if (!try forwardLoad(f, &plan, src, bytes, i, writers)) {
                plan.giveUp();
                memory.retain(writers);
                continue;
            }
            try plan.stage(i, .replace);
        }
    }
    if (plan.edits.items.len == 0) return memory.discard() or promoted;
    const prepared = try plan.prepare(a, f);
    defer prepared.deinit();
    _ = memory.discard();
    _ = prepared.apply();
    return true;
}

/// The eight bytes at `offset`, as their writers left them, or null when they are not one word of a value.
fn writtenWord(f: *const Function, plan: *Plan, offset: u32, latest: []const Id) !?Id {
    const w = latest[0];
    if (!std.mem.allEqual(Id, latest[0..8], w) or w == NONE) return null;
    if (w == Memory.UNWRITTEN) return try plan.emit(Inst.makeConst(.u64, 0));
    const store = f.insts.get(w);
    switch (store.op) {
        .store64 => return if (store.aux == offset and f.insts.items(.ty)[store.rhs] == .u64) store.rhs else null,
        .store128 => {
            if ((offset - store.aux) & 7 != 0) return null;
            return try halves.unary(plan, if (offset == store.aux) .vword0 else .vword1, store.rhs);
        },
        else => return null,
    }
}

fn forwardVector(f: *Function, plan: *Plan, i: Id, latest: [16]Id) !bool {
    const inst = f.insts.get(i);
    const w = latest[0];
    if (w != NONE and w != Memory.UNWRITTEN and f.insts.items(.op)[w] == .store128 and
        std.mem.allEqual(Id, &latest, w))
    {
        _ = try plan.emit(.{ .op = .copy, .ty = inst.ty, .lhs = f.insts.items(.rhs)[w] });
        return true;
    }
    const low = try writtenWord(f, plan, inst.rhs, latest[0..8]) orelse return false;
    const high = try writtenWord(f, plan, inst.rhs + 8, latest[8..16]) orelse return false;
    _ = try halves.binary(plan, .vwords, low, high);
    return true;
}

fn forwardLoad(f: *Function, plan: *Plan, src: []ByteSource, bytes: Bits, i: Id, all: [16]Id) !bool {
    if (f.insts.items(.op)[i] == .load128) return forwardVector(f, plan, i, all);
    const latest: [8]Id = all[0..8].*;
    const ops = f.insts.items(.op);
    const inst = f.insts.get(i);
    const width = accessWidth(inst.op);
    const off = inst.rhs;
    if (inst.ty != .u64) return false;
    const single = latest[0];
    if (single != NONE and single != Memory.UNWRITTEN and ops[single] == .store128 and std.mem.allEqual(Id, latest[0..width], single)) {
        const within = off - f.insts.items(.aux)[single];
        if (within / 8 != (within + width - 1) / 8) return false;
        const half = try halves.unary(plan, if (within < 8) .vword0 else .vword1, f.insts.items(.rhs)[single]);
        const shifted = if (within & 7 == 0) half else try plan.immediate(.lsr, half, (within & 7) * 8);
        if (width != 8) _ = try plan.immediate(.bit_and, shifted, (@as(u64, 1) << @intCast(8 * width)) - 1);
        return true;
    }
    var any_written = false;
    for (latest[0..width]) |writer| {
        if (writer == Memory.UNWRITTEN) continue;
        if (writer == NONE or f.insts.items(.ty)[f.insts.items(.rhs)[writer]] != .u64) return false;
        any_written = true;
    }
    if (!any_written) {
        _ = try plan.emit(Inst.makeConst(.u64, 0));
        return true;
    }
    if (width == 8 and allBytes(ops, latest)) {
        var vals: [8]Id = undefined;
        for (&vals, latest) |*val, writer| val.* = f.insts.items(.rhs)[writer];
        if (!try tryPackByteEq64(f, src, vals, plan) and !try tryPackShrn4(f, src, vals, plan)) {
            var packed_value: Id = NONE;
            for (vals, 0..) |val, lane| {
                var part = val;
                if (!bytes.get(part) and lane != 7) part = try plan.immediate(.bit_and, part, 255);
                if (lane != 0) part = try plan.immediate(.shl, part, lane * 8);
                packed_value = if (lane == 0) part else try plan.binary(.bit_or, packed_value, part);
            }
        }
    } else if (std.mem.allEqual(Id, latest[0..width], latest[0])) {
        const store = f.insts.get(latest[0]);
        const shift = (off - store.aux) * 8;
        if (width == 1 and store.op == .store64) {
            src[i] = .{ .word = store.rhs, .lane = @intCast(off - store.aux) };
        }
        const value = if (shift == 0) store.rhs else try plan.immediate(.lsr, store.rhs, shift);
        // A narrow store truncates even when its value is a full register.
        if (width == 8 or (shift == 0 and bytes.get(value))) {
            _ = try plan.emit(.{ .op = .copy, .ty = inst.ty, .lhs = value });
        } else {
            _ = try plan.immediate(.bit_and, value, if (width == 1) 255 else if (width == 2) 65535 else 0xffffffff);
        }
    } else {
        // General multi-run byte-precise packer: stitch contiguous runs of narrow stores
        // (and 0-filled unwritten padding runs on local stack_allocs) into one register value.
        var packed_val: Id = NONE;
        var lane: usize = 0;
        while (lane < width) {
            const w = latest[lane];
            if (w == Memory.UNWRITTEN) {
                lane += 1;
                continue;
            }
            var end = lane + 1;
            while (end < width and latest[end] == w) : (end += 1) {}
            const store = f.insts.get(w);
            const span = end - lane;
            const src_off = (off + @as(u32, @intCast(lane))) - store.aux;
            var part = if (src_off == 0) store.rhs else try plan.immediate(.lsr, store.rhs, src_off * 8);
            const need_mask = span < 8 and !(end == 8) and !(span == 1 and part < bytes.bit_len and bytes.get(part));
            if (need_mask) {
                const mask: u64 = (@as(u64, 1) << @intCast(span * 8)) - 1;
                part = try plan.immediate(.bit_and, part, mask);
            }
            if (lane != 0) part = try plan.immediate(.shl, part, @intCast(lane * 8));
            packed_val = if (packed_val == NONE) part else try plan.binary(.bit_or, packed_val, part);
            lane = end;
        }
        if (packed_val == NONE) return false;
        if (packed_val < f.insts.len) {
            _ = try plan.emit(.{ .op = .copy, .ty = inst.ty, .lhs = packed_val });
        }
    }
    return true;
}

fn allBytes(ops: []const ssa.Op, writers: [8]Id) bool {
    for (writers) |w| if (w == NONE or w == Memory.UNWRITTEN or ops[w] != .store8) return false;
    return true;
}

const ByteSource = struct { word: Id = NONE, lane: u8 = 0 };

fn uncopy(f: *Function, value: Id) Id {
    var v = value;
    for (0..16) |_| {
        const i = f.insts.get(v);
        if (i.op != .copy) break;
        v = i.lhs;
    }
    return v;
}

fn isConst(f: *Function, v: Id, n: u64) bool {
    const i = f.insts.get(uncopy(f, v));
    return i.op == .const_u64 and i.constVal() == n;
}

fn unmaskByte(f: *Function, val: Id) ?Id {
    const mask = f.insts.get(uncopy(f, val));
    if (mask.op != .bit_and) return null;
    if (isConst(f, mask.rhs, 255)) return uncopy(f, mask.lhs);
    if (isConst(f, mask.lhs, 255)) return uncopy(f, mask.rhs);
    return null;
}

fn packLanes(f: *Function, root: Id) ?[8]Id {
    var vals: [8]Id = undefined;
    var prev = root;
    var k: usize = 7;
    while (k != 0) : (k -= 1) {
        const pair = f.insts.get(prev);
        if (pair.op != .bit_or or pair.ty != .u64) return null;
        for ([_]Id{ pair.rhs, pair.lhs }, [_]Id{ pair.lhs, pair.rhs }) |high, low| {
            const shift = f.insts.get(uncopy(f, high));
            if (shift.op != .shl or shift.ty != .u64 or !isConst(f, shift.rhs, k * 8)) continue;
            vals[k] = shift.lhs;
            prev = uncopy(f, low);
            break;
        } else return null;
    }
    vals[0] = prev;
    return vals;
}

fn runSwarPacks(a: Allocator, f: *Function, scratch: Allocator) !bool {
    const ops = f.insts.items(.op);
    if (std.mem.findScalar(ssa.Op, ops, .shl) == null or std.mem.findScalar(ssa.Op, ops, .bit_or) == null) return false;
    var plan: Plan = .{ .a = scratch, .base = ops.len };
    defer plan.deinit();
    for (ops, 0..) |op, i| {
        if (op != .bit_or) continue;
        const vals = packLanes(f, @intCast(i)) orelse continue;
        if (try tryPackByteEq64(f, &.{}, vals, &plan) or try tryPackShrn4(f, &.{}, vals, &plan)) {
            try plan.stage(@intCast(i), .replace);
        }
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

fn matchByteExtract(f: *Function, load8_src: []const ByteSource, val: Id, lane_idx: u8) ?Id {
    var v = uncopy(f, val);
    if (load8_src.len != 0) {
        const src = load8_src[v];
        if (src.word != NONE and src.lane == lane_idx) return src.word;
    }
    if (unmaskByte(f, v)) |inner| {
        v = inner;
    } else if (lane_idx != 7) return null;
    if (lane_idx != 0) {
        const shift = f.insts.get(v);
        if (shift.op != .lsr or shift.ty != .u64 or !isConst(f, shift.rhs, lane_idx * 8)) return null;
        v = uncopy(f, shift.lhs);
    }
    return if (f.insts.items(.ty)[v] == .u64) v else null;
}

fn tryPackByteEq64(f: *Function, src: []const ByteSource, vals: [8]Id, p: *Plan) !bool {
    var a: Id = NONE;
    var b: Id = NONE;
    for (vals, 0..) |val, k| {
        const sel = f.insts.get(unmaskByte(f, val) orelse uncopy(f, val));
        if (sel.op != .select or !isConst(f, sel.rhs, 255) or !isConst(f, sel.aux, 0)) return false;
        const cmp = f.insts.get(uncopy(f, sel.lhs));
        if (cmp.op != .cmp_eq) return false;
        const l = matchByteExtract(f, src, cmp.lhs, @intCast(k)) orelse return false;
        const r = matchByteExtract(f, src, cmp.rhs, @intCast(k)) orelse return false;
        if (k == 0) {
            a = l;
            b = r;
        } else if (!(l == a and r == b) and !(l == b and r == a)) return false;
    }
    // Each sum is at most 254. Only zero lanes leave a high bit in m,
    // so subtracting its shifted copy cannot borrow across lanes.
    const x = try p.binary(.bit_xor, a, b);
    const c = try p.emit(Inst.makeConst(.u64, 0x7f7f_7f7f_7f7f_7f7f));
    const sum = try p.binary(.add, try p.binary(.bit_and, x, c), c);
    const filled = try p.binary(.bit_or, try p.binary(.bit_or, sum, x), c);
    const m = try p.immediate(.bit_xor, filled, 0xffff_ffff_ffff_ffff);
    const lo = try p.binary(.sub, m, try p.immediate(.lsr, m, 7));
    _ = try p.binary(.bit_or, lo, m);
    return true;
}

/// One bit of a value. A bit of no value is zero.
const Bit = struct {
    of: Id,
    at: u32,

    const zero: Bit = .{ .of = NONE, .at = 0 };
    /// How many `or` may be inside each other. Each asks about both of its sides.
    const nested = 4;

    /// A bit that is always the same as this one and comes from further back.
    fn earlier(b: Bit, f: *Function, src: []const ByteSource, depth: u32) ?Bit {
        const v = uncopy(f, b.of);
        if (v != b.of) return .{ .of = v, .at = b.at };
        if (src.len != 0 and src[v].word != NONE) return if (b.at < 8) .{ .of = src[v].word, .at = 8 * @as(u32, src[v].lane) + b.at } else zero;
        const x = f.insts.get(v);
        if (x.op == .const_u64) return if (x.constVal() >> @intCast(b.at) & 1 == 0) zero else null;
        if (x.ty != .u64) return null;
        switch (x.op) {
            .lsr, .shl => {
                const by = constant(f, x.rhs) orelse return null;
                if (by > 63) return null;
                const n: u32 = @intCast(by);
                if (x.op == .lsr) return if (b.at + n < 64) .{ .of = x.lhs, .at = b.at + n } else zero;
                return if (b.at >= n) .{ .of = x.lhs, .at = b.at - n } else zero;
            },
            .bit_and => for ([_]Id{ x.lhs, x.rhs }, [_]Id{ x.rhs, x.lhs }) |mask, other| {
                const m = constant(f, mask) orelse continue;
                return if (m >> @intCast(b.at) & 1 == 0) zero else .{ .of = other, .at = b.at };
            },
            .bit_or => for ([_]Id{ x.lhs, x.rhs }, [_]Id{ x.rhs, x.lhs }) |side, other| {
                if (depth != 0 and (Bit{ .of = side, .at = b.at }).is(zero, f, src, depth - 1)) return .{ .of = other, .at = b.at };
            },
            else => {},
        }
        return null;
    }

    fn is(b: Bit, source: Bit, f: *Function, src: []const ByteSource, depth: u32) bool {
        var at = b;
        while (true) {
            if (at.of == source.of and at.at == source.at) return true;
            if (at.of == NONE) return false;
            at = at.earlier(f, src, depth) orelse return false;
        }
    }

    fn constant(f: *Function, v: Id) ?u64 {
        const x = f.insts.get(uncopy(f, v));
        return if (x.op == .const_u64) x.constVal() else null;
    }
};

/// Whether the byte `vals[k]` is bits 4 to 11 of halfword `k` of `word`.
fn middles(f: *Function, src: []const ByteSource, vals: []const Id, word: Id) bool {
    for (vals, 0..) |val, k| for (0..8) |i| {
        const at: u32 = @intCast(i);
        if (!(Bit{ .of = val, .at = at }).is(.{ .of = word, .at = @intCast(16 * k + 4 + i) }, f, src, Bit.nested)) return false;
    };
    return true;
}

fn tryPackShrn4(f: *Function, src: []const ByteSource, vals: [8]Id, p: *Plan) !bool {
    // Without store8, higher bits would spill into the next lanes.
    if (src.len == 0) for (vals, 0..) |val, k| for (8..@max(8, 64 - 8 * k)) |at| {
        if (!(Bit{ .of = val, .at = @intCast(at) }).is(.zero, f, src, Bit.nested)) return false;
    };
    var words: [2]Id = undefined;
    for (&words, [_][]const Id{ vals[0..4], vals[4..8] }) |*word, half| {
        var b: Bit = .{ .of = half[0], .at = 0 };
        word.* = while (b.earlier(f, src, Bit.nested)) |next| : (b = next) {
            if (next.of == NONE) return false;
            if (next.at == 4 and f.insts.items(.ty)[next.of] == .u64 and middles(f, src, half, next.of)) break next.of;
        } else return false;
    }
    // Compact bytes, then halfwords. The final shift discards the
    // upper half of the second result without an extra mask.
    for (&words) |*word| {
        const bytes = try p.immediate(.bit_and, try p.immediate(.lsr, word.*, 4), 0x00ff_00ff_00ff_00ff);
        const pairs = try p.binary(.bit_or, bytes, try p.immediate(.lsr, bytes, 8));
        const quads = try p.immediate(.bit_and, pairs, 0x0000_ffff_0000_ffff);
        word.* = try p.binary(.bit_or, quads, try p.immediate(.lsr, quads, 16));
    }
    const low = try p.immediate(.bit_and, words[0], 0xffff_ffff);
    _ = try p.binary(.bit_or, low, try p.immediate(.shl, words[1], 32));
    return true;
}

/// Run after cached local rewrites, while direct callees still have their
/// closed-program identities. Losing either identity disables the rewrite.
pub fn promoteLocal(f: *Function, funcs: []const Function) void {
    const ops = f.insts.items(.op);
    if (std.mem.findScalar(ssa.Op, ops, .call) == null) return;
    var budget: u32 = 2048;
    // Without a recursion proof, require a leaf apart from runtime allocation.
    for (ops, f.insts.items(.lhs), f.insts.items(.aux)) |op, size, target| {
        if (op == .call_indirect or op == .syscall) return;
        if (op == .call and (target >= funcs.len or funcs[target].heap == .ordinary)) return;
        if (op == .stack_alloc) budget -|= size;
    }
    // Bound whole-body use scans even for allocation-heavy functions.
    var fuel: u32 = 8;
    for (f.blocks.items) |block| {
        for (block.inst_start + 1..block.inst_end - 1) |i| {
            if (ops[i] != .call) continue;
            const buffer = Buffer.fromCall(f, funcs, i) orelse continue;
            if (buffer.size > 512) continue;
            const cost = (buffer.size + 15) & ~@as(u32, 15);
            if (cost > budget) continue;
            if (fuel == 0) return;
            fuel -= 1;
            const end = localEnd(f, funcs, @intCast(i), block.inst_end, buffer) orelse continue;
            f.insts.set(i, .{ .op = .stack_alloc, .ty = .ptr, .lhs = buffer.size, .rhs = buffer.alignment });
            f.insts.set(end, .{ .op = .nop, .ty = .void });
            budget -= cost;
        }
    }
}

/// Literal extent of a fresh runtime allocation. The free has the same contract
/// whether the buffer moves to the stack or stays on the heap.
pub const Buffer = struct {
    size: u32,
    alignment: u32,

    pub fn fromCall(f: *const Function, funcs: []const Function, i: usize) ?Buffer {
        const call = f.insts.get(i);
        if (call.op != .call or call.aux >= funcs.len or funcs[call.aux].heap != .allocate or call.rhs != 2) return null;
        if (call.ty != .u64 and call.ty != .ptr) return null;
        const args = f.callArgsOf(i);
        const size = f.insts.get(args[0]);
        const alignment = f.insts.get(args[1]);
        if (size.op != .const_u64 or alignment.op != .const_u64) return null;
        if (size.constVal() == 0 or size.constVal() > std.math.maxInt(u32)) return null;
        if (alignment.constVal() == 0 or alignment.constVal() > 16) return null;
        if (alignment.lhs & (alignment.lhs - 1) != 0) return null;
        return .{ .size = size.lhs, .alignment = alignment.lhs };
    }

    pub fn releases(b: Buffer, f: *Function, funcs: []const Function, i: usize, ptr: Id) bool {
        const x = f.insts.get(i);
        if (x.op != .call or x.aux >= funcs.len or funcs[x.aux].heap != .release or x.ty != .void or x.rhs != 3) return false;
        const args = f.callArgsOf(i);
        return args[0] == ptr and isConst(f, args[1], b.size) and isConst(f, args[2], b.alignment);
    }
};

/// Only direct in-object accesses in the allocating block, followed by a
/// single matching free. In particular, observing the address disqualifies it.
fn localEnd(f: *Function, funcs: []const Function, ptr: Id, stop: u32, buffer: Buffer) ?usize {
    for (f.phi_incomings.items) |arg| if (arg.value == ptr) return null;
    var end: ?usize = null;
    for (f.insts.items(.op), 0..) |op, i| {
        const x = f.insts.get(i);
        const used = switch (op.operands()) {
            .none => false,
            .lhs => x.lhs == ptr,
            .pair => x.lhs == ptr or x.rhs == ptr,
            .triple => x.lhs == ptr or x.rhs == ptr or x.aux == ptr,
            .arguments, .indirect => (op == .call_indirect and x.aux == ptr) or std.mem.findScalar(Id, f.callArgsOf(i), ptr) != null,
        };
        if (!used) continue;
        if (i <= ptr or i >= stop or end != null) return null;
        if (op == .call) {
            if (!buffer.releases(f, funcs, i, ptr)) return null;
            if (f.insts.items(.op)[i + 1] == .unwind) return null;
            end = i;
            continue;
        }
        const width = op.accessWidth();
        if (width == 0 or x.lhs != ptr or (op.isStore() and x.rhs == ptr)) return null;
        const offset = if (op.isStore()) x.aux else x.rhs;
        if (@as(u64, offset) + width > buffer.size) return null;
    }
    return end;
}

test "only unobserved heap addresses become stack slots" {
    const a = std.testing.allocator;
    const funcs = [_]Function{ .{ .name = "get", .heap = .allocate }, .{ .name = "put", .heap = .release } };
    for ([_]bool{ true, false }) |observe| {
        var b = try ssa.SsaBuilder.init(a, "local", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const size = try b.constU64(8);
        const ptr = try b.call(0, .u64, &.{ size, size });
        try b.store8(ptr, size, 0);
        const byte = try b.load8(ptr, 0);
        _ = try b.call(1, .void, &.{ ptr, size, size });
        try b.ret(if (observe) ptr else byte);
        var f = try b.finish();
        defer f.deinit(a);
        promoteLocal(&f, &funcs);
        const ops = f.insts.items(.op);
        try std.testing.expectEqual(observe, std.mem.findScalar(ssa.Op, ops, .call) != null);
        try std.testing.expectEqual(!observe, std.mem.findScalar(ssa.Op, ops, .stack_alloc) != null);
    }
}

test "sroa narrows masked wide load from stack slot and promotes partial stores" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "narrow_mask", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const tag = try b.param(0);
    const val = try b.param(1);
    const slot = try b.stackAlloc(16, 8);
    try b.store8(slot, tag, 0);
    try b.store64(slot, val, 8);
    const wide = try b.load64(slot, 0);
    const low = try b.bitAnd(wide, try b.constU64(0xff));
    try b.ret(try b.add(low, try b.load64(slot, 8)));
    var f = try b.finish();
    defer f.deinit(a);
    _ = try @import("pipeline.zig").optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try t.expect(std.mem.findScalar(ssa.Op, ops, .stack_alloc) == null);
    try t.expect(std.mem.findScalar(ssa.Op, ops, .load64) == null);
    try t.expect(std.mem.findScalar(ssa.Op, ops, .load8) == null);

    // Multi-run packing with a nonzero source offset inside a wide store must not index `bytes` out of bounds.
    var b2 = try ssa.SsaBuilder.init(a, "multi_run_off", &.{ .u64, .u64 }, .u64);
    defer b2.deinit();
    b2.switchToBlock(try b2.createBlock());
    const p0 = try b2.param(0);
    const p1 = try b2.param(1);
    const s2 = try b2.stackAlloc(16, 8);
    try b2.store64(s2, p0, 0);
    try b2.store8(s2, p1, 0);
    try b2.ret(try b2.load64(s2, 0));
    var f2 = try b2.finish();
    defer f2.deinit(a);
    _ = try @import("pipeline.zig").optimizeFunc(a, &f2);
    try ssa.validateFunc(a, &f2, null);
    try t.expect(std.mem.findScalar(ssa.Op, f2.insts.items(.op), .load64) == null);
}

test "sroa gives up on a vector of which only half is known and leaves nothing behind" {
    const t = std.testing;
    const a = t.allocator;
    // The byte's load is replaced before or after the attempt: what is left over has no place, or a wrong one.
    for ([_]bool{ true, false }) |first| {
        var b = try ssa.SsaBuilder.init(a, "half", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const p = try b.param(1);
        const slot = try b.stackAlloc(16, 16);
        try b.store8(slot, x, 8);
        const before = if (first) try b.load8(slot, 8) else NONE;
        try b.store128(p, try b.load128(.u8x16, slot, 0), 0);
        try b.ret(if (first) before else try b.load8(slot, 8));
        var f = try b.finish();
        defer f.deinit(a);
        try t.expect(try runSroa(a, &f));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try t.expectEqual(0, std.mem.countScalar(ssa.Op, ops, .load8));
        try t.expectEqual(1, std.mem.countScalar(ssa.Op, ops, .load128));
        // The low half was taken for zero, which nothing needs. The mask of the byte is another number.
        for (f.insts.items(.op), 0..) |op, i| if (op == .const_u64) try t.expect(f.insts.get(i).constVal() != 0);
    }
}
