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
const mem = std.mem;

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
        } else if (op.isSideEffecting() and
            op != .block and
            op != .jump and
            op != .branch and
            op != .ret and
            op != .trap)
        {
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

/// Promotes direct non-escaping stack fields across blocks via pruned `mem2reg` without running byte-level MemorySSA
/// or SWAR packing, suitable for fast function-local `--opt build` cache misses.
pub fn runMem2Reg(a: Allocator, f: *Function, scratch: Allocator, trace: ?*Trace) !bool {
    if (f.blocks.items.len < 2 or f.predsOf(0).len != 0) return false;
    if (f.param_noalias_mask == 0 and mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc) == null) return false;
    var tracked = try directSlots(scratch, f);
    defer tracked.deinit(scratch);
    const promoted = try @import("mem2reg.zig").run(a, f, tracked, scratch);
    if (trace) |t| if (promoted) try t.record(f, "mem2reg");
    return promoted;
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
    if (mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc) == null) return false;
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
        if ((op == .load64 or op == .load32 or op == .load16) and
            ptr < n and
            tracked.get(ptr) and
            ops[ptr] == .stack_alloc)
        {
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

/// Extracts the repeated 64-bit word from a constant uniform 128-bit splat (`splat`, `vsplat32`, `vsplat64`).
fn uniformSplatWord(f: *const Function, v: Id) ?u64 {
    const ops = f.insts.items(.op);
    var cur = v;
    for (0..8) |_| {
        if (cur >= ops.len or ops[cur] != .copy) break;
        cur = f.insts.items(.lhs)[cur];
    }
    if (cur >= ops.len or ops[cur] != .v128) return null;
    const x = f.insts.get(cur);
    const vop = ssa.VectorOp.decode(x.aux) orelse return null;
    if (x.lhs >= ops.len or ops[x.lhs] != .const_u64) return null;
    const c = f.constValueAt(x.lhs);
    return switch (vop) {
        .splat => (c & 0xff) *% 0x0101_0101_0101_0101,
        .vsplat32 => blk: {
            const w32 = c & 0xffff_ffff;
            break :blk w32 | (w32 << 32);
        },
        .vsplat64 => c,
        else => null,
    };
}

/// Splits constant uniform `store128` fills (such as array zero-initialization) on tracked local stack slots
/// whose other accesses are all aligned same-width 4- or 8-byte scalar ops, enabling per-element `mem2reg`.
fn splitUniformVectorStores(a: Allocator, f: *Function, tracked: Bits, scratch: Allocator) !bool {
    const n = f.insts.len;
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);

    var any_store128 = false;
    for (ops, lhss, rhss) |op, ptr, val| {
        if (op == .store128 and ptr < n and tracked.get(ptr) and ops[ptr] == .stack_alloc and
            uniformSplatWord(f, val) != null)
        {
            any_store128 = true;
            break;
        }
    }
    if (!any_store128) return false;

    // Track per-slot required scalar width: 0 = unseen, 4 or 8 = uniform aligned scalar width, 0xff = disqualified.
    const width_of = try scratch.alloc(u8, n);
    defer scratch.free(width_of);
    @memset(width_of, 0);
    const has_splat = try scratch.alloc(bool, n);
    defer scratch.free(has_splat);
    @memset(has_splat, false);

    for (ops, 0..) |op, i| {
        const w = accessWidth(op);
        if (w == 0) continue;
        const ptr = lhss[i];
        if (ptr >= n or !tracked.get(ptr) or ops[ptr] != .stack_alloc) continue;
        const off = if (isStore(op)) auxs[i] else rhss[i];
        if (op == .store128) {
            if (uniformSplatWord(f, rhss[i]) != null and off & 3 == 0) {
                has_splat[ptr] = true;
            } else {
                width_of[ptr] = 0xff;
            }
            continue;
        }
        if ((w != 4 and w != 8) or (off & (w - 1) != 0)) {
            width_of[ptr] = 0xff;
            continue;
        }
        if (width_of[ptr] == 0) {
            width_of[ptr] = w;
        } else if (width_of[ptr] != w) {
            width_of[ptr] = 0xff;
        }
    }

    var plan: Plan = .{ .a = scratch, .base = n };
    defer plan.deinit();
    for (ops, 0..) |op, i| {
        if (op != .store128) continue;
        const ptr = lhss[i];
        if (ptr >= n or !has_splat[ptr]) continue;
        const w = width_of[ptr];
        if (w != 4 and w != 8) continue;
        const off = auxs[i];
        if (off & (w - 1) != 0) continue;
        const word = uniformSplatWord(f, rhss[i]) orelse continue;
        if (w == 4 and (word & 0xffff_ffff) != (word >> 32)) continue;
        const c_val = try plan.emit(Inst.makeConst(.u64, if (w == 4) (word & 0xffff_ffff) else word));
        const store_op: ssa.Op = if (w == 4) .store32 else .store64;
        const count: u32 = 16 / w;
        for (0..count) |k| {
            _ = try plan.emit(.{
                .op = store_op,
                .ty = .void,
                .lhs = ptr,
                .rhs = c_val,
                .aux = off + @as(u32, @intCast(k)) * w,
            });
        }
        try plan.stage(@intCast(i), .replace);
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

pub fn forwardSlots(a: Allocator, f: *Function, scratch: Allocator, trace: ?*Trace) !bool {
    if (f.param_noalias_mask == 0 and mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc) == null) return false;
    var any = false;
    // A second round promotes fields unblocked after Memory forwarding/DSE removes dead narrow stores.
    for (0..2) |_| {
        const res = try forwardSlotsRound(a, f, scratch, trace);
        any = any or res.changed;
        if (!res.retry) break;
    }
    return any;
}

const RoundResult = struct { changed: bool, retry: bool };

fn forwardSlotsRound(a: Allocator, f: *Function, scratch: Allocator, trace: ?*Trace) !RoundResult {
    var tracked = try directSlots(scratch, f);
    defer tracked.deinit(scratch);
    const widened = runs(.halves) and try halves.widen(a, f, tracked, scratch);
    if (widened) {
        const fresh = try directSlots(scratch, f);
        tracked.deinit(scratch);
        tracked = fresh;
    }
    const split_vecs = try splitUniformVectorStores(a, f, tracked, scratch);
    if (split_vecs) {
        const fresh = try directSlots(scratch, f);
        tracked.deinit(scratch);
        tracked = fresh;
    }
    const narrowed = try narrowMaskedLoads(f, tracked, scratch) or widened or split_vecs;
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
    } else return .{ .changed = Memory.sweep(f, tracked, null) or promoted, .retry = false };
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
    if (plan.edits.items.len == 0) {
        const swept = memory.discard();
        return .{ .changed = swept or promoted, .retry = swept };
    }
    const prepared = try plan.prepare(a, f);
    defer prepared.deinit();
    _ = memory.discard();
    _ = prepared.apply();
    return .{ .changed = true, .retry = true };
}

/// The eight bytes at `offset`, as their writers left them, or null when they are not one word of a value.
fn writtenWord(f: *const Function, plan: *Plan, offset: u32, latest: []const Id) !?Id {
    const w = latest[0];
    if (!mem.allEqual(Id, latest[0..8], w) or w == NONE) return null;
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
        mem.allEqual(Id, &latest, w))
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
    if (single != NONE and
        single != Memory.UNWRITTEN and
        ops[single] == .store128 and
        mem.allEqual(Id, latest[0..width], single))
    {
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
    } else if (mem.allEqual(Id, latest[0..width], latest[0])) {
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
    if (mem.findScalar(ssa.Op, ops, .shl) == null or mem.findScalar(ssa.Op, ops, .bit_or) == null) return false;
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
        if (src.len != 0 and src[v].word != NONE) {
            return if (b.at < 8) .{ .of = src[v].word, .at = 8 * @as(u32, src[v].lane) + b.at } else zero;
        }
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
                if (depth != 0 and (Bit{ .of = side, .at = b.at }).is(zero, f, src, depth - 1)) {
                    return .{ .of = other, .at = b.at };
                }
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
    for (vals, 0..) |val, k| {
        for (0..8) |i| {
            const at: u32 = @intCast(i);
            if (!(Bit{ .of = val, .at = at }).is(.{ .of = word, .at = @intCast(16 * k + 4 + i) }, f, src, Bit.nested)) {
                return false;
            }
        }
    }
    return true;
}

fn tryPackShrn4(f: *Function, src: []const ByteSource, vals: [8]Id, p: *Plan) !bool {
    // Without store8, higher bits would spill into the next lanes.
    if (src.len == 0) {
        for (vals, 0..) |val, k| {
            for (8..@max(8, 64 - 8 * k)) |at| {
                if (!(Bit{ .of = val, .at = @intCast(at) }).is(.zero, f, src, Bit.nested)) return false;
            }
        }
    }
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
    try t.expect(mem.findScalar(ssa.Op, ops, .stack_alloc) == null);
    try t.expect(mem.findScalar(ssa.Op, ops, .load64) == null);
    try t.expect(mem.findScalar(ssa.Op, ops, .load8) == null);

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
    try t.expect(mem.findScalar(ssa.Op, f2.insts.items(.op), .load64) == null);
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
        try t.expectEqual(0, mem.countScalar(ssa.Op, ops, .load8));
        try t.expectEqual(1, mem.countScalar(ssa.Op, ops, .load128));
        // The low half was taken for zero, which nothing needs. The mask of the byte is another number.
        for (f.insts.items(.op), 0..) |op, i| if (op == .const_u64) try t.expect(f.insts.get(i).constVal() != 0);
    }
}

test "sroa splits uniform constant store128 fills on scalar stack slots and skips disqualified slots" {
    const t = std.testing;
    const a = t.allocator;
    // 1. Positive: 32-byte zero-initialized stack array updated by 8 f32 scalar ops in a loop promotes completely.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "vec_zero_scalar_f32", &.{ .u64, .f32 }, .f32);
        defer b.deinit();
        try b.declareVar(0, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const inc = try b.param(1);
        const slot = try b.stackAlloc(32, 16);
        const zero_v = try b.v128(.vsplat64, try b.constU64(0), NONE);
        try b.store128(slot, zero_v, 0);
        try b.store128(slot, zero_v, 16);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        for (0..8) |k| {
            const off: u32 = @intCast(k * 4);
            const cur = try b.reinterpret(try b.load32(slot, off), .f32);
            try b.store32(slot, try b.fadd(cur, inc), off);
        }
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        var sum = try b.reinterpret(try b.load32(slot, 0), .f32);
        for (1..8) |k| sum = try b.fadd(sum, try b.reinterpret(try b.load32(slot, @intCast(k * 4)), .f32));
        try b.ret(sum);
        const before = try m.addFunction(a, try b.finish());
        var cloned = try m.functions.items[before].clone(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &cloned);
        try ssa.validateFunc(a, &cloned, null);
        const ops = cloned.insts.items(.op);
        try t.expect(mem.findScalar(ssa.Op, ops, .stack_alloc) == null);
        try t.expect(mem.findScalar(ssa.Op, ops, .store128) == null);
        try t.expect(mem.findScalar(ssa.Op, ops, .load32) == null);
        const after = try m.addFunction(a, cloned);
        var run: ssa.Interp = .init(a, &m, .{});
        const inc_bits: u64 = @as(u32, @bitCast(@as(f32, 0.5)));
        for ([_]u64{ 0, 1, 4 }) |cnt| {
            const args = [_]ssa.Interp.Value{ .{ .word = cnt }, .{ .word = inc_bits } };
            try t.expectEqual((try run.call(before, &args)).word, (try run.call(after, &args)).word);
        }
    }

    // 2. Negative controls: vector-read slot, non-uniform 64-bit splat on width-4 slot, and escaped slot stay unsplit.
    for (std.enums.values(enum { has_load128, non_uniform_w4, escaped })) |case| {
        var b = try ssa.SsaBuilder.init(a, "no_split_vec", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const out = try b.param(0);
        const x = try b.param(1);
        const slot = try b.stackAlloc(16, 16);
        const c = try b.constU64(if (case == .non_uniform_w4) 0x1111_1111_2222_2222 else 0);
        const v = try b.v128(.vsplat64, c, NONE);
        try b.store128(slot, v, 0);
        try b.store32(slot, x, 0);
        if (case == .has_load128) {
            try b.store128(out, try b.load128(.u8x16, slot, 0), 0);
            try b.ret(try b.load32(slot, 4));
        } else if (case == .escaped) {
            _ = try b.call(0, .void, &.{slot});
            try b.ret(try b.load32(slot, 4));
        } else {
            try b.ret(try b.load32(slot, 4));
        }
        var f = try b.finish();
        defer f.deinit(a);
        var tracked = try directSlots(a, &f);
        defer tracked.deinit(a);
        try t.expect(!try splitUniformVectorStores(a, &f, tracked, a));
        const want_stores: usize = if (case == .has_load128) 2 else 1;
        try t.expectEqual(want_stores, mem.countScalar(ssa.Op, f.insts.items(.op), .store128));
    }
}

test "sroa sweeps dead narrow stores and retries widening and mem2reg for vector accumulators" {
    const t = std.testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "vec_acc_dead_narrow", &.{ .ptr, .u64 }, .f32);
    defer b.deinit();
    try b.declareVar(0, .u64);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const src = try b.param(0);
    const n = try b.param(1);
    const slot = try b.stackAlloc(32, 16);
    const zero_v = try b.v128(.vsplat64, try b.constU64(0), NONE);
    try b.store128(slot, zero_v, 0);
    try b.store128(slot, zero_v, 16);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(head);

    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);

    b.switchToBlock(body);
    try b.sealBlock(body);
    const p = try b.gep(src, i, 32);
    const v0 = try b.v128(.vadd_f32x4, try b.load128(.u32x4, slot, 0), try b.load128(.u32x4, p, 0));
    const v1 = try b.v128(.vadd_f32x4, try b.load128(.u32x4, slot, 16), try b.load128(.u32x4, p, 16));
    try b.store128(slot, v0, 0);
    try b.store128(slot, v1, 16);
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    var sums: [4]Id = undefined;
    for (0..4) |k| {
        const lo = try b.reinterpret(try b.load32(slot, @intCast(k * 4)), .f32);
        const hi = try b.reinterpret(try b.load32(slot, @intCast((k + 4) * 4)), .f32);
        sums[k] = try b.fadd(lo, hi);
        // Dead narrow stores left behind by an unrolled in-place tree reduction.
        try b.store32(slot, sums[k], @intCast(k * 4));
    }
    try b.ret(try b.fadd(try b.fadd(sums[0], sums[1]), try b.fadd(sums[2], sums[3])));

    const before = try m.addFunction(a, try b.finish());
    var opt_f = try m.functions.items[before].clone(a);
    try t.expect(try runSroa(a, &opt_f));
    try ssa.validateFunc(a, &opt_f, null);
    const ops = opt_f.insts.items(.op);
    try t.expect(mem.findScalar(ssa.Op, ops, .store32) == null);
    try t.expect(mem.findScalar(ssa.Op, ops, .store128) == null);
    try t.expect(mem.findScalar(ssa.Op, ops, .load32) == null);
    var vec_phis: usize = 0;
    for (ops, opt_f.insts.items(.ty)) |op, ty| {
        if (op == .phi and ty.isVector()) vec_phis += 1;
    }
    try t.expectEqual(@as(usize, 2), vec_phis);

    const after = try m.addFunction(a, opt_f);
    var run: ssa.Interp = .init(a, &m, .{});
    const buf = try run.allocate(3 * 32, 16);
    for (0..24) |idx| {
        const val: u32 = @bitCast(@as(f32, @floatFromInt(idx + 1)) * 0.25);
        try run.store(.{ .slot = buf }, @intCast(idx * 4), 4, .{ .word = val });
    }
    for ([_]u64{ 0, 1, 3 }) |cnt| {
        const args = [_]ssa.Interp.Value{ .{ .slot = buf }, .{ .word = cnt } };
        try t.expectEqual((try run.call(before, &args)).word, (try run.call(after, &args)).word);
    }
}
