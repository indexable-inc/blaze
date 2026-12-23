//! Byte-precise forwarding for disjoint memory on little-endian targets.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bits = @import("../../l1_frontier.zig").DenseBitset;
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

fn byteFacts(a: Allocator, f: *Function) !Bits {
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

pub fn runSroaWithScratch(a: Allocator, f: *Function, scratch: Allocator) !bool {
    return runTracked(a, f, scratch, null);
}

const Trace = @import("../explain.zig").Trace;
pub fn runTracked(a: Allocator, f: *Function, scratch: Allocator, trace: ?*Trace) !bool {
    const forwarded = try forwardSlots(a, f, scratch, trace);
    if (trace) |t| try t.record(f, "sroa");
    return try runSwarPacks(a, f, scratch) or forwarded;
}

fn forwardSlots(a: Allocator, f: *Function, scratch: Allocator, trace: ?*Trace) !bool {
    if (f.param_noalias_mask == 0 and std.mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc) == null) return false;
    var tracked = try directSlots(scratch, f);
    defer tracked.deinit(scratch);
    if (tracked.popCount() == 0) return false;
    const promoted = try @import("mem2reg.zig").run(a, f, tracked, scratch);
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
                memory.retain(writers);
                continue;
            }
            try plan.stage(i, .replace);
        }
    }
    if (plan.edits.items.len == 0) return memory.discard() or promoted;
    try plan.prepare(a, f);
    _ = memory.discard();
    plan.apply(f);
    return true;
}

fn forwardLoad(f: *Function, plan: *Plan, src: []ByteSource, bytes: Bits, i: Id, latest: [8]Id) !bool {
    const ops = f.insts.items(.op);
    const inst = f.insts.get(i);
    const width = accessWidth(inst.op);
    const off = inst.rhs;
    if (inst.ty != .u64) return false;
    for (latest[0..width]) |writer| {
        if (writer == NONE or f.insts.items(.ty)[f.insts.items(.rhs)[writer]] != .u64) return false;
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
    } else {
        if (!std.mem.allEqual(Id, latest[0..width], latest[0])) return false;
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
    }
    return true;
}

fn allBytes(ops: []const ssa.Op, writers: [8]Id) bool {
    for (writers) |w| if (w == NONE or ops[w] != .store8) return false;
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
    try plan.prepare(a, f);
    plan.apply(f);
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

fn tryPackShrn4(f: *Function, src: []const ByteSource, vals: [8]Id, p: *Plan) !bool {
    var words: [2]Id = @splat(NONE);
    for (vals, 0..) |val, k| {
        // Without store8, bits 8..11 would spill into the next lane.
        const inner = unmaskByte(f, val) orelse if (src.len != 0 or k == 7) uncopy(f, val) else return false;
        const shift = f.insts.get(inner);
        if (shift.op != .lsr or !isConst(f, shift.rhs, 4)) return false;
        const pair = f.insts.get(uncopy(f, shift.lhs));
        if (pair.op != .bit_or) return false;
        const lane: u8 = @intCast(2 * (k % 4));
        for ([_]Id{ pair.lhs, pair.rhs }, [_]Id{ pair.rhs, pair.lhs }) |low, high| {
            const shl = f.insts.get(uncopy(f, high));
            if (shl.op != .shl or !isConst(f, shl.rhs, 8)) continue;
            const word = matchByteExtract(f, src, low, lane) orelse continue;
            if ((matchByteExtract(f, src, shl.lhs, lane + 1) orelse continue) != word) continue;
            if (k % 4 != 0 and words[k / 4] != word) continue;
            words[k / 4] = word;
            break;
        } else return false;
    }
    // Compact bytes, then halfwords. The final shift discards the
    // upper half of the second result without an extra mask.
    for (&words) |*word| {
        const bytes = try p.immediate(.bit_and, try p.immediate(.lsr, word.*, 4), 0x00ff_00ff_00ff_00ff);
        const pairs = try p.binary(.bit_or, bytes, try p.immediate(.lsr, bytes, 8));
        const halves = try p.immediate(.bit_and, pairs, 0x0000_ffff_0000_ffff);
        word.* = try p.binary(.bit_or, halves, try p.immediate(.lsr, halves, 16));
    }
    const low = try p.immediate(.bit_and, words[0], 0xffff_ffff);
    _ = try p.binary(.bit_or, low, try p.immediate(.shl, words[1], 32));
    return true;
}
