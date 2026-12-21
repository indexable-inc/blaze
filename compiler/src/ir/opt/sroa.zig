//! Byte-precise stack forwarding for little-endian targets.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bits = @import("../../l1_frontier.zig").DenseBitset;
const dom = @import("dom.zig");
const Allocator = std.mem.Allocator;
const Inst = ssa.Inst;
const Function = ssa.Function;
const NONE = ssa.NONE;
const Id = ssa.ValueId;

pub fn runSroa(a: Allocator, f: *Function) !bool {
    return runSroaWithScratch(a, f, a);
}

fn directSlots(a: Allocator, f: *Function) !Bits {
    var local = try Bits.init(a, f.insts.len);
    errdefer local.deinit(a);
    var candidate = try Bits.init(a, f.insts.len);
    defer candidate.deinit(a);
    for (f.insts.items(.op), 0..) |op, i| {
        if (op == .stack_alloc) local.set(i);
    }
    // An empty candidate set makes every GEP an escape.
    const scan = @import("store_forward.zig").EscapeScan{
        .f = f,
        .slots = local,
        .candidate = candidate,
        .base = f.insts.items(.lhs),
        .canon = null,
    };
    scan.scan(false);
    const lhs = f.insts.items(.lhs);
    for (f.insts.items(.op), 0..) |op, i| {
        const width = accessWidth(op);
        if (width == 0 or !local.get(lhs[i])) continue;
        const off = if (isStore(op)) f.insts.items(.aux)[i] else f.insts.items(.rhs)[i];
        if (@as(u64, off) + width > lhs[lhs[i]]) local.clear(lhs[i]);
    }
    return local;
}

fn accessWidth(op: ssa.Op) u32 {
    return switch (op) {
        .store8, .load8 => 1,
        .store32, .load32 => 4,
        .store64, .load64 => 8,
        else => 0,
    };
}
fn isStore(op: ssa.Op) bool {
    return op == .store8 or op == .store32 or op == .store64;
}

// One lookup per touched word, including both halves of unaligned accesses.
// unique is the only writer in the whole function, latest is block-local.
const Word = struct {
    unique: [8]Id = @splat(NONE),
    latest: [8]Id = @splat(NONE),
    block: Id = NONE,
};
const Table = std.AutoHashMapUnmanaged(u64, Word);
fn key(slot: Id, off: u32) u64 {
    return (@as(u64, slot) << 32) | (off >> 3);
}

fn record(a: Allocator, table: *Table, inst: Inst, i: Id, block: Id, comptime global: bool) !void {
    var off = inst.aux;
    const end = off + accessWidth(inst.op);
    while (off < end) {
        const entry = try table.getOrPut(a, key(inst.lhs, off));
        const word = entry.value_ptr;
        if (!entry.found_existing) word.* = .{};
        const start = off & 7;
        const count = @min(8 - start, end - off);
        if (global) {
            for (word.unique[start..][0..count]) |*v| v.* = if (v.* == NONE) i else 0;
        } else {
            if (word.block != block) {
                word.latest = @splat(NONE);
                word.block = block;
            }
            @memset(word.latest[start..][0..count], i);
        }
        off += count;
    }
}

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

// Temporary IDs follow the original instruction range. This allows planning
// expansions before the final positions of forward SSA references are known.
const Plan = struct {
    a: Allocator,
    base: usize,
    code: std.ArrayList(Inst) = .empty,
    edits: std.ArrayList(struct { target: Id, end: usize }) = .empty,

    fn emit(p: *Plan, inst: Inst) !Id {
        const id: Id = @intCast(p.base + p.code.items.len);
        try p.code.append(p.a, inst);
        return id;
    }
    fn binary(p: *Plan, op: ssa.Op, lhs: Id, rhs: Id) !Id {
        return p.emit(.{ .op = op, .ty = .u64, .lhs = lhs, .rhs = rhs });
    }
    fn immediate(p: *Plan, op: ssa.Op, lhs: Id, value: u64) !Id {
        return p.binary(op, lhs, try p.emit(Inst.makeConst(.u64, value)));
    }

    fn apply(p: *Plan, a: Allocator, f: *Function) !void {
        const map = try p.a.alloc(Id, p.base + p.code.items.len);
        defer p.a.free(map);
        const len = map.len - p.edits.items.len;
        var out: std.MultiArrayList(Inst) = .{};
        try out.setCapacity(a, len);
        var prev: usize = 0;
        var generated: usize = 0;
        for (p.edits.items) |edit| {
            while (prev < edit.target) : (prev += 1) {
                map[prev] = @intCast(out.len);
                out.appendAssumeCapacity(f.insts.get(prev));
            }
            while (generated < edit.end) : (generated += 1) {
                map[p.base + generated] = @intCast(out.len);
                out.appendAssumeCapacity(p.code.items[generated]);
            }
            map[prev] = @intCast(out.len - 1);
            prev += 1;
        }
        while (prev < p.base) : (prev += 1) {
            map[prev] = @intCast(out.len);
            out.appendAssumeCapacity(f.insts.get(prev));
        }
        for (f.blocks.items) |*b| {
            if (b.inst_start != 0) b.inst_start = map[b.inst_start - 1] + 1;
            b.inst_end = map[b.inst_end - 1] + 1;
        }
        f.insts.deinit(a);
        f.insts = out;
        @import("remap.zig").values(f, map);
    }
};

pub fn runSroaWithScratch(a: Allocator, f: *Function, scratch: Allocator) !bool {
    const forwarded = try forwardSlots(a, f, scratch);
    return try runSwarPacks(a, f, scratch) or forwarded;
}

fn forwardSlots(a: Allocator, f: *Function, scratch: Allocator) !bool {
    if (std.mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc) == null) return false;
    var local = try directSlots(scratch, f);
    defer local.deinit(scratch);
    if (local.popCount() == 0) return false;
    const promoted = f.blocks.items.len > 1 and std.mem.findScalar(ssa.Op, f.insts.items(.op), .load64) != null and try @import("mem2reg.zig").run(a, f, local, scratch);
    if (promoted) {
        const fresh = try directSlots(scratch, f);
        local.deinit(scratch);
        local = fresh;
    }
    const ops = f.insts.items(.op);
    for (ops, f.insts.items(.lhs)) |op, ptr| {
        if ((op == .load8 or op == .load32 or op == .load64) and local.get(ptr)) break;
    } else return promoted;

    var table: Table = .empty;
    defer table.deinit(scratch);
    const writer_blocks = try scratch.alloc(Id, ops.len);
    defer scratch.free(writer_blocks);
    if (f.blocks.items.len > 1) {
        for (f.blocks.items, 0..) |blk, b| {
            for (blk.inst_start..blk.inst_end) |i| {
                if (!isStore(ops[i]) or !local.get(f.insts.items(.lhs)[i])) continue;
                writer_blocks[i] = @intCast(b);
                try record(scratch, &table, f.insts.get(i), @intCast(i), @intCast(b), true);
            }
        }
    }
    var dominance: ?dom.DomInfo = null;
    defer if (dominance) |*d| d.deinit(scratch);
    var bytes = try byteFacts(scratch, f);
    defer bytes.deinit(scratch);
    const src = try scratch.alloc(ByteSource, ops.len);
    defer scratch.free(src);
    @memset(src, .{});
    var plan: Plan = .{ .a = scratch, .base = ops.len };
    defer plan.code.deinit(scratch);
    defer plan.edits.deinit(scratch);

    for (f.blocks.items, 0..) |blk, b| {
        const block: Id = @intCast(b);
        var i = blk.inst_start;
        while (i < blk.inst_end) : (i += 1) {
            const width = accessWidth(ops[i]);
            if (width == 0 or !local.get(f.insts.items(.lhs)[i])) continue;
            const inst = f.insts.get(i);
            if (isStore(inst.op)) {
                try record(scratch, &table, inst, i, block, false);
                continue;
            }
            const off = inst.rhs;
            var latest: [8]Id = @splat(NONE);
            var unique: [8]Id = @splat(NONE);
            var k: u32 = 0;
            while (k < width) {
                const lane = (off + k) & 7;
                const count = @min(width - k, 8 - lane);
                if (table.getPtr(key(inst.lhs, off + k))) |word| {
                    if (word.block == block) @memcpy(latest[k..][0..count], word.latest[lane..][0..count]);
                    @memcpy(unique[k..][0..count], word.unique[lane..][0..count]);
                }
                k += count;
            }
            if (width == 1 and latest[0] != NONE and ops[latest[0]] == .store64) {
                const store = f.insts.get(latest[0]);
                // Snapshot the writer before the slot can be reused.
                src[i] = .{ .word = store.rhs, .lane = @intCast(off - store.aux) };
                const shift = (off - store.aux) * 8;
                const shifted = if (shift == 0) store.rhs else try plan.immediate(.lsr, store.rhs, shift);
                _ = try plan.immediate(.bit_and, shifted, 255);
            } else if (width == 8 and allBytes(ops, latest)) {
                var vals: [8]Id = undefined;
                for (&vals, latest) |*val, writer| val.* = f.insts.items(.rhs)[writer];
                if (!try tryPackByteEq64(f, src, vals, &plan) and !try tryPackShrn4(f, src, vals, &plan)) {
                    var packed_value: Id = NONE;
                    for (vals, 0..) |val, lane| {
                        var part = val;
                        if (!bytes.get(part) and lane != 7) part = try plan.immediate(.bit_and, part, 255);
                        if (lane != 0) part = try plan.immediate(.shl, part, lane * 8);
                        packed_value = if (lane == 0) part else try plan.binary(.bit_or, packed_value, part);
                    }
                }
            } else {
                // Zero is always the entry block marker, never a writer.
                const writer = unique[0];
                if (writer == NONE or writer == 0 or accessWidth(ops[writer]) != width or f.insts.items(.aux)[writer] != off) continue;
                if (!std.mem.allEqual(Id, unique[0..width], writer)) continue;
                const def = writer_blocks[writer];
                if (def == block) {
                    if (writer >= i) continue;
                } else {
                    if (dominance == null) dominance = try dom.computeDominators(scratch, f);
                    if (!dominance.?.dominates(def, block)) continue;
                }
                const value = f.insts.items(.rhs)[writer];
                // A narrow store truncates even when its value is a full register.
                if (width == 8 or bytes.get(value)) {
                    _ = try plan.emit(.{ .op = .copy, .ty = inst.ty, .lhs = value });
                } else {
                    _ = try plan.immediate(.bit_and, value, if (width == 1) 255 else 0xffffffff);
                }
            }
            try plan.edits.append(scratch, .{ .target = i, .end = plan.code.items.len });
        }
    }
    if (plan.edits.items.len == 0) return promoted;
    try plan.apply(a, f);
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
    defer plan.code.deinit(scratch);
    defer plan.edits.deinit(scratch);
    for (ops, 0..) |op, i| {
        if (op != .bit_or) continue;
        const vals = packLanes(f, @intCast(i)) orelse continue;
        if (try tryPackByteEq64(f, &.{}, vals, &plan) or try tryPackShrn4(f, &.{}, vals, &plan)) {
            try plan.edits.append(scratch, .{ .target = @intCast(i), .end = plan.code.items.len });
        }
    }
    if (plan.edits.items.len == 0) return false;
    try plan.apply(a, f);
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
