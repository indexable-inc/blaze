//! Bytes that lie side by side in memory and are put side by side into a word are one load. `[r, rr, g, gg, ..]` in a
//! slice pattern and `u32::from_le_bytes([a, b, c, d])` are written byte by byte, and so is `word << 8 | next` of a
//! parser. The other order is one load whose bytes change places.
//!
//! Bytes that share no bit are the same word whether `|`, `^` or `+` puts them together. What else is in the word stays
//! joined by the operation that joined it, and each of the three may be regrouped.
//!
//! Why nothing else changes: every byte of the wide load was read by a load that always ran, in one block, and nothing
//! between the first and the last of them writes or orders memory, leaves the block or stops the program. So the wide
//! load, at the place of the first, can not fail where they did not and reads what they read. The targets are
//! little-endian and load a word from any address.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const assert = std.debug.assert;
const mem = std.mem;
const math = std.math;
const heap = std.heap;

/// Bytes `lane..lane + width` of the word are those from `at` on, behind `root` (plus optional `other * scale`).
const Part = struct {
    lane: u8,
    width: u8,
    root: Id,
    other: Id = NONE,
    scale: u32 = 0,
    at: u64,
    load: Id,
    /// Nobody else wants the bytes by themselves.
    own: bool,
    /// Only this word uses the path from `load` (through optional copy/shl) into the join.
    single_path: bool = false,
    block: u32,
    /// The part that holds the bytes before these, once it took them in.
    taken: bool = false,

    fn before(_: void, x: Part, y: Part) bool {
        return x.lane < y.lane;
    }
};

/// The parts of one word, which has eight bytes at most.
const Gather = struct {
    f: *const F,
    uses: []const u32,
    blocks: []const u32,
    parts: [8]Part = undefined,
    len: usize = 0,
    /// What else is in the word, below the shifts of its own.
    rest: [8]Id = undefined,
    others: usize = 0,
    /// The joins below a shift that the word went through. They are words too, but not once this one has their bytes.
    below: [8]Id = undefined,
    passed: usize = 0,
    /// The narrowest store to each slot of the stack.
    written: []const u8,
    /// Joins already rewritten or absorbed into an outer word.
    taken: []const bool,
    /// Narrow loads already replaced by a wider load in the current plan.
    retired: []const bool,

    fn uncopy(g: *const Gather, value: Id) Id {
        var v = value;
        for (0..8) |_| {
            if (v >= g.f.insts.len or g.f.insts.items(.op)[v] != .copy) break;
            v = g.f.insts.items(.lhs)[v];
        }
        return v;
    }

    fn constant(g: *const Gather, value: Id) ?u64 {
        const v = g.uncopy(value);
        return if (v < g.f.insts.len and g.f.insts.items(.op)[v] == .const_u64) g.f.constValueAt(v) else null;
    }

    /// The operands of all the joins below `word` that only this word reads. With `deep` also those below a shift by
    /// whole bytes. False when there are too many, or when such a shift would be needed once for each of them.
    fn split(g: *Gather, word: Id, deep: bool) bool {
        const f = g.f;
        const root = f.insts.get(word);
        g.len = 0;
        g.others = 0;
        g.passed = 0;
        var open: [8]struct { id: Id, lane: u8 } = undefined;
        open[0] = .{ .id = word, .lane = 0 };
        var count: usize = 1;
        while (count != 0) {
            count -= 1;
            const at = open[count];
            var lane = at.lane;
            var x = f.insts.get(at.id);
            var alone = at.id == word or (g.uses[at.id] == 1 and !g.taken[at.id]);
            var shifted_from: Id = NONE;
            if (deep and alone and x.op == .shl and x.ty == root.ty) {
                if (g.constant(x.rhs)) |by| {
                    const below = f.insts.get(x.lhs);
                    if (by % 8 == 0 and
                        by / 8 + lane < root.ty.byteWidth() and
                        below.op == root.op and
                        !g.taken[x.lhs])
                    {
                        shifted_from = x.lhs;
                        lane += @intCast(by / 8);
                        alone = g.uses[x.lhs] == 1;
                        x = below;
                    }
                }
            }
            if (alone and x.op == root.op and x.ty == root.ty) {
                if (g.len + g.others + count + 2 > open.len) return false;
                if (shifted_from != NONE) {
                    // Each of them adds an operand, of which there are eight.
                    g.below[g.passed] = shifted_from;
                    g.passed += 1;
                }
                open[count] = .{ .id = x.lhs, .lane = lane };
                open[count + 1] = .{ .id = x.rhs, .lane = lane };
                count += 2;
            } else if (g.part(at.id, root.ty, at.lane)) |p| {
                assert(!g.retired[p.load]);
                g.parts[g.len] = p;
                g.len += 1;
            } else {
                if (at.lane != 0) return false;
                g.rest[g.others] = at.id;
                g.others += 1;
            }
        }
        return true;
    }

    fn part(g: *const Gather, id: Id, ty: ssa.IrType, above: u8) ?Part {
        const f = g.f;
        var lane: u64 = above;
        var v = id;
        const x = f.insts.get(id);
        if (x.op == .shl) {
            // Someone else needs the shifted byte anyway.
            if (x.ty != ty or g.uses[id] != 1) return null;
            const by = g.constant(x.rhs) orelse return null;
            if (by % 8 != 0) return null;
            lane += by / 8;
            v = x.lhs;
        }
        const direct = v;
        var single_path = true;
        var cur = v;
        for (0..8) |_| {
            if (cur >= f.insts.len or f.insts.items(.op)[cur] != .copy) break;
            if (g.uses[cur] != 1) single_path = false;
            cur = f.insts.items(.lhs)[cur];
        }
        v = cur;
        if (v >= f.insts.len) return null;
        const load = f.insts.get(v);
        const width = load.op.accessWidth();
        if (!load.op.isLoad() or width > 4 or load.ty != ty) return null;
        if (lane > ty.byteWidth() or lane + width > ty.byteWidth()) return null;
        const place = g.placeOf(load.lhs, load.rhs) orelse return null;
        return .{
            .lane = @intCast(lane),
            .width = width,
            .root = place.root,
            .other = place.other,
            .scale = place.scale,
            .at = place.at,
            .load = v,
            .own = v == direct and g.uses[v] == 1,
            .single_path = single_path,
            .block = g.blocks[v],
        };
    }

    const Place = struct {
        root: Id,
        other: Id = NONE,
        scale: u32 = 0,
        at: u64,
    };

    fn isWord(f: *const F, id: Id) bool {
        if (id >= f.insts.len) return false;
        const ty = f.insts.items(.ty)[id];
        return ty == .u64 or ty == .ptr;
    }

    /// Strips safe copies, reinterprets, and constant byte offsets without crossing exclusive/mutable borrows.
    fn knownBase(g: *const Gather, base: Id, offset: u64) ?struct { root: Id, at: u64 } {
        const f = g.f;
        var root = base;
        var at = offset;
        for (0..16) |_| {
            if (root >= f.insts.len) return null;
            const step = f.insts.get(root);
            switch (step.op) {
                .reinterpret => {
                    if (!isWord(f, root) or !isWord(f, step.lhs)) break;
                    root = step.lhs;
                },
                .copy => {
                    // Others may trust that only this borrow reaches the memory, so the wide load goes through it too.
                    // What nobody writes may be read through anyone.
                    if (ssa.Borrow.decode(step)) |borrow| if (borrow.exclusive or !borrow.frozen) break;
                    if (!isWord(f, root) or !isWord(f, step.lhs)) break;
                    root = step.lhs;
                },
                .add => if (g.constant(step.rhs)) |c| {
                    if (!isWord(f, root) or !isWord(f, step.lhs)) break;
                    at +%= c;
                    root = step.lhs;
                } else if (g.constant(step.lhs)) |c| {
                    if (!isWord(f, root) or !isWord(f, step.rhs)) break;
                    at +%= c;
                    root = step.rhs;
                } else break,
                .gep => {
                    const c = g.constant(step.rhs) orelse break;
                    if (!isWord(f, root) or !isWord(f, step.lhs)) break;
                    at +%= c *% step.aux;
                    root = step.lhs;
                },
                else => break,
            }
        }
        return .{ .root = root, .at = at };
    }

    fn placeOf(g: *const Gather, base: Id, offset: u32) ?Place {
        const outer = g.knownBase(base, offset) orelse return null;
        const f = g.f;
        const step = f.insts.get(outer.root);
        if ((step.op == .add or step.op == .gep) and isWord(f, outer.root)) {
            const scale: u32 = if (step.op == .add) 1 else step.aux;
            if (g.knownBase(step.lhs, 0)) |p0| {
                if (g.knownBase(step.rhs, 0)) |p1| {
                    var a_id = p0.root;
                    var b_id = p1.root;
                    if (scale == 1 and b_id < a_id) mem.swap(Id, &a_id, &b_id);
                    return .{
                        .root = a_id,
                        .other = b_id,
                        .scale = scale,
                        .at = outer.at +% p0.at +% p1.at *% scale,
                    };
                }
            }
        }
        return .{ .root = outer.root, .at = outer.at };
    }

    /// The parts that fill `size` bytes from that of `first` on, in the order of the lanes. Empty when they do not.
    fn run(g: *const Gather, first: usize, size: u8, turned: bool, out: *[8]u8) []const u8 {
        const head = g.parts[first];
        var n: usize = 0;
        var filled: u8 = 0;
        for (g.parts[first..g.len], first..) |p, i| {
            const lane = p.lane - head.lane;
            if (lane > filled or p.taken) return &.{};
            // Two parts with one lane are no load.
            if (lane < filled) return &.{};
            if (p.root != head.root or p.other != head.other or p.scale != head.scale or p.block != head.block) {
                return &.{};
            }
            const at = if (turned) head.at -% lane else head.at +% lane;
            if (p.at != at or turned and p.width != 1) return &.{};
            out[n] = @intCast(i);
            n += 1;
            filled += p.width;
            // A part that this function stored comes sooner from its store than a word that spans two stores.
            if (filled == size) {
                const ok_written = g.written[head.root] >= size and
                    (head.other == NONE or g.written[head.other] >= size);
                return if (n > 1 and ok_written and g.quiet(out[0..n]) != null) out[0..n] else &.{};
            }
            if (filled > size) return &.{};
        }
        return &.{};
    }

    /// Where the wide load goes: nothing between the loads writes or traps, and one of them goes away.
    fn quiet(g: *const Gather, parts: []const u8) ?struct { first: Id, last: Id } {
        var first: Id = NONE;
        var last: Id = 0;
        var gone = false;
        for (parts) |i| {
            first = @min(first, g.parts[i].load);
            last = @max(last, g.parts[i].load);
            gone = gone or g.parts[i].own;
        }
        if (!gone) return null;
        const ops = g.f.insts.items(.op);
        for (first..last) |k| {
            const op = ops[k];
            if (op.isSideEffecting()) return null;
            switch (op) {
                // Divisions, memory scans, and unrelated loads may trap before the later bytes are read.
                .udiv, .sdiv, .urem, .memchr, .peek128, .sfi_load8, .sfi_load64 => return null,
                .load8, .load16, .load32, .load64, .load128 => {
                    const part_of_word = for (parts) |idx| {
                        if (g.parts[idx].load == k) break true;
                    } else false;
                    if (!part_of_word) return null;
                },
                else => {},
            }
        }
        return .{ .first = first, .last = last };
    }
};

pub fn run(gpa: A, f: *F, scratch: A) !bool {
    const ops = f.insts.items(.op);
    if (mem.findScalar(ssa.Op, ops, .shl) == null) return false;
    var narrow: usize = 0;
    for (ops) |op| narrow += @intFromBool(op.isLoad() and op.accessWidth() <= 4);
    if (narrow < 2) return false;
    var arena = heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const a = arena.allocator();
    const blocks = try a.alloc(u32, ops.len);
    for (f.blocks.items, 0..) |b, k| @memset(blocks[b.inst_start..b.inst_end], @intCast(k));
    const uses = try a.alloc(u32, ops.len);
    @memset(uses, 0);
    const min_same_block_use = try a.alloc(Id, ops.len);
    @memset(min_same_block_use, NONE);
    // A join below another is no word of its own.
    const inner = try a.alloc(bool, ops.len);
    @memset(inner, false);
    const taken = try a.alloc(bool, ops.len);
    @memset(taken, false);
    const retired = try a.alloc(bool, ops.len);
    @memset(retired, false);
    const rpo_order = try a.alloc(u32, f.blocks.items.len);
    const rpo_num = try a.alloc(u32, f.blocks.items.len);
    const rpo_len = try ssa.computeRpo(a, f, rpo_order, rpo_num);
    for (ops, 0..) |op, i| {
        var inputs = f.operands(i);
        while (inputs.next()) |input| {
            if (input.value < ops.len) {
                uses[input.value] += 1;
                // Cross-block uses are already dominated by the definition's block; only same-block uses
                // constrain moving a replacement down to `span.last`.
                if (blocks[i] == blocks[input.value] and i < min_same_block_use[input.value]) {
                    min_same_block_use[input.value] = @intCast(i);
                }
                if (joins(op) and ops[input.value] == op and f.insts.items(.ty)[i] == f.insts.items(.ty)[input.value]) {
                    inner[input.value] = true;
                }
            }
        }
    }
    const written = try a.alloc(u8, ops.len);
    @memset(written, 16);
    const whole: Gather = .{
        .f = f,
        .uses = uses,
        .blocks = blocks,
        .written = written,
        .taken = taken,
        .retired = retired,
    };
    for (ops, 0..) |op, i| {
        if (op.isStore()) {
            const x = f.insts.get(i);
            const place = whole.placeOf(x.lhs, x.aux) orelse continue;
            if (place.root < ops.len and ops[place.root] == .stack_alloc) {
                written[place.root] = @min(written[place.root], op.accessWidth());
            }
            if (place.other != NONE and place.other < ops.len and ops[place.other] == .stack_alloc) {
                written[place.other] = @min(written[place.other], op.accessWidth());
            }
        }
    }
    var plan: Plan = .{ .a = a, .base = ops.len };
    // Visit reachable blocks in reverse RPO (dominated before dominating) and backwards within each block,
    // so an outer join always runs before any inner join it can absorb through shifts.
    var rpo_idx = rpo_len;
    while (rpo_idx != 0) {
        rpo_idx -= 1;
        const blk = f.blocks.items[rpo_order[rpo_idx]];
        var i: usize = blk.inst_end;
        while (i > blk.inst_start) {
            i -= 1;
            const op = ops[i];
            const ty = f.insts.items(.ty)[i];
            if (!joins(op) or ty != .u64 and ty != .u32 or inner[i] and uses[i] == 1 or taken[i]) continue;
            var g = whole;
            if (!g.split(@intCast(i), true) and !g.split(@intCast(i), false) or g.len < 2) continue;
            mem.sort(Part, g.parts[0..g.len], {}, Part.before);
            var words: [4]struct { lane: u8, value: Id } = undefined;
            var n: usize = 0;
            for ([_]u8{ 8, 4, 2 }) |size| {
                for (0..g.len) |first| {
                    if (g.parts[first].taken) continue;
                    var found: [8]u8 = undefined;
                    const turned, const parts = for ([_]bool{ false, true }) |turned| {
                        const parts = g.run(first, size, turned, &found);
                        if (parts.len != 0) break .{ turned, parts };
                    } else continue;
                    const low = g.parts[parts[if (turned) parts.len - 1 else 0]];
                    const low_inst = f.insts.get(low.load);
                    const lhs, const offset = if (low.other == NONE)
                        .{ low.root, math.cast(u32, low.at) orelse continue }
                    else
                        .{ low_inst.lhs, low_inst.rhs };
                    if (low.other != NONE and @as(u64, offset) + size > math.maxInt(u32)) continue;
                    const span = g.quiet(parts).?;
                    // Place at `first` when `lhs` already dominates it; otherwise at `last` (after `lhs`, before any
                    // later write). Only retire a narrow load if `stage_at` dominates all of its same-block uses, and
                    // require at least one narrow load to actually retire so we never add a redundant wide load.
                    const stage_at = if (lhs >= span.first and blocks[lhs] == blocks[span.first])
                        span.last
                    else
                        span.first;
                    const retires_any = for (parts) |k| {
                        const load_id = g.parts[k].load;
                        if (g.parts[k].own and (stage_at == span.first or stage_at <= min_same_block_use[load_id])) {
                            break true;
                        }
                    } else false;
                    if (!retires_any) continue;
                    for (parts) |k| g.parts[k].taken = true;
                    const wide = try plan.emit(.{ .op = switch (size) {
                        8 => .load64,
                        4 => .load32,
                        else => .load16,
                    }, .ty = ty, .lhs = lhs, .rhs = offset });
                    const value = if (turned) try turn(&plan, wide, ty, size) else wide;
                    try plan.stage(stage_at, .insert);
                    // A load stays even if nobody reads it, because it could fail. The wide one fails for all of these.
                    for (parts) |k| {
                        const load_id = g.parts[k].load;
                        if (g.parts[k].own and (stage_at == span.first or stage_at <= min_same_block_use[load_id])) {
                            assert(!retired[load_id]);
                            try plan.replace(load_id, wide);
                            retired[load_id] = true;
                            uses[load_id] = 0;
                        } else if (g.parts[k].single_path and uses[load_id] > 1) {
                            // Track released uses so adjacent sliding-window words can also retire shared byte loads.
                            uses[load_id] -= 1;
                        }
                    }
                    words[n] = .{ .lane = g.parts[first].lane, .value = value };
                    n += 1;
                }
            }
            if (n == 0) continue;
            taken[i] = true;
            for (g.below[0..g.passed]) |id| taken[id] = true;
            var word: Id = NONE;
            for (words[0..n]) |w| word = try join(&plan, op, word, if (w.lane == 0) w.value else try plan.emit(.{
                .op = .shl,
                .ty = ty,
                .lhs = w.value,
                .rhs = try plan.emit(ssa.Inst.makeConst(.u64, @as(u64, w.lane) * 8)),
            }), ty);
            for (g.parts[0..g.len]) |p| {
                if (!p.taken) {
                    assert(!retired[p.load]);
                    word = try join(&plan, op, word, if (p.lane == 0) p.load else try plan.emit(.{
                        .op = .shl,
                        .ty = ty,
                        .lhs = p.load,
                        .rhs = try plan.emit(ssa.Inst.makeConst(.u64, @as(u64, p.lane) * 8)),
                    }), ty);
                }
            }
            for (g.rest[0..g.others]) |id| word = try join(&plan, op, word, id, ty);
            // Where the wide load is the whole word, nothing is written here.
            if (plan.edits.getLast().end == plan.base + plan.code.items.len) {
                try plan.replace(@intCast(i), word);
            } else try plan.stage(@intCast(i), .replace);
        }
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(gpa, f);
    return true;
}

fn joins(op: ssa.Op) bool {
    return op == .bit_or or op == .bit_xor or op == .add;
}

fn join(plan: *Plan, op: ssa.Op, word: Id, more: Id, ty: ssa.IrType) !Id {
    return if (word == NONE) more else plan.emit(.{ .op = op, .ty = ty, .lhs = word, .rhs = more });
}

/// The exchange of halves that a back end has one instruction for.
fn turn(plan: *Plan, value: Id, ty: ssa.IrType, size: u8) !Id {
    var v = value;
    var by: u64 = 8;
    while (by < @as(u64, size) * 8) : (by *= 2) {
        const all: u64 = switch (size) {
            8 => math.maxInt(u64),
            4 => math.maxInt(u32),
            else => math.maxInt(u16),
        };
        const mask = try plan.emit(ssa.Inst.makeConst(.u64, all & @as(u64, switch (by) {
            8 => 0x00ff_00ff_00ff_00ff,
            16 => 0x0000_ffff_0000_ffff,
            else => 0xffff_ffff,
        })));
        const k = try plan.emit(ssa.Inst.makeConst(.u64, by));
        const down = try plan.emit(.{
            .op = .bit_and,
            .ty = ty,
            .lhs = try plan.emit(.{ .op = .lsr, .ty = ty, .lhs = v, .rhs = k }),
            .rhs = mask,
        });
        const up = try plan.emit(.{
            .op = .shl,
            .ty = ty,
            .lhs = try plan.emit(.{ .op = .bit_and, .ty = ty, .lhs = v, .rhs = mask }),
            .rhs = k,
        });
        v = try plan.emit(.{ .op = .bit_or, .ty = ty, .lhs = down, .rhs = up });
    }
    return v;
}

test "bytes side by side are one load, in either order, and not across a write or a gap" {
    const t = std.testing;
    const Case = struct {
        /// Where the byte of each lane lies. Null is a byte from elsewhere.
        at: []const ?u32,
        /// A write to the same memory before this lane is read.
        written: usize = 99,
        /// The byte of this lane is wanted by itself too.
        kept: usize = 99,
        join: ssa.Op = .bit_or,
        /// As a parser reads: what was read so far goes one byte up, and the next one joins it below.
        climbs: bool = false,
        /// Each half is a word before the two are joined.
        halves: bool = false,
        /// Each byte is read through a borrow of its own.
        borrowed: ?ssa.Borrow = null,
        /// How many loads of 1, 2, 4 and 8 bytes are left.
        left: [4]usize,
    };
    for ([_]Case{
        .{ .at = &.{ 1, 2, 3, 4 }, .left = .{ 0, 0, 1, 0 } },
        .{ .at = &.{ 1, 2, 3, 4, 5, 6 }, .left = .{ 0, 1, 1, 0 } },
        .{ .at = &.{ 8, 9, 10, 11, 12, 13, 14, 15 }, .left = .{ 0, 0, 0, 1 } },
        .{ .at = &.{ 5, 4, 3, 2 }, .left = .{ 0, 0, 1, 0 } },
        .{ .at = &.{ 9, 8, 7, 6, 5, 4, 3, 2 }, .left = .{ 0, 0, 0, 1 } },
        .{ .at = &.{ null, 3, 4, null }, .left = .{ 0, 1, 0, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .kept = 2, .left = .{ 1, 0, 1, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .borrowed = .{ .input = 0, .frozen = true }, .left = .{ 0, 0, 1, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .borrowed = .{ .input = 0, .exclusive = true }, .left = .{ 4, 0, 0, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .join = .add, .left = .{ 0, 0, 1, 0 } },
        .{ .at = &.{ null, 3, 4, null }, .join = .add, .left = .{ 0, 1, 0, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .join = .bit_xor, .left = .{ 0, 0, 1, 0 } },
        .{ .at = &.{ 1, 1 }, .join = .bit_xor, .left = .{ 1, 0, 0, 0 } },
        .{ .at = &.{ 4, 3, 2, 1 }, .climbs = true, .left = .{ 0, 0, 1, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .climbs = true, .left = .{ 0, 0, 1, 0 } },
        .{ .at = &.{ 1, 2, 3, 4, 5, 6, 7, 8 }, .climbs = true, .left = .{ 0, 0, 0, 1 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .halves = true, .left = .{ 0, 0, 1, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .halves = true, .written = 3, .left = .{ 2, 1, 0, 0 } },
        .{ .at = &.{ 1, 2, null, 4 }, .halves = true, .left = .{ 1, 1, 0, 0 } },
        // A gap, the same byte twice, two bytes the other way round, and a write in the middle.
        .{ .at = &.{ 1, 3, 5, 7 }, .left = .{ 4, 0, 0, 0 } },
        .{ .at = &.{ 1, 1 }, .left = .{ 1, 0, 0, 0 } },
        .{ .at = &.{ 2, 1 }, .left = .{ 0, 1, 0, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .written = 2, .left = .{ 0, 2, 0, 0 } },
        .{ .at = &.{ 1, 2, 3, 4 }, .written = 1, .left = .{ 2, 1, 0, 0 } },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "word", &.{ .ptr, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const other = try b.param(1);
        var word: Id = NONE;
        var sum = try b.constU64(0);
        var half: Id = NONE;
        for (0..case.at.len) |step| {
            const lane = if (case.climbs) case.at.len - 1 - step else step;
            const from = case.at[lane];
            if (lane == case.written) try b.store8(p, other, 3);
            // As a slice pattern has it: a reference to the byte, and then what is behind it.
            const byte = if (from) |at| byte: {
                if (at % 2 == 0 and case.borrowed == null) break :byte try b.load8(p, at);
                const here = try b.gep(p, try b.constU64(at), 1);
                break :byte try b.load8(if (case.borrowed != null) try b.know(here, .{ .nonzero = true }) else here, 0);
            } else other;
            if (lane == case.kept) sum = try b.add(sum, byte);
            if (case.climbs) {
                word = if (word == NONE)
                    byte
                else
                    try b.binop(case.join, .u64, try b.shl(word, try b.constU64(8)), byte);
                continue;
            }
            const middle = case.at.len / 2;
            const up = if (case.halves and lane >= middle) lane - middle else lane;
            const part = if (up == 0) byte else try b.shl(byte, try b.constU64(up * 8));
            if (case.halves and lane == middle) {
                half = word;
                word = NONE;
            }
            word = if (word == NONE) part else try b.binop(case.join, .u64, word, part);
        }
        if (case.halves) word = try b.binop(case.join, .u64, half, try b.shl(word, try b.constU64(case.at.len * 4)));
        // Two answers in one: a change of either shows.
        try b.ret(try b.add(try b.mul(sum, try b.constU64(0x1_0000_0001)), word));
        var f = try b.finish();
        if (case.borrowed) |x| {
            for (0..f.insts.len) |i| {
                if (ssa.Known.decode(f.insts.get(i)) == null) continue;
                f.insts.items(.rhs)[i] = @bitCast(x);
                f.insts.items(.aux)[i] = 1;
            }
        }
        const before = try answer(&f);
        const changed = try run(a, &f, a);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(before, try answer(&f));
        try t.expectEqual(case.left[1] + case.left[2] + case.left[3] != 0, changed);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(before, try answer(&f));
        var left: [4]usize = @splat(0);
        for (f.insts.items(.op)) |op| {
            if (op.isLoad()) {
                left[@ctz(op.accessWidth())] += 1;
            }
        }
        t.expectEqual(case.left, left) catch |err| {
            std.debug.print("{any}\n", .{case});
            return err;
        };
    }
}

/// What a function of one block gives for memory whose bytes all differ.
fn answer(f: *const F) !u64 {
    var bytes: [32]u8 = undefined;
    for (&bytes, 0..) |*x, i| x.* = @intCast(i * 7 + 129 & 255);
    var values: [256]u64 = @splat(0);
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        const l = if (x.lhs < i) values[x.lhs] else 0;
        const r = if (x.rhs < i) values[x.rhs] else 0;
        switch (x.op) {
            .block, .nop => {},
            .param => values[i] = if (x.aux == 0) 0 else 0x5e,
            .const_u64 => values[i] = x.constVal(),
            .copy => values[i] = l,
            .gep => values[i] = l + r * x.aux,
            .add => values[i] = l +% r,
            .mul => values[i] = l *% r,
            .shl => values[i] = l << @intCast(r),
            .lsr => values[i] = l >> @intCast(r),
            .bit_and => values[i] = l & r,
            .bit_or => values[i] = l | r,
            .bit_xor => values[i] = l ^ r,
            .store8 => bytes[l + x.aux] = @truncate(r),
            .load8, .load16, .load32, .load64 => values[i] = mem.readVarInt(
                u64,
                bytes[l + x.rhs ..][0..x.op.accessWidth()],
                .little,
            ),
            .ret => return l,
            else => return error.UnexpectedInstruction,
        }
    }
    return error.MissingReturn;
}

test "words read by bytes at p + k need no address but p" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "f", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    var words: [2]Id = undefined;
    for (&words, 0..) |*word, k| {
        for (0..4) |at| {
            const byte = try b.load8(try b.add(p, try b.constU64(4 * k + at)), 0);
            word.* = if (at == 0) byte else try b.bitOr(word.*, try b.shl(byte, try b.constU64(8 * at)));
        }
    }
    try b.ret(try b.mul(words[0], words[1]));
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const id = try m.addFunction(a, try b.finish());
    _ = try @import("driver.zig").optimizeModule(a, &m);
    const ops = m.functions.items[id].insts.items(.op);
    try t.expectEqual(2, mem.countScalar(ssa.Op, ops, .load32));
    for ([_]ssa.Op{ .load8, .add, .shl, .bit_or }) |op| try t.expectEqual(null, mem.findScalar(ssa.Op, ops, op));
}

test "gather coalesces indexed add/gep byte chains and sliding windows with differential interpreter proof" {
    const t = std.testing;
    const Case = enum {
        u16_add_idx,
        u16_gep_idx,
        u16_reversed_load_order,
        u16_sliding_window,
        u32_add_idx_chain,
        neg_intervening_store,
        neg_intervening_unrelated_load,
        neg_different_index,
        u16_shared_use_before_and_after,
    };
    const bytes = [_]u8{ 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        var b = try ssa.SsaBuilder.init(a, "idx_gather", &.{ .ptr, .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const idx = try b.param(1);
        const other = try b.param(2);
        const c1 = try b.constU64(1);
        const c3 = try b.constU64(3);
        const c8 = try b.constU64(8);
        const c16 = try b.constU64(16);
        const c24 = try b.constU64(24);
        const res = switch (case) {
            .u16_add_idx => blk: {
                const p0 = try b.add(p, idx);
                const p1 = try b.add(p, try b.add(idx, c1));
                const b0 = try b.load8(p0, 0);
                const b1 = try b.load8(p1, 0);
                break :blk try b.bitOr(b0, try b.shl(b1, c8));
            },
            .u16_gep_idx => blk: {
                const p0 = try b.gep(p, idx, 1);
                const p1 = try b.gep(p, try b.add(idx, c1), 1);
                const b0 = try b.load8(p0, 0);
                const b1 = try b.load8(p1, 0);
                break :blk try b.bitOr(try b.shl(b1, c8), b0);
            },
            .u16_reversed_load_order => blk: {
                const p1 = try b.add(p, try b.add(idx, c1));
                const b1 = try b.load8(p1, 0);
                const p0 = try b.add(p, idx);
                const b0 = try b.load8(p0, 0);
                break :blk try b.bitOr(b0, try b.shl(b1, c8));
            },
            .u16_sliding_window => blk: {
                const b0 = try b.load8(p, 0);
                const b1 = try b.load8(p, 1);
                const b2 = try b.load8(p, 2);
                const w0 = try b.bitOr(b0, try b.shl(b1, c8));
                const w1 = try b.bitOr(b1, try b.shl(b2, c8));
                break :blk try b.add(w0, w1);
            },
            .u32_add_idx_chain => blk: {
                const p0 = try b.add(p, idx);
                const p1 = try b.add(p, try b.add(idx, c1));
                const p3 = try b.add(p, try b.add(idx, c3));
                const b0 = try b.load8(p0, 0);
                const b1 = try b.load8(p1, 0);
                const b2 = try b.load8(p0, 2);
                const b3 = try b.load8(p3, 0);
                const lo = try b.bitOr(b0, try b.shl(b1, c8));
                const mid = try b.bitOr(lo, try b.shl(b2, c16));
                break :blk try b.bitOr(mid, try b.shl(b3, c24));
            },
            .neg_intervening_store => blk: {
                const p0 = try b.add(p, idx);
                const p1 = try b.add(p, try b.add(idx, c1));
                const b0 = try b.load8(p0, 0);
                try b.store8(p, other, 0);
                const b1 = try b.load8(p1, 0);
                break :blk try b.bitOr(b0, try b.shl(b1, c8));
            },
            .neg_intervening_unrelated_load => blk: {
                const p0 = try b.add(p, idx);
                const p1 = try b.add(p, try b.add(idx, c1));
                const b0 = try b.load8(p0, 0);
                const mid = try b.load8(p, 9);
                const b1 = try b.load8(p1, 0);
                break :blk try b.add(try b.bitOr(b0, try b.shl(b1, c8)), mid);
            },
            .neg_different_index => blk: {
                const p0 = try b.add(p, idx);
                const p1 = try b.add(p, try b.add(other, c1));
                const b0 = try b.load8(p0, 0);
                const b1 = try b.load8(p1, 0);
                break :blk try b.bitOr(b0, try b.shl(b1, c8));
            },
            .u16_shared_use_before_and_after => blk: {
                const p1 = try b.add(p, try b.add(idx, c1));
                const b1 = try b.load8(p1, 0);
                const early = try b.add(b1, c1);
                const p0 = try b.add(p, idx);
                const b0 = try b.load8(p0, 0);
                const w = try b.bitOr(b0, try b.shl(b1, c8));
                break :blk try b.add(try b.add(w, early), b1);
            },
        };
        try b.ret(res);
        var f = try b.finish();
        var orig = try f.clone(a);
        const should_gather = case != .neg_intervening_store and
            case != .neg_intervening_unrelated_load and
            case != .neg_different_index;
        try t.expectEqual(should_gather, try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        switch (case) {
            .u16_add_idx, .u16_gep_idx, .u16_reversed_load_order => {
                try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, ops, .load16));
                try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .load8));
            },
            .u16_shared_use_before_and_after => {
                try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, ops, .load16));
                try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, ops, .load8));
            },
            .u16_sliding_window => {
                try t.expectEqual(@as(usize, 2), mem.countScalar(ssa.Op, ops, .load16));
                try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .load8));
            },
            .u32_add_idx_chain => {
                try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, ops, .load32));
                try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .load8));
            },
            .neg_intervening_store, .neg_different_index => {
                try t.expectEqual(@as(usize, 2), mem.countScalar(ssa.Op, ops, .load8));
                try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .load16));
            },
            .neg_intervening_unrelated_load => {
                try t.expectEqual(@as(usize, 3), mem.countScalar(ssa.Op, ops, .load8));
                try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .load16));
            },
        }
        var interp0 = ssa.Interp.init(a, &m, .{});
        var interp1 = ssa.Interp.init(a, &m, .{});
        const s0 = try interp0.allocate(16, 8);
        const s1 = try interp1.allocate(16, 8);
        for (bytes, 0..) |byte, k| {
            try interp0.store(.{ .slot = s0 }, @intCast(k), 1, .{ .word = byte });
            try interp1.store(.{ .slot = s1 }, @intCast(k), 1, .{ .word = byte });
        }
        const r0 = try (try interp0.run(&orig, &.{ .{ .slot = s0 }, .{ .word = 2 }, .{ .word = 5 } })).bits();
        const r1 = try (try interp1.run(&f, &.{ .{ .slot = s1 }, .{ .word = 2 }, .{ .word = 5 } })).bits();
        try t.expectEqual(r0, r1);
    }
}

test "gather preserves dominance across branches when staging at last with cross-block uses" {
    const t = std.testing;
    // Run in both RPO and non-RPO block layout (where the dominated successor has smaller IDs than the def block).
    for ([_]bool{ false, true }) |non_rpo| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        var b = try ssa.SsaBuilder.init(a, "branch_gather", &.{ .ptr, .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const early_b = if (non_rpo) try b.createBlock() else NONE;
        const work_b = if (non_rpo) try b.createBlock() else entry;
        const then_b = if (non_rpo) early_b else try b.createBlock();
        const else_b = try b.createBlock();
        if (non_rpo) {
            b.switchToBlock(entry);
            try b.jump(work_b);
        }
        b.switchToBlock(work_b);
        const p = try b.param(0);
        const idx = try b.param(1);
        const flag = try b.param(2);
        const c1 = try b.constU64(1);
        const c8 = try b.constU64(8);
        // Reversed load order so `p0` is computed after `b1`, staging `load16` at `span.last`.
        // Putting `shl` and `bitOr` in `then_b` (which has smaller IDs than `work_b` under `non_rpo`)
        // ensures both owned narrow loads have their sole uses at instruction IDs < `stage_at`.
        const p1 = try b.add(p, try b.add(idx, c1));
        const b1 = try b.load8(p1, 0);
        const p0 = try b.add(p, idx);
        const b0 = try b.load8(p0, 0);
        try b.branch(flag, then_b, else_b);
        b.switchToBlock(then_b);
        const w = try b.bitOr(b0, try b.shl(b1, c8));
        try b.ret(w);
        b.switchToBlock(else_b);
        try b.ret(idx);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        var orig = try f.clone(a);
        try t.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        // Under non-RPO layout, `then_b`'s uses of `b0` and `b1` have IDs < `stage_at` in `work_b`,
        // yet `work_b` dominates `then_b`, so `min_same_block_use` allows both narrow loads to retire.
        try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, ops, .load16));
        try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .load8));
        for ([_]u64{ 0, 1 }) |cond| {
            var interp0 = ssa.Interp.init(a, &m, .{});
            var interp1 = ssa.Interp.init(a, &m, .{});
            const s0 = try interp0.allocate(16, 8);
            const s1 = try interp1.allocate(16, 8);
            for ([_]u8{ 0x10, 0x21, 0x32, 0x43, 0x54, 0x65 }, 0..) |byte, k| {
                try interp0.store(.{ .slot = s0 }, @intCast(k), 1, .{ .word = byte });
                try interp1.store(.{ .slot = s1 }, @intCast(k), 1, .{ .word = byte });
            }
            const r0 = try (try interp0.run(&orig, &.{ .{ .slot = s0 }, .{ .word = 2 }, .{ .word = cond } })).bits();
            const r1 = try (try interp1.run(&f, &.{ .{ .slot = s1 }, .{ .word = 2 }, .{ .word = cond } })).bits();
            try t.expectEqual(r0, r1);
        }
    }
}

test "from_be_bytes and from_le_bytes coalesce to one wide load and reverseBytes" {
    const t = std.testing;
    const bit_count = @import("bit_count.zig");
    const bytes = [_]u8{ 0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef };
    inline for (.{ u16, u32, u64 }) |Word| {
        for ([_]bool{ false, true }) |big_endian| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var b = try ssa.SsaBuilder.init(a, "bytes_word", &.{.ptr}, .u64);
            b.switchToBlock(try b.createBlock());
            const p = try b.param(0);
            const n_bytes: usize = @sizeOf(Word);
            var w = try b.load8(p, 0);
            for (1..n_bytes) |k| {
                const byte = try b.load8(p, @intCast(k));
                w = try b.bitOr(w, try b.shl(byte, try b.constU64(k * 8)));
            }
            var v = w;
            if (big_endian) {
                var by: u64 = 8;
                while (by < @bitSizeOf(Word)) : (by *= 2) {
                    const mask = try b.constU64(math.maxInt(Word) & @as(u64, switch (by) {
                        8 => 0x00ff_00ff_00ff_00ff,
                        16 => 0x0000_ffff_0000_ffff,
                        else => 0xffff_ffff,
                    }));
                    const k = try b.constU64(by);
                    v = try b.bitOr(try b.bitAnd(try b.lsr(v, k), mask), try b.shl(try b.bitAnd(v, mask), k));
                }
            }
            try b.ret(v);
            var f_orig = try b.finish();
            var m: ssa.Module = .{};
            const fid = try m.addFunction(a, try f_orig.clone(a));
            _ = try @import("driver.zig").optimizeModule(a, &m);
            const f = &m.functions.items[fid];
            try ssa.validateFunc(a, f, null);
            const ops = f.insts.items(.op);
            const want_load: ssa.Op = switch (n_bytes) {
                2 => .load16,
                4 => .load32,
                else => .load64,
            };
            try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, ops, want_load));
            try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .load8));
            const ret_val = f.insts.items(.lhs)[f.insts.len - 1];
            if (big_endian) {
                const src = bit_count.init(f).reverseBytes(ret_val, Word) orelse return error.TestUnexpectedResult;
                try t.expectEqual(want_load, ops[src]);
            } else {
                try t.expectEqual(want_load, ops[ret_val]);
            }
            var interp0 = ssa.Interp.init(a, &m, .{});
            var interp1 = ssa.Interp.init(a, &m, .{});
            const s0 = try interp0.allocate(16, 8);
            const s1 = try interp1.allocate(16, 8);
            for (bytes, 0..) |byte, k| {
                try interp0.store(.{ .slot = s0 }, @intCast(k), 1, .{ .word = byte });
                try interp1.store(.{ .slot = s1 }, @intCast(k), 1, .{ .word = byte });
            }
            const r0 = try (try interp0.run(&f_orig, &.{.{ .slot = s0 }})).bits();
            const r1 = try (try interp1.run(f, &.{.{ .slot = s1 }})).bits();
            try t.expectEqual(r0, r1);
        }
    }
}

test "gather visits outer joins before inner shifted joins in non-RPO block order" {
    const t = std.testing;
    const Case = enum {
        disjoint_shl32,
        adjacent_shl32,
        zero_shift_non_rpo,
        zero_shift_same_block,
    };
    const bytes = [_]u8{
        0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
        0x03, 0x00, 0x00, 0x00, 0xaa, 0xbb, 0xcc, 0xdd,
    };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        var b = try ssa.SsaBuilder.init(a, "non_rpo_deep", &.{.ptr}, .u64);
        const entry = try b.createBlock();
        const same_block = case == .zero_shift_same_block;
        // Place the consumer block at lower block and instruction IDs than the producer block.
        const pack_b = if (same_block) entry else try b.createBlock();
        const load_b = if (same_block) entry else try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        if (!same_block) {
            try b.jump(load_b);
            b.switchToBlock(load_b);
        }
        const c8 = try b.constU64(8);
        const c16 = try b.constU64(16);
        const c24 = try b.constU64(24);
        const zero_shift = case == .zero_shift_non_rpo or case == .zero_shift_same_block;
        const c_shift = try b.constU64(if (zero_shift) 0 else 32);
        const low_base: u32 = if (zero_shift) 8 else 0;
        const hi_base: u32 = switch (case) {
            .disjoint_shl32 => 8,
            .adjacent_shl32 => 4,
            .zero_shift_non_rpo, .zero_shift_same_block => 0,
        };
        const lo0 = try b.load8(p, low_base);
        const lo1 = try b.load8(p, low_base + 1);
        const lo2 = try b.load8(p, low_base + 2);
        const lo3 = try b.load8(p, low_base + 3);
        const lo = try b.bitOr(
            try b.bitOr(try b.bitOr(lo0, try b.shl(lo1, c8)), try b.shl(lo2, c16)),
            try b.shl(lo3, c24),
        );
        const hi0 = try b.load8(p, hi_base);
        const hi1 = try b.load8(p, hi_base + 1);
        const hi2 = try b.load8(p, hi_base + 2);
        const hi3 = try b.load8(p, hi_base + 3);
        const hi = try b.bitOr(
            try b.bitOr(try b.bitOr(hi0, try b.shl(hi1, c8)), try b.shl(hi2, c16)),
            try b.shl(hi3, c24),
        );
        const shifted = try b.shl(hi, c_shift);
        const outer_lhs = if (zero_shift) try b.shl(lo, try b.constU64(32)) else lo;
        if (!same_block) {
            try b.jump(pack_b);
            b.switchToBlock(pack_b);
        }
        try b.ret(try b.bitOr(outer_lhs, shifted));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        var orig = try f.clone(a);
        try t.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .load8));
        if (case == .adjacent_shl32) {
            try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, ops, .load64));
        } else {
            try t.expectEqual(@as(usize, 2), mem.countScalar(ssa.Op, ops, .load32));
        }
        var interp0 = ssa.Interp.init(a, &m, .{});
        var interp1 = ssa.Interp.init(a, &m, .{});
        const s0 = try interp0.allocate(16, 8);
        const s1 = try interp1.allocate(16, 8);
        for (bytes, 0..) |byte, k| {
            try interp0.store(.{ .slot = s0 }, @intCast(k), 1, .{ .word = byte });
            try interp1.store(.{ .slot = s1 }, @intCast(k), 1, .{ .word = byte });
        }
        const r0 = try (try interp0.run(&orig, &.{.{ .slot = s0 }})).bits();
        const r1 = try (try interp1.run(&f, &.{.{ .slot = s1 }})).bits();
        try t.expectEqual(r0, r1);
    }
}
