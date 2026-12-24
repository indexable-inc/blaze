//! Match a closed byte-search kernel before mutating any ID.
const ssa = @import("../ssa/mod.zig");
const F = ssa.Function;

fn constant(f: *const F, id: u32, n: u64) bool {
    const x = f.insts.get(id);
    return x.op == .const_u64 and x.constVal() == n;
}

// Whitelist every instruction, permitting local literals.
fn exact(f: *const F, b: u32, ids: []const u32) bool {
    const blk = f.blocks.items[b];
    var i: usize = 0;
    for (blk.inst_start + 1..blk.inst_end - 1) |v| {
        if (f.insts.items(.op)[v] == .const_u64) continue;
        if (i == ids.len or ids[i] != v) return false;
        i += 1;
    }
    return i == ids.len;
}

/// Cheap enough to check before cloning the function for target-specific lowering.
pub fn searchCandidate(f: *const F) bool {
    return f.blocks.items.len == 6 and f.insts.len <= 128;
}

pub fn run(f: *F) bool {
    return search(f, .bounded);
}
/// For backends that never speculate across the next page boundary.
pub fn runPageSafe(f: *F) bool {
    return search(f, .page_safe);
}

fn search(f: *F, access: enum { bounded, page_safe }) bool {
    const b = f.blocks.items;
    const s = &f.insts;
    if (!searchCandidate(f) or f.ret_type != .u64) return false;
    const start = b[0].inst_end - 1;
    const jump = s.get(start);
    if (jump.op != .jump or jump.aux == 0) return false;
    const h = jump.aux;
    const test_len = s.get(b[h].inst_end - 1);
    if (test_len.op != .branch) return false;
    const bound = s.get(test_len.lhs);
    if (bound.op != .cmp_ult or bound.rhs >= start) return false;
    const idx = bound.lhs;
    const phi = s.get(idx);
    if (phi.op != .phi or phi.ty != .u64 or phi.rhs != 2 or !exact(f, h, &.{ idx, test_len.lhs })) return false;
    const body = test_len.rhs;
    const miss = test_len.aux;
    const branch = s.get(b[body].inst_end - 1);
    if (branch.op != .branch) return false;
    const cmp = s.get(branch.lhs);
    if (cmp.op != .cmp_eq and cmp.op != .cmp_ne) return false;
    const hit = if (cmp.op == .cmp_eq) branch.rhs else branch.aux;
    const step = if (cmp.op == .cmp_eq) branch.aux else branch.rhs;
    var seen: u6 = 0;
    for ([_]u32{ 0, h, body, miss, hit, step }) |block| seen |= @as(u6, 1) << @intCast(block);
    if (seen != 63) return false;
    const back = s.get(b[step].inst_end - 1);
    if (back.op != .jump or back.aux != h) return false;
    const args = f.phiArgsOf(idx);
    const init = args[@intFromBool(args[0].block != 0)];
    const next = args[@intFromBool(args[0].block == 0)];
    if (init.block != 0 or !constant(f, init.value, 0) or next.block != step) return false;
    const add = s.get(next.value);
    if (add.op != .add or add.ty != .u64 or !exact(f, step, &.{next.value})) return false;
    if (add.lhs == idx) {
        if (!constant(f, add.rhs, 1)) return false;
    } else if (add.rhs != idx or !constant(f, add.lhs, 1)) return false;
    const left = cmp.lhs >= b[body].inst_start and s.items(.op)[cmp.lhs] == .load8;
    const load_id = if (left) cmp.lhs else cmp.rhs;
    const needle = if (left) cmp.rhs else cmp.lhs;
    const load = s.get(load_id);
    if (load.op != .load8 or load.rhs != 0 or !exact(f, body, &.{ load.lhs, load_id, branch.lhs })) return false;
    const addr = s.get(load.lhs);
    if (!(addr.op == .gep and addr.aux == 1 or addr.op == .add)) return false;
    const ptr = if (addr.rhs == idx) addr.lhs else if (addr.op == .add and addr.lhs == idx) addr.rhs else return false;
    if (ptr >= start) return false;
    if (access == .bounded) {
        const base = s.get(ptr);
        const size = if (base.op == .str_ptr) base.rhs else if (base.op == .stack_alloc) base.lhs else return false;
        const length = s.get(bound.rhs);
        if (length.op != .const_u64 or length.constVal() > size) return false;
    }
    const literal = s.get(needle);
    if (literal.op == .const_u64) {
        if (literal.constVal() > 255) return false;
    } else if (needle >= start) return false;
    const found = s.get(b[hit].inst_end - 1);
    const exhausted = s.get(b[miss].inst_end - 1);
    if (found.op != .ret or found.lhs != idx or !exact(f, hit, &.{})) return false;
    if (exhausted.op != .ret or exhausted.lhs == ssa.NONE or !exact(f, miss, &.{})) return false;
    const fallback = if (exhausted.lhs == idx) bound.rhs else exhausted.lhs;
    const sentinel = s.get(fallback);
    if (fallback >= start and sentinel.op != .const_u64) return false;
    // Reuse the dead loop slots. A dynamic needle above 255 cannot match
    // load8, but memchr truncates it, so select an empty range in that case.
    s.len = start;
    var len = bound.rhs;
    var key = needle;
    if (key >= start) {
        key = start;
        s.appendAssumeCapacity(literal);
    } else if (literal.op != .const_u64) {
        s.appendAssumeCapacity(ssa.Inst.makeConst(.u64, 255));
        s.appendAssumeCapacity(.{ .op = .cmp_ule, .ty = .i1, .lhs = key, .rhs = start });
        len = start + 2;
        s.appendAssumeCapacity(.{ .op = .select, .ty = .u64, .lhs = start + 1, .rhs = bound.rhs, .aux = init.value });
    }
    const pos: u32 = @intCast(s.len);
    s.appendAssumeCapacity(.{ .op = .memchr, .ty = .u64, .lhs = ptr, .rhs = key, .aux = len });
    var result = pos;
    if (sentinel.op != .const_u64 or sentinel.constVal() != 0xffff_ffff_ffff_ffff) {
        var other = fallback;
        if (other >= start) {
            other = pos + 1;
            s.appendAssumeCapacity(sentinel);
        }
        const ok: u32 = @intCast(s.len);
        s.appendAssumeCapacity(.{ .op = .cmp_ult, .ty = .i1, .lhs = pos, .rhs = len });
        result = ok + 1;
        s.appendAssumeCapacity(.{ .op = .select, .ty = .u64, .lhs = ok, .rhs = pos, .aux = other });
    }
    s.appendAssumeCapacity(.{ .op = .ret, .ty = .void, .lhs = result });
    f.blocks.items.len = 1;
    b[0] = .{ .inst_end = @intCast(s.len) };
    f.block_preds.clearRetainingCapacity();
    f.phi_incomings.clearRetainingCapacity();
    return true;
}

const loops = @import("loops.zig");
const std = @import("std");
const scev = @import("scev.zig");
const none = ssa.NONE;
const Builder = ssa.SsaBuilder;
const Allocator = std.mem.Allocator;
const Values = [96]u32;

const Operation = @import("../../base/laws.zig").Operation;
const Combine = enum {
    sum,
    product,
    bit_and,
    bit_or,
    bit_xor,
    min,
    max,
    ordered,

    fn operation(kind: Combine) ?Operation {
        return switch (kind) {
            .sum => .wrapping_add,
            .product => .wrapping_mul,
            .bit_and => .bit_and,
            .bit_or => .bit_or,
            .bit_xor => .bit_xor,
            .min => .minimum,
            .max => .maximum,
            .ordered => null,
        };
    }

    fn horizontal(kind: Combine, b: *Builder, sums: [2]u32) !u32 {
        const op: ssa.VectorOp = switch (kind) {
            .sum => .vadd_u64x2,
            .product => .vmul_u64x2,
            .bit_and => .vand128,
            .bit_or => .vor128,
            .bit_xor => .vxor128,
            .ordered, .min, .max => unreachable,
        };
        const joined = try b.vector(op, sums[0], sums[1], sums[0]);
        if (kind == .sum) return b.vector(.vsum_u64x2, joined, none, none);
        return kind.merge(b, try b.load64(joined, 0), try b.load64(joined, 8));
    }

    fn idempotent(kind: Combine) bool {
        return switch (kind) {
            .min, .max, .bit_or, .bit_and => true,
            .sum, .product, .bit_xor, .ordered => false,
        };
    }

    fn merge(kind: Combine, b: *Builder, a: u32, c: u32) !u32 {
        return switch (kind) {
            .sum => b.add(a, c),
            .product => b.mul(a, c),
            .bit_and => b.bitAnd(a, c),
            .bit_or => b.bitOr(a, c),
            .bit_xor => b.bitXor(a, c),
            .min => b.select(.u64, try b.cmp(.cmp_ult, a, c), a, c),
            .max => b.select(.u64, try b.cmp(.cmp_ult, a, c), c, a),
            .ordered => unreachable,
        };
    }
};

const Kernel = struct {
    pre: u32,
    iv: u32,
    bound: u32,
    trips: ?u64,
    body: ssa.BlockInfo,
    result: u32,
    acc: u32 = none,
    init: u32 = none,
    update: u32 = none,
    kind: Combine = .ordered,

    fn lanes(k: Kernel) usize {
        return if (k.acc == none) 0 else if (k.kind == .ordered) 1 else 4;
    }
};

fn uses(x: ssa.Inst, id: u32) usize {
    var inputs = x.directOperands();
    var count: usize = 0;
    while (inputs.next()) |use| count += @intFromBool(use.value == id);
    return count;
}

fn dependsOnAcc(f: *const F, body: ssa.BlockInfo, acc: u32, id: u32, depth: u8) bool {
    if (id == acc) return true;
    if (depth == 0 or id <= body.inst_start or id >= body.inst_end - 1) return false;
    var inputs = f.insts.get(id).directOperands();
    while (inputs.next()) |u| {
        if (dependsOnAcc(f, body, acc, u.value, depth - 1)) return true;
    }
    return false;
}

// Only split a dependency when the complete use chain is a monoid over
// wrapping words. In particular, fadd always keeps its scalar order.
fn combine(f: *const F, k: Kernel, refs: usize) Combine {
    const op = f.insts.get(k.update);
    if (op.ty != .u64) return .ordered;
    // An intermediate result escaping the recurrence makes order observable.
    for (k.body.inst_start + 1..k.body.inst_end - 1) |id| {
        if (uses(f.insts.get(id), k.update) != 0) return .ordered;
    }
    if (refs == 1 and uses(op, k.acc) == 1) {
        if (op.op == .add) return .sum;
        if (op.op == .mul) return .product;
        if (op.op == .bit_and) return .bit_and;
        if (op.op == .bit_or) return .bit_or;
        if (op.op == .bit_xor) return .bit_xor;
    }
    // Chained single-use additive updates `((acc + t1) + t2) + ...` are also associative sums.
    if (refs == 1 and op.op == .add and op.ty == .u64) {
        var cur: u32 = k.update;
        var depth: u8 = 0;
        while (depth < 8) : (depth += 1) {
            const x = f.insts.get(cur);
            if (x.op != .add or x.ty != .u64) break;
            if (x.lhs == k.acc or x.rhs == k.acc) {
                if (x.lhs != x.rhs) return .sum;
                break;
            }
            const lhs_dep = dependsOnAcc(f, k.body, k.acc, x.lhs, 8);
            const rhs_dep = dependsOnAcc(f, k.body, k.acc, x.rhs, 8);
            if (lhs_dep == rhs_dep) break;
            const prev = if (lhs_dep) x.lhs else x.rhs;
            // Ensure the intermediate sum is used ONLY by `cur` (not observed elsewhere).
            var ucount: usize = 0;
            for (k.body.inst_start + 1..k.body.inst_end - 1) |id| ucount += uses(f.insts.get(id), prev);
            if (ucount != 1) break;
            cur = prev;
        }
    }
    if (op.op != .select or refs != 2 or (op.rhs != k.acc and op.aux != k.acc)) return .ordered;
    const cmp = f.insts.get(op.lhs);
    if (cmp.op != .cmp_ult and cmp.op != .cmp_ule) return .ordered;
    // A reused comparison (e.g. a running-record flag stored to memory)
    // makes the intermediate scalar accumulator observable.
    for (k.body.inst_start + 1..k.body.inst_end - 1) |id| {
        if (id != k.update and uses(f.insts.get(id), op.lhs) != 0) return .ordered;
    }
    if (cmp.lhs == op.rhs and cmp.rhs == op.aux) return .min;
    if (cmp.lhs == op.aux and cmp.rhs == op.rhs) return .max;
    return .ordered;
}

fn matchLoop(f: *const F) ?Kernel {
    const blocks = f.blocks.items;
    if ((blocks.len != 4 and blocks.len != 5) or f.insts.len > @typeInfo(Values).array.len) return null;
    // Source lowering can split parameter definitions from loop initialization.
    const pre: u32 = @intCast(blocks.len - 4);
    if (pre != 0) {
        const jump = f.insts.get(blocks[0].inst_end - 1);
        if (jump.op != .jump or jump.aux != pre) return null;
    }
    const entry = blocks[pre].inst_end - 1;
    const start = f.insts.get(entry);
    if (start.op != .jump or start.aux == 0) return null;
    const h = start.aux;
    const loop = scev.analyze(f, h) orelse return null;
    if (h <= pre or loop.pre != pre or loop.init >= entry or loop.bound >= entry) return null;
    if (loop.body == h or loop.exit == h or loop.body <= pre or loop.exit <= pre or loop.exit == loop.body) return null;
    const exit = blocks[loop.exit];
    const ret = f.insts.get(exit.inst_end - 1);
    if (ret.op != .ret or exit.inst_end - exit.inst_start != 2) return null;
    for (blocks[0 .. pre + 1]) |block| {
        for (block.inst_start + 1..block.inst_end - 1) |id| {
            const x = f.insts.get(id);
            if (x.op == .copy and x.lhs < id and x.rhs != none) continue;
            if (x.op != .param and x.op != .const_u64 and x.op != .bit_and) return null;
        }
    }
    var k = matchKernel(f, h, loop) orelse return null;
    if (k.acc != none and k.init >= entry) return null;
    if (ret.lhs != none and ret.lhs >= entry and ret.lhs != k.acc and ret.lhs != k.iv) return null;
    k.result = ret.lhs;
    return k;
}

const max_kernel = 26;

fn matchKernel(f: *const F, h: u32, loop: scev.Loop) ?Kernel {
    const blocks = f.blocks.items;
    const body = blocks[loop.body];
    const pre = loop.pre;
    if (loop.body != loop.latch or loop.stride != 1 or loop.predicate != .cmp_ult or
        !constant(f, loop.init, 0) or body.inst_end - body.inst_start > max_kernel or
        body.preds_len != 1 or f.terminator(pre).op != .jump) return null;
    if (f.insts.items(.ty)[loop.bound] != .u64) return null;
    const trips = loop.trips(f);
    if (trips) |n| if (n < 4) return null;
    const header = blocks[h];
    if (loop.bound >= header.inst_start and loop.bound < header.inst_end) return null;
    const br = f.insts.get(header.inst_end - 1);
    if (br.lhs != header.inst_end - 2 or br.rhs != loop.body) return null;
    var k = Kernel{ .pre = pre, .iv = loop.iv, .bound = loop.bound, .trips = trips, .body = body, .result = none };
    for (header.inst_start + 1..br.lhs) |id| {
        if (id == k.iv) continue;
        const phi = f.insts.get(id);
        if (k.acc != none or phi.op != .phi or (phi.ty != .u64 and phi.ty != .f64) or phi.rhs != 2) return null;
        k.acc = @intCast(id);
        for (f.phiArgsOf(id)) |arg| {
            if (arg.block == pre) k.init = arg.value;
            if (arg.block == loop.body) k.update = arg.value;
        }
        if (k.init == none or k.update <= body.inst_start or k.update >= body.inst_end - 1) return null;
    }
    var refs: usize = 0;
    var store = false;
    for (body.inst_start + 1..body.inst_end - 1) |id| {
        const x = f.insts.get(id);
        switch (x.op) {
            .store8, .store16, .store32, .store64 => store = true,
            .load8, .load16, .load32, .load64 => if (x.ty != .u64) return null,
            .gep, .const_u64, .select, .reinterpret => {},
            else => if (!x.op.isBinary()) return null,
        }
        if (k.acc != none) refs += uses(x, k.acc);
        // The condition itself is true on entry but is not cloned.
        if (uses(x, br.lhs) != 0) return null;
    }
    if (k.acc != none) {
        const kind = combine(f, k, refs);
        if (kind.operation()) |op| {
            if (op.unordered().permitsRewrite()) k.kind = kind;
        }
    } else if (!store) return null;
    return k;
}

// Keep memory operations in original iteration order even if src and dst
// partially overlap. Independent addresses can still issue in parallel.
fn iteration(b: *Builder, f: *const F, k: Kernel, ids: *Values) !void {
    for (k.body.inst_start + 1..k.body.inst_end - 1) |id| {
        const x = f.insts.get(id);
        ids[id] = switch (x.op) {
            .const_u64 => try b.constTyped(x.ty, x.constVal()),
            .reinterpret => try b.reinterpret(ids[x.lhs], x.ty),
            .gep => try b.gep(ids[x.lhs], ids[x.rhs], x.aux),
            .select => try b.select(x.ty, ids[x.lhs], ids[x.rhs], ids[x.aux]),
            inline .load8, .load16, .load32, .load64 => |op| try @field(Builder, @tagName(op))(b, ids[x.lhs], x.rhs),
            inline .store8, .store16, .store32, .store64 => |op| blk: {
                try @field(Builder, @tagName(op))(b, ids[x.lhs], ids[x.rhs], x.aux);
                break :blk none;
            },
            else => try b.binop(x.op, x.ty, ids[x.lhs], ids[x.rhs]),
        };
    }
}

// A packet covers two words, four u32s, eight u16s or sixteen bytes.
// Narrow stores permit only operations that commute with truncation.
// Never contract or reassociate scalar FP.
const Packet = struct {
    size: u32 = 8,
    // Stable IDs stay in the source. Index the body by relative position
    // and retain only referenced inputs (at most two per body operation).
    first: u32,
    end: u32,
    live: [3 * max_kernel]u32 = @splat(none),
    slots: [3 * max_kernel]u32 = @splat(none),
    count: usize = max_kernel,
    bases: [max_kernel]u32 = @splat(none),
    sums: [2]u32 = @splat(none),
    step: u32 = none,

    fn find(p: *const Packet, id: u32) ?usize {
        if (id >= p.first and id < p.end) return id - p.first;
        const index = std.mem.findScalar(u32, p.live[max_kernel..p.count], id) orelse return null;
        return max_kernel + index;
    }

    fn mark(p: *Packet, id: u32) void {
        const i = p.find(id) orelse p.count;
        p.live[i] = id;
        if (i == p.count) p.count += 1;
    }

    fn slot(p: *Packet, id: u32) *u32 {
        return &p.slots[p.find(id).?];
    }

    fn input(f: *const F, id: u32) bool {
        const x = f.insts.get(id);
        return x.op == .param or ssa.Borrow.decode(x) != null;
    }

    // Keep canonical addresses in the plan. A failed match cannot change
    // either the original scalar tail or another use of its pointer.
    fn address(p: *Packet, f: *const F, k: Kernel, ptr: u32, width: u8) ?u32 {
        if (ptr <= p.first or ptr >= p.end) return null;
        const x = f.insts.get(ptr);
        const base = switch (x.op) {
            .gep => if (x.rhs == k.iv and x.aux == width) x.lhs else return null,
            .add => blk: {
                if (x.ty != .u64) return null;
                const left = input(f, x.lhs);
                if (!scaledIndex(f, if (left) x.rhs else x.lhs, k.iv, width)) return null;
                break :blk if (left) x.lhs else x.rhs;
            },
            else => return null,
        };
        if (!input(f, base)) return null;
        p.bases[ptr - p.first] = base;
        return base;
    }

    fn match(f: *const F, k: Kernel) ?Packet {
        if (k.acc != none and (k.kind == .ordered or k.kind == .min or k.kind == .max)) return null;
        var p = Packet{ .first = k.body.inst_start, .end = k.body.inst_end };
        var target = none;
        var reads: [max_kernel]u32 = undefined;
        var count: usize = 0;
        const lo = k.body.inst_start + 1;
        const hi = k.body.inst_end - 1;
        for (lo..hi) |id| {
            const x = f.insts.get(id);
            switch (x.op) {
                .const_u64 => {},
                .gep => {
                    if (x.rhs != k.iv or !input(f, x.lhs)) return null;
                },
                .load64, .load32, .load16, .load8, .store64, .store32, .store16, .store8 => {
                    const store = x.op.isStore();
                    if ((if (store) x.aux else x.rhs) != 0) return null;
                    const width = x.op.accessWidth();
                    if (x.lhs >= id or ((count != 0 or target != none) and p.size != width)) return null;
                    const param = p.address(f, k, x.lhs, width) orelse return null;
                    p.size = width;
                    if (store) {
                        if (target != none or k.acc != none) return null;
                        target = param;
                        p.mark(x.rhs);
                    } else {
                        reads[count] = param;
                        count += 1;
                    }
                },
                // Canonicalizing a scaled address can leave an unused shift.
                // The backwards walk still rejects shifts reaching stored data.
                .shl, .add, .sub, .mul, .bit_xor, .bit_and, .bit_or, .fadd, .reinterpret => {},
                else => return null,
            }
        }
        if (target != none) {
            if (k.acc != none) return null;
            // Same-base accesses use exactly the same element. Every other
            // load must be proven independent from the store.
            for (reads[0..count]) |base| {
                if (base == target or f.separate(target, base)) continue;
                const x = f.insts.get(base);
                const y = f.insts.get(target);
                if (x.op != .param or y.op != .param or x.aux != y.aux) return null; // overlap
            }
        } else {
            if (p.size != 8 or k.update == none) return null;
            p.mark(k.update);
        }
        var id = hi;
        while (id > lo) {
            id -= 1;
            if (p.live[id - p.first] == none) {
                const op = f.insts.items(.op)[id];
                if (op.accessWidth() != 0 and !op.isStore()) return null;
                continue;
            }
            if (p.bases[id - p.first] != none) return null;
            const x = f.insts.get(id);
            switch (x.op) {
                .load64, .load32, .load16, .load8, .const_u64 => {},
                .reinterpret => {
                    // A scalar load carries its bits in a word. The packet
                    // already has that layout when the float fills one lane.
                    const from = f.insts.items(.ty)[x.lhs];
                    const float = if (from == .u64) x.ty else if (x.ty == .u64) from else return null;
                    if (!float.isFloat() or float.byteWidth() != p.size) return null;
                    p.mark(x.lhs);
                },
                .add, .sub, .mul, .bit_xor, .bit_and, .bit_or, .fadd => {
                    if (x.op == .fadd and x.ty.byteWidth() != p.size) return null;
                    if (x.op == .mul and p.size == 1) return null;
                    p.mark(x.lhs);
                    p.mark(x.rhs);
                },
                else => return null,
            }
        }
        // All integer data operations above commute with truncation to
        // the store width. Addresses and loop control keep the full index.
        if (k.trips) |n| if (n < p.batch()) return null;
        return p;
    }

    fn batch(p: *const Packet) u32 {
        return @max(4, 16 / p.size);
    }

    // During a splice the builder owns the original instruction columns.
    // Resolve through the builder each time because appending can relocate them.
    const Source = union(enum) {
        direct: *const Builder,
        copied: struct { f: *const F, ids: *const Values },

        fn get(s: Source, id: usize) ssa.Inst {
            return switch (s) {
                .direct => |b| b.insts.get(id),
                .copied => |c| c.f.insts.get(id),
            };
        }

        fn value(s: Source, id: u32) u32 {
            return switch (s) {
                .direct => id,
                .copied => |c| c.ids[id],
            };
        }
    };

    fn laneAdd(p: *const Packet) ssa.VectorOp {
        return switch (p.size) {
            1 => .vadd_u8x16,
            2 => .vadd_u16x8,
            4 => .vadd_u32x4,
            8 => .vadd_u64x2,
            else => unreachable,
        };
    }

    fn prepare(p: *Packet, b: *Builder, src: Source, k: Kernel, zero: u32) !void {
        for (p.live[0..p.count], 0..) |id, i| {
            if (id == none or id == k.acc or id == k.update) continue;
            const dest = try b.stackAlloc(16, 16);
            p.slots[i] = dest;
            const x = src.get(id);
            const invariant = id != k.iv and i >= max_kernel;
            if (x.op == .const_u64 or invariant) {
                const value = if (invariant) src.value(id) else try b.constTyped(x.ty, x.constVal());
                // Replicate the truncated scalar to fill a word once outside the loop.
                const lane = switch (p.size) {
                    1 => try b.mul(try b.bitAnd(value, try b.constU64(255)), try b.constU64(0x01010101)),
                    2 => try b.mul(try b.bitAnd(value, try b.constU64(65535)), try b.constU64(0x00010001)),
                    else => value,
                };
                _ = try b.vector(if (p.size == 8) .vsplat64 else .vsplat32, lane, none, dest);
            }
        }
        if (p.find(k.iv) != null) {
            const dest = p.slot(k.iv).*;
            var stride: u64 = 2;
            if (p.size == 8) {
                _ = try b.vector(.viota64, zero, none, dest);
            } else {
                const half: u32 = 8 / p.size;
                var low: u64 = 0;
                var high: u64 = 0;
                stride = 0;
                for (0..half) |i| {
                    const shift: u6 = @intCast(8 * i * p.size);
                    low |= @as(u64, i) << shift;
                    high |= @as(u64, i + half) << shift;
                    stride |= @as(u64, 2 * half) << shift;
                }
                try b.store64(dest, try b.constU64(low), 0);
                try b.store64(dest, try b.constU64(high), 8);
            }
            p.step = try b.vector(.vsplat64, try b.constU64(stride), none, try b.stackAlloc(16, 16));
        }
        if (k.acc != none) {
            const identity = if (k.kind == .product) try b.constU64(1) else if (k.kind == .bit_and) try b.constU64(std.math.maxInt(u64)) else zero;
            for (&p.sums) |*s| s.* = try b.vector(.vsplat64, identity, none, try b.stackAlloc(16, 16));
        }
    }

    fn emit(p: *Packet, b: *Builder, src: Source, k: Kernel, index: u32, lane: usize) !void {
        var addresses: [max_kernel]u32 = undefined;
        if (k.acc != none) {
            p.slot(k.acc).* = p.sums[lane];
            p.slot(k.update).* = p.sums[lane];
        }

        for (k.body.inst_start + 1..k.body.inst_end - 1) |id| {
            const x = src.get(id);
            const offset = id - p.first;
            const base = p.bases[offset];
            if (base != none) {
                addresses[offset] = try b.gep(src.value(base), index, p.size);
                continue;
            }
            switch (x.op) {
                .store64, .store32, .store16, .store8 => _ = try b.vector(.vstore128, p.slot(x.rhs).*, addresses[x.lhs - p.first], none),
                .load64, .load32, .load16, .load8 => _ = try b.vector(.vload128, addresses[x.lhs - p.first], none, p.slots[offset]),
                .const_u64 => {},
                else => {
                    if (p.live[offset] == none) continue;
                    if (x.op == .reinterpret) {
                        p.slots[offset] = p.slot(x.lhs).*;
                        continue;
                    }
                    const op: ssa.VectorOp = switch (x.op) {
                        .add => p.laneAdd(),
                        .sub => switch (p.size) {
                            1 => .vsub_u8x16,
                            2 => .vsub_u16x8,
                            4 => .vsub_u32x4,
                            8 => .vsub_u64x2,
                            else => unreachable,
                        },
                        .bit_or => .vor128,
                        .mul => switch (p.size) {
                            2 => .vmul_u16x8,
                            4 => .vmla_u32x4,
                            8 => .vmul_u64x2,
                            else => unreachable,
                        },
                        .fadd => if (p.size == 4) .vadd_f32x4 else .vadd_f64x2,
                        .bit_xor => .vxor128,
                        .bit_and => .vand128,
                        else => unreachable,
                    };
                    if (op == .vmla_u32x4) _ = try b.vector(.vxor128, p.slot(x.lhs).*, p.slot(x.lhs).*, p.slots[offset]);
                    _ = try b.vector(op, p.slot(x.lhs).*, p.slot(x.rhs).*, p.slots[offset]);
                },
            }
        }
        if (p.find(k.iv) != null) _ = try b.vector(p.laneAdd(), p.slot(k.iv).*, p.step, p.slot(k.iv).*);
    }
};

// Separate the low bits of a word expression from its aligned base.
// For i divisible by width, F(i+j) = high(F(i)) + low(F(j)) for
// bitwise operations and 0 <= j < width. Expand the product in Z/2^64.
const Product = struct {
    const width = 16;
    const Factor = struct {
        op: ssa.Op,
        mask: u64,

        fn match(f: *const F, id: u32, iv: u32) ?Factor {
            const x = f.insts.get(id);
            if (x.ty != .u64 or (x.op != .bit_and and x.op != .bit_xor)) return null;
            const c = if (x.lhs == iv) x.rhs else if (x.rhs == iv) x.lhs else return null;
            if (f.insts.items(.op)[c] != .const_u64) return null;
            return .{ .op = x.op, .mask = f.constValueAt(c) };
        }

        fn low(x: Factor, j: u64) u64 {
            return (if (x.op == .bit_and) j & x.mask else j ^ x.mask) & (width - 1);
        }

        fn high(x: Factor, b: *Builder, i: u32) !u32 {
            return b.binop(x.op, .u64, i, try b.constU64(x.mask & ~@as(u64, width - 1)));
        }
    };
    left: Factor,
    right: Factor,

    fn emit(p: Product, b: *Builder, i: u32) !u32 {
        var l: u64 = 0;
        var r: u64 = 0;
        var cross: u64 = 0;
        for (0..width) |j| {
            const a = p.left.low(j);
            const c = p.right.low(j);
            l += a;
            r += c;
            cross += a * c;
        }
        const x = try p.left.high(b, i);
        const y = try p.right.high(b, i);
        const sum_x = try b.add(try b.mul(x, try b.constU64(width)), try b.constU64(l));
        return b.add(try b.mul(sum_x, y), try b.add(try b.mul(x, try b.constU64(r)), try b.constU64(cross)));
    }
};

// Only replace pure reductions. In particular never skip a load, store,
// or an unrelated potentially trapping division.
fn summand(f: *const F, k: Kernel) ?ssa.Inst {
    if (k.kind != .sum or k.result != k.acc) return null;
    const add = f.insts.get(k.update);
    const id = if (add.lhs == k.acc) add.rhs else add.lhs;
    const term = f.insts.get(id);
    if (term.ty != .u64) return null;
    for (k.body.inst_start + 1..k.body.inst_end - 1) |v| {
        if (v == id) continue;
        switch (f.insts.items(.op)[v]) {
            .const_u64, .add, .bit_and, .bit_xor => {},
            else => return null,
        }
    }
    return term;
}

fn build(a: Allocator, f: *const F, k: Kernel, plan: ?Packet) !F {
    var b = try Builder.define(a, f.name, f.signature());
    b.attrs = f.attrs;
    defer b.deinit();
    var prev = try b.createBlock();
    b.switchToBlock(prev);
    try b.sealBlock(prev);
    var ids: Values = undefined;
    for (1..f.blocks.items[k.pre].inst_end - 1) |id| {
        const x = f.insts.get(id);
        if (x.op == .jump or x.op == .block) continue;
        ids[id] = switch (x.op) {
            .param => try b.param(@intCast(x.aux)),
            // Independence was checked on scoped copies. The emitted
            // packet and ordered tail use the original caller addresses.
            .copy => ids[x.lhs],
            .bit_and => try b.binop(.bit_and, x.ty, ids[x.lhs], ids[x.rhs]),
            .const_u64 => try b.constTyped(x.ty, x.constVal()),
            else => unreachable,
        };
    }
    const zero = try b.constU64(0);
    var product: ?Product = null;
    if (summand(f, k)) |term| {
        if (term.op == .mul) {
            if (Product.Factor.match(f, term.lhs, k.iv)) |left| {
                if (Product.Factor.match(f, term.rhs, k.iv)) |right| product = .{ .left = left, .right = right };
            }
        }
        if (term.op == .udiv and term.lhs == k.iv and f.insts.items(.op)[term.rhs] == .const_u64) {
            const d = f.constValueAt(term.rhs);
            if (d != 0 and d % 2 == 0) {
                // q complete groups plus the remainder give q*(n - (d/2)*(q+1)).
                const n = ids[k.bound];
                const q = try b.udiv(n, try b.constU64(d));
                const offset = try b.mul(try b.constU64(d / 2), try b.add(q, try b.constU64(1)));
                try b.ret(try b.add(ids[k.init], try b.mul(q, try b.sub(n, offset))));
                return b.finish();
            }
        }
    }
    var packet = if (product == null) plan else null;
    const src = Packet.Source{ .copied = .{ .f = f, .ids = &ids } };
    if (packet) |*p| try p.prepare(&b, src, k, zero);
    var index = zero;
    const batch: u64 = if (product != null) Product.width else if (packet) |*p| p.batch() else 4;
    const complete = if (k.trips) |n| n % batch == 0 else false;
    const limit = if (complete) ids[k.bound] else try b.bitAnd(ids[k.bound], try b.constU64(~(batch - 1)));
    const step = try b.constU64(batch);
    var steps: [4]u32 = undefined;
    for (&steps, 0..) |*s, i| s.* = try b.constU64(i);
    var acc: [4]u32 = @splat(zero);
    if (k.acc != none) {
        acc[0] = ids[k.init];
        if (k.kind.idempotent()) acc = @splat(ids[k.init]);
        if (k.kind == .product) @memset(acc[1..], steps[1]);
    }
    for ([_]bool{ true, false }) |wide| {
        if (!wide and complete) break;
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        const lanes = if (wide and packet != null) 0 else if (wide and product == null) k.lanes() else @min(k.lanes(), 1);
        try b.writeVar(0, prev, index);
        for (0..lanes) |j| try b.writeVar(@intCast(j + 1), prev, acc[j]);
        try b.jump(head);
        b.switchToBlock(head);
        index = try b.readVar(0, head);
        for (0..lanes) |j| acc[j] = try b.readVar(@intCast(j + 1), head);
        try b.branch(try b.cmp(.cmp_ult, index, if (wide) limit else ids[k.bound]), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        var next = acc;
        const width: usize = if (wide) 4 else 1;
        if (wide and product != null) {
            next[0] = try b.add(acc[0], try product.?.emit(&b, index));
        } else if (wide and packet != null) {
            const p = &packet.?;
            try p.emit(&b, src, k, index, 0);
            if (p.size == 8) try p.emit(&b, src, k, try b.add(index, steps[2]), 1);
        } else for (0..width) |j| {
            ids[k.iv] = if (j == 0) index else try b.add(index, steps[j]);
            const lane = if (lanes == 4) j else 0;
            if (k.acc != none) ids[k.acc] = next[lane];
            try iteration(&b, f, k, &ids);
            if (k.acc != none) next[lane] = ids[k.update];
        }
        try b.writeVar(0, body, try b.add(index, if (wide) step else steps[1]));
        for (0..lanes) |j| try b.writeVar(@intCast(j + 1), body, next[j]);
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.sealBlock(done);
        if (wide and packet != null and k.acc != none) {
            acc[0] = try k.kind.merge(&b, acc[0], try k.kind.horizontal(&b, packet.?.sums));
        }
        if (lanes == 4) acc[0] = try k.kind.merge(&b, try k.kind.merge(&b, acc[0], acc[1]), try k.kind.merge(&b, acc[2], acc[3]));
        prev = done;
    }
    ids[k.iv] = index;
    if (k.acc != none) ids[k.acc] = acc[0];
    try b.ret(if (k.result == none) null else ids[k.result]);
    return b.finish();
}

// A map needs an entry, a header, a body and an exit. One that checks its index has a check and a failure as well.
// Skip local arrays: Packet only handles addresses based on parameters.
pub fn mayMapElements(f: *const F) bool {
    const edges = f.phi_incomings.items.len;
    if (edges < 2 or edges % 2 != 0 or edges > 14 or f.blocks.items.len < 4) return false;
    // Charge for guards before fusion. matchLoop bounds the final packet.
    if (f.insts.len > @typeInfo(Values).array.len / 2 * @max(2, edges / 2)) return false;
    const ops = f.insts.items(.op);
    if (std.mem.findScalar(ssa.Op, ops, .stack_alloc) != null) return false;
    inline for (.{ .{ ssa.Op.load8, ssa.Op.store8 }, .{ ssa.Op.load16, ssa.Op.store16 }, .{ ssa.Op.load32, ssa.Op.store32 }, .{ ssa.Op.load64, ssa.Op.store64 } }) |pair| {
        if (std.mem.findScalar(ssa.Op, ops, pair[1]) != null and std.mem.findScalar(ssa.Op, ops, pair[0]) != null) return true;
    }
    return false;
}

// Rust lowers indexing to base + index * element_size. After strength
// reduction the scale is a shift. Strided or offset indexes stay scalar.
pub fn scaledIndex(f: *const F, id: u32, iv: u32, width: u8) bool {
    if (width == 1) return id == iv;
    const x = f.insts.get(id);
    if (x.ty != .u64) return false;
    if (x.op == .shl) return x.lhs == iv and constant(f, x.rhs, @ctz(width));
    if (x.op == .mul) return (x.lhs == iv and constant(f, x.rhs, width)) or (x.rhs == iv and constant(f, x.lhs, width));
    return false;
}

test "autovec rejects an index scaled for a different element width" {
    const a = std.testing.allocator;
    for ([_]ssa.Op{ .mul, .shl }) |op| {
        for ([_]u8{ 2, 4, 8 }) |scale| {
            var b = try Builder.init(a, "offset", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const index = try b.param(0);
            const factor = try b.constU64(if (op == .mul) scale else @ctz(scale));
            try b.ret(try b.binop(op, .u64, index, factor));
            var f = try b.finish();
            defer f.deinit(a);
            const offset = f.terminator(0).lhs;
            for ([_]u8{ 1, 2, 4, 8 }) |width| {
                try std.testing.expectEqual(scale == width, scaledIndex(&f, offset, f.insts.items(.lhs)[offset], width));
            }
        }
    }
}

const Inner = struct {
    fn swapColumns(dst: *F, builder: *Builder) void {
        std.mem.swap(@TypeOf(dst.insts), &dst.insts, &builder.insts);
        std.mem.swap(@TypeOf(dst.call_args), &dst.call_args, &builder.call_args);
    }

    // Append a vector prefix, leaving the original CFG and all its uses
    // intact. The old header executes even for a zero-length scalar tail.
    fn splice(a: Allocator, f: *F, h: u32, loop: scev.Loop, k: Kernel, p: *Packet) !void {
        const setup: u32 = @intCast(f.blocks.items.len);
        const head = setup + 1;
        const body = setup + 2;
        try f.blocks.ensureUnusedCapacity(a, 3);
        try f.phi_incomings.ensureUnusedCapacity(a, 2);
        try f.block_preds.ensureUnusedCapacity(a, 4);
        var b = try Builder.define(a, f.name, f.signature());
        defer b.deinit();
        b.switchToBlock(try b.createBlock());

        const start: u32 = @intCast(f.insts.len);
        const args = f.call_args.items.len;
        // Borrow the caller's columns while emitting the three new blocks.
        // Nothing reaches them until every allocation has succeeded.
        swapColumns(f, &b);
        errdefer {
            swapColumns(f, &b);
            f.insts.len = start;
            f.call_args.items.len = args;
        }
        try b.insts.append(a, .{ .op = .block, .ty = .void, .aux = setup });
        const src = Packet.Source{ .direct = &b };
        try p.prepare(&b, src, k, loop.init);
        const lanes: u64 = 16 / p.size;
        const step = try b.constU64(lanes);
        const limit = try b.bitAnd(loop.bound, try b.constU64(~(lanes - 1)));
        try b.insts.append(a, .{ .op = .jump, .ty = .void, .aux = head });
        const test_start: u32 = @intCast(b.insts.len);
        try b.insts.append(a, .{ .op = .block, .ty = .void, .aux = head });
        const i = test_start + 1;
        try b.insts.append(a, .{ .op = .phi, .ty = .u64, .lhs = @intCast(f.phi_incomings.items.len), .rhs = 2, .aux = head });
        const cond = try b.cmp(.cmp_ult, i, limit);
        try b.insts.append(a, .{ .op = .branch, .ty = .void, .lhs = cond, .rhs = body, .aux = h });
        const body_start: u32 = @intCast(b.insts.len);
        try b.insts.append(a, .{ .op = .block, .ty = .void, .aux = body });
        try p.emit(&b, src, k, i, 0);
        const next = try b.add(i, step);
        try b.insts.append(a, .{ .op = .jump, .ty = .void, .aux = head });
        swapColumns(f, &b);

        const pred: u32 = @intCast(f.block_preds.items.len);
        f.block_preds.appendSliceAssumeCapacity(&.{ loop.pre, setup, body, head });
        f.blocks.appendAssumeCapacity(.{ .inst_start = start, .inst_end = test_start, .preds_start = pred, .preds_len = 1 });
        f.blocks.appendAssumeCapacity(.{ .inst_start = test_start, .inst_end = body_start, .preds_start = pred + 1, .preds_len = 2 });
        f.blocks.appendAssumeCapacity(.{ .inst_start = body_start, .inst_end = @intCast(f.insts.len), .preds_start = pred + 3, .preds_len = 1 });
        f.phi_incomings.appendAssumeCapacity(.{ .block = setup, .value = loop.init });
        f.phi_incomings.appendAssumeCapacity(.{ .block = body, .value = next });
        f.insts.items(.aux)[f.blocks.items[loop.pre].inst_end - 1] = setup;
        const first = f.insts.items(.lhs)[loop.iv];
        const incoming = first + @as(u32, @intFromBool(f.phi_incomings.items[first].block != loop.pre));
        f.phi_incomings.items[incoming] = .{ .block = head, .value = i };
        const old = f.blocks.items[h].preds_start;
        const edge = old + @as(u32, @intFromBool(f.block_preds.items[old] != loop.pre));
        f.block_preds.items[edge] = head;
    }
};

fn innerMap(a: Allocator, f: *F, scratch: Allocator) !bool {
    if (f.blocks.items.len < 6) return false;
    for (1..f.blocks.items.len) |idx| {
        const loop = scev.analyze(f, @intCast(idx)) orelse continue;
        if (loop.body != loop.latch) continue;
        const b = f.blocks.items[loop.body];
        for (f.insts.items(.op)[b.inst_start..b.inst_end]) |op| {
            if (op.isStore()) break;
        } else continue;
        break;
    } else return false;

    var d = try ssa.computeDominators(scratch, f);
    defer d.deinit(scratch);
    const tree = try @import("loop_tree.zig").build(scratch, f, &d);
    defer scratch.free(tree);
    // Adjacent top-level maps must reach fusion before either is widened.
    var roots: usize = 0;
    for (tree) |node| roots += @intFromBool(node.header and node.parent == none);
    var pos = d.rpo_order.len;
    while (pos > 1) {
        pos -= 1;
        const h = d.rpo_order[pos];
        if (!tree[h].header or (tree[h].parent == none and roots > 1)) continue;
        const loop = scev.analyze(f, h) orelse continue;
        if (tree[loop.latch].parent != h or !d.dominates(loop.pre, h)) continue;
        const k = matchKernel(f, h, loop) orelse continue;
        if (k.acc != none) continue;
        var p = Packet.match(f, k) orelse continue;
        Inner.splice(a, f, h, loop, k, &p) catch |err| switch (err) {
            error.InvalidNeonOperands => unreachable,
            error.OutOfMemory => return error.OutOfMemory,
        };
        return true;
    }
    return false;
}

// The caller owns a disposable copy. Only publish it after the entire
// address and alias proof succeeds.
pub fn elementMap(a: Allocator, f: *F) !bool {
    const cfg = @import("cfg.zig");
    _ = try cfg.simplify(a, f, a, null);
    if (try scev.run(a, f, a)) {
        _ = try @import("pipeline.zig").optimizeFuncDev(a, f);
        _ = try cfg.simplify(a, f, a, null);
    }
    _ = try @import("fusion.zig").run(a, f);
    const k = matchLoop(f) orelse return innerMap(a, f, a);
    if (k.acc != none) return false;
    const plan = Packet.match(f, k) orelse return false;
    var out = try build(a, f, k, plan);
    out.profile_count = f.profile_count;
    out.inheritInputs(f);
    f.* = out;
    return true;
}

const max_embedded_body = 112;
const max_embedded_unrolls = 8;

const EmbeddedUnroll = struct {
    pre: u32,
    header: u32,
    body: u32,
    exit: u32,
    iv: u32,
    bound: u32,
    bound_const: ?u64 = null,
    acc: u32,
    acc_ty: ssa.IrType,
    init_acc: u32,
    update: u32,
    aux_iv: u32 = none,
    aux_init: u32 = none,
    aux_step: u64 = 0,
    kind: Combine,

    fn lanes(k: EmbeddedUnroll) usize {
        return if (k.kind == .ordered) 1 else 4;
    }
};

fn matchEmbeddedUnroll(f: *const F, loop: loops.Counted) ?EmbeddedUnroll {
    const body = f.blocks.items[loop.body];
    if (body.inst_end - body.inst_start > max_embedded_body + 2) return null;
    if (loop.bound_const) |n| if (n < 4) return null;
    if (@import("reductions.zig").matchesEmbeddedLoop(f, loop)) return null;
    const h = loop.header;
    const acc = loop.acc;
    const acc_ty = loop.acc_ty;
    const init_acc = loop.init_acc;
    const update = loop.update;
    const bound_const = loop.bound_const;
    var refs: usize = 0;
    for (body.inst_start + 1..body.inst_end - 1) |id| {
        const x = f.insts.get(id);
        switch (x.op) {
            .const_u64, .str_ptr, .fn_ptr, .global_addr, .extern_addr, .thread_addr => {},
            .gep, .select, .copy, .load8, .load16, .load32, .load64 => {},
            .reinterpret, .float_resize, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => {},
            .sdiv => {
                if (x.rhs >= f.insts.len or f.insts.items(.op)[x.rhs] != .const_u64) return null;
                const d = f.constValueAt(x.rhs);
                if (d == 0 or d == std.math.maxInt(u64)) return null;
            },
            .udiv, .urem => {
                if (x.rhs >= f.insts.len or f.insts.items(.op)[x.rhs] != .const_u64 or f.constValueAt(x.rhs) == 0) return null;
            },
            else => if (!x.op.isBinary()) return null,
        }
        var inputs = x.directOperands();
        while (inputs.next()) |use| {
            const value = use.value;
            if (value == acc) refs += 1;
            if (value == acc or value == loop.iv or (loop.aux_iv != none and value == loop.aux_iv) or (value > body.inst_start and value < id)) continue;
            if (loop.invariant(value)) continue;
            if (value >= f.insts.len or loop.defs[value] != h or f.insts.items(.op)[value] != .const_u64) return null;
        }
    }

    if (loop.hasExternalUse(f)) return null;

    const k_view: Kernel = .{
        .pre = loop.pre,
        .iv = loop.iv,
        .bound = loop.bound,
        .trips = loop.bound_const,
        .body = body,
        .result = none,
        .acc = acc,
        .init = init_acc,
        .update = update,
    };
    const kind = if (acc_ty == .u64) combine(f, k_view, refs) else .ordered;
    return .{
        .pre = loop.pre,
        .header = h,
        .body = loop.body,
        .exit = loop.exit,
        .iv = loop.iv,
        .bound = loop.bound,
        .bound_const = bound_const,
        .acc = acc,
        .acc_ty = acc_ty,
        .init_acc = init_acc,
        .update = update,
        .aux_iv = loop.aux_iv,
        .aux_init = loop.aux_init,
        .aux_step = loop.aux_step,
        .kind = kind,
    };
}

fn mergeMonoid(e: *loops.Emitter, kind: Combine, lhs: u32, rhs: u32) Allocator.Error!u32 {
    return switch (kind) {
        .sum => e.binop(.add, .u64, lhs, rhs),
        .product => e.binop(.mul, .u64, lhs, rhs),
        .bit_xor => e.binop(.bit_xor, .u64, lhs, rhs),
        .bit_or => e.binop(.bit_or, .u64, lhs, rhs),
        .bit_and => e.binop(.bit_and, .u64, lhs, rhs),
        .min => blk: {
            const c = try e.binop(.cmp_ult, .i1, lhs, rhs);
            break :blk e.append(.{ .op = .select, .ty = .u64, .lhs = c, .rhs = lhs, .aux = rhs });
        },
        .max => blk: {
            const c = try e.binop(.cmp_ult, .i1, lhs, rhs);
            break :blk e.append(.{ .op = .select, .ty = .u64, .lhs = c, .rhs = rhs, .aux = lhs });
        },
        .ordered => unreachable,
    };
}

fn mapOperand(e: *loops.Emitter, id: u32, body_start: u32, body_end: u32, header_start: u32, header_end: u32, iv: u32, cur_iv: u32, aux_iv: u32, cur_aux: u32, acc: u32, cur_acc: u32, local: []const u32) Allocator.Error!u32 {
    if (id == iv) return cur_iv;
    if (aux_iv != none and id == aux_iv) return cur_aux;
    if (id == acc) return cur_acc;
    if (id > body_start and id < body_end) {
        std.debug.assert(local[id - body_start] != none);
        return local[id - body_start];
    }
    if (id > header_start and id < header_end) {
        const lit = e.f.insts.get(id);
        std.debug.assert(lit.op == .const_u64);
        return e.append(lit);
    }
    return id;
}

fn cloneBody(e: *loops.Emitter, k: EmbeddedUnroll, cur_iv: u32, cur_aux: u32, cur_acc: u32, peel_term: u32, peel_inner: u32) Allocator.Error!u32 {
    const body = e.f.blocks.items[k.body];
    const header = e.f.blocks.items[k.header];
    var local: [max_embedded_body + 2]u32 = @splat(none);
    for (body.inst_start + 1..body.inst_end - 1) |id| {
        var x = e.f.insts.get(id);
        var inputs = x.directOperands();
        while (inputs.next()) |use| {
            const raw = if (id == k.update and peel_term != none and use.value == peel_term) peel_inner else use.value;
            use.setDirect(&x, try mapOperand(e, raw, body.inst_start, body.inst_end, header.inst_start, header.inst_end, k.iv, cur_iv, k.aux_iv, cur_aux, k.acc, cur_acc, &local));
        }
        local[id - body.inst_start] = try e.append(x);
    }
    const updated = local[k.update - body.inst_start];
    std.debug.assert(updated != none);
    return updated;
}
fn spliceEmbeddedUnroll(a: Allocator, f: *F, scratch: Allocator, k: EmbeddedUnroll) Allocator.Error!void {
    var out = try f.clone(a);
    errdefer out.deinit(a);
    const setup: u32 = @intCast(out.blocks.items.len);
    const wide_head = setup + 1;
    const wide_body = setup + 2;
    const wide_done = setup + 3;
    const tail_head = setup + 4;
    const tail_body = setup + 5;
    const tail_done = setup + 6;
    var e: loops.Emitter = .{ .a = a, .f = &out };

    // For wrapping u64 sum reductions `acc += inner + C` (constant C), peel `+ C`
    // out of the loop body and add `bound * C` once in `setup`.
    var peel_term: u32 = none;
    var peel_inner: u32 = none;
    var peel_const: u64 = 0;
    if (k.kind == .sum) {
        const binfo = out.blocks.items[k.body];
        const upd = out.insts.get(k.update);
        if (upd.op == .add and upd.ty == .u64) {
            const term = if (upd.lhs == k.acc) upd.rhs else if (upd.rhs == k.acc) upd.lhs else none;
            if (term != none and term > binfo.inst_start and term < binfo.inst_end) {
                const ti = out.insts.get(term);
                if (ti.op == .add and ti.ty == .u64) {
                    if (ti.rhs < out.insts.len and out.insts.items(.op)[ti.rhs] == .const_u64) {
                        peel_term = term;
                        peel_inner = ti.lhs;
                        peel_const = out.insts.get(ti.rhs).constVal();
                    } else if (ti.lhs < out.insts.len and out.insts.items(.op)[ti.lhs] == .const_u64) {
                        peel_term = term;
                        peel_inner = ti.rhs;
                        peel_const = out.insts.get(ti.lhs).constVal();
                    }
                }
            }
        }
    }

    // Setup block: compute aligned 4x bound and constants.
    const setup_start = try e.beginBlock(setup);
    const bound_val = if (k.bound_const) |c| try e.constU64(c) else k.bound;
    const init_acc0 = if (peel_term != none and peel_const != 0) blk: {
        const bias = if (peel_const == 1) bound_val else try e.binop(.mul, .u64, bound_val, try e.constU64(peel_const));
        break :blk try e.binop(.add, .u64, k.init_acc, bias);
    } else k.init_acc;
    const zero = try e.constU64(0);
    const one = try e.constU64(1);
    const two = try e.constU64(2);
    const three = try e.constU64(3);
    const four = try e.constU64(4);
    const aux_step_c = if (k.aux_iv != none) try e.constU64(k.aux_step) else none;
    const aux_step4_c = if (k.aux_iv != none) try e.constU64(k.aux_step *% 4) else none;
    const steps = [4]u32{ zero, one, two, three };
    const limit = try e.binop(.bit_and, .u64, bound_val, try e.constU64(~@as(u64, 3)));
    _ = try e.append(.{ .op = .jump, .ty = .void, .aux = wide_head });
    try e.finishBlock(setup_start);

    // Wide 4x loop header.
    const wide_head_start = try e.beginBlock(wide_head);
    const iv_w = try e.phi2(wide_head, .u64, setup, zero);
    const aux_w = if (k.aux_iv != none) try e.phi2(wide_head, .u64, setup, k.aux_init) else null;
    const lanes = k.lanes();
    var acc_w: [4]u32 = @splat(none);
    var acc_w_slots: [4]u32 = @splat(none);
    for (0..lanes) |j| {
        const init_lane = if (j == 0) init_acc0 else if (k.kind.idempotent()) k.init_acc else if (k.kind == .product) one else zero;
        const p = try e.phi2(wide_head, k.acc_ty, setup, init_lane);
        acc_w[j] = p.id;
        acc_w_slots[j] = p.back_slot;
    }
    const cond_w = try e.binop(.cmp_ult, .i1, iv_w.id, limit);
    _ = try e.append(.{ .op = .branch, .ty = .void, .lhs = cond_w, .rhs = wide_body, .aux = wide_done });
    try e.finishBlock(wide_head_start);

    // Wide 4x loop body.
    const wide_body_start = try e.beginBlock(wide_body);
    var cur_acc = acc_w;
    var cur_aux: u32 = if (aux_w) |aw| aw.id else none;
    for (0..4) |j| {
        const cur_iv = if (j == 0) iv_w.id else try e.binop(.add, .u64, iv_w.id, steps[j]);
        if (j > 0 and cur_aux != none) cur_aux = try e.binop(.add, .u64, cur_aux, aux_step_c);
        const lane = if (lanes == 4) j else 0;
        cur_acc[lane] = try cloneBody(&e, k, cur_iv, cur_aux, cur_acc[lane], peel_term, peel_inner);
    }
    const iv_w_next = try e.binop(.add, .u64, iv_w.id, four);
    out.phi_incomings.items[iv_w.back_slot] = .{ .block = wide_body, .value = iv_w_next };
    if (aux_w) |aw| {
        const aux_w_next = try e.binop(.add, .u64, aw.id, aux_step4_c);
        out.phi_incomings.items[aw.back_slot] = .{ .block = wide_body, .value = aux_w_next };
    }
    for (0..lanes) |j| {
        out.phi_incomings.items[acc_w_slots[j]] = .{ .block = wide_body, .value = cur_acc[j] };
    }
    _ = try e.append(.{ .op = .jump, .ty = .void, .aux = wide_head });
    try e.finishBlock(wide_body_start);

    // Wide done: merge the 4 independent accumulators.
    const wide_done_start = try e.beginBlock(wide_done);
    const merged = if (lanes == 4)
        try mergeMonoid(&e, k.kind, try mergeMonoid(&e, k.kind, acc_w[0], acc_w[1]), try mergeMonoid(&e, k.kind, acc_w[2], acc_w[3]))
    else
        acc_w[0];
    _ = try e.append(.{ .op = .jump, .ty = .void, .aux = tail_head });
    try e.finishBlock(wide_done_start);

    // Scalar tail loop header.
    const tail_head_start = try e.beginBlock(tail_head);
    const iv_t = try e.phi2(tail_head, .u64, wide_done, iv_w.id);
    const aux_t = if (aux_w) |aw| try e.phi2(tail_head, .u64, wide_done, aw.id) else null;
    const acc_t = try e.phi2(tail_head, k.acc_ty, wide_done, merged);
    const cond_t = try e.binop(.cmp_ult, .i1, iv_t.id, bound_val);
    _ = try e.append(.{ .op = .branch, .ty = .void, .lhs = cond_t, .rhs = tail_body, .aux = tail_done });
    try e.finishBlock(tail_head_start);

    // Scalar tail loop body.
    const tail_body_start = try e.beginBlock(tail_body);
    const acc_t_next = try cloneBody(&e, k, iv_t.id, if (aux_t) |at| at.id else none, acc_t.id, peel_term, peel_inner);
    const iv_t_next = try e.binop(.add, .u64, iv_t.id, one);
    out.phi_incomings.items[iv_t.back_slot] = .{ .block = tail_body, .value = iv_t_next };
    if (aux_t) |at| {
        const aux_t_next = try e.binop(.add, .u64, at.id, aux_step_c);
        out.phi_incomings.items[at.back_slot] = .{ .block = tail_body, .value = aux_t_next };
    }
    out.phi_incomings.items[acc_t.back_slot] = .{ .block = tail_body, .value = acc_t_next };
    _ = try e.append(.{ .op = .jump, .ty = .void, .aux = tail_head });
    try e.finishBlock(tail_body_start);

    // Tail done -> original exit.
    const tail_done_start = try e.beginBlock(tail_done);
    _ = try e.append(.{ .op = .jump, .ty = .void, .aux = k.exit });
    try e.finishBlock(tail_done_start);

    loops.redirect(&out, .{ .pre = k.pre, .header = k.header, .body = k.body, .exit = k.exit, .acc = k.acc, .index = k.iv }, setup, tail_done, acc_t.id, iv_t.id);
    const removed = try @import("cfg.zig").simplify(a, &out, scratch, null);
    std.debug.assert(removed);
    f.deinit(a);
    f.* = out;
}

fn unrollOneEmbedded(a: Allocator, f: *F, scratch: Allocator) Allocator.Error!bool {
    if (f.blocks.items.len < 4 or f.phi_incomings.items.len < 4) return false;
    for (1..f.blocks.items.len) |idx| {
        const loop = scev.analyze(f, @intCast(idx)) orelse continue;
        if (loop.body == loop.latch and loop.stride == 1 and
            (loop.predicate == .cmp_ult or loop.predicate == .cmp_ne) and
            constant(f, loop.init, 0)) break;
    } else return false;

    var facts = try loops.Facts.init(scratch, f);
    defer facts.deinit(scratch);
    const d = &facts.doms;
    const tree = try @import("loop_tree.zig").build(scratch, f, d);
    defer scratch.free(tree);

    var pos = d.rpo_order.len;
    while (pos > 1) {
        pos -= 1;
        const h = d.rpo_order[pos];
        if (!tree[h].header) continue;
        const loop = loops.counted(f, h, d, facts.defs) orelse continue;
        if (tree[loop.body].parent != h) continue;
        const k = matchEmbeddedUnroll(f, loop) orelse continue;
        try spliceEmbeddedUnroll(a, f, scratch, k);
        return true;
    }
    return false;
}

fn embeddedUnroll(a: Allocator, f: *F, scratch: Allocator) Allocator.Error!bool {
    var changed = false;
    for (0..max_embedded_unrolls) |_| {
        if (!try unrollOneEmbedded(a, f, scratch)) break;
        changed = true;
    }
    return changed;
}

pub fn unroll(a: Allocator, f: *F, scratch: Allocator) !bool {
    // Both matchers require an induction phi with two incoming edges.
    if (f.phi_incomings.items.len < 2) return false;
    const k = matchLoop(f) orelse {
        var changed = false;
        if (try innerMap(a, f, scratch)) changed = true;
        if (try @import("periodic.zig").run(a, f, scratch)) changed = true;
        if (try embeddedUnroll(a, f, scratch)) changed = true;
        return changed;
    };
    // Native AArch64 lowers these intact kernels to 128-bit NEON. Shared
    // SSA cannot contain native-only syscalls (also used by SFI and x86).
    if (try @import("reductions.zig").matches(scratch, f)) return false;
    var tmp = build(scratch, f, k, Packet.match(f, k)) catch |err| switch (err) {
        // Its operand counts are fixed, and its variables are words.
        error.InvalidNeonOperands, error.VariableChangesType => unreachable,
        error.OutOfMemory => return error.OutOfMemory,
    };
    defer tmp.deinit(scratch);
    var out = try tmp.clone(a);
    out.profile_count = f.profile_count;
    out.inheritInputs(f);
    f.deinit(a);
    f.* = out;
    return true;
}

// Small bounded oracle for this test's two arrays, with pointers measured
// in bytes. The second array can overlap the first by one element.
pub fn executeLoop(f: *const F, n: usize, dst: usize, mem: *[64]u64) !u64 {
    var vals: [256]u64 = undefined;
    var vec: [256][2]u64 = undefined;
    const words: *[128]u32 = @ptrCast(mem);
    const halves: *[256]u16 = @ptrCast(mem);
    const bytes = std.mem.asBytes(mem);
    var block: u32 = 0;
    var pred: u32 = none;
    const args = [_]u64{ 0, dst * 8, n };
    for (0..256) |_| {
        const info = f.blocks.items[block];
        const old = block;
        for (info.inst_start + 1..info.inst_end) |id| {
            const x = f.insts.get(id);
            vals[id] = switch (x.op) {
                .stack_alloc => id,
                .vector => blk: {
                    const op = ssa.VectorOp.decode(x.aux) orelse return error.BadTestOp;
                    const a = f.callArgsOf(id);
                    const d = a[a.len - 1];
                    switch (op) {
                        .viota64 => vec[d] = .{ vals[a[0]], vals[a[0]] + 1 },
                        .vsplat32 => vec[d] = @bitCast(@as([4]u32, @splat(@truncate(vals[a[0]])))),
                        .vadd_u8x16, .vsub_u8x16 => {
                            const l: @Vector(16, u8) = @bitCast(vec[a[0]]);
                            const r: @Vector(16, u8) = @bitCast(vec[a[1]]);
                            vec[d] = @bitCast(if (op == .vadd_u8x16) l +% r else l -% r);
                        },
                        .vmul_u16x8, .vadd_u16x8, .vsub_u16x8 => {
                            const l: @Vector(8, u16) = @bitCast(vec[a[0]]);
                            const r: @Vector(8, u16) = @bitCast(vec[a[1]]);
                            vec[d] = @bitCast(if (op == .vmul_u16x8) l *% r else if (op == .vsub_u16x8) l -% r else l +% r);
                        },
                        .vmla_u32x4, .vadd_u32x4, .vsub_u32x4 => {
                            const l: @Vector(4, u32) = @bitCast(vec[a[0]]);
                            const r: @Vector(4, u32) = @bitCast(vec[a[1]]);
                            vec[d] = @bitCast(if (op == .vmla_u32x4) l *% r +% @as(@Vector(4, u32), @bitCast(vec[d])) else if (op == .vsub_u32x4) l -% r else l +% r);
                        },
                        .vsplat64 => vec[d] = @splat(vals[a[0]]),
                        .vload128 => vec[d] = mem[vals[a[0]] / 8 ..][0..2].*,
                        .vstore128 => mem[vals[d] / 8 ..][0..2].* = vec[a[0]],
                        .vsum_u64x2 => break :blk vec[a[0]][0] +% vec[a[0]][1],
                        .vadd_u64x2, .vsub_u64x2, .vmul_u64x2, .vxor128, .vand128, .vor128 => {
                            for (0..2) |i| {
                                const l = vec[a[0]][i];
                                const r = vec[a[1]][i];
                                vec[d][i] = switch (op) {
                                    .vadd_u64x2 => l +% r,
                                    .vsub_u64x2 => l -% r,
                                    .vor128 => l | r,
                                    .vmul_u64x2 => l *% r,
                                    .vxor128 => l ^ r,
                                    .vand128 => l & r,
                                    else => unreachable,
                                };
                            }
                        },
                        else => return error.BadTestOp,
                    }
                    continue;
                },
                .param => args[x.aux],
                .copy => vals[x.lhs],
                .const_u64 => x.constVal(),
                .reinterpret => vals[x.lhs],
                .phi => blk: {
                    for (f.phiArgsOf(id)) |arg| if (arg.block == pred) break :blk vals[arg.value];
                    return error.BadPred;
                },
                .add => vals[x.lhs] +% vals[x.rhs],
                .sub => vals[x.lhs] -% vals[x.rhs],
                .udiv => vals[x.lhs] / vals[x.rhs],
                .shl => vals[x.lhs] << @as(u6, @truncate(vals[x.rhs])),
                .fmul => @bitCast(@as(f64, @bitCast(vals[x.lhs])) * @as(f64, @bitCast(vals[x.rhs]))),
                .fadd => @bitCast(@as(f64, @bitCast(vals[x.lhs])) + @as(f64, @bitCast(vals[x.rhs]))),
                .mul => vals[x.lhs] *% vals[x.rhs],
                .bit_xor => vals[x.lhs] ^ vals[x.rhs],
                .bit_and => vals[x.lhs] & vals[x.rhs],
                .bit_or => vals[x.lhs] | vals[x.rhs],
                .cmp_ule => @intFromBool(vals[x.lhs] <= vals[x.rhs]),
                .cmp_ult => @intFromBool(vals[x.lhs] < vals[x.rhs]),
                .select => if (vals[x.lhs] != 0) vals[x.rhs] else vals[x.aux],
                .gep => vals[x.lhs] + vals[x.rhs] * x.aux,
                .load8 => bytes[vals[x.lhs] + x.rhs],
                .store8 => {
                    bytes[vals[x.lhs] + x.aux] = @truncate(vals[x.rhs]);
                    continue;
                },
                .load16 => halves[(vals[x.lhs] + x.rhs) / 2],
                .store16 => {
                    halves[(vals[x.lhs] + x.aux) / 2] = @truncate(vals[x.rhs]);
                    continue;
                },
                .load32 => words[(vals[x.lhs] + x.rhs) / 4],
                .store32 => {
                    words[(vals[x.lhs] + x.aux) / 4] = @truncate(vals[x.rhs]);
                    continue;
                },
                .load64 => if (f.insts.items(.op)[x.lhs] == .stack_alloc) vec[x.lhs][x.rhs / 8] else mem[(vals[x.lhs] + x.rhs) / 8],
                .store64 => {
                    if (f.insts.items(.op)[x.lhs] == .stack_alloc) {
                        vec[x.lhs][x.aux / 8] = vals[x.rhs];
                    } else mem[(vals[x.lhs] + x.aux) / 8] = vals[x.rhs];
                    continue;
                },
                .jump => {
                    block = x.aux;
                    break;
                },
                .branch => {
                    block = if (vals[x.lhs] != 0) x.rhs else x.aux;
                    break;
                },
                .ret => return vals[x.lhs],
                else => return error.BadTestOp,
            };
        }
        pred = old;
    }
    return error.LoopLimit;
}

test "autovec random inlined maps agree with scalar memory and return values" {
    const a = std.testing.allocator;
    const signature = [_]ssa.IrType{ .ptr, .ptr, .u64 };
    const ops = [_]ssa.Op{ .add, .sub, .bit_xor, .bit_and, .bit_or };
    var seed: u64 = 0x89ab;
    for (0..32) |_| {
        errdefer std.debug.print("map seed {x}\n", .{seed});
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try Builder.init(a, "map", &signature, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const src = try b.param(0);
        const dst = try b.param(1);
        const len = try b.param(2);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, len), body, exit);
        b.switchToBlock(body);
        var x = try b.load8(try b.gep(src, i, 1), 0);
        for (0..1 + seed % 4) |_| {
            seed = seed *% 6364136223846793005 +% 1;
            x = try b.binop(ops[seed % ops.len], .u64, x, try b.constU64(seed >> 56));
        }
        try b.store8(try b.gep(dst, i, 1), x, 0);
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(i);
        const id = try m.addFunction(a, try b.finish());
        m.functions.items[id].param_noalias_mask = 3;
        var c = try Builder.init(a, "wrapper", &signature, .u64);
        defer c.deinit();
        c.switchToBlock(try c.createBlock());
        try c.ret(try c.call(id, .u64, &.{ try c.param(0), try c.param(1), try c.param(2) }));
        const wrapper = try m.addFunction(a, try c.finish());
        try std.testing.expectEqual(1, try @import("inliner.zig").inlineSmallFunctions(a, &m, 64));
        const vector = &m.functions.items[wrapper];
        _ = try @import("cfg.zig").simplify(a, vector, a, null);
        try std.testing.expect(try unroll(a, vector, a));
        try ssa.validateModule(a, &m);
        try std.testing.expect(std.mem.findScalar(ssa.Op, vector.insts.items(.op), .vector) != null);
        for ([_]usize{ 0, 15, 16, 17, 33 }) |n| {
            var before: [64]u64 = @splat(seed);
            var after = before;
            try std.testing.expectEqual(try executeLoop(&m.functions.items[id], n, 16, &before), try executeLoop(vector, n, 16, &after));
            try std.testing.expectEqualSlices(u64, &before, &after);
        }
    }
}

test "autovec vectorizes an inner map inside a large function and preserves the scalar tail" {
    const a = std.testing.allocator;
    var b = try Builder.init(a, "rows", &.{ .ptr, .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const outer = try b.createBlock();
    const pre = try b.createBlock();
    const inner = try b.createBlock();
    const body = try b.createBlock();
    const row = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const src = try b.param(0);
    const dst = try b.param(1);
    const len = try b.param(2);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const two = try b.constU64(2);
    // Value numbers in the actual loop exceed the fixed packet scratch size.
    for (0..96) |offset| _ = try b.constU64(offset);
    try b.writeVar(0, entry, zero);
    try b.jump(outer);
    b.switchToBlock(outer);
    const j = try b.readVar(0, outer);
    try b.branch(try b.cmp(.cmp_ult, j, two), pre, exit);
    b.switchToBlock(pre);
    try b.writeVar(1, pre, zero);
    try b.jump(inner);
    b.switchToBlock(inner);
    const i = try b.readVar(1, inner);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, row);
    b.switchToBlock(body);
    const x = try b.load8(try b.add(i, src), 0);
    try b.store8(try b.gep(dst, i, 1), try b.bitXor(try b.bitXor(x, j), i), 0);
    try b.writeVar(1, body, try b.add(i, one));
    try b.jump(inner);
    b.switchToBlock(row);
    try b.writeVar(0, row, try b.add(j, one));
    try b.jump(outer);
    b.switchToBlock(exit);
    try b.ret(j);
    var scalar = try b.finish();
    defer scalar.deinit(a);
    const start = scalar.blocks.items[body].inst_start;
    const end = scalar.blocks.items[body].inst_end;
    const address = scalar.insts.get(start + 1);
    try std.testing.expectEqual(ssa.Op.add, address.op);
    // The two parameters might overlap by one byte.
    try std.testing.expect(!try unroll(a, &scalar, a));
    try std.testing.expectEqualDeep(address, scalar.insts.get(start + 1));
    scalar.param_noalias_mask = 2;
    // A loop-invariant address cannot be widened into a contiguous read.
    scalar.insts.items(.lhs)[start + 1] = scalar.insts.items(.rhs)[start + 1];
    try std.testing.expect(!try unroll(a, &scalar, a));
    scalar.insts.set(start + 1, address);
    var vector = try scalar.clone(a);
    defer vector.deinit(a);
    try std.testing.expect(try unroll(a, &vector, a));
    for (start..end) |id| try std.testing.expectEqualDeep(scalar.insts.get(id), vector.insts.get(id));
    try ssa.validateFunc(a, &vector, null);
    var stores: usize = 0;
    for (vector.insts.items(.op), vector.insts.items(.aux)) |op, aux| {
        if (op == .vector and ssa.VectorOp.decode(aux) == .vstore128) stores += 1;
    }
    try std.testing.expectEqual(1, stores);
    for (0..41) |n| {
        var expected: [64]u64 = @splat(0xaabbccddeeff7654);
        var actual = expected;
        try std.testing.expectEqual(try executeLoop(&scalar, n, 16, &expected), try executeLoop(&vector, n, 16, &actual));
        try std.testing.expectEqualSlices(u64, &expected, &actual);
    }
}

fn evalWithCall(f: *const F, args: [3]u64, mem: []const u64, callee: *const fn (u64) u64) !u64 {
    var vals: [512]u64 = @splat(0);
    var block: u32 = 0;
    var pred: u32 = none;
    for (0..4096) |_| {
        const info = f.blocks.items[block];
        const old = block;
        for (info.inst_start + 1..info.inst_end) |id| {
            const x = f.insts.get(id);
            vals[id] = switch (x.op) {
                .param => args[x.aux],
                .const_u64 => x.constVal(),
                .phi => blk: {
                    for (f.phiArgsOf(id)) |arg| if (arg.block == pred) break :blk vals[arg.value];
                    return error.BadPred;
                },
                .copy => vals[x.lhs],
                .add => vals[x.lhs] +% vals[x.rhs],
                .sub => vals[x.lhs] -% vals[x.rhs],
                .mul => vals[x.lhs] *% vals[x.rhs],
                .bit_xor => vals[x.lhs] ^ vals[x.rhs],
                .bit_and => vals[x.lhs] & vals[x.rhs],
                .bit_or => vals[x.lhs] | vals[x.rhs],
                .shl => vals[x.lhs] << @as(u6, @truncate(vals[x.rhs])),
                .lsr => vals[x.lhs] >> @as(u6, @truncate(vals[x.rhs])),
                .cmp_ult => @intFromBool(vals[x.lhs] < vals[x.rhs]),
                .cmp_ule => @intFromBool(vals[x.lhs] <= vals[x.rhs]),
                .cmp_ne => @intFromBool(vals[x.lhs] != vals[x.rhs]),
                .select => if (vals[x.lhs] != 0) vals[x.rhs] else vals[x.aux],
                .gep => vals[x.lhs] +% vals[x.rhs] *% x.aux,
                .load64 => mem[(vals[x.lhs] + x.rhs) / 8],
                .call => callee(vals[f.callArgsOf(id)[0]]),
                .jump => {
                    block = x.aux;
                    break;
                },
                .branch => {
                    block = if (vals[x.lhs] != 0) x.rhs else x.aux;
                    break;
                },
                .ret => return vals[x.lhs],
                else => return error.BadTestOp,
            };
        }
        pred = old;
    }
    return error.LoopLimit;
}

fn postLoopCallee(x: u64) u64 {
    return (x ^ 0x5555_aaaa) +% 11;
}

test "autovec 4-way unrolls embedded counted sum/product/xor/or/and/min loops in a function calling a callee after the loop" {
    const a = std.testing.allocator;
    const Case = enum { sum, product, bit_xor, bit_or, bit_and, min };
    var data: [64]u64 = undefined;
    for (&data, 0..) |*v, i| v.* = (0x123456789abcdef1 *% (i + 1)) ^ (i * 19 + 3);

    // Callee (fn 1): (x ^ 0x5555_aaaa) + 11
    var cb = try Builder.init(a, "sink", &.{.u64}, .u64);
    defer cb.deinit();
    cb.switchToBlock(try cb.createBlock());
    const cx = try cb.param(0);
    try cb.ret(try cb.add(try cb.bitXor(cx, try cb.constU64(0x5555_aaaa)), try cb.constU64(11)));
    var callee_fn = try cb.finish();
    defer callee_fn.deinit(a);

    for (std.enums.values(Case)) |case| {
        var b = try Builder.init(a, "main_like", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const setup = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        const done = try b.createBlock();

        b.switchToBlock(entry);
        const base = try b.param(0);
        const n = try b.param(1);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const init_acc = try b.constU64(if (case == .bit_and or case == .min) 0xffff_ffff_ffff_ffff else 13);
        try b.jump(setup);

        b.switchToBlock(setup);
        try b.writeVar(0, setup, zero);
        try b.writeVar(1, setup, init_acc);
        try b.jump(header);

        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = try b.readVar(1, header);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);

        b.switchToBlock(body);
        const w = try b.load64(try b.gep(base, i, 8), 0);
        const term = try b.add(try b.bitXor(w, try b.mul(i, try b.constU64(17))), try b.lsr(i, try b.constU64(2)));
        const next_acc = switch (case) {
            .sum => try b.add(acc, term),
            // Odd factors, or the product is zero after a few steps and hides a wrong lane.
            .product => try b.mul(acc, try b.bitOr(term, one)),
            .bit_xor => try b.bitXor(acc, term),
            .bit_or => try b.bitOr(acc, term),
            .bit_and => try b.bitAnd(acc, term),
            .min => try b.select(.u64, try b.cmp(.cmp_ult, term, acc), term, acc),
        };
        try b.writeVar(1, body, next_acc);
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(header);

        b.switchToBlock(exit);
        const called = try b.call(1, .u64, &.{acc});
        try b.jump(done);

        b.switchToBlock(done);
        try b.ret(try b.add(called, i));

        var scalar = try b.finish();
        defer scalar.deinit(a);
        var unrolled = try scalar.clone(a);
        defer unrolled.deinit(a);

        var module = ssa.Module{};
        defer module.deinit(a);
        _ = try module.addFunction(a, try unrolled.clone(a));
        _ = try module.addFunction(a, try callee_fn.clone(a));
        try ssa.validateFunc(a, &scalar, &module);

        try std.testing.expect(try unroll(a, &unrolled, a));
        try ssa.validateFunc(a, &unrolled, &module);
        // Must be idempotent on the unrolled wide + scalar tail loops.
        try std.testing.expect(!try unroll(a, &unrolled, a));

        // Verify a 4-way wide header with 5 phis (iv + acc0..acc3) exists.
        var found_wide = false;
        for (unrolled.blocks.items) |blk| {
            const phis = std.mem.countScalar(ssa.Op, unrolled.insts.items(.op)[blk.inst_start..blk.inst_end], .phi);
            if (phis == 5) found_wide = true;
        }
        try std.testing.expect(found_wide);

        for (0..65) |len| {
            const expected = try evalWithCall(&scalar, .{ 0, len, 0 }, &data, postLoopCallee);
            const actual = try evalWithCall(&unrolled, .{ 0, len, 0 }, &data, postLoopCallee);
            try std.testing.expectEqual(expected, actual);
        }
    }
}

test "autovec defers embedded NEON reductions and unrolls multiple sequential embedded loops" {
    const a = std.testing.allocator;
    // Part 1: embedded byte-sum loop inside a multi-block function with a post-loop call
    // must NOT be scalar-unrolled by autovec so AArch64 reductions.lower emits NEON.
    {
        var b = try Builder.init(a, "defer_red", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const base = try b.param(0);
        const n = try b.param(1);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, zero);
        try b.writeVar(1, entry, try b.constU64(5));
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(0, header);
        const acc = try b.readVar(1, header);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const byte = try b.load8(try b.gep(base, i, 1), 0);
        try b.writeVar(1, body, try b.add(acc, byte));
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(try b.call(1, .u64, &.{acc}));
        var f = try b.finish();
        defer f.deinit(a);
        try std.testing.expect(!try unroll(a, &f, a));
        var lowered = (try @import("reductions.zig").lower(a, &f)) orelse return error.ExpectedReduction;
        defer lowered.deinit(a);
        try std.testing.expect(std.mem.findScalar(u32, lowered.insts.items(.aux), ssa.VectorOp.vsum_u8x16.encode()) != null);
    }

    // Part 2: two sequential embedded non-NEON loops in one function both get 4-way unrolled.
    {
        var b = try Builder.init(a, "two_loops", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const h1 = try b.createBlock();
        const b1 = try b.createBlock();
        const mid = try b.createBlock();
        const h2 = try b.createBlock();
        const b2 = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const base = try b.param(0);
        const n = try b.param(1);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, zero);
        try b.writeVar(1, entry, zero);
        try b.jump(h1);
        b.switchToBlock(h1);
        const idx1 = try b.readVar(0, h1);
        const s1 = try b.readVar(1, h1);
        try b.branch(try b.cmp(.cmp_ult, idx1, n), b1, mid);
        b.switchToBlock(b1);
        const v1 = try b.bitXor(try b.load64(try b.gep(base, idx1, 8), 0), idx1);
        try b.writeVar(1, b1, try b.add(s1, v1));
        try b.writeVar(0, b1, try b.add(idx1, one));
        try b.jump(h1);
        b.switchToBlock(mid);
        try b.writeVar(2, mid, zero);
        try b.writeVar(3, mid, s1);
        try b.jump(h2);
        b.switchToBlock(h2);
        const idx2 = try b.readVar(2, h2);
        const s2 = try b.readVar(3, h2);
        try b.branch(try b.cmp(.cmp_ult, idx2, n), b2, exit);
        b.switchToBlock(b2);
        const v2 = try b.add(try b.load64(try b.gep(base, idx2, 8), 0), try b.mul(idx2, try b.constU64(3)));
        try b.writeVar(3, b2, try b.bitXor(s2, v2));
        try b.writeVar(2, b2, try b.add(idx2, one));
        try b.jump(h2);
        b.switchToBlock(exit);
        try b.ret(s2);

        var scalar = try b.finish();
        defer scalar.deinit(a);
        var unrolled = try scalar.clone(a);
        defer unrolled.deinit(a);
        try std.testing.expect(try unroll(a, &unrolled, a));
        try ssa.validateFunc(a, &unrolled, null);
        try std.testing.expect(!try unroll(a, &unrolled, a));
        var wide_headers: usize = 0;
        for (unrolled.blocks.items) |blk| {
            if (std.mem.countScalar(ssa.Op, unrolled.insts.items(.op)[blk.inst_start..blk.inst_end], .phi) == 5) wide_headers += 1;
        }
        try std.testing.expectEqual(@as(usize, 2), wide_headers);
        var data: [32]u64 = undefined;
        for (&data, 0..) |*v, idx| v.* = (idx + 1) *% 0x1020304050607081;
        for (0..33) |len| {
            try std.testing.expectEqual(
                try evalWithCall(&scalar, .{ 0, len, 0 }, &data, postLoopCallee),
                try evalWithCall(&unrolled, .{ 0, len, 0 }, &data, postLoopCallee),
            );
        }
    }
}

test "autovec adds two f32 views with a shared count" {
    const a = std.testing.allocator;
    var b = try Builder.init(a, "add", &.{ .ptr, .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const dst = try b.param(0);
    const src = try b.param(1);
    const len = try b.param(2);
    const one = try b.constU64(1);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, exit);
    b.switchToBlock(body);
    const out = try b.gep(dst, i, 4);
    const x = try b.reinterpret(try b.load32(out, 0), .f32);
    const y = try b.reinterpret(try b.load32(try b.gep(src, i, 4), 0), .f32);
    try b.store32(out, try b.reinterpret(try b.fadd(x, y), .u64), 0);
    try b.writeVar(0, body, try b.add(i, one));
    try b.jump(head);
    b.switchToBlock(exit);
    try b.ret(i);
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const id = try m.addFunction(a, try b.finish());
    const f = &m.functions.items[id];
    f.param_noalias_mask = 1;
    try std.testing.expect(try unroll(a, f, a));
    try ssa.validateModule(a, &m);
    for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
        if (op == .vector and ssa.VectorOp.decode(aux) == .vadd_f32x4) return;
    }
    return error.TestExpectedEqual;
}

test "an unrolled body may read what its second counter is next" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var module: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "ring", &.{ .u64, .u64 }, .u64);
    const head = blk: {
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        break :blk try b.createBlock();
    };
    const body = try b.createBlock();
    const exit = try b.createBlock();
    for ([_]u64{ 0, 5, 0 }, 0..) |init, v| try b.writeVar(@intCast(v), 0, try b.constU64(init));
    const n = try b.param(0);
    const x = try b.param(1);
    try b.jump(head);
    b.switchToBlock(head);
    try b.branch(try b.cmp(.cmp_ult, try b.readVar(0, head), n), body, exit);
    try b.sealBlock(body);
    b.switchToBlock(body);
    const i = try b.readVar(0, body);
    const next = try b.add(try b.readVar(1, body), try b.constU64(3));
    const seen = try b.mul(try b.bitXor(next, x), try b.add(i, x));
    try b.writeVar(2, body, try b.add(try b.readVar(2, body), seen));
    try b.writeVar(1, body, next);
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    try b.sealBlock(exit);
    b.switchToBlock(exit);
    try b.ret(try b.readVar(2, exit));
    try module.functions.append(a, try b.finish());
    const f = &module.functions.items[0];
    var want: [14]u64 = undefined;
    const Run = struct {
        fn one(m: *const ssa.Module, to: Allocator, count: usize) !u64 {
            var run_: ssa.Interp = .init(to, m, .{});
            return (try run_.call(0, &.{ .{ .word = count }, .{ .word = 77 } })).bits();
        }
    };
    for (&want, 0..) |*w, count| w.* = try Run.one(&module, a, count);
    try t.expect(try unroll(a, f, a));
    try ssa.validateFunc(a, f, null);
    for (want, 0..) |w, count| try t.expectEqual(w, try Run.one(&module, a, count));
}
