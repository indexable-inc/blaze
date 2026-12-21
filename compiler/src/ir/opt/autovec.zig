//! Match a closed byte-search kernel before mutating any ID.
const ssa = @import("../ssa.zig");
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

pub fn run(f: *F) bool {
    return search(f, false);
}
/// For backends that never speculate across the next page boundary.
pub fn runPageSafe(f: *F) bool {
    return search(f, true);
}

fn search(f: *F, page_safe: bool) bool {
    const b = f.blocks.items;
    const s = &f.insts;
    if (b.len != 6 or s.len > 128 or f.ret_type != .u64) return false;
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
    if (!page_safe) {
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

const std = @import("std");
const scev = @import("scev.zig");
const none = ssa.NONE;
const Builder = ssa.SsaBuilder;
const Allocator = std.mem.Allocator;
const Values = [96]u32;

const Combine = enum {
    sum,
    min,
    max,
    ordered,

    fn merge(kind: Combine, b: *Builder, a: u32, c: u32) !u32 {
        return switch (kind) {
            .sum => b.add(a, c),
            .min => b.select(.u64, try b.cmp(.cmp_ult, a, c), a, c),
            .max => b.select(.u64, try b.cmp(.cmp_ult, a, c), c, a),
            .ordered => unreachable,
        };
    }
};

const Kernel = struct {
    iv: u32,
    bound: u32,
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
    if (x.op == .const_u64) return 0;
    var count: usize = @intFromBool(x.lhs == id);
    if (x.op != .load8 and x.op != .load32 and x.op != .load64) count += @intFromBool(x.rhs == id);
    if (x.op == .select) count += @intFromBool(x.aux == id);
    return count;
}

// Only split a dependency when the complete use chain is a monoid over
// wrapping words. In particular, fadd always keeps its scalar order.
fn combine(f: *const F, k: Kernel, refs: usize) Combine {
    const op = f.insts.get(k.update);
    if (op.ty != .u64) return .ordered;
    if (op.op == .add and refs == 1 and uses(op, k.acc) == 1) return .sum;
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
    if (blocks.len != 4 or f.insts.len > @typeInfo(Values).array.len) return null;
    const entry = blocks[0].inst_end - 1;
    const start = f.insts.get(entry);
    if (start.op != .jump or start.aux == 0) return null;
    const h = start.aux;
    const loop = scev.analyze(f, h) orelse return null;
    if (loop.pre != 0 or loop.body != loop.latch or loop.stride != 1 or loop.predicate != .cmp_ult or
        loop.init >= entry or !constant(f, loop.init, 0) or loop.bound >= entry) return null;
    if (loop.body == h or loop.exit == h or loop.body == 0 or loop.exit == 0 or loop.exit == loop.body) return null;
    const body = blocks[loop.body];
    const back = f.insts.get(body.inst_end - 1);
    if (back.op != .jump or back.aux != h or body.inst_end - body.inst_start > 26) return null;
    const exit = blocks[loop.exit];
    const ret = f.insts.get(exit.inst_end - 1);
    if (ret.op != .ret or exit.inst_end - exit.inst_start != 2) return null;
    for (f.insts.items(.op)[1..entry]) |op| if (op != .param and op != .const_u64) return null;
    if (f.insts.items(.ty)[loop.bound] != .u64) return null;
    if (f.insts.items(.op)[loop.bound] == .const_u64 and f.constValueAt(loop.bound) < 4) return null;
    const header = blocks[h];
    const br = f.insts.get(header.inst_end - 1);
    if (br.lhs != header.inst_end - 2 or br.rhs != loop.body) return null;
    var k = Kernel{ .iv = loop.iv, .bound = loop.bound, .body = body, .result = ret.lhs };
    for (header.inst_start + 1..br.lhs) |id| {
        if (id == k.iv) continue;
        const phi = f.insts.get(id);
        if (k.acc != none or phi.op != .phi or phi.ty != .u64 or phi.rhs != 2) return null;
        k.acc = @intCast(id);
        for (f.phiArgsOf(id)) |arg| {
            if (arg.block == 0) k.init = arg.value;
            if (arg.block == loop.body) k.update = arg.value;
        }
        if (k.init >= entry or k.update <= body.inst_start or k.update >= body.inst_end - 1) return null;
    }
    if (ret.lhs != none and ret.lhs >= entry and ret.lhs != k.acc and ret.lhs != k.iv) return null;
    var refs: usize = 0;
    var store = false;
    for (body.inst_start + 1..body.inst_end - 1) |id| {
        const x = f.insts.get(id);
        switch (x.op) {
            .store8, .store32, .store64 => store = true,
            .load8, .load32, .load64 => if (x.ty != .u64) return null,
            .gep, .const_u64, .select => {},
            else => if (!x.op.isBinary()) return null,
        }
        if (k.acc != none) refs += uses(x, k.acc);
        // The condition itself is true on entry but is not cloned.
        if (uses(x, br.lhs) != 0) return null;
    }
    if (k.acc != none) k.kind = combine(f, k, refs) else if (!store) return null;
    return k;
}

// Keep memory operations in original iteration order even if src and dst
// partially overlap. Independent addresses can still issue in parallel.
fn iteration(b: *Builder, f: *const F, k: Kernel, ids: *Values) !void {
    for (k.body.inst_start + 1..k.body.inst_end - 1) |id| {
        const x = f.insts.get(id);
        ids[id] = switch (x.op) {
            .const_u64 => try b.constTyped(x.ty, x.constVal()),
            .gep => try b.gep(ids[x.lhs], ids[x.rhs], x.aux),
            .select => try b.select(x.ty, ids[x.lhs], ids[x.rhs], ids[x.aux]),
            .load8 => try b.load8(ids[x.lhs], x.rhs),
            .load32 => try b.load32(ids[x.lhs], x.rhs),
            .load64 => try b.load64(ids[x.lhs], x.rhs),
            .store8, .store32, .store64 => blk: {
                if (x.op == .store8) try b.store8(ids[x.lhs], ids[x.rhs], x.aux) else if (x.op == .store32) try b.store32(ids[x.lhs], ids[x.rhs], x.aux) else try b.store64(ids[x.lhs], ids[x.rhs], x.aux);
                break :blk none;
            },
            else => try b.binop(x.op, x.ty, ids[x.lhs], ids[x.rhs]),
        };
    }
}

fn build(a: Allocator, f: *const F, k: Kernel) !F {
    var b = try Builder.init(a, f.name, f.param_types[0..f.param_count], f.ret_type);
    defer b.deinit();
    var prev = try b.createBlock();
    b.switchToBlock(prev);
    try b.sealBlock(prev);
    var ids: Values = undefined;
    for (1..f.blocks.items[0].inst_end - 1) |id| {
        const x = f.insts.get(id);
        ids[id] = if (x.op == .param) try b.param(@intCast(x.aux)) else try b.constTyped(x.ty, x.constVal());
    }
    const zero = try b.constU64(0);
    var index = zero;
    // floor(n / 4) * 4 means i+3 and the next IV cannot overflow.
    const limit = try b.bitAnd(ids[k.bound], try b.constU64(~@as(u64, 3)));
    var steps: [5]u32 = undefined;
    for (&steps, 0..) |*s, i| s.* = try b.constU64(i);
    var acc: [4]u32 = @splat(zero);
    if (k.acc != none) {
        acc[0] = ids[k.init];
        if (k.kind == .min or k.kind == .max) acc = @splat(ids[k.init]);
    }
    for ([_]bool{ true, false }) |wide| {
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        const lanes = if (wide) k.lanes() else @min(k.lanes(), 1);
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
        for (0..width) |j| {
            ids[k.iv] = if (j == 0) index else try b.add(index, steps[j]);
            const lane = if (lanes == 4) j else 0;
            if (k.acc != none) ids[k.acc] = next[lane];
            try iteration(&b, f, k, &ids);
            if (k.acc != none) next[lane] = ids[k.update];
        }
        try b.writeVar(0, body, try b.add(index, steps[width]));
        for (0..lanes) |j| try b.writeVar(@intCast(j + 1), body, next[j]);
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.sealBlock(done);
        if (lanes == 4) acc[0] = try k.kind.merge(&b, try k.kind.merge(&b, acc[0], acc[1]), try k.kind.merge(&b, acc[2], acc[3]));
        prev = done;
    }
    ids[k.iv] = index;
    if (k.acc != none) ids[k.acc] = acc[0];
    try b.ret(if (k.result == none) null else ids[k.result]);
    return b.finish();
}

pub fn unroll(a: Allocator, f: *F, scratch: Allocator) !bool {
    const k = matchLoop(f) orelse return false;
    // Native AArch64 lowers these intact kernels to 128-bit NEON. Shared
    // SSA cannot contain native-only syscalls (also used by SFI and x86).
    const reductions = @import("reductions.zig");
    var mode: reductions.Sum = .wrapping;
    if (try reductions.lower(scratch, f, &mode)) |native| {
        var tmp = native;
        tmp.deinit(scratch);
        return false;
    }
    var tmp = try build(scratch, f, k);
    defer tmp.deinit(scratch);
    const out = try @import("../verify_packet.zig").cloneFunction(a, &tmp);
    f.deinit(a);
    f.* = out;
    return true;
}

// Small bounded oracle for this test's two arrays, with pointers measured
// in bytes. The second array can overlap the first by one element.
pub fn executeLoop(f: *const F, n: usize, dst: usize, mem: *[64]u64) !u64 {
    var vals: [256]u64 = undefined;
    var block: u32 = 0;
    var pred: u32 = none;
    const args = [_]u64{ 0, dst * 8, n };
    for (0..128) |_| {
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
                .add => vals[x.lhs] +% vals[x.rhs],
                .fmul => @bitCast(@as(f64, @bitCast(vals[x.lhs])) * @as(f64, @bitCast(vals[x.rhs]))),
                .fadd => @bitCast(@as(f64, @bitCast(vals[x.lhs])) + @as(f64, @bitCast(vals[x.rhs]))),
                .mul => vals[x.lhs] *% vals[x.rhs],
                .bit_and => vals[x.lhs] & vals[x.rhs],
                .cmp_ule => @intFromBool(vals[x.lhs] <= vals[x.rhs]),
                .cmp_ult => @intFromBool(vals[x.lhs] < vals[x.rhs]),
                .select => if (vals[x.lhs] != 0) vals[x.rhs] else vals[x.aux],
                .gep => vals[x.lhs] + vals[x.rhs] * x.aux,
                .load64 => mem[(vals[x.lhs] + x.rhs) / 8],
                .store64 => {
                    mem[(vals[x.lhs] + x.aux) / 8] = vals[x.rhs];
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

test "autovec four-way reductions, ordered overlapping map and every tail" {
    const a = std.testing.allocator;
    const Case = enum { fp, sum, dot, min, max, map, scan, saxpy, fill };
    for (std.enums.values(Case)) |case| {
        const writes = case == .map or case == .fill or case == .saxpy;
        var b = try Builder.init(a, "kernel", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const src = try b.param(0);
        const dst = try b.param(1);
        const n = try b.param(2);
        const one = try b.constU64(1);
        const factor = if (case == .saxpy) try b.constU64(@bitCast(@as(f64, 1.25))) else none;
        try b.writeVar(0, entry, try b.constU64(0));
        if (!writes) try b.writeVar(1, entry, try b.constU64(71));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = if (!writes) try b.readVar(1, head) else none;
        try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
        b.switchToBlock(body);
        const item = try b.load64(try b.gep(src, i, 8), 0);
        if (writes) {
            const target = try b.gep(dst, i, 8);
            const value = if (case == .fill) one else if (case == .saxpy)
                try b.fadd(try b.fmul(factor, item), try b.load64(target, 0))
            else
                try b.add(item, one);
            try b.store64(target, value, 0);
        } else {
            const next = switch (case) {
                .fp => try b.fadd(acc, item),
                .sum, .scan => try b.add(acc, item),
                .dot => try b.add(acc, try b.mul(item, try b.load64(try b.gep(dst, i, 8), 0))),
                .min => try b.select(.u64, try b.cmp(.cmp_ult, item, acc), item, acc),
                .max => try b.select(.u64, try b.cmp(.cmp_ult, item, acc), acc, item),
                .map, .saxpy, .fill => unreachable,
            };
            if (case == .scan) try b.store64(try b.gep(dst, i, 8), acc, 0);
            try b.writeVar(1, body, next);
        }
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(head);
        b.switchToBlock(done);
        try b.ret(if (writes) i else acc);
        var f = try b.finish();
        defer f.deinit(a);
        var original = try @import("../verify_packet.zig").cloneFunction(a, &f);
        defer original.deinit(a);
        _ = try @import("driver.zig").optimizeFunc(a, &f);
        try std.testing.expectEqual(7, f.blocks.items.len);
        try std.testing.expect(!try unroll(a, &f, a));
        try @import("validate.zig").validateFunc(a, &f, null);
        const header = f.blocks.items[1];
        const expected: usize = if (writes) 1 else if (case == .scan or case == .fp) 2 else 5;
        try std.testing.expectEqual(expected, std.mem.countScalar(ssa.Op, f.insts.items(.op)[header.inst_start..header.inst_end], .phi));
        for ([_]usize{ 1, 32 }) |offset| {
            for (0..32) |len| {
                var x: [64]u64 = undefined;
                for (&x, 0..) |*v, j| v.* = if (j % 5 == 1) ~@as(u64, j) else (3 * j + 17) % 41;
                if (case == .fp or case == .saxpy) {
                    const pattern = [_]f64{ 1e20, 1, -1e20, 3 };
                    for (&x, 0..) |*v, j| v.* = @bitCast(pattern[j % 4]);
                }
                var y = x;
                try std.testing.expectEqual(try executeLoop(&original, len, offset, &x), try executeLoop(&f, len, offset, &y));
                try std.testing.expectEqualSlices(u64, &x, &y);
            }
        }
    }
}
