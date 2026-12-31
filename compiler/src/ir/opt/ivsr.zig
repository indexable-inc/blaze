//! Induction-variable strength reduction (IVSR).
//!
//! Turns counted-loop strided multiplies into additive loop-carried induction PHIs:
//! - Pure wrapping `mul(iv, stride)` (and single-use `mul(iv, stride) + base`) with loop-invariant `stride`/`base`
//!   -> `acc = phi(init * stride + base, acc + step * stride)`.
//! - Non-SIB-scaled `gep(base, iv, stride)` (`stride` not in `{0, 1, 2, 4, 8}`, e.g. 24-byte struct elements)
//!   -> `ptr = phi(gep(base, init, stride), gep(ptr, step, stride))`.
//!
//! Soundness:
//! - Never transforms a `mul(iv, stride)` that has any live `umulh`/`smulh` overflow check on `(iv, stride)` in the
//!   loop; `facts.zig` / `flow.zig` eliminate provably-safe overflow checks first, and remaining live checks keep
//!   hardware `mul` + `jo` with exact panic semantics.
//! - Pure modular `mul` and `gep` obey `(iv + step) * stride == iv * stride + step * stride (mod 2^64)` identically
//!   for all `init`, `step`, and `stride`.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cost = @import("cost.zig");
const loop_tree = @import("loop_tree.zig");
const Plan = @import("rewrite.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const A = std.mem.Allocator;
const F = ssa.Function;
const Op = ssa.Op;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const math = std.math;
const mem = std.mem;
const testing = std.testing;

const max_header_phis: u32 = 10;
const max_candidates_per_loop: u32 = 4;
const max_candidates_per_func: u32 = 16;

const Iv = struct {
    phi: Id,
    init: Id,
    step: Id,
    step_const: ?u64,
    is_sub: bool,
};

const Kind = union(enum) {
    /// `mul(iv, stride)` with optional single-use `add(mul_id, fused_base)` folded into the same PHI.
    mul: struct {
        mul_id: Id,
        stride: Id,
        fused_add: Id = NONE,
        fused_base: Id = NONE,
    },
    /// `gep(base, iv, stride)` for non-SIB constant element stride (e.g. 24-byte elements).
    gep: struct {
        gep_id: Id,
        base: Id,
        stride: u32,
    },
};

const Candidate = struct {
    head: Block,
    pre: Block,
    latch: Block,
    iv: Iv,
    kind: Kind,
};

/// Cheap pre-filter: requires loops (backedge), phis, and at least one `.mul` or non-SIB `.gep`.
pub fn candidate(f: *const F) bool {
    if (f.attrs.cold or f.machine != null or f.blocks.items.len < 2 or f.insts.len > cost.flow_insts) return false;
    const ops = f.insts.items(.op);
    if (mem.findScalar(Op, ops, .phi) == null) return false;
    var has_target = mem.findScalar(Op, ops, .mul) != null;
    if (!has_target) {
        const auxs = f.insts.items(.aux);
        for (ops, auxs) |op, aux| {
            if (op == .gep and !isSibScale(aux)) {
                has_target = true;
                break;
            }
        }
    }
    if (!has_target) return false;
    for (f.blocks.items, 0..) |_, b| {
        for (f.terminator(@intCast(b)).edges()) |to| {
            if (to != NONE and to <= b) return true;
        }
    }
    return false;
}

pub fn run(a: A, f: *F, scratch: A) !bool {
    if (!candidate(f)) return false;
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const s = arena.allocator();

    const tree = try ssa.computeDominators(s, f);
    const nodes = try loop_tree.build(s, f, &tree);
    var any_header = false;
    for (nodes) |n| {
        if (n.header) {
            any_header = true;
            break;
        }
    }
    if (!any_header) return false;

    const home = try s.alloc(Block, f.insts.len);
    for (f.blocks.items, 0..) |b, i| @memset(home[b.inst_start..b.inst_end], @intCast(i));

    const use_count = try s.alloc(u32, f.insts.len);
    @memset(use_count, 0);
    for (0..f.insts.len) |i| {
        var inputs = f.operands(i);
        while (inputs.next()) |input| {
            if (input.value < f.insts.len) use_count[input.value] +|= 1;
        }
    }

    var cands: ArrayList(Candidate) = .empty;
    const inside = try Bitset.init(s, f.blocks.items.len);
    const work = try s.alloc(Block, f.blocks.items.len);

    for (tree.rpo_order) |h| {
        if (cands.items.len >= max_candidates_per_func) break;
        if (!nodes[h].header) continue;
        try analyzeLoop(s, f, &tree, nodes, home, use_count, inside, work, h, &cands);
    }
    if (cands.items.len == 0) return false;

    try applyCandidates(a, f, s, &tree, home, cands.items);
    return true;
}

fn analyzeLoop(
    s: A,
    f: *const F,
    tree: *const ssa.DomInfo,
    nodes: []const loop_tree.Node,
    home: []const Block,
    use_count: []const u32,
    inside: Bitset,
    work: []Block,
    h: Block,
    cands: *ArrayList(Candidate),
) !void {
    const preds = f.predsOf(h);
    if (preds.len != 2) return;
    const back0 = tree.dominates(h, preds[0]);
    const back1 = tree.dominates(h, preds[1]);
    if (back0 == back1) return;
    const pre = preds[@intFromBool(back0)];
    const latch = preds[@intFromBool(back1)];
    if (tree.rpo_num[pre] == NONE or tree.rpo_num[latch] == NONE) return;
    // Inserting latch updates before an `.unwind` terminator would separate the call from its unwind edge.
    const latch_op = f.terminator(latch).op;
    if (latch_op != .jump and latch_op != .branch) return;

    // Collect the exact natural loop blocks by reverse DFS from `latch` to `h`.
    inside.clearAll();
    var top: usize = 0;
    inside.set(h);
    if (!inside.testAndSet(latch)) {
        work[top] = latch;
        top += 1;
    }
    var cur: usize = 0;
    while (cur < top) : (cur += 1) {
        const b = work[cur];
        for (f.predsOf(b)) |p| {
            if (tree.rpo_num[p] == NONE) continue;
            if (!tree.dominates(h, p)) return; // Irreducible / secondary entry.
            if (!inside.testAndSet(p)) {
                assert(top < work.len);
                work[top] = p;
                top += 1;
            }
        }
    }

    var ivs: [max_header_phis]Iv = undefined;
    var n_ivs: usize = 0;
    var phi_count: u32 = 0;
    const h_info = f.blocks.items[h];
    var p = h_info.inst_start + 1;
    while (p < h_info.inst_end and f.insts.items(.op)[p] == .phi) : (p += 1) {
        phi_count += 1;
        if (phi_count > max_header_phis) return;
        if (matchIv(f, tree, home, inside, @intCast(p), pre, latch)) |iv| {
            if (n_ivs < ivs.len) {
                ivs[n_ivs] = iv;
                n_ivs += 1;
            }
        }
    }
    if (n_ivs == 0) return;

    const pre_can_insert = f.terminator(pre).op == .jump;
    var loop_added: u32 = 0;
    const ops = f.insts.items(.op);

    for (0..f.blocks.items.len) |bi| {
        const b: Block = @intCast(bi);
        if (!inside.get(b)) continue;
        // Process only blocks owned directly by loop `h` (skip inner sub-loops).
        if (b != h and (nodes[b].header or nodes[b].parent != h)) continue;
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            if (loop_added >= max_candidates_per_loop or cands.items.len >= max_candidates_per_func) return;
            const op = ops[i];
            if (op == .mul) {
                const x = f.insts.get(i);
                if (x.ty != .u64) continue;
                const matched = matchMulIv(f, tree, home, inside, ivs[0..n_ivs], x) orelse continue;
                const iv = matched.iv;
                const stride = matched.stride;
                const stride_const = constOf(f, stride);
                if (stride_const) |c| {
                    if (c <= 1 or math.isPowerOfTwo(c)) continue;
                }
                const init_zero = constOf(f, iv.init) == 0;
                const step_one = !iv.is_sub and iv.step_const == 1;
                const stride_needs_pre = stride_const != null and !strictlyDominates(tree, home, stride, h);
                if ((!init_zero or !step_one or stride_needs_pre) and !pre_can_insert) continue;
                // Skip if any live `umulh` or `smulh` overflow check shares `(iv, stride)` inside the loop.
                if (hasMulHigh(f, inside, iv.phi, stride)) continue;

                var fused_add: Id = NONE;
                var fused_base: Id = NONE;
                if (use_count[i] == 1) {
                    if (findFusedAdd(f, tree, home, inside, h, @intCast(i))) |fa| {
                        const base_needs_pre = constOf(f, fa.base) != null and
                            !strictlyDominates(tree, home, fa.base, h);
                        if (!base_needs_pre or pre_can_insert) {
                            fused_add = fa.add_id;
                            fused_base = fa.base;
                        }
                    }
                }
                try cands.append(s, .{
                    .head = h,
                    .pre = pre,
                    .latch = latch,
                    .iv = iv,
                    .kind = .{ .mul = .{
                        .mul_id = @intCast(i),
                        .stride = stride,
                        .fused_add = fused_add,
                        .fused_base = fused_base,
                    } },
                });
                loop_added += 1;
            } else if (op == .gep) {
                const x = f.insts.get(i);
                if (x.ty != .ptr or isSibScale(x.aux)) continue;
                const base = x.lhs;
                if (base >= f.insts.len or f.insts.items(.ty)[base] != .ptr) continue;
                if (inside.get(home[base]) or !tree.dominates(home[base], h)) continue;
                const rhs = unwrapPlainCopy(f, x.rhs);
                const iv = for (ivs[0..n_ivs]) |cand_iv| {
                    if (cand_iv.phi == rhs) break cand_iv;
                } else continue;
                if (iv.is_sub) continue;
                const init_zero = constOf(f, iv.init) == 0;
                const step_needs_pre = iv.step_const != null and !strictlyDominates(tree, home, iv.step, h);
                if ((!init_zero or step_needs_pre) and !pre_can_insert) continue;
                try cands.append(s, .{
                    .head = h,
                    .pre = pre,
                    .latch = latch,
                    .iv = iv,
                    .kind = .{ .gep = .{ .gep_id = @intCast(i), .base = base, .stride = x.aux } },
                });
                loop_added += 1;
            }
        }
    }
}

fn isSibScale(scale: u32) bool {
    return scale == 0 or scale == 1 or scale == 2 or scale == 4 or scale == 8;
}

fn matchIv(
    f: *const F,
    tree: *const ssa.DomInfo,
    home: []const Block,
    inside: Bitset,
    phi: Id,
    pre: Block,
    latch: Block,
) ?Iv {
    if (f.insts.items(.ty)[phi] != .u64) return null;
    const args = f.phiArgsOf(phi);
    if (args.len != 2) return null;
    var init_val: Id = NONE;
    var back_val: Id = NONE;
    for (args) |arg| {
        if (arg.block == pre) init_val = arg.value else if (arg.block == latch) back_val = arg.value;
    }
    if (init_val == NONE or back_val == NONE) return null;
    const bv = unwrapPlainCopy(f, back_val);
    if (bv >= f.insts.len) return null;
    const bx = f.insts.get(bv);
    if (bx.ty != .u64) return null;
    if (bx.op == .add) {
        const step = if (unwrapPlainCopy(f, bx.lhs) == phi)
            bx.rhs
        else if (unwrapPlainCopy(f, bx.rhs) == phi)
            bx.lhs
        else
            return null;
        if (!isInvariant(f, tree, home, inside, home[phi], step)) return null;
        const sc = constOf(f, step);
        if (sc == 0) return null;
        return .{ .phi = phi, .init = init_val, .step = step, .step_const = sc, .is_sub = false };
    }
    if (bx.op == .sub and unwrapPlainCopy(f, bx.lhs) == phi) {
        const step = bx.rhs;
        if (!isInvariant(f, tree, home, inside, home[phi], step)) return null;
        const sc = constOf(f, step);
        if (sc == 0) return null;
        return .{ .phi = phi, .init = init_val, .step = step, .step_const = sc, .is_sub = true };
    }
    return null;
}

fn matchMulIv(
    f: *const F,
    tree: *const ssa.DomInfo,
    home: []const Block,
    inside: Bitset,
    ivs: []const Iv,
    x: ssa.Inst,
) ?struct { iv: Iv, stride: Id } {
    const h = home[ivs[0].phi];
    const lhs = unwrapPlainCopy(f, x.lhs);
    const rhs = unwrapPlainCopy(f, x.rhs);
    for (ivs) |iv| {
        if (lhs == iv.phi and isInvariant(f, tree, home, inside, h, x.rhs)) return .{ .iv = iv, .stride = x.rhs };
        if (rhs == iv.phi and isInvariant(f, tree, home, inside, h, x.lhs)) return .{ .iv = iv, .stride = x.lhs };
    }
    return null;
}

fn hasMulHigh(f: *const F, inside: Bitset, iv_phi: Id, stride: Id) bool {
    const s_plain = unwrapPlainCopy(f, stride);
    const ops = f.insts.items(.op);
    for (0..f.blocks.items.len) |bi| {
        if (!inside.get(bi)) continue;
        const info = f.blocks.items[bi];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const op = ops[i];
            if (op != .umulh and op != .smulh) continue;
            const x = f.insts.get(i);
            const a = unwrapPlainCopy(f, x.lhs);
            const b = unwrapPlainCopy(f, x.rhs);
            if ((a == iv_phi and b == s_plain) or (b == iv_phi and a == s_plain)) return true;
        }
    }
    return false;
}

fn findFusedAdd(
    f: *const F,
    tree: *const ssa.DomInfo,
    home: []const Block,
    inside: Bitset,
    head: Block,
    mul_id: Id,
) ?struct { add_id: Id, base: Id } {
    const h_blk = home[mul_id];
    const info = f.blocks.items[h_blk];
    var found_add: Id = NONE;
    var found_base: Id = NONE;
    for (info.inst_start + 1..info.inst_end - 1) |i| {
        const x = f.insts.get(i);
        if (x.op != .add or x.ty != .u64) continue;
        if (x.lhs == mul_id) {
            found_add = @intCast(i);
            found_base = x.rhs;
            break;
        } else if (x.rhs == mul_id) {
            found_add = @intCast(i);
            found_base = x.lhs;
            break;
        }
    }
    if (found_add == NONE or found_base >= f.insts.len) return null;
    if (f.insts.items(.ty)[found_base] != .u64) return null;
    if (constOf(f, found_base) == null and (inside.get(home[found_base]) or !tree.dominates(home[found_base], head))) {
        return null;
    }
    // Reject if `found_add` is compared against `found_base` for an unsigned add-wrap check.
    for (0..f.insts.len) |u| {
        const ux = f.insts.get(u);
        if (ux.op == .cmp_ult or ux.op == .cmp_ule) {
            if ((ux.lhs == found_add and ux.rhs == found_base) or (ux.rhs == found_add and ux.lhs == found_base)) {
                return null;
            }
        }
    }
    return .{ .add_id = found_add, .base = found_base };
}

fn applyCandidates(a: A, f: *F, s: A, tree: *const ssa.DomInfo, home: []const Block, cands: []const Candidate) !void {
    var plan: Plan = .{ .a = s, .base = f.insts.len };
    defer plan.deinit();

    for (cands) |c| {
        const pre_term = f.blocks.items[c.pre].inst_end - 1;
        const head_first = f.blocks.items[c.head].inst_start + 1;
        const latch_term = f.blocks.items[c.latch].inst_end - 1;
        const init_zero = constOf(f, c.iv.init) == 0;

        switch (c.kind) {
            .mul => |mk| {
                const step_one = !c.iv.is_sub and c.iv.step_const == 1;
                var pre_emitted = false;
                const stride_val: Id = if (constOf(f, mk.stride)) |sc| blk: {
                    if (strictlyDominates(tree, home, mk.stride, c.head)) break :blk mk.stride;
                    pre_emitted = true;
                    break :blk try plan.emit(ssa.Inst.makeConst(.u64, sc));
                } else mk.stride;

                const base_val: Id = if (mk.fused_base != NONE) blk: {
                    if (constOf(f, mk.fused_base)) |bc| {
                        if (strictlyDominates(tree, home, mk.fused_base, c.head)) break :blk mk.fused_base;
                        pre_emitted = true;
                        break :blk try plan.emit(ssa.Inst.makeConst(.u64, bc));
                    }
                    break :blk mk.fused_base;
                } else NONE;

                const step_val: Id = if (c.iv.step_const) |sc| blk: {
                    if (step_one) break :blk c.iv.step;
                    if (strictlyDominates(tree, home, c.iv.step, c.head)) break :blk c.iv.step;
                    pre_emitted = true;
                    break :blk try plan.emit(ssa.Inst.makeConst(.u64, sc));
                } else c.iv.step;

                const acc_init: Id = if (init_zero)
                    if (base_val != NONE) base_val else c.iv.init
                else blk: {
                    pre_emitted = true;
                    const prod = try plan.binary(.mul, c.iv.init, stride_val);
                    break :blk if (base_val != NONE) try plan.binary(.add, prod, base_val) else prod;
                };

                const delta: Id = if (step_one) stride_val else blk: {
                    pre_emitted = true;
                    break :blk try plan.binary(.mul, step_val, stride_val);
                };

                if (pre_emitted) {
                    assert(f.terminator(c.pre).op == .jump);
                    try plan.stage(pre_term, .insert);
                }

                const incomings: u32 = @intCast(f.phi_incomings.items.len);
                try f.phi_incomings.appendSlice(a, &.{
                    .{ .block = c.pre, .value = acc_init },
                    .{ .block = c.latch, .value = NONE },
                });
                const acc_phi = try plan.emit(.{ .op = .phi, .ty = .u64, .lhs = incomings, .rhs = 2, .aux = c.head });
                try plan.stage(head_first, .insert);

                const step_op: Op = if (c.iv.is_sub) .sub else .add;
                const acc_next = try plan.binary(step_op, acc_phi, delta);
                f.phi_incomings.items[incomings + 1].value = acc_next;
                try plan.stage(latch_term, .insert);

                if (mk.fused_add != NONE) {
                    try plan.replace(mk.fused_add, acc_phi);
                    try plan.replace(mk.mul_id, NONE);
                } else {
                    try plan.replace(mk.mul_id, acc_phi);
                }
            },
            .gep => |gk| {
                var pre_emitted = false;
                const step_val: Id = if (c.iv.step_const) |sc| blk: {
                    if (strictlyDominates(tree, home, c.iv.step, c.head)) break :blk c.iv.step;
                    pre_emitted = true;
                    break :blk try plan.emit(ssa.Inst.makeConst(.u64, sc));
                } else c.iv.step;

                const ptr_init: Id = if (init_zero) gk.base else blk: {
                    pre_emitted = true;
                    break :blk try plan.emit(.{
                        .op = .gep,
                        .ty = .ptr,
                        .lhs = gk.base,
                        .rhs = c.iv.init,
                        .aux = gk.stride,
                    });
                };
                if (pre_emitted) {
                    assert(f.terminator(c.pre).op == .jump);
                    try plan.stage(pre_term, .insert);
                }

                const incomings: u32 = @intCast(f.phi_incomings.items.len);
                try f.phi_incomings.appendSlice(a, &.{
                    .{ .block = c.pre, .value = ptr_init },
                    .{ .block = c.latch, .value = NONE },
                });
                const ptr_phi = try plan.emit(.{ .op = .phi, .ty = .ptr, .lhs = incomings, .rhs = 2, .aux = c.head });
                try plan.stage(head_first, .insert);

                const ptr_next = try plan.emit(.{
                    .op = .gep,
                    .ty = .ptr,
                    .lhs = ptr_phi,
                    .rhs = step_val,
                    .aux = gk.stride,
                });
                f.phi_incomings.items[incomings + 1].value = ptr_next;
                try plan.stage(latch_term, .insert);

                try plan.replace(gk.gep_id, ptr_phi);
            },
        }
    }

    _ = try plan.commit(a, f);
}

fn strictlyDominates(tree: *const ssa.DomInfo, home: []const Block, v: Id, head: Block) bool {
    return home[v] != head and tree.dominates(home[v], head);
}

fn isInvariant(f: *const F, tree: *const ssa.DomInfo, home: []const Block, inside: Bitset, head: Block, v: Id) bool {
    if (v >= f.insts.len or f.insts.items(.ty)[v] != .u64) return false;
    if (constOf(f, v) != null) return true;
    return !inside.get(home[v]) and tree.dominates(home[v], head);
}

fn unwrapPlainCopy(f: *const F, id: Id) Id {
    var v = id;
    for (0..8) |_| {
        if (v >= f.insts.len) return v;
        const x = f.insts.get(v);
        if (x.op != .copy or x.rhs != NONE or x.aux != NONE) return v;
        v = x.lhs;
    }
    return v;
}

fn constOf(f: *const F, id: Id) ?u64 {
    const v = unwrapPlainCopy(f, id);
    if (v >= f.insts.len or f.insts.items(.op)[v] != .const_u64) return null;
    return f.constValueAt(v);
}

// ============================================================================
// Tests
// ============================================================================

test "ivsr strength-reduces runtime stride wrapping_mul + base into a single additive phi" {
    const a = testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "col_sum", &.{ .ptr, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const mat = try b.param(0);
    const rows = try b.param(1);
    const cols = try b.param(2);
    const col = try b.param(3);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const r = try b.readVar(0, head);
    const sum = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, r, rows), body, exit);
    b.switchToBlock(body);
    const idx = try b.add(try b.mul(r, cols), col);
    const val = try b.load64(try b.gep(mat, idx, 8), 0);
    try b.writeVar(1, body, try b.add(sum, val));
    try b.writeVar(0, body, try b.add(r, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.ret(sum);

    const orig = try b.finish();
    defer {
        var o = orig;
        o.deinit(a);
    }
    var opt = try orig.clone(a);
    defer opt.deinit(a);

    try testing.expect(try run(a, &opt, a));
    try ssa.validateFunc(a, &opt, null);
    try testing.expectEqual(@as(usize, 0), mem.countScalar(Op, opt.insts.items(.op), .mul));

    var interp_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 16 });
    var interp_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 16 });
    const s0 = try interp_orig.allocate(12 * 8, 8);
    const s1 = try interp_opt.allocate(12 * 8, 8);
    for (0..12) |k| {
        try interp_orig.store(.{ .slot = s0 }, @intCast(k * 8), 8, .{ .word = k * 7 + 3 });
        try interp_opt.store(.{ .slot = s1 }, @intCast(k * 8), 8, .{ .word = k * 7 + 3 });
    }
    const r0 = try interp_orig.run(&orig, &.{ .{ .slot = s0 }, .{ .word = 4 }, .{ .word = 3 }, .{ .word = 2 } });
    const r1 = try interp_opt.run(&opt, &.{ .{ .slot = s1 }, .{ .word = 4 }, .{ .word = 3 }, .{ .word = 2 } });
    try testing.expectEqual(try r0.bits(), try r1.bits());
}

test "ivsr strength-reduces 24-byte struct gep(base, i, 24) into a pointer phi" {
    const a = testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "stride24_gep", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const base = try b.param(0);
    const n = try b.param(1);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const sum = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    const elem = try b.gep(base, i, 24);
    const v0 = try b.load64(elem, 0);
    const v2 = try b.load64(elem, 16);
    try b.writeVar(1, body, try b.add(sum, try b.add(v0, v2)));
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.ret(sum);

    const orig = try b.finish();
    defer {
        var o = orig;
        o.deinit(a);
    }
    var opt = try orig.clone(a);
    defer opt.deinit(a);

    try testing.expect(try run(a, &opt, a));
    try ssa.validateFunc(a, &opt, null);
    // Original `gep(base, i, 24)` becomes a pointer phi stepped by constant 1 * 24 in latch.
    try testing.expectEqual(@as(usize, 3), mem.countScalar(Op, opt.insts.items(.op), .phi));

    var interp_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 16 });
    var interp_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 16 });
    const s0 = try interp_orig.allocate(6 * 24, 8);
    const s1 = try interp_opt.allocate(6 * 24, 8);
    for (0..18) |k| {
        try interp_orig.store(.{ .slot = s0 }, @intCast(k * 8), 8, .{ .word = k * 11 + 5 });
        try interp_opt.store(.{ .slot = s1 }, @intCast(k * 8), 8, .{ .word = k * 11 + 5 });
    }
    const r0 = try interp_orig.run(&orig, &.{ .{ .slot = s0 }, .{ .word = 6 } });
    const r1 = try interp_opt.run(&opt, &.{ .{ .slot = s1 }, .{ .word = 6 } });
    try testing.expectEqual(try r0.bits(), try r1.bits());
}

test "ivsr preserves mul when a live umulh overflow check remains in the loop" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "checked_mul", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const ok = try b.createBlock();
    const ovf = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    const stride = try b.param(1);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const acc = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    const p = try b.mul(i, stride);
    const hi = try b.umulh(i, stride);
    try b.branch(try b.cmp(.cmp_ne, hi, try b.constU64(0)), ovf, ok);
    b.switchToBlock(ok);
    try b.writeVar(1, ok, try b.add(acc, p));
    try b.writeVar(0, ok, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(ovf);
    try b.ret(try b.constU64(0xdead));
    b.switchToBlock(exit);
    try b.ret(acc);

    var f = try b.finish();
    defer f.deinit(a);
    try testing.expect(!try run(a, &f, a));
}

test "ivsr skips unwind latches and avoids fusing non-u64 bases into u64 phis" {
    const a = testing.allocator;
    // 1. Latch ending in `call; unwind(head, pad)` must not be split by latch insertions.
    {
        var b = try ssa.SsaBuilder.init(a, "unwind_latch", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const pad = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const stride = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const p = try b.mul(i, stride);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        _ = try b.call(0, .void, &.{p});
        try b.unwind(head, pad);
        try b.sealBlock(head);
        b.switchToBlock(pad);
        _ = try b.caught(.cleanup);
        try b.trap();
        b.switchToBlock(exit);
        try b.ret(i);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
    }
    // 2. `add(mul(i, stride), base_u32)` must not fuse `u32` directly into a `u64` phi.
    {
        var b = try ssa.SsaBuilder.init(a, "narrow_base", &.{ .u64, .u64, .u32 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const stride = try b.param(1);
        const base32 = try b.param(2);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const p = try b.mul(i, stride);
        const sum = try b.add(p, base32);
        try b.writeVar(1, body, try b.add(acc, sum));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
    }
    // 3. Unwind preheader with dominating constant stride in another block must reuse it without splitting call/unwind.
    {
        var b = try ssa.SsaBuilder.init(a, "unwind_pre", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const mid = try b.createBlock();
        const pre = try b.createBlock();
        const pad = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        try b.jump(mid);
        b.switchToBlock(mid);
        const stride3 = try b.constU64(3);
        const zero = try b.constU64(0);
        try b.jump(pre);
        b.switchToBlock(pre);
        try b.writeVar(0, pre, zero);
        try b.writeVar(1, pre, zero);
        _ = try b.call(0, .void, &.{});
        try b.unwind(head, pad);
        b.switchToBlock(pad);
        _ = try b.caught(.cleanup);
        try b.trap();
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        try b.writeVar(1, body, try b.add(acc, try b.mul(i, stride3)));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
    }
}
