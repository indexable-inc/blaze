//! Bounded loop unswitching.
//!
//! When a compact, single-entry innermost loop contains a branch on a loop-invariant condition (already defined in a
//! block strictly dominating the loop header), hoists the branch into a dispatch block before the loop header and
//! clones the loop into true/false arms where the invariant branch is fixed to constant 1 / 0.
//!
//! Zero-trip soundness:
//! - Because `cond` strictly dominates the loop header, testing `cond` before entering the loop executes no new
//!   side-effecting or trapping instructions.
//! - On a 0-trip loop both arms execute the identical header exit check immediately with unchanged results.
//! - SSA dominance across exits is restored cleanly by `thread.arrive` + `repair.run`, and subsequent `cfg.simplify`
//!   prunes the dead branch in each specialized copy.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const cost = @import("cost.zig");
const loop_tree = @import("loop_tree.zig");
const repair = @import("repair.zig");
const thread = @import("thread.zig");
const relocate = @import("inliner.zig").relocate;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const A = std.mem.Allocator;
const F = ssa.Function;
const Op = ssa.Op;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const mem = std.mem;
const testing = std.testing;

const max_loop_blocks: u32 = 16;
const max_loop_insts: u32 = 48;
const max_unswitches_per_run: u32 = 4;
const max_growth_insts: u32 = 256;

const Plan = struct {
    header: Block,
    pre: Block,
    cond: Id,
    /// Loop blocks in RPO order, `blocks[0] == header`.
    blocks: []const Block,
    size_insts: u32,
};

pub fn candidate(f: *const F) bool {
    if (f.attrs.cold or f.machine != null or f.blocks.items.len < 3 or f.insts.len > cost.flow_insts) return false;
    var has_backedge = false;
    for (f.blocks.items, 0..) |_, b| {
        for (f.terminator(@intCast(b)).edges()) |to| {
            if (to != NONE and to <= b) {
                has_backedge = true;
                break;
            }
        }
        if (has_backedge) break;
    }
    return has_backedge;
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

    const inside = try Bitset.init(s, f.blocks.items.len);
    const claimed = try Bitset.init(s, f.blocks.items.len);
    var plans: ArrayList(Plan) = .empty;
    var added_insts: u32 = 0;

    for (tree.rpo_order) |h| {
        if (plans.items.len >= max_unswitches_per_run or added_insts >= max_growth_insts) break;
        if (!nodes[h].header or claimed.get(h)) continue;
        const plan = try matchLoop(s, f, &tree, nodes, home, inside, claimed, h) orelse continue;
        if (plan.size_insts > max_growth_insts - added_insts) continue;
        for (plan.blocks) |b| {
            claimed.set(b);
            for (f.terminator(b).edges()) |out| {
                if (out != NONE) claimed.set(out);
            }
        }
        claimed.set(plan.pre);
        added_insts += plan.size_insts;
        try plans.append(s, plan);
    }

    if (plans.items.len == 0) return false;

    var copies: ArrayList(repair.Copy) = .empty;
    for (plans.items) |plan| {
        try unswitch(a, f, s, plan, &copies);
    }
    mem.sort(repair.Copy, copies.items, {}, struct {
        fn less(_: void, x: repair.Copy, y: repair.Copy) bool {
            return if (x.value != y.value) x.value < y.value else x.block < y.block;
        }
    }.less);
    try repair.run(a, f, copies.items, scratch);
    return true;
}

fn matchLoop(
    s: A,
    f: *const F,
    tree: *const ssa.DomInfo,
    nodes: []const loop_tree.Node,
    home: []const Block,
    inside: Bitset,
    claimed: Bitset,
    h: Block,
) !?Plan {
    if (h == 0) return null;
    // Require a single outside entry predecessor (`pre`) and at least one backedge latch.
    var pre: Block = NONE;
    var saw_back = false;
    for (f.predsOf(h)) |p| {
        if (tree.rpo_num[p] == NONE) return null;
        if (tree.dominates(h, p)) {
            saw_back = true;
        } else {
            if (pre != NONE) return null;
            pre = p;
        }
    }
    if (pre == NONE or !saw_back or claimed.get(pre)) return null;
    const pre_term = f.terminator(pre);
    if (pre_term.op != .jump and (pre_term.op != .branch or pre_term.rhs == pre_term.aux)) return null;

    // Collect innermost loop blocks from `loop_tree`.
    inside.clearAll();
    var blocks: ArrayList(Block) = .empty;
    try blocks.append(s, h);
    inside.set(h);
    var child = nodes[h].first;
    while (child != NONE) : (child = nodes[child].next) {
        if (nodes[child].header) return null; // Innermost loops only.
        if (claimed.get(child)) return null;
        if (blocks.items.len >= max_loop_blocks) return null;
        try blocks.append(s, child);
        inside.set(child);
    }

    // Verify single-entry natural loop, bounded size, and clone-safe instructions.
    var body_insts: u32 = 0;
    var raw_insts: u32 = 0;
    for (blocks.items) |b| {
        if (b != h) {
            for (f.predsOf(b)) |p| {
                if (tree.rpo_num[p] == NONE or !inside.get(p)) return null;
            }
        }
        const info = f.blocks.items[b];
        const term = f.terminator(b);
        if (term.op == .unwind or (term.op == .branch and term.rhs == term.aux)) return null;
        raw_insts += info.inst_end - info.inst_start;
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const x = f.insts.get(i);
            switch (x.op) {
                .stack_alloc, .argument_area, .param, .caught, .call_indirect, .syscall => return null,
                .copy => if (ssa.Borrow.decode(x) != null) return null,
                .phi, .const_u64, .nop => {},
                else => {
                    body_insts += 1;
                    if (body_insts > max_loop_insts) return null;
                },
            }
        }
    }

    mem.sort(Block, blocks.items, tree, struct {
        fn less(t: *const ssa.DomInfo, x: Block, y: Block) bool {
            return t.rpo_num[x] < t.rpo_num[y];
        }
    }.less);
    assert(blocks.items[0] == h);
    // Reject irreducible inner cycles (any backward edge to a non-header block in RPO order).
    for (blocks.items[1..]) |m| {
        for (f.predsOf(m)) |p| {
            if (tree.rpo_num[p] >= tree.rpo_num[m]) return null;
        }
    }

    // Bound distinct exit blocks and escaping value definitions so dispatch + clone + SSA repair phis
    // stay strictly within `max_growth_insts`.
    var exits: [8]Block = undefined;
    var exit_count: u32 = 0;
    for (blocks.items) |b| {
        for (f.terminator(b).edges()) |out| {
            if (out == NONE or inside.get(out)) continue;
            if (mem.findScalar(Block, exits[0..exit_count], out) == null) {
                if (exit_count >= 4) return null;
                exits[exit_count] = out;
                exit_count += 1;
            }
        }
    }
    var escaping_consts: u32 = 0;
    var escaping_vals: u32 = 0;
    const seen_esc = try Bitset.init(s, f.insts.len);
    for (0..f.blocks.items.len) |bi| {
        if (inside.get(bi)) continue;
        const info = f.blocks.items[bi];
        for (info.inst_start + 1..info.inst_end) |u| {
            var inputs = f.operands(u);
            while (inputs.next()) |input| {
                const v = input.value;
                if (v >= f.insts.len or !inside.get(home[v])) continue;
                if (seen_esc.testAndSet(v)) continue;
                if (f.insts.items(.op)[v] == .const_u64) {
                    escaping_consts += 1;
                } else {
                    escaping_vals += 1;
                }
            }
        }
    }
    // Single-exit loops place at most 1 repair phi per escaping value; multi-exit loops budget 2 * exit_count.
    const repair_mult: u32 = if (exit_count <= 1) 1 else exit_count * 2;
    const total_growth = raw_insts + 4 + escaping_consts + escaping_vals * repair_mult;
    var exit_cond: Id = NONE;
    for (blocks.items) |b| {
        const term = f.terminator(b);
        if (term.op != .branch or term.rhs == term.aux or term.lhs >= f.insts.len) continue;
        const cond = term.lhs;
        if (f.insts.items(.op)[cond] == .const_u64) continue;
        if (inside.get(home[cond]) or !tree.dominates(home[cond], h)) continue;
        if (inside.get(term.rhs) and inside.get(term.aux)) {
            return .{ .header = h, .pre = pre, .cond = cond, .blocks = blocks.items, .size_insts = total_growth };
        }
        if (exit_cond == NONE and b != h) exit_cond = cond;
    }
    if (exit_cond != NONE) {
        return .{ .header = h, .pre = pre, .cond = exit_cond, .blocks = blocks.items, .size_insts = total_growth };
    }
    return null;
}

fn unswitch(a: A, f: *F, s: A, plan: Plan, copies: *ArrayList(repair.Copy)) !void {
    const old_inst_len = f.insts.len;
    const old_blk_len = f.blocks.items.len;

    // Identify loop-defined `const_u64` values that escape the loop so they are hoisted to `disp`
    // rather than merged via exit phis (which would violate mandatory-constant operands such as `vshuf_u32x4`).
    const in_plan = try Bitset.init(s, old_blk_len);
    for (plan.blocks) |b| in_plan.set(b);
    const hoisted_const = try s.alloc(Id, old_inst_len);
    @memset(hoisted_const, NONE);
    var escaped_consts: ArrayList(Id) = .empty;
    for (0..old_blk_len) |bi| {
        if (in_plan.get(bi)) continue;
        const info = f.blocks.items[bi];
        for (info.inst_start + 1..info.inst_end) |u| {
            var inputs = f.operands(u);
            while (inputs.next()) |input| {
                const v = input.value;
                if (v >= old_inst_len or hoisted_const[v] != NONE) continue;
                if (f.insts.items(.op)[v] != .const_u64) continue;
                const def_in_plan = for (plan.blocks) |pb| {
                    const pinfo = f.blocks.items[pb];
                    if (v > pinfo.inst_start and v < pinfo.inst_end) break true;
                } else false;
                if (def_in_plan) {
                    hoisted_const[v] = v;
                    try escaped_consts.append(s, v);
                }
            }
        }
    }

    // 1. Append dispatch block `disp`: defines `c1 = 1`, `c0 = 0`, any hoisted escaping constants, and branches.
    const disp: Block = @intCast(old_blk_len);
    const clone_base: Block = disp + 1;
    const clone_header: Block = clone_base;

    const disp_start: u32 = @intCast(f.insts.len);
    try f.insts.append(a, .{ .op = .block, .ty = .void, .aux = disp });
    const c1: Id = @intCast(f.insts.len);
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 1));
    const c0: Id = @intCast(f.insts.len);
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 0));
    for (escaped_consts.items) |orig_c| {
        const new_c: Id = @intCast(f.insts.len);
        try f.insts.append(a, f.insts.get(orig_c));
        hoisted_const[orig_c] = new_c;
    }
    try f.insts.append(a, .{ .op = .branch, .ty = .void, .lhs = plan.cond, .rhs = plan.header, .aux = clone_header });
    const disp_preds_start: u32 = @intCast(f.block_preds.items.len);
    try f.block_preds.append(a, plan.pre);
    try f.blocks.append(a, .{
        .inst_start = disp_start,
        .inst_end = @intCast(f.insts.len),
        .preds_start = disp_preds_start,
        .preds_len = 1,
    });

    // Rewrite outside uses of hoisted constants to point at `disp`'s dominating copy.
    if (escaped_consts.items.len != 0) {
        for (0..old_blk_len) |bi| {
            if (in_plan.get(bi)) continue;
            const info = f.blocks.items[bi];
            for (info.inst_start + 1..info.inst_end) |u| {
                var inputs = f.operands(u);
                while (inputs.next()) |input| {
                    if (input.value < old_inst_len and hoisted_const[input.value] != NONE) {
                        input.set(f, @intCast(u), hoisted_const[input.value]);
                    }
                }
            }
        }
    }

    // Redirect `pre -> header` to `pre -> disp`, and update `header`'s entry predecessor & phis to `disp`.
    cfg.retarget(f, plan.pre, plan.header, disp);
    const h_info = f.blocks.items[plan.header];
    const h_preds = f.block_preds.items[h_info.preds_start..][0..h_info.preds_len];
    for (h_preds) |*p| {
        if (p.* == plan.pre) p.* = disp;
    }
    var h_phi = h_info.inst_start + 1;
    while (h_phi < h_info.inst_end and f.insts.items(.op)[h_phi] == .phi) : (h_phi += 1) {
        const px = f.insts.get(h_phi);
        for (f.phi_incomings.items[px.lhs..][0..px.rhs]) |*inc| {
            if (inc.block == plan.pre) inc.block = disp;
        }
    }

    // 2. Build block & instruction maps for cloning `plan.blocks`.
    const to = try s.alloc(Block, f.blocks.items.len);
    for (to, 0..) |*dst, i| dst.* = @intCast(i);
    for (plan.blocks, 0..) |b, k| to[b] = clone_base + @as(Block, @intCast(k));
    assert(to[plan.header] == clone_header);
    assert(to[disp] == disp);

    const map = try s.alloc(Id, old_inst_len);
    for (map, 0..) |*dst, i| dst.* = @intCast(i);
    var next_id: Id = @intCast(f.insts.len);
    for (plan.blocks) |b| {
        const info = f.blocks.items[b];
        for (info.inst_start..info.inst_end) |i| {
            map[i] = next_id;
            next_id += 1;
        }
    }

    // 3. Emit cloned loop blocks (with `cond` fixed to `c0`) and fix `cond` to `c1` in original blocks.
    for (plan.blocks) |b| {
        const info = f.blocks.items[b];
        const new_b = to[b];
        const start: u32 = @intCast(f.insts.len);
        for (info.inst_start..info.inst_end - 1) |i| {
            var x = f.insts.get(i);
            try relocated(a, f, i, &x, map, to);
            assert(map[i] == f.insts.len);
            try f.insts.append(a, x);
            if (x.op != .block and x.op != .const_u64) {
                try copies.append(s, .{ .value = @intCast(i), .block = new_b, .copy = map[i] });
            }
        }

        const term_idx = info.inst_end - 1;
        const orig_term = f.insts.get(term_idx);
        var clone_term = orig_term;
        try relocated(a, f, term_idx, &clone_term, map, to);
        if (orig_term.op == .branch and orig_term.lhs == plan.cond) {
            var fixed_orig = orig_term;
            fixed_orig.lhs = c1;
            f.insts.set(term_idx, fixed_orig);
            clone_term.lhs = c0;
        }
        assert(map[term_idx] == f.insts.len);
        try f.insts.append(a, clone_term);

        // Predecessor list of `new_b`: mapped from `b`'s current preds (`disp` maps to `disp`).
        const preds_start: u32 = @intCast(f.block_preds.items.len);
        const orig_preds = f.predsOf(b);
        try f.block_preds.ensureUnusedCapacity(a, orig_preds.len);
        for (0..orig_preds.len) |k| {
            f.block_preds.appendAssumeCapacity(to[f.predsOf(b)[k]]);
        }
        try f.blocks.append(a, .{
            .inst_start = start,
            .inst_end = @intCast(f.insts.len),
            .preds_start = preds_start,
            .preds_len = @intCast(orig_preds.len),
        });

        // Connect cloned exit edges to outside blocks and update their phis.
        for (orig_term.edges()) |out| {
            if (out != NONE and mem.findScalar(Block, plan.blocks, out) == null) {
                try thread.arrive(a, f, out, b, new_b, map, 0);
            }
        }
    }
}

fn relocated(a: A, f: *F, i: usize, x: *ssa.Inst, map: []const Id, to: []const Block) !void {
    try f.phi_incomings.ensureUnusedCapacity(a, if (x.op == .phi) x.rhs else 0);
    try f.call_args.ensureUnusedCapacity(a, switch (x.op.operands()) {
        .arguments, .indirect => x.rhs,
        else => 0,
    });
    try relocate(a, f, f, i, x, map, .{ .starts = to, .ends = to });
}

// ============================================================================
// Tests
// ============================================================================

test "loop_unswitch hoists invariant branch out of loop and preserves zero-trip and multi-trip results" {
    const a = testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "mode_loop", &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const arm_xor = try b.createBlock();
    const arm_add = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    const mode = try b.param(1);
    const key = try b.param(2);
    const is_xor = try b.cmp(.cmp_eq, mode, try b.constU64(1));
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const acc = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    try b.branch(is_xor, arm_xor, arm_add);
    b.switchToBlock(arm_xor);
    try b.writeVar(1, arm_xor, try b.add(acc, try b.bitXor(i, key)));
    try b.jump(latch);
    b.switchToBlock(arm_add);
    try b.writeVar(1, arm_add, try b.add(acc, try b.add(i, key)));
    try b.jump(latch);
    b.switchToBlock(latch);
    try b.writeVar(0, latch, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.ret(acc);

    const orig = try b.finish();
    defer {
        var o = orig;
        o.deinit(a);
    }
    var opt = try orig.clone(a);
    defer opt.deinit(a);

    try testing.expect(try run(a, &opt, a));
    try ssa.validateFunc(a, &opt, null);
    _ = try cfg.simplify(a, &opt, a, null);
    try ssa.validateFunc(a, &opt, null);

    // Neither specialized loop contains an invariant branch anymore (idempotent on re-run).
    try testing.expect(!try run(a, &opt, a));

    for ([_]u64{ 0, 1, 7, 25 }) |len| {
        for ([_]u64{ 0, 1, 2 }) |md| {
            var interp_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 16 });
            var interp_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 16 });
            const r0 = try interp_orig.run(&orig, &.{ .{ .word = len }, .{ .word = md }, .{ .word = 0xa5 } });
            const r1 = try interp_opt.run(&opt, &.{ .{ .word = len }, .{ .word = md }, .{ .word = 0xa5 } });
            try testing.expectEqual(try r0.bits(), try r1.bits());
        }
    }
}

test "loop_unswitch hoists escaping loop-defined const_u64 to preserve mandatory constant operands" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "vshuf_const", &.{ .u64, .u64, .ptr }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const t_arm = try b.createBlock();
    const f_arm = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    const flag = try b.param(1);
    const ptr = try b.param(2);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const mask = try b.constU64(0x1b);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    try b.branch(flag, t_arm, f_arm);
    b.switchToBlock(t_arm);
    try b.jump(latch);
    b.switchToBlock(f_arm);
    try b.jump(latch);
    b.switchToBlock(latch);
    try b.writeVar(0, latch, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    const vec = try b.load128(.u8x16, ptr, 0);
    const shuf = try b.v128(.vshuf_u32x4, vec, mask);
    try b.store128(ptr, shuf, 0);
    try b.ret(null);
    var f = try b.finish();
    defer f.deinit(a);
    try ssa.validateFunc(a, &f, null);
    try testing.expect(try run(a, &f, a));
    try ssa.validateFunc(a, &f, null);
}
