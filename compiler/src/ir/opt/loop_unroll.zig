//! Unrolls small counted scalar and vector loops (2x/4x) in exact sequential program order, splitting exact
//! associative integer/bitwise reductions into independent accumulators with a balanced epilogue tree reduction and
//! leaving the original loop as the remainder and exit handler. Runs after `loop_lanes.zig` so auto-vectorized loops
//! and their short tail loops stay intact.
//!
//! Why every program observes the same result:
//! - `loop_lanes.Draft.limit` proves a conservative lower bound `turns` on iterations whose count-only exits all stay
//!   in the loop without overflow or underflow, so every turn in `aligned = turns & ~(uf - 1)` is guaranteed to
//!   execute.
//! - Each group executes `uf` consecutive turns strictly in original order (all loads, stores, integer ops, and
//!   IEEE-754 floating-point roundings happen in the exact same sequence), then enters the original loop for the
//!   remaining turns and final exit.
//! - Multi-accumulator splitting applies strictly to exact associative+commutative integer wrapping addition and
//!   bitwise `xor`/`or`/`and` reductions whose phi and update op have no other in-loop uses; IEEE-754 floating-point
//!   and saturating ops are never reassociated.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cost = @import("cost.zig");
const loop_form = @import("loop_form.zig");
const loop_lanes = @import("loop_lanes.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Form = loop_form.Form;
const Reader = loop_form.Reader;
const Sum = loop_form.Sum;
const Draft = loop_lanes.Draft;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const ArrayList = std.ArrayList;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const assert = std.debug.assert;
const math = std.math;
const mem = std.mem;
const testing = std.testing;

pub const factor: u32 = 4;
const max_blocks: u32 = 6;
const max_body_insts: u32 = 24;
const max_total_insts: u32 = 48;
const max_phis: u32 = 8;
const max_unrolled_phis: u32 = 12;
const max_vec_regs_128: u32 = 12;
const max_vec_insts_4x: u32 = 10;
const max_vec_insts_2x: u32 = 16;
const max_vec_body_4x: u32 = 18;
const max_vec_stream_ops: u32 = 3;
const max_split_scalar_phis: u32 = 6;
const max_loops_per_func: u32 = 8;
const max_growth_insts: u32 = 256;

comptime {
    assert(math.isPowerOfTwo(factor));
    assert(factor >= 2);
    assert(max_total_insts >= max_body_insts);
    assert(max_unrolled_phis >= max_phis);
    assert(max_vec_insts_2x >= max_vec_insts_4x);
}

/// Cheap pre-filter: requires non-cold, bounded size, phi edges, and at least one backedge in block order so
/// loop-free functions with `if/else` phis do not trigger dominator analysis.
pub fn candidate(f: *const F) bool {
    if (f.attrs.cold or f.machine != null or f.blocks.items.len < 2 or f.insts.len > cost.flow_insts) return false;
    if (f.phi_incomings.items.len < 2) return false;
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
    const r = try Reader.look(s, f, &.{}) orelse return false;
    const heads = try r.heads();
    var learned = false;
    var drafts: ArrayList(*Draft) = .empty;
    var added_insts: u32 = 0;

    for (heads) |head| {
        if (drafts.items.len >= max_loops_per_func or added_insts >= max_growth_insts) break;
        if (!eligibleShape(r, head)) continue;
        if (!learned) {
            _ = try r.know();
            learned = true;
        }
        const form = try s.create(Form);
        form.* = try r.form(head);
        const d = try buildDraft(s, r, form) orelse continue;
        const growth: u32 = @intCast(d.insts.items.len + d.blocks);
        if (growth > max_growth_insts - added_insts) continue;
        added_insts += growth;
        assert(added_insts <= max_growth_insts);
        try drafts.append(s, d);
    }

    if (drafts.items.len == 0) return false;
    for (drafts.items) |d| try d.commit(a, f);
    try @import("cfg.zig").rebuildPreds(a, f);
    return true;
}

/// Fast structural filter before computing full range facts: single entry, single latch, innermost, linear chain of
/// up to `max_blocks` blocks, pure scalar or 128-bit SSA vector arithmetic/memory ops only, small body, and bounded
/// header phis.
fn eligibleShape(r: *const Reader, head: Block) bool {
    const f = r.f;
    const preds = f.predsOf(head);
    // Single outside entry and single backedge latch; also skips dynamic remainder loops (3 predecessors).
    if (preds.len != 2) return false;
    const back0 = r.tree.dominates(head, preds[0]);
    const back1 = r.tree.dominates(head, preds[1]);
    if (back0 == back1) return false;
    const entry = preds[@intFromBool(back0)];
    if (r.tree.rpo_num[entry] == NONE) return false;
    const entry_end = f.terminator(entry);
    if (entry_end.op == .branch and entry_end.rhs == entry_end.aux) return false;
    // Skip remainder loops fed directly, via a reduction epilogue / rotated guard, or via a `loop_lanes` merge block.
    if (isUnrollPair(r, entry, head)) return false;
    if (f.predsOf(entry).len == 1 and isUnrollPair(r, f.predsOf(entry)[0], entry)) return false;
    if (isVectorTailOfSelfLoop(r, entry, head)) return false;

    var block_count: u32 = 0;
    var body_insts: u32 = 0;
    var total_insts: u32 = 0;
    var phi_count: u32 = 0;
    var b = head;
    while (b != NONE) : (b = if (b == head) r.nodes[head].first else r.nodes[b].next) {
        if (b != head and r.nodes[b].header) return false;
        block_count += 1;
        if (block_count > max_blocks) return false;
        if (b != head and f.predsOf(b).len != 1) return false;
        const info = f.blocks.items[b];
        const term = f.terminator(b);
        if (term.op == .branch and term.rhs == term.aux) return false;
        if (term.op != .branch and term.op != .jump) return false;

        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const x = f.insts.get(i);
            if (x.ty.isVector() and x.ty.byteWidth() != 16) return false;
            if (x.op == .phi) {
                if (b == head) {
                    phi_count += 1;
                    if (phi_count > max_phis) return false;
                }
                continue;
            }
            if (!allowedBodyOp(x)) return false;
            total_insts += 1;
            if (total_insts > max_total_insts) return false;
            switch (x.op) {
                .nop, .const_u64, .copy, .reinterpret => {},
                else => {
                    body_insts += 1;
                    if (body_insts > max_body_insts + max_blocks) return false;
                },
            }
        }
    }
    return phi_count >= 1 and body_insts >= 1;
}

/// True when any block in the natural loop headed at `head` contains vector instructions or vector-typed values.
fn loopHasVectorOps(r: *const Reader, head: Block) bool {
    const f = r.f;
    var b = head;
    while (b != NONE) : (b = if (b == head) r.nodes[head].first else r.nodes[b].next) {
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const x = f.insts.get(i);
            if (x.ty.isVector()) return true;
            switch (x.op) {
                .load128, .store128, .v128, .vfma, .encoded, .peek128, .vector => return true,
                else => {},
            }
        }
    }
    return false;
}

/// True when `head` is a short vector tail loop entered from a 2-predecessor merge block (`entry`) whose phi carries
/// an induction value forward from a preceding vector self-loop (as emitted by `loop_lanes.zig`).
fn isVectorTailOfSelfLoop(r: *const Reader, entry: Block, head: Block) bool {
    const f = r.f;
    const entry_preds = f.predsOf(entry);
    if (entry_preds.len != 2) return false;
    const entry_term = f.terminator(entry);
    if (entry_term.op != .branch or (entry_term.rhs != head and entry_term.aux != head)) return false;
    if (!loopHasVectorOps(r, head)) return false;

    const entry_info = f.blocks.items[entry];
    const head_info = f.blocks.items[head];
    for (entry_preds) |p| {
        if (!r.nodes[p].header or r.nodes[p].first != NONE) continue;
        const p_term = f.terminator(p);
        if (p_term.op != .branch or p_term.rhs == p_term.aux) continue;
        const loops_self = p_term.rhs == p or p_term.aux == p;
        const exits_to_entry = p_term.rhs == entry or p_term.aux == entry;
        if (!loops_self or !exits_to_entry or !loopHasVectorOps(r, p)) continue;
        const p_info = f.blocks.items[p];

        var hp = head_info.inst_start + 1;
        while (hp < head_info.inst_end and f.insts.items(.op)[hp] == .phi) : (hp += 1) {
            const from_entry = for (f.phiArgsOf(hp)) |arg| {
                if (arg.block == entry) break arg.value;
            } else continue;
            if (from_entry <= entry_info.inst_start or from_entry >= entry_info.inst_end) continue;
            if (f.insts.items(.op)[from_entry] != .phi) continue;
            for (f.phiArgsOf(from_entry)) |earg| {
                if (earg.block == p and earg.value > p_info.inst_start and earg.value < p_info.inst_end) return true;
            }
        }
    }
    return false;
}

/// True when `head` is a single-block vector self-loop generated by `loop_lanes.zig` (`large` exiting to `after` ->
/// `small`, or single-tier `top` exiting to `back` -> `orig_head` alongside `enter -> orig_head`).
fn isLanedVectorLoop(r: *const Reader, head: Block, target: Block) bool {
    const f = r.f;
    if (head == NONE or target == NONE or head == target) return false;
    if (!r.nodes[head].header or r.nodes[head].first != NONE) return false;
    if (r.nodes[target].header) return false;
    const head_term = f.terminator(head);
    if (head_term.op != .branch or head_term.rhs == head_term.aux) return false;
    if (head_term.rhs != head and head_term.aux != head) return false;
    if (head_term.rhs != target and head_term.aux != target) return false;
    if (f.predsOf(target).len < 2) return false;

    const target_term = f.terminator(target);
    // Two-tier `loop_lanes`: `large` exits to merge block `after`, which branches to vector tail `small`.
    if (target_term.op == .branch and target_term.rhs != target_term.aux) {
        const target_info = f.blocks.items[target];
        const head_info = f.blocks.items[head];
        for ([2]Block{ target_term.rhs, target_term.aux }) |succ| {
            if (succ == NONE or succ == head or !r.nodes[succ].header or !loopHasVectorOps(r, succ)) continue;
            const succ_info = f.blocks.items[succ];
            var sp = succ_info.inst_start + 1;
            while (sp < succ_info.inst_end and f.insts.items(.op)[sp] == .phi) : (sp += 1) {
                const from_target = for (f.phiArgsOf(sp)) |arg| {
                    if (arg.block == target) break arg.value;
                } else continue;
                if (from_target <= target_info.inst_start or from_target >= target_info.inst_end) continue;
                if (f.insts.items(.op)[from_target] != .phi) continue;
                for (f.phiArgsOf(from_target)) |targ| {
                    if (targ.block == head and targ.value > head_info.inst_start and targ.value < head_info.inst_end) {
                        return true;
                    }
                }
            }
        }
    }
    // Single-tier `loop_lanes`: `top` exits to merge block `back`, which jumps (or branches on a
    // bottom-tested loop exit) to `orig_head` while an outer bypass block dominating `head` also
    // enters `orig_head` directly (`turns < lanes`).
    if (target_term.op == .jump or (target_term.op == .branch and target_term.rhs != target_term.aux)) {
        for (target_term.edges()) |orig_head| {
            if (orig_head == NONE or orig_head == head or !r.nodes[orig_head].header) continue;
            for (f.predsOf(orig_head)) |p| {
                if (p == target or r.tree.dominates(orig_head, p)) continue;
                if (r.tree.dominates(p, head)) return true;
            }
        }
    }
    return false;
}

/// True when `v` is an associative tree-reduction instruction in `mid_info` whose leaves come from `main_info`.
fn isSplitEpilogueValue(
    f: *const F,
    main_info: ssa.BlockInfo,
    mid_info: ssa.BlockInfo,
    v: Id,
    depth: u8,
) bool {
    if (depth == 0 or v <= mid_info.inst_start or v >= mid_info.inst_end) return false;
    const x = f.insts.get(v);
    if (AssocOp.fromInst(x) == null) return false;
    for ([2]Id{ x.lhs, x.rhs }) |side| {
        const in_main = side > main_info.inst_start and side < main_info.inst_end;
        if (!in_main and !isSplitEpilogueValue(f, main_info, mid_info, side, depth - 1)) return false;
    }
    return true;
}

/// True when `main_head` is a single-block self-loop whose only exit reaches loop header `rem_head` (directly, via a
/// single-predecessor reduction epilogue jump block, or via a single rotated entry-guard branch block) with matching
/// vector-ness and carried phis.
fn isUnrollPair(r: *const Reader, main_head: Block, target: Block) bool {
    const f = r.f;
    if (main_head == NONE or target == NONE or main_head == target) return false;
    if (!r.nodes[main_head].header or r.nodes[main_head].first != NONE) return false;
    const term = f.terminator(main_head);
    if (term.op != .branch or term.rhs == term.aux) return false;
    const loops_self = term.rhs == main_head or term.aux == main_head;
    const exits_to_target = term.rhs == target or term.aux == target;
    if (!loops_self or !exits_to_target) return false;

    const rem_head: Block, const rem_pred: Block, const has_mid: bool, const mid_is_jump: bool =
        if (r.nodes[target].header)
            .{ target, main_head, false, false }
        else blk: {
            if (f.predsOf(target).len != 1 or f.predsOf(target)[0] != main_head) return false;
            const mid_term = f.terminator(target);
            if (mid_term.op == .jump and r.nodes[mid_term.aux].header) {
                break :blk .{ mid_term.aux, target, true, true };
            }
            // After loop rotation, `target` is the entry guard (possibly merged with a reduction epilogue) branching
            // into the rotated remainder header.
            if (mid_term.op != .branch or mid_term.rhs == mid_term.aux) return false;
            if (r.nodes[mid_term.rhs].header) break :blk .{ mid_term.rhs, target, true, false };
            if (r.nodes[mid_term.aux].header) break :blk .{ mid_term.aux, target, true, false };
            return false;
        };
    if (rem_head == main_head) return false;
    if (loopHasVectorOps(r, main_head) != loopHasVectorOps(r, rem_head)) return false;

    const main_info = f.blocks.items[main_head];
    const rem_info = f.blocks.items[rem_head];
    const mid_info = f.blocks.items[rem_pred];
    if (has_mid) {
        // Epilogue/guard blocks never touch memory or call functions.
        for (mid_info.inst_start + 1..mid_info.inst_end - 1) |mi| {
            const mx = f.insts.get(mi);
            if (mx.op.isSideEffecting() or mx.op.readsMemory()) return false;
        }
    }

    var main_phis: u32 = 0;
    var p = main_info.inst_start + 1;
    while (p < main_info.inst_end and f.insts.items(.op)[p] == .phi) : (p += 1) main_phis += 1;
    var rem_phis: u32 = 0;
    var from_main_defs: u32 = 0;
    var from_mid_splits: u32 = 0;
    p = rem_info.inst_start + 1;
    while (p < rem_info.inst_end and f.insts.items(.op)[p] == .phi) : (p += 1) {
        var from_pred = for (f.phiArgsOf(p)) |arg| {
            if (arg.block == rem_pred) break arg.value;
        } else return false;
        // Through an intermediate epilogue/guard block, unwrap a single-predecessor phi or copy back to `main_head`.
        if (has_mid and from_pred > mid_info.inst_start and from_pred < mid_info.inst_end) {
            const gx = f.insts.get(from_pred);
            if (gx.op == .phi and gx.rhs == 1) {
                from_pred = f.phiArgsOf(from_pred)[0].value;
            } else if (gx.op == .copy) {
                from_pred = gx.lhs;
            }
        }
        const in_main = from_pred > main_info.inst_start and from_pred < main_info.inst_end;
        const in_mid_split = has_mid and isSplitEpilogueValue(f, main_info, mid_info, from_pred, 4);
        if (in_main) {
            from_main_defs += 1;
        } else if (in_mid_split) {
            from_mid_splits += 1;
        } else {
            // A carried value defined outside the loop (e.g. a forwarded parameter) still matches a backedge of
            // `main_head` or a trivial invariant backedge of `rem_head`.
            const matches_main_back = blk: {
                var mp = main_info.inst_start + 1;
                while (mp < main_info.inst_end and f.insts.items(.op)[mp] == .phi) : (mp += 1) {
                    for (f.phiArgsOf(mp)) |arg| {
                        if (arg.block == main_head and arg.value == from_pred) break :blk true;
                    }
                }
                break :blk false;
            };
            const matches_rem_back = blk: {
                for (f.phiArgsOf(p)) |arg| {
                    if (arg.block != rem_pred and arg.value == from_pred) break :blk true;
                }
                break :blk false;
            };
            if (!matches_main_back and !matches_rem_back) return false;
        }
        rem_phis += 1;
    }
    if (mid_is_jump and from_mid_splits == 0) return false;
    const min_main_phis = rem_phis + from_mid_splits;
    const max_main_phis = rem_phis + from_mid_splits * (factor - 1) + 1;
    return rem_phis >= 1 and from_main_defs >= 1 and main_phis >= min_main_phis and main_phis <= max_main_phis;
}

fn allowedBodyOp(x: ssa.Inst) bool {
    return switch (x.op) {
        .nop,
        .const_u64,
        .str_ptr,
        .global_addr,
        .extern_addr,
        .thread_addr,
        .fn_ptr,
        .add,
        .sub,
        .mul,
        .umulh,
        .smulh,
        .adds_c,
        .subs_b,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .ror,
        .ror32,
        .cmp_eq,
        .cmp_ne,
        .cmp_lt,
        .cmp_le,
        .cmp_ult,
        .cmp_ule,
        .select,
        .gep,
        .fadd,
        .fsub,
        .fmul,
        .fdiv,
        .fneg,
        .fsqrt,
        .fcmp_eq,
        .fcmp_ne,
        .fcmp_lt,
        .fcmp_le,
        .reinterpret,
        .float_resize,
        .u64_to_f64,
        .i64_to_f64,
        .f64_to_u64,
        .f64_to_i64,
        .load8,
        .load16,
        .load32,
        .load64,
        .load128,
        .store8,
        .store16,
        .store32,
        .store64,
        .store128,
        => true,
        .v128 => blk: {
            if (ssa.VectorOp.isWideAny(x.aux)) break :blk false;
            const vop = ssa.VectorOp.decode(x.aux) orelse break :blk false;
            break :blk vop.valued();
        },
        .vfma => x.ty == .f32x4 or x.ty == .f64x2,
        .encoded => (x.ty.isVector() and x.ty.byteWidth() == 16) or x.ty.isInt(),
        .copy => ssa.Borrow.decode(x) == null,
        else => false,
    };
}

/// Returns the constant step magnitude of a moving counter exit comparison, or null if unsupported/invariant.
fn movingExitStride(r: *const Reader, form: *const Form, e: loop_form.Exit) ?u64 {
    if (!e.asks.onlyCount() or !form.has(r.store.home[e.cond])) return null;
    const x = r.f.insts.get(e.cond);
    // Reject non-comparison opcodes before reading `lhs`/`rhs`: `onlyCount()` also covers unary/constant ops.
    switch (x.op) {
        .cmp_ne, .cmp_eq, .cmp_ult, .cmp_ule, .cmp_lt, .cmp_le => {},
        else => return null,
    }
    const l = form.sums.get(x.lhs) orelse Sum.of(x.lhs);
    const rv = form.sums.get(x.rhs) orelse Sum.of(x.rhs);
    if (!form.regular(r, l) or !form.regular(r, rv)) return null;
    if (l.turn.by != null or rv.turn.by != null) return null;
    const dl: i64 = @bitCast(l.turn.at);
    const dr: i64 = @bitCast(rv.turn.at);
    if (dl == 0 and dr == 0) return null;
    return switch (x.op) {
        .cmp_ne, .cmp_eq => blk: {
            const diff = l.plus(rv, math.maxInt(u64)) orelse return null;
            const d: i64 = @bitCast(diff.turn.at);
            break :blk if (d == 0) null else @abs(d);
        },
        .cmp_ult, .cmp_ule, .cmp_lt, .cmp_le => blk: {
            if (dl != 0 and dr == 0) break :blk @abs(dl);
            if (dr != 0 and dl == 0) break :blk @abs(dr);
            if (dl == dr and rv.less(l) != null and rv.less(l).? != 0) break :blk @abs(dl);
            break :blk null;
        },
        else => unreachable,
    };
}

/// Counts non-trivial body instructions, excluding pure comparisons used only by loop exit branches.
fn countBodyInsts(f: *const F, form: *const Form, exit_only: Bitset) u32 {
    var count: u32 = 0;
    for (form.blocks) |b| {
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            if (exit_only.get(i)) continue;
            switch (f.insts.items(.op)[i]) {
                .phi, .nop, .const_u64, .copy, .reinterpret => {},
                else => count += 1,
            }
        }
    }
    return count;
}

/// Marks exit comparison instructions that have no non-terminator uses inside the loop blocks.
fn markExitOnly(s: A, r: *const Reader, form: *const Form) !Bitset {
    const f = r.f;
    var used_in_body = try Bitset.init(s, f.insts.len);
    for (form.blocks) |b| {
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            var inputs = f.operands(i);
            while (inputs.next()) |input| {
                if (input.value < f.insts.len) used_in_body.set(input.value);
            }
        }
    }
    var exit_only = try Bitset.init(s, f.insts.len);
    for (form.exits) |e| {
        if (e.cond < f.insts.len and form.has(r.store.home[e.cond]) and !used_in_body.get(e.cond)) {
            if (f.insts.items(.op)[e.cond].isCompare()) exit_only.set(e.cond);
        }
    }
    return exit_only;
}

/// Avoid unrolling when a non-address integer `add`/`sub` combines a moving counter with a non-regular value:
/// scalar reassociation turns `add(acc, add(i0, k))` into `add(add(acc, i0), k)`, adding a 3-operand LEA latency
/// penalty onto the loop-carried critical path.
fn addsCounterToCarried(r: *const Reader, form: *const Form) bool {
    const f = r.f;
    for (form.blocks) |b| {
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const x = f.insts.get(i);
            if (x.ty != .u64 or (x.op != .add and x.op != .sub)) continue;
            const ls = form.sums.get(x.lhs) orelse Sum.of(x.lhs);
            const rs = form.sums.get(x.rhs) orelse Sum.of(x.rhs);
            const l_reg = form.regular(r, ls);
            const r_reg = form.regular(r, rs);
            if (l_reg == r_reg) continue;
            const moving = if (l_reg) !ls.turn.none() else !rs.turn.none();
            const other = if (l_reg) x.rhs else x.lhs;
            if (moving and form.has(r.store.home[other])) return true;
        }
    }
    return false;
}

fn isLinearChain(f: *const F, form: *const Form, latch: Block) bool {
    if (form.blocks.len == 0 or form.blocks.len > max_blocks) return false;
    if (form.blocks[0] != form.head or form.blocks[form.blocks.len - 1] != latch) return false;
    for (1..form.blocks.len) |idx| {
        const preds = f.predsOf(form.blocks[idx]);
        if (preds.len != 1 or preds[0] != form.blocks[idx - 1]) return false;
    }
    return true;
}

const ControlCounter = struct {
    phi_idx: usize,
    step: u64,
};

/// Picks an existing header counter whose modular group sequence `start + 4*k*step (mod 2^64)` cannot hit
/// `end = start + aligned*step` early for `1 <= k < aligned / 4`.
/// - For `|step| == 1`: `aligned <= 2^64 - 4`, so `4*k*1 < 2^64` for all groups; even if `start + 4*k*step` wraps
///   across `2^64`, the displacement `4*k*step` never repeats mod `2^64` before `k = aligned / 4`.
/// - For a single exit with matched magnitude `mag == |step|`: `Draft.limit` divides `way <= 2^64 - 1` by `mag`, so
///   `aligned * mag <= 2^64 - 1 < 2^64`, keeping `aligned` strictly below the counter's modular period.
fn chooseControlCounter(form: *const Form, d: *const Draft, single_exit_stride: ?u64) ?ControlCounter {
    var fallback: ?ControlCounter = null;
    for (d.starts.items, 0..) |st, idx| {
        for (form.counters) |c| {
            if (c.phi != st.phi or c.step.by != null or c.step.at == 0) continue;
            const mag: u64 = @abs(@as(i64, @bitCast(c.step.at)));
            if (mag == 1) return .{ .phi_idx = idx, .step = c.step.at };
            if (single_exit_stride != null and mag == single_exit_stride.?) {
                fallback = .{ .phi_idx = idx, .step = c.step.at };
            }
        }
    }
    return fallback;
}

/// Exact associative and commutative binary operations eligible for multi-accumulator reduction splitting.
/// IEEE-754 floating-point ops and saturating ops are strictly excluded to preserve bit-exact semantics.
const AssocOp = union(enum) {
    scalar: ssa.Op,
    vec: ssa.VectorOp,

    fn fromInst(x: ssa.Inst) ?AssocOp {
        if (x.ty == .u64) {
            return switch (x.op) {
                .add, .bit_xor, .bit_or, .bit_and => .{ .scalar = x.op },
                else => null,
            };
        }
        if (x.op == .v128 and x.ty.isVector() and x.ty.byteWidth() == 16 and !ssa.VectorOp.isWideAny(x.aux)) {
            const vop = ssa.VectorOp.decode(x.aux) orelse return null;
            return switch (vop) {
                .vadd_u8x16,
                .vadd_u16x8,
                .vadd_u32x4,
                .vadd_u64x2,
                .vxor128,
                .vor128,
                .vand128,
                => .{ .vec = vop },
                else => null,
            };
        }
        return null;
    }

    fn identityWord(self: AssocOp) u64 {
        return switch (self) {
            .scalar => |op| if (op == .bit_and) math.maxInt(u64) else 0,
            .vec => |vop| if (vop == .vand128) math.maxInt(u64) else 0,
        };
    }

    fn emitCombine(self: AssocOp, d: *Draft, lhs: Id, rhs: Id) !Id {
        return switch (self) {
            .scalar => |op| try d.binary(op, lhs, rhs),
            .vec => |vop| try d.v128(vop, lhs, rhs),
        };
    }
};

const Plan = struct {
    latch: Block,
    exit_only: Bitset,
    single_exit_stride: ?u64,
    uf: u32,
    splits: []?AssocOp,
    has_splits: bool,
};

const VecMetrics = struct {
    vec_insts: u32 = 0,
    vec_phis: u32 = 0,
    vec_invariants: u32 = 0,
    max_stream_ops: u32 = 0,
};

fn measureVectorLoop(s: A, r: *const Reader, form: *const Form) !VecMetrics {
    const f = r.f;
    var m: VecMetrics = .{};
    var seen_inv: AutoHashMapUnmanaged(Id, void) = .empty;
    for (form.blocks) |b| {
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const x = f.insts.get(i);
            if (x.op == .phi) {
                if (b == form.head and x.ty.isVector()) m.vec_phis += 1;
                continue;
            }
            const is_vec_op = x.ty.isVector() or switch (x.op) {
                .load128, .store128, .v128, .vfma, .encoded => true,
                else => false,
            };
            if (is_vec_op) m.vec_insts += 1;
            var inputs = f.operands(i);
            while (inputs.next()) |in| {
                const v = in.value;
                if (v < f.insts.len and f.insts.items(.ty)[v].isVector() and !form.has(r.store.home[v])) {
                    try seen_inv.put(s, v, {});
                }
            }
        }
    }
    m.vec_invariants = @intCast(seen_inv.count());

    // Count how many 128-bit loads or stores already share the same stepping base stream (guards against re-unrolling
    // `loop_lanes` 4x vectorized loops while permitting 1x 128-bit and 1x 256-bit user vector loops).
    for (form.accesses, 0..) |a, idx| {
        if (a.width != 16 or a.how != .steps) continue;
        var same_stream: u32 = 1;
        for (form.accesses[idx + 1 ..]) |o| {
            if (o.width == 16 and o.write == a.write and o.how == .steps and
                o.place.turn.eql(a.place.turn) and a.place.less(o.place) != null)
            {
                same_stream += 1;
            }
        }
        m.max_stream_ops = @max(m.max_stream_ops, same_stream);
    }
    return m;
}

/// Identifies header phis updated solely by an exact associative+commutative reduction op with no other in-loop uses.
fn detectSplits(s: A, r: *const Reader, form: *const Form, latch: Block) ![]?AssocOp {
    const f = r.f;
    const head_info = f.blocks.items[form.head];
    var head_phis: ArrayList(Id) = .empty;
    var p = head_info.inst_start + 1;
    while (p < head_info.inst_end and f.insts.items(.op)[p] == .phi) : (p += 1) {
        try head_phis.append(s, p);
    }
    const splits = try s.alloc(?AssocOp, head_phis.items.len);
    @memset(splits, null);

    var in_loop_uses: AutoHashMapUnmanaged(Id, u32) = .empty;
    var latch_phi_uses: AutoHashMapUnmanaged(Id, u32) = .empty;
    for (form.blocks) |b| {
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end) |i| {
            const x = f.insts.get(i);
            if (b == form.head and x.op == .phi) {
                for (f.phiArgsOf(i)) |arg| {
                    if (arg.block == latch) {
                        const gop = try latch_phi_uses.getOrPutValue(s, arg.value, 0);
                        gop.value_ptr.* += 1;
                    }
                }
                continue;
            }
            var inputs = f.operands(i);
            while (inputs.next()) |in| {
                if (in.value < f.insts.len) {
                    const gop = try in_loop_uses.getOrPutValue(s, in.value, 0);
                    gop.value_ptr.* += 1;
                }
            }
        }
    }

    for (head_phis.items, 0..) |phi, idx| {
        const is_counter = for (form.counters) |c| {
            if (c.phi == phi) break true;
        } else false;
        if (is_counter) continue;
        const bv = for (f.phiArgsOf(phi)) |arg| {
            if (arg.block == latch) break arg.value;
        } else continue;
        if (bv == phi or bv >= f.insts.len or !form.has(r.store.home[bv])) continue;
        const x = f.insts.get(bv);
        const assoc = AssocOp.fromInst(x) orelse continue;
        const phi_ty = f.insts.items(.ty)[phi];
        const ty_ok = switch (assoc) {
            .scalar => phi_ty == .u64,
            .vec => phi_ty.isVector() and phi_ty.byteWidth() == 16,
        };
        if (!ty_ok) continue;
        if ((x.lhs == phi) == (x.rhs == phi)) continue;
        if ((in_loop_uses.get(phi) orelse 0) != 1) continue;
        if ((latch_phi_uses.get(phi) orelse 0) != 0) continue;
        if ((in_loop_uses.get(bv) orelse 0) != 0) continue;
        if ((latch_phi_uses.get(bv) orelse 0) != 1) continue;
        splits[idx] = assoc;
    }
    return splits;
}

/// Verifies loop-form semantics, register pressure, and profitability before allocating draft instructions.
fn analyzeLoop(s: A, r: *const Reader, form: *const Form) !?Plan {
    const f = r.f;
    if (form.refused != null or form.forks != 0 or form.steady != 0) return null;
    if (form.blocks.len == 0 or form.blocks.len > max_blocks or form.exits.len == 0) return null;
    // Empty counter-only loops (`while i < n { i += 1; }`) have no work to unroll.
    if (form.accesses.len == 0 and form.carried.len == 0) return null;
    // Already-unrolled main loop or `loop_lanes`-emitted vector loop.
    if (form.blocks.len == 1 and form.exits.len == 1) {
        if (isUnrollPair(r, form.head, form.exits[0].to)) return null;
        if (form.vectors and isLanedVectorLoop(r, form.head, form.exits[0].to)) return null;
    }

    var has_moving_exit = false;
    var single_exit_stride: ?u64 = null;
    for (form.exits) |e| {
        if (!e.asks.onlyCount()) return null;
        if (movingExitStride(r, form, e)) |stride| {
            has_moving_exit = true;
            if (form.exits.len == 1) single_exit_stride = stride;
        }
    }
    if (!has_moving_exit) return null;
    if (addsCounterToCarried(r, form)) return null;

    const latch = for (f.predsOf(form.head)) |p| {
        if (form.has(p)) break p;
    } else return null;
    if (!isLinearChain(f, form, latch)) return null;

    const exit_only = try markExitOnly(s, r, form);
    const body_insts = countBodyInsts(f, form, exit_only);
    if (body_insts == 0 or body_insts > max_body_insts) return null;

    const splits = try detectSplits(s, r, form, latch);
    const n_phis: u32 = @intCast(splits.len);
    var split_vec: u32 = 0;
    var split_scalar: u32 = 0;
    for (splits) |sp| {
        if (sp) |op| switch (op) {
            .vec => split_vec += 1,
            .scalar => split_scalar += 1,
        };
    }

    var uf: u32 = factor;
    var keep_vec_splits = false;
    var keep_scalar_splits = false;

    if (!form.vectors) {
        assert(split_vec == 0);
        keep_scalar_splits = split_scalar > 0 and n_phis + split_scalar * (uf - 1) <= max_split_scalar_phis;
    } else {
        const vm = try measureVectorLoop(s, r, form);
        if (vm.vec_insts == 0 or vm.vec_insts > max_vec_insts_2x) return null;
        if (vm.max_stream_ops > max_vec_stream_ops) return null;
        // Reserve 2 temporary 128-bit vector registers so unrolling never causes spills on 12-register banks.
        if (vm.vec_phis + vm.vec_invariants + 2 > max_vec_regs_128) return null;

        const can_4x_size = vm.vec_insts <= max_vec_insts_4x and body_insts <= max_vec_body_4x;
        const can_4x_split = split_vec > 0 and
            (vm.vec_phis - split_vec) + split_vec * 4 + vm.vec_invariants + 2 <= max_vec_regs_128 and
            n_phis + split_vec * 3 <= max_unrolled_phis;
        const can_2x_split = split_vec > 0 and
            (vm.vec_phis - split_vec) + split_vec * 2 + vm.vec_invariants + 2 <= max_vec_regs_128 and
            n_phis + split_vec <= max_unrolled_phis;

        if (split_vec > 0) {
            if (can_4x_size and can_4x_split) {
                uf = 4;
                keep_vec_splits = true;
            } else if (can_2x_split) {
                uf = 2;
                keep_vec_splits = true;
            } else {
                uf = if (can_4x_size) 4 else 2;
            }
        } else {
            uf = if (can_4x_size) 4 else 2;
        }
        const phis_so_far = n_phis + if (keep_vec_splits) split_vec * (uf - 1) else 0;
        const scalar_phis = n_phis - vm.vec_phis;
        keep_scalar_splits = split_scalar > 0 and
            scalar_phis + split_scalar * (uf - 1) <= max_split_scalar_phis and
            phis_so_far + split_scalar * (uf - 1) <= max_unrolled_phis;
    }

    var has_splits = false;
    for (splits) |*sp| {
        if (sp.*) |op| {
            const keep = switch (op) {
                .vec => keep_vec_splits,
                .scalar => keep_scalar_splits,
            };
            if (keep) has_splits = true else sp.* = null;
        }
    }
    assert(math.isPowerOfTwo(uf) and uf >= 2 and uf <= factor);
    return .{
        .latch = latch,
        .exit_only = exit_only,
        .single_exit_stride = single_exit_stride,
        .uf = uf,
        .splits = splits,
        .has_splits = has_splits,
    };
}

const EntrySetup = struct {
    enter_idx: u32,
    enter_block: Block,
    unroll_head: u32,
    ctrl: ?ControlCounter,
    end_val: Id,
    zero_u64: Id,
};

/// Emits the pre-loop guard computing `turns` and `aligned = turns & ~(uf - 1)`, branching around the unrolled loop
/// when zero.
fn emitEntry(d: *Draft, form: *const Form, plan: Plan) !?EntrySetup {
    const enter = d.block();
    d.now = enter;
    d.begin() catch |err| switch (err) {
        error.No => return null,
        error.OutOfMemory => return error.OutOfMemory,
    };
    if (d.starts.items.len == 0 or d.starts.items.len > max_phis) return null;
    assert(d.starts.items.len == plan.splits.len);

    const turns = d.limit() catch |err| switch (err) {
        error.No => return null,
        error.OutOfMemory => return error.OutOfMemory,
    };
    const known_turns = d.constant(turns);
    if (known_turns) |n| if (n < 2 * @as(u64, plan.uf)) return null;

    const aligned = try d.binary(.bit_and, turns, try d.word(~@as(u64, plan.uf - 1)));
    const ctrl = chooseControlCounter(form, d, plan.single_exit_stride);
    if (ctrl) |c| assert(c.phi_idx < d.starts.items.len);
    const end_val = if (ctrl) |c| blk: {
        const delta = try d.binary(.mul, aligned, try d.word(c.step));
        break :blk try d.binary(.add, d.starts.items[c.phi_idx].value, delta);
    } else aligned;
    const zero_u64 = if (ctrl == null) try d.word(0) else NONE;

    const unroll_head = d.block();
    const unroll_block = d.number(unroll_head);
    if (known_turns != null) {
        try d.jump(unroll_block);
    } else {
        const has_group = try d.binary(.cmp_ne, aligned, try d.word(0));
        try d.branch(has_group, unroll_block, form.head);
        try d.enters(enter, try d.before());
    }
    return .{
        .enter_idx = enter,
        .enter_block = d.number(enter),
        .unroll_head = unroll_head,
        .ctrl = ctrl,
        .end_val = end_val,
        .zero_u64 = zero_u64,
    };
}

fn buildDraft(s: A, r: *Reader, form: *const Form) !?*Draft {
    const plan = try analyzeLoop(s, r, form) orelse return null;
    const d = try Draft.init(s, r, form);
    d.least = 64;
    assert(d.latch() == plan.latch);

    const setup = try emitEntry(d, form, plan) orelse return null;
    try emitUnrollLoop(s, r, form, d, plan, setup);
    return d;
}

/// Emits shared identity constants in `enter_idx` (placed before `enter`'s terminator by `Draft.commit`) for all split
/// associative reduction phis.
fn emitSplitIdentities(s: A, d: *Draft, enter_idx: u32, splits: []const ?AssocOp) ![]Id {
    const ids = try s.alloc(Id, splits.len);
    @memset(ids, NONE);
    const saved = d.now;
    defer d.now = saved;
    d.now = enter_idx;

    var scalar_zero: Id = NONE;
    var scalar_ones: Id = NONE;
    var vec_zero: Id = NONE;
    var vec_ones: Id = NONE;
    for (splits, 0..) |sp, idx| {
        const op = sp orelse continue;
        const ones = op.identityWord() != 0;
        ids[idx] = switch (op) {
            .scalar => if (ones) blk: {
                if (scalar_ones == NONE) scalar_ones = try d.word(math.maxInt(u64));
                break :blk scalar_ones;
            } else blk: {
                if (scalar_zero == NONE) scalar_zero = try d.word(0);
                break :blk scalar_zero;
            },
            .vec => if (ones) blk: {
                if (vec_ones == NONE) {
                    const w = try d.word(math.maxInt(u64));
                    vec_ones = try d.v128(.vsplat64, w, w);
                }
                break :blk vec_ones;
            } else blk: {
                if (vec_zero == NONE) {
                    const w = try d.word(0);
                    vec_zero = try d.v128(.vsplat64, w, w);
                }
                break :blk vec_zero;
            },
        };
    }
    return ids;
}

/// Emits the `uf`-unrolled loop block: header phis first (keeping split `(lo, hi)` vector phi pairs adjacent per
/// turn for downstream 256-bit pairing), `uf` sequential body copies, latch branch, and optional balanced epilogue
/// reduction tree.
fn emitUnrollLoop(s: A, r: *const Reader, form: *const Form, d: *Draft, plan: Plan, setup: EntrySetup) !void {
    const f = r.f;
    const uf = plan.uf;
    const unroll_block = d.number(setup.unroll_head);
    const split_ids = if (plan.has_splits) try emitSplitIdentities(s, d, setup.enter_idx, plan.splits) else &.{};
    d.now = setup.unroll_head;

    const n_phis = d.starts.items.len;
    assert(n_phis >= 1);
    assert(n_phis <= max_phis);
    var phi_grid: [factor][]Id = undefined;
    for (0..uf) |t| {
        phi_grid[t] = try s.alloc(Id, n_phis);
        @memset(phi_grid[t], NONE);
    }
    const back_vals = try s.alloc(Id, n_phis);
    const counter_steps = try s.alloc(?u64, n_phis);
    for (d.starts.items, 0..) |st, idx| {
        const p = try d.phi(f.insts.items(.ty)[st.phi]);
        try d.give(p, setup.enter_block, st.value);
        phi_grid[0][idx] = p;
        back_vals[idx] = for (f.phiArgsOf(st.phi)) |arg| {
            if (arg.block == plan.latch) break arg.value;
        } else unreachable;
        counter_steps[idx] = for (form.counters) |c| {
            if (c.phi == st.phi and c.step.by == null) break c.step.at;
        } else null;
    }
    if (plan.has_splits) {
        for (1..uf) |t| {
            for (d.starts.items, 0..) |st, idx| {
                if (plan.splits[idx] == null) continue;
                const p = try d.phi(f.insts.items(.ty)[st.phi]);
                try d.give(p, setup.enter_block, split_ids[idx]);
                phi_grid[t][idx] = p;
            }
        }
    }
    const turn_phi = if (setup.ctrl == null) blk: {
        const p = try d.phi(.u64);
        try d.give(p, setup.enter_block, setup.zero_u64);
        break :blk p;
    } else NONE;

    const cur = try s.dupe(Id, phi_grid[0]);
    const next_cur = try s.alloc(Id, n_phis);
    var split_cur: [factor][]Id = undefined;
    for (0..uf) |t| split_cur[t] = try s.dupe(Id, phi_grid[t]);
    var turn0: AutoHashMapUnmanaged(Id, Id) = .empty;
    var map: AutoHashMapUnmanaged(Id, Id) = .empty;

    for (0..uf) |turn| {
        map.clearRetainingCapacity();
        for (d.starts.items, 0..) |st, idx| {
            const val = if (plan.splits[idx] != null) split_cur[turn][idx] else cur[idx];
            try map.put(s, st.phi, val);
            if (turn == 0) try turn0.put(s, st.phi, val);
        }
        try emitTurn(s, r, form, d, plan.exit_only, turn, uf, &turn0, &map);

        // Advance all loop-carried values simultaneously so swaps/cycles stay exact.
        const step_mul: u64 = turn + 1;
        for (d.starts.items, 0..) |st, idx| {
            if (plan.splits[idx] != null) {
                split_cur[turn][idx] = map.get(back_vals[idx]).?;
                next_cur[idx] = cur[idx];
            } else if (counter_steps[idx]) |step| {
                next_cur[idx] = try stepCounter(d, phi_grid[0][idx], f.insts.items(.ty)[st.phi], step, step_mul, uf);
            } else {
                const bv = back_vals[idx];
                next_cur[idx] = map.get(bv) orelse bv;
            }
        }
        @memcpy(cur, next_cur);
    }

    for (0..n_phis) |idx| {
        if (plan.splits[idx] != null) {
            for (0..uf) |t| try d.give(phi_grid[t][idx], unroll_block, split_cur[t][idx]);
        } else {
            try d.give(phi_grid[0][idx], unroll_block, cur[idx]);
        }
    }
    const more = if (setup.ctrl) |c|
        try d.binary(.cmp_ne, cur[c.phi_idx], setup.end_val)
    else blk: {
        const turn_next = try d.binary(.add, turn_phi, try d.word(uf));
        try d.give(turn_phi, unroll_block, turn_next);
        break :blk try d.binary(.cmp_ne, turn_next, setup.end_val);
    };
    if (!plan.has_splits) {
        try d.branch(more, unroll_block, form.head);
        try d.enters(setup.unroll_head, cur);
        return;
    }

    const epilogue = d.block();
    try d.branch(more, unroll_block, d.number(epilogue));
    try emitEpilogue(s, form, d, plan, epilogue, cur, split_cur[0..uf]);
}

/// Combines split accumulators in a balanced binary tree emitted level-by-level across all split phis so paired
/// 128-bit lanes stay adjacent for 256-bit backend pairing.
fn emitEpilogue(
    s: A,
    form: *const Form,
    d: *Draft,
    plan: Plan,
    epilogue: u32,
    cur: []const Id,
    split_cur: []const []Id,
) !void {
    d.now = epilogue;
    const n_phis = cur.len;
    const uf = plan.uf;
    assert(uf == 2 or uf == 4);

    const exit_vals = try s.dupe(Id, cur);
    if (uf == 2) {
        for (plan.splits, 0..) |sp, idx| {
            const op = sp orelse continue;
            exit_vals[idx] = try op.emitCombine(d, split_cur[0][idx], split_cur[1][idx]);
        }
    } else {
        const s01 = try s.alloc(Id, n_phis);
        const s23 = try s.alloc(Id, n_phis);
        for (plan.splits, 0..) |sp, idx| {
            const op = sp orelse continue;
            s01[idx] = try op.emitCombine(d, split_cur[0][idx], split_cur[1][idx]);
        }
        for (plan.splits, 0..) |sp, idx| {
            const op = sp orelse continue;
            s23[idx] = try op.emitCombine(d, split_cur[2][idx], split_cur[3][idx]);
        }
        for (plan.splits, 0..) |sp, idx| {
            const op = sp orelse continue;
            exit_vals[idx] = try op.emitCombine(d, s01[idx], s23[idx]);
        }
    }
    try d.jump(form.head);
    try d.enters(epilogue, exit_vals);
}

/// Computes `base +% step *% mult` in `ty`, preferring `gep` for small positive pointer strides so scalar address
/// folding absorbs offsets directly into load/store displacements.
fn stepCounter(d: *Draft, base: Id, ty: ssa.IrType, step: u64, mult: u64, uf: u32) !Id {
    if (step == 0) return base;
    if (ty == .ptr and step <= math.maxInt(u32) / uf) {
        return d.put(.{ .op = .gep, .ty = .ptr, .lhs = base, .rhs = try d.word(mult), .aux = @intCast(step) });
    }
    return d.binary(.add, base, try d.word(step *% mult));
}

fn emitTurn(
    s: A,
    r: *const Reader,
    form: *const Form,
    d: *Draft,
    exit_only: Bitset,
    turn: usize,
    uf: u32,
    turn0: *AutoHashMapUnmanaged(Id, Id),
    map: *AutoHashMapUnmanaged(Id, Id),
) !void {
    const f = r.f;
    for (form.blocks) |b| {
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const id: Id = @intCast(i);
            if (exit_only.get(i)) continue;
            const x = f.insts.get(i);
            if (x.op == .phi) {
                if (b == form.head) continue;
                // Non-header blocks in our linear chain have a single predecessor.
                const args = f.phiArgsOf(id);
                assert(args.len == 1);
                try map.put(s, id, map.get(args[0].value) orelse args[0].value);
                continue;
            }
            if (x.op == .nop) continue;

            if (turn > 0) {
                if (try reuseOrStep(r, form, d, id, x, turn, uf, turn0)) |reused| {
                    try map.put(s, id, reused);
                    continue;
                }
            }

            var cloned = x;
            if (cloned.op == .copy) {
                cloned.rhs = NONE;
                cloned.aux = NONE;
            }
            const new_id = if (cloned.op.operands() == .arguments) blk: {
                const src_args = f.callArgsOf(id);
                const mapped = try s.alloc(Id, src_args.len);
                for (src_args, mapped) |av, *out| out.* = map.get(av) orelse av;
                break :blk try d.putArgs(cloned, mapped);
            } else blk: {
                var inputs = cloned.directOperands();
                while (inputs.next()) |input| {
                    if (map.get(input.value)) |mapped| input.setDirect(&cloned, mapped);
                }
                break :blk try d.put(cloned);
            };
            try map.put(s, id, new_id);
            if (turn == 0) try turn0.put(s, id, new_id);
        }
    }
}

/// On turns 1..uf-1, reuses loop-invariant constants/sums and strength-reduces affine pointer/index steps off turn 0
/// (`gep(v0, turn, step)` / `add(v0, turn * step)`), enabling downstream displacement folding into `[base + disp]`.
fn reuseOrStep(
    r: *const Reader,
    form: *const Form,
    d: *Draft,
    id: Id,
    x: ssa.Inst,
    turn: usize,
    uf: u32,
    turn0: *const AutoHashMapUnmanaged(Id, Id),
) !?Id {
    const v0 = turn0.get(id) orelse return null;
    switch (x.op) {
        .const_u64, .str_ptr, .global_addr, .extern_addr, .thread_addr, .fn_ptr => return v0,
        else => {},
    }
    if (x.ty != .ptr and x.ty != .u64) return null;
    const sum = form.sums.get(id) orelse return null;
    if (!form.regular(r, sum) or sum.turn.by != null) return null;
    const step = sum.turn.at;
    if (step == 0) return v0;
    if (x.ty == .ptr and step <= math.maxInt(u32) / uf) {
        return try d.put(.{ .op = .gep, .ty = .ptr, .lhs = v0, .rhs = try d.word(turn), .aux = @intCast(step) });
    }
    if (x.ty == .u64 and step <= math.maxInt(u32) / uf) {
        return try d.binary(.add, v0, try d.word(step *% turn));
    }
    return null;
}

// ============================================================================
// Tests
// ============================================================================

fn storeWords(interp: *ssa.Interp, values: []const u64) !ssa.Interp.Value.Slot {
    const slot = try interp.allocate(@intCast(values.len * 8), 8);
    for (values, 0..) |v, k| {
        try interp.store(.{ .slot = slot }, @intCast(k * 8), 8, .{ .word = v });
    }
    return slot;
}

fn storeF64Slice(interp: *ssa.Interp, values: []const f64) !ssa.Interp.Value.Slot {
    return storeWords(interp, mem.bytesAsSlice(u64, mem.sliceAsBytes(values)));
}

fn expectSameRun(a: A, m: *const ssa.Module, orig: *const F, opt: *const F, args: []const ssa.Interp.Value) !void {
    var i_orig = ssa.Interp.init(a, m, .{ .fuel = 1 << 18 });
    var i_opt = ssa.Interp.init(a, m, .{ .fuel = 1 << 18 });
    try testing.expectEqual(
        try (try i_orig.run(orig, args)).bits(),
        try (try i_opt.run(opt, args)).bits(),
    );
}

fn buildHornerArray(a: A) !F {
    var b = try ssa.SsaBuilder.init(a, "horner_f64", &.{ .ptr, .u64, .f64 }, .f64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const coeffs = try b.param(0);
    const n = try b.param(1);
    const x = try b.param(2);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .f64);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constTyped(.f64, @bitCast(@as(f64, 0.0))));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const acc = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    const c = try b.reinterpret(try b.load64(try b.gep(coeffs, i, 8), 0), .f64);
    try b.writeVar(1, body, try b.fadd(try b.fmul(acc, x), c));
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.ret(acc);
    return b.finish();
}

fn buildDotF64(a: A) !F {
    var b = try ssa.SsaBuilder.init(a, "dot_f64", &.{ .ptr, .ptr, .u64 }, .f64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const pa = try b.param(0);
    const pb = try b.param(1);
    const n = try b.param(2);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .f64);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constTyped(.f64, @bitCast(@as(f64, 0.0))));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const sum = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
    b.switchToBlock(body);
    const va = try b.reinterpret(try b.load64(try b.gep(pa, i, 8), 0), .f64);
    const vb = try b.reinterpret(try b.load64(try b.gep(pb, i, 8), 0), .f64);
    try b.writeVar(1, body, try b.fadd(sum, try b.fmul(va, vb)));
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.ret(sum);
    return b.finish();
}

test "loop unroll preserves bit-exact IEEE-754 results for horner_f64 and dot_f64 across special values" {
    const a = testing.allocator;
    var m_horner: ssa.Module = .{};
    defer m_horner.deinit(a);
    _ = try m_horner.addFunction(a, try buildHornerArray(a));
    var m_dot: ssa.Module = .{};
    defer m_dot.deinit(a);
    _ = try m_dot.addFunction(a, try buildDotF64(a));

    var orig_horner = try m_horner.functions.items[0].clone(a);
    defer orig_horner.deinit(a);
    var orig_dot = try m_dot.functions.items[0].clone(a);
    defer orig_dot.deinit(a);

    _ = try @import("pipeline.zig").optimizeFunc(a, &m_horner.functions.items[0]);
    try ssa.validateFunc(a, &m_horner.functions.items[0], null);
    _ = try @import("pipeline.zig").optimizeFunc(a, &m_dot.functions.items[0]);
    try ssa.validateFunc(a, &m_dot.functions.items[0], null);

    // 4x unrolled main loop + 1x scalar remainder = 5 fmul/fadd pairs, and idempotent on re-run.
    try testing.expectEqual(
        @as(usize, 5),
        mem.countScalar(ssa.Op, m_horner.functions.items[0].insts.items(.op), .fmul),
    );
    try testing.expectEqual(@as(usize, 5), mem.countScalar(ssa.Op, m_dot.functions.items[0].insts.items(.op), .fmul));
    try testing.expect(!try run(a, &m_horner.functions.items[0], a));
    try testing.expect(!try run(a, &m_dot.functions.items[0], a));

    // Include non-associative magnitudes, signed zeros, true subnormals, infinities, and quiet NaNs.
    var xs: [100]f64 = undefined;
    var ys: [100]f64 = undefined;
    const subnormal: f64 = @bitCast(@as(u64, 1));
    const neg_zero: f64 = @bitCast(@as(u64, 1) << 63);
    for (0..100) |k| {
        const kf: f64 = @floatFromInt(k + 1);
        xs[k] = switch (k) {
            0 => neg_zero,
            1 => subnormal,
            2 => 1e-310,
            3 => 1e15,
            4 => -1e15,
            90 => math.inf(f64),
            91 => -math.inf(f64),
            95 => math.nan(f64),
            else => if (k % 5 == 0) 1e15 + kf else if (k % 5 == 1) -1e15 else kf * 0x1p-23 + 0.125,
        };
        ys[k] = switch (k) {
            0 => -0.0,
            1 => 2.0,
            2 => subnormal,
            else => if (k % 3 == 0) -0.3333333333333333 else kf * 0.07 - 1.5,
        };
    }
    const x_bits: u64 = @bitCast(@as(f64, 0.7777777777777778));

    for ([_]u64{ 0, 1, 2, 3, 4, 5, 7, 8, 9, 17, 92, 96, 100 }) |n| {
        var interp_orig = ssa.Interp.init(a, &m_horner, .{ .fuel = 1 << 18 });
        var interp_opt = ssa.Interp.init(a, &m_horner, .{ .fuel = 1 << 18 });
        const sx1 = try storeF64Slice(&interp_orig, &xs);
        const sx2 = try storeF64Slice(&interp_opt, &xs);
        const want_h = try (try interp_orig.run(&orig_horner, &.{
            .{ .slot = sx1 },
            .{ .word = n },
            .{ .word = x_bits },
        })).bits();
        const got_h = try (try interp_opt.run(&m_horner.functions.items[0], &.{
            .{ .slot = sx2 },
            .{ .word = n },
            .{ .word = x_bits },
        })).bits();
        try testing.expectEqual(want_h, got_h);

        var d_orig = ssa.Interp.init(a, &m_dot, .{ .fuel = 1 << 18 });
        var d_opt = ssa.Interp.init(a, &m_dot, .{ .fuel = 1 << 18 });
        const pa1 = try storeF64Slice(&d_orig, &xs);
        const pb1 = try storeF64Slice(&d_orig, &ys);
        const pa2 = try storeF64Slice(&d_opt, &xs);
        const pb2 = try storeF64Slice(&d_opt, &ys);
        const want_d = try (try d_orig.run(&orig_dot, &.{
            .{ .slot = pa1 },
            .{ .slot = pb1 },
            .{ .word = n },
        })).bits();
        const got_d = try (try d_opt.run(&m_dot.functions.items[0], &.{
            .{ .slot = pa2 },
            .{ .slot = pb2 },
            .{ .word = n },
        })).bits();
        try testing.expectEqual(want_d, got_d);
    }
}

test "loop unroll handles signed, unsigned, bottom-tested, non-unit strides, wrapping counters, and turn fallback" {
    const a = testing.allocator;
    const Case = enum {
        unsigned_lt,
        unsigned_le,
        signed_lt,
        bottom_tested,
        countdown_ne,
        pos_stride3,
        neg_stride2,
        stride_sign_bit,
        wrapping_ctrl,
        multi_exit_fallback,
    };
    inline for (std.enums.values(Case)) |case| {
        var b = try ssa.SsaBuilder.init(a, @tagName(case), &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const mid = if (case == .multi_exit_fallback) try b.createBlock() else head;
        const body = if (case == .bottom_tested) head else try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const start = try b.param(0);
        const end = try b.param(1);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        if (case == .wrapping_ctrl) try b.declareVar(2, .u64);
        try b.writeVar(0, entry, start);
        try b.writeVar(1, entry, try b.constU64(0x1234_5678));
        if (case == .wrapping_ctrl) try b.writeVar(2, entry, try b.constU64(math.maxInt(u64) - 2));
        if (case == .bottom_tested) {
            try b.branch(try b.cmp(.cmp_ult, start, end), head, exit);
        } else {
            try b.jump(head);
        }
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        const w = if (case == .wrapping_ctrl) try b.readVar(2, head) else NONE;
        if (case != .bottom_tested) {
            const cmp_op: ssa.Op = switch (case) {
                .unsigned_lt, .pos_stride3, .stride_sign_bit, .wrapping_ctrl, .multi_exit_fallback => .cmp_ult,
                .unsigned_le => .cmp_ule,
                .signed_lt => .cmp_lt,
                .countdown_ne, .neg_stride2 => .cmp_ne,
                .bottom_tested => unreachable,
            };
            try b.branch(try b.cmp(cmp_op, i, end), if (case == .multi_exit_fallback) mid else body, exit);
            if (case == .multi_exit_fallback) {
                b.switchToBlock(mid);
                try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(100)), body, exit);
            }
            b.switchToBlock(body);
        }
        const mix_in = if (case == .wrapping_ctrl) w else i;
        const next_acc = try b.bitXor(try b.mul(acc, try b.constU64(131)), mix_in);
        const next_i = switch (case) {
            .countdown_ne => try b.sub(i, try b.constU64(1)),
            .pos_stride3, .multi_exit_fallback => try b.add(i, try b.constU64(3)),
            .neg_stride2 => try b.sub(i, try b.constU64(2)),
            .stride_sign_bit => try b.add(i, try b.constU64(@as(u64, 1) << 63)),
            // Stride +2 on the exit counter forces `chooseControlCounter` to select the unit-stride wrapping `w`.
            .wrapping_ctrl => try b.add(i, try b.constU64(2)),
            else => try b.add(i, try b.constU64(1)),
        };
        try b.writeVar(0, body, next_i);
        try b.writeVar(1, body, next_acc);
        if (case == .wrapping_ctrl) try b.writeVar(2, body, try b.add(w, try b.constU64(1)));
        if (case == .bottom_tested) {
            try b.branch(try b.cmp(.cmp_ult, next_i, end), head, exit);
        } else {
            try b.jump(head);
        }
        try b.sealBlock(head);
        try b.sealBlock(exit);
        b.switchToBlock(exit);
        try b.ret(try b.readVar(1, exit));

        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try testing.expect(!try run(a, &f, a));

        const m: ssa.Module = .{};
        const pairs = switch (case) {
            .signed_lt => &[_][2]u64{
                .{ 0, 0 },
                .{ 5, 2 },
                .{ @bitCast(@as(i64, -5)), 5 },
                .{ @bitCast(@as(i64, math.maxInt(i64) - 6)), @bitCast(@as(i64, math.maxInt(i64))) },
                .{ @bitCast(@as(i64, math.minInt(i64))), @bitCast(@as(i64, math.minInt(i64) + 9)) },
            },
            .countdown_ne => &[_][2]u64{
                .{ 0, 0 },
                .{ 1, 0 },
                .{ 3, 0 },
                .{ 4, 0 },
                .{ 9, 0 },
                .{ 2, math.maxInt(u64) - 3 },
            },
            .pos_stride3, .multi_exit_fallback => &[_][2]u64{
                .{ 0, 0 },
                .{ 0, 1 },
                .{ 0, 12 },
                .{ 0, 14 },
                .{ 1, 31 },
                .{ 5, 2 },
            },
            .neg_stride2 => &[_][2]u64{
                .{ 0, 0 },
                .{ 2, 0 },
                .{ 8, 0 },
                .{ 18, 0 },
                .{ 4, math.maxInt(u64) - 5 },
            },
            .stride_sign_bit => &[_][2]u64{
                .{ 0, 0 },
                .{ 0, 1 },
                .{ 0, @as(u64, 1) << 63 },
                .{ 1, @as(u64, 1) << 63 },
            },
            .unsigned_le => &[_][2]u64{
                .{ 5, 2 },
                .{ 0, 0 },
                .{ 0, 3 },
                .{ 0, 4 },
                .{ 0, 9 },
                .{ math.maxInt(u64) - 6, math.maxInt(u64) - 1 },
            },
            .wrapping_ctrl => &[_][2]u64{
                .{ 0, 0 },
                .{ 7, 3 },
                .{ 0, 2 },
                .{ 0, 8 },
                .{ 0, 10 },
                .{ 0, 20 },
                .{ math.maxInt(u64) - 10, math.maxInt(u64) - 1 },
            },
            .unsigned_lt, .bottom_tested => &[_][2]u64{
                .{ 0, 0 },
                .{ 7, 3 },
                .{ 0, 1 },
                .{ 0, 3 },
                .{ 0, 4 },
                .{ 0, 5 },
                .{ 0, 8 },
                .{ 0, 9 },
                .{ math.maxInt(u64) - 7, math.maxInt(u64) },
                .{ math.maxInt(u64) - 3, math.maxInt(u64) },
            },
        };
        for (pairs) |pair| try expectSameRun(a, &m, &orig, &f, &.{ .{ .word = pair[0] }, .{ .word = pair[1] } });
    }
}

test "loop unroll skips unsafe shapes, unsupported exit ops, growth cap overflow, and empty loops" {
    const a = testing.allocator;

    // 1. Loop with a call must not unroll.
    {
        var b = try ssa.SsaBuilder.init(a, "has_call", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        try b.writeVar(1, body, try b.add(acc, try b.call(0, .u64, &.{i})));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try run(a, &f, a));
    }

    // 2. Loop reloading bound from memory (aliased store) must not unroll.
    {
        var b = try ssa.SsaBuilder.init(a, "aliased_bound", &.{ .ptr, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const bound_ptr = try b.param(0);
        const dst_ptr = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const cur_bound = try b.load64(bound_ptr, 0);
        try b.branch(try b.cmp(.cmp_ult, i, cur_bound), body, exit);
        b.switchToBlock(body);
        try b.store64(dst_ptr, i, 0);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(i);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try run(a, &f, a));
    }

    // 3. Loop with variable (non-constant) step must not unroll.
    {
        var b = try ssa.SsaBuilder.init(a, "var_step", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const step = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(1));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        try b.writeVar(1, body, try b.bitXor(acc, i));
        try b.writeVar(0, body, try b.add(i, step));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try run(a, &f, a));
    }

    // 4. Large body (> max_body_insts) and excessive copy/reinterpret chains (> max_total_insts) must not unroll.
    for ([_]bool{ false, true }) |copies_only| {
        var b = try ssa.SsaBuilder.init(a, "large_body", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(1));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        var v = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        if (copies_only) {
            for (0..max_total_insts + 4) |_| v = try b.reinterpret(try b.reinterpret(v, .f64), .u64);
        } else {
            for (0..max_body_insts + 4) |k| v = try b.bitXor(try b.add(v, i), try b.constU64(k + 3));
        }
        try b.writeVar(1, body, v);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(v);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try run(a, &f, a));
    }

    // 5. High vector register pressure (> 10 live invariant/phi vectors) and already-4x vector streams must not unroll.
    {
        var b = try ssa.SsaBuilder.init(a, "vec_high_pressure", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        var invs: [10]Id = undefined;
        for (0..10) |k| invs[k] = try b.load128(.u64x2, p, @intCast(k * 16));
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64x2);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, invs[0]);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        var acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        for (invs) |iv| acc = try b.v128(.vxor128, acc, iv);
        try b.writeVar(1, body, acc);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(try b.v128(.vword0, acc, NONE));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try run(a, &f, a));
    }
    {
        var b = try ssa.SsaBuilder.init(a, "vec_already_4x", &.{ .ptr, .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const src = try b.param(0);
        const dst = try b.param(1);
        const n = try b.param(2);
        const c = try b.v128(.vsplat64, try b.constU64(7), NONE);
        try b.declareVar(0, .u64);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const sp = try b.gep(src, i, 64);
        const dp = try b.gep(dst, i, 64);
        for (0..4) |k| {
            const off: u32 = @intCast(k * 16);
            try b.store128(dp, try b.v128(.vadd_u32x4, try b.load128(.u32x4, sp, off), c), off);
        }
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(NONE);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try run(a, &f, a));
    }

    // 6. Non-address integer add of a moving counter into a carried value is skipped to avoid 3-source LEA slowdown.
    {
        var b = try ssa.SsaBuilder.init(a, "counter_add_carried", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const seed = try b.param(0);
        const n = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, seed);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        try b.writeVar(1, body, try b.bitXor(try b.add(acc, i), try b.lsr(acc, try b.constU64(1))));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try run(a, &f, a));
    }

    // 7. Unary/constant/compound count-only exit conditions alongside a valid exit must be rejected cleanly, not crash.
    for ([_]u8{ 0, 1, 2 }) |kind| {
        var b = try ssa.SsaBuilder.init(a, "non_cmp_exit", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const chk = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const flag = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(1));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), chk, exit);
        b.switchToBlock(chk);
        const cond = switch (kind) {
            0 => try b.reinterpret(flag, .u64), // unary reinterpret (rhs == NONE)
            1 => try b.constU64(1), // constant
            else => try b.bitAnd(try b.cmp(.cmp_ult, i, n), try b.cmp(.cmp_ne, flag, try b.constU64(0))), // compound
        };
        try b.branch(cond, body, exit);
        b.switchToBlock(body);
        try b.writeVar(1, body, try b.bitXor(acc, i));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try run(a, &f, a));
    }

    // 8. Empty counter-only loop (`while i < n { i += 1; }`) and short constant loop (`n = 5`) must not unroll.
    for ([_]bool{ false, true }) |short_const| {
        var b = try ssa.SsaBuilder.init(a, "skip_trivial", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const limit = if (short_const) try b.constU64(5) else try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        if (short_const) try b.writeVar(1, entry, try b.constU64(1));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, limit), body, exit);
        b.switchToBlock(body);
        if (short_const) try b.writeVar(1, body, try b.bitXor(try b.readVar(1, body), i));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(if (short_const) try b.readVar(1, exit) else i);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!try run(a, &f, a));
    }
}

test "loop unroll preserves exact store and trap ordering in bounds-checked and overlapping-store loops" {
    const a = testing.allocator;

    // 1. Bounds-checked loop storing an iteration marker BEFORE both checks: exact trap turn and memory state match.
    {
        var b = try ssa.SsaBuilder.init(a, "dot_checked", &.{ .ptr, .u64, .ptr, .u64, .ptr, .u64 }, .f64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const chk_a = try b.createBlock();
        const chk_b = try b.createBlock();
        const body = try b.createBlock();
        const fail = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const pa = try b.param(0);
        const len_a = try b.param(1);
        const pb = try b.param(2);
        const len_b = try b.param(3);
        const log_ptr = try b.param(4);
        const n = try b.param(5);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .f64);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constTyped(.f64, @bitCast(@as(f64, 0.0))));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const sum = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), chk_a, exit);
        b.switchToBlock(chk_a);
        try b.store64(try b.gep(log_ptr, i, 8), try b.add(i, try b.constU64(1)), 0);
        try b.branch(try b.cmp(.cmp_ult, i, len_a), chk_b, fail);
        b.switchToBlock(chk_b);
        try b.branch(try b.cmp(.cmp_ult, i, len_b), body, fail);
        b.switchToBlock(body);
        const va = try b.reinterpret(try b.load64(try b.gep(pa, i, 8), 0), .f64);
        const vb = try b.reinterpret(try b.load64(try b.gep(pb, i, 8), 0), .f64);
        try b.writeVar(1, body, try b.fadd(sum, try b.fmul(va, vb)));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(fail);
        try b.trap();
        b.switchToBlock(exit);
        try b.ret(sum);
        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        // Verify 4x unrolling occurred (4 main-loop fmuls + 1 remainder fmul) before rotating.
        try testing.expectEqual(@as(usize, 5), mem.countScalar(ssa.Op, f.insts.items(.op), .fmul));
        _ = try @import("rotate.zig").run(a, &f, a);
        try ssa.validateFunc(a, &f, null);

        var xs: [16]f64 = undefined;
        var ys: [16]f64 = undefined;
        const zeros: [16]u64 = @splat(0);
        for (0..16) |k| {
            xs[k] = @as(f64, @floatFromInt(k + 1)) * 0.5;
            ys[k] = @as(f64, @floatFromInt(16 - k)) * 0.25;
        }
        const m: ssa.Module = .{};
        // Test normal completion plus traps on either `len_a` or `len_b` across 4-turn boundaries (3, 4, 5, 6).
        const cases = [_][3]u64{
            .{ 16, 16, 10 },
            .{ 16, 16, 16 },
            .{ 3, 16, 10 },
            .{ 4, 16, 10 },
            .{ 5, 16, 10 },
            .{ 6, 16, 10 },
            .{ 16, 3, 10 },
            .{ 16, 4, 10 },
            .{ 16, 5, 10 },
            .{ 16, 6, 10 },
        };
        for (cases) |cfg| {
            var i_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            var i_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            const sa1 = try storeF64Slice(&i_orig, &xs);
            const sb1 = try storeF64Slice(&i_orig, &ys);
            const sl1 = try storeWords(&i_orig, &zeros);
            const sa2 = try storeF64Slice(&i_opt, &xs);
            const sb2 = try storeF64Slice(&i_opt, &ys);
            const sl2 = try storeWords(&i_opt, &zeros);
            const r_orig = i_orig.run(&orig, &.{
                .{ .slot = sa1 },
                .{ .word = cfg[0] },
                .{ .slot = sb1 },
                .{ .word = cfg[1] },
                .{ .slot = sl1 },
                .{ .word = cfg[2] },
            });
            const r_opt = i_opt.run(&f, &.{
                .{ .slot = sa2 },
                .{ .word = cfg[0] },
                .{ .slot = sb2 },
                .{ .word = cfg[1] },
                .{ .slot = sl2 },
                .{ .word = cfg[2] },
            });
            if (r_orig) |w| {
                try testing.expectEqual(try w.bits(), try (try r_opt).bits());
            } else |err| {
                try testing.expectError(err, r_opt);
            }
            // Observable memory must match byte-for-byte, proving the exact turn of any trap.
            try testing.expectEqualSlices(u8, i_orig.mem[sl1.base..][0..128], i_opt.mem[sl2.base..][0..128]);
        }
    }

    // 2. Loop-carried overlapping store/load (`a[i + 1] = a[i] * 3 + 1`) preserves strict sequential memory order.
    {
        var b = try ssa.SsaBuilder.init(a, "recurrence_store", &.{ .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const cur = try b.load64(try b.gep(p, i, 8), 0);
        const next_val = try b.add(try b.mul(cur, try b.constU64(3)), try b.constU64(1));
        try b.store64(try b.gep(p, i, 8), next_val, 8);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(NONE);
        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);

        const m: ssa.Module = .{};
        for ([_]u64{ 0, 1, 3, 4, 5, 9, 15 }) |len| {
            var init_mem: [16]u64 = @splat(0);
            init_mem[0] = 7;
            var i_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            var i_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            const s1 = try storeWords(&i_orig, &init_mem);
            const s2 = try storeWords(&i_opt, &init_mem);
            _ = try i_orig.run(&orig, &.{ .{ .slot = s1 }, .{ .word = len } });
            _ = try i_opt.run(&f, &.{ .{ .slot = s2 }, .{ .word = len } });
            try testing.expectEqualSlices(u8, i_orig.mem[s1.base..][0..128], i_opt.mem[s2.base..][0..128]);
        }
    }
}

test "loop unroll is idempotent on constant-bound loops, honors growth budget, and handles phi swaps and pointer strides" {
    const a = testing.allocator;

    // 1. Literal constant-bound loops (n = 10, n = 18) must be idempotent even after scalar cleanup and rotation.
    for ([_]u64{ 10, 18 }) |const_n| {
        var b = try ssa.SsaBuilder.init(a, "const_bound", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const seed = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, seed);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(const_n)), body, exit);
        b.switchToBlock(body);
        try b.writeVar(1, body, try b.bitXor(try b.mul(acc, try b.constU64(131)), i));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);

        var scratch_arena = std.heap.ArenaAllocator.init(a);
        defer scratch_arena.deinit();
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        // Immediate re-run must not re-unroll either the 4x main loop or the 2-pred constant remainder.
        try testing.expect(!try run(a, &f, a));
        _ = try @import("pass.zig").optimizePass(.release, a, &f, scratch_arena.allocator(), &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        try testing.expect(!try run(a, &f, a));
        _ = try @import("rotate.zig").run(a, &f, a);
        try ssa.validateFunc(a, &f, null);
        try testing.expect(!try run(a, &f, a));

        const m: ssa.Module = .{};
        try expectSameRun(a, &m, &orig, &f, &.{.{ .word = 42 }});
    }

    // 1b. Constant-bound loop with a carried phi updated to a parameter defined outside the loop must be idempotent.
    {
        var b = try ssa.SsaBuilder.init(a, "const_forwarded_param", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const out_ptr = try b.param(0);
        const init_val = try b.param(1);
        const replacement = try b.param(2);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, init_val);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const prev = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(12)), body, exit);
        b.switchToBlock(body);
        try b.store64(try b.gep(out_ptr, i, 8), prev, 0);
        try b.writeVar(1, body, replacement);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(prev);
        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try testing.expect(!try run(a, &f, a));

        const m: ssa.Module = .{};
        const zeros: [12]u64 = @splat(0);
        var i_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
        var i_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
        const s1 = try storeWords(&i_orig, &zeros);
        const s2 = try storeWords(&i_opt, &zeros);
        try testing.expectEqual(
            try (try i_orig.run(&orig, &.{ .{ .slot = s1 }, .{ .word = 7 }, .{ .word = 99 } })).bits(),
            try (try i_opt.run(&f, &.{ .{ .slot = s2 }, .{ .word = 7 }, .{ .word = 99 } })).bits(),
        );
        try testing.expectEqualSlices(u8, i_orig.mem[s1.base..][0..96], i_opt.mem[s2.base..][0..96]);
    }

    // 2. Multiple sequential loops in one function stay strictly within `max_growth_insts`.
    {
        var b = try ssa.SsaBuilder.init(a, "many_loops", &.{.u64}, .u64);
        defer b.deinit();
        const n = blk: {
            const e = try b.createBlock();
            b.switchToBlock(e);
            try b.writeVar(1, e, try b.constU64(1));
            break :blk try b.param(0);
        };
        const n_loops = 10;
        var prev_block: Block = 0;
        for (0..n_loops) |k| {
            const pre = try b.createBlock();
            const head = try b.createBlock();
            const body = try b.createBlock();
            const done = try b.createBlock();
            b.switchToBlock(prev_block);
            try b.jump(pre);
            b.switchToBlock(pre);
            try b.writeVar(0, pre, try b.constU64(0));
            try b.jump(head);
            b.switchToBlock(head);
            const i = try b.readVar(0, head);
            const acc = try b.readVar(1, head);
            try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
            b.switchToBlock(body);
            try b.writeVar(1, body, try b.bitXor(try b.mul(acc, try b.constU64(131 + k)), i));
            try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
            try b.jump(head);
            prev_block = done;
        }
        b.switchToBlock(prev_block);
        try b.ret(try b.readVar(1, prev_block));
        var f = try b.finish();
        defer f.deinit(a);
        const before_insts = f.insts.len;
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try testing.expect(f.insts.len - before_insts <= max_growth_insts);
    }

    // 3. Simultaneous header phi swap cycle.
    {
        var b = try ssa.SsaBuilder.init(a, "fib_swap", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.writeVar(2, entry, try b.constU64(1));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const x = try b.readVar(1, head);
        const y = try b.readVar(2, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        try b.writeVar(1, body, y);
        try b.writeVar(2, body, try b.add(x, y));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(x);
        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        const m: ssa.Module = .{};
        for ([_]u64{ 0, 1, 2, 3, 4, 5, 7, 8, 9, 17, 25 }) |n_val| {
            try expectSameRun(a, &m, &orig, &f, &.{.{ .word = n_val }});
        }
    }

    // 4. Pointer-stepping loop (`p += 8`, `p < end`) with non-unit stride and large pointer stride `.add` fallback.
    {
        var b = try ssa.SsaBuilder.init(a, "ptr_step", &.{ .ptr, .u64 }, .f64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const base = try b.param(0);
        const n = try b.param(1);
        const end_ptr = try b.gep(base, n, 8);
        try b.declareVar(0, .ptr);
        try b.declareVar(1, .f64);
        try b.writeVar(0, entry, base);
        try b.writeVar(1, entry, try b.constTyped(.f64, @bitCast(@as(f64, 0.0))));
        try b.jump(head);
        b.switchToBlock(head);
        const p = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, p, end_ptr), body, exit);
        b.switchToBlock(body);
        const v = try b.reinterpret(try b.load64(p, 0), .f64);
        try b.writeVar(1, body, try b.fadd(acc, v));
        try b.writeVar(0, body, try b.gep(p, try b.constU64(1), 8));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try testing.expect(!try run(a, &f, a));

        var xs: [20]f64 = undefined;
        for (0..20) |k| xs[k] = @as(f64, @floatFromInt(k + 1)) * 0.125;
        const m: ssa.Module = .{};
        for ([_]u64{ 0, 1, 3, 4, 5, 9, 17, 20 }) |len| {
            var i_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            var i_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            const s1 = try storeF64Slice(&i_orig, &xs);
            const s2 = try storeF64Slice(&i_opt, &xs);
            try testing.expectEqual(
                try (try i_orig.run(&orig, &.{ .{ .slot = s1 }, .{ .word = len } })).bits(),
                try (try i_opt.run(&f, &.{ .{ .slot = s2 }, .{ .word = len } })).bits(),
            );
        }
    }

    // 5. Large pointer stride (> u32_max / 4) uses `.add` fallback instead of overflowing `gep` scale.
    {
        var b = try ssa.SsaBuilder.init(a, "large_ptr_stride", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const base = try b.param(0);
        const n = try b.param(1);
        const big_step = try b.constU64(@as(u64, 1) << 31);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .ptr);
        try b.declareVar(2, .u64);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, base);
        try b.writeVar(2, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const p = try b.readVar(1, head);
        const acc = try b.readVar(2, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        try b.writeVar(2, body, try b.bitXor(acc, try b.reinterpret(p, .u64)));
        try b.writeVar(1, body, try b.add(p, big_step));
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

fn maxVecPhisInAnyBlock(f: *const F) u32 {
    var best: u32 = 0;
    for (f.blocks.items) |blk| {
        var count: u32 = 0;
        var p = blk.inst_start + 1;
        while (p < blk.inst_end and f.insts.items(.op)[p] == .phi) : (p += 1) {
            if (f.insts.items(.ty)[p].isVector()) count += 1;
        }
        best = @max(best, count);
    }
    return best;
}

test "loop unroll unrolls vector maps and splits associative vector and scalar reductions with exact remainders" {
    const a = testing.allocator;

    // 1. 256-bit vector map (`vadd_f32x4` pair + `store128`) unrolls 4x and matches across trip counts 0..17.
    {
        var b = try ssa.SsaBuilder.init(a, "vadd_map_256", &.{ .ptr, .ptr, .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const pa = try b.param(0);
        const pb = try b.param(1);
        const pc = try b.param(2);
        const n = try b.param(3);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const ap = try b.gep(pa, i, 32);
        const bp = try b.gep(pb, i, 32);
        const cp = try b.gep(pc, i, 32);
        const a0 = try b.load128(.f32x4, ap, 0);
        const a1 = try b.load128(.f32x4, ap, 16);
        const b0 = try b.load128(.f32x4, bp, 0);
        const b1 = try b.load128(.f32x4, bp, 16);
        try b.store128(cp, try b.v128(.vadd_f32x4, a0, b0), 0);
        try b.store128(cp, try b.v128(.vadd_f32x4, a1, b1), 16);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(NONE);

        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        // 4x unrolled (8 stores) + 1x remainder (2 stores) = 10 stores, idempotent.
        try testing.expectEqual(@as(usize, 10), mem.countScalar(ssa.Op, f.insts.items(.op), .store128));
        try testing.expect(!try run(a, &f, a));

        var wa: [18 * 4]u64 = undefined;
        var wb: [18 * 4]u64 = undefined;
        const wc: [18 * 4]u64 = @splat(0);
        const fa = mem.bytesAsSlice(f32, mem.sliceAsBytes(&wa));
        const fb = mem.bytesAsSlice(f32, mem.sliceAsBytes(&wb));
        for (0..fa.len) |k| {
            fa[k] = @as(f32, @floatFromInt(k)) * 0.25 - 5.0;
            fb[k] = @as(f32, @floatFromInt(k % 13)) * -0.5 + 1.125;
        }
        const m: ssa.Module = .{};
        for (0..18) |n_val| {
            var i_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            var i_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            const sa1 = try storeWords(&i_orig, &wa);
            const sb1 = try storeWords(&i_orig, &wb);
            const sc1 = try storeWords(&i_orig, &wc);
            const sa2 = try storeWords(&i_opt, &wa);
            const sb2 = try storeWords(&i_opt, &wb);
            const sc2 = try storeWords(&i_opt, &wc);
            _ = try i_orig.run(&orig, &.{ .{ .slot = sa1 }, .{ .slot = sb1 }, .{ .slot = sc1 }, .{ .word = n_val } });
            _ = try i_opt.run(&f, &.{ .{ .slot = sa2 }, .{ .slot = sb2 }, .{ .slot = sc2 }, .{ .word = n_val } });
            try testing.expectEqualSlices(
                u8,
                i_orig.mem[sc1.base..][0 .. 18 * 32],
                i_opt.mem[sc2.base..][0 .. 18 * 32],
            );
        }
    }

    // 2. 256-bit `.encoded` (`vpshufb`) byte transform loop unrolls 4x and remaps `call_args` cleanly.
    {
        const vpshufb_lo = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x00, .onto = false }).encode();
        const vpshufb_hi = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x00, .onto = true }).encode();
        var b = try ssa.SsaBuilder.init(a, "pshufb_map_256", &.{ .ptr, .ptr, .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const src = try b.param(0);
        const dst = try b.param(1);
        const lut = try b.param(2);
        const n = try b.param(3);
        const t0 = try b.load128(.u8x16, lut, 0);
        const t1 = try b.load128(.u8x16, lut, 16);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const sp = try b.gep(src, i, 32);
        const dp = try b.gep(dst, i, 32);
        const x0 = try b.load128(.u8x16, sp, 0);
        const x1 = try b.load128(.u8x16, sp, 16);
        const y0 = try b.encoded(vpshufb_lo, .u8x16, &.{ t0, t1, x0, x1 });
        const y1 = try b.encoded(vpshufb_hi, .u8x16, &.{ t0, t1, x0, x1 });
        try b.store128(dp, y0, 0);
        try b.store128(dp, y1, 16);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(NONE);

        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(@as(usize, 10), mem.countScalar(ssa.Op, f.insts.items(.op), .encoded));
        try testing.expect(!try run(a, &f, a));
    }

    // 3. Associative vector reductions (256-bit `vadd_u32x4`, 128-bit `vxor128`/`vand128`/`vor128`) split 4x with
    //    non-zero initial accumulators, exact epilogue reduction, and idempotency before & after rotation.
    for ([_]struct { op: ssa.VectorOp, ty: ssa.IrType, wide: bool, init_w: u64 }{
        .{ .op = .vadd_u32x4, .ty = .u32x4, .wide = true, .init_w = 0x1234_5678_9abc_def0 },
        .{ .op = .vxor128, .ty = .u64x2, .wide = false, .init_w = 0xfeed_face_cafe_babe },
        .{ .op = .vand128, .ty = .u64x2, .wide = false, .init_w = 0xf0f0_ffff_0ff0_ff0f },
        .{ .op = .vor128, .ty = .u64x2, .wide = false, .init_w = 0x0010_0200_3000_0004 },
    }) |cfg| {
        var b = try ssa.SsaBuilder.init(a, @tagName(cfg.op), &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const init0 = try b.v128(.vsplat64, try b.constU64(cfg.init_w), NONE);
        const init1 = try b.v128(.vsplat64, try b.constU64(cfg.init_w ^ 0x55aa_1133_7799_ccdd), NONE);
        try b.declareVar(0, .u64);
        try b.declareVar(1, cfg.ty);
        if (cfg.wide) try b.declareVar(2, cfg.ty);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, init0);
        if (cfg.wide) try b.writeVar(2, entry, init1);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const a0 = try b.readVar(1, head);
        const a1 = if (cfg.wide) try b.readVar(2, head) else NONE;
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const base = try b.gep(p, i, if (cfg.wide) 32 else 16);
        try b.writeVar(1, body, try b.v128(cfg.op, a0, try b.load128(cfg.ty, base, 0)));
        if (cfg.wide) try b.writeVar(2, body, try b.v128(cfg.op, a1, try b.load128(cfg.ty, base, 16)));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        const merged = if (cfg.wide) try b.v128(cfg.op, a0, a1) else a0;
        const w0 = try b.v128(.vword0, merged, NONE);
        const w1 = try b.v128(.vword1, merged, NONE);
        try b.ret(try b.bitXor(w0, try b.mul(w1, try b.constU64(31))));

        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        // 4 independent accumulators per lane: 8 vector phis for 256-bit, 4 for 128-bit.
        try testing.expectEqual(@as(u32, if (cfg.wide) 8 else 4), maxVecPhisInAnyBlock(&f));
        try testing.expect(!try run(a, &f, a));

        var words: [18 * 4]u64 = undefined;
        for (0..words.len) |k| {
            words[k] = @as(u64, k + 1) *% 0x9e37_79b9_7f4a_7c15 ^ (@as(u64, k) << 3);
        }
        const m: ssa.Module = .{};
        for (0..18) |n_val| {
            var i_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            var i_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            const s1 = try storeWords(&i_orig, &words);
            const s2 = try storeWords(&i_opt, &words);
            try testing.expectEqual(
                try (try i_orig.run(&orig, &.{ .{ .slot = s1 }, .{ .word = n_val } })).bits(),
                try (try i_opt.run(&f, &.{ .{ .slot = s2 }, .{ .word = n_val } })).bits(),
            );
        }
    }

    // 4. Constant-bound split reduction stays idempotent after scalar cleanup and loop rotation.
    {
        var b = try ssa.SsaBuilder.init(a, "const_split_vec", &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64x2);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.v128(.vsplat64, try b.constU64(0), NONE));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(11)), body, exit);
        b.switchToBlock(body);
        try b.writeVar(1, body, try b.v128(.vadd_u64x2, acc, try b.load128(.u64x2, try b.gep(p, i, 16), 0)));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(try b.v128(.vsum_u64x2, acc, NONE));

        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        var scratch_arena = std.heap.ArenaAllocator.init(a);
        defer scratch_arena.deinit();
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try testing.expect(!try run(a, &f, a));
        _ = try @import("pass.zig").optimizePass(.release, a, &f, scratch_arena.allocator(), &.{}, false, null);
        try testing.expect(!try run(a, &f, a));
        _ = try @import("rotate.zig").run(a, &f, a);
        try ssa.validateFunc(a, &f, null);
        try testing.expect(!try run(a, &f, a));

        var words: [22]u64 = undefined;
        for (0..22) |k| words[k] = @as(u64, k + 3) *% 1000003;
        const m: ssa.Module = .{};
        var i_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
        var i_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
        const s1 = try storeWords(&i_orig, &words);
        const s2 = try storeWords(&i_opt, &words);
        try testing.expectEqual(
            try (try i_orig.run(&orig, &.{.{ .slot = s1 }})).bits(),
            try (try i_opt.run(&f, &.{.{ .slot = s2 }})).bits(),
        );
    }

    // 5. Dual 256-bit reduction (4 vector phis) selects 2x unroll (8 vector phis) instead of spilling at 4x (16 phis).
    {
        var b = try ssa.SsaBuilder.init(a, "dual_sum_256", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const pa = try b.param(0);
        const pb = try b.param(1);
        const n = try b.param(2);
        const z = try b.v128(.vsplat64, try b.constU64(0), NONE);
        try b.declareVar(0, .u64);
        for (1..5) |v| try b.declareVar(@intCast(v), .u32x4);
        try b.writeVar(0, entry, try b.constU64(0));
        for (1..5) |v| try b.writeVar(@intCast(v), entry, z);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const s0 = try b.readVar(1, head);
        const s1 = try b.readVar(2, head);
        const s2 = try b.readVar(3, head);
        const s3 = try b.readVar(4, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const ap = try b.gep(pa, i, 32);
        const bp = try b.gep(pb, i, 32);
        try b.writeVar(1, body, try b.v128(.vadd_u32x4, s0, try b.load128(.u32x4, ap, 0)));
        try b.writeVar(2, body, try b.v128(.vadd_u32x4, s1, try b.load128(.u32x4, ap, 16)));
        try b.writeVar(3, body, try b.v128(.vadd_u32x4, s2, try b.load128(.u32x4, bp, 0)));
        try b.writeVar(4, body, try b.v128(.vadd_u32x4, s3, try b.load128(.u32x4, bp, 16)));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        const m0 = try b.v128(.vadd_u32x4, s0, s1);
        const m1 = try b.v128(.vadd_u32x4, s2, s3);
        try b.ret(try b.v128(.vsum_u32x4, try b.v128(.vadd_u32x4, m0, m1), NONE));

        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(@as(u32, 8), maxVecPhisInAnyBlock(&f));
        try testing.expect(!try run(a, &f, a));
    }
}

test "loop unroll never reassociates float/saturating/running reductions and preserves aliasing vector stores" {
    const a = testing.allocator;

    // 1. Float 256-bit `vfma` and `vadd_f32x4` reductions must NOT split accumulators and stay bit-exact on edge
    //    floats.
    for ([_]bool{ false, true }) |use_fma| {
        var b = try ssa.SsaBuilder.init(
            a,
            if (use_fma) "dot_vfma_256" else "dot_f32_256",
            &.{ .ptr, .ptr, .u64 },
            .u64,
        );
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const pa = try b.param(0);
        const pb = try b.param(1);
        const n = try b.param(2);
        const z = try b.v128(.vsplat64, try b.constU64(0), NONE);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .f32x4);
        try b.declareVar(2, .f32x4);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, z);
        try b.writeVar(2, entry, z);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const a0 = try b.readVar(1, head);
        const a1 = try b.readVar(2, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const ap = try b.gep(pa, i, 32);
        const bp = try b.gep(pb, i, 32);
        const x0 = try b.load128(.f32x4, ap, 0);
        const x1 = try b.load128(.f32x4, ap, 16);
        const y0 = try b.load128(.f32x4, bp, 0);
        const y1 = try b.load128(.f32x4, bp, 16);
        if (use_fma) {
            try b.writeVar(1, body, try b.vfma(.f32x4, x0, y0, a0));
            try b.writeVar(2, body, try b.vfma(.f32x4, x1, y1, a1));
        } else {
            try b.writeVar(1, body, try b.v128(.vadd_f32x4, a0, try b.v128(.vmul_f32x4, x0, y0)));
            try b.writeVar(2, body, try b.v128(.vadd_f32x4, a1, try b.v128(.vmul_f32x4, x1, y1)));
        }
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        const w0 = try b.v128(.vword0, a0, NONE);
        const w1 = try b.v128(.vword1, a0, NONE);
        const w2 = try b.v128(.vword0, a1, NONE);
        const w3 = try b.v128(.vword1, a1, NONE);
        try b.ret(try b.bitXor(try b.bitXor(w0, w1), try b.bitXor(w2, w3)));

        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        // Must stay at 2 vector phis (strict sequential left-to-right IEEE-754 order, NOT split to 8!).
        try testing.expectEqual(@as(u32, 2), maxVecPhisInAnyBlock(&f));
        try testing.expect(!try run(a, &f, a));

        var wa: [18 * 4]u64 = undefined;
        var wb: [18 * 4]u64 = undefined;
        const fa = mem.bytesAsSlice(f32, mem.sliceAsBytes(&wa));
        const fb = mem.bytesAsSlice(f32, mem.sliceAsBytes(&wb));
        for (0..fa.len) |k| {
            fa[k] = switch (k % 8) {
                0 => 1e7,
                1 => -1e7,
                2 => 1.0,
                3 => @bitCast(@as(u32, 0x8000_0000)), // -0.0
                4 => @bitCast(@as(u32, 1)), // subnormal
                5 => 0.33333334,
                6 => if (k > 100) math.inf(f32) else -0.125,
                else => @as(f32, @floatFromInt(k + 1)) * 0.0625,
            };
            fb[k] = if (k % 3 == 0) 1.0 else -0.5 + @as(f32, @floatFromInt(k % 7)) * 0.25;
        }
        const m: ssa.Module = .{};
        for (0..18) |n_val| {
            var i_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            var i_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            const sa1 = try storeWords(&i_orig, &wa);
            const sb1 = try storeWords(&i_orig, &wb);
            const sa2 = try storeWords(&i_opt, &wa);
            const sb2 = try storeWords(&i_opt, &wb);
            try testing.expectEqual(
                try (try i_orig.run(&orig, &.{ .{ .slot = sa1 }, .{ .slot = sb1 }, .{ .word = n_val } })).bits(),
                try (try i_opt.run(&f, &.{ .{ .slot = sa2 }, .{ .slot = sb2 }, .{ .word = n_val } })).bits(),
            );
        }
    }

    // 2. Saturating vector op (`vqadd_u8x16`) and running prefix reduction (`out[i] = acc`) must NOT split.
    for ([_]bool{ false, true }) |running_prefix| {
        var b = try ssa.SsaBuilder.init(
            a,
            if (running_prefix) "running_vec" else "sat_vec",
            &.{ .ptr, .ptr, .u64 },
            .u64,
        );
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const src = try b.param(0);
        const dst = try b.param(1);
        const n = try b.param(2);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u8x16);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.v128(.vsplat64, try b.constU64(0x0102_0304_0506_0708), NONE));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        if (running_prefix) try b.store128(try b.gep(dst, i, 16), acc, 0);
        const v = try b.load128(.u8x16, try b.gep(src, i, 16), 0);
        const next_acc = try b.v128(if (running_prefix) .vadd_u8x16 else .vqadd_u8x16, acc, v);
        try b.writeVar(1, body, next_acc);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(try b.v128(.vword0, acc, NONE));

        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        // Must stay at 1 vector phi (not split into 4).
        try testing.expectEqual(@as(u32, 1), maxVecPhisInAnyBlock(&f));
    }

    // 3. Aliasing vector load/store (`a[i + 1] = a[i] + c`) preserves strict sequential memory order across 0..17.
    {
        var b = try ssa.SsaBuilder.init(a, "alias_vec_store", &.{ .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const delta = try b.v128(.vsplat64, try b.constU64(0x0000_0003_0000_0005), NONE);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const cur_p = try b.gep(p, i, 16);
        const v = try b.load128(.u32x4, cur_p, 0);
        try b.store128(cur_p, try b.v128(.vadd_u32x4, v, delta), 16);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(NONE);

        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);

        const m: ssa.Module = .{};
        for (0..18) |n_val| {
            var init_mem: [19 * 2]u64 = @splat(0);
            init_mem[0] = 0x1122_3344_5566_7788;
            init_mem[1] = 0x99aa_bbcc_ddee_ff00;
            var i_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            var i_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            const s1 = try storeWords(&i_orig, &init_mem);
            const s2 = try storeWords(&i_opt, &init_mem);
            _ = try i_orig.run(&orig, &.{ .{ .slot = s1 }, .{ .word = n_val } });
            _ = try i_opt.run(&f, &.{ .{ .slot = s2 }, .{ .word = n_val } });
            try testing.expectEqualSlices(u8, i_orig.mem[s1.base..][0 .. 19 * 16], i_opt.mem[s2.base..][0 .. 19 * 16]);
        }
    }
}

fn maxScalarPhisInAnyBlock(f: *const F) u32 {
    var best: u32 = 0;
    for (f.blocks.items) |blk| {
        var count: u32 = 0;
        var p = blk.inst_start + 1;
        while (p < blk.inst_end and f.insts.items(.op)[p] == .phi) : (p += 1) {
            if (!f.insts.items(.ty)[p].isVector()) count += 1;
        }
        best = @max(best, count);
    }
    return best;
}

test "loop unroll splits scalar associative reductions, skips loop_lanes loops, and unrolls sequential loop chains" {
    const a = testing.allocator;

    // 1. Scalar associative reductions (`add`, `bit_xor`, `bit_or`, `bit_and`) with non-zero initializers split 4x.
    for ([_]struct { op: ssa.Op, init_w: u64 }{
        .{ .op = .add, .init_w = 0xffff_ffff_ffff_fff0 },
        .{ .op = .bit_xor, .init_w = 0xdead_beef_cafe_babe },
        .{ .op = .bit_or, .init_w = 0x0001_0020_0300_4000 },
        .{ .op = .bit_and, .init_w = 0xf0f0_ffff_0ff0_ff0f },
    }) |cfg| {
        var b = try ssa.SsaBuilder.init(a, @tagName(cfg.op), &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(cfg.init_w));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const v = try b.load64(try b.gep(p, i, 8), 0);
        const next_acc = switch (cfg.op) {
            .add => try b.add(acc, v),
            .bit_xor => try b.bitXor(acc, v),
            .bit_or => try b.bitOr(acc, v),
            .bit_and => try b.bitAnd(acc, v),
            else => unreachable,
        };
        try b.writeVar(1, body, next_acc);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(acc);

        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        // 1 counter + 4 split accumulators = 5 scalar phis, idempotent.
        try testing.expectEqual(@as(u32, 5), maxScalarPhisInAnyBlock(&f));
        try testing.expect(!try run(a, &f, a));

        var words: [18]u64 = undefined;
        for (0..words.len) |k| words[k] = @as(u64, k + 1) *% 0x9e37_79b9_7f4a_7c15 ^ 0x5555_aaaa_3333_cccc;
        const m: ssa.Module = .{};
        for (0..18) |n_val| {
            var i_orig = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            var i_opt = ssa.Interp.init(a, &m, .{ .fuel = 1 << 18 });
            const s1 = try storeWords(&i_orig, &words);
            const s2 = try storeWords(&i_opt, &words);
            try testing.expectEqual(
                try (try i_orig.run(&orig, &.{ .{ .slot = s1 }, .{ .word = n_val } })).bits(),
                try (try i_opt.run(&f, &.{ .{ .slot = s2 }, .{ .word = n_val } })).bits(),
            );
        }
    }

    // 2. Loops already vectorized by `loop_lanes` (single-tier, 2x widen, and 4x copy) must NOT be re-unrolled.
    for ([_]u8{ 1, 2, 4 }) |widen_mode| {
        var b = try ssa.SsaBuilder.init(a, "after_lanes", &.{ .ptr, .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const src = try b.param(0);
        const dst = try b.param(1);
        const n = try b.param(2);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        switch (widen_mode) {
            1 => try b.store32(try b.gep(dst, i, 4), try b.load8(try b.gep(src, i, 1), 0), 0),
            2 => try b.store64(try b.gep(dst, i, 8), try b.load32(try b.gep(src, i, 4), 0), 0),
            else => try b.store64(try b.gep(dst, i, 8), try b.load64(try b.gep(src, i, 8), 0), 0),
        }
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(NONE);

        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(try loop_lanes.run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        // Neither `large`, `small`, nor single-tier `loop_lanes` loops should be re-unrolled.
        try testing.expect(!try run(a, &f, a));
    }

    // 3. A normal sequential loop chain (`A self-loop -> P jump -> B loop`) is NOT mistaken for an epilogue pair.
    {
        var b = try ssa.SsaBuilder.init(a, "seq_chain", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop_a = try b.createBlock();
        const mid = try b.createBlock();
        const loop_b = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const m_lim = try b.param(0);
        const n_lim = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(1));
        try b.branch(try b.cmp(.cmp_ult, try b.constU64(0), m_lim), loop_a, loop_b);
        b.switchToBlock(loop_a);
        const ia = try b.readVar(0, loop_a);
        const acc_a = try b.readVar(1, loop_a);
        const next_acc_a = try b.bitXor(try b.mul(acc_a, try b.constU64(131)), ia);
        const next_ia = try b.add(ia, try b.constU64(1));
        try b.writeVar(0, loop_a, next_ia);
        try b.writeVar(1, loop_a, next_acc_a);
        try b.branch(try b.cmp(.cmp_ult, next_ia, m_lim), loop_a, mid);
        b.switchToBlock(mid);
        try b.jump(loop_b);
        b.switchToBlock(loop_b);
        const ib = try b.readVar(0, loop_b);
        const acc_b = try b.readVar(1, loop_b);
        const next_acc_b = try b.add(try b.mul(acc_b, try b.constU64(17)), ib);
        const next_ib = try b.add(ib, try b.constU64(1));
        try b.writeVar(0, loop_b, next_ib);
        try b.writeVar(1, loop_b, next_acc_b);
        try b.branch(try b.cmp(.cmp_ult, next_ib, n_lim), loop_b, exit);
        try b.sealBlock(loop_a);
        try b.sealBlock(mid);
        try b.sealBlock(loop_b);
        try b.sealBlock(exit);
        b.switchToBlock(exit);
        try b.ret(next_acc_b);

        var f = try b.finish();
        defer f.deinit(a);
        var orig = try f.clone(a);
        defer orig.deinit(a);
        // `loop_a` must unroll (1 -> 5 muls of `* 131`) while 3-pred `loop_b` stays 1 mul -> 6 muls total.
        try testing.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(@as(usize, 6), mem.countScalar(ssa.Op, f.insts.items(.op), .mul));
        const m: ssa.Module = .{};
        for ([_][2]u64{ .{ 0, 10 }, .{ 5, 12 }, .{ 9, 20 } }) |pair| {
            try expectSameRun(a, &m, &orig, &f, &.{ .{ .word = pair[0] }, .{ .word = pair[1] } });
        }
    }
}
