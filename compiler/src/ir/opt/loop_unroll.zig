//! Unrolls small counted scalar loops 4x in exact sequential program order, leaving the original loop as the 0..3
//! remainder and exit handler. Runs after `loop_lanes.zig` so vectorized loops and their remainder tails stay intact.
//!
//! Why every program observes the same result:
//! - `loop_lanes.Draft.limit` proves a conservative lower bound `turns` on iterations whose count-only exits all stay
//!   in the loop without overflow or underflow, so every turn in `aligned = turns & ~3` is guaranteed to execute.
//! - Each group executes four consecutive turns strictly in original order (all loads, stores, integer ops, and
//!   IEEE-754 floating-point roundings happen in the exact same sequence), then enters the original loop for the
//!   remaining turns and final exit.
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
const max_loops_per_func: u32 = 8;
const max_growth_insts: u32 = 256;
const min_const_turns: u64 = 2 * factor;

comptime {
    assert(math.isPowerOfTwo(factor));
    assert(factor >= 2);
    assert(min_const_turns >= factor);
    assert(max_total_insts >= max_body_insts);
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
/// up to `max_blocks` blocks, pure scalar arithmetic/memory ops only, small body, and bounded header phis.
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
    // Skip constant-trip remainder loops fed directly (or via a rotated entry guard) from an unrolled 4x self-loop.
    if (isUnrollPair(r, entry, head)) return false;
    if (f.predsOf(entry).len == 1 and isUnrollPair(r, f.predsOf(entry)[0], entry)) return false;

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
            if (x.ty.isVector()) return false;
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

/// True when `main_head` is a single-block self-loop whose only exit reaches loop header `rem_head` (either directly
/// or through a single rotated loop-entry guard block) and `main_head` has matching carried phis.
fn isUnrollPair(r: *const Reader, main_head: Block, target: Block) bool {
    const f = r.f;
    if (main_head == NONE or target == NONE or main_head == target) return false;
    if (!r.nodes[main_head].header or r.nodes[main_head].first != NONE) return false;
    const term = f.terminator(main_head);
    if (term.op != .branch or term.rhs == term.aux) return false;
    const loops_self = term.rhs == main_head or term.aux == main_head;
    const exits_to_target = term.rhs == target or term.aux == target;
    if (!loops_self or !exits_to_target) return false;

    const rem_head: Block, const rem_pred: Block = if (r.nodes[target].header)
        .{ target, main_head }
    else blk: {
        // After loop rotation, `target` is the entry guard block branching into the rotated remainder header.
        if (f.predsOf(target).len != 1 or f.predsOf(target)[0] != main_head) return false;
        const guard_term = f.terminator(target);
        if (guard_term.op != .branch or guard_term.rhs == guard_term.aux) return false;
        if (r.nodes[guard_term.rhs].header) break :blk .{ guard_term.rhs, target };
        if (r.nodes[guard_term.aux].header) break :blk .{ guard_term.aux, target };
        return false;
    };
    if (rem_head == main_head) return false;

    const main_info = f.blocks.items[main_head];
    const rem_info = f.blocks.items[rem_head];
    var main_phis: u32 = 0;
    var p = main_info.inst_start + 1;
    while (p < main_info.inst_end and f.insts.items(.op)[p] == .phi) : (p += 1) main_phis += 1;
    var rem_phis: u32 = 0;
    var from_main_defs: u32 = 0;
    p = rem_info.inst_start + 1;
    while (p < rem_info.inst_end and f.insts.items(.op)[p] == .phi) : (p += 1) {
        var from_pred = for (f.phiArgsOf(p)) |arg| {
            if (arg.block == rem_pred) break arg.value;
        } else return false;
        // Through a rotated entry guard block, unwrap a single-predecessor phi or copy back to `main_head`.
        if (rem_pred != main_head) {
            const guard_info = f.blocks.items[rem_pred];
            if (from_pred > guard_info.inst_start and from_pred < guard_info.inst_end) {
                const gx = f.insts.get(from_pred);
                if (gx.op == .phi and gx.rhs == 1) {
                    from_pred = f.phiArgsOf(from_pred)[0].value;
                } else if (gx.op == .copy) {
                    from_pred = gx.lhs;
                }
            }
        }
        const in_main = from_pred > main_info.inst_start and from_pred < main_info.inst_end;
        if (in_main) {
            from_main_defs += 1;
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
    // `main_head` has at most `rem_phis + 1` phis (optional `turn_phi`), and passes at least one counter defined in it.
    return rem_phis >= 1 and from_main_defs >= 1 and main_phis <= rem_phis + 1;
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
        .store8,
        .store16,
        .store32,
        .store64,
        => true,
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

const Plan = struct {
    latch: Block,
    exit_only: Bitset,
    single_exit_stride: ?u64,
};

/// Verifies loop-form semantics and profitability before allocating draft instructions.
fn analyzeLoop(s: A, r: *const Reader, form: *const Form) !?Plan {
    const f = r.f;
    if (form.refused != null or form.vectors or form.forks != 0 or form.steady != 0) return null;
    if (form.blocks.len == 0 or form.blocks.len > max_blocks or form.exits.len == 0) return null;
    // Empty counter-only loops (`while i < n { i += 1; }`) have no work to unroll.
    if (form.accesses.len == 0 and form.carried.len == 0) return null;
    // Already-unrolled main loop: single-block self-loop exiting directly to its remainder header.
    if (form.blocks.len == 1 and form.exits.len == 1 and isUnrollPair(r, form.head, form.exits[0].to)) return null;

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
    return .{ .latch = latch, .exit_only = exit_only, .single_exit_stride = single_exit_stride };
}

const EntrySetup = struct {
    enter_block: Block,
    unroll_head: u32,
    ctrl: ?ControlCounter,
    end_val: Id,
    zero_u64: Id,
};

/// Emits the pre-loop guard computing `turns` and `aligned = turns & ~3`, branching around the 4x loop when zero.
fn emitEntry(d: *Draft, form: *const Form, single_exit_stride: ?u64) !?EntrySetup {
    const enter = d.block();
    d.now = enter;
    d.begin() catch |err| switch (err) {
        error.No => return null,
        error.OutOfMemory => return error.OutOfMemory,
    };
    if (d.starts.items.len == 0 or d.starts.items.len > max_phis) return null;

    const turns = d.limit() catch |err| switch (err) {
        error.No => return null,
        error.OutOfMemory => return error.OutOfMemory,
    };
    const known_turns = d.constant(turns);
    if (known_turns) |n| if (n < min_const_turns) return null;

    const aligned = try d.binary(.bit_and, turns, try d.word(~@as(u64, factor - 1)));
    const ctrl = chooseControlCounter(form, d, single_exit_stride);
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

    const setup = try emitEntry(d, form, plan.single_exit_stride) orelse return null;
    try emitUnrollLoop(s, r, form, d, plan, setup);
    return d;
}

/// Emits the 4x-unrolled scalar loop block: header phis first, four sequential body copies, and latch branch.
fn emitUnrollLoop(s: A, r: *const Reader, form: *const Form, d: *Draft, plan: Plan, setup: EntrySetup) !void {
    const f = r.f;
    const unroll_block = d.number(setup.unroll_head);
    d.now = setup.unroll_head;

    const n_phis = d.starts.items.len;
    assert(n_phis >= 1);
    assert(n_phis <= max_phis);
    const unroll_phis = try s.alloc(Id, n_phis);
    const back_vals = try s.alloc(Id, n_phis);
    const counter_steps = try s.alloc(?u64, n_phis);
    for (d.starts.items, 0..) |st, idx| {
        const p = try d.phi(f.insts.items(.ty)[st.phi]);
        try d.give(p, setup.enter_block, st.value);
        unroll_phis[idx] = p;
        back_vals[idx] = for (f.phiArgsOf(st.phi)) |arg| {
            if (arg.block == plan.latch) break arg.value;
        } else unreachable;
        counter_steps[idx] = for (form.counters) |c| {
            if (c.phi == st.phi and c.step.by == null) break c.step.at;
        } else null;
    }
    const turn_phi = if (setup.ctrl == null) blk: {
        const p = try d.phi(.u64);
        try d.give(p, setup.enter_block, setup.zero_u64);
        break :blk p;
    } else NONE;

    const cur = try s.dupe(Id, unroll_phis);
    const next_cur = try s.alloc(Id, n_phis);
    var turn0: AutoHashMapUnmanaged(Id, Id) = .empty;
    var map: AutoHashMapUnmanaged(Id, Id) = .empty;

    for (0..factor) |turn| {
        map.clearRetainingCapacity();
        for (d.starts.items, cur) |st, val| {
            try map.put(s, st.phi, val);
            if (turn == 0) try turn0.put(s, st.phi, val);
        }
        try emitTurn(s, r, form, d, plan.exit_only, turn, &turn0, &map);

        // Advance all loop-carried values simultaneously so swaps/cycles stay exact.
        const step_mul: u64 = turn + 1;
        for (d.starts.items, 0..) |st, idx| {
            if (counter_steps[idx]) |step| {
                next_cur[idx] = try stepCounter(d, unroll_phis[idx], f.insts.items(.ty)[st.phi], step, step_mul);
            } else {
                const bv = back_vals[idx];
                next_cur[idx] = map.get(bv) orelse bv;
            }
        }
        @memcpy(cur, next_cur);
    }

    for (unroll_phis, cur) |p, val| try d.give(p, unroll_block, val);
    const more = if (setup.ctrl) |c|
        try d.binary(.cmp_ne, cur[c.phi_idx], setup.end_val)
    else blk: {
        const turn_next = try d.binary(.add, turn_phi, try d.word(factor));
        try d.give(turn_phi, unroll_block, turn_next);
        break :blk try d.binary(.cmp_ne, turn_next, setup.end_val);
    };
    try d.branch(more, unroll_block, form.head);
    try d.enters(setup.unroll_head, cur);
}

/// Computes `base +% step *% mult` in `ty`, preferring `gep` for small positive pointer strides so scalar address
/// folding absorbs offsets directly into load/store displacements.
fn stepCounter(d: *Draft, base: Id, ty: ssa.IrType, step: u64, mult: u64) !Id {
    if (step == 0) return base;
    if (ty == .ptr and step <= math.maxInt(u32) / factor) {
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
                if (try reuseOrStep(r, form, d, id, x, turn, turn0)) |reused| {
                    try map.put(s, id, reused);
                    continue;
                }
            }

            var cloned = x;
            if (cloned.op == .copy) {
                cloned.rhs = NONE;
                cloned.aux = NONE;
            }
            var inputs = cloned.directOperands();
            while (inputs.next()) |input| {
                if (map.get(input.value)) |mapped| input.setDirect(&cloned, mapped);
            }
            const new_id = try d.put(cloned);
            try map.put(s, id, new_id);
            if (turn == 0) try turn0.put(s, id, new_id);
        }
    }
}

/// On turns 1..3, reuses loop-invariant constants/sums and strength-reduces affine pointer/index steps off turn 0
/// (`gep(v0, turn, step)` / `add(v0, turn * step)`), enabling downstream displacement folding into `[base + disp]`.
fn reuseOrStep(
    r: *const Reader,
    form: *const Form,
    d: *Draft,
    id: Id,
    x: ssa.Inst,
    turn: usize,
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
    if (x.ty == .ptr and step <= math.maxInt(u32) / factor) {
        return try d.put(.{ .op = .gep, .ty = .ptr, .lhs = v0, .rhs = try d.word(turn), .aux = @intCast(step) });
    }
    if (x.ty == .u64 and step <= math.maxInt(u32) / factor) {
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

    // 5. Already-vectorized loop must not unroll.
    {
        var b = try ssa.SsaBuilder.init(a, "vec_loop", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const z = try b.v128(.vsplat64, try b.constU64(0), NONE);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64x2);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, z);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const v = try b.load128(.u64x2, try b.gep(p, i, 16), 0);
        try b.writeVar(1, body, try b.v128(.vadd_u64x2, acc, v));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(try b.v128(.vsum_u64x2, acc, NONE));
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
