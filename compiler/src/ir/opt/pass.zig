const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const l1 = @import("../../l1_frontier.zig");
const Op = ssa.Op;
const IrType = ssa.IrType;
const Inst = ssa.Inst;
const Function = ssa.Function;
const Module = ssa.Module;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const computeDominators = @import("dom.zig").computeDominators;
const gvnLookup = @import("gvn.zig").gvnLookup;
const gvnInsert = @import("gvn.zig").gvnInsert;
const getSmallConst = @import("const_fold.zig").getSmallConst;
const GvnKey = @import("gvn.zig").GvnKey;
const GvnSlot = @import("gvn.zig").GvnSlot;
const StoreTable = @import("store_forward.zig").StoreTable;
const EscapeScan = @import("store_forward.zig").EscapeScan;
const max_hoisted = @import("const_fold.zig").max_hoisted;
const foldBinop = @import("const_fold.zig").foldBinop;
const compactAndDce = @import("dce_layout.zig").compactAndDce;
const OptStats = @import("driver.zig").OptStats;
const OptLevel = @import("driver.zig").OptLevel;

const Rotate = struct { input: ValueId, left: u6 };

// No rotate opcode in shared SSA. Recognize the two disjoint halves
// without changing the shape consumed by shifted-register instruction selection.
fn rotate(f: *const Function, a: ValueId, b: ValueId, known: l1.DenseBitset, values: []const u64) ?Rotate {
    if (a >= f.insts.len or b >= f.insts.len) return null;
    const x = f.insts.get(a);
    const y = f.insts.get(b);
    const l = if (x.op == .shl) x else y;
    const r = if (x.op == .shl) y else x;
    if (l.op != .shl or r.op != .lsr or l.ty != .u64 or r.ty != .u64 or l.lhs != r.lhs) return null;
    if (!known.get(l.rhs) or !known.get(r.rhs)) return null;
    const k = values[l.rhs];
    if (k == 0 or k >= 64 or values[r.rhs] != 64 - k) return null;
    return .{ .input = l.lhs, .left = @intCast(k) };
}

// ============================================================================
// Dominator-Scoped Acyclic E-Graph (aegraph) + GVN / Fold / Strength-Red / DCE
// ============================================================================

pub fn optimizePass(comptime level: OptLevel, allocator: Allocator, func: *Function, scratch: Allocator, module_opt: ?*const Module, hot_cold_layout: bool) !OptStats {
    const release = level == .release;
    var stats: OptStats = .{};
    const orig_n = func.insts.len;
    const n_blocks = func.blocks.items.len;
    if (orig_n == 0 or n_blocks == 0) return stats;

    // Invert Euler numbering for a linear walk with scoped GVN rollback.
    var entry_order = [_]u32{0};
    const singleton = @import("dom.zig").DomInfo{ .idom = &entry_order, .tin = &entry_order, .tout = &entry_order, .rpo_order = &entry_order, .rpo_num = &entry_order };
    const dom = if (release) (if (n_blocks == 1) singleton else try computeDominators(scratch, func)) else {};
    const order = if (release) (if (n_blocks == 1) entry_order[0..] else try scratch.alloc(BlockId, dom.rpo_order.len)) else {};
    if (release and n_blocks != 1) {
        for (dom.rpo_order) |block| order[dom.tin[block]] = block;
    }

    // Flat per-value metadata (indexed by ValueId; hoisted constants get ids >= orig_n).
    const cap_vals = orig_n + max_hoisted;
    const canonical = try scratch.alloc(ValueId, cap_vals);
    const is_const = try l1.DenseBitset.init(scratch, cap_vals);
    const is_bool = if (release) try l1.DenseBitset.init(scratch, cap_vals) else {};
    const const_val = try scratch.alloc(u64, cap_vals);

    for (0..cap_vals) |i| {
        canonical[i] = @intCast(i);
    }

    var hoisted_consts: std.ArrayListUnmanaged(Inst) = .empty;

    const ops = func.insts.items(.op);
    const tys = func.insts.items(.ty);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);

    // Power-of-two flat GVN table with LIFO rollback (sized to pure ops only so giant
    // store-heavy functions stay cache-resident).
    var table_cap: usize = 16;
    var has_stack_alloc = false;
    var has_store = false;
    var pure_count: usize = 0;
    if (release) {
        for (ops) |op| {
            if (op == .stack_alloc) has_stack_alloc = true;
            if (op == .store8 or op == .store32 or op == .store64) has_store = true;
            // Forwarded scalar loads may become constants before GVN.
            if (op.isPureValue() or op == .load8 or op == .load32 or op == .load64) pure_count += 1;
        }
        while (table_cap < pure_count * 2) table_cap *= 2;
    } else {
        // Pre-populate const metadata so out-of-order block layouts still fold constants.
        for (ops, lhss, rhss, 0..) |op, lo, hi, idx| {
            if (op == .stack_alloc) has_stack_alloc = true;
            if (op == .const_u64) {
                is_const.set(idx);
                const_val[idx] = (@as(u64, hi) << 32) | @as(u64, lo);
            }
        }
    }
    const gvn_mask: usize = table_cap - 1;
    const gvn_slots = if (release) try scratch.alloc(GvnSlot, table_cap) else &[_]GvnSlot{};
    if (release) for (gvn_slots) |*slot| {
        slot.val = NONE;
    };

    var undo_slots: std.ArrayListUnmanaged(u32) = .empty;
    if (release) try undo_slots.ensureTotalCapacity(scratch, pure_count);

    // Cache small shift/constant hoisted ids for O(1) lookup.
    var small_const_ids: [64]ValueId = @splat(NONE);

    // Compute escapes before copies and derived addresses disappear.
    const empty: l1.DenseBitset = .{ .words = &.{}, .bit_len = 0 };
    const local = if (has_stack_alloc) try l1.DenseBitset.init(scratch, cap_vals) else empty;
    const candidate_gep = if (has_stack_alloc) try l1.DenseBitset.init(scratch, cap_vals) else empty;
    var has_candidate = false;
    if (has_stack_alloc) {
        for (ops, 0..) |op, id| {
            if (op == .stack_alloc) local.set(id);
            if (op == .gep and ops[lhss[id]] == .stack_alloc and ops[rhss[id]] == .const_u64) {
                candidate_gep.set(id);
                has_candidate = true;
            }
        }
    }
    var escapes = EscapeScan{ .f = func, .slots = local, .candidate = candidate_gep, .base = lhss, .canon = null };
    if (has_stack_alloc) escapes.scan(false);
    // Until folding completes, an indirect store may still alias a direct load.
    const forwarding_local = if (has_candidate) try l1.DenseBitset.init(scratch, cap_vals) else local;
    if (has_candidate) {
        forwarding_local.copyFrom(local);
        for (ops, 0..) |op, id| {
            if (op != .gep) continue;
            forwarding_local.clear(lhss[id]);
            if (!candidate_gep.get(id)) local.clear(lhss[id]);
        }
    }
    if (release and has_store) _ = @import("dse.zig").run(func, forwarding_local);
    const slot_has_narrow = if (has_stack_alloc) try l1.DenseBitset.init(scratch, orig_n) else empty;
    var stores: StoreTable = .{ .allocator = scratch, .local = forwarding_local, .slot_has_narrow = slot_has_narrow, .func = func, .canonical = canonical, .is_const = is_const, .const_val = const_val };
    var narrow_masks: [2]ValueId = @splat(NONE);

    const Scope = struct { last: u32, mark: usize };
    var scopes: std.ArrayListUnmanaged(Scope) = .empty;
    for (0..if (release) order.len else n_blocks) |pos| {
        const block: BlockId = if (release) order[pos] else @intCast(pos);
        if (release) {
            while (scopes.items.len != 0 and scopes.items[scopes.items.len - 1].last < pos) {
                const scope = scopes.pop().?;
                while (undo_slots.items.len > scope.mark) gvn_slots[undo_slots.pop().?].val = NONE;
            }
            try scopes.append(scratch, .{ .last = dom.tout[block], .mark = undo_slots.items.len });
        }

        const DevConst = struct { val: u64 = 0, ty: IrType = .void, id: ValueId = NONE };
        var dev_consts: [64]DevConst = if (release) undefined else @splat(.{});
        stores.clear();
        const blk = func.blocks.items[block];
        var i: u32 = blk.inst_start + 1;
        while (i < blk.inst_end) : (i += 1) {
            const op = ops[i];
            const ty = tys[i];
            defer {
                if (!release and ops[i] == .const_u64) {
                    const c = const_val[i];
                    const slot = @as(usize, @truncate(c ^ (c >> 17) ^ @as(u64, @backingInt(ty)) *% 0x9e3779b9)) & 63;
                    const entry = &dev_consts[slot];
                    if (entry.id != NONE and entry.ty == ty and entry.val == c) {
                        canonical[i] = entry.id;
                        stats.cse_hits += 1;
                    } else entry.* = .{ .val = c, .ty = ty, .id = i };
                }
            }
            switch (op) {
                .load8, .load32, .load64, .sfi_load8, .sfi_load64, .udiv, .sdiv, .urem, .branch, .jump, .ret => try stores.flush(),
                .atomic_load, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas, .atomic_fence => {
                    try stores.flush();
                    stores.clear();
                },
                .call, .call_indirect, .syscall, .memchr, .sfi_store8, .sfi_store64 => {
                    try stores.flush();
                    stores.invalidate();
                },
                else => {},
            }

            // First resolve operands through `canonical`.
            switch (op) {
                .const_u64 => {
                    const c = (@as(u64, rhss[i]) << 32) | @as(u64, lhss[i]);
                    is_const.set(i);
                    const_val[i] = c;
                    if (!release) continue;
                    const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = lhss[i], .rhs = rhss[i], .aux = NONE };
                    const existing = gvnLookup(gvn_slots, gvn_mask, key);
                    if (existing != NONE) {
                        canonical[i] = existing;
                        stats.cse_hits += 1;
                    } else {
                        try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                        if (c < 64 and ty == .u64 and block == 0 and small_const_ids[c] == NONE) {
                            small_const_ids[c] = i;
                        }
                    }
                },
                .fn_ptr, .str_ptr, .global_addr, .extern_addr => {
                    if (!release) continue;
                    const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = lhss[i], .rhs = rhss[i], .aux = auxs[i] };
                    const existing = gvnLookup(gvn_slots, gvn_mask, key);
                    if (existing != NONE) {
                        canonical[i] = existing;
                        stats.cse_hits += 1;
                    } else {
                        try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                    }
                },
                .copy => {
                    const src = canonical[lhss[i]];
                    canonical[i] = src;
                    if (is_const.get(src)) {
                        is_const.set(i);
                        const_val[i] = const_val[src];
                    }
                },
                .phi => {
                    const start = lhss[i];
                    const count = rhss[i];
                    const incs = func.phi_incomings.items[start .. start + count];
                    var same: ValueId = NONE;
                    var trivial = true;
                    for (incs) |*inc| {
                        // Only canonicalize values that are already strictly dominated/processed;
                        // back-edge values have canonical[v] == v initially so this is always safe.
                        inc.value = canonical[inc.value];
                        if (inc.value == i or inc.value == same) continue;
                        if (same == NONE) {
                            same = inc.value;
                        } else {
                            trivial = false;
                        }
                    }
                    if (trivial and same != NONE) {
                        canonical[i] = same;
                        if (is_const.get(same)) {
                            is_const.set(i);
                            const_val[i] = const_val[same];
                        }
                        stats.folded += 1;
                    }
                },
                .add,
                .sub,
                .mul,
                .umulh,
                .adds_c,
                .subs_b,
                .udiv,
                .sdiv,
                .urem,
                .bit_and,
                .bit_or,
                .bit_xor,
                .shl,
                .lsr,
                .asr,
                .cmp_eq,
                .cmp_ne,
                .cmp_lt,
                .cmp_le,
                .cmp_ult,
                .cmp_ule,
                .fadd,
                .fsub,
                .fmul,
                .fdiv,
                .fcmp_eq,
                .fcmp_ne,
                .fcmp_lt,
                .fcmp_le,
                => {
                    var a = canonical[lhss[i]];
                    var b = canonical[rhss[i]];
                    var cur_op = op;

                    // Commutative canonicalization: place constants on RHS, otherwise smaller id on LHS.
                    if (cur_op.isCommutative()) {
                        const a_is_c = is_const.get(a);
                        const b_is_c = is_const.get(b);
                        if ((a_is_c and !b_is_c) or (a_is_c == b_is_c and a > b)) {
                            const tmp = a;
                            a = b;
                            b = tmp;
                        }
                    }
                    lhss[i] = a;
                    rhss[i] = b;

                    // 1. Constant folding when both operands are constants.
                    if (is_const.get(a) and is_const.get(b)) {
                        if (foldBinop(cur_op, const_val[a], const_val[b])) |folded_val| {
                            ops[i] = .const_u64;
                            lhss[i] = @truncate(folded_val);
                            rhss[i] = @truncate(folded_val >> 32);
                            auxs[i] = NONE;
                            is_const.set(i);
                            const_val[i] = folded_val;
                            stats.folded += 1;
                            if (!release) continue;
                            const ckey: GvnKey = .{ .op = @backingInt(Op.const_u64), .ty = @backingInt(ty), .lhs = lhss[i], .rhs = rhss[i], .aux = NONE };
                            const ex = gvnLookup(gvn_slots, gvn_mask, ckey);
                            if (ex != NONE) {
                                canonical[i] = ex;
                                stats.cse_hits += 1;
                            } else {
                                try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, ckey, i);
                            }
                            continue;
                        }
                    }

                    // 2. Predicate simplification and same-operand identities.
                    if (!release) continue;
                    if (op.isCompare() or op == .adds_c or op == .subs_b) is_bool.set(i);
                    if (op == .bit_or and ty == .u64) {
                        if (rotate(func, a, b, is_const, const_val)) |outer| {
                            if (outer.input < orig_n and ops[outer.input] == .bit_or and tys[outer.input] == .u64) {
                                if (rotate(func, lhss[outer.input], rhss[outer.input], is_const, const_val)) |inner| {
                                    if (outer.left +% inner.left == 0) {
                                        canonical[i] = inner.input;
                                        stats.folded += 1;
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                    // A high-bit test is precisely a signed comparison with zero.
                    if ((op == .cmp_ne or op == .cmp_eq) and is_const.get(b) and const_val[b] == 0 and
                        a < orig_n and ops[a] == .bit_and and tys[a] == .u64 and
                        is_const.get(rhss[a]) and const_val[rhss[a]] == 1 << 63)
                    {
                        a = lhss[a];
                        if (op == .cmp_eq) std.mem.swap(ValueId, &a, &b);
                        cur_op = if (op == .cmp_ne) .cmp_lt else .cmp_le;
                        ops[i] = cur_op;
                        lhss[i] = a;
                        rhss[i] = b;
                        stats.strength_reduced += 1;
                    }
                    if (op == .cmp_ult or op == .cmp_ule) {
                        // Every set bit of x & mask also occurs in mask.
                        if (a < orig_n and ops[a] == .bit_and and is_const.get(b) and is_const.get(rhss[a])) {
                            const mask = const_val[rhss[a]];
                            if (mask < const_val[b] or (op == .cmp_ule and mask == const_val[b])) {
                                func.insts.set(i, Inst.makeConst(ty, 1));
                                is_const.set(i);
                                const_val[i] = 1;
                                stats.folded += 1;
                                continue;
                            }
                        }
                        const lhs_zero = is_const.get(a) and const_val[a] == 0;
                        const rhs_zero = is_const.get(b) and const_val[b] == 0;
                        if ((op == .cmp_ult and rhs_zero) or (op == .cmp_ule and lhs_zero)) {
                            const result = @intFromBool(op == .cmp_ule);
                            func.insts.set(i, Inst.makeConst(ty, result));
                            is_const.set(i);
                            const_val[i] = result;
                            stats.folded += 1;
                            continue;
                        }
                        if (lhs_zero or rhs_zero) {
                            // 0 <u x iff x != 0, and x <=u 0 iff x == 0.
                            if (lhs_zero) std.mem.swap(ValueId, &a, &b);
                            cur_op = if (op == .cmp_ult) .cmp_ne else .cmp_eq;
                            ops[i] = cur_op;
                            lhss[i] = a;
                            rhss[i] = b;
                            stats.folded += 1;
                        }
                    }
                    if ((cur_op == .cmp_eq or cur_op == .cmp_ne) and is_const.get(b) and const_val[b] <= 1 and is_bool.get(a)) {
                        if ((cur_op == .cmp_eq) == (const_val[b] == 1)) {
                            canonical[i] = a;
                            stats.folded += 1;
                            continue;
                        }
                        // Reverse ordered operands to complement the predicate.
                        // Floating-point comparisons can be unordered.
                        const inverse: ?Op = switch (ops[a]) {
                            .cmp_eq => .cmp_ne,
                            .cmp_ne => .cmp_eq,
                            .cmp_lt => .cmp_le,
                            .cmp_le => .cmp_lt,
                            .cmp_ult => .cmp_ule,
                            .cmp_ule => .cmp_ult,
                            else => null,
                        };
                        if (inverse) |inv| {
                            const inner = a;
                            const swap = !inv.isCommutative();
                            a = if (swap) rhss[inner] else lhss[inner];
                            b = if (swap) lhss[inner] else rhss[inner];
                            cur_op = inv;
                            ops[i] = inv;
                            lhss[i] = a;
                            rhss[i] = b;
                            stats.folded += 1;
                        }
                    }
                    if (a == b) {
                        switch (cur_op) {
                            .sub, .subs_b, .bit_xor, .cmp_ne, .cmp_lt, .cmp_ult => {
                                ops[i] = .const_u64;
                                lhss[i] = 0;
                                rhss[i] = 0;
                                auxs[i] = NONE;
                                is_const.set(i);
                                const_val[i] = 0;
                                stats.folded += 1;
                                continue;
                            },
                            .cmp_eq, .cmp_le, .cmp_ule => {
                                ops[i] = .const_u64;
                                lhss[i] = 1;
                                rhss[i] = 0;
                                auxs[i] = NONE;
                                is_const.set(i);
                                const_val[i] = 1;
                                stats.folded += 1;
                                continue;
                            },
                            .bit_and, .bit_or => {
                                canonical[i] = a;
                                if (is_const.get(a)) {
                                    is_const.set(i);
                                    const_val[i] = const_val[a];
                                }
                                stats.folded += 1;
                                continue;
                            },
                            .add => {
                                // E-graph equivalence: x + x -> x << 1; and (y << k) + (y << k) -> y << (k + 1)!
                                if (a < orig_n and ops[a] == .shl and is_const.get(rhss[a])) {
                                    const k = const_val[rhss[a]];
                                    if (k < 63) {
                                        const k1_id = try getSmallConst(scratch, orig_n, &hoisted_consts, &small_const_ids, is_const, const_val, @intCast(k + 1));
                                        if (k1_id != NONE) {
                                            cur_op = .shl;
                                            a = lhss[a];
                                            b = k1_id;
                                            ops[i] = cur_op;
                                            lhss[i] = a;
                                            rhss[i] = b;
                                            stats.strength_reduced += 1;
                                        }
                                    }
                                } else {
                                    const one_id = try getSmallConst(scratch, orig_n, &hoisted_consts, &small_const_ids, is_const, const_val, 1);
                                    if (one_id != NONE) {
                                        cur_op = .shl;
                                        b = one_id;
                                        ops[i] = cur_op;
                                        lhss[i] = a;
                                        rhss[i] = b;
                                        stats.strength_reduced += 1;
                                    }
                                }
                            },
                            else => {},
                        }
                    }

                    // 3. Algebraic identities & strength reductions with constant RHS.
                    if (is_const.get(b)) {
                        // Fold chains after GVN, including constants exposed by
                        // forwarding. Shifting twice may discard all 64 bits.
                        if (ty == .u64 and a < orig_n and tys[a] == ty and
                            (cur_op == .bit_and or cur_op == .shl or cur_op == .lsr) and
                            ops[a] == cur_op and is_const.get(rhss[a]))
                        {
                            const inner = const_val[rhss[a]];
                            const outer = const_val[b];
                            const mask = cur_op == .bit_and;
                            if (mask or (inner < 64 and outer < 64)) {
                                const combined = if (mask) inner & outer else inner + outer;
                                if (!mask and combined >= 64) {
                                    func.insts.set(i, Inst.makeConst(ty, 0));
                                    is_const.set(i);
                                    const_val[i] = 0;
                                    stats.folded += 1;
                                    continue;
                                }
                                var id = if (combined == outer) b else if (combined == inner) rhss[a] else NONE;
                                if (id == NONE and combined < 64) {
                                    id = try getSmallConst(scratch, orig_n, &hoisted_consts, &small_const_ids, is_const, const_val, @intCast(combined));
                                } else if (id == NONE and hoisted_consts.items.len < max_hoisted) {
                                    id = @intCast(orig_n + hoisted_consts.items.len);
                                    try hoisted_consts.append(scratch, Inst.makeConst(ty, combined));
                                    is_const.set(id);
                                    const_val[id] = combined;
                                }
                                if (id != NONE) {
                                    a = lhss[a];
                                    b = id;
                                    lhss[i] = a;
                                    rhss[i] = b;
                                    stats.strength_reduced += 1;
                                }
                            }
                        }
                        const c = const_val[b];
                        var simplified = false;
                        switch (cur_op) {
                            .add, .sub, .bit_or, .bit_xor, .shl, .lsr, .asr => {
                                if (c == 0) {
                                    canonical[i] = a;
                                    if (is_const.get(a)) {
                                        is_const.set(i);
                                        const_val[i] = const_val[a];
                                    }
                                    stats.folded += 1;
                                    simplified = true;
                                }
                            },
                            .mul => {
                                if (c == 0) {
                                    ops[i] = .const_u64;
                                    lhss[i] = 0;
                                    rhss[i] = 0;
                                    is_const.set(i);
                                    const_val[i] = 0;
                                    stats.folded += 1;
                                    simplified = true;
                                } else if (c == 1) {
                                    canonical[i] = a;
                                    if (is_const.get(a)) {
                                        is_const.set(i);
                                        const_val[i] = const_val[a];
                                    }
                                    stats.folded += 1;
                                    simplified = true;
                                } else if (c > 1 and (c & (c - 1)) == 0) {
                                    const shift: u6 = @intCast(@ctz(c));
                                    const shift_id = try getSmallConst(scratch, orig_n, &hoisted_consts, &small_const_ids, is_const, const_val, shift);
                                    if (shift_id != NONE) {
                                        cur_op = .shl;
                                        b = shift_id;
                                        ops[i] = .shl;
                                        lhss[i] = a;
                                        rhss[i] = b;
                                        stats.strength_reduced += 1;
                                    }
                                }
                            },
                            .udiv => {
                                if (c == 1) {
                                    canonical[i] = a;
                                    if (is_const.get(a)) {
                                        is_const.set(i);
                                        const_val[i] = const_val[a];
                                    }
                                    stats.folded += 1;
                                    simplified = true;
                                } else if (c > 1 and (c & (c - 1)) == 0) {
                                    const shift: u6 = @intCast(@ctz(c));
                                    const shift_id = try getSmallConst(scratch, orig_n, &hoisted_consts, &small_const_ids, is_const, const_val, shift);
                                    if (shift_id != NONE) {
                                        cur_op = .lsr;
                                        b = shift_id;
                                        ops[i] = .lsr;
                                        lhss[i] = a;
                                        rhss[i] = b;
                                        stats.strength_reduced += 1;
                                    }
                                }
                            },
                            .sdiv => {
                                if (c == 1) {
                                    canonical[i] = a;
                                    if (is_const.get(a)) {
                                        is_const.set(i);
                                        const_val[i] = const_val[a];
                                    }
                                    stats.folded += 1;
                                    simplified = true;
                                }
                            },
                            .urem => {
                                if (c == 1) {
                                    ops[i] = .const_u64;
                                    lhss[i] = 0;
                                    rhss[i] = 0;
                                    is_const.set(i);
                                    const_val[i] = 0;
                                    stats.folded += 1;
                                    simplified = true;
                                } else if (c > 1 and (c & (c - 1)) == 0 and (c - 1) < 64) {
                                    const mask_id = try getSmallConst(scratch, orig_n, &hoisted_consts, &small_const_ids, is_const, const_val, @intCast(c - 1));
                                    if (mask_id != NONE) {
                                        cur_op = .bit_and;
                                        b = mask_id;
                                        ops[i] = .bit_and;
                                        lhss[i] = a;
                                        rhss[i] = b;
                                        stats.strength_reduced += 1;
                                    }
                                }
                            },
                            .bit_and => {
                                if (c == 0) {
                                    ops[i] = .const_u64;
                                    lhss[i] = 0;
                                    rhss[i] = 0;
                                    is_const.set(i);
                                    const_val[i] = 0;
                                    stats.folded += 1;
                                    simplified = true;
                                } else if (c == std.math.maxInt(u64)) {
                                    canonical[i] = a;
                                    if (is_const.get(a)) {
                                        is_const.set(i);
                                        const_val[i] = const_val[a];
                                    }
                                    stats.folded += 1;
                                    simplified = true;
                                }
                            },
                            else => {},
                        }
                        if (simplified) continue;
                    }

                    // 4. Dominator-scoped GVN / CSE lookup.
                    if (cur_op == .bit_and and is_const.get(b) and const_val[b] == 1) is_bool.set(i);
                    const key: GvnKey = .{ .op = @backingInt(cur_op), .ty = @backingInt(ty), .lhs = a, .rhs = b, .aux = NONE };
                    const existing = gvnLookup(gvn_slots, gvn_mask, key);
                    if (existing != NONE) {
                        canonical[i] = existing;
                        stats.cse_hits += 1;
                    } else {
                        try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                    }
                },
                .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => {
                    const a = canonical[lhss[i]];
                    lhss[i] = a;
                    if (is_const.get(a)) {
                        const cv = const_val[a];
                        const folded: ?u64 = switch (op) {
                            .fneg => @bitCast(-@as(f64, @bitCast(cv))),
                            .fsqrt => blk: {
                                const fv: f64 = @bitCast(cv);
                                break :blk if (fv >= 0.0) @bitCast(@sqrt(fv)) else null;
                            },
                            .u64_to_f64 => @bitCast(@as(f64, @floatFromInt(cv))),
                            .i64_to_f64 => @bitCast(@as(f64, @floatFromInt(@as(i64, @bitCast(cv))))),
                            .f64_to_u64 => blk: {
                                const fv: f64 = @bitCast(cv);
                                break :blk if (std.math.isFinite(fv) and fv >= 0.0 and fv < 18446744073709551616.0) @as(u64, @intFromFloat(fv)) else null;
                            },
                            .f64_to_i64 => blk: {
                                const fv: f64 = @bitCast(cv);
                                break :blk if (std.math.isFinite(fv) and fv >= -9223372036854775808.0 and fv < 9223372036854775808.0) @bitCast(@as(i64, @intFromFloat(fv))) else null;
                            },
                            else => null,
                        };
                        if (folded) |folded_val| {
                            ops[i] = .const_u64;
                            lhss[i] = @truncate(folded_val);
                            rhss[i] = @truncate(folded_val >> 32);
                            auxs[i] = NONE;
                            is_const.set(i);
                            const_val[i] = folded_val;
                            stats.folded += 1;
                            if (!release) continue;
                            const ckey: GvnKey = .{ .op = @backingInt(Op.const_u64), .ty = @backingInt(ty), .lhs = lhss[i], .rhs = rhss[i], .aux = NONE };
                            const ex = gvnLookup(gvn_slots, gvn_mask, ckey);
                            if (ex != NONE) {
                                canonical[i] = ex;
                                stats.cse_hits += 1;
                            } else {
                                try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, ckey, i);
                            }
                            continue;
                        }
                    }
                    if (!release) continue;
                    const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = a, .rhs = NONE, .aux = NONE };
                    const existing = gvnLookup(gvn_slots, gvn_mask, key);
                    if (existing != NONE) {
                        canonical[i] = existing;
                        stats.cse_hits += 1;
                    } else {
                        try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                    }
                },
                .select => {
                    const c = canonical[lhss[i]];
                    const t = canonical[rhss[i]];
                    const f = canonical[auxs[i]];
                    lhss[i] = c;
                    rhss[i] = t;
                    auxs[i] = f;
                    if (is_const.get(c)) {
                        const chosen = if (const_val[c] != 0) t else f;
                        canonical[i] = chosen;
                        if (is_const.get(chosen)) {
                            is_const.set(i);
                            const_val[i] = const_val[chosen];
                        }
                        stats.folded += 1;
                    } else if (t == f) {
                        canonical[i] = t;
                        if (is_const.get(t)) {
                            is_const.set(i);
                            const_val[i] = const_val[t];
                        }
                        stats.folded += 1;
                    } else {
                        if (!release) continue;
                        if ((is_bool.get(t) or (is_const.get(t) and const_val[t] <= 1)) and
                            (is_bool.get(f) or (is_const.get(f) and const_val[f] <= 1))) is_bool.set(i);
                        const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = c, .rhs = t, .aux = f };
                        const existing = gvnLookup(gvn_slots, gvn_mask, key);
                        if (existing != NONE) {
                            canonical[i] = existing;
                            stats.cse_hits += 1;
                        } else {
                            try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                        }
                    }
                },
                .gep => {
                    const base = canonical[lhss[i]];
                    const idx_v = canonical[rhss[i]];
                    lhss[i] = base;
                    rhss[i] = idx_v;
                    if (is_const.get(idx_v) and const_val[idx_v] == 0) {
                        canonical[i] = base;
                        stats.folded += 1;
                    } else {
                        if (!release) continue;
                        const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = base, .rhs = idx_v, .aux = auxs[i] };
                        const existing = gvnLookup(gvn_slots, gvn_mask, key);
                        if (existing != NONE) {
                            canonical[i] = existing;
                            stats.cse_hits += 1;
                        } else {
                            try gvnInsert(gvn_slots, gvn_mask, &undo_slots, scratch, key, i);
                        }
                    }
                },
                .load8, .load32, .load64, .store8, .store32, .store64 => {
                    const is_store = op == .store8 or op == .store32 or op == .store64;
                    const offset = if (is_store) &auxs[i] else &rhss[i];
                    var ptr = canonical[lhss[i]];
                    var hops: usize = 0;
                    while (hops < 4 and ptr < orig_n and ops[ptr] == .gep) : (hops += 1) {
                        const g_idx = rhss[ptr];
                        if (!is_const.get(g_idx)) break;
                        // Widen before scaling so negative index bit patterns and
                        // oversized displacements cannot wrap into a u32 offset.
                        const new_off = @as(u128, const_val[g_idx]) * auxs[ptr] + offset.*;
                        if (new_off > std.math.maxInt(u32)) break;
                        ptr = canonical[lhss[ptr]];
                        offset.* = @intCast(new_off);
                        stats.folded += 1;
                    }
                    lhss[i] = ptr;
                    if (is_store) rhss[i] = canonical[rhss[i]];
                },
                .atomic_load, .sfi_load8, .sfi_load64, .branch => {
                    lhss[i] = canonical[lhss[i]];
                },
                .ret => {
                    if (lhss[i] != NONE) lhss[i] = canonical[lhss[i]];
                },
                .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .sfi_store8, .sfi_store64 => {
                    lhss[i] = canonical[lhss[i]];
                    rhss[i] = canonical[rhss[i]];
                },
                .atomic_cas, .memchr => {
                    lhss[i] = canonical[lhss[i]];
                    rhss[i] = canonical[rhss[i]];
                    auxs[i] = canonical[auxs[i]];
                },
                .call, .call_indirect, .syscall => {
                    if (op == .call_indirect) auxs[i] = canonical[auxs[i]];
                    const start = lhss[i];
                    const argc = rhss[i];
                    for (func.call_args.items[start .. start + argc]) |*a| {
                        a.* = canonical[a.*];
                    }
                },
                .param, .stack_alloc, .block, .jump, .atomic_fence, .nop => {},
            }

            const width: u8 = switch (op) {
                .load8, .store8 => 1,
                .load32, .store32 => 4,
                .load64, .store64 => 8,
                else => 0,
            };
            const ptr = lhss[i];
            if (op == .store8 or op == .store32 or op == .store64) {
                try stores.store(i, width);
            } else if (width != 0 and ptr < orig_n and ops[ptr] == .stack_alloc and @as(u64, rhss[i]) + width <= lhss[ptr]) {
                if (stores.get(ptr, rhss[i], width)) |v| {
                    const mask: u64 = if (width == 1) 0xff else 0xffffffff;
                    if (width == 8 or (is_const.get(v) and const_val[v] <= mask)) {
                        canonical[i] = v;
                        if (is_const.get(v)) {
                            is_const.set(i);
                            const_val[i] = const_val[v];
                        }
                    } else if (is_const.get(v)) {
                        const_val[i] = const_val[v] & mask;
                        is_const.set(i);
                        func.insts.set(i, Inst.makeConst(ty, const_val[i]));
                    } else {
                        const m = &narrow_masks[@intFromBool(width == 4)];
                        if (m.* == NONE) {
                            if (hoisted_consts.items.len == max_hoisted) continue;
                            m.* = @intCast(orig_n + hoisted_consts.items.len);
                            try hoisted_consts.append(scratch, Inst.makeConst(.u64, mask));
                            is_const.set(m.*);
                            const_val[m.*] = mask;
                        }
                        ops[i] = .bit_and;
                        lhss[i] = v;
                        rhss[i] = m.*;
                    }
                    stats.folded += 1;
                }
            }
        }
        try stores.flush();
    }

    // Reuse the dead constant flags as traversal marks.
    const visited = is_const;
    visited.clearAll();
    var path: std.ArrayListUnmanaged(ValueId) = .empty;
    // Forward block references can leave chains. Flatten once before DCE.
    for (canonical[0..orig_n], 0..) |parent, id| {
        if (parent == id) continue;
        var root: ValueId = @intCast(id);
        // Unreachable cycles of trivial phis may have no external value.
        while (canonical[root] != root and !visited.get(root)) {
            visited.set(root);
            try path.append(scratch, root);
            root = canonical[root];
        }
        if (visited.get(root)) canonical[root] = root;
        for (path.items) |v| {
            canonical[v] = root;
            visited.clear(v);
        }
        path.clearRetainingCapacity();
    }
    for (func.phi_incomings.items) |*inc| inc.value = canonical[inc.value];

    if (has_candidate) {
        escapes.canon = canonical;
        escapes.scan(true);
    }
    // Run O(n) Dead Code Elimination + Compaction (integrating any hoisted constants at block 0).
    const removed = try compactAndDce(allocator, scratch, func, local, hoisted_consts.items, canonical[0 .. orig_n + hoisted_consts.items.len], has_stack_alloc, module_opt, if (release) dom else null, hot_cold_layout, &stats);
    stats.dce_removed = removed;
    return stats;
}
