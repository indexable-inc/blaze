const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa.zig");
const Op = ssa.Op;
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const common = @import("common.zig");
const Loc = common.Loc;
const alignUp = common.alignUp;

const Bits = @Vector(2, u64);
const Row = struct {
    use: Bits = @splat(0),
    def: Bits = @splat(0),
    live_in: Bits = @splat(0),
    live_out: Bits = @splat(0),
};

fn bit(index: usize) Bits {
    return @bitCast(@as(u128, 1) << @intCast(index));
}

// Forward edges prove block order is topological. For shuffled layouts
// peel sinks using predecessor lists. Only a cyclic residue needs CHK.
fn acyclic(func: *const Function, work: []BlockId, remaining: []u32) bool {
    for (0..work.len) |b| {
        for (func.predsOf(@intCast(b))) |p| {
            if (p == b) return false;
            if (p > b) break;
        } else continue;
        break;
    } else return true;

    @memset(remaining, 0);
    for (0..work.len) |b| {
        for (func.predsOf(@intCast(b))) |p| remaining[p] += 1;
    }
    var len: usize = 0;
    for (remaining, 0..) |count, b| {
        if (count != 0) continue;
        work[len] = @intCast(b);
        len += 1;
    }
    var cursor: usize = 0;
    while (cursor < len) : (cursor += 1) {
        for (func.predsOf(work[cursor])) |p| {
            remaining[p] -= 1;
            if (remaining[p] == 0) {
                work[len] = p;
                len += 1;
            }
        }
    }
    return len == work.len;
}

// Seed the stack in ascending order so forward layouts converge in one
// reverse traversal. Monotone inputs let us accumulate outputs by OR.
fn propagate(func: *const Function, rows: []Row, work: []BlockId, queued: []bool, ids: []const ValueId, starts: []u32, ends: []u32) bool {
    for (work, 0..) |*b, i| b.* = @intCast(i);
    @memset(queued, true);
    var len = rows.len;
    while (len != 0) {
        len -= 1;
        const b = work[len];
        queued[b] = false;
        const row = &rows[b];
        const input = row.use | (row.live_out & ~row.def);
        if (@reduce(.And, input == row.live_in)) continue;
        row.live_in = input;
        for (func.predsOf(b)) |p| {
            rows[p].live_out |= input;
            if (!queued[p]) {
                work[len] = p;
                len += 1;
                queued[p] = true;
            }
        }
    }
    var unordered = false;
    for (func.blocks.items, rows) |blk, row| {
        var input: u128 = @bitCast(row.live_in);
        while (input != 0) : (input &= input - 1) {
            const i = @ctz(input);
            const v = if (ids.len == 0) i else ids[i];
            starts[v] = @min(starts[v], blk.inst_start);
            unordered = unordered or starts[v] < v;
        }
        var output: u128 = @bitCast(row.live_out);
        while (output != 0) : (output &= output - 1) {
            const i = @ctz(output);
            const v = if (ids.len == 0) i else ids[i];
            ends[v] = @max(ends[v], blk.inst_end - 1);
        }
    }
    return unordered;
}

/// Caller registers and argument registers fit the IPRA low-half mask.
/// Callee registers need only fit the full 32-bit save mask.
pub fn For(comptime Config: type) type {
    return struct {
        const CodegenMode = Config.CodegenMode;
        const CodegenError = Config.CodegenError;
        const arg_regs: []const u5 = Config.ARG_REGS;
        const max_params = Config.MAX_PARAMS;

        const argument_masks = blk: {
            var masks: [arg_regs.len + 1]u16 = @splat(0);
            for (arg_regs, 0..) |r, i| masks[i + 1] = masks[i] | (@as(u16, 1) << @intCast(r));
            break :blk masks;
        };

        fn freePartner(loc: Loc, start: u32, free_at: *const [Config.MAX_REGS]u32, caller: []const u5, callee: []const u5) ?u5 {
            if (loc.tag != .reg) return null;
            const r: u5 = @intCast(loc.val);
            if (free_at[r] > start) return null;
            if (std.mem.findScalar(u5, caller, r) != null or std.mem.findScalar(u5, callee, r) != null) return r;
            return null;
        }

        pub const Allocation = struct {
            locs: []Loc,
            use_count: []u32,
            single_user: []u32,
            iv_end: []u32,
            saved_callee: [12]u5,
            saved_callee_len: usize,
            has_calls: bool,
            outgoing_bytes: u32,
            locals_base: u32,
            spills_base: u32,
            frame_size: u32,
            lr_save_bytes: u32,
        };
        // SIMD slots are leaf-only. The GPR allocator consumes the low 16 bits.
        pub const Clobbers = struct {
            gpr: u32,
            fpr: u32,
            pub const abi: Clobbers = .{ .gpr = Config.ABI_GPR, .fpr = Config.ABI_FPR };
        };

        pub fn allocate(scratch: Allocator, func: *const Function, mode: CodegenMode, masks: []const Clobbers) CodegenError!Allocation {
            const n_insts = func.insts.len;
            const n_blocks = func.blocks.items.len;
            const ops = func.insts.items(.op);
            const lhss = func.insts.items(.lhs);
            const rhss = func.insts.items(.rhs);
            const auxs = func.insts.items(.aux);

            // Step 1: Compute live intervals (loop-aware) & killed flags.
            const iv_start = try scratch.alloc(u32, n_insts);
            const iv_end = try scratch.alloc(u32, n_insts);
            const killed = try scratch.alloc(u16, n_insts);
            const use_count = try scratch.alloc(u32, n_insts);
            const use_weight = try scratch.alloc(u32, n_insts);
            const loop_depth = try scratch.alloc(u32, n_blocks);
            @memset(use_count, 0);
            @memset(use_weight, 0);
            @memset(loop_depth, 0);
            const single_user = try scratch.alloc(u32, if (mode == .native) n_insts else 0);
            @memset(single_user, NONE);
            const Hint = struct { phi: ValueId = NONE, depth: u32 = 0 };
            const hints = try scratch.alloc(Hint, single_user.len);
            @memset(hints, .{});
            const headers = try scratch.alloc(bool, n_blocks);
            @memset(headers, false);
            var local_work: [128]BlockId = undefined;
            const work = if (n_blocks <= local_work.len) local_work[0..n_blocks] else try scratch.alloc(BlockId, n_blocks);
            if (mode == .native and n_blocks > 1 and !acyclic(func, work, loop_depth)) {
                @memset(loop_depth, 0);
                var dom = try @import("../ir/opt/dom.zig").computeDominators(scratch, func);
                defer dom.deinit(scratch);
                const seen = try @import("../l1_frontier.zig").DenseBitset.init(scratch, n_blocks);
                for (dom.rpo_order) |header| {
                    for (func.predsOf(header)) |tail| {
                        if (!dom.dominates(header, tail)) continue;
                        headers[header] = true;
                        // Mark the header first so the reverse walk stops there,
                        // including when the latch is the header itself.
                        work[0] = header;
                        seen.set(header);
                        var len: usize = 1;
                        if (!seen.testAndSet(tail)) {
                            work[len] = tail;
                            len += 1;
                        }
                        var cursor: usize = 1;
                        while (cursor < len) : (cursor += 1) {
                            for (func.predsOf(work[cursor])) |pred| {
                                if (dom.rpo_num[pred] == NONE or seen.testAndSet(pred)) continue;
                                work[len] = pred;
                                len += 1;
                            }
                        }
                        for (work[0..len]) |b| {
                            loop_depth[b] +|= 1;
                            seen.clear(b);
                        }
                    }
                }
            }

            @memset(iv_start, NONE);
            @memset(iv_end, 0);
            @memset(killed, 0);

            var call_positions: std.ArrayListUnmanaged(u32) = .empty;

            var any_out_of_order = false;
            const entry_has_preds = func.predsOf(0).len != 0;
            // ValueIds index instructions. Compact only when non-value
            // instructions would otherwise push a small function over 128.
            const multi = n_blocks > 1 or entry_has_preds;
            var local_heads: [128]u32 = undefined;
            const heads = if (!multi) local_heads[0..0] else if (n_insts <= 128) local_heads[0..n_insts] else try scratch.alloc(u32, n_insts);
            var ids: [128]ValueId = undefined;
            var count: usize = 0;
            const use_matrix = multi and fits: {
                if (n_insts <= 128) break :fits true;
                for (ops, 0..) |op, v| {
                    if (!op.producesValue()) continue;
                    if (count == ids.len) break :fits false;
                    ids[count] = @intCast(v);
                    heads[v] = @intCast(count);
                    count += 1;
                }
                break :fits true;
            };
            var local_rows: [128]Row = undefined;
            const rows = if (!use_matrix) local_rows[0..0] else if (n_blocks <= 128) local_rows[0..n_blocks] else try scratch.alloc(Row, n_blocks);
            @memset(rows, .{});
            const CrossUse = struct { block: BlockId, next: u32 };
            const Uses = struct {
                alloc: Allocator,
                function: *const Function,
                ops: []const Op,
                entry_has_preds: bool,
                heads: []u32,
                rows: []Row,

                list: std.ArrayListUnmanaged(CrossUse) = .empty,
                counts: []u32,
                users: []u32,
                weights: []u32,
                depths: []const u32,
                starts: []u32,
                ends: []u32,
                unordered: *bool,

                fn record(self: *@This(), block: usize, v: ValueId, pos: u32) !void {
                    if (v >= self.ends.len) return;
                    const blk = self.function.blocks.items[block];
                    if (self.heads.len != 0 and (v < blk.inst_start or v >= blk.inst_end or (self.entry_has_preds and self.ops[v] == .param))) {
                        if (self.rows.len != 0) {
                            self.rows[block].use |= bit(if (self.ops.len <= 128) v else self.heads[v]);
                        } else {
                            try self.list.append(self.alloc, .{ .block = @intCast(block), .next = self.heads[v] });
                            self.heads[v] = @intCast(self.list.items.len - 1);
                        }
                    }
                    if (self.users.len != 0) self.users[v] = pos;
                    self.counts[v] +|= 1;
                    self.weights[v] +|= @as(u32, 1) << @intCast(@min(self.depths[block] *| 3, 16));
                    self.ends[v] = @max(self.ends[v], pos);
                    if (pos < v) self.unordered.* = true;
                    self.starts[v] = @min(self.starts[v], pos);
                }
            };
            var uses = Uses{
                .alloc = scratch,
                .function = func,
                .ops = ops,
                .entry_has_preds = entry_has_preds,
                .heads = heads,
                .rows = rows,
                .counts = use_count,
                .users = single_user,
                .weights = use_weight,
                .depths = loop_depth,
                .starts = iv_start,
                .ends = iv_end,
                .unordered = &any_out_of_order,
            };
            if (!use_matrix) @memset(heads, NONE);

            for (func.blocks.items, 0..) |blk, b_idx| {
                var i: u32 = blk.inst_start;
                while (i < blk.inst_end) : (i += 1) {
                    const op = ops[i];
                    // Parameters originate in the prologue, outside every loop.
                    if (use_matrix and op != .param and op.producesValue())
                        rows[b_idx].def |= bit(if (n_insts <= 128) i else heads[i]);
                    if (op.producesValue() and op != .stack_alloc) {
                        if (iv_start[i] == NONE or i < iv_start[i]) {
                            iv_start[i] = i;
                        } else if (iv_start[i] < i) {
                            any_out_of_order = true;
                        }
                        if (i > iv_end[i]) iv_end[i] = i;
                    }
                    if (switch (op) {
                        .call,
                        .call_indirect,
                        .syscall,
                        .memchr,
                        .atomic_cas,
                        .atomic_rmw_add,
                        .atomic_rmw_sub,
                        .atomic_rmw_xchg,
                        .atomic_rmw_and,
                        .atomic_rmw_or,
                        .atomic_rmw_xor,
                        => true,
                        else => false,
                    }) {
                        try call_positions.append(scratch, i);
                    }
                    switch (op) {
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
                        .store8,
                        .store32,
                        .store64,
                        .gep,
                        .sfi_store8,
                        .sfi_store64,
                        .atomic_store,
                        .atomic_rmw_add,
                        .atomic_rmw_sub,
                        .atomic_rmw_xchg,
                        .atomic_rmw_and,
                        .atomic_rmw_or,
                        .atomic_rmw_xor,
                        => {
                            try uses.record(b_idx, lhss[i], i);
                            try uses.record(b_idx, rhss[i], i);
                        },
                        .select, .memchr, .atomic_cas => {
                            try uses.record(b_idx, lhss[i], i);
                            try uses.record(b_idx, rhss[i], i);
                            try uses.record(b_idx, auxs[i], i);
                        },
                        .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => {
                            try uses.record(b_idx, lhss[i], i);
                        },
                        .call, .call_indirect, .syscall => {
                            if (op == .call_indirect) try uses.record(b_idx, auxs[i], i);
                            for (func.callArgsOf(i)) |a| try uses.record(b_idx, a, i);
                        },
                        .phi => {
                            // Phi incoming values are read at the end of their predecessor block.
                            for (func.phiArgsOf(i)) |inc| {
                                const pred_end = func.blocks.items[inc.block].inst_end - 1;
                                try uses.record(inc.block, inc.value, pred_end);
                                if (inc.value < hints.len) {
                                    single_user[inc.value] = i;
                                    const hint = &hints[inc.value];
                                    if (hint.phi == NONE or loop_depth[inc.block] > hint.depth)
                                        hint.* = .{ .phi = i, .depth = loop_depth[inc.block] };
                                }
                            }
                        },
                        else => {},
                    }
                }
            }

            for (func.blocks.items, headers) |blk, header| {
                if (!header) continue;
                for (blk.inst_start..blk.inst_end) |v| {
                    if (ops[v] == .phi) use_weight[v] *|= 2;
                }
            }

            if (use_matrix) {
                // Header flags are dead after weighting phi uses.
                if (propagate(func, rows, work, headers, ids[0..count], iv_start, iv_end)) any_out_of_order = true;
            }
            // Transpose live-in sets: propagate one SSA value at a time, stopping
            // at its unique definition. Phi inputs were seeded at predecessor exits.
            // Reuse the block bitset, clearing only reached blocks between values.
            if (uses.list.items.len != 0) {
                const live_in = try @import("../l1_frontier.zig").DenseBitset.init(scratch, n_blocks);
                const queue = work;
                for (uses.heads, 0..) |head, v| {
                    if (head == NONE) continue;
                    var len: usize = 0;
                    var edge = head;
                    while (edge != NONE) {
                        const use = uses.list.items[edge];
                        edge = use.next;
                        if (!live_in.testAndSet(use.block)) {
                            queue[len] = use.block;
                            len += 1;
                        }
                    }
                    var cursor: usize = 0;
                    while (cursor < len) : (cursor += 1) {
                        const b = queue[cursor];
                        iv_start[v] = @min(iv_start[v], func.blocks.items[b].inst_start);
                        for (func.predsOf(b)) |pred| {
                            const blk = func.blocks.items[pred];
                            iv_end[v] = @max(iv_end[v], blk.inst_end - 1);
                            if (ops[v] != .param and blk.inst_start <= v and v < blk.inst_end) continue;
                            if (!live_in.testAndSet(pred)) {
                                queue[len] = pred;
                                len += 1;
                            }
                        }
                    }
                    for (queue[0..len]) |b| live_in.clear(b);
                    if (iv_start[v] < v) any_out_of_order = true;
                }
            }

            // Count calls strictly inside each interval. Parameters are materialized
            // in the prologue, so they also cross a call at position zero.
            if (call_positions.items.len > 0) {
                const calls_before = try scratch.alloc(u32, n_insts + 1);
                @memset(calls_before, 0);
                for (call_positions.items) |pos| calls_before[pos + 1] = 1;
                for (1..calls_before.len) |pos| calls_before[pos] += calls_before[pos - 1];
                // Range OR tree over calls, so long live ranges never rescan a loop.
                const n = call_positions.items.len;
                const tree = try scratch.alloc(u16, 2 * n);
                for (call_positions.items, tree[n..]) |pos, *mask| {
                    mask.* = 0xffff;
                    if (ops[pos] == .call and auxs[pos] < masks.len) {
                        mask.* = @truncate(masks[auxs[pos]].gpr);
                        const argc = @min(arg_regs.len, func.callArgsOf(pos).len);
                        mask.* |= argument_masks[argc];
                    }
                }
                var k = n;
                while (k > 1) {
                    k -= 1;
                    tree[k] = tree[k * 2] | tree[k * 2 + 1];
                }
                for (iv_start, 0..) |start, v| {
                    if (start == NONE) continue;
                    const first = if (ops[v] == .param) 0 else if (start == v) start + 1 else start;
                    var l = n + calls_before[first];
                    var r = n + calls_before[iv_end[v]];
                    while (l < r) {
                        if (l & 1 != 0) {
                            killed[v] |= tree[l];
                            l += 1;
                        }
                        if (r & 1 != 0) {
                            r -= 1;
                            killed[v] |= tree[r];
                        }
                        l >>= 1;
                        r >>= 1;
                    }
                }
            }

            // Step 2: Fast Linear-Scan Register Allocation + Stack Slot Sizing
            const locs = try scratch.alloc(Loc, n_insts);
            @memset(locs, .{});

            // Guard exits bypass the normal epilogue and cannot use callee saves.
            const guarded = Config.guardedFrame(mode);
            const callee_pool: []const u5 = if (guarded) &.{} else if (mode.isSfi()) Config.CALLEE_REGS_SFI else Config.CALLEE_REGS_NATIVE;

            if (func.param_count > max_params or (mode.isSfi() and func.param_count > arg_regs.len)) return error.TooManyCallArgs;
            var outgoing_bytes: u32 = 0;
            var has_calls = false;
            for (0..n_insts) |i| {
                if (ops[i] == .call or ops[i] == .call_indirect) {
                    has_calls = true;
                    const argc = func.callArgsOf(i).len;
                    if (argc > max_params or (mode.isSfi() and argc > arg_regs.len)) return error.TooManyCallArgs;
                    outgoing_bytes = @max(outgoing_bytes, alignUp(@intCast((argc -| arg_regs.len) * 8), 16));
                }
            }

            // Reserve local stack_alloc regions first (offsets finalized after callee-saved count is known).
            var stack_obj_rel: std.ArrayListUnmanaged(struct { vreg: ValueId, rel_off: u32 }) = .empty;
            var local_bytes: u32 = 0;

            for (0..n_insts) |i| {
                if (ops[i] == .stack_alloc) {
                    const sz = @max(lhss[i], 8);
                    const al = @max(rhss[i], 8);
                    if (sz > std.math.maxInt(u24) or al > std.math.maxInt(u24)) return error.FrameTooLarge;
                    if (!Config.validAlignment(al)) return error.FrameTooLarge;
                    local_bytes = alignUp(local_bytes, al);
                    try stack_obj_rel.append(scratch, .{ .vreg = @intCast(i), .rel_off = local_bytes });
                    local_bytes += sz;
                    if (local_bytes > std.math.maxInt(u24)) return error.FrameTooLarge;
                }
            }
            local_bytes = alignUp(local_bytes, 8);

            var reg_free_at: [Config.MAX_REGS]u32 = @splat(0);
            var used_callee_mask: u32 = 0;
            var spill_count: u32 = 0;

            const native_regs: []const u5 = Config.NATIVE_CALLER_REGS;
            const caller_pool: []const u5 = if (mode == .native) native_regs else Config.CALLER_REGS;

            var active_vreg: [Config.MAX_REGS]ValueId = @splat(NONE);

            // Parameters are simultaneously live at entry.
            for (0..n_insts) |i_usize| {
                const i: u32 = @intCast(i_usize);
                if (ops[i] != .param or iv_start[i] == NONE) continue;
                var chosen: ?u5 = null;
                if (killed[i] != 0xffff) {
                    for (caller_pool) |r| {
                        if (killed[i] & (@as(u16, 1) << @intCast(r)) != 0) continue;
                        if (reg_free_at[r] == 0) {
                            chosen = r;
                            break;
                        }
                    }
                }
                if (chosen == null) {
                    for (callee_pool) |r| {
                        if (reg_free_at[r] == 0) {
                            chosen = r;
                            used_callee_mask |= (@as(u32, 1) << r);
                            break;
                        }
                    }
                }
                if (chosen) |r| {
                    active_vreg[r] = i;
                    reg_free_at[r] = iv_end[i] + 1;
                    locs[i] = .{ .tag = .reg, .val = r };
                } else {
                    locs[i] = .{ .tag = .spill, .val = spill_count * 8 };
                    spill_count += 1;
                }
            }

            const alloc_order = if (any_out_of_order) blk: {
                const ord = try scratch.alloc(u32, n_insts);
                // Stable scatter by start retains ValueId order for ties.
                // Cross-use heads are dead. NONE intervals never enter the scan.
                const buckets = if (heads.len == n_insts) heads else try scratch.alloc(u32, n_insts);
                @memset(buckets, 0);
                for (iv_start) |start| {
                    if (start != NONE) buckets[start] += 1;
                }
                var total: u32 = 0;
                for (buckets) |*bucket| {
                    const size = bucket.*;
                    bucket.* = total;
                    total += size;
                }
                for (iv_start, 0..) |start, v| {
                    if (start == NONE) continue;
                    ord[buckets[start]] = @intCast(v);
                    buckets[start] += 1;
                }
                break :blk ord[0..total];
            } else null;

            for (0..(if (alloc_order) |ord| ord.len else n_insts)) |ord_idx| {
                const i: u32 = if (alloc_order) |ord| ord[ord_idx] else @intCast(ord_idx);
                if (ops[i] == .param or iv_start[i] == NONE) continue;
                if (Config.REMAT_CONSTANTS and mode == .native and ops[i] == .const_u64) {
                    locs[i] = .{ .tag = .remat, .val = i };
                    continue;
                }
                if (!ops[i].producesValue() or ops[i] == .stack_alloc) continue;
                const cur_start = iv_start[i];

                var allowed: [native_regs.len]u5 = undefined;
                const eligible: []const u5 = if (killed[i] == 0) caller_pool else if (killed[i] == 0xffff) &.{} else blk: {
                    var len: usize = 0;
                    for (caller_pool) |r| {
                        if (killed[i] & (@as(u16, 1) << @intCast(r)) != 0) continue;
                        allowed[len] = r;
                        len += 1;
                    }
                    break :blk allowed[0..len];
                };
                var chosen: ?u5 = null;
                if (mode == .native) {
                    // Only reuse a partner whose interval has ended. Check both
                    // directions since scan order can differ from definition order.
                    var depth: u32 = 0;
                    const hint = hints[i];
                    if (hint.phi != NONE) {
                        chosen = freePartner(locs[hint.phi], cur_start, &reg_free_at, eligible, callee_pool);
                        depth = hint.depth;
                    }
                    if (ops[i] == .phi) {
                        for (func.phiArgsOf(i)) |inc| {
                            if (inc.value >= n_insts or (chosen != null and loop_depth[inc.block] <= depth)) continue;
                            chosen = freePartner(locs[inc.value], cur_start, &reg_free_at, eligible, callee_pool) orelse continue;
                            depth = loop_depth[inc.block];
                        }
                    }
                }
                for ([_][]const u5{ eligible, callee_pool }) |pool| {
                    if (chosen != null) break;
                    for (pool) |r| {
                        if (reg_free_at[r] <= cur_start) {
                            chosen = r;
                            break;
                        }
                    }
                }
                if (chosen) |r| {
                    if (std.mem.findScalar(u5, callee_pool, r) != null) used_callee_mask |= @as(u32, 1) << r;
                }

                if (mode == .native and chosen == null) {
                    var victim = i;
                    for ([_][]const u5{ eligible, callee_pool }) |pool| {
                        for (pool) |r| {
                            const v = active_vreg[r];
                            if (use_weight[v] < use_weight[victim] or
                                (use_weight[v] == use_weight[victim] and iv_end[v] > iv_end[victim]))
                            {
                                victim = v;
                                chosen = r;
                            }
                        }
                    }
                    if (chosen != null) locs[victim] = .{ .tag = .spill, .val = 0 };
                }
                if (chosen) |r| {
                    active_vreg[r] = i;
                    reg_free_at[r] = iv_end[i] + 1;
                    locs[i] = .{ .tag = .reg, .val = r };
                } else {
                    locs[i] = .{ .tag = .spill, .val = spill_count * 8 };
                    spill_count += 1;
                }
            }

            // Assign slots after eviction to cover the entire original interval.
            if (mode == .native) {
                const spill_free_at = try scratch.alloc(u32, n_insts);
                spill_count = 0;
                for ([_]bool{ true, false }) |params| {
                    for (0..(if (alloc_order) |ord| ord.len else n_insts)) |ord_idx| {
                        const i: u32 = if (alloc_order) |ord| ord[ord_idx] else @intCast(ord_idx);
                        if ((ops[i] == .param) != params or locs[i].tag != .spill) continue;
                        const start = if (params) 0 else iv_start[i];
                        var slot: u32 = 0;
                        while (slot < spill_count and spill_free_at[slot] > start) slot += 1;
                        if (slot == spill_count) spill_count += 1;
                        spill_free_at[slot] = iv_end[i] + 1;
                        locs[i].val = slot * 8;
                    }
                }
            }

            var saved_callee: [12]u5 = undefined;
            var saved_callee_len: usize = 0;
            for (callee_pool) |r| {
                if ((used_callee_mask & (@as(u32, 1) << r)) != 0) {
                    saved_callee[saved_callee_len] = r;
                    saved_callee_len += 1;
                }
            }

            // Frame layout (all positive offsets from SP after `sub sp, sp, #frame_size`):
            // Outgoing stack arguments, optional frame record, then saved callee registers.
            // [locals_base .. locals_base + local_bytes): stack_alloc objects
            // [spills_base .. spills_base + spill_count * 8): spill slots
            const save_bytes: u32 = @intCast(saved_callee_len * 8);
            const callee_save_bytes = if (mode.isSfi()) save_bytes else alignUp(save_bytes, 16);
            const lr_save_bytes: u32 = if (!Config.LINK_REGISTER) 0 else if (mode.isSfi()) (if (has_calls) 8 else 0) else if (has_calls) 16 else 0;
            const locals_base: u32 = outgoing_bytes + lr_save_bytes + callee_save_bytes;
            const spills_base: u32 = alignUp(locals_base + local_bytes, 8);
            const raw_frame_size: u32 = alignUp(spills_base + spill_count * 8, 16);
            // In `sc_sfi_guard4g`, `sub sp, sp, #frame` must be a single instruction (`<= 4080`, or 4096-multiple).
            const frame_size = if (guarded and raw_frame_size > 4080) alignUp(raw_frame_size, 4096) else raw_frame_size;
            // Native SP adjustments encode two 12-bit chunks. SFI fuel and IXTV1 still bound frames to 16 bits.
            if (frame_size > Config.MAX_FRAME or (mode.isSfi() and frame_size > std.math.maxInt(u16))) return error.FrameTooLarge;

            for (stack_obj_rel.items) |obj| {
                locs[obj.vreg] = .{ .tag = .stack_obj, .val = locals_base + obj.rel_off };
            }
            for (0..n_insts) |i| {
                if (locs[i].tag == .spill) {
                    locs[i].val += spills_base;
                }
            }
            return .{
                .locs = locs,
                .use_count = use_count,
                .single_user = single_user,
                .iv_end = iv_end,
                .saved_callee = saved_callee,
                .saved_callee_len = saved_callee_len,
                .has_calls = has_calls,
                .outgoing_bytes = outgoing_bytes,
                .locals_base = locals_base,
                .spills_base = spills_base,
                .frame_size = frame_size,
                .lr_save_bytes = lr_save_bytes,
            };
        }
    };
}
