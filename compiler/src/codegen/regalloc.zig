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

// Count natural loops, not backedges. Latches that share a header seed a
// single reverse walk. Dominance excludes backward edges in shuffled DAGs.
fn loopDepths(scratch: Allocator, func: *const Function, work: []BlockId, depth: []u32) !void {
    const dag = acyclic(func, work, depth);
    @memset(depth, 0);
    if (dag) return;
    var dom = try @import("../ir/opt/dom.zig").computeDominators(scratch, func);
    defer dom.deinit(scratch);
    var seen = try @import("../l1_frontier.zig").DenseBitset.init(scratch, depth.len);
    defer seen.deinit(scratch);
    for (dom.rpo_order) |header| {
        var len: usize = 0;
        for (func.predsOf(header)) |tail| {
            if (!dom.dominates(header, tail)) continue;
            if (len == 0) {
                work[0] = header;
                seen.set(header);
                len = 1;
            }
            if (seen.testAndSet(tail)) continue;
            work[len] = tail;
            len += 1;
        }
        // Skip the header so we never walk into the preheader.
        var cursor: usize = 1;
        while (cursor < len) : (cursor += 1) {
            for (func.predsOf(work[cursor])) |pred| {
                if (dom.rpo_num[pred] == NONE or seen.testAndSet(pred)) continue;
                work[len] = pred;
                len += 1;
            }
        }
        for (work[0..len]) |b| {
            depth[b] += 1;
            seen.clear(b);
        }
    }
}

fn useCost(depth: u32) u32 {
    const costs = [_]u32{ 1, 10, 100, 1000, 10000 };
    return costs[@min(depth, costs.len - 1)];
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
/// Promote private 16-byte slots only when every address use is a vector
/// operand. Cross-block slots keep a dedicated register across backedges.
/// Block-local slots can reuse a register after their last read.
pub fn neonSlots(scratch: std.mem.Allocator, func: *const Function, counts: []const u32) ![]const u5 {
    const ops = func.insts.items(.op);
    const aux = func.insts.items(.aux);
    const Slot = struct { uses: u32 = 0, first: u32 = NONE, last: u32 = 0, block: u32 = NONE, global: bool = false, defined: bool = false };
    var slots: []Slot = &.{};
    for (func.blocks.items) |block| {
        var i = block.inst_start;
        while (i < block.inst_end) : (i += 1) {
            if (ops[i] != .syscall) continue;
            const op = ssa.Neon.decode(aux[i]) orelse return &.{};
            if (slots.len == 0) {
                slots = try scratch.alloc(Slot, ops.len);
                @memset(slots, .{});
            }
            const args = func.callArgsOf(i);
            for (args, 0..) |v, j| {
                if (ops[v] != .stack_alloc or func.insts.items(.lhs)[v] != 16) continue;
                const output = op.vectorResult() and j + 1 == args.len;
                if (!output and (if (j == 0) op == .splat else !op.binary())) continue;
                const slot = &slots[v];
                if (slot.uses == 0) {
                    slot.first = i;
                    slot.block = block.inst_start;
                    slot.defined = output;
                }
                slot.global = slot.global or slot.block != block.inst_start;
                slot.uses += 1;
                slot.last = i;
            }
        }
    }
    if (slots.len == 0) return &.{};
    const regs = try scratch.alloc(u5, ops.len);
    @memset(regs, 0);
    var end: [16]u32 = @splat(0);
    for ([_]bool{ true, false }) |global| {
        for (slots, 0..) |s, v| {
            if (!s.defined or s.global != global or counts[v] != s.uses) continue;
            for (&end, 0..) |*until, r| {
                if (until.* >= s.first) continue;
                regs[v] = @intCast(16 + r);
                until.* = if (global) NONE else s.last;
                break;
            }
        }
    }
    return regs;
}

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
            if (mode == .native) {
                if (try tryForward(scratch, func, masks)) |result| return result;
            }
            return referenceAllocate(scratch, func, mode, masks);
        }

        // Bit positions encode allocation preference, independent of ISA numbering.
        const native_order = Config.NATIVE_CALLER_REGS ++ Config.CALLEE_REGS_NATIVE;
        const preference = blk: {
            var bits: [Config.MAX_REGS]u32 = @splat(0);
            for (native_order, 0..) |r, i| bits[r] = 1 << i;
            break :blk bits;
        };

        fn callMask(op: Op, target: u32, argc: usize, masks: []const Clobbers) u16 {
            if (op != .call or target >= masks.len) return 0xffff;
            return @as(u16, @truncate(masks[target].gpr)) | argument_masks[@min(arg_regs.len, argc)];
        }

        fn stackObject(bytes: *u32, size: u32, alignment: u32) CodegenError!Loc {
            const al = @max(alignment, 8);
            const limit = std.math.maxInt(u24);
            if (size > limit or al > limit or !Config.validAlignment(al)) return error.FrameTooLarge;
            const offset = alignUp(bytes.*, al);
            bytes.* = offset + @max(size, 8);
            if (bytes.* > limit) return error.FrameTooLarge;
            return .{ .tag = .stack_obj, .val = offset };
        }

        const ForwardUses = struct {
            counts: []u32,
            users: []u32,
            ends: []u32,

            inline fn record(self: ForwardUses, v: u32, pos: u32) bool {
                if (v == NONE) return true;
                if (v >= pos) return false;
                self.counts[v] += 1;
                self.users[v] = pos;
                self.ends[v] = @max(self.ends[v], pos);
                return true;
            }
        };

        /// In forward block order, every intervening predecessor exit lies
        /// between definition and use. No live-in propagation can extend an
        /// interval. Phi inputs are consumed at predecessor exits.
        pub fn tryForward(scratch: Allocator, func: *const Function, masks: []const Clobbers) !?Allocation {
            const n = func.insts.len;
            if (n == 0 or n > 256 or func.param_count > max_params) return null;
            var next: usize = 0;
            for (func.blocks.items, 0..) |block, b| {
                if (block.inst_start != next) return null;
                next = block.inst_end;
                for (func.predsOf(@intCast(b))) |pred| if (pred >= b) return null;
            }
            if (next != n) return null;
            const ops = func.insts.items(.op);
            const lhs = func.insts.items(.lhs);
            const rhs = func.insts.items(.rhs);
            const aux = func.insts.items(.aux);
            const words = try scratch.alloc(u32, 4 * n);
            const expire = words[0..n];
            const uses = ForwardUses{ .counts = words[n .. 2 * n], .users = words[2 * n .. 3 * n], .ends = words[3 * n ..] };
            @memset(words[0 .. 2 * n], 0);
            @memset(uses.users, NONE);
            const locs = try scratch.alloc(Loc, n);
            var local_bytes: u32 = 0;
            var calls: [8]struct { pos: u32, killed: u32 } = undefined;
            var count: usize = 0;
            var last_param: u32 = 0;
            for (ops, 0..) |op, idx| {
                const i: u32 = @intCast(idx);
                uses.ends[i] = if (op.producesValue() and op != .stack_alloc) i else 0;
                switch (op) {
                    .stack_alloc => {
                        locs[i] = try stackObject(&local_bytes, lhs[i], rhs[i]);
                    },
                    .phi => for (func.phiArgsOf(i)) |inc| {
                        const end = func.blocks.items[inc.block].inst_end - 1;
                        if (end >= i or inc.value >= end or !uses.record(inc.value, end)) return null;
                        uses.users[inc.value] = i;
                    },
                    .call, .call_indirect => {
                        const args = func.callArgsOf(i);
                        if (count == calls.len or args.len > arg_regs.len) return null;
                        if (op == .call_indirect and !uses.record(aux[i], i)) return null;
                        for (args) |arg| if (!uses.record(arg, i)) return null;
                        const mask = callMask(op, aux[i], args.len, masks);
                        var killed: u32 = 0;
                        inline for (Config.NATIVE_CALLER_REGS) |r| {
                            if (mask & (@as(u16, 1) << @intCast(r)) != 0) killed |= preference[r];
                        }
                        calls[count] = .{ .pos = i, .killed = killed };
                        count += 1;
                    },
                    .param => {
                        if (i != last_param + 1) return null;
                        last_param = i;
                    },
                    .block, .jump, .nop, .const_u64, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .atomic_fence => {},
                    .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .ret, .copy => if (!uses.record(lhs[i], i)) return null,
                    .select => if (!uses.record(lhs[i], i) or !uses.record(rhs[i], i) or !uses.record(aux[i], i)) return null,
                    else => {
                        if (!op.isBinary() and switch (op) {
                            .store8, .store32, .store64, .gep, .sfi_store8, .sfi_store64, .atomic_store => false,
                            else => true,
                        }) return null;
                        if (!uses.record(lhs[i], i) or !uses.record(rhs[i], i)) return null;
                    },
                }
            }

            var free: u32 = (1 << native_order.len) - 1;
            var saved: u32 = 0;
            var cursor: usize = 0;

            for (ops, 0..) |op, i| {
                if (cursor < count and calls[cursor].pos == i) cursor += 1;
                if (op == .stack_alloc) continue;
                if (Config.REMAT_CONSTANTS and op == .const_u64) {
                    locs[i] = .{ .tag = .remat, .val = @intCast(i) };
                } else if (op.producesValue()) {
                    var allowed: u32 = std.math.maxInt(u32);
                    for (calls[cursor..count]) |call| {
                        if (call.pos >= uses.ends[i]) break;
                        allowed &= ~call.killed;
                    }
                    var available = free & allowed;
                    // A copy reads before writing. Transfer ownership of the
                    // dying register, cancelling the old pending expiration.
                    if (op == .copy and lhs[i] < i and uses.ends[lhs[i]] == i and locs[lhs[i]].tag == .reg) {
                        const partner = preference[locs[lhs[i]].val];
                        if (allowed & partner != 0) {
                            available = partner;
                            free |= partner;
                            expire[i] &= ~partner;
                        }
                    }
                    if (available == 0) return null;
                    // All loop depths are zero, so prefer the first free incoming.
                    if (op == .phi) for (func.phiArgsOf(i)) |inc| {
                        const loc = locs[inc.value];
                        if (loc.tag != .reg) continue;
                        const partner = preference[loc.val];
                        if (available & partner != 0) {
                            available = partner;
                            break;
                        }
                    };
                    const chosen_bit = available & (0 -% available);
                    free ^= chosen_bit;
                    const r = native_order[@ctz(chosen_bit)];
                    saved |= @as(u32, 1) << r;
                    locs[i] = .{ .tag = .reg, .val = r };
                    // Prologue parameters are simultaneous. Otherwise a register
                    // becomes free only after its final reader gets a destination.
                    expire[@max(last_param, uses.ends[i])] |= chosen_bit;
                } else locs[i] = .{};
                free |= expire[i];
            }
            return try finish(.native, Config.CALLEE_REGS_NATIVE, saved, count != 0, 0, local_bytes, 0, locs, uses.counts, uses.users, uses.ends);
        }

        pub fn referenceAllocate(scratch: Allocator, func: *const Function, mode: CodegenMode, masks: []const Clobbers) CodegenError!Allocation {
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

            const single_user = try scratch.alloc(u32, if (mode == .native) n_insts else 0);
            @memset(single_user, NONE);
            const Hint = struct { phi: ValueId = NONE, depth: u32 = 0 };
            const hints = try scratch.alloc(Hint, single_user.len);
            @memset(hints, .{});

            var local_work: [128]BlockId = undefined;
            const work = if (n_blocks <= local_work.len) local_work[0..n_blocks] else try scratch.alloc(BlockId, n_blocks);
            if (mode == .native) try loopDepths(scratch, func, work, loop_depth) else @memset(loop_depth, 0);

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
                    self.weights[v] +|= useCost(self.depths[block]);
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
                        else => if (op.isBinary()) {
                            try uses.record(b_idx, lhss[i], i);
                            try uses.record(b_idx, rhss[i], i);
                        },
                    }
                }
            }

            if (use_matrix) {
                const queued = try scratch.alloc(bool, n_blocks);
                if (propagate(func, rows, work, queued, ids[0..count], iv_start, iv_end)) any_out_of_order = true;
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
                    mask.* = callMask(ops[pos], auxs[pos], if (ops[pos] == .call) func.callArgsOf(pos).len else 0, masks);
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
            var local_bytes: u32 = 0;
            for (ops, 0..) |op, i| {
                if (op == .stack_alloc) locs[i] = try stackObject(&local_bytes, lhss[i], rhss[i]);
            }

            var reg_free_at: [Config.MAX_REGS]u32 = @splat(0);
            var used_callee_mask: u32 = 0;
            var spill_count: u32 = 0;

            const native_regs: []const u5 = Config.NATIVE_CALLER_REGS;
            const caller_pool: []const u5 = if (mode == .native) native_regs else Config.CALLER_REGS;

            var active_vreg: [Config.MAX_REGS]ValueId = @splat(NONE);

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

            // Parameters are simultaneously live at entry. Apply the same
            // pressure policy even when parameters alone exhaust the pool.
            for ([_]bool{ true, false }) |params| {
                const order = if (params) null else alloc_order;
                for (0..(if (order) |ord| ord.len else n_insts)) |ord_idx| {
                    const i: u32 = if (order) |ord| ord[ord_idx] else @intCast(ord_idx);
                    if ((ops[i] == .param) != params or iv_start[i] == NONE) continue;
                    if (Config.REMAT_CONSTANTS and mode == .native and ops[i] == .const_u64) {
                        locs[i] = .{ .tag = .remat, .val = i };
                        continue;
                    }
                    if (!ops[i].producesValue() or ops[i] == .stack_alloc) continue;
                    const cur_start = if (params) 0 else iv_start[i];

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
                        if (ops[i] == .copy and lhss[i] < n_insts and cur_start == i and iv_end[lhss[i]] == i) {
                            chosen = freePartner(locs[lhss[i]], i + 1, &reg_free_at, eligible, callee_pool) orelse chosen;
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

            return finish(mode, callee_pool, used_callee_mask, has_calls, outgoing_bytes, local_bytes, spill_count, locs, use_count, single_user, iv_end);
        }

        fn finish(mode: CodegenMode, callee_pool: []const u5, used_callee_mask: u32, has_calls: bool, outgoing_bytes: u32, local_bytes: u32, spill_count: u32, locs: []Loc, use_count: []u32, single_user: []u32, iv_end: []u32) CodegenError!Allocation {
            const guarded = Config.guardedFrame(mode);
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

            if (spill_count != 0 or (local_bytes != 0 and locals_base != 0)) for (locs) |*loc| {
                if (loc.tag == .stack_obj) loc.val += locals_base;
                if (loc.tag == .spill) loc.val += spills_base;
            };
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

test "regalloc natural loop depth counts shared latches once and nested loops twice" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "nested", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const outer = try b.createBlock();
    const inner = try b.createBlock();
    const latch = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    try b.jump(outer);
    b.switchToBlock(outer);
    try b.branch(x, outer, inner);
    b.switchToBlock(inner);
    try b.branch(x, inner, latch);
    b.switchToBlock(latch);
    try b.branch(x, outer, exit);
    b.switchToBlock(exit);
    try b.ret(x);
    const func = try b.finish();
    var work: [5]BlockId = undefined;
    var depth: [5]u32 = undefined;
    try loopDepths(a, &func, &work, &depth);
    try std.testing.expectEqualSlices(u32, &.{ 0, 1, 2, 1, 0 }, &depth);
    for ([_]u32{ 1, 10, 100, 1000, 10000, 10000 }, 0..) |expected, d|
        try std.testing.expectEqual(expected, useCost(@intCast(d)));
}

test "regalloc copy transfers a dying source and retains ownership until last use" {
    const arm = @import("aarch64/regalloc.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "copy", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    // SsaBuilder strips trivial copies at finish. Restore one in the
    // finished stream so both register scans must process it.
    const y = try b.add(x, x);
    const z = try b.sub(y, y);
    try b.ret(try b.add(y, z));
    const func = try b.finish();
    const ops = func.insts.items(.op);
    const dest = std.mem.findScalar(Op, ops, .add).?;
    const source = func.insts.items(.lhs)[dest];
    ops[dest] = .copy;
    func.insts.items(.rhs)[dest] = NONE;
    const scan = try arm.referenceAllocate(a, &func, .native, &.{});
    const fast = (try arm.tryForward(a, &func, &.{})).?;
    try std.testing.expectEqualDeep(scan.locs, fast.locs);
    try std.testing.expectEqualDeep(scan.locs[source], scan.locs[dest]);
    try std.testing.expect(scan.locs[dest].val != scan.locs[dest + 1].val);
}

test "regalloc spills a cold parameter before a longer live loop condition" {
    const arm = @import("aarch64/regalloc.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const params: [26]ssa.IrType = @splat(.u64);
    var b = try ssa.SsaBuilder.init(a, "pressure", &params, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    var cold: [25]ValueId = undefined;
    for (&cold, 0..) |*v, i| v.* = try b.param(@intCast(i));
    const hot = try b.param(25);
    try b.jump(loop);
    b.switchToBlock(loop);
    try b.branch(hot, loop, exit);
    b.switchToBlock(exit);
    // Each cold value has two uses, as does hot. Only the loop weight
    // distinguishes them, and hot would lose on the endpoint tiebreak.
    var sum = try b.add(cold[0], cold[0]);
    for (cold[1..]) |v| sum = try b.add(sum, try b.add(v, v));
    try b.ret(try b.add(sum, hot));
    const func = try b.finish();
    const scan = try arm.allocate(a, &func, .native, &.{});
    const cond = func.insts.items(.lhs)[func.blocks.items[loop].inst_end - 1];
    try std.testing.expect(scan.locs[cond].tag == .reg);
    try std.testing.expect(scan.frame_size > scan.spills_base);
}
