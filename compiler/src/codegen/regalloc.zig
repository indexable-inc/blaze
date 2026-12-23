const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Op = ssa.Op;
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const common = @import("common.zig");
const Loc = common.Loc;
const alignUp = common.alignUp;

const live = @import("live_intervals.zig");

/// A private home preserves all lanes across calls and freezes a load even if
/// its source is overwritten. neonSlots promotes nonescaping homes on Arm.
pub fn vectorHomes(a: Allocator, source: *const Function) !?Function {
    var count: usize = 0;
    for (source.insts.items(.ty)) |t| count += @intFromBool(t.isVector());
    if (count == 0) return null;
    if (source.insts.len + count >= NONE or source.call_args.items.len + 3 * count >= NONE) return error.UnsupportedOp;
    @import("../ir/opt/validate.zig").validateFunc(a, source, null) catch |err| return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        else => error.UnsupportedOp,
    };
    var out = source.emptyBody();
    errdefer out.deinit(a);
    try out.blocks.appendSlice(a, source.blocks.items);
    try out.block_preds.appendSlice(a, source.block_preds.items);
    try out.phi_incomings.appendSlice(a, source.phi_incomings.items);
    const map = try a.alloc(ValueId, source.insts.len);
    defer a.free(map);
    try out.insts.ensureTotalCapacity(a, source.insts.len + count);
    try out.call_args.ensureTotalCapacity(a, source.call_args.items.len + 3 * count);
    for (source.blocks.items, out.blocks.items) |block, *to| {
        to.inst_start = @intCast(out.insts.len);
        for (block.inst_start..block.inst_end) |id| {
            var x = source.insts.get(id);
            map[id] = @intCast(out.insts.len);
            const start: u32 = @intCast(out.call_args.items.len);
            if (x.ty.isVector()) {
                switch (x.op) {
                    .vector => out.call_args.appendAssumeCapacity(source.callArgsOf(id)[0]),
                    .v128 => out.call_args.appendSliceAssumeCapacity(&.{ x.lhs, x.rhs }),
                    else => return error.UnsupportedOp,
                }
                out.call_args.appendAssumeCapacity(@intCast(id));
                out.insts.appendAssumeCapacity(.{ .op = .stack_alloc, .ty = .ptr, .lhs = 16, .rhs = 16 });
                x = .{ .op = .vector, .ty = .void, .lhs = start, .rhs = @intCast(out.call_args.items.len - start), .aux = x.aux };
            } else if (x.op.operands() == .arguments or x.op.operands() == .indirect) {
                try out.call_args.appendSlice(a, source.callArgsOf(id));
                x.lhs = start;
            }
            out.insts.appendAssumeCapacity(x);
        }
        to.inst_end = @intCast(out.insts.len);
    }
    @import("../ir/opt/remap.zig").values(&out, map);
    return out;
}

/// Callee registers need only fit the full 32-bit save mask.
/// Promote private 16-byte slots only when every address use is a vector
/// operand. Cross-block slots keep a dedicated register across backedges.
/// Block-local slots can reuse a register after their last read.
pub fn neonSlots(scratch: std.mem.Allocator, func: *const Function, counts: []const u32) ![]const u5 {
    return neonSlotsFor(scratch, func, counts, false);
}

/// When `has_calls` is true, only block-local slots whose live range crosses no
/// call, indirect call, syscall, or thread-local lookup may hold q16..q31.
pub fn neonSlotsFor(scratch: std.mem.Allocator, func: *const Function, counts: []const u32, has_calls: bool) ![]const u5 {
    const ops = func.insts.items(.op);
    const aux = func.insts.items(.aux);
    const Slot = struct { uses: u32 = 0, first: u32 = NONE, last: u32 = 0, block: u32 = NONE, global: bool = false, defined: bool = false };
    var slots: []Slot = &.{};
    for (func.blocks.items) |block| {
        var i = block.inst_start;
        while (i < block.inst_end) : (i += 1) {
            if (ops[i] != .vector and ops[i] != .syscall) continue;
            const op = ssa.Neon.decode(aux[i]) orelse return &.{};
            // It works on memory alone.
            if (ssa.VectorOp.decode(aux[i]) == .cas128) continue;
            if (slots.len == 0) {
                slots = try scratch.alloc(Slot, ops.len);
                @memset(slots, .{});
            }
            const args = func.callArgsOf(i);
            for (args, 0..) |v, j| {
                if (ops[v] != .stack_alloc or func.insts.items(.lhs)[v] != 16) continue;
                const output = op.vectorResult() and j + 1 == args.len;
                if (!output and (if (j == 0)
                    op == .splat or op == .vsplat32 or op == .vsplat64 or op == .viota64
                else
                    !op.binary() or op == .vstore128)) continue;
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
        if (has_calls and global) continue;
        for (slots, 0..) |s, v| {
            if (!s.defined or s.global != global or counts[v] != s.uses) continue;
            if (has_calls) {
                var clobbered = false;
                for (ops[s.first .. s.last + 1]) |op| {
                    if (op == .call or op == .call_indirect or op == .syscall or op == .thread_addr) {
                        clobbered = true;
                        break;
                    }
                }
                if (clobbered) continue;
            }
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

const mir = @import("mfunc.zig");
const fp_base = @import("regalloc_check.zig").FP;

const fp_pool = [_]u5{ 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31 };

fn isFpProducer(m: *const mir.MFunc, f: *const Function, id: ValueId) bool {
    const ty = f.insts.items(.ty)[id];
    if (ty != .f32 and ty != .f64) return false;
    if (m.op(id) == .fp) return !m.rows.items(.fp)[id].forward;
    return switch (f.insts.items(.op)[id]) {
        .u64_to_f64, .i64_to_f64, .float_resize, .reinterpret => true,
        else => false,
    };
}

/// Reserve v0/v1 for arithmetic scratch and v16..v31 for promoted vectors
/// (reused for scalar floats when `allow_high` is true: no vectors and no calls).
/// Walk backwards from each last use, committing a bank change only after
/// every read has been seen in this region. Otherwise the GP or spill home
/// remains valid. Calls and NEON/vector operations split regions.
pub fn floatSlots(m: *mir.MFunc, f: *const Function, a: anytype, allow_high: bool, first: u32, end: u32) void {
    const Pending = struct { id: ValueId = NONE, reads: u32 = 0 };
    var active: [fp_pool.len]Pending = @splat(.{});
    const pool_len: usize = if (allow_high) fp_pool.len else 6;
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const types = f.insts.items(.ty);
    var i = end;
    while (i > first) {
        i -= 1;
        const op = ops[i];
        const mop = m.op(i);
        if (mop == .neon or op == .call or op == .call_indirect or op == .syscall or
            op == .memchr or op == .thread_addr or op == .vector or
            (op == .ret and f.ret_type.isPair()))
        {
            active = @splat(.{});
            continue;
        }
        if (mop == .folded) continue;

        var read_ids: [2]ValueId = .{ NONE, NONE };
        var expected_ty: ?ssa.IrType = null;
        var ssa_user: u32 = i;
        var multi_only = false;
        if (mop == .fp) {
            const l = m.rows.items(.lhs)[i];
            const r = m.rows.items(.rhs)[i];
            if (l != .zero) read_ids[0] = l.id();
            if (r != .zero) read_ids[1] = r.id();
            expected_ty = types[i];
        } else if (mop == .cmp_branch or mop == .cmp_select) {
            const c = m.rows.items(.lhs)[i].id();
            switch (ops[c]) {
                .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
                    read_ids = .{ lhss[c], rhss[c] };
                    expected_ty = types[lhss[c]];
                    ssa_user = c;
                },
                else => {},
            }
        } else switch (op) {
            .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
                read_ids = .{ lhss[i], rhss[i] };
                expected_ty = types[lhss[i]];
            },
            .float_resize, .reinterpret => {
                const src = lhss[i];
                if (types[src] == .f32 or types[src] == .f64) {
                    read_ids[0] = src;
                    expected_ty = types[src];
                }
            },
            .f64_to_u64, .f64_to_i64 => {
                read_ids[0] = lhss[i];
                expected_ty = .f64;
            },
            .ret => if (f.ret_type.isFloat() and lhss[i] != NONE) {
                read_ids[0] = lhss[i];
                expected_ty = f.ret_type;
                multi_only = true;
            },
            else => {},
        }

        for (read_ids) |id| {
            if (id == NONE or id < first or id >= i) continue;
            if (!isFpProducer(m, f, id)) continue;
            if (expected_ty) |ty| if (types[id] != ty) continue;
            if (multi_only and a.use_count[id] <= 1) continue;
            var free: ?*Pending = null;
            for (active[0..pool_len]) |*r| {
                if (r.id == id) {
                    r.reads += 1;
                    break;
                }
                if (free == null and r.id == NONE) free = r;
            } else if (a.iv_end[id] == ssa_user) {
                if (free) |r| r.* = .{ .id = id, .reads = 1 };
            }
        }
        // Retire after the reads so the destination is distinct from both sources.
        for (active[0..pool_len], 0..) |*r, k| {
            if (r.id != i) continue;
            if (r.reads == a.use_count[i]) a.locs[i] = .{ .tag = .reg, .val = fp_base + @as(u32, fp_pool[k]) };
            r.* = .{};
            break;
        }
    }
}

/// Caller registers and argument registers fit the IPRA low-half mask.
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

        /// The phis of a block get their values at once, on the edge into it, but each interval starts at its own phi. That of
        /// one that nothing reads ends there too, so the next phi could get its register and lose its value to it. It gets none.
        fn unread(op: ssa.Op, count: u32) bool {
            return op == .phi and count == 0;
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
        pub const Clobbers = struct {
            callee_clobbers: ?[]const u32 = null,
        };

        pub fn allocate(scratch: Allocator, func: *const Function, mode: CodegenMode, callee_clobbers: ?[]const u32) CodegenError!Allocation {
            if (mode == .native) {
                if (try tryForward(scratch, func, callee_clobbers)) |result| return result;
            }
            return referenceAllocate(scratch, func, mode, callee_clobbers);
        }

        // Bit positions encode allocation preference, independent of ISA numbering.
        const native_order = Config.NATIVE_CALLER_REGS ++ Config.CALLEE_REGS_NATIVE;
        const preference = blk: {
            var bits: [Config.MAX_REGS]u32 = @splat(0);
            for (native_order, 0..) |r, i| bits[r] = 1 << i;
            break :blk bits;
        };

        /// The register in which the machine gives a value or wants it: parameters and results arrive in one of the
        /// calling convention, arguments and returned values leave in one. A value that lives there needs no move.
        /// These are wishes, so nothing depends on them and a float or a wide argument has none.
        const Wishes = struct {
            of: []u8,

            const nothing = 0xff;
            /// x0, and rax.
            const result = 0;

            fn init(scratch: Allocator, func: *const Function) !Wishes {
                const w: Wishes = .{ .of = try scratch.alloc(u8, func.insts.len) };
                @memset(w.of, nothing);
                const tys = func.insts.items(.ty);
                for (func.insts.items(.op), 0..) |op, i| switch (op) {
                    .thread_addr => w.of[i] = result,
                    .ret => w.set(func.insts.items(.lhs)[i], tys, result),
                    .call, .call_indirect => {
                        for (func.callArgsOf(i)[@intFromBool(tys[i].isPair())..], 0..) |arg, k| {
                            if (k == arg_regs.len or !whole(tys[arg])) break;
                            w.set(arg, tys, arg_regs[k]);
                        }
                        if (whole(tys[i])) w.of[i] = result;
                    },
                    else => {},
                };
                // Last, since a parameter that is an argument as well may already be where it has to go.
                var next: usize = 0;
                for (func.insts.items(.op), 0..) |op, i| {
                    if (op != .param or func.insts.items(.aux)[i] != next) continue;
                    if (next == arg_regs.len or !whole(tys[i])) break;
                    w.of[i] = arg_regs[next];
                    next += 1;
                }
                return w;
            }

            fn whole(ty: ssa.IrType) bool {
                return ty.isIntOrPtr();
            }

            fn set(w: Wishes, v: ValueId, tys: []const ssa.IrType, r: u8) void {
                if (v < w.of.len and whole(tys[v])) w.of[v] = r;
            }

            /// The bit in `native_order`, or 0.
            fn bit(w: Wishes, v: usize) u32 {
                return if (w.of[v] == nothing) 0 else preference[w.of[v]];
            }
        };

        fn callMask(func: *const Function, pos: usize, argc: usize, callee_clobbers: ?[]const u32) u16 {
            if (func.insts.items(.op)[pos] == .thread_addr) return Config.THREAD_LOST orelse 0;
            const masks = callee_clobbers orelse return 0xffff;
            const target = func.insts.items(.aux)[pos];
            // A mask says what survives a return, not what survives unwinding.
            if (func.insts.items(.op)[pos] != .call or target >= masks.len or func.unwinds(pos)) return 0xffff;
            // A callee that never returns may not write its result register, but the caller still reads it.
            const ty = func.insts.items(.ty)[pos];
            const result: u16 = if (ty == .void or ty.isFloat()) 0 else if (ty.isPair()) 3 else 1;
            return @as(u16, @truncate(masks[target])) | argument_masks[@min(arg_regs.len, argc)] | result;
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
        pub fn tryForward(scratch: Allocator, func: *const Function, callee_clobbers: ?[]const u32) !?Allocation {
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

                if (op == .argument_area or op == .thread_addr or live.slowClobber(op)) return null;
                switch (op.operands()) {
                    .none => if (op == .stack_alloc) {
                        locs[i] = try stackObject(&local_bytes, lhs[i], rhs[i]);
                    } else if (op == .phi) {
                        for (func.phiArgsOf(i)) |inc| {
                            const end = func.blocks.items[inc.block].inst_end - 1;
                            if (end >= i or inc.value >= end or !uses.record(inc.value, end)) return null;
                            uses.users[inc.value] = i;
                        }
                    } else if (op == .param) {
                        if (i != last_param + 1) return null;
                        last_param = i;
                    },

                    .lhs => if (!uses.record(lhs[i], i)) return null,
                    .pair => if (!uses.record(lhs[i], i) or !uses.record(rhs[i], i)) return null,
                    .triple => if (!uses.record(lhs[i], i) or !uses.record(rhs[i], i) or !uses.record(aux[i], i)) return null,
                    .arguments, .indirect => {
                        const args = func.callArgsOf(i);
                        if (count == calls.len or args.len > arg_regs.len) return null;
                        if (op == .call_indirect and !uses.record(aux[i], i)) return null;
                        for (args) |arg| if (!uses.record(arg, i)) return null;
                        const mask = callMask(func, i, args.len, callee_clobbers);
                        var killed: u32 = 0;
                        inline for (Config.NATIVE_CALLER_REGS) |r| {
                            if (mask & (@as(u16, 1) << @intCast(r)) != 0) killed |= preference[r];
                        }
                        calls[count] = .{ .pos = i, .killed = killed };
                        count += 1;
                    },
                }
            }

            const wishes = try Wishes.init(scratch, func);
            var free: u32 = (1 << native_order.len) - 1;
            var saved: u32 = 0;
            var cursor: usize = 0;

            for (ops, 0..) |op, i| {
                if (cursor < count and calls[cursor].pos == i) cursor += 1;
                if (op == .stack_alloc) continue;
                if (Config.REMAT_CONSTANTS and op == .const_u64) {
                    locs[i] = .{ .tag = .remat, .val = @intCast(i) };
                } else if (unread(op, uses.counts[i])) {
                    locs[i] = .{};
                } else if (op.producesValue()) {
                    var allowed: u32 = std.math.maxInt(u32);
                    for (calls[cursor..count]) |call| {
                        if (call.pos >= uses.ends[i]) break;
                        allowed &= ~call.killed;
                    }
                    const available = free & allowed;
                    var best: u32 = 0;
                    if (op == .copy and lhs[i] < i and uses.ends[lhs[i]] == i and locs[lhs[i]].tag == .reg) {
                        best = allowed & preference[locs[lhs[i]].val];
                    } else if (available == 0) return null;
                    // All loop depths are zero, so prefer the first free incoming.
                    if (op == .phi) for (func.phiArgsOf(i)) |inc| {
                        const loc = locs[inc.value];
                        if (loc.tag != .reg) continue;
                        best = available & preference[loc.val];
                        if (best != 0) break;
                    };
                    if (best == 0) {
                        const wish = allowed & wishes.bit(i);
                        if (free & wish != 0 or (readsFirst(op) and expire[i] & wish != 0)) best = wish;
                    }
                    if (best == 0) best = available;
                    if (best == 0) return null;
                    // It reads before it writes. Transfer ownership of the
                    // dying register, cancelling the old pending expiration.
                    if (free & best == 0) {
                        free |= best;
                        expire[i] &= ~best;
                    }
                    const chosen_bit = best & (0 -% best);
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

        fn computeHoistConsts(scratch: Allocator, func: *const Function, loop_depth: []const u32, use_count: []const u32, use_weight: []const u32) ![]const u32 {
            var has_loop = false;
            for (loop_depth) |d| {
                if (d > 0) {
                    has_loop = true;
                    break;
                }
            }
            if (!has_loop) return &.{};
            const ops = func.insts.items(.op);
            const lhss = func.insts.items(.lhs);
            const rhss = func.insts.items(.rhs);
            const auxs = func.insts.items(.aux);
            const n_insts = ops.len;

            const non_imm = try scratch.alloc(u32, n_insts);
            @memset(non_imm, 0);
            const def_cost = try scratch.alloc(u32, n_insts);
            @memset(def_cost, 0);

            for (func.blocks.items, 0..) |blk, b_idx| {
                const depth = loop_depth[b_idx];
                const cost = live.useCost(depth);
                var u: u32 = blk.inst_start;
                while (u < blk.inst_end) : (u += 1) {
                    const op = ops[u];
                    if (op == .const_u64) def_cost[u] = cost;
                    if (op == .phi) {
                        for (func.phiArgsOf(u)) |inc| {
                            if (inc.value < n_insts and ops[inc.value] == .const_u64 and loop_depth[inc.block] > 0) {
                                non_imm[inc.value] +|= live.useCost(loop_depth[inc.block]);
                            }
                        }
                        continue;
                    }
                    if (depth == 0) continue;
                    switch (op.operands()) {
                        .none => {},
                        .lhs => {
                            const v = lhss[u];
                            if (v < n_insts and ops[v] == .const_u64 and !Config.canFoldConst(func, v, u, false))
                                non_imm[v] +|= cost;
                        },
                        .pair => {
                            const l = lhss[u];
                            if (l < n_insts and ops[l] == .const_u64 and !Config.canFoldConst(func, l, u, false))
                                non_imm[l] +|= cost;
                            const r = rhss[u];
                            if (r < n_insts and ops[r] == .const_u64 and !Config.canFoldConst(func, r, u, true))
                                non_imm[r] +|= cost;
                        },
                        .triple => {
                            for ([_]ValueId{ lhss[u], rhss[u], auxs[u] }, 0..) |v, k| {
                                if (v < n_insts and ops[v] == .const_u64 and !Config.canFoldConst(func, v, u, k != 0))
                                    non_imm[v] +|= cost;
                            }
                        },
                        .arguments, .indirect => {
                            if (op == .call_indirect) {
                                const t = auxs[u];
                                if (t < n_insts and ops[t] == .const_u64) non_imm[t] +|= cost;
                            }
                            for (func.callArgsOf(u)) |arg| {
                                if (arg < n_insts and ops[arg] == .const_u64) non_imm[arg] +|= cost;
                            }
                        },
                    }
                }
            }

            const hoist = try scratch.alloc(u32, n_insts);
            @memset(hoist, 0);
            for (ops, 0..) |op, idx| {
                if (op != .const_u64) continue;
                if (use_count[idx] == 0 or use_weight[idx] < 10 or non_imm[idx] < 10) continue;
                const val = func.constValueAt(@intCast(idx));
                if (val == 0) continue;
                // Keep a constant defined in the same loop as remat if it has only one non-foldable use there.
                if (non_imm[idx] == def_cost[idx]) continue;
                hoist[idx] = non_imm[idx] *| Config.constMaterializeCost(val);
            }
            return hoist;
        }

        fn canReuseDeadOperand(op: Op) bool {
            return switch (op) {
                .add, .sub, .mul, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .copy => true,
                else => false,
            };
        }

        /// Whether the result may go where an operand dies. A call has moved its arguments away before it makes its result.
        fn readsFirst(op: Op) bool {
            return op == .call or op == .call_indirect or canReuseDeadOperand(op);
        }

        fn instUsesValue(func: *const Function, idx: u32, v: ValueId) bool {
            const op = func.insts.items(.op)[idx];
            return switch (op.operands()) {
                .none => false,
                .lhs => func.insts.items(.lhs)[idx] == v,
                .pair => func.insts.items(.lhs)[idx] == v or func.insts.items(.rhs)[idx] == v,
                .triple => func.insts.items(.lhs)[idx] == v or func.insts.items(.rhs)[idx] == v or func.insts.items(.aux)[idx] == v,
                .arguments, .indirect => blk: {
                    if (op == .call_indirect and func.insts.items(.aux)[idx] == v) break :blk true;
                    for (func.callArgsOf(idx)) |arg| if (arg == v) break :blk true;
                    break :blk false;
                },
            };
        }

        fn coalesceSingleBlockBackedge(
            func: *const Function,
            locs: []const Loc,
            active_vreg: []const ValueId,
            eligible: []const u5,
            callee_pool: []const u5,
            i: u32,
            phi: ValueId,
        ) ?u5 {
            const ops = func.insts.items(.op);
            if (phi >= ops.len or ops[phi] != .phi) return null;
            const loc = locs[phi];
            if (loc.tag != .reg) return null;
            const r: u5 = @intCast(loc.val);
            if (active_vreg[r] != phi) return null;
            if (std.mem.findScalar(u5, eligible, r) == null and std.mem.findScalar(u5, callee_pool, r) == null) return null;
            const header = func.insts.items(.aux)[phi];
            // Find the single-block loop body B containing i that jumps directly back to header.
            var body: u32 = NONE;
            for (func.phiArgsOf(phi)) |inc| {
                if (inc.value != i or inc.block == header) continue;
                const blk = func.blocks.items[inc.block];
                if (blk.inst_start <= i and i < blk.inst_end) {
                    body = inc.block;
                    break;
                }
            }
            if (body == NONE) return null;
            const preds = func.predsOf(body);
            if (preds.len != 1 or preds[0] != header) return null;
            const term = func.terminator(body);
            if (term.op != .jump or term.aux != header) return null;
            if (instUsesValue(func, i, phi) and !canReuseDeadOperand(ops[i])) return null;
            // Ensure phi is never read again in body after i, nor by any other header phi on body->header.
            const b_end = func.blocks.items[body].inst_end;
            var k: u32 = i + 1;
            while (k < b_end) : (k += 1) {
                if (instUsesValue(func, k, phi)) return null;
            }
            const hblk = func.blocks.items[header];
            var q: u32 = hblk.inst_start + 1;
            while (q < hblk.inst_end and ops[q] == .phi) : (q += 1) {
                if (q == phi) continue;
                for (func.phiArgsOf(q)) |inc| {
                    if (inc.block == body and inc.value == phi) return null;
                }
            }
            return r;
        }

        pub fn referenceAllocate(scratch: Allocator, func: *const Function, mode: CodegenMode, callee_clobbers: ?[]const u32) CodegenError!Allocation {
            const n_insts = func.insts.len;
            const ops = func.insts.items(.op);
            const lhss = func.insts.items(.lhs);
            const rhss = func.insts.items(.rhs);

            const intervals = try live.analyze(scratch, func, mode == .native, callee_clobbers, callMask);
            const iv_start = intervals.iv_start;
            const iv_end = intervals.iv_end;
            const killed = intervals.killed;
            const use_count = intervals.use_count;
            const use_weight = intervals.use_weight;
            const single_user = intervals.single_user;
            const loop_depth = intervals.loop_depth;
            const hints = intervals.hints;
            const alloc_order = intervals.alloc_order;
            const locs = try scratch.alloc(Loc, n_insts);
            @memset(locs, .{});

            // Guard exits bypass the normal epilogue and cannot use callee saves.
            const guarded = Config.guardedFrame(mode);
            const callee_pool: []const u5 = if (guarded) &.{} else if (mode.isSfi()) Config.CALLEE_REGS_SFI else Config.CALLEE_REGS_NATIVE;

            if (func.param_count > max_params or (mode.isSfi() and func.param_count > arg_regs.len)) return error.TooManyCallArgs;
            var outgoing_bytes: u32 = 0;
            var has_calls = false;
            var has_area = false;
            for (0..n_insts) |i| {
                if (ops[i] == .argument_area) {
                    if (mode.isSfi() or func.insts.items(.aux)[i] > 1) return error.UnsupportedOp;
                    if (lhss[i] > std.math.maxInt(u24)) return error.FrameTooLarge;
                    has_area = true;
                    if (func.insts.items(.aux)[i] == @backingInt(ssa.Area.outgoing)) outgoing_bytes = @max(outgoing_bytes, alignUp(lhss[i], 16));
                }
                // The link register, and the vectors from 16 up, are as lost as in a call.
                if (ops[i] == .thread_addr and Config.THREAD_LOST != null) has_calls = true;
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

            const wishes: ?Wishes = if (mode == .native) try .init(scratch, func) else null;
            var active_vreg: [Config.MAX_REGS]ValueId = @splat(NONE);
            var pinned_coalesced: u32 = 0;
            const hoist_cost: []const u32 = if (comptime Config.REMAT_CONSTANTS)
                (if (mode == .native) try computeHoistConsts(scratch, func, loop_depth, use_count, use_weight) else &.{})
            else
                &.{};

            // Parameters are simultaneously live at entry. Apply the same
            // pressure policy even when parameters alone exhaust the pool.
            for ([_]bool{ true, false }) |params| {
                const order = if (params) null else alloc_order;
                for (0..(if (order) |ord| ord.len else n_insts)) |ord_idx| {
                    const i: u32 = if (order) |ord| ord[ord_idx] else @intCast(ord_idx);
                    if ((ops[i] == .param) != params or iv_start[i] == NONE or unread(ops[i], use_count[i])) continue;
                    const is_remat_const = Config.REMAT_CONSTANTS and mode == .native and ops[i] == .const_u64;
                    if (is_remat_const and (hoist_cost.len == 0 or hoist_cost[i] == 0)) {
                        locs[i] = .{ .tag = .remat, .val = i };
                        continue;
                    }
                    if (!ops[i].producesValue() or ops[i] == .argument_area or ops[i] == .stack_alloc) continue;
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
                    var coalesced_backedge = false;
                    if (mode == .native) {
                        // Only reuse a partner whose interval has ended. Check both
                        // directions since scan order can differ from definition order.
                        const hint = hints[i];
                        if (hint.phi != NONE) {
                            const reuse_at: u32 = if (cur_start == i and iv_end[hint.phi] == i and canReuseDeadOperand(ops[i])) i + 1 else cur_start;
                            chosen = freePartner(locs[hint.phi], reuse_at, &reg_free_at, eligible, callee_pool);
                            if (chosen == null and cur_start == i) {
                                if (coalesceSingleBlockBackedge(func, locs, &active_vreg, eligible, callee_pool, i, hint.phi)) |r| {
                                    chosen = r;
                                    coalesced_backedge = true;
                                }
                            }
                        }
                        if (ops[i] == .copy and lhss[i] < n_insts and cur_start == i and iv_end[lhss[i]] == i) {
                            chosen = freePartner(locs[lhss[i]], i + 1, &reg_free_at, eligible, callee_pool) orelse chosen;
                        }
                        if (ops[i] == .phi) {
                            // Several mutually exclusive arms can end in the
                            // same register. Count every move saved there.
                            var scores: [Config.MAX_REGS]u32 = @splat(0);
                            if (chosen) |r| scores[r] = live.useCost(hint.depth);
                            for (func.phiArgsOf(i)) |inc| {
                                if (inc.value >= n_insts) continue;
                                const r = freePartner(locs[inc.value], cur_start, &reg_free_at, eligible, callee_pool) orelse continue;
                                scores[r] +|= live.useCost(loop_depth[inc.block]);
                                if (chosen == null or scores[r] > scores[chosen.?]) chosen = r;
                            }
                        }
                    }
                    if (chosen == null) if (wishes) |w| {
                        const start = if (cur_start == i and readsFirst(ops[i])) i + 1 else cur_start;
                        if (w.bit(i) != 0) chosen = freePartner(.{ .tag = .reg, .val = w.of[i] }, start, &reg_free_at, eligible, &.{});
                    };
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
                        if (is_remat_const) {
                            var victim = i;
                            var victim_cost = hoist_cost[i];
                            for ([_][]const u5{ eligible, callee_pool }) |pool| {
                                for (pool) |r| {
                                    if (pinned_coalesced & (@as(u32, 1) << r) != 0) continue;
                                    const v = active_vreg[r];
                                    std.debug.assert(v != NONE);
                                    // Prefer evicting cheaper constants, or cold non-loop values
                                    // whose spill outside the loop is cheaper than rematerializing
                                    // a multi-word constant every iteration.
                                    const v_cost: u32 = if (ops[v] == .const_u64)
                                        hoist_cost[v]
                                    else if (use_weight[v] < 10)
                                        4 *| use_weight[v]
                                    else
                                        continue;
                                    if (v_cost < victim_cost or
                                        (v_cost == victim_cost and iv_end[v] > iv_end[victim]))
                                    {
                                        victim = v;
                                        victim_cost = v_cost;
                                        chosen = r;
                                    }
                                }
                            }
                            if (chosen != null) locs[victim] = if (ops[victim] == .const_u64) .{ .tag = .remat, .val = victim } else .{ .tag = .spill, .val = 0 };
                        } else {
                            // Prefer evicting a rematerializable constant over spilling a loop
                            // value, ordered by materialization-weighted loop cost. Cold values
                            // (use_weight < 10) still yield to expensive loop constants.
                            if (Config.REMAT_CONSTANTS) {
                                var victim: ValueId = NONE;
                                for ([_][]const u5{ eligible, callee_pool }) |pool| {
                                    for (pool) |r| {
                                        if (pinned_coalesced & (@as(u32, 1) << r) != 0) continue;
                                        const v = active_vreg[r];
                                        std.debug.assert(v != NONE);
                                        if (ops[v] != .const_u64) continue;
                                        if (victim == NONE or hoist_cost[v] < hoist_cost[victim] or
                                            (hoist_cost[v] == hoist_cost[victim] and iv_end[v] > iv_end[victim]))
                                        {
                                            victim = v;
                                            chosen = r;
                                        }
                                    }
                                }
                                if (chosen != null and use_weight[i] < 10 and hoist_cost[victim] > 4 *| use_weight[i]) {
                                    chosen = null;
                                }
                                if (chosen != null) locs[victim] = .{ .tag = .remat, .val = victim };
                            }
                            if (chosen == null) {
                                var victim = i;
                                for ([_][]const u5{ eligible, callee_pool }) |pool| {
                                    for (pool) |r| {
                                        if (pinned_coalesced & (@as(u32, 1) << r) != 0) continue;
                                        const v = active_vreg[r];
                                        std.debug.assert(v != NONE);
                                        if (Config.REMAT_CONSTANTS and ops[v] == .const_u64) continue;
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
                        }
                    }
                    if (chosen) |r| {
                        if (coalesced_backedge) {
                            pinned_coalesced |= @as(u32, 1) << r;
                            reg_free_at[r] = @max(reg_free_at[r], iv_end[i] + 1);
                        } else {
                            pinned_coalesced &= ~(@as(u32, 1) << r);
                            active_vreg[r] = i;
                            reg_free_at[r] = iv_end[i] + 1;
                        }
                        locs[i] = .{ .tag = .reg, .val = r };
                    } else if (is_remat_const) {
                        locs[i] = .{ .tag = .remat, .val = i };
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

            const result = try finish(mode, callee_pool, used_callee_mask, has_calls, outgoing_bytes, local_bytes, spill_count, locs, use_count, single_user, iv_end);
            if (has_area) for (ops, 0..) |op, i| {
                if (op != .argument_area) continue;
                const incoming = func.insts.items(.aux)[i] == @backingInt(ssa.Area.incoming);
                locs[i] = .{ .tag = .stack_obj, .val = if (incoming) result.frame_size else 0 };
            };
            return result;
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
    try live.loopDepths(a, &func, &work, &depth);
    try std.testing.expectEqualSlices(u32, &.{ 0, 1, 2, 1, 0 }, &depth);
    for ([_]u32{ 1, 10, 100, 1000, 10000, 10000 }, 0..) |expected, d|
        try std.testing.expectEqual(expected, live.useCost(@intCast(d)));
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

test "regalloc leaves a value where the calling convention has it or wants it" {
    const arm = @import("aarch64/regalloc.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "wishes", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const second = try b.load64(x, 8);
    const first = try b.sub(y, x);
    const answer = try b.call(0, .u64, &.{ first, second });
    try b.ret(try b.add(answer, answer));
    const func = try b.finish();
    const scan = try arm.referenceAllocate(a, &func, .native, &.{});
    const fast = (try arm.tryForward(a, &func, &.{})).?;
    try std.testing.expectEqualDeep(scan.locs, fast.locs);
    const ops = func.insts.items(.op);
    const at = struct {
        fn at(locs: anytype, list: []const Op, op: Op) u32 {
            return locs[std.mem.findScalar(Op, list, op).?].val;
        }
    }.at;
    const param = std.mem.findScalar(Op, ops, .param).?;
    try std.testing.expectEqual(0, scan.locs[param].val);
    try std.testing.expectEqual(1, scan.locs[param + 1].val);
    // `y` still is where the second argument goes, and `x` dies in the subtraction.
    try std.testing.expect(at(scan.locs, ops, .load64) > 1);
    for ([_]Op{ .sub, .call, .add }) |op| try std.testing.expectEqual(0, at(scan.locs, ops, op));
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

test "regalloc FP bank keeps simultaneous values distinct and leaves excess homes intact" {
    const t = std.testing;
    const arm = @import("aarch64/regalloc.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]bool{ false, true }) |allow_high| {
        const limit: usize = if (allow_high) fp_pool.len else 6;
        const count = limit + 2;
        for ([_]ssa.IrType{ .f32, .f64 }) |ty| {
            var b = try ssa.SsaBuilder.init(a, "pressure", &.{ ty, ty }, ty);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const y = try b.param(1);
            var products: [fp_pool.len + 2]ValueId = undefined;
            for (products[0..count]) |*p| p.* = try b.fmul(x, y);
            var last: ValueId = NONE;
            for (products[0..count]) |p| last = try b.fneg(p);
            try b.ret(last);
            const f = try b.finish();
            var m = try mir.MFunc.init(a, f.blocks.items);
            defer m.deinit(a);
            @import("aarch64/selection.zig").prepare(&m, &f);
            const alloc = try arm.allocate(a, &f, .native, null);
            const before = try a.dupe(Loc, alloc.locs);
            const blk = f.blocks.items[0];
            floatSlots(&m, &f, alloc, allow_high, blk.inst_start + 1, blk.inst_end);
            var seen: u32 = 0;
            for (f.insts.items(.op), alloc.locs, before) |op, loc, original| {
                if (op != .fmul or loc.tag != .reg or loc.val < fp_base) {
                    try t.expectEqualDeep(original, loc);
                    continue;
                }
                const bit = @as(u32, 1) << @intCast(loc.val - fp_base);
                try t.expect(seen & bit == 0);
                seen |= bit;
            }
            const expected_mask: u32 = if (allow_high) 0xffff_00fc else 0xfc;
            try t.expectEqual(expected_mask, seen);
        }
    }
}

test "regalloc FP bank requires every read before a call or other barrier" {
    const t = std.testing;
    const arm = @import("aarch64/regalloc.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "escape", &.{ .f64, .f64, .ptr }, .f64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const out = try b.param(2);
    const across = try b.fmul(x, y);
    _ = try b.call(0, .void, &.{});
    const private = try b.fadd(across, y);
    const shared = try b.fsub(private, private);
    _ = try b.reinterpret(shared, .u64);
    const stored = try b.fdiv(shared, x);
    try b.store64(out, stored, 0);
    try b.ret(try b.fneg(stored));
    const f = try b.finish();
    var m = try mir.MFunc.init(a, f.blocks.items);
    defer m.deinit(a);
    @import("aarch64/selection.zig").prepare(&m, &f);
    const alloc = try arm.allocate(a, &f, .native, null);
    const before = try a.dupe(Loc, alloc.locs);
    const blk = f.blocks.items[0];
    floatSlots(&m, &f, alloc, false, blk.inst_start + 1, blk.inst_end);
    for (f.insts.items(.op), alloc.locs, before) |op, loc, original| {
        if (op == .fadd or op == .fsub) {
            try t.expect(loc.tag == .reg and loc.val >= fp_base + 2 and loc.val <= fp_base + 7);
        } else try t.expectEqualDeep(original, loc);
    }
}
