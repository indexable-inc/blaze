const ssa = @import("../ssa.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const l1 = @import("../../l1_frontier.zig");
const Inst = ssa.Inst;
const Module = ssa.Module;
const PhiIncoming = ssa.PhiIncoming;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;

/// Inlines small straight-line leaf functions (no calls/syscalls/memchr, <= `max_insts`)
/// directly at call sites across the module, returning the number of inlined call sites.
pub fn inlineSmallFunctions(allocator: Allocator, module: *Module, max_insts: usize) !u32 {
    return inlineSmallFunctionsTracked(allocator, module, max_insts, null);
}

const CalleeMapEntry = struct {
    kind: enum(u8) { none, local, caller } = .none,
    val: ValueId = NONE,
};

pub fn inlineSmallFunctionsTracked(allocator: Allocator, module: *Module, max_insts: usize, modified: ?[]bool) !u32 {
    if (modified) |mask| @memset(mask, false);
    const n_fns = module.functions.items.len;
    if (n_fns == 0) return 0;

    var scratch_arena = std.heap.ArenaAllocator.init(allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    // Classify eligible straight-line pure/leaf callees (`bb0 -> jump* -> ret`, no branches/loops/calls).
    var eligible = try l1.DenseBitset.init(scratch, n_fns);
    defer eligible.deinit(scratch);
    for (module.functions.items, 0..) |*f, fi| {
        var ok = f.blocks.items.len >= 1 and f.blocks.items.len <= 64 and f.insts.len <= max_insts and f.insts.len >= 2;
        if (ok) {
            const ops = f.insts.items(.op);
            const lhs = f.insts.items(.lhs);
            const aux = f.insts.items(.aux);
            var visited: u64 = 0;
            var cur: BlockId = 0;
            var steps: usize = 0;
            var reached_ret = false;
            while (steps < f.blocks.items.len) : (steps += 1) {
                const bit: u64 = @as(u64, 1) << @intCast(cur);
                if ((visited & bit) != 0) {
                    ok = false;
                    break;
                }
                visited |= bit;
                const binfo = f.blocks.items[cur];
                if (binfo.inst_end <= binfo.inst_start) {
                    ok = false;
                    break;
                }
                var ci = binfo.inst_start + 1;
                while (ci + 1 < binfo.inst_end) : (ci += 1) {
                    const op = ops[ci];
                    if (op == .call or op == .call_indirect or op == .syscall or op == .memchr or op == .phi or op == .jump or op == .branch or op == .ret) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) break;
                const term_idx = binfo.inst_end - 1;
                switch (ops[term_idx]) {
                    .jump => {
                        const tgt = aux[term_idx];
                        if (tgt >= f.blocks.items.len) {
                            ok = false;
                            break;
                        }
                        cur = tgt;
                    },
                    .ret => {
                        var base = lhs[term_idx];
                        while (base != NONE and (ops[base] == .gep or ops[base] == .copy)) {
                            if (lhs[base] >= base) {
                                ok = false;
                                break;
                            }
                            base = lhs[base];
                        }
                        if (base != NONE and ops[base] == .stack_alloc) ok = false;
                        reached_ret = true;
                        break;
                    },
                    else => {
                        ok = false;
                        break;
                    },
                }
            }
            if (!reached_ret) ok = false;
        }
        if (ok) eligible.set(fi);
    }

    var inlined_count: u32 = 0;

    for (module.functions.items, 0..) |*caller, caller_idx| {
        const ahead = caller_idx + l1.PREFETCH_DISTANCE;
        if (ahead < n_fns) l1.FrontierPrefetch.prefetchFunction(&module.functions.items[ahead]);
        if (caller.insts.len > 8192) continue;
        const c_ops = caller.insts.items(.op);
        const c_auxs = caller.insts.items(.aux);
        var added: usize = 0;
        var has_inlineable = false;
        for (0..caller.insts.len) |i| {
            if (c_ops[i] == .call and c_auxs[i] != caller_idx and c_auxs[i] < n_fns and eligible.get(c_auxs[i])) {
                has_inlineable = true;
                added += module.functions.items[c_auxs[i]].insts.len - 2;
                if (added > 4096) break;
            }
        }
        if (!has_inlineable or added > 4096) continue;

        const orig_n = caller.insts.len;
        const remap = try scratch.alloc(ValueId, orig_n);
        @memset(remap, NONE);

        var new_insts: std.MultiArrayList(Inst) = .{};
        errdefer new_insts.deinit(allocator);
        try new_insts.ensureTotalCapacity(allocator, orig_n + added);

        var new_phis: std.ArrayListUnmanaged(PhiIncoming) = .empty;
        errdefer new_phis.deinit(allocator);
        var new_call_args: std.ArrayListUnmanaged(ValueId) = .empty;
        errdefer new_call_args.deinit(allocator);

        const ParamFixup = struct {
            new_inst: u32,
            field: enum { lhs, rhs, aux },
            old_caller_val: ValueId,
        };
        var param_fixups: std.ArrayListUnmanaged(ParamFixup) = .empty;
        const RetParamFixup = struct {
            old_call_id: u32,
            old_caller_val: ValueId,
        };
        var ret_param_fixups: std.ArrayListUnmanaged(RetParamFixup) = .empty;

        const c_lhss = caller.insts.items(.lhs);
        const c_rhss = caller.insts.items(.rhs);

        // Pass 1: Clone caller blocks, splicing eligible callees inline at call sites.
        for (caller.blocks.items) |*blk| {
            const old_start = blk.inst_start;
            const old_end = blk.inst_end;
            const new_start: u32 = @intCast(new_insts.len);

            var i: u32 = old_start;
            while (i < old_end) : (i += 1) {
                const inst = caller.insts.get(i);
                if (inst.op == .call and inst.aux != caller_idx and inst.aux < n_fns and eligible.get(inst.aux)) {
                    const callee = &module.functions.items[inst.aux];
                    const call_args = caller.callArgsOf(i);
                    const callee_map = try scratch.alloc(CalleeMapEntry, callee.insts.len);
                    @memset(callee_map, .{});

                    var ret_val: CalleeMapEntry = .{};
                    var cur_cblk: BlockId = 0;
                    while (true) {
                        const cb = callee.blocks.items[cur_cblk];
                        var next_cblk: ?BlockId = null;
                        for (cb.inst_start..cb.inst_end) |ci| {
                            const cinst = callee.insts.get(ci);
                            switch (cinst.op) {
                                .block, .nop => {},
                                .jump => next_cblk = cinst.aux,
                                .param => {
                                    // Defer caller-value lookup to Pass 2 so non-topological block order is 100% sound.
                                    callee_map[ci] = .{ .kind = .caller, .val = call_args[cinst.aux] };
                                },
                                .ret => {
                                    if (cinst.lhs != NONE) ret_val = callee_map[cinst.lhs];
                                },
                                else => {
                                    var cloned = cinst;
                                    const nid: ValueId = @intCast(new_insts.len);
                                    try remapSingleInstOperandsWithFixups(scratch, &cloned, callee_map, nid, &param_fixups);
                                    callee_map[ci] = .{ .kind = .local, .val = nid };
                                    try new_insts.append(allocator, cloned);
                                },
                            }
                        }
                        if (next_cblk) |nb| {
                            cur_cblk = nb;
                        } else break;
                    }
                    if (ret_val.kind == .caller) {
                        try ret_param_fixups.append(scratch, .{ .old_call_id = i, .old_caller_val = ret_val.val });
                        remap[i] = NONE;
                    } else {
                        remap[i] = ret_val.val;
                    }
                    if (modified) |mask| mask[caller_idx] = true;
                    inlined_count += 1;
                } else {
                    const nid: ValueId = @intCast(new_insts.len);
                    remap[i] = nid;
                    try new_insts.append(allocator, inst);
                }
            }

            blk.inst_start = new_start;
            blk.inst_end = @intCast(new_insts.len);
        }

        // Resolve chained identity-passthrough inlined return values (`fn id(x) { return x; }`)
        // to a fixpoint so arbitrary non-topological block orders resolve cleanly.
        var rp_iter: usize = 0;
        while (rp_iter < ret_param_fixups.items.len) : (rp_iter += 1) {
            var changed = false;
            for (ret_param_fixups.items) |rf| {
                if (remap[rf.old_call_id] == NONE) {
                    const target = remap[rf.old_caller_val];
                    if (target != NONE) {
                        remap[rf.old_call_id] = target;
                        changed = true;
                    }
                }
            }
            if (!changed) break;
        }

        // Patch deferred callee-param operand references now that `remap` is complete for all blocks.
        {
            const n_lhss_fix = new_insts.items(.lhs);
            const n_rhss_fix = new_insts.items(.rhs);
            const n_auxs_fix = new_insts.items(.aux);
            for (param_fixups.items) |pf| {
                const resolved = remap[pf.old_caller_val];
                switch (pf.field) {
                    .lhs => n_lhss_fix[pf.new_inst] = resolved,
                    .rhs => n_rhss_fix[pf.new_inst] = resolved,
                    .aux => n_auxs_fix[pf.new_inst] = resolved,
                }
            }
        }

        // Pass 2: Remap caller's non-inlined instruction operands (only entries originally from caller).
        // Identify caller instructions via `remap` values; actually any caller instruction sits at `remap[old_i]`
        // (and wasn't replaced by an inlined ret_val). Remap using old indices directly!
        const n_ops = new_insts.items(.op);
        const n_lhss = new_insts.items(.lhs);
        const n_rhss = new_insts.items(.rhs);
        const n_auxs = new_insts.items(.aux);

        for (0..orig_n) |old_i| {
            const old_op = c_ops[old_i];
            if (old_op == .call and c_auxs[old_i] != caller_idx and c_auxs[old_i] < n_fns and eligible.get(c_auxs[old_i])) {
                continue; // Already spliced and remapped!
            }
            const ni = remap[old_i];
            if (ni == NONE) continue;
            switch (n_ops[ni]) {
                .atomic_fence, .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .nop => {},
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
                .atomic_store,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                .store8,
                .store32,
                .store64,
                .gep,
                .sfi_store8,
                .sfi_store64,
                => {
                    n_lhss[ni] = remap[c_lhss[old_i]];
                    n_rhss[ni] = remap[c_rhss[old_i]];
                },
                .atomic_cas, .select, .memchr => {
                    n_lhss[ni] = remap[c_lhss[old_i]];
                    n_rhss[ni] = remap[c_rhss[old_i]];
                    n_auxs[ni] = remap[c_auxs[old_i]];
                },
                .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .copy => {
                    n_lhss[ni] = remap[c_lhss[old_i]];
                },
                .ret => {
                    if (c_lhss[old_i] != NONE) n_lhss[ni] = remap[c_lhss[old_i]];
                },
                .phi => {
                    const new_start: u32 = @intCast(new_phis.items.len);
                    for (caller.phiArgsOf(old_i)) |inc| {
                        try new_phis.append(allocator, .{ .block = inc.block, .value = remap[inc.value] });
                    }
                    n_lhss[ni] = new_start;
                },
                .call, .call_indirect, .syscall => {
                    if (old_op == .call_indirect) n_auxs[ni] = remap[c_auxs[old_i]];
                    const new_start: u32 = @intCast(new_call_args.items.len);
                    for (caller.callArgsOf(old_i)) |a| {
                        try new_call_args.append(allocator, remap[a]);
                    }
                    n_lhss[ni] = new_start;
                },
            }
        }

        caller.insts.deinit(allocator);
        caller.insts = new_insts;
        caller.phi_incomings.deinit(allocator);
        caller.phi_incomings = new_phis;
        caller.call_args.deinit(allocator);
        caller.call_args = new_call_args;
    }

    return inlined_count;
}

fn remapSingleInstOperandsWithFixups(
    scratch: Allocator,
    inst: *Inst,
    map: []const CalleeMapEntry,
    new_inst_id: u32,
    fixups: anytype,
) !void {
    const apply = struct {
        fn f(sc: Allocator, slot: *u32, m: []const CalleeMapEntry, nid: u32, fld: anytype, fx: anytype) !void {
            const mapped = m[slot.*];
            if (mapped.kind == .caller) {
                try fx.append(sc, .{ .new_inst = nid, .field = fld, .old_caller_val = mapped.val });
                slot.* = NONE;
            } else {
                slot.* = mapped.val;
            }
        }
    }.f;

    switch (inst.op) {
        .atomic_fence, .const_u64, .param, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .stack_alloc, .block, .jump, .nop, .phi, .call, .call_indirect, .syscall => {},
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
        .atomic_store,
        .atomic_rmw_add,
        .atomic_rmw_sub,
        .atomic_rmw_xchg,
        .atomic_rmw_and,
        .atomic_rmw_or,
        .atomic_rmw_xor,
        .store8,
        .store32,
        .store64,
        .gep,
        .sfi_store8,
        .sfi_store64,
        => {
            try apply(scratch, &inst.lhs, map, new_inst_id, .lhs, fixups);
            try apply(scratch, &inst.rhs, map, new_inst_id, .rhs, fixups);
        },
        .atomic_cas, .select, .memchr => {
            try apply(scratch, &inst.lhs, map, new_inst_id, .lhs, fixups);
            try apply(scratch, &inst.rhs, map, new_inst_id, .rhs, fixups);
            try apply(scratch, &inst.aux, map, new_inst_id, .aux, fixups);
        },
        .atomic_load, .load8, .load32, .load64, .sfi_load8, .sfi_load64, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .copy => {
            try apply(scratch, &inst.lhs, map, new_inst_id, .lhs, fixups);
        },
        .ret => {
            if (inst.lhs != NONE) {
                try apply(scratch, &inst.lhs, map, new_inst_id, .lhs, fixups);
            }
        },
    }
}
