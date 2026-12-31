const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const IrType = ssa.IrType;
const Inst = ssa.Inst;
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const computeDominators = ssa.computeDominators;
const GvnKey = @import("gvn.zig").GvnKey;
const GvnSlot = @import("gvn.zig").GvnSlot;
const StoreTable = @import("store_forward.zig").StoreTable;
const EscapeScan = @import("store_forward.zig").EscapeScan;
const max_added = @import("scalar.zig").max_added;
const Added = @import("scalar.zig").Added;
const compactAndDce = @import("dce_layout.zig").compactAndDce;
const OptStats = @import("pipeline.zig").OptStats;
const OptLevel = @import("pipeline.zig").OptLevel;
const Scalar = @import("scalar.zig").Scalar;
const DevConst = @import("scalar.zig").DevConst;

// ============================================================================
// Dominator-Scoped Acyclic E-Graph (aegraph) + GVN / Fold / Strength-Red / DCE
// ============================================================================

const explain = @import("../explain.zig");

pub fn optimizePass(
    comptime level: OptLevel,
    allocator: Allocator,
    func: *Function,
    scratch: Allocator,
    callees: ssa.CalleeFacts,
    hot_cold_layout: bool,
    trace: ?*explain.Trace,
) !OptStats {
    return optimizePassWithProfile(level, allocator, func, scratch, callees, null, &.{}, hot_cold_layout, trace);
}

pub fn optimizePassWithProfile(
    comptime level: OptLevel,
    allocator: Allocator,
    func: *Function,
    scratch: Allocator,
    callees: ssa.CalleeFacts,
    module: ?*const ssa.Module,
    callee_counts: []const u64,
    hot_cold_layout: bool,
    trace: ?*explain.Trace,
) !OptStats {
    if (trace) |t| {
        try t.record(func, "untracked");
        const stats = try run(level, allocator, func, scratch, callees, module, callee_counts, hot_cold_layout, t);
        try t.record(func, "untracked");
        return stats;
    }
    return run(level, allocator, func, scratch, callees, module, callee_counts, hot_cold_layout, {});
}

fn run(
    comptime level: OptLevel,
    allocator: Allocator,
    func: *Function,
    scratch: Allocator,
    callees: ssa.CalleeFacts,
    module: ?*const ssa.Module,
    callee_counts: []const u64,
    hot_cold_layout: bool,
    trace: anytype,
) !OptStats {
    const tracing = @TypeOf(trace) != void;
    const release = level == .release;
    var stats: OptStats = .{};
    const orig_n = func.insts.len;
    const n_blocks = func.blocks.items.len;
    if (orig_n == 0 or n_blocks == 0) return stats;

    // Invert Euler numbering for a linear walk with scoped GVN rollback.
    var entry_order = [_]u32{0};
    const singleton = ssa.DomInfo{
        .idom = &entry_order,
        .tin = &entry_order,
        .tout = &entry_order,
        .rpo_order = &entry_order,
        .rpo_num = &entry_order,
    };
    const dom = if (release) (if (n_blocks == 1) singleton else try computeDominators(scratch, func)) else {};
    const order = if (release)
        (if (n_blocks == 1) entry_order[0..] else try scratch.alloc(BlockId, dom.rpo_order.len))
    else {};
    if (release and n_blocks != 1) {
        for (dom.rpo_order) |block| order[dom.tin[block]] = block;
    }

    // Flat per-value metadata (indexed by ValueId; added instructions get ids >= orig_n).
    const cap_vals = orig_n + max_added;
    const is_const = try Bitset.init(scratch, cap_vals);
    const is_bool = if (release) try Bitset.init(scratch, cap_vals) else {};
    const const_val = try scratch.alloc(u64, cap_vals);

    var added: std.ArrayListUnmanaged(Added) = .empty;
    var uses: []u32 = &.{};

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
    var has_gep = false;
    var pure_count: usize = 0;
    // Seed constants before address folding, independent of block order.
    for (ops, lhss, rhss, 0..) |op, lo, hi, idx| {
        if (op == .stack_alloc) has_stack_alloc = true;
        if (op == .gep) has_gep = true;
        if (op == .const_u64) {
            is_const.set(idx);
            const_val[idx] = (@as(u64, hi) << 32) | @as(u64, lo);
        }
        if (release) {
            if (op.isStore()) has_store = true;
            // Forwarded scalar loads may become constants before GVN; `.vfma` and `.encoded` also insert entries.
            if (op.isPureValue() or op == .call or op.isLoad() or op == .vfma or op == .encoded) pure_count += 1;
        }
    }
    if (release) {
        while (table_cap < pure_count * 2) table_cap *= 2;
    }
    const gvn_slots = if (release) try scratch.alloc(GvnSlot, table_cap) else &[_]GvnSlot{};
    if (release) {
        for (gvn_slots) |*slot| {
            slot.val = NONE;
        }
    }

    var undo_slots: std.ArrayListUnmanaged(u32) = .empty;
    if (release) try undo_slots.ensureTotalCapacity(scratch, pure_count);

    // Cache small shift/constant hoisted ids for O(1) lookup.
    var small_const_ids: [64]ValueId = @splat(NONE);

    const def_block = if (release) try scratch.alloc(BlockId, orig_n) else &[_]BlockId{};
    if (release) {
        @memset(def_block, NONE);
        for (func.blocks.items, 0..) |blk, b| {
            @memset(def_block[blk.inst_start..blk.inst_end], @intCast(b));
        }
    }

    var log: explain.Scalar = if (tracing) .{ .a = trace.arena.allocator() } else undefined;
    const scalar: Scalar(release, tracing) = .{
        .log = if (tracing) &log else {},
        .func = func,
        .scratch = scratch,
        .canonical = try Scalar(release, tracing).identity(scratch, cap_vals),
        .is_const = is_const,
        .const_val = const_val,
        .added = &added,
        .uses = &uses,
        .stats = &stats,
        .gvn = if (release)
            .{
                .slots = gvn_slots,
                .undo = &undo_slots,
                .is_bool = is_bool,
                .small = &small_const_ids,
                .dom = dom,
                .def_block = def_block,
            }
        else {},
    };
    const canonical: []const ValueId = scalar.canonical;
    // Compute escapes before copies and derived addresses disappear.
    const empty: Bitset = .{ .words = &.{}, .bit_len = 0 };
    const local = if (has_stack_alloc) try Bitset.init(scratch, cap_vals) else empty;
    if (has_stack_alloc) {
        // Turn constant field accesses into direct offsets before deciding
        // which values can survive unrelated calls and indirect writes.
        if (has_gep) {
            for (ops, lhss, 0..) |op, ptr, i| {
                if (op.accessWidth() == 0 or ops[ptr] != .gep) continue;
                scalar.address(@intCast(i), if (op.isStore()) &auxs[i] else &rhss[i]);
            }
        }
        if (tracing and has_gep) try trace.record(func, "address");
        EscapeScan.direct(func, local);
    }
    if (release and has_store) {
        _ = @import("dse.zig").runWithModule(func, local, callees, module);
        if (tracing) try trace.record(func, "dse");
    }
    const slot_has_narrow = if (has_stack_alloc) try Bitset.init(scratch, orig_n) else empty;
    var stores: StoreTable = .{
        .allocator = scratch,
        .local = local,
        .slot_has_narrow = slot_has_narrow,
        .func = func,
        .canonical = scalar.canonical,
        .is_const = is_const,
        .const_val = const_val,
    };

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

        var dev_consts: [64]DevConst = if (release) undefined else @splat(.{});
        stores.clear();
        const blk = func.blocks.items[block];
        var i: u32 = blk.inst_start + 1;
        while (i < blk.inst_end) : (i += 1) {
            if (tracing) try log.order.append(log.a, i);
            const op = ops[i];
            const ty = tys[i];
            defer if (!release and ops[i] == .const_u64) scalar.shareConst(i, ty, &dev_consts);
            switch (op) {
                .load8,
                .load16,
                .load32,
                .load64,
                .load128,
                .sfi_load8,
                .sfi_load64,
                .udiv,
                .sdiv,
                .urem,
                .branch,
                .trap,
                .jump,
                .unwind,
                .ret,
                => try stores.flush(),
                .atomic_load,
                .atomic_store,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                .atomic_cas,
                .atomic_fence,
                => {
                    try stores.flush();
                    stores.clear();
                },
                .call, .call_indirect, .syscall, .vector, .memchr, .peek128, .sfi_store8, .sfi_store64 => {
                    try stores.flush();
                    const readonly = (op == .call and ssa.Attributes.movable(callees, func, i)) or
                        (op == .call_indirect and @import("memory_ssa.zig").isReadOnlyLibrary(module, func, i));
                    if (!readonly) stores.invalidate();
                },
                else => {},
            }

            // First resolve operands through `canonical`.
            switch (op) {
                .const_u64 => {
                    if (!release) continue;
                    // DSE can turn a forwarded load into a new constant.
                    const c = (@as(u64, rhss[i]) << 32) | @as(u64, lhss[i]);
                    is_const.set(i);
                    const_val[i] = c;
                    const key: GvnKey = .{
                        .op = @backingInt(op),
                        .ty = @backingInt(ty),
                        .lhs = lhss[i],
                        .rhs = rhss[i],
                        .aux = NONE,
                    };
                    if (try scalar.intern(i, key)) {
                        if (c < 64 and ty == .u64 and block == 0 and small_const_ids[c] == NONE) {
                            small_const_ids[c] = i;
                        }
                    }
                },
                .fn_ptr, .str_ptr, .global_addr, .extern_addr, .thread_addr => {
                    if (!release) continue;
                    const key: GvnKey = .{
                        .op = @backingInt(op),
                        .ty = @backingInt(ty),
                        .lhs = lhss[i],
                        .rhs = rhss[i],
                        .aux = auxs[i],
                    };
                    _ = try scalar.intern(i, key);
                },
                .v128 => {
                    lhss[i] = canonical[lhss[i]];
                    rhss[i] = canonical[rhss[i]];
                    if (try scalar.vector(i, blk.inst_start)) continue;
                    // It can have the type of another operation now.
                    if (release) {
                        _ = try scalar.intern(i, .{
                            .op = @backingInt(op),
                            .ty = @backingInt(tys[i]),
                            .lhs = lhss[i],
                            .rhs = rhss[i],
                            .aux = auxs[i],
                        });
                    }
                },
                .vfma => {
                    lhss[i] = canonical[lhss[i]];
                    rhss[i] = canonical[rhss[i]];
                    auxs[i] = canonical[auxs[i]];
                    // The dominating one proves the processor has FMA at this point.
                    if (release) {
                        _ = try scalar.intern(i, .{
                            .op = @backingInt(op),
                            .ty = @backingInt(ty),
                            .lhs = lhss[i],
                            .rhs = rhss[i],
                            .aux = auxs[i],
                        });
                    }
                },
                .encoded => {
                    var inputs = func.operands(i);
                    while (inputs.next()) |input| input.set(func, i, canonical[input.value]);
                    if (release) scalar.lowEnds(i);
                    // The one that stands dominates this one, so the processor has the instruction.
                    if (release) _ = try scalar.interned(i);
                },
                .copy => scalar.copy(i),
                .phi => scalar.phi(i),
                .add,
                .sub,
                .mul,
                .umulh,
                .smulh,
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
                .ror,
                .ror32,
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
                    try scalar.binary(i, op, ty);
                },
                .reinterpret,
                .float_resize,
                .fneg,
                .fsqrt,
                .u64_to_f64,
                .i64_to_f64,
                .f64_to_u64,
                .f64_to_i64,
                => try scalar.unary(
                    i,
                    op,
                    ty,
                ),
                inline .select, .gep => |o| try scalar.ternary(i, o, ty),
                .load8, .load16, .load32, .load64, .load128 => scalar.address(i, &rhss[i]),
                .store8, .store16, .store32, .store64, .store128 => {
                    scalar.address(i, &auxs[i]);
                    rhss[i] = canonical[rhss[i]];
                },
                .atomic_load,
                .sfi_load8,
                .sfi_load64,
                .branch,
                .ret,
                .atomic_store,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                .sfi_store8,
                .sfi_store64,
                .atomic_cas,
                .memchr,
                .peek128,
                .call,
                .call_indirect,
                .syscall,
                .vector,
                => {
                    var inputs = func.operands(i);
                    while (inputs.next()) |input| input.set(func, i, canonical[input.value]);
                    if (release and
                        op == .call and
                        ty != .void and
                        ssa.Attributes.callOrder(callees, func, i) != .barrier)
                    {
                        _ = try scalar.interned(i);
                    }
                },
                .param, .argument_area, .stack_alloc, .block, .trap, .jump, .unwind, .caught, .atomic_fence, .nop => {},
            }

            const width = op.accessWidth();
            const ptr = lhss[i];
            if (op.isStore()) {
                try stores.store(i, width);
            } else if (width != 0 and
                ptr < orig_n and
                ops[ptr] == .stack_alloc and
                @as(u64, rhss[i]) + width <= lhss[ptr])
            {
                if (stores.get(ptr, rhss[i], width)) |v| try scalar.loaded(i, v, width, ty);
            }
        }
        try stores.flush();
    }

    try scalar.flatten();

    if (tracing) try log.finish(trace, func, added.items, canonical);
    // Run O(n) Dead Code Elimination + Compaction (integrating any hoisted constants at block 0).
    const removed = try compactAndDce(
        allocator,
        scratch,
        func,
        local,
        added.items,
        canonical[0 .. orig_n + added.items.len],
        has_stack_alloc,
        callees,
        callee_counts,
        if (release) dom else null,
        hot_cold_layout,
        &stats,
        if (tracing) trace else null,
    );

    stats.dce_removed = removed;
    return stats;
}
