//! Whole-program internal calling-convention optimization over closed SSA modules.
//!
//! When `Module.entries` names every external entry, direct-only internal functions
//! (non-exported, non-address-taken, `.system` convention, non-variadic, non-tail-called)
//! are free to drop unused or constant-valued parameters, promote read-only by-reference
//! aggregate arguments into scalar register parameters, promote write-only small out-pointers
//! (`sret` or `&mut Out`) into direct `.u64`/`.pair64` register returns, and drop unused
//! scalar returns.
//!
//! Because this pass runs right before the final per-function optimization round, promoting
//! by-reference parameters and out-pointer slots immediately removes caller address escapes
//! so SROA (`mem2reg`) dissolves the caller's stack allocations into registers.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const effects = @import("effects.zig");
const work_pool = @import("../../fast/work_pool.zig");
const choices = @import("choices.zig");
const derived = @import("derived.zig");
const mem2reg = @import("mem2reg.zig");
const Place = @import("memory_ssa.zig").Place;
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const Module = ssa.Module;
const Function = ssa.Function;
const Inst = ssa.Inst;
const Op = ssa.Op;
const IrType = ssa.IrType;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const assert = std.debug.assert;
const math = std.math;
const mem = std.mem;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const heap = std.heap;

/// Maximum scalar fields promoted from a single by-reference parameter.
const max_promoted_fields: usize = 4;
/// Stay within x86-64 SysV (6 GP) and AArch64 (8 GP) argument registers when expanding arity.
const max_register_params: u8 = 6;
/// Maximum byte offset + access width for promoted fields (prevents wrapping/wild displacements).
const max_field_end: u64 = 256;
/// Maximum fixed-point iterations for tracing derived pointers inside one function.
const max_trace_rounds: usize = 8;
/// Bounded interprocedural rounds so propagated constants and dead params cascade across chains.
const max_opt_rounds: usize = 3;
/// Caller size ceiling for optional non-escaping stack-slot aliasing proof.
const max_caller_alias_scan: usize = 4096;

comptime {
    assert(max_promoted_fields <= 4);
    assert(max_register_params <= ssa.MAX_PARAMS);
    assert(max_field_end <= math.maxInt(u32));
    assert(max_opt_rounds >= 1);
}

pub const Stats = struct {
    dead_params: u32 = 0,
    const_params: u32 = 0,
    promoted_params: u32 = 0,
    promoted_fields: u32 = 0,
    sret_to_scalar: u32 = 0,
    sret_to_pair: u32 = 0,
    dropped_returns: u32 = 0,
    functions_changed: u32 = 0,
    call_sites_rewritten: u32 = 0,
};

const FieldSpec = struct {
    offset: u32,
    width: u8,
    ty: IrType,
};

const PromoteSpec = struct {
    fields: [max_promoted_fields]FieldSpec = undefined,
    count: u8 = 0,
};

const SretSpec = struct {
    fields: [2]FieldSpec = undefined,
    count: u8 = 0,
    zero_mask: u2 = 0b11,
};

const ParamAction = union(enum) {
    keep,
    dead,
    constant: u64,
    promote: PromoteSpec,
    sret_promote: SretSpec,
};

const RetAction = union(enum) {
    keep,
    drop_scalar,
    sret_to_scalar: FieldSpec,
    sret_to_pair: [2]FieldSpec,
};

const FnPlan = struct {
    params: [ssa.MAX_PARAMS]ParamAction = @splat(.keep),
    param_count: u8 = 0,
    sret_param: u8 = 255,
    /// Bit `k` set when `sret` word `k` may have unwritten bytes (narrow width or partial `made` return)
    /// and therefore needs a zero-init store at callee entry.
    sret_zero_mask: u2 = 0b11,
    ret: RetAction = .keep,
    changed: bool = false,
};

const CallSite = struct {
    caller: u32,
    inst: u32,
};

pub const AbiHook = struct {
    pub const root_pin: u32 = NONE - 1;
    pub const self_blocked: u32 = NONE - 2;

    pub const FnRecord = struct {
        abi_changed: bool = false,
        pin_witness: u32 = NONE,
        blockers_complete: bool = true,
        had_sites: bool = false,
        witnesses_start: u32 = 0,
        witnesses_len: u32 = 0,
        plan_hash: u64 = 0,
    };

    mode: enum { record, restrict, verify },
    a: A = undefined,
    records: []FnRecord = &.{},
    witness_pool: ArrayListUnmanaged(u32) = .empty,
    plan_hashes: []u64 = &.{},
    restrict: ?[]const bool = null,
};

fn hashPlan(prev: u64, round_idx: usize, p: FnPlan) u64 {
    var h = std.hash.Wyhash.init(prev);
    ssa.digest.add(&h, .{
        round_idx,
        p.changed,
        p.param_count,
        p.sret_param,
        p.sret_zero_mask,
        std.meta.activeTag(p.ret),
    });
    switch (p.ret) {
        .keep, .drop_scalar => {},
        .sret_to_scalar => |fs| ssa.digest.add(&h, fs),
        .sret_to_pair => |pair| ssa.digest.add(&h, pair),
    }
    for (p.params[0..p.param_count]) |pa| {
        ssa.digest.add(&h, std.meta.activeTag(pa));
        switch (pa) {
            .keep, .dead => {},
            .constant => |v| ssa.digest.add(&h, v),
            .promote => |pr| {
                ssa.digest.add(&h, pr.count);
                ssa.digest.add(&h, pr.fields[0..pr.count]);
            },
            .sret_promote => |sr| {
                ssa.digest.add(&h, .{ sr.count, sr.zero_mask });
                ssa.digest.add(&h, sr.fields[0..sr.count]);
            },
        }
    }
    return h.final();
}

const CalleeWitnesses = struct {
    buf: [ssa.MAX_PARAMS * 4 + 2]u32 = undefined,
    len: u16 = 0,
    complete: bool = true,

    fn add(self: *CalleeWitnesses, caller: u32) void {
        if (caller == AbiHook.self_blocked or caller == AbiHook.root_pin) return;
        if (caller == NONE) {
            self.complete = false;
            return;
        }
        for (self.buf[0..self.len]) |prev| if (prev == caller) return;
        if (self.len < self.buf.len) {
            self.buf[self.len] = caller;
            self.len += 1;
        } else {
            self.complete = false;
        }
    }
};

const CallIndex = struct {
    pinned: []bool,
    pin_witness: []u32,
    result_used: []bool,
    result_witness: []u32,
    offsets: []u32,
    sites: []CallSite,

    fn sitesOf(self: *const CallIndex, callee: usize) []const CallSite {
        return self.sites[self.offsets[callee]..self.offsets[callee + 1]];
    }

    fn build(
        scratch: A,
        module: *const Module,
        restrict: ?[]const bool,
        record_witnesses: bool,
        team: ?*work_pool.WorkPool,
    ) !CallIndex {
        const funcs = module.functions.items;
        const n = funcs.len;
        const pinned = try scratch.alloc(bool, n);
        @memset(pinned, false);
        const pin_witness = try scratch.alloc(u32, if (record_witnesses) n else 0);
        if (record_witnesses) @memset(pin_witness, NONE);
        const result_used = try scratch.alloc(bool, n);
        @memset(result_used, false);
        const result_witness = try scratch.alloc(u32, if (record_witnesses) n else 0);
        if (record_witnesses) @memset(result_witness, NONE);
        const counts = try scratch.alloc(u32, n);
        @memset(counts, 0);

        pinModuleRoots(module, pinned, pin_witness);
        var live: ArrayListUnmanaged(u32) = .empty;
        try live.ensureTotalCapacity(scratch, n);
        for (funcs, 0..) |*f, fi| {
            if (restrict) |r| {
                if (fi >= r.len or !r[fi]) {
                    pinned[fi] = true;
                    continue;
                }
            }
            if (f.absent()) {
                pinned[fi] = true;
                if (record_witnesses) pin_witness[fi] = AbiHook.root_pin;
                continue;
            }
            live.appendAssumeCapacity(@intCast(fi));
        }

        if (team != null and live.items.len >= 16 and !record_witnesses) {
            const threads = team.?.threadCount();
            const lane_pinned = try scratch.alloc(bool, threads * n);
            @memset(lane_pinned, false);
            const lane_used = try scratch.alloc(bool, threads * n);
            @memset(lane_used, false);
            const lane_counts = try scratch.alloc(u32, threads * n);
            @memset(lane_counts, 0);
            const Batch = struct {
                funcs: []const Function,
                live: []const u32,
                n: usize,
                pinned: []bool,
                used: []bool,
                counts: []u32,

                fn run(self: *const @This(), idx: usize, ctx: *work_pool.WorkerCtx) void {
                    const fi = self.live[idx];
                    const off = ctx.worker_id * self.n;
                    scanFunction(
                        self.funcs,
                        &self.funcs[fi],
                        fi,
                        self.pinned[off..][0..self.n],
                        &.{},
                        self.used[off..][0..self.n],
                        &.{},
                        self.counts[off..][0..self.n],
                    );
                }
            };
            const batch: Batch = .{
                .funcs = funcs,
                .live = live.items,
                .n = n,
                .pinned = lane_pinned,
                .used = lane_used,
                .counts = lane_counts,
            };
            team.?.parallelFor(live.items.len, &batch, Batch.run);
            for (0..threads) |tid| {
                const off = tid * n;
                for (0..n) |i| {
                    if (lane_pinned[off + i]) pinned[i] = true;
                    if (lane_used[off + i]) result_used[i] = true;
                    counts[i] += lane_counts[off + i];
                }
            }
        } else if (team != null and live.items.len >= 16 and record_witnesses) {
            const threads = team.?.threadCount();
            const lane_pinned = try scratch.alloc(bool, threads * n);
            @memset(lane_pinned, false);
            const lane_pin_w = try scratch.alloc(u32, threads * n);
            @memset(lane_pin_w, NONE);
            const lane_used = try scratch.alloc(bool, threads * n);
            @memset(lane_used, false);
            const lane_used_w = try scratch.alloc(u32, threads * n);
            @memset(lane_used_w, NONE);
            const lane_counts = try scratch.alloc(u32, threads * n);
            @memset(lane_counts, 0);
            const Batch = struct {
                funcs: []const Function,
                live: []const u32,
                n: usize,
                pinned: []bool,
                pin_w: []u32,
                used: []bool,
                used_w: []u32,
                counts: []u32,

                fn run(self: *const @This(), idx: usize, ctx: *work_pool.WorkerCtx) void {
                    const fi = self.live[idx];
                    const off = ctx.worker_id * self.n;
                    scanFunction(
                        self.funcs,
                        &self.funcs[fi],
                        fi,
                        self.pinned[off..][0..self.n],
                        self.pin_w[off..][0..self.n],
                        self.used[off..][0..self.n],
                        self.used_w[off..][0..self.n],
                        self.counts[off..][0..self.n],
                    );
                }
            };
            const batch: Batch = .{
                .funcs = funcs,
                .live = live.items,
                .n = n,
                .pinned = lane_pinned,
                .pin_w = lane_pin_w,
                .used = lane_used,
                .used_w = lane_used_w,
                .counts = lane_counts,
            };
            team.?.parallelFor(live.items.len, &batch, Batch.run);
            for (0..threads) |tid| {
                const off = tid * n;
                for (0..n) |i| {
                    if (lane_pinned[off + i]) {
                        pinned[i] = true;
                        const w = lane_pin_w[off + i];
                        if (w == AbiHook.root_pin or
                            pin_witness[i] == NONE or
                            (pin_witness[i] != AbiHook.root_pin and w < pin_witness[i]))
                        {
                            pin_witness[i] = w;
                        }
                    }
                    if (lane_used[off + i]) {
                        result_used[i] = true;
                        const w = lane_used_w[off + i];
                        if (result_witness[i] == NONE or w < result_witness[i]) result_witness[i] = w;
                    }
                    counts[i] += lane_counts[off + i];
                }
            }
        } else {
            for (live.items) |fi| {
                scanFunction(funcs, &funcs[fi], fi, pinned, pin_witness, result_used, result_witness, counts);
            }
        }

        const offsets = try scratch.alloc(u32, n + 1);
        var total: u32 = 0;
        for (counts, 0..) |c, i| {
            offsets[i] = total;
            total += c;
        }
        offsets[n] = total;

        const sites = try scratch.alloc(CallSite, total);
        const cursor = try scratch.dupe(u32, offsets[0..n]);
        for (live.items) |fi| {
            const f = &funcs[fi];
            if (f.machine != null) continue;
            var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
            while (edges.next(false)) |site| {
                const target = f.insts.items(.aux)[site];
                if (target >= n) continue;
                sites[cursor[target]] = .{ .caller = fi, .inst = @intCast(site) };
                cursor[target] += 1;
            }
        }
        return .{
            .pinned = pinned,
            .pin_witness = pin_witness,
            .result_used = result_used,
            .result_witness = result_witness,
            .offsets = offsets,
            .sites = sites,
        };
    }
};

fn markPin(pinned: []bool, pin_witness: []u32, id: usize, witness: u32) void {
    pinned[id] = true;
    if (pin_witness.len != 0) {
        const cur = pin_witness[id];
        if (witness == AbiHook.root_pin or cur == NONE or (cur != AbiHook.root_pin and witness < cur)) {
            pin_witness[id] = witness;
        }
    }
}

fn pinModuleRoots(module: *const Module, pinned: []bool, pin_witness: []u32) void {
    const n = pinned.len;
    if (module.entries) |entries| {
        for (entries) |id| {
            if (id < n) markPin(pinned, pin_witness, id, AbiHook.root_pin);
        }
    }
    for (module.exports) |exp| {
        if (exp.function < n) markPin(pinned, pin_witness, exp.function, AbiHook.root_pin);
    }
    if (module.personality) |id| {
        if (id < n) markPin(pinned, pin_witness, id, AbiHook.root_pin);
    }
    for (module.vtable_entries.items) |entry| {
        if (entry.callee < n) markPin(pinned, pin_witness, entry.callee, AbiHook.root_pin);
    }
    for (module.data_pointers.items) |p| {
        if (p.target == .function and p.target.function < n) {
            markPin(pinned, pin_witness, p.target.function, AbiHook.root_pin);
        }
    }
    for (module.definitions.items) |d| {
        if (d.at == .code and d.at.code.function < n) {
            markPin(pinned, pin_witness, d.at.code.function, AbiHook.root_pin);
        }
    }
}

fn simpleScalarParam(ty: IrType) bool {
    return ty.isInt() or ty == .ptr or ty.isFloat();
}

fn argTypeMatches(caller_ty: IrType, callee_ty: IrType) bool {
    if (caller_ty == callee_ty) return true;
    return isPtrWord(caller_ty) and isPtrWord(callee_ty);
}

fn scanFunction(
    funcs: []const Function,
    f: *const Function,
    fi: usize,
    pinned: []bool,
    pin_witness: []u32,
    result_used: []bool,
    result_witness: []u32,
    counts: []u32,
) void {
    const n = funcs.len;
    const caller_id: u32 = @intCast(fi);
    if (f.absent()) {
        markPin(pinned, pin_witness, fi, AbiHook.root_pin);
        return;
    }
    if (f.machine) |m| {
        markPin(pinned, pin_witness, fi, AbiHook.root_pin);
        for (m.refs) |*r| {
            if (r.target()) |id| {
                if (id.* < n) markPin(pinned, pin_witness, id.*, caller_id);
            }
        }
        return;
    }
    if (f.blocks.items.len == 0 or
        f.convention != .system or
        f.blocks.items[0].preds_len != 0 or
        f.param_count > ssa.MAX_PARAMS or
        choices.sleeps(fi) or
        (f.ret_type.isPair() and f.ret_type != .pair64))
    {
        markPin(pinned, pin_witness, fi, AbiHook.root_pin);
    }
    for (f.param_types[0..@min(f.param_count, ssa.MAX_PARAMS)]) |pty| {
        if (!simpleScalarParam(pty)) markPin(pinned, pin_witness, fi, AbiHook.root_pin);
    }
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);
    const has_call = mem.findScalar(Op, ops, .call) != null;
    for (ops, 0..) |op, i| {
        if (op == .nop) continue;
        if (has_call) {
            var inputs = f.operands(i);
            while (inputs.next()) |u| {
                if (u.value < ops.len and ops[u.value] == .call) {
                    const target = auxs[u.value];
                    if (target < n) {
                        result_used[target] = true;
                        if (result_witness.len != 0 and
                            (result_witness[target] == NONE or caller_id < result_witness[target]))
                        {
                            result_witness[target] = caller_id;
                        }
                    }
                }
            }
        }
        if (op == .argument_area or (op == .ret and rhss[i] == ssa.TAIL)) {
            markPin(pinned, pin_witness, fi, AbiHook.root_pin);
        } else if (op == .fn_ptr) {
            if (auxs[i] < n) markPin(pinned, pin_witness, auxs[i], caller_id);
        } else if (op == .call) {
            const target = auxs[i];
            if (target >= n) continue;
            counts[target] += 1;
            const callee = &funcs[target];
            const pair = callee.ret_type.isPair();
            const args = f.callArgsOf(i);
            const bad_sig = choices.sleeps(fi) or
                f.tailCall(i) or
                tys[i] != callee.ret_type or
                args.len != @as(usize, callee.param_count) + @intFromBool(pair);
            if (bad_sig) {
                markPin(pinned, pin_witness, target, caller_id);
                continue;
            }
            for (args[@intFromBool(pair)..], 0..) |arg, k| {
                if (arg >= tys.len or !argTypeMatches(tys[arg], callee.param_types[k])) {
                    markPin(pinned, pin_witness, target, caller_id);
                    break;
                }
            }
        }
    }
}

/// Optimize internal direct-only function ABIs across `module`.
/// Requires `module.entries != null`; when `entries == null` any function may be externally called.
/// Runs at most `max_opt_rounds` bounded rounds (TigerStyle work cap) so multi-hop constant and
/// dead-parameter cascades settle without unbounded module rescans.
pub fn run(a: A, scratch: A, module: *Module, dirty: []bool) !Stats {
    return runWith(a, scratch, module, dirty, null, null, null);
}

/// Optimize internal direct-only function ABIs across `module`, reusing `effects_cache` and `team` when supplied.
pub fn runWith(
    a: A,
    scratch: A,
    module: *Module,
    dirty: []bool,
    effects_cache: ?*effects.Cache,
    effects_dirty: ?[]bool,
    team: ?*work_pool.WorkPool,
) !Stats {
    return runWithTracked(a, scratch, module, dirty, effects_cache, effects_dirty, team, null);
}

pub fn runWithTracked(
    a: A,
    scratch: A,
    module: *Module,
    dirty: []bool,
    effects_cache: ?*effects.Cache,
    effects_dirty: ?[]bool,
    team: ?*work_pool.WorkPool,
    hook: ?*AbiHook,
) !Stats {
    if (module.entries == null) return .{};
    const funcs = module.functions.items;
    if (funcs.len == 0) return .{};
    assert(dirty.len >= funcs.len);

    var local_arena = heap.ArenaAllocator.init(scratch);
    defer local_arena.deinit();
    var total: Stats = .{};

    var rec_witness_lists: []ArrayListUnmanaged(u32) = &.{};
    if (hook) |h| {
        if (h.mode == .record) {
            h.records = try h.a.alloc(AbiHook.FnRecord, funcs.len);
            @memset(h.records, .{});
            rec_witness_lists = try scratch.alloc(ArrayListUnmanaged(u32), funcs.len);
            @memset(rec_witness_lists, .empty);
        } else if (h.mode == .verify) {
            h.plan_hashes = try h.a.alloc(u64, funcs.len);
            @memset(h.plan_hashes, 0);
        }
    }

    for (0..max_opt_rounds) |round_idx| {
        _ = local_arena.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
        const s = local_arena.allocator();
        const round_stats = try runOnce(
            a,
            s,
            module,
            dirty,
            effects_cache,
            effects_dirty,
            team,
            hook,
            round_idx,
            scratch,
            rec_witness_lists,
        );
        if (round_stats.functions_changed == 0) break;
        mergeStats(&total, round_stats);
    }

    if (hook) |h| {
        if (h.mode == .record) {
            for (h.records, rec_witness_lists) |*rec, *list| {
                rec.witnesses_start = @intCast(h.witness_pool.items.len);
                rec.witnesses_len = @intCast(list.items.len);
                try h.witness_pool.appendSlice(h.a, list.items);
            }
        }
    }
    return total;
}

fn mergeStats(dst: *Stats, src: Stats) void {
    inline for (comptime std.meta.fieldNames(Stats)) |name| @field(dst, name) += @field(src, name);
}

/// Precomputed per-caller slot escape info (`O(caller.insts.len)` once per caller instead of per call site).
const CallerSlots = struct {
    /// Indexed by caller `FnId`. `null` if caller has no stack_allocs or exceeds `max_caller_alias_scan`.
    escaped: []?[]const bool,

    fn build(
        s: A,
        module: *const Module,
        callees: ssa.CalleeFacts,
        needed_callers: []const bool,
        team: ?*work_pool.WorkPool,
    ) !CallerSlots {
        const funcs = module.functions.items;
        const escaped = try s.alloc(?[]const bool, funcs.len);
        @memset(escaped, null);
        var todo: ArrayListUnmanaged(u32) = .empty;
        for (funcs, 0..) |*caller, ci| {
            if (!needed_callers[ci]) continue;
            if (caller.absent() or caller.machine != null or caller.insts.len > max_caller_alias_scan) continue;
            if (mem.findScalar(Op, caller.insts.items(.op), .stack_alloc) == null) continue;
            try todo.append(s, @intCast(ci));
        }
        if (todo.items.len == 0) return .{ .escaped = escaped };

        // Allocate all escape bit-arrays up front on the main thread so workers write disjoint slices lock-free.
        var max_insts: usize = 0;
        for (todo.items) |ci| {
            const len = funcs[ci].insts.len;
            max_insts = @max(max_insts, len);
            const buf = try s.alloc(bool, len);
            @memset(buf, false);
            escaped[ci] = buf;
        }
        const threads = if (team != null and todo.items.len >= 8) team.?.threadCount() else 1;
        const root_caches = try s.alloc(Id, threads * max_insts);
        const Batch = struct {
            funcs: []const Function,
            callees: ssa.CalleeFacts,
            todo: []const u32,
            escaped: []?[]const bool,
            root_caches: []Id,
            stride: usize,

            fn compute(self: *const @This(), idx: usize, ctx: *work_pool.WorkerCtx) void {
                const ci = self.todo[idx];
                const caller = &self.funcs[ci];
                const out = @constCast(self.escaped[ci].?);
                const cache = self.root_caches[ctx.worker_id * self.stride ..][0..caller.insts.len];
                computeCallerEscaped(caller, self.callees, out, cache);
            }
        };
        const batch: Batch = .{
            .funcs = funcs,
            .callees = callees,
            .todo = todo.items,
            .escaped = escaped,
            .root_caches = root_caches,
            .stride = max_insts,
        };
        if (team != null and todo.items.len >= 8) {
            team.?.parallelFor(todo.items.len, &batch, Batch.compute);
        } else {
            var serial_ctx: work_pool.WorkerCtx = .{ .worker_id = 0 };
            for (0..todo.items.len) |idx| batch.compute(idx, &serial_ctx);
        }
        return .{ .escaped = escaped };
    }

    fn isEscaped(self: *const CallerSlots, caller_id: u32, slot: Id) bool {
        const arr = self.escaped[caller_id] orelse return true;
        return slot >= arr.len or arr[slot];
    }
};

const root_unset: Id = NONE - 1;

/// Memoized stack-slot root lookup identical to `Place.of(caller, v, true).from` when that root is a `.stack_alloc`.
fn stackRoot(caller: *const Function, ops: []const Op, tys: []const IrType, cache: []Id, v: Id) Id {
    if (v >= ops.len) return NONE;
    const op = ops[v];
    if (op == .stack_alloc) return v;
    if (tys[v] != .ptr and tys[v] != .u64) return NONE;
    switch (op) {
        .copy, .reinterpret, .add, .sub, .gep, .phi => {},
        else => return NONE,
    }
    const cached = cache[v];
    if (cached != root_unset) return cached;
    const root = Place.of(caller, v, true).from;
    const res = if (root < ops.len and ops[root] == .stack_alloc) root else NONE;
    cache[v] = res;
    return res;
}

/// Single O(N) pass over `caller` marking every `stack_alloc` slot that escapes `caller`
/// (equivalent to the per-slot scan in `slotPrivateAtCall` for every `stack_alloc` simultaneously).
fn computeCallerEscaped(caller: *const Function, callees: ssa.CalleeFacts, escaped: []bool, cache: []Id) void {
    const ops = caller.insts.items(.op);
    const tys = caller.insts.items(.ty);
    const n = ops.len;
    @memset(cache, root_unset);
    for (0..n) |i| {
        const op = ops[i];
        if (op == .nop or op == .block or derived.compares(op)) continue;
        if (op == .copy or op == .reinterpret or op == .add or op == .sub or op == .gep) {
            const root = stackRoot(caller, ops, tys, cache, @intCast(i));
            if (root != NONE) {
                // Forwarding instruction carries `root` safely; check if any OTHER operand is a different stack_alloc.
                var inputs = caller.operands(i);
                while (inputs.next()) |u| {
                    const ur = stackRoot(caller, ops, tys, cache, u.value);
                    if (ur != NONE and ur != root) escaped[ur] = true;
                }
                continue;
            }
        }
        if (derived.accesses(op)) {
            if (op.isStore()) {
                const vr = stackRoot(caller, ops, tys, cache, caller.insts.items(.rhs)[i]);
                if (vr != NONE) escaped[vr] = true;
            }
            continue;
        }
        var inputs = caller.operands(i);
        var k: usize = 0;
        while (inputs.next()) |u| : (k += 1) {
            const ur = stackRoot(caller, ops, tys, cache, u.value);
            if (ur == NONE) continue;
            if (op != .call or !ssa.Attributes.takes(callees, .lent, caller, i, k)) {
                escaped[ur] = true;
            }
        }
    }
}

fn runOnce(
    a: A,
    s: A,
    module: *Module,
    dirty: []bool,
    effects_cache: ?*effects.Cache,
    effects_dirty: ?[]bool,
    team: ?*work_pool.WorkPool,
    hook: ?*AbiHook,
    round_idx: usize,
    rec_alloc: A,
    rec_witness_lists: []ArrayListUnmanaged(u32),
) !Stats {
    const funcs = module.functions.items;
    const record_w = hook != null and hook.?.mode == .record;
    const restrict = if (hook) |h| if (h.mode == .restrict) h.restrict else null else null;
    const index = try CallIndex.build(s, module, restrict, record_w, team);
    const callees = if (effects_cache) |ec| blk: {
        const res = try ec.refreshRestricted(module, effects_dirty, restrict, team);
        if (effects_dirty) |ed| @memset(ed[0..@min(ed.len, funcs.len)], false);
        break :blk res;
    } else try effects.infer(s, module);

    if (record_w and round_idx == 0) {
        const recs = hook.?.records;
        for (0..funcs.len) |id| {
            recs[id].pin_witness = index.pin_witness[id];
            recs[id].had_sites = index.sitesOf(id).len != 0;
        }
    }

    const needed_callers = try s.alloc(bool, funcs.len);
    @memset(needed_callers, false);
    var candidates: ArrayListUnmanaged(u32) = .empty;
    for (funcs, 0..) |_, id| {
        if (index.pinned[id]) continue;
        const sites = index.sitesOf(id);
        if (sites.len == 0) continue;
        try candidates.append(s, @intCast(id));
        for (sites) |site| needed_callers[site.caller] = true;
    }

    const caller_slots = try CallerSlots.build(s, module, callees, needed_callers, team);

    const plans = try s.alloc(FnPlan, funcs.len);
    for (funcs, plans) |*f, *p| p.* = .{ .param_count = f.param_count };
    const witnesses = try s.alloc(CalleeWitnesses, if (record_w) funcs.len else 0);
    if (record_w) @memset(witnesses, .{});

    if (team != null and candidates.items.len >= 16) {
        const Batch = struct {
            module: *const Module,
            callees: ssa.CalleeFacts,
            index: *const CallIndex,
            caller_slots: *const CallerSlots,
            candidates: []const u32,
            plans: []FnPlan,
            witnesses: []CalleeWitnesses,
            oom: std.atomic.Value(bool) = .init(false),

            fn run(self: *const @This(), idx: usize, _: *work_pool.WorkerCtx) void {
                const id = self.candidates[idx];
                var local = heap.ArenaAllocator.init(heap.smp_allocator);
                defer local.deinit();
                const w_ptr: ?*CalleeWitnesses = if (self.witnesses.len != 0) &self.witnesses[id] else null;
                self.plans[id] = analyzeCallee(
                    local.allocator(),
                    self.module,
                    self.callees,
                    self.caller_slots,
                    self.index.result_used[id],
                    if (self.index.result_witness.len != 0) self.index.result_witness[id] else NONE,
                    id,
                    self.index.sitesOf(id),
                    w_ptr,
                ) catch {
                    @constCast(&self.oom).store(true, .monotonic);
                    return;
                };
            }
        };
        var batch: Batch = .{
            .module = module,
            .callees = callees,
            .index = &index,
            .caller_slots = &caller_slots,
            .candidates = candidates.items,
            .plans = plans,
            .witnesses = witnesses,
        };
        team.?.parallelFor(candidates.items.len, &batch, Batch.run);
        if (batch.oom.load(.monotonic)) return error.OutOfMemory;
    } else {
        for (candidates.items) |id| {
            const w_ptr: ?*CalleeWitnesses = if (witnesses.len != 0) &witnesses[id] else null;
            plans[id] = try analyzeCallee(
                s,
                module,
                callees,
                &caller_slots,
                index.result_used[id],
                if (index.result_witness.len != 0) index.result_witness[id] else NONE,
                id,
                index.sitesOf(id),
                w_ptr,
            );
        }
    }

    if (record_w) {
        const recs = hook.?.records;
        for (candidates.items) |id| {
            const list = &rec_witness_lists[id];
            if (plans[id].changed) {
                recs[id].plan_hash = hashPlan(recs[id].plan_hash, round_idx, plans[id]);
                if (!recs[id].abi_changed) {
                    list.clearRetainingCapacity();
                    recs[id].abi_changed = true;
                    recs[id].blockers_complete = true;
                }
                for (index.sitesOf(id)) |site| {
                    var dup = false;
                    for (list.items) |prev| {
                        if (prev == site.caller) {
                            dup = true;
                            break;
                        }
                    }
                    if (!dup) try list.append(rec_alloc, site.caller);
                }
            } else if (!recs[id].abi_changed) {
                const w = &witnesses[id];
                if (!w.complete) {
                    // Fall back to exact caller set check (all callers must remain live and untouched by dirty).
                    recs[id].abi_changed = true;
                    recs[id].blockers_complete = true;
                    list.clearRetainingCapacity();
                    for (index.sitesOf(id)) |site| {
                        var dup = false;
                        for (list.items) |prev| {
                            if (prev == site.caller) {
                                dup = true;
                                break;
                            }
                        }
                        if (!dup) try list.append(rec_alloc, site.caller);
                    }
                } else {
                    for (w.buf[0..w.len]) |caller_id| {
                        var dup = false;
                        for (list.items) |prev| {
                            if (prev == caller_id) {
                                dup = true;
                                break;
                            }
                        }
                        if (!dup) try list.append(rec_alloc, caller_id);
                    }
                }
            } else {
                // Already changed in an earlier round; keep recording all callers across rounds.
                for (index.sitesOf(id)) |site| {
                    var dup = false;
                    for (list.items) |prev| {
                        if (prev == site.caller) {
                            dup = true;
                            break;
                        }
                    }
                    if (!dup) try list.append(rec_alloc, site.caller);
                }
            }
        }
    } else if (hook) |h| {
        if (h.mode == .verify) {
            for (candidates.items) |id| {
                if (plans[id].changed and id < h.plan_hashes.len) {
                    h.plan_hashes[id] = hashPlan(h.plan_hashes[id], round_idx, plans[id]);
                }
            }
        }
    }

    var stats: Stats = .{};
    var changed_callees: ArrayListUnmanaged(u32) = .empty;
    var affected_callers: ArrayListUnmanaged(u32) = .empty;
    const caller_seen = try s.alloc(bool, funcs.len);
    @memset(caller_seen, false);
    for (candidates.items) |id| {
        if (!plans[id].changed) continue;
        recordPlanStats(&stats, &plans[id]);
        try changed_callees.append(s, id);
        for (index.sitesOf(id)) |site| {
            const ci = site.caller;
            if (caller_seen[ci]) continue;
            const caller = &funcs[ci];
            if (caller.absent() or caller.machine != null or choices.sleeps(ci)) continue;
            caller_seen[ci] = true;
            try affected_callers.append(s, ci);
        }
    }
    if (stats.functions_changed == 0) return stats;

    // Rewrite all call sites across affected callers before shifting callee parameter indices.
    if (team != null and affected_callers.items.len >= 8) {
        const counts = try s.alloc(u32, affected_callers.items.len);
        @memset(counts, 0);
        var failed = try ssa.jobs.First(anyerror).init(s, team);
        const CallerBatch = struct {
            output: ssa.jobs.Output,
            funcs: []Function,
            plans: []const FnPlan,
            ids: []const u32,
            counts: []u32,
            failed: *ssa.jobs.First(anyerror),

            fn run(self: *@This(), idx: usize, ctx: *work_pool.WorkerCtx) void {
                if (self.failed.skips(idx)) return;
                const ci = self.ids[idx];
                var local = heap.ArenaAllocator.init(heap.smp_allocator);
                defer local.deinit();
                self.counts[idx] = rewriteCaller(
                    self.output.lane(ctx.worker_id),
                    local.allocator(),
                    &self.funcs[ci],
                    self.plans,
                ) catch |err| {
                    self.failed.put(ctx.worker_id, idx, err);
                    return;
                };
            }
        };
        var batch: CallerBatch = .{
            .output = .{ .child = a },
            .funcs = funcs,
            .plans = plans,
            .ids = affected_callers.items,
            .counts = counts,
            .failed = &failed,
        };
        team.?.parallelFor(affected_callers.items.len, &batch, CallerBatch.run);
        try failed.check();
        for (affected_callers.items, counts) |ci, rewritten| {
            if (rewritten != 0) {
                stats.call_sites_rewritten += rewritten;
                dirty[ci] = true;
                if (effects_dirty) |ed| {
                    if (ci < ed.len) {
                        ed[ci] = true;
                    }
                }
            }
        }
    } else {
        for (affected_callers.items) |ci| {
            const rewritten = try rewriteCaller(a, s, &funcs[ci], plans);
            if (rewritten != 0) {
                stats.call_sites_rewritten += rewritten;
                dirty[ci] = true;
                if (effects_dirty) |ed| {
                    if (ci < ed.len) {
                        ed[ci] = true;
                    }
                }
            }
        }
    }

    // Rewrite modified callees' bodies and physical signatures.
    if (team != null and changed_callees.items.len >= 8) {
        var failed = try ssa.jobs.First(anyerror).init(s, team);
        const CalleeBatch = struct {
            output: ssa.jobs.Output,
            funcs: []Function,
            plans: []const FnPlan,
            ids: []const u32,
            failed: *ssa.jobs.First(anyerror),

            fn run(self: *@This(), idx: usize, ctx: *work_pool.WorkerCtx) void {
                if (self.failed.skips(idx)) return;
                const id = self.ids[idx];
                var local = heap.ArenaAllocator.init(heap.smp_allocator);
                defer local.deinit();
                rewriteCallee(
                    self.output.lane(ctx.worker_id),
                    local.allocator(),
                    &self.funcs[id],
                    &self.plans[id],
                ) catch |err| {
                    self.failed.put(ctx.worker_id, idx, err);
                    return;
                };
            }
        };
        var batch: CalleeBatch = .{
            .output = .{ .child = a },
            .funcs = funcs,
            .plans = plans,
            .ids = changed_callees.items,
            .failed = &failed,
        };
        team.?.parallelFor(changed_callees.items.len, &batch, CalleeBatch.run);
        try failed.check();
    } else {
        for (changed_callees.items) |id| {
            try rewriteCallee(a, s, &funcs[id], &plans[id]);
        }
    }
    for (changed_callees.items) |id| {
        dirty[id] = true;
        if (effects_dirty) |ed| {
            if (id < ed.len) {
                ed[id] = true;
            }
        }
    }
    return stats;
}

fn recordPlanStats(stats: *Stats, plan: *const FnPlan) void {
    stats.functions_changed += 1;
    for (plan.params[0..plan.param_count]) |act| switch (act) {
        .keep, .sret_promote => {},
        .dead => stats.dead_params += 1,
        .constant => stats.const_params += 1,
        .promote => |spec| {
            stats.promoted_params += 1;
            stats.promoted_fields += spec.count;
        },
    };
    switch (plan.ret) {
        .keep => {},
        .drop_scalar => stats.dropped_returns += 1,
        .sret_to_scalar => stats.sret_to_scalar += 1,
        .sret_to_pair => stats.sret_to_pair += 1,
    }
}

fn analyzeCallee(
    s: A,
    module: *const Module,
    callees: ssa.CalleeFacts,
    caller_slots: *const CallerSlots,
    result_used: bool,
    result_witness: u32,
    id: usize,
    sites: []const CallSite,
    witnesses: ?*CalleeWitnesses,
) !FnPlan {
    const f = &module.functions.items[id];
    var plan: FnPlan = .{ .param_count = f.param_count };
    const used_mask = computeUsedParams(f);

    var live_params: u8 = 0;
    for (0..f.param_count) |p| {
        const bit = @as(u32, 1) << @intCast(p);
        if (used_mask & bit == 0) {
            plan.params[p] = .dead;
            plan.changed = true;
            continue;
        }
        if (f.param_types[p].isInt()) {
            var b1: u32 = NONE;
            var b2: u32 = NONE;
            if (findUniformConstant(module, id, p, f.param_types[p], sites, &b1, &b2)) |val| {
                plan.params[p] = .{ .constant = val };
                plan.changed = true;
                continue;
            }
            if (witnesses) |w| {
                w.add(b1);
                if (b2 != NONE) w.add(b2);
            }
        }
        live_params += 1;
    }

    // Trace each candidate pointer parameter's derived offsets at most once across out-param and arg-promote checks.
    var param_offsets: [ssa.MAX_PARAMS]?[]const DerivedOffset = @splat(null);
    const getOffsets = struct {
        fn get(
            alloc: A,
            func: *const Function,
            cache: *[ssa.MAX_PARAMS]?[]const DerivedOffset,
            p: usize,
        ) ![]const DerivedOffset {
            if (cache[p]) |existing| return existing;
            const computed = try traceParamOffsets(alloc, func, p);
            cache[p] = computed;
            return computed;
        }
    }.get;

    // Check write-only out-pointer (`sret` or `&mut Out`) promotion on any `.ptr`/`.u64` parameter.
    if (f.ret_type == .void and !f.attrs.noreturn_ and mem.findScalar(Op, f.insts.items(.op), .ret) != null) {
        for (0..f.param_count) |p| {
            if (plan.params[p] != .keep or !isPtrWord(f.param_types[p])) continue;
            const offsets = try getOffsets(s, f, &param_offsets, p);
            var blocker: u32 = NONE;
            const spec = (try analyzeOutParam(module, callees, caller_slots, id, p, offsets, sites, &blocker)) orelse {
                if (witnesses) |w| w.add(blocker);
                continue;
            };
            plan.params[p] = .{ .sret_promote = spec };
            plan.sret_param = @intCast(p);
            plan.sret_zero_mask = spec.zero_mask;
            plan.ret = if (spec.count == 1)
                .{ .sret_to_scalar = spec.fields[0] }
            else
                .{ .sret_to_pair = spec.fields };
            plan.changed = true;
            live_params -= 1;
            break;
        }
    }

    // Check unused scalar return elimination.
    if (plan.ret == .keep and f.ret_type != .void and !f.ret_type.isPair()) {
        if (!result_used) {
            plan.ret = .drop_scalar;
            plan.changed = true;
        } else if (witnesses) |w| {
            w.add(result_witness);
        }
    }

    // Check read-only by-reference aggregate argument promotion.
    for (0..f.param_count) |p| {
        if (plan.params[p] != .keep or !isPtrWord(f.param_types[p])) continue;
        const offsets = try getOffsets(s, f, &param_offsets, p);
        var blocker: u32 = NONE;
        const spec = (try analyzeArgPromote(module, callees, caller_slots, id, p, offsets, sites, &blocker)) orelse {
            if (witnesses) |w| w.add(blocker);
            continue;
        };
        const delta: u8 = spec.count - 1;
        if (delta != 0 and @as(u16, live_params) + delta > max_register_params) continue;
        if (@as(u16, live_params) + delta > ssa.MAX_PARAMS) continue;
        plan.params[p] = .{ .promote = spec };
        live_params += delta;
        plan.changed = true;
    }

    return plan;
}

fn isPtrWord(ty: IrType) bool {
    return ty == .ptr or ty == .u64;
}

fn computeUsedParams(f: *const Function) u32 {
    const ops = f.insts.items(.op);
    const auxs = f.insts.items(.aux);
    var mask: u32 = 0;
    for (ops, 0..) |op, i| {
        if (op == .nop) continue;
        var inputs = f.operands(i);
        while (inputs.next()) |u| {
            if (u.value < ops.len and ops[u.value] == .param and auxs[u.value] < ssa.MAX_PARAMS) {
                mask |= @as(u32, 1) << @intCast(auxs[u.value]);
            }
        }
    }
    return mask;
}

fn findUniformConstant(
    module: *const Module,
    callee_id: usize,
    param: usize,
    param_ty: IrType,
    sites: []const CallSite,
    blocker1: *u32,
    blocker2: *u32,
) ?u64 {
    const funcs = module.functions.items;
    var value: ?u64 = null;
    var first_caller: u32 = NONE;
    for (sites) |site| {
        const caller = &funcs[site.caller];
        const arg = caller.physicalArgs(site.inst)[param];
        const orig = caller.original(arg);
        const inst = caller.insts.get(orig);
        if (site.caller == callee_id and inst.op == .param and inst.aux == param) continue;
        if (inst.op != .const_u64 or inst.ty != param_ty) {
            blocker1.* = site.caller;
            blocker2.* = NONE;
            return null;
        }
        const v = inst.constVal();
        if (value) |prev| {
            if (prev != v) {
                blocker1.* = first_caller;
                blocker2.* = site.caller;
                return null;
            }
        } else {
            value = v;
            first_caller = site.caller;
        }
    }
    if (value == null) blocker1.* = AbiHook.self_blocked;
    return value;
}

const DerivedOffset = struct {
    valid: bool = false,
    offset: u64 = 0,
};

/// Traces every instruction in `f` derived exclusively from `.param(param)` via constant-offset
/// pointer arithmetic (`copy`, `reinterpret`, `add`, `sub`, `gep`).
fn traceParamOffsets(s: A, f: *const Function, param: usize) ![]DerivedOffset {
    const n = f.insts.len;
    const offsets = try s.alloc(DerivedOffset, n);
    @memset(offsets, .{});
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const auxs = f.insts.items(.aux);
    var cands: ArrayListUnmanaged(u32) = .empty;
    for (ops, tys, auxs, 0..) |op, ty, aux, i| {
        if (op == .param and aux == param) {
            offsets[i] = .{ .valid = true, .offset = 0 };
        } else if (isPtrWord(ty)) {
            switch (op) {
                .copy, .reinterpret, .add, .sub, .gep => try cands.append(s, @intCast(i)),
                else => {},
            }
        }
    }
    for (0..max_trace_rounds) |_| {
        var changed = false;
        for (cands.items) |i| {
            if (offsets[i].valid) continue;
            const inst = f.insts.get(i);
            const next = stepOffset(f, ops, offsets, inst) orelse continue;
            offsets[i] = .{ .valid = true, .offset = next };
            changed = true;
        }
        if (!changed) break;
    }
    return offsets;
}

fn stepOffset(f: *const Function, ops: []const Op, offsets: []const DerivedOffset, inst: Inst) ?u64 {
    const n = ops.len;
    return switch (inst.op) {
        .copy, .reinterpret => if (inst.lhs < n and offsets[inst.lhs].valid) offsets[inst.lhs].offset else null,
        .add => if (inst.lhs < n and offsets[inst.lhs].valid and inst.rhs < n and ops[inst.rhs] == .const_u64)
            math.add(u64, offsets[inst.lhs].offset, f.constValueAt(inst.rhs)) catch null
        else if (inst.rhs < n and offsets[inst.rhs].valid and inst.lhs < n and ops[inst.lhs] == .const_u64)
            math.add(u64, offsets[inst.rhs].offset, f.constValueAt(inst.lhs)) catch null
        else
            null,
        .sub => if (inst.lhs < n and offsets[inst.lhs].valid and inst.rhs < n and ops[inst.rhs] == .const_u64)
            math.sub(u64, offsets[inst.lhs].offset, f.constValueAt(inst.rhs)) catch null
        else
            null,
        .gep => if (inst.lhs < n and offsets[inst.lhs].valid and inst.rhs < n and ops[inst.rhs] == .const_u64) blk: {
            const delta = math.mul(u64, f.constValueAt(inst.rhs), inst.aux) catch break :blk null;
            break :blk math.add(u64, offsets[inst.lhs].offset, delta) catch null;
        } else null,
        else => null,
    };
}

fn isScalarLoadOp(op: Op) bool {
    return op == .load8 or op == .load16 or op == .load32 or op == .load64;
}

fn isScalarStoreOp(op: Op) bool {
    return op == .store8 or op == .store16 or op == .store32 or op == .store64;
}

fn isPureNonFaulting(op: Op) bool {
    return switch (op) {
        .nop, .param, .const_u64, .copy, .reinterpret, .select, .gep, .str_ptr, .global_addr, .stack_alloc => true,
        .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .bit_and, .bit_or, .bit_xor => true,
        .shl, .lsr, .asr, .ror, .ror32, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => true,
        .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .fneg, .fsqrt => true,
        .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .float_resize => true,
        else => false,
    };
}

fn promotableLoadType(ty: IrType) bool {
    return ty == .u64 or ty == .ptr or ty == .u32 or ty == .u8 or ty == .f32 or ty == .f64;
}

fn addPromotedField(spec: *PromoteSpec, off: u32, width: u8, ty: IrType) bool {
    for (spec.fields[0..spec.count]) |*existing| {
        if (existing.offset == off and existing.width == width) {
            if (existing.ty == ty) return true;
            if (isPtrWord(existing.ty) and isPtrWord(ty)) {
                existing.ty = .u64;
                return true;
            }
            return false;
        }
    }
    if (spec.count == max_promoted_fields) return false;
    spec.fields[spec.count] = .{ .offset = off, .width = width, .ty = ty };
    spec.count += 1;
    return true;
}

fn paramBorrowProof(f: *const Function, param: usize) struct { frozen: bool, made: bool, min_whole: u64 } {
    var found = false;
    var frozen = true;
    var made = true;
    var min_whole: u64 = math.maxInt(u64);
    for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, aux, i| {
        if (op != .param or aux != param) continue;
        found = true;
        const proof = f.borrow(@intCast(i)) orelse {
            return .{ .frozen = false, .made = false, .min_whole = 0 };
        };
        frozen = frozen and proof.frozen;
        made = made and proof.made;
        min_whole = @min(min_whole, proof.whole());
    }
    if (!found) return .{ .frozen = false, .made = false, .min_whole = 0 };
    return .{ .frozen = frozen, .made = made, .min_whole = min_whole };
}

fn analyzeArgPromote(
    module: *const Module,
    callees: ssa.CalleeFacts,
    caller_slots: *const CallerSlots,
    id: usize,
    param: usize,
    offsets: []const DerivedOffset,
    sites: []const CallSite,
    blocker: *u32,
) !?PromoteSpec {
    const f = &module.functions.items[id];
    var spec: PromoteSpec = .{};
    var max_end: u64 = 0;

    const ops = f.insts.items(.op);
    for (0..ops.len) |i| {
        if (ops[i] == .nop or offsets[i].valid) continue;
        if (!usesAnyDerived(f, i, offsets)) continue;
        const inst = f.insts.get(i);
        if (!isScalarLoadOp(inst.op) or !offsets[inst.lhs].valid) {
            blocker.* = AbiHook.self_blocked;
            return null;
        }
        if (!promotableLoadType(inst.ty)) {
            blocker.* = AbiHook.self_blocked;
            return null;
        }
        const total = math.add(u64, offsets[inst.lhs].offset, inst.rhs) catch {
            blocker.* = AbiHook.self_blocked;
            return null;
        };
        const w = inst.op.accessWidth();
        if (total > max_field_end or w > max_field_end - total) {
            blocker.* = AbiHook.self_blocked;
            return null;
        }
        max_end = @max(max_end, total + w);
        if (!addPromotedField(&spec, @intCast(total), w, inst.ty)) {
            blocker.* = AbiHook.self_blocked;
            return null;
        }
    }
    if (spec.count == 0) {
        blocker.* = AbiHook.self_blocked;
        return null;
    }
    sortFields(spec.fields[0..spec.count]);

    const borrow = paramBorrowProof(f, param);
    const exclusive = (f.param_noalias_mask >> @intCast(param)) & 1 != 0;
    const callee_no_alias = callees[id].readonly or exclusive or borrow.frozen;
    const entry_safe = borrow.min_whole >= max_end or entryLoadsAllFields(f, offsets, &spec);

    var any_local_slot = false;
    for (sites) |site| {
        const caller = &module.functions.items[site.caller];
        const arg = caller.physicalArgs(site.inst)[param];
        const arg_kind = callerArgSafety(caller, site.caller, site.inst, param, arg, max_end, caller_slots);
        if (arg_kind == .local_private or arg_kind == .rodata) any_local_slot = true;
        if (!callee_no_alias and arg_kind != .local_private and arg_kind != .rodata) {
            blocker.* = site.caller;
            return null;
        }
        if (!entry_safe and arg_kind == .unknown) {
            blocker.* = site.caller;
            return null;
        }
    }

    if (spec.count > 1 and !any_local_slot and sites.len > 4 and f.blocks.items.len <= 1) {
        blocker.* = NONE;
        return null;
    }
    return spec;
}

fn usesAnyDerived(f: *const Function, i: usize, offsets: []const DerivedOffset) bool {
    var inputs = f.operands(i);
    while (inputs.next()) |u| {
        if (u.value < offsets.len and offsets[u.value].valid) return true;
    }
    return false;
}

const CallerArgKind = enum { unknown, deref_only, rodata, local_private };

fn callerArgSafety(
    caller: *const Function,
    caller_id: u32,
    site: u32,
    param: usize,
    arg: Id,
    need_bytes: u64,
    caller_slots: *const CallerSlots,
) CallerArgKind {
    const place = Place.of(caller, arg, true);
    if (!place.known or place.from >= caller.insts.len) return .unknown;
    const root = caller.insts.get(place.from);
    switch (root.op) {
        .str_ptr => {
            if (place.at <= root.rhs and need_bytes <= root.rhs - place.at) return .rodata;
            return .unknown;
        },
        .stack_alloc => {
            if (place.at > root.lhs or need_bytes > root.lhs - place.at) return .unknown;
            if (caller.insts.len <= max_caller_alias_scan and
                !caller_slots.isEscaped(caller_id, place.from) and
                slotDistinctAtCall(caller, site, param, place.from))
            {
                return .local_private;
            }
            return .deref_only;
        },
        .param => {
            const proof = caller.borrow(place.from) orelse return .unknown;
            const whole = proof.whole();
            if (place.at <= whole and need_bytes <= whole - place.at) return .deref_only;
            return .unknown;
        },
        else => return .unknown,
    }
}

fn slotDistinctAtCall(caller: *const Function, site: u32, param: usize, slot: Id) bool {
    const phys = caller.physicalArgs(site);
    for (phys, 0..) |other, k| {
        if (k == param) continue;
        if (Place.of(caller, other, true).from == slot) return false;
    }
    return true;
}

/// True when every field of `spec` is unconditionally loaded in entry block 0 before any
/// potentially trapping, unwinding, or side-effecting instruction.
fn entryLoadsAllFields(f: *const Function, offsets: []const DerivedOffset, spec: *const PromoteSpec) bool {
    const b0 = f.blocks.items[0];
    var loaded_mask: u8 = 0;
    const want_mask: u8 = (@as(u8, 1) << @intCast(spec.count)) - 1;
    for (b0.inst_start + 1..b0.inst_end) |i| {
        const inst = f.insts.get(i);
        if (isScalarLoadOp(inst.op) and inst.lhs < offsets.len and offsets[inst.lhs].valid) {
            const total = math.add(u64, offsets[inst.lhs].offset, inst.rhs) catch return false;
            const w = inst.op.accessWidth();
            for (spec.fields[0..spec.count], 0..) |field, fi| {
                if (field.offset == total and field.width == w) loaded_mask |= @as(u8, 1) << @intCast(fi);
            }
            if (loaded_mask == want_mask) return true;
            continue;
        }
        if (!isPureNonFaulting(inst.op)) return false;
    }
    return loaded_mask == want_mask;
}

fn sortFields(fields: []FieldSpec) void {
    for (1..fields.len) |i| {
        const key = fields[i];
        var j = i;
        while (j > 0 and (fields[j - 1].offset > key.offset or
            (fields[j - 1].offset == key.offset and fields[j - 1].width > key.width))) : (j -= 1)
        {
            fields[j] = fields[j - 1];
        }
        fields[j] = key;
    }
}

fn analyzeOutParam(
    module: *const Module,
    callees: ssa.CalleeFacts,
    caller_slots: *const CallerSlots,
    id: usize,
    param: usize,
    offsets: []const DerivedOffset,
    sites: []const CallSite,
    blocker: *u32,
) !?SretSpec {
    const f = &module.functions.items[id];
    var spec: SretSpec = .{};
    var max_end: u64 = 0;

    const ops = f.insts.items(.op);
    for (0..ops.len) |i| {
        if (ops[i] == .nop or offsets[i].valid) continue;
        if (!usesAnyDerived(f, i, offsets)) continue;
        const inst = f.insts.get(i);
        if (!isScalarStoreOp(inst.op) or !offsets[inst.lhs].valid or offsets[inst.rhs].valid) {
            blocker.* = AbiHook.self_blocked;
            return null;
        }
        const total = math.add(u64, offsets[inst.lhs].offset, inst.aux) catch {
            blocker.* = AbiHook.self_blocked;
            return null;
        };
        const w = inst.op.accessWidth();
        if (total > max_field_end or w > max_field_end - total) {
            blocker.* = AbiHook.self_blocked;
            return null;
        }
        max_end = @max(max_end, total + w);
        if (!addSretField(&spec, @intCast(total), w)) {
            blocker.* = AbiHook.self_blocked;
            return null;
        }
    }
    if (spec.count == 0) {
        blocker.* = AbiHook.self_blocked;
        return null;
    }
    sortFields(spec.fields[0..spec.count]);
    if (spec.count == 2 and spec.fields[0].offset + spec.fields[0].width > spec.fields[1].offset) {
        blocker.* = AbiHook.self_blocked;
        return null;
    }

    // Soundness for aliasing, unwritten fields & unwinding:
    // - `Borrow.made` (`exclusive` return place): caller storage is uninitialized and unread on unwind.
    // - Otherwise require every returning block to write every field, and either `nounwind` OR
    //   all writes happen strictly after the last potentially faulting/unwinding/memory op before `ret`.
    const borrow = paramBorrowProof(f, param);
    const exclusive = (f.param_noalias_mask >> @intCast(param)) & 1 != 0;
    const is_made = exclusive and borrow.made and borrow.min_whole >= max_end;
    const all_written = if (callees[id].nounwind)
        allRetBlocksWriteAllFields(f, offsets, &spec)
    else
        lateWriteOnlyBeforeRet(f, offsets, &spec);
    if (!is_made and !all_written) {
        blocker.* = AbiHook.self_blocked;
        return null;
    }
    spec.zero_mask = 0;
    for (spec.fields[0..spec.count], 0..) |field, fi| {
        if (!all_written or field.width < 8) spec.zero_mask |= @as(u2, 1) << @intCast(fi);
    }

    for (sites) |site| {
        const caller = &module.functions.items[site.caller];
        if (!exclusive) {
            const arg = caller.physicalArgs(site.inst)[param];
            if (callerArgSafety(caller, site.caller, site.inst, param, arg, max_end, caller_slots) != .local_private) {
                blocker.* = site.caller;
                return null;
            }
        }
        if (caller.unwinds(site.inst)) {
            const normal = caller.insts.items(.aux)[site.inst + 1];
            if (normal == 0 or normal >= caller.blocks.items.len or caller.predsOf(normal).len != 1) {
                blocker.* = site.caller;
                return null;
            }
        }
    }
    return spec;
}

fn addSretField(spec: *SretSpec, off: u32, width: u8) bool {
    for (spec.fields[0..spec.count]) |existing| {
        if (existing.offset == off and existing.width == width) return true;
        if (off < existing.offset + existing.width and existing.offset < off + width) return false;
    }
    if (spec.count == 2) return false;
    spec.fields[spec.count] = .{ .offset = off, .width = width, .ty = .u64 };
    spec.count += 1;
    return true;
}

fn allRetBlocksWriteAllFields(f: *const Function, offsets: []const DerivedOffset, spec: *const SretSpec) bool {
    const want: u8 = (@as(u8, 1) << @intCast(spec.count)) - 1;
    const entry_mask = blockWrittenMask(f, 0, offsets, spec);
    if (entry_mask == want) return true;
    for (f.blocks.items, 0..) |blk, bi| {
        if (f.insts.items(.op)[blk.inst_end - 1] != .ret) continue;
        if ((entry_mask | blockWrittenMask(f, bi, offsets, spec)) != want) return false;
    }
    return true;
}

fn lateWriteOnlyBeforeRet(f: *const Function, offsets: []const DerivedOffset, spec: *const SretSpec) bool {
    const want: u8 = (@as(u8, 1) << @intCast(spec.count)) - 1;
    for (f.blocks.items) |blk| {
        const is_ret = f.insts.items(.op)[blk.inst_end - 1] == .ret;
        var seen_store = false;
        var mask: u8 = 0;
        for (blk.inst_start + 1..blk.inst_end) |i| {
            const inst = f.insts.get(i);
            if (isScalarStoreOp(inst.op) and inst.lhs < offsets.len and offsets[inst.lhs].valid) {
                if (!is_ret) return false;
                seen_store = true;
                const total = math.add(u64, offsets[inst.lhs].offset, inst.aux) catch return false;
                const w = inst.op.accessWidth();
                for (spec.fields[0..spec.count], 0..) |field, fi| {
                    if (field.offset == total and field.width == w) mask |= @as(u8, 1) << @intCast(fi);
                }
                continue;
            }
            if (seen_store and inst.op != .ret and !isPureNonFaulting(inst.op)) return false;
        }
        if (is_ret and mask != want) return false;
    }
    return true;
}

fn blockWrittenMask(f: *const Function, bi: usize, offsets: []const DerivedOffset, spec: *const SretSpec) u8 {
    const blk = f.blocks.items[bi];
    var mask: u8 = 0;
    for (blk.inst_start + 1..blk.inst_end) |i| {
        const inst = f.insts.get(i);
        if (!isScalarStoreOp(inst.op) or inst.lhs >= offsets.len or !offsets[inst.lhs].valid) continue;
        const total = math.add(u64, offsets[inst.lhs].offset, inst.aux) catch continue;
        const w = inst.op.accessWidth();
        for (spec.fields[0..spec.count], 0..) |field, fi| {
            if (field.offset == total and field.width == w) mask |= @as(u8, 1) << @intCast(fi);
        }
    }
    return mask;
}

fn loadOpFor(width: u8) Op {
    return switch (width) {
        1 => .load8,
        2 => .load16,
        4 => .load32,
        8 => .load64,
        else => unreachable,
    };
}

fn rewriteCaller(a: A, scratch: A, caller: *Function, plans: []const FnPlan) !u32 {
    const n = caller.insts.len;
    const ops = caller.insts.items(.op);
    const auxs = caller.insts.items(.aux);

    var modified_calls: u32 = 0;
    for (ops, auxs) |op, target| {
        if (op == .call and target < plans.len and plans[target].changed) modified_calls += 1;
    }
    if (modified_calls == 0) return 0;

    const post_sret = try scratch.alloc(Id, n);
    @memset(post_sret, NONE);
    const pair_slots = try scratch.alloc(Id, n);
    @memset(pair_slots, NONE);
    const sret_dsts = try scratch.alloc(Id, n);
    @memset(sret_dsts, NONE);

    var has_pair_sret = false;
    for (ops, auxs, 0..) |op, target, i| {
        if (op != .call or target >= plans.len or !plans[target].changed) continue;
        const fp = &plans[target];
        switch (fp.ret) {
            .sret_to_scalar, .sret_to_pair => {
                assert(fp.sret_param < fp.param_count);
                sret_dsts[i] = caller.physicalArgs(i)[fp.sret_param];
                const after: Id = if (caller.unwinds(i))
                    caller.bodyOf(caller.insts.items(.aux)[i + 1])
                else
                    @intCast(i + 1);
                assert(post_sret[after] == NONE);
                post_sret[after] = @intCast(i);
                if (fp.ret == .sret_to_pair) has_pair_sret = true;
            },
            else => {},
        }
    }

    var plan = Plan{ .a = scratch, .base = n };
    defer plan.deinit();
    const top = caller.top();
    var new_args_buf: [ssa.MAX_PARAMS + 1]Id = undefined;

    for (0..n) |i| {
        const at: Id = @intCast(i);
        const start = plan.code.items.len;

        if (at == top and has_pair_sret) {
            for (ops, auxs, 0..) |op, target, site| {
                if (op == .call and target < plans.len and plans[target].ret == .sret_to_pair) {
                    pair_slots[site] = try plan.emit(.{ .op = .stack_alloc, .ty = .ptr, .lhs = 16, .rhs = 16 });
                }
            }
        }
        if (post_sret[i] != NONE) {
            try emitPostSretStores(
                &plan,
                &plans[auxs[post_sret[i]]],
                post_sret[i],
                sret_dsts[post_sret[i]],
                pair_slots[post_sret[i]],
            );
        }
        if (ops[i] == .call and auxs[i] < plans.len and plans[auxs[i]].changed) {
            try rewriteCallSite(a, caller, i, &plans[auxs[i]], pair_slots[i], &plan, &new_args_buf);
        }
        if (plan.code.items.len != start) try plan.stage(at, .insert);
    }

    if (plan.edits.items.len != 0) {
        plan.direct = false;
        _ = try plan.commit(a, caller);
    }
    return modified_calls;
}

fn emitPostSretStores(plan: *Plan, fp: *const FnPlan, site: Id, dst: Id, pair_slot: Id) !void {
    switch (fp.ret) {
        .sret_to_scalar => |field| {
            _ = try plan.emit(.{
                .op = mem2reg.storeOp(field.width),
                .ty = .void,
                .lhs = dst,
                .rhs = site,
                .aux = field.offset,
            });
        },
        .sret_to_pair => |fields| {
            assert(pair_slot != NONE);
            for (fields, 0..) |field, fi| {
                const word = try plan.emit(.{
                    .op = .load64,
                    .ty = .u64,
                    .lhs = pair_slot,
                    .rhs = @intCast(fi * 8),
                });
                _ = try plan.emit(.{
                    .op = mem2reg.storeOp(field.width),
                    .ty = .void,
                    .lhs = dst,
                    .rhs = word,
                    .aux = field.offset,
                });
            }
        },
        else => unreachable,
    }
}

fn rewriteCallSite(
    a: A,
    caller: *Function,
    site: usize,
    fp: *const FnPlan,
    pair_slot: Id,
    plan: *Plan,
    out_buf: *[ssa.MAX_PARAMS + 1]Id,
) !void {
    const old_all = caller.callArgsOf(site);
    const old_pair = caller.insts.items(.ty)[site].isPair();
    const old_phys = old_all[@intFromBool(old_pair)..];
    var out_len: usize = 0;

    if (old_pair) {
        out_buf[out_len] = old_all[0];
        out_len += 1;
    } else if (fp.ret == .sret_to_pair) {
        assert(pair_slot != NONE);
        out_buf[out_len] = pair_slot;
        out_len += 1;
    }

    for (fp.params[0..fp.param_count], 0..) |act, p| switch (act) {
        .keep => {
            out_buf[out_len] = old_phys[p];
            out_len += 1;
        },
        .dead, .constant, .sret_promote => {},
        .promote => |spec| {
            for (spec.fields[0..spec.count]) |field| {
                const loaded = try plan.emit(.{
                    .op = loadOpFor(field.width),
                    .ty = field.ty,
                    .lhs = old_phys[p],
                    .rhs = field.offset,
                });
                out_buf[out_len] = loaded;
                out_len += 1;
            }
        },
    };

    const new_start: u32 = @intCast(caller.call_args.items.len);
    try caller.call_args.appendSlice(a, out_buf[0..out_len]);
    caller.insts.items(.lhs)[site] = new_start;
    caller.insts.items(.rhs)[site] = @intCast(out_len);
    switch (fp.ret) {
        .keep => {},
        .drop_scalar => caller.insts.items(.ty)[site] = .void,
        .sret_to_scalar => caller.insts.items(.ty)[site] = .u64,
        .sret_to_pair => caller.insts.items(.ty)[site] = .pair64,
    }
}

const LoadRewrite = struct {
    param: u8 = 255,
    field: u8 = 0,
};

const SignatureLayout = struct {
    new_idx: [ssa.MAX_PARAMS]u8 = @splat(255),
    promoted_idx: [ssa.MAX_PARAMS][max_promoted_fields]u8 = @splat(@splat(255)),
    new_types: [ssa.MAX_PARAMS]IrType = @splat(.void),
    new_count: u8 = 0,
    new_noalias: u32 = 0,

    fn compute(f: *const Function, fp: *const FnPlan) SignatureLayout {
        var out: SignatureLayout = .{};
        for (fp.params[0..fp.param_count], 0..) |act, p| switch (act) {
            .keep => {
                out.new_idx[p] = out.new_count;
                out.new_types[out.new_count] = f.param_types[p];
                if ((f.param_noalias_mask >> @intCast(p)) & 1 != 0) {
                    out.new_noalias |= @as(u32, 1) << @intCast(out.new_count);
                }
                out.new_count += 1;
            },
            .dead, .constant, .sret_promote => {},
            .promote => |spec| {
                for (spec.fields[0..spec.count], 0..) |field, fi| {
                    out.promoted_idx[p][fi] = out.new_count;
                    out.new_types[out.new_count] = field.ty;
                    out.new_count += 1;
                }
            },
        };
        assert(out.new_count <= ssa.MAX_PARAMS);
        return out;
    }
};

fn buildCalleeMaps(
    scratch: A,
    f: *const Function,
    fp: *const FnPlan,
) !struct { loads: []LoadRewrite, srets: []u8 } {
    const n = f.insts.len;
    const load_map = try scratch.alloc(LoadRewrite, n);
    @memset(load_map, .{});
    for (fp.params[0..fp.param_count], 0..) |act, p| {
        if (act != .promote) continue;
        const spec = act.promote;
        const offsets = try traceParamOffsets(scratch, f, p);
        for (0..n) |i| {
            const inst = f.insts.get(i);
            if (!isScalarLoadOp(inst.op) or inst.lhs >= n or !offsets[inst.lhs].valid) continue;
            const total = math.add(u64, offsets[inst.lhs].offset, inst.rhs) catch unreachable;
            const w = inst.op.accessWidth();
            for (spec.fields[0..spec.count], 0..) |field, fi| {
                if (field.offset == total and field.width == w) {
                    load_map[i] = .{ .param = @intCast(p), .field = @intCast(fi) };
                    break;
                }
            } else unreachable;
        }
    }

    const sret_map = try scratch.alloc(u8, n);
    @memset(sret_map, 255);
    if (fp.sret_param < fp.param_count) {
        const spec = fp.params[fp.sret_param].sret_promote;
        const offsets = try traceParamOffsets(scratch, f, fp.sret_param);
        for (0..n) |i| {
            const inst = f.insts.get(i);
            if (!isScalarStoreOp(inst.op) or inst.lhs >= n or !offsets[inst.lhs].valid) continue;
            const total = math.add(u64, offsets[inst.lhs].offset, inst.aux) catch unreachable;
            const w = inst.op.accessWidth();
            for (spec.fields[0..spec.count], 0..) |field, fi| {
                if (field.offset == total and field.width == w) {
                    sret_map[i] = @intCast(fi);
                    break;
                }
            } else unreachable;
        }
    }
    return .{ .loads = load_map, .srets = sret_map };
}

fn rewriteCallee(a: A, scratch: A, f: *Function, fp: *const FnPlan) !void {
    const n = f.insts.len;
    const layout = SignatureLayout.compute(f, fp);
    const maps = try buildCalleeMaps(scratch, f, fp);

    var plan = Plan{ .a = scratch, .base = n };
    defer plan.deinit();
    var promoted_vals: [ssa.MAX_PARAMS][max_promoted_fields]Id = @splat(@splat(NONE));
    var sret_tmp: Id = NONE;
    const top = f.top();

    for (0..n) |i| {
        const at: Id = @intCast(i);
        const start = plan.code.items.len;

        if (at == top) {
            sret_tmp = try emitCalleeEntry(&plan, fp, &layout, &promoted_vals);
        }
        const inst = f.insts.get(i);
        if (inst.op == .ret) try rewriteCalleeRet(f, i, fp, sret_tmp, &plan);
        if (plan.code.items.len != start) try plan.stage(at, .insert);

        if (inst.op == .param and inst.aux < fp.param_count) {
            rewriteCalleeParam(f, i, inst, fp, &layout);
            continue;
        }
        if (maps.loads[i].param != 255) {
            const lr = maps.loads[i];
            const val = promoted_vals[lr.param][lr.field];
            assert(val != NONE);
            if (inst.ty == fp.params[lr.param].promote.fields[lr.field].ty) {
                try plan.replace(at, val);
            } else {
                _ = try plan.emit(.{ .op = .reinterpret, .ty = inst.ty, .lhs = val });
                try plan.stage(at, .replace);
            }
            continue;
        }
        if (maps.srets[i] != 255) {
            assert(sret_tmp != NONE);
            var store = inst;
            store.lhs = sret_tmp;
            store.aux = @as(u32, maps.srets[i]) * 8;
            _ = try plan.emit(store);
            try plan.stage(at, .replace);
        }
    }

    f.param_count = layout.new_count;
    f.param_types = layout.new_types;
    f.param_noalias_mask = layout.new_noalias;
    switch (fp.ret) {
        .keep => {},
        .drop_scalar => f.ret_type = .void,
        .sret_to_scalar => f.ret_type = .u64,
        .sret_to_pair => f.ret_type = .pair64,
    }

    if (plan.edits.items.len != 0) {
        plan.direct = false;
        _ = try plan.commit(a, f);
    }
}

fn emitCalleeEntry(
    plan: *Plan,
    fp: *const FnPlan,
    layout: *const SignatureLayout,
    promoted_vals: *[ssa.MAX_PARAMS][max_promoted_fields]Id,
) !Id {
    for (fp.params[0..fp.param_count], 0..) |act, p| {
        if (act != .promote) continue;
        for (act.promote.fields[0..act.promote.count], 0..) |field, fi| {
            promoted_vals[p][fi] = try plan.emit(.{
                .op = .param,
                .ty = field.ty,
                .aux = layout.promoted_idx[p][fi],
            });
        }
    }
    return switch (fp.ret) {
        .sret_to_scalar => blk: {
            const tmp = try plan.emit(.{ .op = .stack_alloc, .ty = .ptr, .lhs = 8, .rhs = 8 });
            if (fp.sret_zero_mask & 1 != 0) {
                const zero = try plan.emit(Inst.makeConst(.u64, 0));
                _ = try plan.emit(.{ .op = .store64, .ty = .void, .lhs = tmp, .rhs = zero, .aux = 0 });
            }
            break :blk tmp;
        },
        .sret_to_pair => blk: {
            const tmp = try plan.emit(.{ .op = .stack_alloc, .ty = .ptr, .lhs = 16, .rhs = 16 });
            if (fp.sret_zero_mask != 0) {
                const zero = try plan.emit(Inst.makeConst(.u64, 0));
                if (fp.sret_zero_mask & 1 != 0) {
                    _ = try plan.emit(.{ .op = .store64, .ty = .void, .lhs = tmp, .rhs = zero, .aux = 0 });
                }
                if (fp.sret_zero_mask & 2 != 0) {
                    _ = try plan.emit(.{ .op = .store64, .ty = .void, .lhs = tmp, .rhs = zero, .aux = 8 });
                }
            }
            break :blk tmp;
        },
        else => NONE,
    };
}

fn rewriteCalleeRet(f: *Function, i: usize, fp: *const FnPlan, sret_tmp: Id, plan: *Plan) !void {
    switch (fp.ret) {
        .keep => {},
        .drop_scalar => f.insts.items(.lhs)[i] = NONE,
        .sret_to_scalar => {
            assert(sret_tmp != NONE);
            f.insts.items(.lhs)[i] = try plan.emit(.{ .op = .load64, .ty = .u64, .lhs = sret_tmp, .rhs = 0 });
        },
        .sret_to_pair => {
            assert(sret_tmp != NONE);
            f.insts.items(.lhs)[i] = sret_tmp;
        },
    }
}

fn rewriteCalleeParam(f: *Function, i: usize, inst: Inst, fp: *const FnPlan, layout: *const SignatureLayout) void {
    const p = inst.aux;
    switch (fp.params[p]) {
        .keep => {
            var updated = inst;
            const np = layout.new_idx[p];
            updated.aux = np;
            if (ssa.Borrow.decode(updated)) |proof_val| {
                var proof = proof_val;
                proof.input = @intCast(np);
                if (proof.counted) {
                    const next_kept = p + 1 < fp.param_count and
                        fp.params[p + 1] == .keep and
                        layout.new_idx[p + 1] == np + 1;
                    if (!next_kept) {
                        proof.counted = false;
                        proof.bytes = 0;
                    }
                }
                updated.rhs = @bitCast(proof);
            }
            f.insts.set(i, updated);
        },
        .dead => f.insts.set(i, .{ .op = .nop, .ty = .void }),
        .constant => |val| f.insts.set(i, Inst.makeConst(inst.ty, val)),
        .promote, .sret_promote => f.insts.set(i, Inst.makeConst(inst.ty, 0)),
    }
}
