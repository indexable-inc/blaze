//! Bounded SSA Partial Evaluator & Finite-Domain Table Synthesis.
//!
//! General interprocedural partial evaluation over columnar SSA:
//! 1. Constant-argument call folding: evaluates any pure/readonly direct call
//!    whose arguments are compile-time constants, `rodata` slices, or loads from
//!    constant-initialized local stack slots, replacing the call with its exact
//!    constant result(s).
//! 2. Finite-domain call tabulation (Futamura projection): when a direct call's
//!    arguments depend only on constants, constant-initialized stack tables, and
//!    a single bounded integer `k in 0..K` (`2 <= K <= 16`), evaluates the callee
//!    across `0..K-1` and synthesizes arithmetic, a bitmask or a `rodata` lookup table.
//!
//! Strictly fuel-bounded and side-effect-checked: any trap, division by zero,
//! out-of-bounds access, external memory write, mutable global access, syscall,
//! or fuel exhaustion aborts cleanly and leaves the IR untouched.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Plan = @import("rewrite.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const work_pool = @import("../../fast/work_pool.zig");
const Allocator = std.mem.Allocator;
const Module = ssa.Module;
const Function = ssa.Function;
const Inst = ssa.Inst;
const Op = ssa.Op;
const IrType = ssa.IrType;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const mem = std.mem;
const heap = std.heap;
const math = std.math;

const max_domain: usize = 16;

const Interp = ssa.Interp;
const Val = Interp.Value;
const EvalError = Interp.Error;
const evalUnary = Interp.unary;

/// Identifies entry-block stack slots written ONLY by constant/rodata stores in block 0
/// and never modified or escaped anywhere else in `f`.
const EntryEnv = struct {
    interp: Interp,
    slot_vals: []Val,
    /// The last store to a slot. `interp` holds the slots as they are after it, so it says nothing of a load before it.
    last_store: ValueId = 0,

    fn build(a: Allocator, module: *const Module, f: *const Function) !EntryEnv {
        const n = f.insts.len;
        const slot_vals = try a.alloc(Val, n);
        @memset(slot_vals, .unknown);
        var env = EntryEnv{
            .interp = .init(a, module, .{}),
            .slot_vals = slot_vals,
        };
        if (f.blocks.items.len == 0) return env;
        const b0 = f.blocks.items[0];
        const ops = f.insts.items(.op);

        // Identify candidate stack_allocs in block 0 that are never stored to outside block 0
        // and never escape (only used by direct load/store/gep/copy or passed to readonly calls?
        // Be strictly conservative: only allow direct load/store/gep/copy!).
        var eligible = try Bitset.init(a, n);
        defer eligible.deinit(a);
        for (b0.inst_start + 1..b0.inst_end) |i| {
            if (ops[i] == .stack_alloc and f.insts.items(.aux)[i] == NONE and f.insts.items(.lhs)[i] <= 512) {
                eligible.set(i);
            }
        }
        // Track derived pointers (copy / gep / reinterpret / add) from candidate stack_allocs.
        const origin = try a.alloc(ValueId, n);
        defer a.free(origin);
        @memset(origin, NONE);
        for (0..n) |i| {
            if (eligible.get(i)) {
                origin[i] = @intCast(i);
            } else if ((ops[i] == .copy or ops[i] == .gep or ops[i] == .reinterpret) and f.insts.items(.lhs)[i] < i) {
                origin[i] = origin[f.insts.items(.lhs)[i]];
            } else if (ops[i] == .add) {
                const l = f.insts.items(.lhs)[i];
                const r = f.insts.items(.rhs)[i];
                if (l < i and origin[l] != NONE) {
                    origin[i] = origin[l];
                } else if (r < i and origin[r] != NONE) {
                    origin[i] = origin[r];
                }
            }
        }
        for (f.blocks.items, 0..) |blk, bi| {
            for (blk.inst_start + 1..blk.inst_end) |i| {
                const op = ops[i];
                var inputs = f.operands(i);
                while (inputs.next()) |use| {
                    if (use.value >= n) continue;
                    const root = origin[use.value];
                    if (root == NONE or !eligible.get(root)) continue;
                    if (op == .copy or op == .gep or op == .reinterpret) {
                        if (use.kind == .lhs) continue;
                    } else if (op == .add) {
                        continue;
                    } else if (op.accessWidth() != 0 and !op.isStore()) {
                        if (use.kind == .lhs) continue;
                    } else if (op.isStore() and bi == 0) {
                        if (use.kind == .lhs) continue;
                    }
                    eligible.clear(root);
                }
            }
        }

        // Simulate block 0 sequentially to populate immutable entry stack slots.
        for (b0.inst_start + 1..b0.inst_end) |i| {
            const inst = f.insts.get(i);
            switch (inst.op) {
                .const_u64 => env.slot_vals[i] = .{ .word = inst.constVal() },
                .str_ptr => env.slot_vals[i] = .{ .rodata = inst.lhs },
                .copy => env.slot_vals[i] = env.slot_vals[inst.lhs],
                .reinterpret => {
                    const src = env.slot_vals[inst.lhs];
                    if (src != .unknown) {
                        env.slot_vals[i] = evalUnary(inst.op, f.insts.items(.ty)[inst.lhs], inst.ty, src) catch
                            .unknown;
                    }
                },
                .stack_alloc => if (eligible.get(i)) {
                    env.slot_vals[i] = .{ .slot = env.interp.allocate(inst.lhs, inst.rhs) catch continue };
                },
                .gep => {
                    const base = env.slot_vals[inst.lhs];
                    const idx = env.slot_vals[inst.rhs];
                    if (base != .unknown and idx != .unknown) {
                        env.slot_vals[i] = env.interp.offset(base, idx, inst.aux) catch .unknown;
                    }
                },
                .add => {
                    const lv = env.slot_vals[inst.lhs];
                    const rv = env.slot_vals[inst.rhs];
                    if (lv != .unknown and rv != .unknown) {
                        env.slot_vals[i] = env.interp.binary(inst.op, f.insts.items(.ty)[inst.lhs], lv, rv) catch
                            .unknown;
                    }
                },
                .store8, .store16, .store32, .store64, .store128 => {
                    const root = origin[inst.lhs];
                    if (root == NONE or !eligible.get(root)) continue;
                    env.interp.store(
                        env.slot_vals[inst.lhs],
                        inst.aux,
                        inst.op.accessWidth(),
                        env.slot_vals[inst.rhs],
                    ) catch {
                        // A pointer into the slot may have a value already, so forgetting the slot alone is not enough.
                        if (env.slot_vals[root] == .slot) env.interp.forget(env.slot_vals[root].slot);
                        eligible.clear(root);
                        env.slot_vals[root] = .unknown;
                    };
                    env.last_store = @intCast(i);
                },
                .load8, .load16, .load32, .load64, .load128 => {
                    if (env.slot_vals[inst.lhs] != .unknown) {
                        env.slot_vals[i] = env.interp.load(
                            env.slot_vals[inst.lhs],
                            inst.rhs,
                            inst.op.accessWidth(),
                        ) catch .unknown;
                    }
                },
                else => {},
            }
        }
        // Clear any slot whose initialization failed partway through block 0.
        for (b0.inst_start + 1..b0.inst_end) |i| {
            if (ops[i] == .stack_alloc and !eligible.get(i)) env.slot_vals[i] = .unknown;
        }
        return env;
    }
};

const Domain = struct {
    var_id: ValueId = NONE,
    count: usize = 1,
};

fn boundedRange(f: *const Function, id: ValueId) ?usize {
    if (id >= f.insts.len) return null;
    const inst = f.insts.get(id);
    switch (inst.op) {
        .bit_and => {
            const c = if (f.insts.items(.op)[inst.rhs] == .const_u64)
                f.constValueAt(inst.rhs)
            else if (f.insts.items(.op)[inst.lhs] == .const_u64)
                f.constValueAt(inst.lhs)
            else
                return null;
            if (c >= 1 and c < max_domain and (c & (c + 1)) == 0) return @intCast(c + 1);
            return null;
        },
        .urem => {
            if (f.insts.items(.op)[inst.rhs] != .const_u64) return null;
            const d = f.constValueAt(inst.rhs);
            if (d >= 2 and d <= max_domain) return @intCast(d);
            return null;
        },
        else => return null,
    }
}

/// Evaluates expression `id` in `caller` with optional single bounded variable `dom.var_id = k`.
/// If `dom.var_id == NONE` and a bounded index is encountered, binds it in `dom`.
fn evalArgExpr(env: *const EntryEnv, f: *const Function, id: ValueId, dom: *Domain, k: u64, depth: u8) EvalError!Val {
    if (depth == 0 or id >= f.insts.len) return error.Unknown;
    if (dom.var_id != NONE and id == dom.var_id) return .{ .word = k };
    if (env.slot_vals[id] != .unknown) return env.slot_vals[id];
    const inst = f.insts.get(id);
    switch (inst.op) {
        .const_u64 => return .{ .word = inst.constVal() },
        .str_ptr => return .{ .rodata = inst.lhs },
        .copy => return evalArgExpr(env, f, inst.lhs, dom, k, depth - 1),
        .reinterpret => {
            const inner = try evalArgExpr(env, f, inst.lhs, dom, k, depth - 1);
            return evalUnary(inst.op, f.insts.items(.ty)[inst.lhs], inst.ty, inner);
        },
        .gep => {
            const base = try evalArgExpr(env, f, inst.lhs, dom, k, depth - 1);
            const idx = try evalArgExpr(env, f, inst.rhs, dom, k, depth - 1);
            return env.interp.offset(base, idx, inst.aux);
        },
        .load8, .load16, .load32, .load64, .load128 => {
            // The entry block comes first, so every other load has a higher number.
            if (id < env.last_store) return error.Unknown;
            const ptr = try evalArgExpr(env, f, inst.lhs, dom, k, depth - 1);
            return env.interp.load(ptr, inst.rhs, inst.op.accessWidth());
        },
        .select => {
            const c = try evalArgExpr(env, f, inst.lhs, dom, k, depth - 1);
            const cw = switch (c) {
                .word => |w| w != 0,
                else => return error.Unknown,
            };
            return evalArgExpr(env, f, if (cw) inst.rhs else inst.aux, dom, k, depth - 1);
        },
        .add,
        .sub,
        .mul,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .udiv,
        .urem,
        .cmp_eq,
        .cmp_ne,
        .cmp_ult,
        .cmp_ule,
        => {
            // Check if this instruction itself is a bounded variable we should bind.
            if (boundedRange(f, id)) |cnt| {
                if (dom.var_id == NONE) {
                    dom.var_id = id;
                    dom.count = cnt;
                    return .{ .word = k };
                }
            }
            const l = try evalArgExpr(env, f, inst.lhs, dom, k, depth - 1);
            const r = try evalArgExpr(env, f, inst.rhs, dom, k, depth - 1);
            return env.interp.binary(inst.op, f.insts.items(.ty)[inst.lhs], l, r);
        },
        else => return error.Unknown,
    }
}

pub const RodataHook = struct {
    pub const Table = struct {
        round: u16,
        fn_id: u32,
        offset: u32,
        bytes: []const u8,
    };

    pub const Expected = struct {
        round: u16,
        fn_id: u32,
        offset: u32,
        bytes: []const u8,
    };

    pub const AbortReason = enum(u8) { none, dirty_place, mismatch_place, disallowed_call };

    mode: enum { record, replay },
    round: u16 = 0,
    a: Allocator,
    recorded: std.ArrayListUnmanaged(Table) = .empty,
    expected: []const Expected = &.{},
    expected_pos: usize = 0,
    is_dirty: []const bool = &.{},
    in_cone: ?[]const bool = null,
    attempted_fns: []u8 = &.{},
    aborted: bool = false,
    abort_reason: AbortReason = .none,
    abort_caller: u32 = math.maxInt(u32),
    abort_callee: u32 = math.maxInt(u32),

    fn place(self: *RodataHook, a: Allocator, module: *Module, fn_idx: usize, bytes: []const u8) !u32 {
        switch (self.mode) {
            .record => {
                const off = try module.addAlignedRodata(a, bytes, 8);
                try self.recorded.append(self.a, .{
                    .round = self.round,
                    .fn_id = @intCast(fn_idx),
                    .offset = off,
                    .bytes = try self.a.dupe(u8, bytes),
                });
                return off;
            },
            .replay => {
                if (fn_idx < self.is_dirty.len and self.is_dirty[fn_idx]) {
                    self.aborted = true;
                    self.abort_reason = .dirty_place;
                    return error.CrossRoundAborted;
                }
                while (self.expected_pos < self.expected.len) {
                    const exp = self.expected[self.expected_pos];
                    if (exp.round < self.round or (exp.round == self.round and exp.fn_id < fn_idx)) {
                        self.expected_pos += 1;
                        continue;
                    }
                    if (exp.round == self.round and exp.fn_id == fn_idx and mem.eql(u8, exp.bytes, bytes)) {
                        self.expected_pos += 1;
                        return exp.offset;
                    }
                    break;
                }
                self.aborted = true;
                self.abort_reason = .mismatch_place;
                return error.CrossRoundAborted;
            },
        }
    }
};

fn emitTableValue(
    a: Allocator,
    module: *Module,
    plan: *Plan,
    ty: IrType,
    k_id: ValueId,
    vals: []const u64,
    fn_idx: usize,
    rodata_hook: ?*RodataHook,
) !ValueId {
    var all_same = true;
    var all_bool = true;
    for (vals) |v| {
        if (v != vals[0]) all_same = false;
        if (v > 1) all_bool = false;
    }
    if (all_same) return plan.emit(Inst.makeConst(ty, vals[0]));
    // Values on a line are arithmetic. A load costs more, and nothing is known of what it brings.
    const step = vals[1] -% vals[0];
    if (ty == .u64) {
        for (vals, 0..) |v, k| {
            if (v != vals[0] +% step *% k) break;
        } else {
            const scaled = if (step == 1)
                k_id
            else
                try plan.emit(.{
                    .op = .mul,
                    .ty = .u64,
                    .lhs = k_id,
                    .rhs = try plan.emit(Inst.makeConst(.u64, step)),
                });
            return if (vals[0] == 0)
                scaled
            else
                plan.emit(.{
                    .op = .add,
                    .ty = .u64,
                    .lhs = scaled,
                    .rhs = try plan.emit(Inst.makeConst(.u64, vals[0])),
                });
        }
    }
    if (all_bool and (ty == .u64 or ty == .u32 or ty == .u8 or ty == .i1)) {
        var mask: u64 = 0;
        for (vals, 0..) |v, idx| {
            if (v != 0) mask |= @as(u64, 1) << @intCast(idx);
        }
        const m_id = try plan.emit(Inst.makeConst(.u64, mask));
        const shifted = try plan.emit(.{ .op = .lsr, .ty = .u64, .lhs = m_id, .rhs = k_id });
        const one = try plan.emit(Inst.makeConst(.u64, 1));
        return plan.emit(.{ .op = .bit_and, .ty = ty, .lhs = shifted, .rhs = one });
    }
    // Emit a read-only 8-byte aligned lookup table in module.rodata.
    var bytes: [max_domain * 8]u8 = undefined;
    for (vals, 0..) |v, idx| {
        mem.writeInt(u64, bytes[idx * 8 ..][0..8], v, .little);
    }
    const len = vals.len * 8;
    const off = if (rodata_hook) |hook|
        try hook.place(a, module, fn_idx, bytes[0..len])
    else
        try module.addAlignedRodata(a, bytes[0..len], 8);
    const base = try plan.emit(.{ .op = .str_ptr, .ty = .ptr, .lhs = off, .rhs = @intCast(len) });
    const addr = try plan.emit(.{ .op = .gep, .ty = .ptr, .lhs = base, .rhs = k_id, .aux = 8 });
    const load_op: Op = switch (ty) {
        .u8, .i1 => .load8,
        .u16 => .load16,
        .u32, .f32 => .load32,
        else => .load64,
    };
    return plan.emit(.{ .op = load_op, .ty = ty, .lhs = addr, .rhs = 0 });
}

fn hasEligibleCall(module: *const Module, f: *const Function, fn_idx: usize) bool {
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const auxs = f.insts.items(.aux);
    const n_fns = module.functions.items.len;
    var pos: usize = 0;
    while (mem.findScalarPos(Op, ops, pos, .call)) |i| {
        pos = i + 1;
        if (f.unwinds(i)) continue;
        const target = auxs[i];
        if (target >= n_fns or target == fn_idx) continue;
        const callee = &module.functions.items[target];
        if (callee.machine != null or callee.blocks.items.len == 0 or callee.attrs.noreturn_ or callee.attrs.cold) {
            continue;
        }
        const ty = tys[i];
        const is_pair = ty == .pair64;
        if (!is_pair and !ty.isInt() and !ty.isFloat()) continue;
        if (ty.isPair() and !is_pair) continue;
        const cargs = f.callArgsOf(i);
        if (cargs.len != @as(usize, callee.param_count) + @intFromBool(is_pair)) continue;
        return true;
    }
    return false;
}

const ProbeAbort = struct {
    const empty: u64 = (@as(u64, math.maxInt(u32)) << 32) | math.maxInt(u32);
    pair: u64 = empty,

    fn record(self: *ProbeAbort, caller: u32, callee: u32) void {
        const packed_val: u64 = (@as(u64, caller) << 32) | callee;
        _ = @cmpxchgStrong(u64, &self.pair, empty, packed_val, .monotonic, .monotonic);
    }
};

/// Read-only probe returning true iff `partialEvalFunc` will fold at least one call in `fn_idx`.
fn probeFunc(
    scratch: Allocator,
    module: *const Module,
    fn_idx: usize,
    allowed_fns: ?[]const bool,
    touched_fns: ?[]u8,
    abort_info: ?*ProbeAbort,
) !bool {
    const f = &module.functions.items[fn_idx];
    if (f.machine != null or
        f.attrs.cold or
        f.blocks.items.len == 0 or
        f.blocks.items[0].inst_start != 0 or
        f.insts.len > 4096)
    {
        return false;
    }
    if (!hasEligibleCall(module, f, fn_idx)) return false;

    const env = try EntryEnv.build(scratch, module, f);
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const auxs = f.insts.items(.aux);

    for (ops, 0..) |op, i| {
        if (op != .call or f.unwinds(i)) continue;
        const target = auxs[i];
        if (target >= module.functions.items.len or target == fn_idx) continue;
        const callee = &module.functions.items[target];
        if (callee.machine != null or callee.blocks.items.len == 0 or callee.attrs.noreturn_ or callee.attrs.cold) {
            continue;
        }
        const ty = tys[i];
        const is_pair = ty == .pair64;
        if (!is_pair and !ty.isInt() and !ty.isFloat()) continue;
        if (ty.isPair() and !is_pair) continue;

        const cargs = f.callArgsOf(i);
        const param_off: usize = @intFromBool(is_pair);
        if (cargs.len != @as(usize, callee.param_count) + param_off) continue;

        var dom = Domain{};
        var ok = true;
        for (cargs[param_off..]) |arg_id| {
            _ = evalArgExpr(&env, f, arg_id, &dom, 0, 8) catch {
                ok = false;
                break;
            };
        }
        if (!ok) continue;

        var all_ok = true;
        for (0..dom.count) |k| {
            var interp = env.interp;
            interp.allowed_fns = allowed_fns;
            interp.touched_fns = touched_fns;
            var run_args: [ssa.MAX_PARAMS + 1]Val = undefined;
            if (is_pair) {
                run_args[0] = .{ .slot = interp.allocate(16, 16) catch {
                    all_ok = false;
                    break;
                } };
            }
            for (cargs[param_off..], 0..) |arg_id, ai| {
                run_args[ai + param_off] = evalArgExpr(&env, f, arg_id, &dom, @intCast(k), 8) catch {
                    all_ok = false;
                    break;
                };
            }
            if (!all_ok) break;
            const ret = interp.call(target, run_args[0..cargs.len]) catch {
                if (interp.disallowed_call) |dc| {
                    if (abort_info) |ai| ai.record(@intCast(fn_idx), dc);
                    return error.CrossRoundAborted;
                }
                all_ok = false;
                break;
            };
            if (is_pair) {
                const w0 = interp.load(run_args[0], 0, 8) catch {
                    all_ok = false;
                    break;
                };
                const w1 = interp.load(run_args[0], 8, 8) catch {
                    all_ok = false;
                    break;
                };
                if (w0 != .word or w1 != .word) {
                    all_ok = false;
                    break;
                }
            } else if (ret != .word) {
                all_ok = false;
                break;
            }
        }
        if (all_ok) return true;
    }
    return false;
}

fn partialEvalFunc(a: Allocator, scratch: Allocator, module: *Module, fn_idx: usize, rodata_hook: ?*RodataHook) !bool {
    const f = &module.functions.items[fn_idx];
    if (f.machine != null or
        f.attrs.cold or
        f.blocks.items.len == 0 or
        f.blocks.items[0].inst_start != 0 or
        f.insts.len > 4096)
    {
        return false;
    }
    if (!hasEligibleCall(module, f, fn_idx)) return false;

    const env = try EntryEnv.build(scratch, module, f);
    var plan = Plan{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();

    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const auxs = f.insts.items(.aux);

    for (ops, 0..) |op, i| {
        if (op != .call or f.unwinds(i)) continue;
        const target = auxs[i];
        if (target >= module.functions.items.len or target == fn_idx) continue;
        const callee = &module.functions.items[target];
        if (callee.machine != null or callee.blocks.items.len == 0 or callee.attrs.noreturn_ or callee.attrs.cold) {
            continue;
        }
        const ty = tys[i];
        const is_pair = ty == .pair64;
        if (!is_pair and !ty.isInt() and !ty.isFloat()) continue;
        if (ty.isPair() and !is_pair) continue;

        const cargs = f.callArgsOf(i);
        const param_off: usize = @intFromBool(is_pair);
        if (cargs.len != @as(usize, callee.param_count) + param_off) continue;

        // First probe k = 0 to discover whether args are all constant or depend on 1 bounded var.
        var dom = Domain{};
        var probe_args: [ssa.MAX_PARAMS + 1]Val = undefined;
        var ok = true;
        for (cargs[param_off..], 0..) |arg_id, ai| {
            probe_args[ai + param_off] = evalArgExpr(&env, f, arg_id, &dom, 0, 8) catch {
                ok = false;
                break;
            };
        }
        if (!ok) continue;

        var res0: [max_domain]u64 = undefined;
        var res1: [max_domain]u64 = undefined;
        var all_ok = true;
        const allowed_fns: ?[]const bool = if (rodata_hook) |h| (if (h.mode == .replay) h.in_cone else null) else null;
        const touched_fns: ?[]u8 = if (rodata_hook) |h|
            (if (h.mode == .record and h.attempted_fns.len != 0) h.attempted_fns else null)
        else
            null;
        for (0..dom.count) |k| {
            var interp = env.interp;
            interp.allowed_fns = allowed_fns;
            interp.touched_fns = touched_fns;
            var run_args: [ssa.MAX_PARAMS + 1]Val = undefined;
            if (is_pair) {
                run_args[0] = .{ .slot = interp.allocate(16, 16) catch {
                    all_ok = false;
                    break;
                } };
            }
            for (cargs[param_off..], 0..) |arg_id, ai| {
                run_args[ai + param_off] = evalArgExpr(&env, f, arg_id, &dom, @intCast(k), 8) catch {
                    all_ok = false;
                    break;
                };
            }
            if (!all_ok) break;
            const ret = interp.call(target, run_args[0..cargs.len]) catch {
                if (interp.disallowed_call) |dc| {
                    if (rodata_hook) |h| {
                        h.aborted = true;
                        h.abort_reason = .disallowed_call;
                        h.abort_caller = @intCast(fn_idx);
                        h.abort_callee = dc;
                    }
                    return error.CrossRoundAborted;
                }
                all_ok = false;
                break;
            };
            if (is_pair) {
                const w0 = interp.load(run_args[0], 0, 8) catch {
                    all_ok = false;
                    break;
                };
                const w1 = interp.load(run_args[0], 8, 8) catch {
                    all_ok = false;
                    break;
                };
                if (w0 != .word or w1 != .word) {
                    all_ok = false;
                    break;
                }
                res0[k] = w0.word;
                res1[k] = w1.word;
            } else {
                if (ret != .word) {
                    all_ok = false;
                    break;
                }
                res0[k] = ret.word;
            }
        }
        if (!all_ok) continue;

        if (is_pair) {
            const w0_id = try emitTableValue(
                a,
                module,
                &plan,
                .u64,
                dom.var_id,
                res0[0..dom.count],
                fn_idx,
                rodata_hook,
            );
            const w1_id = try emitTableValue(
                a,
                module,
                &plan,
                .u64,
                dom.var_id,
                res1[0..dom.count],
                fn_idx,
                rodata_hook,
            );
            _ = try plan.emit(.{ .op = .store64, .ty = .void, .lhs = cargs[0], .rhs = w0_id, .aux = 0 });
            _ = try plan.emit(.{ .op = .store64, .ty = .void, .lhs = cargs[0], .rhs = w1_id, .aux = 8 });
            try plan.replace(@intCast(i), cargs[0]);
        } else {
            const out_id = try emitTableValue(
                a,
                module,
                &plan,
                ty,
                dom.var_id,
                res0[0..dom.count],
                fn_idx,
                rodata_hook,
            );
            try plan.replace(@intCast(i), out_id);
        }
    }

    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

/// Run bounded partial evaluation and finite-domain table synthesis over all active functions.
pub fn runModule(a: Allocator, module: *Module, modified: ?[]bool) !u32 {
    return runModuleTracked(a, module, modified, null, null);
}

/// Parallelized module-level partial evaluation. Probes read-only across `team`, then commits
/// only matching functions (and any downstream callers if a callee shrank) in deterministic order.
pub fn runModuleWithTeam(
    a: Allocator,
    module: *Module,
    modified: ?[]bool,
    team: ?*work_pool.WorkPool,
) !u32 {
    return runModuleTracked(a, module, modified, team, null);
}

pub fn runModuleTracked(
    a: Allocator,
    module: *Module,
    modified: ?[]bool,
    team: ?*work_pool.WorkPool,
    rodata_hook: ?*RodataHook,
) !u32 {
    const n = module.functions.items.len;
    if (n == 0) return 0;
    var arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer arena.deinit();
    const s = arena.allocator();

    var active = try s.alloc(usize, n);
    var active_n: usize = 0;
    for (0..n) |i| {
        if (modified) |mask| {
            if (!mask[i]) continue;
            mask[i] = false;
        }
        active[active_n] = i;
        active_n += 1;
    }
    if (active_n == 0) return 0;

    if (team == null or active_n < ssa.jobs.team_min) {
        var local = heap.ArenaAllocator.init(heap.smp_allocator);
        defer local.deinit();
        var count: u32 = 0;
        for (active[0..active_n]) |i| {
            _ = local.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            const ok = partialEvalFunc(a, local.allocator(), module, i, rodata_hook) catch |err| switch (err) {
                error.CrossRoundAborted => return 0,
                else => return err,
            };
            if (ok) {
                if (modified) |mask| mask[i] = true;
                count += 1;
            }
        }
        return count;
    }

    const hits = try s.alloc(bool, n);
    @memset(hits, false);
    const allowed_fns: ?[]const bool = if (rodata_hook) |h| (if (h.mode == .replay) h.in_cone else null) else null;
    const touched_fns: ?[]u8 = if (rodata_hook) |h|
        (if (h.mode == .record and h.attempted_fns.len != 0) h.attempted_fns else null)
    else
        null;
    const ProbeBatch = struct {
        module: *const Module,
        allowed_fns: ?[]const bool,
        touched_fns: ?[]u8,
        abort_info: *ProbeAbort,
        hits: []bool,
        failed: ssa.jobs.First(anyerror),

        fn run(self: *@This(), id: usize, lane: usize, core: *ssa.jobs.Scratch) void {
            if (self.failed.skips(id)) return;
            const ok = probeFunc(
                core.allocator(),
                self.module,
                id,
                self.allowed_fns,
                self.touched_fns,
                self.abort_info,
            ) catch |err| {
                self.failed.put(lane, id, err);
                return;
            };
            if (ok) self.hits[id] = true;
        }
    };
    var probe_abort: ProbeAbort = .{};
    var batch: ProbeBatch = .{
        .module = module,
        .allowed_fns = allowed_fns,
        .touched_fns = touched_fns,
        .abort_info = &probe_abort,
        .hits = hits,
        .failed = try .init(s, team),
    };
    try ssa.jobs.each(team, module, active[0..active_n], &batch, ProbeBatch.run);
    batch.failed.check() catch |err| switch (err) {
        error.CrossRoundAborted => {
            if (rodata_hook) |h| {
                h.aborted = true;
                if (h.abort_reason == .none) h.abort_reason = .disallowed_call;
                const pair = @atomicLoad(u64, &probe_abort.pair, .monotonic);
                h.abort_caller = @truncate(pair >> 32);
                h.abort_callee = @truncate(pair);
            }
            return 0;
        },
        else => return err,
    };

    const first_pos: usize = for (active[0..active_n], 0..) |i, pos| {
        if (hits[i]) break pos;
    } else return 0;

    // Commit in exact ascending function order from the first hit onward so rodata table
    // offsets and fuel-sensitive downstream evaluations match serial execution bit-for-bit.
    var local = heap.ArenaAllocator.init(heap.smp_allocator);
    defer local.deinit();
    var count: u32 = 0;
    for (active[first_pos..active_n]) |i| {
        _ = local.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
        const ok = partialEvalFunc(a, local.allocator(), module, i, rodata_hook) catch |err| switch (err) {
            error.CrossRoundAborted => return 0,
            else => return err,
        };
        if (ok) {
            if (modified) |mask| mask[i] = true;
            count += 1;
        }
    }
    return count;
}

test "peval synthesizes a bitmask lookup for a pure loop callee over a constant slice table" {
    const t = std.testing;
    const a = t.allocator;
    var m: Module = .{};
    defer m.deinit(a);

    const s0 = try m.addRodata(a, "ok");
    const s1 = try m.addRodata(a, "no!");
    const s2 = try m.addRodata(a, "yes");
    const s3 = try m.addRodata(a, "bad!");

    // Callee: returns 1 iff every byte of slice (ptr, len) is in 'a'..'z'.
    var cb = try ssa.SsaBuilder.init(a, "all_lower", &.{ .ptr, .u64 }, .u64);
    defer cb.deinit();
    const ce = try cb.createBlock();
    const ch = try cb.createBlock();
    const cl = try cb.createBlock();
    const cbad = try cb.createBlock();
    const cok = try cb.createBlock();
    cb.switchToBlock(ce);
    const ptr = try cb.param(0);
    const len = try cb.param(1);
    try cb.writeVar(0, ce, try cb.constU64(0));
    try cb.jump(ch);
    cb.switchToBlock(ch);
    const idx = try cb.readVar(0, ch);
    try cb.branch(try cb.cmp(.cmp_ult, idx, len), cl, cok);
    cb.switchToBlock(cl);
    const ch_b = try cb.load8(try cb.gep(ptr, idx, 1), 0);
    const ge_a = try cb.cmp(.cmp_ule, try cb.constU64('a'), ch_b);
    const le_z = try cb.cmp(.cmp_ule, ch_b, try cb.constU64('z'));
    try cb.writeVar(0, cl, try cb.add(idx, try cb.constU64(1)));
    try cb.branch(try cb.bitAnd(ge_a, le_z), ch, cbad);
    cb.switchToBlock(cbad);
    try cb.ret(try cb.constU64(0));
    cb.switchToBlock(cok);
    try cb.ret(try cb.constU64(1));
    const callee_id = try m.addFunction(a, try cb.finish());

    // Caller: builds 4-entry slice array on stack, indexes by (x & 3), calls all_lower.
    var db = try ssa.SsaBuilder.init(a, "driver", &.{.u64}, .u64);
    defer db.deinit();
    db.switchToBlock(try db.createBlock());
    const x = try db.param(0);
    const tab = try db.stackAlloc(64, 8);
    const strs = [_]struct { off: u32, len: u64 }{
        .{ .off = s0, .len = 2 },
        .{ .off = s1, .len = 3 },
        .{ .off = s2, .len = 3 },
        .{ .off = s3, .len = 4 },
    };
    for (strs, 0..) |st, si| {
        const p_val = try db.strPtr(st.off, @intCast(st.len));
        try db.store64(tab, p_val, @intCast(si * 16));
        try db.store64(tab, try db.constU64(st.len), @intCast(si * 16 + 8));
    }
    const k = try db.bitAnd(x, try db.constU64(3));
    const entry_ptr = try db.gep(tab, k, 16);
    const s_ptr = try db.load64(entry_ptr, 0);
    const s_len = try db.load64(entry_ptr, 8);
    const res = try db.call(callee_id, .u64, &.{ s_ptr, s_len });
    try db.ret(res);
    const caller_id = try m.addFunction(a, try db.finish());

    try t.expectEqual(@as(u32, 1), try runModule(a, &m, null));
    try ssa.validateModule(a, &m);
    const caller = &m.functions.items[caller_id];
    // Call is gone and replaced by bitmask 0b0101 (= 5) >> k & 1!
    try t.expect(mem.findScalar(Op, caller.insts.items(.op), .call) == null);
    var found_mask = false;
    for (caller.insts.items(.op), 0..) |op, i| {
        if (op == .const_u64 and caller.constValueAt(i) == 0b0101) found_mask = true;
    }
    try t.expect(found_mask);
}

test "peval makes values on a line by arithmetic and no table" {
    const t = std.testing;
    const a = t.allocator;
    for ([_][2]u64{ .{ 0, 1 }, .{ 7, 1 }, .{ 5, 12 }, .{ 9, math.maxInt(u64) } }) |line| {
        var m: Module = .{};
        defer m.deinit(a);
        var cb = try ssa.SsaBuilder.init(a, "line", &.{.u64}, .u64);
        defer cb.deinit();
        cb.switchToBlock(try cb.createBlock());
        try cb.ret(try cb.add(try cb.mul(try cb.param(0), try cb.constU64(line[1])), try cb.constU64(line[0])));
        const callee = try m.addFunction(a, try cb.finish());
        var b = try ssa.SsaBuilder.init(a, "of a digit", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.call(callee, .u64, &.{try b.urem(try b.param(0), try b.constU64(10))}));
        const id = try m.addFunction(a, try b.finish());
        try t.expectEqual(1, try runModule(a, &m, null));
        try ssa.validateModule(a, &m);
        const ops = m.functions.items[id].insts.items(.op);
        for ([_]Op{ .call, .str_ptr, .load64 }) |op| try t.expectEqual(null, mem.findScalar(Op, ops, op));
        for ([_]u64{ 0, 9, 10, 23 }) |x| {
            var run: Interp = .init(a, &m, .{});
            try t.expectEqual(line[0] +% line[1] *% (x % 10), (try run.call(@intCast(id), &.{.{ .word = x }})).word);
        }
    }
}

test "peval leaves a call whose table is not what the load reads" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]enum { same, later, somewhere }{ .same, .later, .somewhere }) |change| {
        var m: Module = .{};
        defer m.deinit(a);
        var cb = try ssa.SsaBuilder.init(a, "square", &.{.u64}, .u64);
        defer cb.deinit();
        cb.switchToBlock(try cb.createBlock());
        const x = try cb.param(0);
        try cb.ret(try cb.binop(.mul, .u64, x, x));
        const square = try m.addFunction(a, try cb.finish());

        var b = try ssa.SsaBuilder.init(a, "caller", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const k = try b.bitAnd(try b.param(0), try b.constU64(1));
        const table = try b.stackAlloc(32, 8);
        for (0..4) |i| try b.store64(table, try b.constU64(i + 5), @intCast(i * 8));
        const tail = try b.gep(table, try b.constU64(1), 8);
        const other = try b.bitAnd(try b.param(1), try b.constU64(3));
        if (change == .somewhere) try b.store64(try b.gep(table, other, 8), try b.constU64(99), 0);
        const read = try b.load64(try b.gep(tail, k, 8), 0);
        if (change == .later) try b.store64(table, try b.constU64(99), 8);
        try b.ret(try b.call(square, .u64, &.{read}));
        const caller = try m.addFunction(a, try b.finish());

        const f = &m.functions.items[caller];
        try t.expectEqual(@as(u32, @intFromBool(change == .same)), try runModule(a, &m, null));
        try t.expectEqual(change != .same, mem.findScalar(Op, f.insts.items(.op), .call) != null);
    }
}
