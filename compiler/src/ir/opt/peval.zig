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
//!    across `0..K-1` and synthesizes a bitmask or `rodata` lookup table.
//!
//! Strictly fuel-bounded and side-effect-checked: any trap, division by zero,
//! out-of-bounds access, external memory write, mutable global access, syscall,
//! or fuel exhaustion aborts cleanly and leaves the IR untouched.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const const_fold = @import("const_fold.zig");
const Plan = @import("rewrite.zig");
const l1 = @import("../../l1_frontier.zig");
const Allocator = std.mem.Allocator;
const Module = ssa.Module;
const Function = ssa.Function;
const Inst = ssa.Inst;
const Op = ssa.Op;
const IrType = ssa.IrType;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;

const max_fuel: u32 = 16_384;
const max_depth: u32 = 8;
const max_domain: usize = 16;
const stack_bytes: usize = 4096;
const stack_words: usize = stack_bytes / 8;

const EvalError = error{ Abort, OutOfMemory };

const Val = union(enum) {
    unknown,
    word: u64,
    rodata: u32,
    slot: SlotRef,
};

const SlotRef = struct {
    base: u16,
    off: u16,
    size: u16,
};

const Interp = struct {
    module: *const Module,
    a: Allocator,
    fuel: u32 = max_fuel,
    depth: u32 = 0,
    sp: u16 = 0,
    mem: [stack_bytes]u8 = @splat(0),
    /// Per-byte initialized bitmask for `mem`.
    init_bits: [stack_bytes / 64]u64 = @splat(0),
    /// Relocated pointer values stored at 8-byte aligned offsets in `mem`.
    ptr_tags: [stack_words]Val = @splat(.unknown),

    fn allocSlot(self: *Interp, size: u32, alignment: u32) EvalError!SlotRef {
        if (size == 0 or size > 1024) return error.Abort;
        const align_val: u32 = @max(8, if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) 8 else @min(alignment, 64));
        const aligned = std.mem.alignForward(u32, self.sp, align_val);
        if (aligned + size > stack_bytes) return error.Abort;
        const base: u16 = @intCast(aligned);
        const end: usize = aligned + size;
        @memset(self.mem[base..end], 0);
        for (base..end) |addr| self.clearInitBit(addr);
        const w0 = base / 8;
        const w1 = (end + 7) / 8;
        @memset(self.ptr_tags[w0..w1], .unknown);
        self.sp = @intCast(end);
        return .{ .base = base, .off = 0, .size = @intCast(size) };
    }

    inline fn setInitBit(self: *Interp, addr: usize) void {
        self.init_bits[addr >> 6] |= @as(u64, 1) << @intCast(addr & 63);
    }

    inline fn clearInitBit(self: *Interp, addr: usize) void {
        self.init_bits[addr >> 6] &= ~(@as(u64, 1) << @intCast(addr & 63));
    }

    inline fn isInitBit(self: *const Interp, addr: usize) bool {
        return (self.init_bits[addr >> 6] & (@as(u64, 1) << @intCast(addr & 63))) != 0;
    }

    /// After this a load of any byte of the object fails.
    fn forget(self: *Interp, object: SlotRef) void {
        for (object.base..@as(usize, object.base) + object.size) |addr| self.clearInitBit(addr);
        @memset(self.ptr_tags[object.base / 8 .. (@as(usize, object.base) + object.size + 7) / 8], .unknown);
    }

    fn store(self: *Interp, ptr: Val, off: u32, width: u32, val: Val) EvalError!void {
        // A value here is one word.
        if (width > 8) return error.Abort;
        const s = switch (ptr) {
            .slot => |sr| sr,
            else => return error.Abort,
        };
        const rel: u64 = @as(u64, s.off) + off;
        if (rel + width > s.size) return error.Abort;
        const addr: usize = @as(usize, s.base) + @as(usize, @intCast(rel));
        // Clear any overlapping pointer tag words first.
        const w0 = addr / 8;
        const w1 = (addr + width + 7) / 8;
        for (w0..w1) |w| self.ptr_tags[w] = .unknown;

        switch (val) {
            .word => |bits| {
                for (0..width) |k| {
                    self.mem[addr + k] = @truncate(bits >> @intCast(k * 8));
                    self.setInitBit(addr + k);
                }
            },
            .rodata, .slot => {
                if (width != 8 or (addr & 7) != 0) return error.Abort;
                self.ptr_tags[addr / 8] = val;
                for (0..8) |k| {
                    self.mem[addr + k] = 0;
                    self.setInitBit(addr + k);
                }
            },
            .unknown => return error.Abort,
        }
    }

    fn load(self: *const Interp, ptr: Val, off: u32, width: u32) EvalError!Val {
        if (width > 8) return error.Abort;
        switch (ptr) {
            .rodata => |base| {
                const start: u64 = @as(u64, base) + off;
                if (start + width > self.module.rodata.items.len) return error.Abort;
                var bits: u64 = 0;
                for (0..width) |k| {
                    bits |= @as(u64, self.module.rodata.items[@intCast(start + k)]) << @intCast(k * 8);
                }
                return .{ .word = bits };
            },
            .slot => |s| {
                const rel: u64 = @as(u64, s.off) + off;
                if (rel + width > s.size) return error.Abort;
                const addr: usize = @as(usize, s.base) + @as(usize, @intCast(rel));
                if (width == 8 and (addr & 7) == 0) {
                    const tag = self.ptr_tags[addr / 8];
                    if (tag != .unknown) return tag;
                }
                for (addr..addr + width) |p| {
                    if (!self.isInitBit(p)) return error.Abort;
                }
                var bits: u64 = 0;
                for (0..width) |k| {
                    bits |= @as(u64, self.mem[addr + k]) << @intCast(k * 8);
                }
                return .{ .word = bits };
            },
            else => return error.Abort,
        }
    }

    fn evalGep(self: *const Interp, base: Val, idx_val: Val, scale: u32) EvalError!Val {
        const idx = switch (idx_val) {
            .word => |w| w,
            else => return error.Abort,
        };
        const delta = std.math.mul(i128, @as(i64, @bitCast(idx)), scale) catch return error.Abort;
        switch (base) {
            .rodata => |off| {
                const next = @as(i128, off) + delta;
                if (next < 0 or next > self.module.rodata.items.len) return error.Abort;
                return .{ .rodata = @intCast(next) };
            },
            .slot => |s| {
                const next = @as(i128, s.off) + delta;
                if (next < 0 or next > s.size) return error.Abort;
                return .{ .slot = .{ .base = s.base, .off = @intCast(next), .size = s.size } };
            },
            .word => |w| {
                return .{ .word = w +% idx *% scale };
            },
            .unknown => return error.Abort,
        }
    }

    fn evalMemchr(self: *const Interp, ptr: Val, needle_v: Val, len_v: Val) EvalError!Val {
        const needle_w = switch (needle_v) {
            .word => |w| w,
            else => return error.Abort,
        };
        const len_w = switch (len_v) {
            .word => |w| w,
            else => return error.Abort,
        };
        if (len_w > 4096) return error.Abort;
        const len: usize = @intCast(len_w);
        const needle: u8 = @truncate(needle_w);
        switch (ptr) {
            .rodata => |base| {
                if (@as(u64, base) + len > self.module.rodata.items.len) return error.Abort;
                const slice = self.module.rodata.items[base .. base + len];
                const pos = std.mem.indexOfScalar(u8, slice, needle) orelse len;
                return .{ .word = pos };
            },
            .slot => |s| {
                if (@as(u64, s.off) + len > s.size) return error.Abort;
                const addr: usize = @as(usize, s.base) + s.off;
                for (0..len) |k| {
                    if (!self.isInitBit(addr + k)) return error.Abort;
                    if (self.mem[addr + k] == needle) return .{ .word = k };
                }
                return .{ .word = len };
            },
            else => return error.Abort,
        }
    }

    fn evalCall(self: *Interp, fn_id: u32, args: []const Val) EvalError!Val {
        if (self.depth >= max_depth or fn_id >= self.module.functions.items.len) return error.Abort;
        const f = &self.module.functions.items[fn_id];
        if (f.machine != null or f.blocks.items.len == 0 or f.convention != .system or f.attrs.noreturn_) return error.Abort;
        const is_pair = f.ret_type.isPair();
        if (is_pair and f.ret_type != .pair64) return error.Abort;
        const expected_args = @as(usize, f.param_count) + @intFromBool(is_pair);
        if (args.len != expected_args) return error.Abort;

        const saved_sp = self.sp;
        self.depth += 1;
        defer {
            self.depth -= 1;
            self.sp = saved_sp;
        }

        const vals = try self.a.alloc(Val, f.insts.len);
        defer self.a.free(vals);
        @memset(vals, .unknown);

        const param_off: usize = @intFromBool(is_pair);
        var cur: BlockId = 0;
        var prev: BlockId = NONE;
        while (true) {
            if (cur >= f.blocks.items.len) return error.Abort;
            const blk = f.blocks.items[cur];
            // Resolve all phis simultaneously using previous block's values.
            var phi_end = blk.inst_start + 1;
            while (phi_end < blk.inst_end and f.insts.items(.op)[phi_end] == .phi) : (phi_end += 1) {}
            const n_phis = phi_end - (blk.inst_start + 1);
            if (n_phis > 0) {
                if (prev == NONE or n_phis > 64) return error.Abort;
                var phi_vals: [64]Val = undefined;
                for (0..n_phis) |pi| {
                    const id = blk.inst_start + 1 + pi;
                    var found: ?Val = null;
                    for (f.phiArgsOf(id)) |inc| {
                        if (inc.block == prev) {
                            found = vals[inc.value];
                            break;
                        }
                    }
                    phi_vals[pi] = found orelse return error.Abort;
                }
                for (0..n_phis) |pi| vals[blk.inst_start + 1 + pi] = phi_vals[pi];
            }

            var i = phi_end;
            while (i < blk.inst_end) : (i += 1) {
                if (self.fuel == 0) return error.Abort;
                self.fuel -= 1;
                const inst = f.insts.get(i);
                switch (inst.op) {
                    .block, .nop => {},
                    .const_u64 => vals[i] = .{ .word = inst.constVal() },
                    .str_ptr => vals[i] = .{ .rodata = inst.lhs },
                    .copy => vals[i] = vals[inst.lhs],
                    .param => {
                        const idx = inst.aux + param_off;
                        if (idx >= args.len) return error.Abort;
                        vals[i] = args[idx];
                    },
                    .stack_alloc => {
                        if (inst.aux != NONE) return error.Abort;
                        vals[i] = .{ .slot = try self.allocSlot(inst.lhs, inst.rhs) };
                    },
                    .gep => vals[i] = try self.evalGep(vals[inst.lhs], vals[inst.rhs], inst.aux),
                    .load8, .load16, .load32, .load64, .load128 => vals[i] = try self.load(vals[inst.lhs], inst.rhs, inst.op.accessWidth()),
                    .store8, .store16, .store32, .store64, .store128 => try self.store(vals[inst.lhs], inst.aux, inst.op.accessWidth(), vals[inst.rhs]),
                    .memchr => vals[i] = try self.evalMemchr(vals[inst.lhs], vals[inst.rhs], vals[inst.aux]),
                    .select => {
                        const cond = switch (vals[inst.lhs]) {
                            .word => |w| w != 0,
                            else => return error.Abort,
                        };
                        vals[i] = if (cond) vals[inst.rhs] else vals[inst.aux];
                    },
                    .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
                        vals[i] = try self.evalBinop(inst, f.insts.items(.ty)[inst.lhs], vals[inst.lhs], vals[inst.rhs]);
                    },
                    .fneg, .fsqrt, .reinterpret, .float_resize, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => {
                        vals[i] = try evalUnary(inst, f.insts.items(.ty)[inst.lhs], vals[inst.lhs]);
                    },
                    .call => {
                        const cargs = f.callArgsOf(i);
                        if (cargs.len > ssa.MAX_PARAMS + 1) return error.Abort;
                        var sub_args: [ssa.MAX_PARAMS + 1]Val = undefined;
                        for (cargs, 0..) |a_id, ai| sub_args[ai] = vals[a_id];
                        vals[i] = try self.evalCall(inst.aux, sub_args[0..cargs.len]);
                    },
                    .jump => {
                        prev = cur;
                        cur = inst.aux;
                        break;
                    },
                    .branch => {
                        const cond = switch (vals[inst.lhs]) {
                            .word => |w| w != 0,
                            else => return error.Abort,
                        };
                        prev = cur;
                        cur = if (cond) inst.rhs else inst.aux;
                        break;
                    },
                    .ret => {
                        if (is_pair) {
                            if (inst.lhs == NONE) return error.Abort;
                            const src = vals[inst.lhs];
                            const w0 = try self.load(src, 0, 8);
                            const w1 = try self.load(src, 8, 8);
                            try self.store(args[0], 0, 8, w0);
                            try self.store(args[0], 8, 8, w1);
                            return args[0];
                        }
                        return if (inst.lhs == NONE) .{ .word = 0 } else vals[inst.lhs];
                    },
                    else => return error.Abort,
                }
            }
        }
    }
    fn evalBinop(self: *const Interp, inst: Inst, lhs_ty: IrType, lv: Val, rv: Val) EvalError!Val {
        // Support pointer arithmetic (`ptr + offset`) and pointer comparisons within the same object.
        if (lv != .word or rv != .word) {
            if (inst.op == .add) {
                if (lv == .rodata and rv == .word) return self.evalGep(lv, rv, 1);
                if (rv == .rodata and lv == .word) return self.evalGep(rv, lv, 1);
                if (lv == .slot and rv == .word) return self.evalGep(lv, rv, 1);
                if (rv == .slot and lv == .word) return self.evalGep(rv, lv, 1);
            }
            if (inst.op == .cmp_eq or inst.op == .cmp_ne or inst.op == .cmp_ult or inst.op == .cmp_ule) {
                const pair: ?[2]u64 = switch (lv) {
                    .rodata => |a| switch (rv) {
                        .rodata => |b| .{ a, b },
                        else => null,
                    },
                    .slot => |a| switch (rv) {
                        .slot => |b| if (a.base == b.base) .{ a.off, b.off } else null,
                        else => null,
                    },
                    else => null,
                };
                if (pair) |p| {
                    const res = const_fold.foldBinop(inst.op, p[0], p[1]) orelse return error.Abort;
                    return .{ .word = res };
                }
            }
            if (inst.op == .sub) {
                if (lv == .rodata and rv == .rodata) return .{ .word = @as(u64, lv.rodata) -% @as(u64, rv.rodata) };
                if (lv == .slot and rv == .slot and lv.slot.base == rv.slot.base) return .{ .word = @as(u64, lv.slot.off) -% @as(u64, rv.slot.off) };
            }
            return error.Abort;
        }
        const a = lv.word;
        const b = rv.word;
        if (lhs_ty == .f32) {
            const fa: f32 = @bitCast(@as(u32, @truncate(a)));
            const fb: f32 = @bitCast(@as(u32, @truncate(b)));
            return .{ .word = switch (inst.op) {
                .fadd => @as(u32, @bitCast(fa + fb)),
                .fsub => @as(u32, @bitCast(fa - fb)),
                .fmul => @as(u32, @bitCast(fa * fb)),
                .fdiv => @as(u32, @bitCast(fa / fb)),
                .fcmp_eq => @intFromBool(fa == fb),
                .fcmp_ne => @intFromBool(fa != fb),
                .fcmp_lt => @intFromBool(fa < fb),
                .fcmp_le => @intFromBool(fa <= fb),
                else => return error.Abort,
            } };
        }
        const res = const_fold.foldBinop(inst.op, a, b) orelse return error.Abort;
        return .{ .word = res };
    }
};

fn evalUnary(inst: Inst, src_ty: IrType, v: Val) EvalError!Val {
    if (inst.op == .reinterpret and (v == .rodata or v == .slot)) {
        if ((src_ty == .ptr or src_ty == .u64) and (inst.ty == .ptr or inst.ty == .u64)) return v;
        return error.Abort;
    }
    const bits = switch (v) {
        .word => |w| w,
        else => return error.Abort,
    };
    return .{ .word = switch (inst.op) {
        .reinterpret => if (src_ty == .f32 or inst.ty == .f32) (bits & 0xffffffff) else bits,
        .fneg => if (inst.ty == .f32) (bits ^ 0x8000_0000) & 0xffffffff else bits ^ (@as(u64, 1) << 63),
        .fsqrt => if (inst.ty == .f32) @as(u32, @bitCast(@sqrt(@as(f32, @bitCast(@as(u32, @truncate(bits))))))) else @bitCast(@sqrt(@as(f64, @bitCast(bits)))),
        .u64_to_f64 => if (inst.ty == .f32) @as(u32, @bitCast(@as(f32, @floatFromInt(bits)))) else @bitCast(@as(f64, @floatFromInt(bits))),
        .i64_to_f64 => if (inst.ty == .f32) @as(u32, @bitCast(@as(f32, @floatFromInt(@as(i64, @bitCast(bits)))))) else @bitCast(@as(f64, @floatFromInt(@as(i64, @bitCast(bits))))),
        .f64_to_u64 => blk: {
            const f: f64 = if (src_ty == .f32) @as(f32, @bitCast(@as(u32, @truncate(bits)))) else @bitCast(bits);
            if (!std.math.isFinite(f) or f < 0 or f >= 18446744073709551616.0) return error.Abort;
            break :blk @intFromFloat(f);
        },
        .f64_to_i64 => blk: {
            const f: f64 = if (src_ty == .f32) @as(f32, @bitCast(@as(u32, @truncate(bits)))) else @bitCast(bits);
            if (!std.math.isFinite(f) or f < -9223372036854775808.0 or f >= 9223372036854775808.0) return error.Abort;
            break :blk @bitCast(@as(i64, @intFromFloat(f)));
        },
        .float_resize => switch (src_ty) {
            .u16 => switch (inst.ty) {
                .f32 => @as(u32, @bitCast(@as(f32, @floatCast(@as(f16, @bitCast(@as(u16, @truncate(bits)))))))),
                .f64 => @bitCast(@as(f64, @floatCast(@as(f16, @bitCast(@as(u16, @truncate(bits))))))),
                else => return error.Abort,
            },
            .f32 => switch (inst.ty) {
                .f64 => @bitCast(@as(f64, @floatCast(@as(f32, @bitCast(@as(u32, @truncate(bits))))))),
                .u16 => @as(u16, @bitCast(@as(f16, @floatCast(@as(f32, @bitCast(@as(u32, @truncate(bits)))))))),
                else => return error.Abort,
            },
            .f64 => switch (inst.ty) {
                .f32 => @as(u32, @bitCast(@as(f32, @floatCast(@as(f64, @bitCast(bits)))))),
                .u16 => @as(u16, @bitCast(@as(f16, @floatCast(@as(f64, @bitCast(bits)))))),
                else => return error.Abort,
            },
            else => return error.Abort,
        },
        else => return error.Abort,
    } };
}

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
            .interp = .{ .module = module, .a = a },
            .slot_vals = slot_vals,
        };
        if (f.blocks.items.len == 0) return env;
        const b0 = f.blocks.items[0];
        const ops = f.insts.items(.op);

        // Identify candidate stack_allocs in block 0 that are never stored to outside block 0
        // and never escape (only used by direct load/store/gep/copy or passed to readonly calls?
        // Be strictly conservative: only allow direct load/store/gep/copy!).
        var eligible = try l1.DenseBitset.init(a, n);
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
                        env.slot_vals[i] = evalUnary(inst, f.insts.items(.ty)[inst.lhs], src) catch .unknown;
                    }
                },
                .stack_alloc => if (eligible.get(i)) {
                    env.slot_vals[i] = .{ .slot = env.interp.allocSlot(inst.lhs, inst.rhs) catch continue };
                },
                .gep => {
                    const base = env.slot_vals[inst.lhs];
                    const idx = env.slot_vals[inst.rhs];
                    if (base != .unknown and idx != .unknown) {
                        env.slot_vals[i] = env.interp.evalGep(base, idx, inst.aux) catch .unknown;
                    }
                },
                .add => {
                    const lv = env.slot_vals[inst.lhs];
                    const rv = env.slot_vals[inst.rhs];
                    if (lv != .unknown and rv != .unknown) {
                        env.slot_vals[i] = env.interp.evalBinop(inst, f.insts.items(.ty)[inst.lhs], lv, rv) catch .unknown;
                    }
                },
                .store8, .store16, .store32, .store64, .store128 => {
                    const root = origin[inst.lhs];
                    if (root == NONE or !eligible.get(root)) continue;
                    env.interp.store(env.slot_vals[inst.lhs], inst.aux, inst.op.accessWidth(), env.slot_vals[inst.rhs]) catch {
                        // A pointer into the slot may have a value already, so forgetting the slot alone is not enough.
                        if (env.slot_vals[root] == .slot) env.interp.forget(env.slot_vals[root].slot);
                        eligible.clear(root);
                        env.slot_vals[root] = .unknown;
                    };
                    env.last_store = @intCast(i);
                },
                .load8, .load16, .load32, .load64, .load128 => {
                    if (env.slot_vals[inst.lhs] != .unknown) {
                        env.slot_vals[i] = env.interp.load(env.slot_vals[inst.lhs], inst.rhs, inst.op.accessWidth()) catch .unknown;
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
    if (depth == 0 or id >= f.insts.len) return error.Abort;
    if (dom.var_id != NONE and id == dom.var_id) return .{ .word = k };
    if (env.slot_vals[id] != .unknown) return env.slot_vals[id];
    const inst = f.insts.get(id);
    switch (inst.op) {
        .const_u64 => return .{ .word = inst.constVal() },
        .str_ptr => return .{ .rodata = inst.lhs },
        .copy => return evalArgExpr(env, f, inst.lhs, dom, k, depth - 1),
        .reinterpret => {
            const inner = try evalArgExpr(env, f, inst.lhs, dom, k, depth - 1);
            return evalUnary(inst, f.insts.items(.ty)[inst.lhs], inner);
        },
        .gep => {
            const base = try evalArgExpr(env, f, inst.lhs, dom, k, depth - 1);
            const idx = try evalArgExpr(env, f, inst.rhs, dom, k, depth - 1);
            return env.interp.evalGep(base, idx, inst.aux);
        },
        .load8, .load16, .load32, .load64, .load128 => {
            // The entry block comes first, so every other load has a higher number.
            if (id < env.last_store) return error.Abort;
            const ptr = try evalArgExpr(env, f, inst.lhs, dom, k, depth - 1);
            return env.interp.load(ptr, inst.rhs, inst.op.accessWidth());
        },
        .select => {
            const c = try evalArgExpr(env, f, inst.lhs, dom, k, depth - 1);
            const cw = switch (c) {
                .word => |w| w != 0,
                else => return error.Abort,
            };
            return evalArgExpr(env, f, if (cw) inst.rhs else inst.aux, dom, k, depth - 1);
        },
        .add, .sub, .mul, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .udiv, .urem, .cmp_eq, .cmp_ne, .cmp_ult, .cmp_ule => {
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
            return env.interp.evalBinop(inst, f.insts.items(.ty)[inst.lhs], l, r);
        },
        else => return error.Abort,
    }
}

fn emitTableValue(a: Allocator, module: *Module, plan: *Plan, ty: IrType, k_id: ValueId, vals: []const u64) !ValueId {
    var all_same = true;
    var all_bool = true;
    for (vals) |v| {
        if (v != vals[0]) all_same = false;
        if (v > 1) all_bool = false;
    }
    if (all_same) return plan.emit(Inst.makeConst(ty, vals[0]));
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
        std.mem.writeInt(u64, bytes[idx * 8 ..][0..8], v, .little);
    }
    const len = vals.len * 8;
    const off = try module.addAlignedRodata(a, bytes[0..len], 8);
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

fn partialEvalFunc(a: Allocator, scratch: Allocator, module: *Module, fn_idx: usize) !bool {
    const f = &module.functions.items[fn_idx];
    if (f.machine != null or f.attrs.cold or f.blocks.items.len == 0 or f.blocks.items[0].inst_start != 0 or f.insts.len > 4096) return false;
    if (std.mem.findScalar(Op, f.insts.items(.op), .call) == null) return false;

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
        if (callee.machine != null or callee.blocks.items.len == 0 or callee.attrs.noreturn_ or callee.attrs.cold) continue;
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
        for (0..dom.count) |k| {
            var interp = env.interp;
            interp.fuel = max_fuel;
            interp.depth = 0;
            var run_args: [ssa.MAX_PARAMS + 1]Val = undefined;
            if (is_pair) {
                run_args[0] = .{ .slot = interp.allocSlot(16, 16) catch {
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
            const ret = interp.evalCall(target, run_args[0..cargs.len]) catch {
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
            const w0_id = try emitTableValue(a, module, &plan, .u64, dom.var_id, res0[0..dom.count]);
            const w1_id = try emitTableValue(a, module, &plan, .u64, dom.var_id, res1[0..dom.count]);
            _ = try plan.emit(.{ .op = .store64, .ty = .void, .lhs = cargs[0], .rhs = w0_id, .aux = 0 });
            _ = try plan.emit(.{ .op = .store64, .ty = .void, .lhs = cargs[0], .rhs = w1_id, .aux = 8 });
            try plan.replace(@intCast(i), cargs[0]);
        } else {
            const out_id = try emitTableValue(a, module, &plan, ty, dom.var_id, res0[0..dom.count]);
            try plan.replace(@intCast(i), out_id);
        }
    }

    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

/// Run bounded partial evaluation and finite-domain table synthesis over all active functions.
pub fn runModule(a: Allocator, module: *Module, modified: ?[]bool) !u32 {
    var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer arena.deinit();
    var count: u32 = 0;
    for (0..module.functions.items.len) |i| {
        if (modified) |mask| {
            if (!mask[i]) continue;
            mask[i] = false;
        }
        _ = arena.reset(.retain_capacity);
        if (try partialEvalFunc(a, arena.allocator(), module, i)) {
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
    const strs = [_]struct { off: u32, len: u64 }{ .{ .off = s0, .len = 2 }, .{ .off = s1, .len = 3 }, .{ .off = s2, .len = 3 }, .{ .off = s3, .len = 4 } };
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
    try @import("validate.zig").validateModule(a, &m);
    const caller = &m.functions.items[caller_id];
    // Call is gone and replaced by bitmask 0b0101 (= 5) >> k & 1!
    try t.expect(std.mem.findScalar(Op, caller.insts.items(.op), .call) == null);
    var found_mask = false;
    for (caller.insts.items(.op), 0..) |op, i| {
        if (op == .const_u64 and caller.constValueAt(i) == 0b0101) found_mask = true;
    }
    try t.expect(found_mask);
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
        try t.expectEqual(change != .same, std.mem.findScalar(Op, f.insts.items(.op), .call) != null);
    }
}
