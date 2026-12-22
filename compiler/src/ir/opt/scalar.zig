const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const l1 = @import("../../l1_frontier.zig");
const Op = ssa.Op;
const IrType = ssa.IrType;
const Inst = ssa.Inst;
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const NONE = ssa.NONE;
const gvnLookup = @import("gvn.zig").gvnLookup;
const gvnInsert = @import("gvn.zig").gvnInsert;
const getSmallConst = @import("const_fold.zig").getSmallConst;
const GvnKey = @import("gvn.zig").GvnKey;
const GvnSlot = @import("gvn.zig").GvnSlot;
const max_hoisted = @import("const_fold.zig").max_hoisted;
const foldBinop = @import("const_fold.zig").foldBinop;
const OptStats = @import("driver.zig").OptStats;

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

/// Shared scalar facts for one pass. Only release mode owns a value table.
pub fn Scalar(comptime release: bool) type {
    return struct {
        const Self = @This();
        func: *Function,
        scratch: Allocator,
        canonical: []ValueId,
        is_const: l1.DenseBitset,
        const_val: []u64,
        stats: *OptStats,
        gvn: if (release) struct {
            slots: []GvnSlot,
            undo: *std.ArrayListUnmanaged(u32),
            is_bool: l1.DenseBitset,
            hoisted: *std.ArrayListUnmanaged(Inst),
            small: *[64]ValueId,
        } else void,

        /// Return true on insertion. Only newly interned entry constants may
        /// populate the small constant cache.
        pub fn intern(self: *const Self, i: ValueId, key: GvnKey) !bool {
            const slots = self.gvn.slots;
            const mask = slots.len - 1;
            const existing = gvnLookup(slots, mask, key);
            if (existing != NONE) {
                self.canonical[i] = existing;
                self.stats.cse_hits += 1;
                return false;
            }
            try gvnInsert(slots, mask, self.gvn.undo, self.scratch, key, i);
            return true;
        }

        fn constant(self: *const Self, i: ValueId, ty: IrType, value: u64) !void {
            const inst = Inst.makeConst(ty, value);
            self.func.insts.set(i, inst);
            self.is_const.set(i);
            self.const_val[i] = value;
            self.stats.folded += 1;
            if (release) _ = try self.intern(i, .{ .op = @backingInt(inst.op), .ty = @backingInt(ty), .lhs = inst.lhs, .rhs = inst.rhs, .aux = NONE });
        }

        pub fn binary(self: *const Self, i: ValueId, op: Op, ty: IrType) !void {
            const func = self.func;
            const orig_n = func.insts.len;
            const canonical = self.canonical;
            const is_const = self.is_const;
            const const_val = self.const_val;
            const stats = self.stats;
            const ops = func.insts.items(.op);
            const tys = func.insts.items(.ty);
            const lhss = func.insts.items(.lhs);
            const rhss = func.insts.items(.rhs);
            const auxs = func.insts.items(.aux);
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

            // The word folder interprets floating bits as f64.
            if (ty == .f32 or (a < orig_n and tys[a] == .f32)) return;

            // 1. Constant folding when both operands are constants.
            if (is_const.get(a) and is_const.get(b)) {
                if (foldBinop(cur_op, const_val[a], const_val[b])) |folded_val| {
                    return self.constant(i, ty, folded_val);
                }
            }

            // 2. Predicate simplification and same-operand identities.
            if (!release) return;

            const is_bool = self.gvn.is_bool;
            const scratch = self.scratch;
            const hoisted_consts = self.gvn.hoisted;
            const small_const_ids = self.gvn.small;
            if (op.isCompare() or op == .adds_c or op == .subs_b) is_bool.set(i);
            if (op == .bit_or and ty == .u64) {
                if (rotate(func, a, b, is_const, const_val)) |outer| {
                    if (outer.input < orig_n and ops[outer.input] == .bit_or and tys[outer.input] == .u64) {
                        if (rotate(func, lhss[outer.input], rhss[outer.input], is_const, const_val)) |inner| {
                            if (outer.left +% inner.left == 0) {
                                canonical[i] = inner.input;
                                stats.folded += 1;
                                return;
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
                        return;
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
                    return;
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
                    return;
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
                        return;
                    },
                    .cmp_eq, .cmp_le, .cmp_ule => {
                        ops[i] = .const_u64;
                        lhss[i] = 1;
                        rhss[i] = 0;
                        auxs[i] = NONE;
                        is_const.set(i);
                        const_val[i] = 1;
                        stats.folded += 1;
                        return;
                    },
                    .bit_and, .bit_or => {
                        canonical[i] = a;
                        if (is_const.get(a)) {
                            is_const.set(i);
                            const_val[i] = const_val[a];
                        }
                        stats.folded += 1;
                        return;
                    },
                    .add => {
                        // E-graph equivalence: x + x -> x << 1; and (y << k) + (y << k) -> y << (k + 1)!
                        if (a < orig_n and ops[a] == .shl and is_const.get(rhss[a])) {
                            const k = const_val[rhss[a]];
                            if (k < 63) {
                                const k1_id = try getSmallConst(scratch, orig_n, hoisted_consts, small_const_ids, is_const, const_val, @intCast(k + 1));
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
                            const one_id = try getSmallConst(scratch, orig_n, hoisted_consts, small_const_ids, is_const, const_val, 1);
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
                            return;
                        }
                        var id = if (combined == outer) b else if (combined == inner) rhss[a] else NONE;
                        if (id == NONE and combined < 64) {
                            id = try getSmallConst(scratch, orig_n, hoisted_consts, small_const_ids, is_const, const_val, @intCast(combined));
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
                            const shift_id = try getSmallConst(scratch, orig_n, hoisted_consts, small_const_ids, is_const, const_val, shift);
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
                            const shift_id = try getSmallConst(scratch, orig_n, hoisted_consts, small_const_ids, is_const, const_val, shift);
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
                            const mask_id = try getSmallConst(scratch, orig_n, hoisted_consts, small_const_ids, is_const, const_val, @intCast(c - 1));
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
                if (simplified) return;
            }

            // 4. Dominator-scoped GVN / CSE lookup.
            if (cur_op == .bit_and and is_const.get(b) and const_val[b] == 1) is_bool.set(i);
            const key: GvnKey = .{ .op = @backingInt(cur_op), .ty = @backingInt(ty), .lhs = a, .rhs = b, .aux = NONE };

            _ = try self.intern(i, key);
        }

        pub fn unary(self: *const Self, i: ValueId, op: Op, ty: IrType) !void {
            const canonical = self.canonical;
            const lhss = self.func.insts.items(.lhs);
            const is_const = self.is_const;
            const const_val = self.const_val;
            const a = canonical[lhss[i]];
            lhss[i] = a;
            if (ty == .f32) return;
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
                    return self.constant(i, ty, folded_val);
                }
            }
            if (!release) return;
            const key: GvnKey = .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = a, .rhs = NONE, .aux = NONE };

            _ = try self.intern(i, key);
        }
    };
}
