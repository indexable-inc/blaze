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
const rules = @import("rules.zig");
const OptStats = @import("driver.zig").OptStats;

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

            // The word folder interprets floating bits as f64, and the
            // backends disagree on what 16-bit arithmetic wraps to.
            if (ty == .f32 or ty == .u16 or (a < orig_n and (tys[a] == .f32 or tys[a] == .u16))) return;

            if (is_const.get(a) and is_const.get(b)) {
                if (foldBinop(cur_op, const_val[a], const_val[b])) |folded| return self.constant(i, ty, folded);
            }
            if (!release) return;

            const is_bool = self.gvn.is_bool;
            if (op.isCompare() or op == .adds_c or op == .subs_b) is_bool.set(i);
            const facts = rules.Facts{
                .ops = ops[0..orig_n],
                .tys = tys[0..orig_n],
                .lhs = lhss[0..orig_n],
                .rhs = rhss[0..orig_n],
                .is_const = is_const,
                .is_bool = is_bool,
                .values = const_val,
            };
            while (rules.apply(&facts, cur_op, a, b)) |found| switch (found) {
                .value => |id| {
                    canonical[i] = id;
                    stats.folded += 1;
                    return;
                },
                .constant => |v| return self.constant(i, ty, v),
                .op => |to| {
                    const l = try self.materialize(to.l) orelse break;
                    const r = try self.materialize(to.r) orelse break;
                    cur_op = to.op;
                    a = l;
                    b = r;
                    ops[i] = cur_op;
                    lhss[i] = a;
                    rhss[i] = b;
                    stats.strength_reduced += 1;
                },
            };

            if (cur_op == .bit_and and is_const.get(b) and const_val[b] == 1) is_bool.set(i);
            _ = try self.intern(i, .{ .op = @backingInt(cur_op), .ty = @backingInt(ty), .lhs = a, .rhs = b, .aux = NONE });
        }

        /// Null when the pass has no room for another constant.
        fn materialize(self: *const Self, operand: rules.Replacement.Operand) !?ValueId {
            const v = switch (operand) {
                .value => |id| return id,
                .constant => |v| v,
            };
            const base = self.canonical.len - max_hoisted;
            const hoisted = self.gvn.hoisted;
            if (v < 64) {
                const id = try getSmallConst(self.scratch, base, hoisted, self.gvn.small, self.is_const, self.const_val, @intCast(v));
                return if (id == NONE) null else id;
            }
            if (hoisted.items.len >= max_hoisted) return null;
            const id: ValueId = @intCast(base + hoisted.items.len);
            try hoisted.append(self.scratch, Inst.makeConst(.u64, v));
            self.is_const.set(id);
            self.const_val[id] = v;
            return id;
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
