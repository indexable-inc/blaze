const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Op = ssa.Op;
const IrType = ssa.IrType;
const Inst = ssa.Inst;
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const gvnLookup = @import("gvn.zig").gvnLookup;
const gvnInsert = @import("gvn.zig").gvnInsert;
const GvnKey = @import("gvn.zig").GvnKey;
const GvnSlot = @import("gvn.zig").GvnSlot;
const math = std.math;
const mem = std.mem;
const testing = std.testing;
const assert = std.debug.assert;
const heap = std.heap;
/// Instructions that one pass can add. They get the ids after the last one of the function.
pub const max_added = 128;
const max_distributive_phis: u32 = 64;
const max_distributive_arity: u32 = 16;
const max_copy_hops: u32 = 8;
/// A constant stands at the start of the function, any other instruction before the one it was made for.
pub const Added = struct { inst: Inst, before: ValueId = NONE };
const rules = @import("rules.zig");
const vector_rules = @import("vector_rules.zig");
const passes = @import("../passes.zig");
const OptStats = @import("pipeline.zig").OptStats;

/// A constant a debug build already has in this block.
pub const DevConst = struct { val: u64 = 0, ty: IrType = .void, id: ValueId = NONE };

/// Shared scalar facts for one pass. Only release mode owns a value table.
/// The pass itself sees `canonical` as read-only: every replacement of a value
/// is made here, and an algebraic one comes from `rules.zig`.
const explain = @import("../explain.zig");

pub fn Scalar(comptime release: bool, comptime tracing: bool) type {
    return struct {
        const Self = @This();
        func: *Function,
        log: if (tracing) *explain.Scalar else void,
        scratch: Allocator,
        canonical: []ValueId,
        is_const: Bitset,
        const_val: []u64,
        added: *std.ArrayListUnmanaged(Added),
        /// How many read each value, counted when a rule asks for the first time.
        uses: *[]u32,
        stats: *OptStats,
        gvn: if (release) struct {
            slots: []GvnSlot,
            undo: *std.ArrayListUnmanaged(u32),
            is_bool: Bitset,
            small: *[64]ValueId,
            dom: ssa.DomInfo,
            def_block: []const BlockId,
        } else void,

        /// Return true on insertion. Only newly interned entry constants may
        /// populate the small constant cache.
        pub fn intern(self: *const Self, i: ValueId, key: GvnKey) !bool {
            const slots = self.gvn.slots;
            const mask = slots.len - 1;
            const existing = gvnLookup(slots, mask, key);
            if (existing != NONE) {
                if ((key.op == @backingInt(Op.call) or key.op == @backingInt(Op.encoded)) and
                    !mem.eql(ValueId, self.func.callArgsOf(existing), self.func.callArgsOf(i)))
                {
                    return true;
                }
                self.canonical[i] = existing;
                self.stats.cse_hits += 1;
                return false;
            }
            try gvnInsert(slots, mask, self.gvn.undo, self.scratch, key, i);
            return true;
        }

        fn isDistributiveOp(op: Op) bool {
            return switch (op) {
                .add,
                .sub,
                .mul,
                .umulh,
                .smulh,
                .adds_c,
                .subs_b,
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
                .gep,
                .reinterpret,
                .fneg,
                .u64_to_f64,
                .i64_to_f64,
                => true,
                else => false,
            };
        }

        fn isFloatBinaryOp(op: Op) bool {
            return switch (op) {
                .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => true,
                else => false,
            };
        }

        fn blockOf(self: *const Self, id: ValueId) ?BlockId {
            const orig_n = self.func.insts.len;
            if (id < orig_n) {
                const blk = self.gvn.def_block[id];
                return if (blk != NONE) blk else null;
            }
            const idx = id - orig_n;
            if (idx >= self.added.items.len) return null;
            const anchor = self.added.items[idx].before;
            if (anchor == NONE) return 0;
            if (anchor >= orig_n) return null;
            const blk = self.gvn.def_block[anchor];
            return if (blk != NONE) blk else null;
        }

        fn invariantAtBlock(self: *const Self, id: ValueId, phi_block: BlockId) bool {
            if (self.is_const.get(id)) {
                const ty = self.at(id).ty;
                return ty != .u16 and ty != .f32;
            }
            const def_blk = self.blockOf(id) orelse return false;
            return def_blk != phi_block and self.gvn.dom.dominates(def_blk, phi_block);
        }

        fn unwrapVal(self: *const Self, id: ValueId) ValueId {
            const ops = self.func.insts.items(.op);
            const lhss = self.func.insts.items(.lhs);
            const rhss = self.func.insts.items(.rhs);
            var v = self.canonical[id];
            for (0..max_copy_hops) |_| {
                if (v >= ops.len or ops[v] != .copy) break;
                // Preserve scoped Borrow provenance; unwrap only plain copies and Known proofs.
                if (rhss[v] != NONE and ssa.Known.decode(self.func.insts.get(v)) == null) break;
                const next = self.canonical[lhss[v]];
                if (next == v) break;
                v = next;
            }
            return v;
        }

        fn valsEqual(self: *const Self, u: ValueId, v: ValueId) bool {
            if (u == v) return true;
            if (!self.is_const.get(u) or !self.is_const.get(v)) return false;
            const tu = self.at(u).ty;
            const tv = self.at(v).ty;
            if (tu == .u16 or tu == .f32 or tv == .u16 or tv == .f32) return false;
            // Preserve pointer provenance class: never equate `.ptr` constants with integer constants.
            if (tu != tv and !(tu.isInt() and tv.isInt())) return false;
            return self.const_val[u] == self.const_val[v];
        }

        fn phiIncomingFor(self: *const Self, phi_id: ValueId, pred: BlockId, hint_idx: usize) ?ValueId {
            const args = self.func.phiArgsOf(phi_id);
            if (hint_idx < args.len and args[hint_idx].block == pred) return args[hint_idx].value;
            for (args) |inc| {
                if (inc.block == pred) return inc.value;
            }
            return null;
        }

        fn distributiveBlock(self: *const Self, ua: ValueId, ub: ValueId) ?struct { BlockId, bool, bool } {
            const orig_n = self.func.insts.len;
            const ops = self.func.insts.items(.op);
            const a_is_phi = ua < orig_n and ops[ua] == .phi;
            const b_is_phi = ub != NONE and ub < orig_n and ops[ub] == .phi;
            if (ub == NONE) {
                if (!a_is_phi) return null;
                const ba = self.blockOf(ua) orelse return null;
                return .{ ba, true, false };
            }
            if (!a_is_phi and !b_is_phi) return null;
            if (a_is_phi and b_is_phi) {
                const ba = self.blockOf(ua) orelse return null;
                const bb = self.blockOf(ub) orelse return null;
                if (ba == bb) return .{ ba, true, true };
                if (self.gvn.dom.dominates(ba, bb)) return .{ bb, false, true };
                if (self.gvn.dom.dominates(bb, ba)) return .{ ba, true, false };
                return null;
            }
            if (a_is_phi) {
                const ba = self.blockOf(ua) orelse return null;
                if (!self.invariantAtBlock(ub, ba)) return null;
                return .{ ba, true, false };
            }
            const bb = self.blockOf(ub) orelse return null;
            if (!self.invariantAtBlock(ua, bb)) return null;
            return .{ bb, false, true };
        }

        fn matchesAlgebraicIdentity(
            self: *const Self,
            op: Op,
            ty: IrType,
            aux: u32,
            a_p: ValueId,
            b_p: ValueId,
            z_p: ValueId,
        ) bool {
            if (isFloatBinaryOp(op)) return false;
            const ac: ?u64 = if (self.is_const.get(a_p) and self.at(a_p).ty.isInt()) self.const_val[a_p] else null;
            const bc: ?u64 = if (self.is_const.get(b_p) and self.at(b_p).ty.isInt()) self.const_val[b_p] else null;
            const zc: ?u64 = if (ty != .ptr and self.is_const.get(z_p) and self.at(z_p).ty.isInt())
                self.const_val[z_p]
            else
                null;
            const full = math.maxInt(u64);
            return switch (op) {
                .add => (bc == 0 and self.valsEqual(z_p, a_p)) or (ac == 0 and self.valsEqual(z_p, b_p)),
                .sub => (bc == 0 and self.valsEqual(z_p, a_p)) or (self.valsEqual(a_p, b_p) and zc == 0),
                .mul => (bc == 1 and self.valsEqual(z_p, a_p)) or
                    (ac == 1 and self.valsEqual(z_p, b_p)) or
                    ((ac == 0 or bc == 0) and zc == 0),
                .umulh => (ac == 0 or bc == 0 or ac == 1 or bc == 1) and zc == 0,
                .smulh => (ac == 0 or bc == 0) and zc == 0,
                .adds_c => (ac == 0 or bc == 0) and zc == 0,
                .subs_b => (bc == 0 or self.valsEqual(a_p, b_p)) and zc == 0,
                .bit_and => ((ac == 0 or bc == 0) and zc == 0) or
                    (bc == full and self.valsEqual(z_p, a_p)) or
                    (ac == full and self.valsEqual(z_p, b_p)) or
                    (self.valsEqual(a_p, b_p) and self.valsEqual(z_p, a_p)),
                .bit_or => (bc == 0 and self.valsEqual(z_p, a_p)) or
                    (ac == 0 and self.valsEqual(z_p, b_p)) or
                    ((ac == full or bc == full) and zc == full) or
                    (self.valsEqual(a_p, b_p) and self.valsEqual(z_p, a_p)),
                .bit_xor => (bc == 0 and self.valsEqual(z_p, a_p)) or
                    (ac == 0 and self.valsEqual(z_p, b_p)) or
                    (self.valsEqual(a_p, b_p) and zc == 0),
                .shl, .lsr, .asr, .ror => ((bc != null and (bc.? & 63) == 0) and self.valsEqual(z_p, a_p)) or
                    (ac == 0 and zc == 0),
                .ror32 => ac == 0 and zc == 0,
                .cmp_eq, .cmp_le, .cmp_ule => self.valsEqual(a_p, b_p) and zc == 1,
                .cmp_ne, .cmp_lt, .cmp_ult => self.valsEqual(a_p, b_p) and zc == 0,
                .gep => (bc == 0 or aux == 0) and self.valsEqual(z_p, a_p),
                else => false,
            };
        }

        fn affinePart(self: *const Self, id: ValueId) struct { base: ValueId, off: u64 } {
            const x = self.at(id);
            if (x.ty != .u64) return .{ .base = id, .off = 0 };
            if (x.op == .add) {
                const l = self.unwrapVal(x.lhs);
                const r = self.unwrapVal(x.rhs);
                if (self.is_const.get(r) and
                    self.at(r).ty.isInt() and
                    self.at(r).ty != .u16 and
                    self.at(l).ty == .u64)
                {
                    return .{ .base = l, .off = self.const_val[r] };
                }
                if (self.is_const.get(l) and
                    self.at(l).ty.isInt() and
                    self.at(l).ty != .u16 and
                    self.at(r).ty == .u64)
                {
                    return .{ .base = r, .off = self.const_val[l] };
                }
            } else if (x.op == .sub) {
                const l = self.unwrapVal(x.lhs);
                const r = self.unwrapVal(x.rhs);
                if (self.is_const.get(r) and
                    self.at(r).ty.isInt() and
                    self.at(r).ty != .u16 and
                    self.at(l).ty == .u64)
                {
                    return .{ .base = l, .off = 0 -% self.const_val[r] };
                }
            }
            return .{ .base = id, .off = 0 };
        }

        fn matchesAffineEdge(self: *const Self, op: Op, ty: IrType, a_p: ValueId, b_p: ValueId, z_p: ValueId) bool {
            if (ty != .u64 or (op != .add and op != .sub)) return false;
            const ac: ?u64 = if (self.is_const.get(a_p) and self.at(a_p).ty.isInt()) self.const_val[a_p] else null;
            const bc: ?u64 = if (self.is_const.get(b_p) and self.at(b_p).ty.isInt()) self.const_val[b_p] else null;
            const zc: ?u64 = if (self.is_const.get(z_p) and self.at(z_p).ty.isInt()) self.const_val[z_p] else null;
            const pz = self.affinePart(z_p);
            if (op == .add) {
                if (bc) |c| {
                    const pa = self.affinePart(a_p);
                    if (self.valsEqual(pa.base, pz.base) and self.at(pa.base).ty == .u64 and pa.off +% c == pz.off) {
                        return true;
                    }
                }
                if (ac) |c| {
                    const pb = self.affinePart(b_p);
                    if (self.valsEqual(pb.base, pz.base) and self.at(pb.base).ty == .u64 and pb.off +% c == pz.off) {
                        return true;
                    }
                }
                return false;
            }
            if (bc) |c| {
                const pa = self.affinePart(a_p);
                if (self.valsEqual(pa.base, pz.base) and self.at(pa.base).ty == .u64 and pa.off -% c == pz.off) {
                    return true;
                }
            }
            if (zc) |c| {
                const pa = self.affinePart(a_p);
                const pb = self.affinePart(b_p);
                if (self.valsEqual(pa.base, pb.base) and self.at(pa.base).ty == .u64 and pa.off -% pb.off == c) {
                    return true;
                }
            }
            return false;
        }

        fn matchesDistributiveEdge(
            self: *const Self,
            inst_id: ValueId,
            op: Op,
            ty: IrType,
            aux: u32,
            raw_a: ValueId,
            raw_b: ValueId,
            raw_z: ValueId,
        ) bool {
            const a_p = self.unwrapVal(raw_a);
            const z_p = self.unwrapVal(raw_z);
            if (z_p == inst_id) return false;
            const ta = self.at(a_p).ty;
            if (ta == .u16 or ta == .f32) return false;
            const z_inst = self.at(z_p);
            if (raw_b == NONE) {
                if (z_inst.op == op and z_inst.ty == ty) {
                    const zl = self.unwrapVal(z_inst.lhs);
                    if (self.valsEqual(zl, a_p) and self.at(zl).ty == ta) return true;
                }
                if (ty != .ptr and ta != .ptr and z_inst.ty != .ptr and
                    self.is_const.get(a_p) and self.is_const.get(z_p) and z_inst.ty != .u16 and z_inst.ty != .f32)
                {
                    if (ssa.meaning.unary(op, ta, ty, self.const_val[a_p])) |folded| {
                        if (folded == self.const_val[z_p]) return true;
                    }
                }
                return op == .reinterpret and ta == ty and self.valsEqual(z_p, a_p);
            }
            const b_p = self.unwrapVal(raw_b);
            const tb = self.at(b_p).ty;
            if (tb == .u16 or tb == .f32) return false;
            if (z_inst.op == op and z_inst.ty == ty and (op != .gep or z_inst.aux == aux)) {
                const zl = self.unwrapVal(z_inst.lhs);
                const zr = self.unwrapVal(z_inst.rhs);
                if ((self.valsEqual(zl, a_p) and self.valsEqual(zr, b_p)) or
                    (op.isCommutative() and self.valsEqual(zl, b_p) and self.valsEqual(zr, a_p)))
                {
                    return true;
                }
            }
            if (op != .gep and !isFloatBinaryOp(op) and ty != .ptr and
                self.is_const.get(a_p) and self.is_const.get(b_p) and self.is_const.get(z_p))
            {
                if (ta.isInt() and tb.isInt() and z_inst.ty.isInt() and z_inst.ty != .u16) {
                    if (ssa.meaning.binary(op, self.const_val[a_p], self.const_val[b_p])) |folded| {
                        if (folded == self.const_val[z_p]) return true;
                    }
                }
            }
            if (self.matchesAlgebraicIdentity(op, ty, aux, a_p, b_p, z_p)) return true;
            return self.matchesAffineEdge(op, ty, a_p, b_p, z_p);
        }

        fn phiMatchesAllPreds(
            self: *const Self,
            i: ValueId,
            op: Op,
            ty: IrType,
            aux: u32,
            anchor_args: []const ssa.PhiIncoming,
            ua: ValueId,
            ub: ValueId,
            lhs_is_phi: bool,
            rhs_is_phi: bool,
            z: ValueId,
        ) bool {
            const rpo_num = self.gvn.dom.rpo_num;
            for (anchor_args, 0..) |inc, idx| {
                const pred = inc.block;
                if (pred >= rpo_num.len or rpo_num[pred] == NONE) continue;
                const raw_a = if (lhs_is_phi) inc.value else ua;
                const raw_b = if (ub == NONE)
                    NONE
                else if (rhs_is_phi)
                    (if (lhs_is_phi) (self.phiIncomingFor(ub, pred, idx) orelse return false) else inc.value)
                else
                    ub;
                const raw_z = self.phiIncomingFor(z, pred, idx) orelse return false;
                if (!self.matchesDistributiveEdge(i, op, ty, aux, raw_a, raw_b, raw_z)) return false;
            }
            return true;
        }

        /// Reuses an existing same-block PHI `z` when `op(phi(a_p), phi(b_p))` (or `op(phi(a_p), inv)`)
        /// equals `z`'s incoming value on every reachable predecessor `p` of that PHI block.
        fn lookupPhiDistributive(
            self: *const Self,
            i: ValueId,
            op: Op,
            ty: IrType,
            a: ValueId,
            b: ValueId,
            aux: u32,
        ) ?ValueId {
            if (!isDistributiveOp(op) or ty == .u16 or ty == .f32) return null;
            const ops = self.func.insts.items(.op);
            const ua = self.unwrapVal(a);
            const ub = if (b != NONE) self.unwrapVal(b) else NONE;
            const ta = self.at(ua).ty;
            if (ta == .u16 or ta == .f32) return null;
            if (ub != NONE) {
                const tb = self.at(ub).ty;
                if (tb == .u16 or tb == .f32) return null;
                if (isFloatBinaryOp(op)) {
                    if (ty != .f64 and ty != .i1) return null;
                } else if (ty != .u64 and ty != .i1 and ty != .ptr) {
                    return null;
                }
            }
            const phi_block, const lhs_is_phi, const rhs_is_phi = self.distributiveBlock(ua, ub) orelse return null;
            const anchor_phi = if (lhs_is_phi) ua else ub;
            const anchor_args = self.func.phiArgsOf(anchor_phi);
            if (anchor_args.len == 0 or anchor_args.len > max_distributive_arity) return null;

            const rpo_num = self.gvn.dom.rpo_num;
            var reachable_preds: u32 = 0;
            for (anchor_args) |inc| {
                if (inc.block < rpo_num.len and rpo_num[inc.block] != NONE) reachable_preds += 1;
            }
            if (reachable_preds == 0) return null;

            const blk = self.func.blocks.items[phi_block];
            const phi_end = @min(blk.inst_end, blk.inst_start + 1 + max_distributive_phis);
            var z: u32 = blk.inst_start + 1;
            while (z < phi_end and ops[z] == .phi) : (z += 1) {
                const target = self.canonical[z];
                if (target == i) continue;
                if (self.at(target).ty != ty) continue;
                if (self.func.insts.items(.rhs)[z] > max_distributive_arity) continue;
                if (self.phiMatchesAllPreds(i, op, ty, aux, anchor_args, ua, ub, lhs_is_phi, rhs_is_phi, z)) {
                    assert(target != i);
                    assert(self.at(target).ty == ty);
                    return target;
                }
            }
            return null;
        }

        fn internDistributive(
            self: *const Self,
            i: ValueId,
            op: Op,
            ty: IrType,
            a: ValueId,
            b: ValueId,
            aux: u32,
        ) !void {
            const key: GvnKey = .{
                .op = @backingInt(op),
                .ty = @backingInt(ty),
                .lhs = a,
                .rhs = b,
                .aux = aux,
            };
            const slots = self.gvn.slots;
            const mask = slots.len - 1;
            const existing = gvnLookup(slots, mask, key);
            if (existing != NONE) {
                self.alias(i, existing);
                self.stats.cse_hits += 1;
                return;
            }
            if (self.lookupPhiDistributive(i, op, ty, a, b, aux)) |phi_val| {
                self.alias(i, phi_val);
                self.stats.cse_hits += 1;
                try gvnInsert(slots, mask, self.gvn.undo, self.scratch, key, phi_val);
                return;
            }
            try gvnInsert(slots, mask, self.gvn.undo, self.scratch, key, i);
        }

        /// `intern` for an instruction with a list of arguments.
        pub fn interned(self: *const Self, i: ValueId) !bool {
            const x = self.func.insts.get(i);
            // The hash only selects a candidate. Compare every argument in intern.
            var hash: u32 = 0;
            for (self.func.callArgsOf(i)) |arg| hash = (hash *% 16777619) ^ arg;
            return self.intern(i, .{
                .op = @backingInt(x.op),
                .ty = @backingInt(x.ty),
                .lhs = hash,
                .rhs = x.rhs,
                .aux = x.aux,
            });
        }

        pub fn identity(a: Allocator, n: usize) ![]ValueId {
            const map = try a.alloc(ValueId, n);
            for (map, 0..) |*id, i| id.* = @intCast(i);
            return map;
        }

        /// Of the function, or added.
        fn at(self: *const Self, id: ValueId) Inst {
            const n = self.func.insts.len;
            return if (id < n) self.func.insts.get(id) else self.added.items[id - n].inst;
        }

        fn alias(self: *const Self, i: ValueId, id: ValueId) void {
            // Never alias an integer instruction directly to a non-integer GP value (`.ptr`, `.quad_lo`, `.quad_hi`):
            // integer-only ops (`u64_to_f64`, `i64_to_f64`, `select` cond) require `.isInt()`. Preserve the integer
            // type with `.reinterpret`.
            const src_ty = self.at(id).ty;
            if (src_ty.isIntOrPtr() and !src_ty.isInt() and self.func.insts.items(.ty)[i].isInt()) {
                if (self.func.insts.items(.op)[i] == .phi) return;
                self.func.insts.items(.op)[i] = .reinterpret;
                self.func.insts.items(.lhs)[i] = id;
                self.func.insts.items(.rhs)[i] = NONE;
                self.func.insts.items(.aux)[i] = NONE;
                return;
            }
            self.canonical[i] = id;
            if (self.is_const.get(id)) {
                self.is_const.set(i);
                self.const_val[i] = self.const_val[id];
            }
        }

        /// An operand of which an instruction reads only the low end may be what that end was taken from. A value of
        /// less than a register goes from one instruction to the next through a word, which none of them needs.
        pub fn lowEnds(self: *const Self, i: ValueId) void {
            const code: ssa.Encoded = @bitCast(self.func.insts.items(.aux)[i]);
            const vectors = self.func.insts.items(.ty)[i].isVector();
            const start = self.func.insts.items(.lhs)[i];
            for (self.func.call_args.items[start..][0..self.func.insts.items(.rhs)[i]], 0..) |*arg, j| {
                const bytes = code.reads(j) orelse continue;
                while (true) {
                    const x = self.at(arg.*);
                    const word = if (!vectors)
                        arg.*
                    else switch (if (x.op == .v128) ssa.VectorOp.decode(x.aux) orelse break else break) {
                        .vsplat64, .vwords => x.lhs,
                        .vsplat32 => if (bytes == 4) x.lhs else break,
                        else => break,
                    };
                    const low = self.lowEnd(word, bytes);
                    if (vectors) {
                        const from = self.at(low);
                        if (from.op != .v128 or from.aux != ssa.VectorOp.vword0.encode()) break;
                        arg.* = self.canonical[from.lhs];
                    } else {
                        if (low == arg.*) break;
                        arg.* = low;
                    }
                    self.stats.folded += 1;
                }
            }
        }

        /// A word with the same low bytes, without what only clears the ones above.
        fn lowEnd(self: *const Self, word: ValueId, bytes: u32) ValueId {
            const keeps = (@as(u64, 1) << @intCast(8 * bytes - 1) << 1) -% 1;
            var v = word;
            while (true) {
                const x = self.at(v);
                if (x.op != .bit_and or !self.is_const.get(x.rhs) or self.const_val[x.rhs] & keeps != keeps) return v;
                if (!self.at(x.lhs).ty.isInt()) return v;
                v = self.canonical[x.lhs];
            }
        }

        fn facts(self: *const Self) rules.Facts {
            const n = self.func.insts.len;
            const insts = &self.func.insts;
            return .{
                .ops = insts.items(.op)[0..n],
                .tys = insts.items(.ty)[0..n],
                .lhs = insts.items(.lhs)[0..n],
                .rhs = insts.items(.rhs)[0..n],
                .aux = insts.items(.aux)[0..n],
                .is_const = self.is_const,
                .is_bool = if (release) self.gvn.is_bool else .{ .words = &.{}, .bit_len = 0 },
                .values = self.const_val,
            };
        }

        pub fn copy(self: *const Self, i: ValueId) void {
            const insts = &self.func.insts;
            const source = self.canonical[insts.items(.lhs)[i]];
            const knows = ssa.Known.decode(insts.get(i)) != null;
            if (insts.items(.rhs)[i] == NONE or knows and !release or self.localObject(source)) {
                return self.alias(i, source);
            }
            // It says something of the value from here on.
            insts.items(.lhs)[i] = source;
        }

        /// The word itself. Whoever goes to an address has no use for what a copy says of it.
        fn plain(self: *const Self, id: ValueId) ValueId {
            const insts = &self.func.insts;
            var v = self.canonical[id];
            while (v < insts.len and insts.items(.op)[v] == .copy and ssa.Known.decode(insts.get(v)) != null) {
                v = self.canonical[insts.items(.lhs)[v]];
            }
            return v;
        }

        /// Passes that ask whether an object escapes must see each use of its address.
        fn localObject(self: *const Self, id: ValueId) bool {
            const insts = &self.func.insts;
            var v = id;
            for (0..4) |_| {
                if (v >= insts.len or insts.items(.op)[v] != .gep and insts.items(.op)[v] != .reinterpret) break;
                v = self.canonical[insts.items(.lhs)[v]];
            }
            return v < insts.len and insts.items(.op)[v] == .stack_alloc;
        }

        /// A phi is its only incoming value, if it has only one besides itself.
        /// `f` and `phi(f, 0)` are the same question, so no second test makes a boolean of it.
        pub fn phi(self: *const Self, i: ValueId) void {
            const start = self.func.insts.items(.lhs)[i];
            const count = self.func.insts.items(.rhs)[i];
            var same: ValueId = NONE;
            var trivial = true;
            for (self.func.phi_incomings.items[start .. start + count]) |*inc| {
                // Only canonicalize values that are already strictly dominated/processed;
                // back-edge values have canonical[v] == v initially so this is always safe.
                inc.value = self.canonical[inc.value];
                if (inc.value == i or inc.value == same) continue;
                if (same == NONE) same = inc.value else trivial = false;
            }
            if (!trivial or same == NONE) {
                if (!release) return;
                const known = self.facts();
                for (self.func.phi_incomings.items[start .. start + count]) |inc| {
                    if (inc.value != i and !rules.atMostOne(&known, inc.value)) return;
                }
                return self.gvn.is_bool.set(i);
            }
            const same_ty = self.at(same).ty;
            if (same_ty.isIntOrPtr() and !same_ty.isInt() and self.func.insts.items(.ty)[i].isInt()) return;
            self.alias(i, same);
            self.stats.folded += 1;
        }

        fn unwrapLocalAddr(self: *const Self, start: ValueId, extra: u32) ?struct { base: ValueId, disp: u32 } {
            const known = self.facts();
            var v = start;
            var disp: u64 = extra;
            for (0..12) |_| {
                if (v >= known.ops.len) return null;
                switch (known.ops[v]) {
                    .stack_alloc, .str_ptr => {
                        if (v == start or disp > math.maxInt(u32)) return null;
                        return .{ .base = v, .disp = @intCast(disp) };
                    },
                    .copy => v = self.canonical[known.lhs[v]],
                    .reinterpret => {
                        if ((known.tys[v] == .u64 or known.tys[v] == .ptr) and
                            known.lhs[v] < known.tys.len and
                            (known.tys[known.lhs[v]] == .ptr or known.tys[known.lhs[v]] == .u64))
                        {
                            v = self.canonical[known.lhs[v]];
                        } else return null;
                    },
                    .add => {
                        const l = self.canonical[known.lhs[v]];
                        const r = self.canonical[known.rhs[v]];
                        if (self.is_const.get(r)) {
                            disp = math.add(u64, disp, self.const_val[r]) catch return null;
                            v = l;
                        } else if (self.is_const.get(l)) {
                            disp = math.add(u64, disp, self.const_val[l]) catch return null;
                            v = r;
                        } else return null;
                    },
                    .gep => {
                        const r = self.canonical[known.rhs[v]];
                        if (!self.is_const.get(r)) return null;
                        const delta = math.mul(u64, self.const_val[r], known.aux[v]) catch return null;
                        disp = math.add(u64, disp, delta) catch return null;
                        v = self.canonical[known.lhs[v]];
                    },
                    else => return null,
                }
            }
            return null;
        }

        fn unwrapLocalBase(self: *const Self, start: ValueId) ?ValueId {
            const addr = self.unwrapLocalAddr(start, 0) orelse return null;
            return if (addr.disp == 0) addr.base else null;
        }

        /// Logical inverse of an integer comparison (total order only; excludes floats).
        fn inverseCmpKey(op: Op, ty: IrType, lhs: ValueId, rhs: ValueId) ?GvnKey {
            const inv: struct { op: Op, l: ValueId, r: ValueId } = switch (op) {
                .cmp_ult => .{ .op = .cmp_ule, .l = rhs, .r = lhs },
                .cmp_ule => .{ .op = .cmp_ult, .l = rhs, .r = lhs },
                .cmp_lt => .{ .op = .cmp_le, .l = rhs, .r = lhs },
                .cmp_le => .{ .op = .cmp_lt, .l = rhs, .r = lhs },
                .cmp_eq => .{ .op = .cmp_ne, .l = lhs, .r = rhs },
                .cmp_ne => .{ .op = .cmp_eq, .l = lhs, .r = rhs },
                else => return null,
            };
            return .{
                .op = @backingInt(inv.op),
                .ty = @backingInt(ty),
                .lhs = inv.l,
                .rhs = inv.r,
                .aux = NONE,
            };
        }

        fn requiredBits(upper_bound: u64) u64 {
            return if (upper_bound == 0) 0 else @as(u64, math.maxInt(u64)) >> @intCast(@clz(upper_bound));
        }

        fn isWordType(self: *const Self, id: ValueId) bool {
            const ty = self.at(id).ty;
            return ty == .u64 or ty == .i1;
        }

        fn condImpliesMaskedEqual(self: *const Self, cmp: Inst, x: ValueId, mask: u64, want_true: bool) bool {
            if (!cmp.op.isCompare()) return false;
            if (cmp.lhs >= self.canonical.len or cmp.rhs >= self.canonical.len) return false;
            const cl = self.canonical[cmp.lhs];
            const cr = self.canonical[cmp.rhs];
            if (self.at(cl).ty != .u64 or self.at(cr).ty != .u64) return false;
            switch (cmp.op) {
                .cmp_ult => {
                    if (want_true and cl == x and self.is_const.get(cr)) {
                        const c = self.const_val[cr];
                        if (c == 0) return true;
                        const req = requiredBits(c - 1);
                        return (mask & req) == req;
                    }
                    if (!want_true and cr == x and self.is_const.get(cl)) {
                        const req = requiredBits(self.const_val[cl]);
                        return (mask & req) == req;
                    }
                    return false;
                },
                .cmp_ule => {
                    if (want_true and cl == x and self.is_const.get(cr)) {
                        const req = requiredBits(self.const_val[cr]);
                        return (mask & req) == req;
                    }
                    if (!want_true and cr == x and self.is_const.get(cl)) {
                        const c = self.const_val[cl];
                        if (c == 0) return true;
                        const req = requiredBits(c - 1);
                        return (mask & req) == req;
                    }
                    return false;
                },
                .cmp_eq, .cmp_ne => {
                    if ((cmp.op == .cmp_eq) != want_true) return false;
                    if (cl == x and self.is_const.get(cr)) {
                        const c = self.const_val[cr];
                        return (c & mask) == c;
                    }
                    if (cr == x and self.is_const.get(cl)) {
                        const c = self.const_val[cl];
                        return (c & mask) == c;
                    }
                    const tested = if (self.is_const.get(cr) and self.const_val[cr] == 0)
                        cl
                    else if (self.is_const.get(cl) and self.const_val[cl] == 0)
                        cr
                    else
                        return false;
                    const t_inst = self.at(tested);
                    if (t_inst.op != .bit_and or t_inst.ty != .u64) return false;
                    const tl = self.canonical[t_inst.lhs];
                    const tr = self.canonical[t_inst.rhs];
                    const test_mask: u64 = if (tl == x and self.is_const.get(tr))
                        self.const_val[tr]
                    else if (tr == x and self.is_const.get(tl))
                        self.const_val[tl]
                    else
                        return false;
                    return (mask | test_mask) == math.maxInt(u64);
                },
                else => return false,
            }
        }

        /// Folds `select(cond, x, x & mask)` (and swapped arms) to `x & mask` whenever taking the
        /// unmasked `x` arm implies every bit cleared by `mask` is already zero in `x`.
        fn foldSelectMask(self: *const Self, cond: ValueId, yes: ValueId, no: ValueId) ?ValueId {
            const c_id = self.canonical[cond];
            const cmp = self.at(c_id);
            if (!cmp.op.isCompare()) return null;
            for ([_]struct { unmasked: ValueId, masked: ValueId, want_true: bool }{
                .{ .unmasked = yes, .masked = no, .want_true = true },
                .{ .unmasked = no, .masked = yes, .want_true = false },
            }) |pair| {
                const m_inst = self.at(pair.masked);
                if (m_inst.op != .bit_and or m_inst.ty != .u64) continue;
                const x = self.canonical[pair.unmasked];
                if (self.at(x).ty != .u64) continue;
                const ml = self.canonical[m_inst.lhs];
                const mr = self.canonical[m_inst.rhs];
                const mask: u64 = if (ml == x and self.is_const.get(mr))
                    self.const_val[mr]
                else if (mr == x and self.is_const.get(ml))
                    self.const_val[ml]
                else
                    continue;
                if (self.condImpliesMaskedEqual(cmp, x, mask, pair.want_true)) return pair.masked;
            }
            return null;
        }

        const FactoredSelect = struct {
            op: Op,
            common: ValueId,
            other_yes: ValueId,
            other_no: ValueId,
            common_on_lhs: bool,
        };

        /// Recognizes `select(c, op(x, a), op(x, b))` for pure total integer binary ops so `op` can be
        /// factored outside the select, reducing instruction count and exposing mask folds / reductions.
        fn selectCommonOp(self: *const Self, yes: ValueId, no: ValueId) ?FactoredSelect {
            const y_inst = self.at(yes);
            const n_inst = self.at(no);
            if (y_inst.op != n_inst.op or y_inst.ty != .u64 or n_inst.ty != .u64) return null;
            switch (y_inst.op) {
                .add, .sub, .bit_and, .bit_or, .bit_xor => {},
                else => return null,
            }
            const yl = self.canonical[y_inst.lhs];
            const yr = self.canonical[y_inst.rhs];
            const nl = self.canonical[n_inst.lhs];
            const nr = self.canonical[n_inst.rhs];
            if (!self.isWordType(yl) or !self.isWordType(yr) or !self.isWordType(nl) or !self.isWordType(nr)) {
                return null;
            }
            if (y_inst.op == .sub) {
                if (yl == nl) {
                    return .{ .op = .sub, .common = yl, .other_yes = yr, .other_no = nr, .common_on_lhs = true };
                }
                if (yr == nr) {
                    return .{ .op = .sub, .common = yr, .other_yes = yl, .other_no = nl, .common_on_lhs = false };
                }
                return null;
            }
            if (yl == nl) {
                return .{ .op = y_inst.op, .common = yl, .other_yes = yr, .other_no = nr, .common_on_lhs = true };
            }
            if (yl == nr) {
                return .{ .op = y_inst.op, .common = yl, .other_yes = yr, .other_no = nl, .common_on_lhs = true };
            }
            if (yr == nl) {
                return .{ .op = y_inst.op, .common = yr, .other_yes = yl, .other_no = nr, .common_on_lhs = true };
            }
            if (yr == nr) {
                return .{ .op = y_inst.op, .common = yr, .other_yes = yl, .other_no = nl, .common_on_lhs = true };
            }
            return null;
        }

        fn beforeSelect(
            self: *const Self,
            i: ValueId,
            ty: IrType,
            cond: ValueId,
            yes: ValueId,
            no: ValueId,
        ) Allocator.Error!?ValueId {
            const key: GvnKey = .{
                .op = @backingInt(Op.select),
                .ty = @backingInt(ty),
                .lhs = cond,
                .rhs = yes,
                .aux = no,
            };
            const existing = gvnLookup(self.gvn.slots, self.gvn.slots.len - 1, key);
            if (existing != NONE) return existing;
            if (self.added.items.len >= self.gvn.slots.len / 2) return null;
            const id = self.room() orelse return null;
            try self.added.append(self.scratch, .{
                .inst = .{ .op = .select, .ty = ty, .lhs = cond, .rhs = yes, .aux = no },
                .before = i,
            });
            try gvnInsert(self.gvn.slots, self.gvn.slots.len - 1, self.gvn.undo, self.scratch, key, id);
            const known = self.facts();
            if (rules.isBool(&known, .select, yes, no)) self.gvn.is_bool.set(id);
            return id;
        }

        /// Select and gep: three operands, of which gep's last is its scale.
        pub fn ternary(self: *const Self, i: ValueId, comptime op: Op, ty: IrType) Allocator.Error!void {
            const insts = &self.func.insts;
            var a = if (op == .gep) self.plain(insts.items(.lhs)[i]) else self.canonical[insts.items(.lhs)[i]];
            if (op == .gep) {
                if (self.unwrapLocalBase(a)) |root| {
                    a = root;
                    self.stats.folded += 1;
                }
            }
            var b = self.canonical[insts.items(.rhs)[i]];
            var c = if (op == .gep) insts.items(.aux)[i] else self.canonical[insts.items(.aux)[i]];
            if (op == .select and release and a < insts.len) {
                const cond = insts.get(a);
                if (cond.op == .cmp_eq and self.is_const.get(cond.rhs) and self.const_val[cond.rhs] == 0 and
                    cond.lhs < self.gvn.is_bool.bit_len and self.gvn.is_bool.get(cond.lhs) and
                    cond.lhs < insts.len and insts.items(.ty)[cond.lhs].isInt())
                {
                    a = cond.lhs;
                    mem.swap(ValueId, &b, &c);
                    self.stats.folded += 1;
                } else if (cond.op == .bit_xor and self.is_const.get(cond.rhs) and self.const_val[cond.rhs] == 1 and
                    cond.lhs < self.gvn.is_bool.bit_len and self.gvn.is_bool.get(cond.lhs) and
                    cond.lhs < insts.len and insts.items(.ty)[cond.lhs].isInt())
                {
                    a = cond.lhs;
                    mem.swap(ValueId, &b, &c);
                    self.stats.folded += 1;
                } else if (cond.lhs < insts.len and cond.rhs < insts.len and
                    insts.items(.ty)[cond.lhs] != .u16 and insts.items(.ty)[cond.rhs] != .u16)
                {
                    if (inverseCmpKey(cond.op, cond.ty, cond.lhs, cond.rhs)) |inv_key| {
                        const earlier = gvnLookup(self.gvn.slots, self.gvn.slots.len - 1, inv_key);
                        if (earlier != NONE and earlier < a and try self.useCount(a) <= 1) {
                            a = earlier;
                            mem.swap(ValueId, &b, &c);
                            self.stats.cse_hits += 1;
                        }
                    }
                }
            }
            insts.items(.lhs)[i] = a;
            insts.items(.rhs)[i] = b;
            insts.items(.aux)[i] = c;
            const known = self.facts();
            var proof: explain.Rule = undefined;
            if (rules.rewriteWith(&known, .{ .op = op }, .{ a, b, c }, if (tracing) &proof else {})) |found| replaced: {
                switch (found) {
                    .value => |v| {
                        if (tracing) try self.log.rule(i, insts.get(i), proof, v);
                        self.stats.folded += 1;
                        return self.alias(i, v);
                    },
                    .constant => |v| {
                        try self.constant(i, ty, v);
                        if (tracing) try self.log.rule(i, insts.get(i), proof, i);
                        return;
                    },
                    // One instruction takes the place of one, so an address stays as it is.
                    .address => unreachable,
                    .op => |to| {
                        if (!try self.worth(to)) break :replaced;
                        const l = try self.materialize(i, to.l) orelse break :replaced;
                        const r = try self.materialize(i, to.r) orelse break :replaced;
                        const third = if (to.third) |operand|
                            try self.materialize(i, operand) orelse break :replaced
                        else
                            NONE;
                        if (tracing) try self.log.rule(i, insts.get(i), proof, null);
                        self.stats.folded += 1;
                        const result: ssa.IrType = if (to.op.isCompare()) .i1 else ty;
                        insts.set(i, .{ .op = to.op, .ty = result, .lhs = l, .rhs = r, .aux = third });
                        return if (to.third == null)
                            self.binary(i, to.op, result)
                        else
                            self.ternary(i, .select, result);
                    },
                }
            }
            if (!release) return;
            if (op == .select and ty == .u64) {
                if (self.foldSelectMask(a, b, c)) |masked| {
                    self.stats.folded += 1;
                    return self.alias(i, masked);
                }
                if (self.selectCommonOp(b, c)) |factored| {
                    const folded_inner: ?ValueId = if (factored.other_yes == factored.other_no)
                        factored.other_yes
                    else if (self.foldSelectMask(a, factored.other_yes, factored.other_no)) |masked|
                        masked
                    else if (rules.rewrite(&known, .{ .op = .select }, .{
                        a,
                        factored.other_yes,
                        factored.other_no,
                    })) |r|
                        switch (r) {
                            .value => |v| v,
                            else => null,
                        }
                    else
                        null;
                    const inner_opt: ?ValueId = folded_inner orelse blk: {
                        if (try self.useCount(b) > 1 and try self.useCount(c) > 1) break :blk null;
                        break :blk try self.beforeSelect(i, ty, a, factored.other_yes, factored.other_no);
                    };
                    if (inner_opt) |inner| {
                        const lhs = if (factored.common_on_lhs) factored.common else inner;
                        const rhs = if (factored.common_on_lhs) inner else factored.common;
                        insts.set(i, .{ .op = factored.op, .ty = ty, .lhs = lhs, .rhs = rhs });
                        self.stats.folded += 1;
                        return self.binary(i, factored.op, ty);
                    }
                }
            }
            if (op != .gep and rules.isBool(&known, op, b, c)) self.gvn.is_bool.set(i);
            if (op == .gep) {
                try self.internDistributive(i, op, ty, a, b, c);
            } else {
                _ = try self.intern(i, .{ .op = @backingInt(op), .ty = @backingInt(ty), .lhs = a, .rhs = b, .aux = c });
            }
        }

        /// Moves constant steps of the address into the access's displacement.
        pub fn address(self: *const Self, i: ValueId, disp: *u32) void {
            const base = &self.func.insts.items(.lhs)[i];
            base.* = self.plain(base.*);
            const known = self.facts();
            for (0..8) |_| {
                // Inlined calls pass stack homes through word registers and scoped borrow copies.
                // A local stack slot or rodata literal already carries stronger provenance.
                const v = base.*;
                if (self.unwrapLocalAddr(v, disp.*)) |addr| {
                    base.* = addr.base;
                    disp.* = addr.disp;
                    self.stats.folded += 1;
                    continue;
                }
                if (v < known.ops.len and
                    known.ops[v] == .reinterpret and
                    known.tys[v] == .u64 and
                    known.lhs[v] < known.tys.len and
                    known.tys[known.lhs[v]] == .ptr)
                {
                    base.* = self.plain(known.lhs[v]);
                    self.stats.folded += 1;
                    continue;
                }
                const found = rules.rewrite(&known, .address, .{ base.*, disp.*, NONE }) orelse return;
                base.* = self.plain(found.address.base);
                disp.* = found.address.disp;
                self.stats.folded += 1;
            }
        }

        /// The words of a vector that was made of words, a vector of the two words of another, and `vector_rules`.
        /// True when nothing is left of the instruction.
        pub fn vector(self: *const Self, i: ValueId, block_start: ValueId) !bool {
            const insts = &self.func.insts;
            const x = insts.get(i);
            const op = ssa.VectorOp.decode(x.aux) orelse return false;
            const known = self.facts();
            if (if (passes.runs(.masks)) vector_rules.rewrite(&known, x.aux, x.lhs, x.rhs) else null) |found| {
                switch (found) {
                    .value => |id| {
                        self.alias(i, self.canonical[id]);
                        self.stats.folded += 1;
                        return true;
                    },
                    .word => |value| {
                        try self.constant(i, x.ty, value);
                        return true;
                    },
                    .turned => |turned| {
                        // Folding `or`/`xor` of two shifts into `vroli` is only profitable when neither shift
                        // stays live for another reader (except half-width rotations, which lower to a single
                        // `REV` instruction on AArch64).
                        if (release and
                            (op == .vor128 or op == .vxor128) and
                            ssa.VectorOp.decode(turned.aux) == .vroli and
                            !isHalfRotate(ssa.VectorOp.turn(turned.aux).?) and
                            (try self.useCount(x.lhs) > 1 or try self.useCount(x.rhs) > 1))
                        {
                            return false;
                        }
                        // A vector has the type of its operation. Sixteen bytes are the same register under each.
                        insts.items(.aux)[i] = turned.aux;
                        insts.items(.ty)[i] = ssa.VectorOp.decode(turned.aux).?.valueType();
                        insts.items(.lhs)[i] = self.canonical[turned.of];
                        insts.items(.rhs)[i] = self.canonical[turned.of];
                        self.stats.folded += 1;
                        return false;
                    },
                    .turned_twice => |turned| {
                        const of = self.canonical[turned.of];
                        const first_ty = ssa.VectorOp.decode(turned.first).?.valueType();
                        const existing = if (release) self.lookupTurn(first_ty, of, turned.first) else NONE;
                        // A live half-width rotation lowers to a single `REV` on AArch64 and cannot
                        // share a materialized shift; keep the rotation operand while still lowering
                        // any variable outer shift to its immediate form (`turned.aux`).
                        const keep_half_rot = existing == NONE and
                            release and
                            x.lhs < insts.len and
                            insts.items(.op)[x.lhs] == .v128 and
                            ssa.VectorOp.decode(insts.items(.aux)[x.lhs]) == .vroli and
                            isHalfRotate(ssa.VectorOp.turn(insts.items(.aux)[x.lhs]).?) and
                            try self.useCount(x.lhs) > 1;
                        const first_id = if (existing != NONE)
                            existing
                        else if (keep_half_rot)
                            x.lhs
                        else blk: {
                            const anchor = self.shiftAnchor(i, block_start, x.lhs, of);
                            break :blk try self.turnedBefore(anchor, first_ty, of, turned.first) orelse x.lhs;
                        };
                        if (first_id == x.lhs and x.aux == turned.aux) return false;
                        insts.items(.aux)[i] = turned.aux;
                        insts.items(.ty)[i] = ssa.VectorOp.decode(turned.aux).?.valueType();
                        insts.items(.lhs)[i] = first_id;
                        insts.items(.rhs)[i] = first_id;
                        self.stats.folded += 1;
                        return false;
                    },
                    .joined => |joined| {
                        insts.items(.aux)[i] = joined.op.encode();
                        insts.items(.ty)[i] = joined.op.valueType();
                        insts.items(.lhs)[i] = self.canonical[joined.x];
                        insts.items(.rhs)[i] = self.canonical[joined.y];
                        self.stats.folded += 1;
                        return false;
                    },
                    .zeros, .ones => {
                        const same = vector_rules.spelled(found);
                        insts.items(.aux)[i] = same.encode();
                        insts.items(.ty)[i] = same.valueType();
                        insts.items(.rhs)[i] = x.lhs;
                        self.stats.folded += 1;
                        return false;
                    },
                }
            }
            const from = self.at(x.lhs);
            switch (op) {
                .vroli => if (release) {
                    // If one half of a non-half-width rotation is already computed above `i`, reuse it via
                    // `vor128` instead of lowering `vroli` and recomputing the same shift twice.
                    // Half-width rotations stay `vroli` because AArch64 lowers them to a single `REV`.
                    if (ssa.VectorOp.turn(x.aux)) |t| {
                        assert(t.by > 0);
                        assert(t.by < t.width);
                        if (isHalfRotate(t)) return false;
                        const ty = ssa.VectorOp.vshli.valueType();
                        const shl_aux = (ssa.VectorOp.Turn{ .width = t.width, .by = t.by }).encode(.vshli);
                        const shr_aux = (ssa.VectorOp.Turn{ .width = t.width, .by = t.width - t.by }).encode(.vshri);
                        const has_shl = self.lookupTurn(ty, x.lhs, shl_aux);
                        const has_shr = self.lookupTurn(ty, x.lhs, shr_aux);
                        if (has_shl != NONE or has_shr != NONE) {
                            const left = if (has_shl != NONE)
                                has_shl
                            else
                                try self.turnedBefore(i, ty, x.lhs, shl_aux) orelse return false;
                            const right = if (has_shr != NONE)
                                has_shr
                            else
                                try self.turnedBefore(i, ty, x.lhs, shr_aux) orelse return false;
                            insts.items(.aux)[i] = ssa.VectorOp.vor128.encode();
                            insts.items(.ty)[i] = ssa.VectorOp.vor128.valueType();
                            insts.items(.lhs)[i] = left;
                            insts.items(.rhs)[i] = right;
                            self.stats.folded += 1;
                            return false;
                        }
                    }
                    return false;
                } else return false,
                .vword0, .vword1 => {
                    if (from.op != .v128) return false;
                    const word = switch (ssa.VectorOp.decode(from.aux) orelse return false) {
                        .vwords => if (op == .vword0) from.lhs else from.rhs,
                        .vsplat64 => from.lhs,
                        else => return false,
                    };
                    if (self.at(word).ty != .u64) return false;
                    self.alias(i, self.canonical[word]);
                },
                .vwords => {
                    const other = self.at(x.rhs);
                    if (from.op == .v128 and other.op == .v128 and from.lhs == other.lhs and
                        from.aux == ssa.VectorOp.vword0.encode() and other.aux == ssa.VectorOp.vword1.encode())
                    {
                        self.alias(i, self.canonical[from.lhs]);
                    } else {
                        if (x.lhs == x.rhs) insts.items(.aux)[i] = ssa.VectorOp.vsplat64.encode();
                        return false;
                    }
                },
                else => return false,
            }
            self.stats.folded += 1;
            return true;
        }

        /// Load i of `width` bytes reads what a store of v of that width left.
        pub fn loaded(self: *const Self, i: ValueId, v: ValueId, width: u8, ty: IrType) !void {
            const insts = &self.func.insts;
            if (width == 16) {
                self.alias(i, v);
                self.stats.folded += 1;
                return;
            }
            const from = self.at(v).ty;
            if (from != ty and (from.isFloat() or ty.isFloat())) {
                // The same bits in the other file of registers. A mask is for words alone.
                insts.items(.op)[i] = .reinterpret;
                insts.items(.lhs)[i] = v;
                insts.items(.rhs)[i] = NONE;
                self.stats.folded += 1;
                return self.unary(i, .reinterpret, ty);
            }
            const known = self.facts();
            const found = switch (width) {
                inline 1, 2, 4, 8 => |bytes| rules.rewrite(&known, comptime switch (bytes) {
                    1 => .low8,
                    2 => .low16,
                    4 => .low32,
                    8 => .low64,
                    else => unreachable,
                }, .{ v, NONE, NONE }).?,
                else => unreachable,
            };
            if (found == .value) {
                self.alias(i, v);
                self.stats.folded += 1;
                return;
            }
            const to = found.op;
            if (self.is_const.get(v)) {
                const old = self.const_val[v];
                const mask = switch (to.r) {
                    .value => |id| self.const_val[id],
                    .constant => |c| c,
                    .inner => unreachable,
                };
                const new = ssa.meaning.binary(to.op, old, mask).?;
                if (new != old) return self.constant(i, ty, new);
                self.alias(i, v);
                self.stats.folded += 1;
                return;
            }
            const mask = try self.materialize(i, to.r) orelse return;
            insts.items(.op)[i] = to.op;
            insts.items(.lhs)[i] = v;
            insts.items(.rhs)[i] = mask;
            self.stats.folded += 1;
            try self.binary(i, to.op, ty);
        }

        /// Debug builds share equal constants of one block, without a table.
        pub fn shareConst(self: *const Self, i: ValueId, ty: IrType, block: *[64]DevConst) void {
            const c = self.const_val[i];
            const entry = &block[@as(usize, @truncate(c ^ (c >> 17) ^ @as(u64, @backingInt(ty)) *% 0x9e3779b9)) & 63];
            if (entry.id != NONE and entry.ty == ty and entry.val == c) {
                self.canonical[i] = entry.id;
                self.stats.cse_hits += 1;
            } else entry.* = .{ .val = c, .ty = ty, .id = i };
        }

        /// Forward block references can leave chains. Flatten once before DCE.
        /// Reuses the dead constant flags as marks.
        pub fn flatten(self: *const Self) !void {
            const canonical = self.canonical;
            const visited = self.is_const;
            visited.clearAll();
            var path: std.ArrayListUnmanaged(ValueId) = .empty;
            for (canonical[0..self.func.insts.len], 0..) |parent, id| {
                if (parent == id) continue;
                var root: ValueId = @intCast(id);
                // Unreachable cycles of trivial phis may have no external value.
                while (canonical[root] != root and !visited.get(root)) {
                    visited.set(root);
                    try path.append(self.scratch, root);
                    root = canonical[root];
                }
                if (visited.get(root)) canonical[root] = root;
                for (path.items) |v| {
                    canonical[v] = root;
                    visited.clear(v);
                }
                path.clearRetainingCapacity();
            }
            for (self.func.phi_incomings.items) |*inc| inc.value = canonical[inc.value];
        }

        fn constant(self: *const Self, i: ValueId, ty: IrType, value: u64) !void {
            const inst = Inst.makeConst(ty, value);
            self.func.insts.set(i, inst);
            self.is_const.set(i);
            self.const_val[i] = value;
            self.stats.folded += 1;
            if (release) {
                _ = try self.intern(i, .{
                    .op = @backingInt(inst.op),
                    .ty = @backingInt(ty),
                    .lhs = inst.lhs,
                    .rhs = inst.rhs,
                    .aux = NONE,
                });
            }
        }

        /// Whether `id` is the sum of the bytes of a word, which is how a count of its bits ends.
        fn total(self: *const Self, id: ValueId) bool {
            const insts = &self.func.insts;
            if (id >= insts.len or insts.items(.op)[id] != .lsr) return false;
            const by = self.canonical[insts.items(.rhs)[id]];
            const sum = self.canonical[insts.items(.lhs)[id]];
            if (!self.is_const.get(by) or
                self.const_val[by] != 56 or
                sum >= insts.len or
                insts.items(.op)[sum] != .mul)
            {
                return false;
            }
            for ([_]ValueId{ self.canonical[insts.items(.lhs)[sum]], self.canonical[insts.items(.rhs)[sum]] }) |side| {
                if (self.is_const.get(side) and self.const_val[side] == 0x0101_0101_0101_0101) return true;
            }
            return false;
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
                if (ssa.meaning.binary(cur_op, const_val[a], const_val[b])) |folded| {
                    return self.constant(i, ty, folded);
                }
            }
            if (!release) return;

            const known = self.facts();
            // Rust reference validity excludes zero and fixes low address bits.
            if (a < orig_n and is_const.get(b) and (cur_op == .cmp_eq or cur_op == .cmp_ne or cur_op == .bit_and)) {
                if (func.borrow(a)) |proof| {
                    if (proof.alignment != 0) {
                        if (cur_op == .bit_and and const_val[b] < proof.alignment) return self.constant(i, ty, 0);
                        if (cur_op != .bit_and and const_val[b] == 0) {
                            return self.constant(i, ty, @intFromBool(cur_op == .cmp_ne));
                        }
                    }
                }
            }
            const root = @import("root");
            if (!(@hasDecl(root, "keep_bounds") and root.keep_bounds) and
                cur_op == .cmp_ult and
                a < orig_n and
                tys[a] == .u64 and
                is_const.get(b) and
                known.below(a, const_val[b]))
                return self.constant(i, ty, 1);
            var proof: explain.Rule = undefined;
            if (cur_op == .bit_and and ty == .u64 and is_const.get(b) and known.fitsMask(a, const_val[b])) {
                // Bounds alone are not a rule. Only claim a table match
                // when it produces the very value we are forwarding.
                if (tracing) {
                    const match = rules.applyWith(&known, cur_op, a, b, &proof);
                    const proven = if (match) |r| switch (r) {
                        .value => |v| v == a,
                        .op => |o| o.op == ops[a] and
                            o.l == .value and
                            o.l.value == lhss[a] and
                            o.r == .value and
                            o.r.value == rhss[a],
                        else => false,
                    } else false;
                    try self.log.rule(i, func.insts.get(i), if (proven) proof else null, a);
                }
                self.alias(i, a);
                stats.folded += 1;
                return;
            }
            if (foldThreeWay(&known, cur_op, a, b)) |found| switch (found) {
                .constant => |v| return self.constant(i, ty, v),
                .cmp => |to| {
                    cur_op = to.op;
                    a = canonical[to.lhs];
                    b = canonical[to.rhs];
                    if (cur_op.isCommutative()) {
                        const a_is_c = is_const.get(a);
                        const b_is_c = is_const.get(b);
                        if ((a_is_c and !b_is_c) or (a_is_c == b_is_c and a > b)) {
                            const tmp = a;
                            a = b;
                            b = tmp;
                        }
                    }
                    ops[i] = cur_op;
                    tys[i] = .i1;
                    lhss[i] = a;
                    rhss[i] = b;
                    stats.strength_reduced += 1;
                    if (is_const.get(a) and is_const.get(b)) {
                        if (ssa.meaning.binary(cur_op, const_val[a], const_val[b])) |v| {
                            return self.constant(i, ty, v);
                        }
                    }
                },
            };
            // The target has one instruction for a count of bits, whose last step is a shift. It stays apart from the
            // next one.
            while (if (cur_op == .lsr and self.total(a))
                null
            else
                rules.applyWith(&known, cur_op, a, b, if (tracing) &proof else {})) |found|
            {
                switch (found) {
                    .value => |id| {
                        if (tracing) try self.log.rule(i, func.insts.get(i), proof, id);
                        self.alias(i, id);
                        stats.folded += 1;
                        return;
                    },
                    .constant => |v| {
                        if (tracing) try self.log.rule(i, func.insts.get(i), proof, null);
                        return self.constant(i, ty, v);
                    },
                    .op => |to| {
                        if (!try self.worth(to)) break;
                        const l = try self.materialize(i, to.l) orelse break;
                        const r = try self.materialize(i, to.r) orelse break;
                        if (to.third) |operand| {
                            const third = try self.materialize(i, operand) orelse break;
                            if (tracing) try self.log.rule(i, func.insts.get(i), proof, null);
                            func.insts.set(i, .{ .op = .select, .ty = ty, .lhs = l, .rhs = r, .aux = third });
                            stats.strength_reduced += 1;
                            return self.ternary(i, .select, ty);
                        }
                        if (tracing) try self.log.rule(i, func.insts.get(i), proof, null);
                        cur_op = to.op;
                        a = l;
                        b = r;
                        ops[i] = cur_op;
                        if (cur_op.isCompare()) tys[i] = .i1;
                        lhss[i] = a;
                        rhss[i] = b;
                        stats.strength_reduced += 1;
                    },
                    .address => unreachable,
                }
            }

            // Test the same addend in both orderings so a no-carry branch also settles a carry test.
            if (cur_op == .cmp_ult or cur_op == .cmp_ule) {
                const sum, const old = if (cur_op == .cmp_ult) .{ a, b } else .{ b, a };
                if (otherAddend(&known, sum, old)) |other| {
                    if (cur_op == .cmp_ult) b = other else a = other;
                    lhss[i] = a;
                    rhss[i] = b;
                    stats.strength_reduced += 1;
                }
            }
            if (rules.isBool(&known, cur_op, b, NONE)) self.gvn.is_bool.set(i);
            try self.internDistributive(i, cur_op, tys[i], a, b, NONE);
        }

        fn ensureUses(self: *const Self) !void {
            if (self.uses.len != 0) return;
            const f = self.func;
            self.uses.* = try self.scratch.alloc(u32, f.insts.len);
            @memset(self.uses.*, 0);
            for (0..f.insts.len) |i| {
                var inputs = f.operands(i);
                while (inputs.next()) |input| {
                    if (input.value < f.insts.len) {
                        self.uses.*[input.value] += 1;
                    }
                }
            }
        }

        fn useCount(self: *const Self, id: ValueId) !u32 {
            try self.ensureUses();
            return if (id < self.uses.len) self.uses.*[id] else 0;
        }

        /// Two instructions for one are worth it if one of those that the old one read goes with it.
        fn worth(self: *const Self, to: @FieldType(rules.Replacement, "op")) !bool {
            if (to.l != .inner and to.r != .inner and (to.third orelse to.l) != .inner) return true;
            try self.ensureUses();
            for (to.freed) |id| if (id < self.uses.len and self.uses.*[id] <= 1) return true;
            return false;
        }

        /// What instruction `i` can read. Null when the pass has no room for another one.
        fn materialize(self: *const Self, i: ValueId, operand: rules.Replacement.Operand) Allocator.Error!?ValueId {
            return switch (operand) {
                .value => |id| id,
                .constant => |v| self.shared(v),
                .inner => |to| self.before(i, to),
            };
        }

        fn room(self: *const Self) ?ValueId {
            return if (self.added.items.len < max_added) @intCast(self.func.insts.len + self.added.items.len) else null;
        }

        fn shared(self: *const Self, v: u64) !?ValueId {
            const small = release and v < 64;
            if (small and self.gvn.small[@intCast(v)] != NONE) return self.gvn.small[@intCast(v)];
            // At most max_added of them, so this scan is of bounded cost.
            const base = self.func.insts.len;
            for (self.added.items, base..) |x, id| {
                if (x.before == NONE and self.const_val[id] == v) return @intCast(id);
            }
            const id = self.room() orelse return null;
            try self.added.append(self.scratch, .{ .inst = Inst.makeConst(.u64, v) });
            self.is_const.set(id);
            self.const_val[id] = v;
            if (small) self.gvn.small[@intCast(v)] = id;
            return id;
        }

        /// The inner instruction of a rule: one of the same value that stands above `i`, or a new one before it.
        fn before(self: *const Self, i: ValueId, to: rules.Replacement.Inner) !?ValueId {
            var sides: [2]ValueId = undefined;
            for (&sides, [_]rules.Replacement.Plain{ to.l, to.r }) |*id, side| {
                id.* = try self.materialize(i, .of(side)) orelse return null;
                // The rules are about words. A pointer or a float is not one.
                if (!self.is_const.get(id.*) and self.at(id.*).ty != .u64) return null;
            }
            if (to.op.isCommutative() and
                (self.is_const.get(sides[0]) or !self.is_const.get(sides[1]) and sides[0] > sides[1]))
            {
                mem.swap(ValueId, &sides[0], &sides[1]);
            }
            const x: Inst = .{
                .op = to.op,
                .ty = if (to.op.isCompare()) .i1 else .u64,
                .lhs = sides[0],
                .rhs = sides[1],
            };
            const key: GvnKey = .{
                .op = @backingInt(x.op),
                .ty = @backingInt(x.ty),
                .lhs = x.lhs,
                .rhs = x.rhs,
                .aux = NONE,
            };
            if (release) {
                const same = gvnLookup(self.gvn.slots, self.gvn.slots.len - 1, key);
                if (same != NONE) return same;
            }
            // The table has twice the places that the function's own values need. It must not fill up.
            if (release and self.added.items.len >= self.gvn.slots.len / 2) return null;
            const id = self.room() orelse return null;
            try self.added.append(self.scratch, .{ .inst = x, .before = i });
            if (release) {
                try gvnInsert(self.gvn.slots, self.gvn.slots.len - 1, self.gvn.undo, self.scratch, key, id);
                if (x.op.isCompare()) self.gvn.is_bool.set(id);
            }
            return id;
        }

        fn isHalfRotate(turn: ssa.VectorOp.Turn) bool {
            return turn.width != 8 and 2 * turn.by == turn.width;
        }

        /// Place a newly materialized inner shift before a same-block `vroli` of `of` when
        /// `dce_layout`'s per-block ascending `before` order allows it, so the next pass can share it.
        fn shiftAnchor(self: *const Self, i: ValueId, block_start: ValueId, src: ValueId, of: ValueId) ValueId {
            const ops = self.func.insts.items(.op);
            if (src <= block_start or src >= i or src >= ops.len or ops[src] != .v128) return i;
            if (ssa.VectorOp.decode(self.func.insts.items(.aux)[src]) != .vroli) return i;
            if (self.func.insts.items(.lhs)[src] != of) return i;
            for (self.added.items) |entry| if (entry.before > src and entry.before <= i) return i;
            return src;
        }

        fn lookupTurn(self: *const Self, ty: IrType, of: ValueId, aux: u32) ValueId {
            return gvnLookup(self.gvn.slots, self.gvn.slots.len - 1, .{
                .op = @backingInt(Op.v128),
                .ty = @backingInt(ty),
                .lhs = of,
                .rhs = of,
                .aux = aux,
            });
        }

        /// The inner vector shift of a rule: an identical one standing above `i`, or a new one before it.
        fn turnedBefore(self: *const Self, i: ValueId, ty: IrType, of: ValueId, aux: u32) !?ValueId {
            const x: Inst = .{ .op = .v128, .ty = ty, .lhs = of, .rhs = of, .aux = aux };
            const key: GvnKey = .{
                .op = @backingInt(x.op),
                .ty = @backingInt(ty),
                .lhs = of,
                .rhs = of,
                .aux = aux,
            };
            if (release) {
                const same = gvnLookup(self.gvn.slots, self.gvn.slots.len - 1, key);
                if (same != NONE) return same;
            }
            if (release and self.added.items.len >= self.gvn.slots.len / 2) return null;
            const id = self.room() orelse return null;
            try self.added.append(self.scratch, .{ .inst = x, .before = i });
            if (release) try gvnInsert(self.gvn.slots, self.gvn.slots.len - 1, self.gvn.undo, self.scratch, key, id);
            return id;
        }

        pub fn unary(self: *const Self, i: ValueId, op: Op, ty: IrType) !void {
            const canonical = self.canonical;
            const lhss = self.func.insts.items(.lhs);
            const is_const = self.is_const;
            const const_val = self.const_val;
            const a = canonical[lhss[i]];
            lhss[i] = a;
            // A forwarded scalar field may still carry its storage mask.
            // Reinterpreting the bits as f32 observes only the low word.
            if (op == .reinterpret and ty.isFloat() and a < self.func.insts.len) {
                const ops = self.func.insts.items(.op);
                const tys = self.func.insts.items(.ty);
                var bits = a;
                if (ty == .f32 and ops[bits] == .bit_and) {
                    const mask = self.func.insts.items(.rhs)[bits];
                    if (is_const.get(mask) and const_val[mask] == 0xffffffff) bits = lhss[bits];
                }
                if (bits < ops.len and tys[bits] == ty) {
                    self.alias(i, bits);
                    self.stats.folded += 1;
                    return;
                }
                if (bits < ops.len and
                    ops[bits] == .reinterpret and
                    tys[bits] == .u64 and
                    lhss[bits] < tys.len and
                    tys[lhss[bits]] == ty)
                {
                    self.alias(i, lhss[bits]);
                    self.stats.folded += 1;
                    return;
                }
            }
            if (op != .reinterpret and is_const.get(a)) {
                const from = if (a < self.func.insts.len) self.func.insts.items(.ty)[a] else .u64;
                if (ssa.meaning.unary(op, from, ty, const_val[a])) |v| return self.constant(i, ty, v);
            }
            if (!release or ty == .f32) return;
            try self.internDistributive(i, op, ty, a, NONE, NONE);
        }
    };
}

test "inliner recovers field addresses and exact float bits after word argument casts" {
    const a = testing.allocator;
    for ([_]u64{ 0xffffffff, 0x7fffffff }) |mask| {
        var b = try ssa.SsaBuilder.init(a, "field", &.{ .ptr, .f32 }, .f32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const base = try b.param(0);
        const x = try b.param(1);
        const word = try b.reinterpret(x, .u64);
        try b.store32(try b.reinterpret(base, .u64), word, 4);
        try b.ret(try b.reinterpret(try b.bitAnd(word, try b.constU64(mask)), .f32));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const store = mem.findScalar(Op, f.insts.items(.op), .store32).?;
        try testing.expectEqual(Op.param, f.insts.get(f.insts.get(store).lhs).op);
        const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
        try testing.expectEqual(mask == 0xffffffff, result.op == .param);
    }
}

test "a shift of lanes by a number, and one by the whole width, have the type of what they become" {
    const a = testing.allocator;
    const Shift = struct { op: ssa.VectorOp, by: u64, twice: bool };
    for ([_]Shift{
        .{ .op = .vshl_u32x4, .by = 5, .twice = false },
        .{ .op = .vshr_u16x8, .by = 9, .twice = true },
        .{ .op = .vshr_i64x2, .by = 40, .twice = true },
    }) |x| {
        var b = try ssa.SsaBuilder.init(a, "shift", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ty = x.op.valueType();
        var v = try b.load128(ty, try b.param(0), 0);
        const lane: u64 = switch (x.op.shifts().?) {
            2 => 0x0001_0001_0001_0001,
            4 => 0x0000_0001_0000_0001,
            else => 1,
        };
        const by = try b.v128(.vsplat64, try b.constU64(lane * x.by), NONE);
        for (0..if (x.twice) 2 else 1) |_| v = try b.v128(x.op, v, by);
        try b.store128(try b.param(1), v, 0);
        try b.ret(null);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            if (op == .v128) try testing.expect(ssa.VectorOp.decode(aux) != x.op);
        }
    }
}

test "a float that a store left is read as a word through its bits" {
    const a = testing.allocator;
    for ([_]IrType{ .f32, .f64 }) |ty| {
        var b = try ssa.SsaBuilder.init(a, "word", &.{ty}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const at = try b.stackAlloc(8, 8);
        const x = try b.param(0);
        if (ty == .f32) try b.store32(at, x, 0) else try b.store64(at, x, 0);
        const word = if (ty == .f32) try b.load32(at, 0) else try b.load64(at, 0);
        try b.ret(try b.add(word, try b.constU64(1)));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        for (ops) |op| try testing.expect(!op.isLoad());
        const bits = f.insts.get(mem.findScalar(Op, ops, .reinterpret).?);
        try testing.expectEqual(ty, f.insts.items(.ty)[bits.lhs]);
    }
}

test "borrow copy over stack slot unwraps for memory access and promotes" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "borrowed_slot", &.{.u64}, .u64);
    defer b.deinit();
    const bb0 = try b.createBlock();
    b.switchToBlock(bb0);
    const slot = try b.stackAlloc(8, 8);
    try b.store64(slot, try b.param(0), 0);
    const word = try b.reinterpret(slot, .u64);
    const one = try b.constU64(1);
    const scoped = try b.bitXor(word, one);
    const loaded = try b.load64(scoped, 0);
    try b.ret(loaded);
    var f = try b.finish();
    defer f.deinit(a);
    const xor_id = mem.findScalar(Op, f.insts.items(.op), .bit_xor).?;
    const word_id = f.insts.items(.lhs)[xor_id];
    f.insts.set(xor_id, .{
        .op = .copy,
        .ty = .u64,
        .lhs = word_id,
        .rhs = @bitCast(ssa.Borrow{ .input = 0, .exclusive = true, .alignment = 8, .bytes = 8 }),
        .aux = 1,
    });
    _ = try @import("pipeline.zig").optimizeFunc(a, &f);
    try ssa.validateFunc(a, &f, null);
    try testing.expect(mem.findScalar(Op, f.insts.items(.op), .stack_alloc) == null);
    try testing.expect(mem.findScalar(Op, f.insts.items(.op), .load64) == null);
}

test "only a reference folds a null test and the low bits implied by alignment" {
    const a = testing.allocator;
    for ([_]bool{ false, true }) |known| {
        var b = try ssa.SsaBuilder.init(a, "address", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        if (known) b.insts.items(.rhs)[p] = @bitCast(ssa.Borrow{ .input = 0, .alignment = 8 });
        const zero = try b.cmp(.cmp_eq, p, try b.constU64(0));
        const low = try b.bitAnd(p, try b.constU64(7));
        try b.ret(try b.select(.u64, zero, try b.constU64(1), low));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const result = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try testing.expectEqual(known, result.op == .const_u64);
        if (known) try testing.expectEqual(0, result.constVal());
    }
}

test "select of one and zero needs a proven boolean to reuse its condition" {
    const a = testing.allocator;
    const pipeline = @import("pipeline.zig");
    for ([_]bool{ false, true }) |release| {
        for ([_]bool{ false, true }) |proven| {
            var b = try ssa.SsaBuilder.init(a, "tag", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const value = try b.param(0);
            const flag = if (proven) try b.cmp(.cmp_ult, value, try b.constU64(42)) else value;
            try b.ret(try b.select(.u64, flag, try b.constU64(1), try b.constU64(0)));
            var f = try b.finish();
            defer f.deinit(a);
            _ = if (release) try pipeline.optimizeFunc(a, &f) else try pipeline.optimizeFuncDev(a, &f);
            try ssa.validateFunc(a, &f, null);
            const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
            try testing.expectEqual(if (release and proven) Op.cmp_ult else Op.select, result.op);
        }
    }
}

test "the overflow comparison lets the sum replace its accumulator" {
    const a = testing.allocator;
    for ([_]Op{ .cmp_ult, .cmp_lt, .cmp_ule, .cmp_le }) |op| {
        var b = try ssa.SsaBuilder.init(a, "carry", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const amount = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(body);
        b.switchToBlock(body);
        const old = try b.readVar(0, body);
        const sum = try b.add(old, amount);
        try b.writeVar(0, body, sum);
        const inverse = op == .cmp_ule or op == .cmp_le;
        if (inverse) {
            try b.branch(try b.cmp(op, old, sum), body, exit);
        } else {
            try b.branch(try b.cmp(op, sum, old), exit, body);
        }
        b.switchToBlock(exit);
        try b.ret(sum);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const cmp = mem.findScalar(Op, f.insts.items(.op), op) orelse return error.MissingComparison;
        const operand = if (inverse) f.insts.items(.lhs)[cmp] else f.insts.items(.rhs)[cmp];
        try testing.expectEqual(
            if (op == .cmp_ult or op == .cmp_ule) Op.param else Op.phi,
            f.insts.items(.op)[operand],
        );
    }
}

test "unsigned bounds remove only redundant low masks" {
    const a = testing.allocator;
    for ([_]struct { factor: u64, mask: u64, redundant: bool }{
        .{ .factor = 65537, .mask = 0xffffffff, .redundant = true },
        .{ .factor = 65538, .mask = 0xffffffff, .redundant = false },
        .{ .factor = 3, .mask = 0xfffffffe, .redundant = false },
        .{ .factor = math.maxInt(u64), .mask = 0xffffffff, .redundant = false },
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "unsigned", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const word = try b.bitAnd(try b.param(0), try b.constU64(65535));
        const product = try b.mul(word, try b.constU64(case.factor));
        const mixed = try b.bitXor(product, word);
        try b.ret(try b.bitAnd(mixed, try b.constU64(case.mask)));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
        try testing.expectEqual(if (case.redundant) Op.bit_xor else Op.bit_and, result.op);
    }
}

test "a remainder plus an offset fits only up to the last slot" {
    const a = testing.allocator;
    for ([_]u64{ 10, 11 }) |len| {
        var b = try ssa.SsaBuilder.init(a, "slot", &.{.u64}, .i1);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const remainder = try b.urem(try b.param(0), try b.constU64(10));
        const slot = try b.add(remainder, try b.constU64(1));
        try b.ret(try b.cmp(.cmp_ult, slot, try b.constU64(len)));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
        try testing.expectEqual(if (len == 11) Op.const_u64 else Op.cmp_ult, result.op);
        if (len == 11) try testing.expectEqual(@as(u64, 1), result.constVal());
    }
}

/// Whether `x` is from 48 to 57, with `more` of the two comparisons read by something else as well. `again` asks for
/// the distance from 48 a second time, and keeps it in memory on the way if `kept`.
fn digit(a: Allocator, more: u2, again: bool, kept: bool) !Function {
    var b = try ssa.SsaBuilder.init(a, "digit", &.{ .u64, .ptr }, .u64);
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const low = try b.constU64(48);
    const sides = [_]ValueId{ try b.cmp(.cmp_ule, low, x), try b.cmp(.cmp_ule, x, try b.constU64(57)) };
    const inside = try b.reinterpret(try b.bitAnd(sides[0], sides[1]), .u64);
    for (sides, 0..) |side, i| {
        if (i < more) try b.store64(try b.param(1), try b.reinterpret(side, .u64), @intCast(8 * i));
    }
    if (!again) {
        try b.ret(inside);
        return b.finish();
    }
    var distance = try b.sub(x, low);
    if (kept) {
        const slot = try b.stackAlloc(8, 8);
        try b.store64(slot, distance, 0);
        distance = try b.load64(slot, 0);
    }
    const lanes = try b.v128(.vsplat64, distance, NONE);
    try b.ret(try b.add(inside, try b.v128(.vword0, lanes, NONE)));
    return b.finish();
}

test "an inner instruction of a rule is a value like any other" {
    const t = testing;
    for (0..3) |more| {
        for ([_][2]bool{ .{ false, false }, .{ true, false }, .{ true, true } }) |way| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var f = try digit(a, @intCast(more), way[0], way[1]);
            _ = try @import("pass.zig").optimizePass(.release, a, &f, a, &.{}, false, null);
            try ssa.validateFunc(a, &f, null);
            var count: std.EnumArray(Op, u32) = .initFill(0);
            for (f.insts.items(.op)) |op| count.getPtr(op).* += 1;
            // Where both comparisons stay, the new form would be one instruction more.
            const both = more == 2;
            try t.expectEqual(@as(u32, @intFromBool(!both)) + @as(u32, @intCast(more)), count.get(.cmp_ule));
            // The distance is computed once, whoever asked for it.
            try t.expectEqual(@intFromBool(!both or way[0]), count.get(.sub));
            const m: ssa.Module = .{};
            if (more == 0) {
                for ([_]u64{ 0, 47, 48, 57, 58, math.maxInt(u64) }) |x| {
                    var i = ssa.Interp.init(a, &m, .{});
                    const inside = @intFromBool(x >= 48 and x <= 57);
                    try t.expectEqual(
                        if (way[0]) inside +% (x -% 48) else inside,
                        try (try i.run(&f, &.{ .{ .word = x }, .unknown })).bits(),
                    );
                }
            }
        }
    }
}

/// An unsigned sum wraps exactly when it is less than either addend.
/// Test against the non-accumulator so the sum can reuse the old register.
fn otherAddend(f: *const rules.Facts, sum: ValueId, old: ValueId) ?ValueId {
    // A preceding rewrite may refer to an instruction still waiting for insertion.
    if (sum >= f.ops.len or old >= f.ops.len) return null;
    if (f.ops[sum] != .add or f.tys[sum] != .u64 or f.ops[old] != .phi or f.tys[old] != .u64) return null;
    const other = if (f.lhs[sum] == old) f.rhs[sum] else if (f.rhs[sum] == old) f.lhs[sum] else return null;
    if (other >= f.ops.len or f.ops[other] == .phi or f.tys[other] != .u64 or f.is_const.get(other)) return null;
    return other;
}

const ThreeWay = struct {
    signed: bool,
    a: ValueId,
    b: ValueId,
    lt_val: u64,
    eq_val: u64,
    gt_val: u64,
};

const ThreeWayFold = union(enum) {
    constant: u64,
    cmp: struct { op: Op, lhs: ValueId, rhs: ValueId },
};

const Rel = enum { lt, eq, gt };

fn isIntCompare(op: Op) bool {
    return switch (op) {
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => true,
        else => false,
    };
}

fn cmpSignedness(op: Op) ?bool {
    return switch (op) {
        .cmp_lt, .cmp_le => true,
        .cmp_ult, .cmp_ule => false,
        else => null,
    };
}

fn evalCmpRel(op: Op, swapped: bool, rel: Rel) bool {
    const r: Rel = if (!swapped) rel else switch (rel) {
        .lt => .gt,
        .eq => .eq,
        .gt => .lt,
    };
    return switch (op) {
        .cmp_eq => r == .eq,
        .cmp_ne => r != .eq,
        .cmp_lt, .cmp_ult => r == .lt,
        .cmp_le, .cmp_ule => r != .gt,
        else => unreachable,
    };
}

fn validThreeWayOperands(f: *const rules.Facts, a: ValueId, b: ValueId) bool {
    if (a >= f.ops.len or b >= f.ops.len) return false;
    return f.tys[a] != .u16 and f.tys[b] != .u16 and !f.tys[a].isFloat() and !f.tys[b].isFloat();
}

fn matchThreeWaySelect(f: *const rules.Facts, v: ValueId) ?ThreeWay {
    const cond1 = f.lhs[v];
    const t1 = f.rhs[v];
    const f1 = f.aux[v];
    if (cond1 >= f.ops.len) return null;
    const op1 = f.ops[cond1];
    if (!isIntCompare(op1)) return null;
    const inner_on_false = f.is_const.get(t1) and !f.is_const.get(f1);
    const inner_on_true = f.is_const.get(f1) and !f.is_const.get(t1);
    if (!inner_on_false and !inner_on_true) return null;
    const inner = if (inner_on_false) f1 else t1;
    const outer_c = f.values[if (inner_on_false) t1 else f1];
    if (inner >= f.ops.len) return null;
    var cond2: ValueId = NONE;
    var ct2: u64 = 1;
    var cf2: u64 = 0;
    if (f.ops[inner] == .select) {
        if (f.tys[inner] != .u64) return null;
        const t2 = f.rhs[inner];
        const f2 = f.aux[inner];
        if (!f.is_const.get(t2) or !f.is_const.get(f2)) return null;
        cond2 = f.lhs[inner];
        ct2 = f.values[t2];
        cf2 = f.values[f2];
    } else if (isIntCompare(f.ops[inner])) {
        cond2 = inner;
    } else return null;
    if (cond2 >= f.ops.len) return null;
    const op2 = f.ops[cond2];
    if (!isIntCompare(op2)) return null;
    const a = f.lhs[cond1];
    const b = f.rhs[cond1];
    if (!validThreeWayOperands(f, a, b)) return null;
    const l2 = f.lhs[cond2];
    const r2 = f.rhs[cond2];
    const swapped2 = if (l2 == a and r2 == b) false else if (l2 == b and r2 == a) true else return null;
    const s1 = cmpSignedness(op1);
    const s2 = cmpSignedness(op2);
    if (s1 == null and s2 == null) return null;
    if (s1 != null and s2 != null and s1.? != s2.?) return null;
    const signed = s1 orelse s2.?;
    var out: [3]u64 = undefined;
    inline for ([_]Rel{ .lt, .eq, .gt }, 0..) |rel, idx| {
        const c1 = evalCmpRel(op1, false, rel);
        const c2 = evalCmpRel(op2, swapped2, rel);
        const inner_val = if (c2) ct2 else cf2;
        out[idx] = if (inner_on_false) (if (c1) outer_c else inner_val) else (if (c1) inner_val else outer_c);
    }
    return .{ .signed = signed, .a = a, .b = b, .lt_val = out[0], .eq_val = out[1], .gt_val = out[2] };
}

/// Recognizes a three-way integer comparison returning distinct values for `a < b`, `a == b`, and `a > b`:
/// `(a < b) - (b < a)` (or `<=`), select chains, and optional low-byte mask / sign-extension / negation wrappers.
fn matchThreeWay(f: *const rules.Facts, start: ValueId) ?ThreeWay {
    const Wrap = union(enum) { mask: u64, sext: u6, neg };
    var wraps: [4]Wrap = undefined;
    var n_wraps: usize = 0;
    var v = start;
    while (n_wraps < wraps.len and v < f.ops.len and f.tys[v] == .u64) {
        switch (f.ops[v]) {
            .bit_and => {
                if (!f.is_const.get(f.rhs[v])) break;
                wraps[n_wraps] = .{ .mask = f.values[f.rhs[v]] };
                n_wraps += 1;
                v = f.lhs[v];
            },
            .asr => {
                if (!f.is_const.get(f.rhs[v])) break;
                const up = f.lhs[v];
                if (up >= f.ops.len or f.ops[up] != .shl or f.tys[up] != .u64 or !f.is_const.get(f.rhs[up])) break;
                const k = f.values[f.rhs[v]] & 63;
                if (k == 0 or k != (f.values[f.rhs[up]] & 63)) break;
                wraps[n_wraps] = .{ .sext = @intCast(k) };
                n_wraps += 1;
                v = f.lhs[up];
            },
            .sub => {
                if (f.is_const.get(f.lhs[v]) and f.values[f.lhs[v]] == 0) {
                    wraps[n_wraps] = .neg;
                    n_wraps += 1;
                    v = f.rhs[v];
                } else break;
            },
            else => break,
        }
    }
    if (v >= f.ops.len or f.tys[v] != .u64) return null;
    var tw: ThreeWay = switch (f.ops[v]) {
        .sub => blk: {
            const c0 = f.lhs[v];
            const c1 = f.rhs[v];
            if (c0 >= f.ops.len or c1 >= f.ops.len) return null;
            const op0 = f.ops[c0];
            if (op0 != f.ops[c1]) return null;
            const signed = cmpSignedness(op0) orelse return null;
            const a = f.lhs[c0];
            const b = f.rhs[c0];
            if (f.lhs[c1] != b or f.rhs[c1] != a or !validThreeWayOperands(f, a, b)) return null;
            break :blk .{ .signed = signed, .a = a, .b = b, .lt_val = 1, .eq_val = 0, .gt_val = math.maxInt(u64) };
        },
        .select => matchThreeWaySelect(f, v) orelse return null,
        else => return null,
    };
    while (n_wraps > 0) {
        n_wraps -= 1;
        const w = wraps[n_wraps];
        inline for (.{ &tw.lt_val, &tw.eq_val, &tw.gt_val }) |slot| {
            slot.* = switch (w) {
                .mask => |m| slot.* & m,
                .sext => |k| @bitCast(@as(i64, @bitCast(slot.* << k)) >> k),
                .neg => 0 -% slot.*,
            };
        }
    }
    return tw;
}

/// Folds an integer comparison of a three-way comparison against a constant into a single scalar comparison or
/// constant.
fn foldThreeWay(f: *const rules.Facts, op: Op, lhs: ValueId, rhs: ValueId) ?ThreeWayFold {
    if (!isIntCompare(op)) return null;
    const rhs_const = f.is_const.get(rhs) and !f.is_const.get(lhs);
    const lhs_const = f.is_const.get(lhs) and !f.is_const.get(rhs);
    if (!rhs_const and !lhs_const) return null;
    const tw = matchThreeWay(f, if (rhs_const) lhs else rhs) orelse return null;
    const c_val = f.values[if (rhs_const) rhs else lhs];
    var bits: u3 = 0;
    inline for ([_]u64{ tw.lt_val, tw.eq_val, tw.gt_val }, 0..) |val, bit| {
        const res = if (rhs_const) ssa.meaning.binary(op, val, c_val).? else ssa.meaning.binary(op, c_val, val).?;
        if (res != 0) bits |= @as(u3, 1) << bit;
    }
    return switch (bits) {
        0b000 => .{ .constant = 0 },
        0b111 => .{ .constant = 1 },
        0b010 => .{ .cmp = .{ .op = .cmp_eq, .lhs = tw.a, .rhs = tw.b } },
        0b101 => .{ .cmp = .{ .op = .cmp_ne, .lhs = tw.a, .rhs = tw.b } },
        0b001 => .{ .cmp = .{ .op = if (tw.signed) .cmp_lt else .cmp_ult, .lhs = tw.a, .rhs = tw.b } },
        0b011 => .{ .cmp = .{ .op = if (tw.signed) .cmp_le else .cmp_ule, .lhs = tw.a, .rhs = tw.b } },
        0b100 => .{ .cmp = .{ .op = if (tw.signed) .cmp_lt else .cmp_ult, .lhs = tw.b, .rhs = tw.a } },
        0b110 => .{ .cmp = .{ .op = if (tw.signed) .cmp_le else .cmp_ule, .lhs = tw.b, .rhs = tw.a } },
    };
}

test "a masked threshold drops only bits below a power of two" {
    const a = testing.allocator;
    for ([_]Op{ .cmp_ult, .cmp_ule }) |op| {
        for ([_]u64{ 32, 33 }) |bound| {
            var b = try ssa.SsaBuilder.init(a, "threshold", &.{.u64}, .i1);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const value = try b.bitAnd(try b.param(0), try b.constU64(0x1b7));
            const limit = try b.constU64(bound);
            try b.ret(if (op == .cmp_ult) try b.cmp(op, value, limit) else try b.cmp(op, limit, value));
            var f = try b.finish();
            defer f.deinit(a);
            _ = try @import("pipeline.zig").optimizeFunc(a, &f);
            try ssa.validateFunc(a, &f, null);
            const result = f.insts.get(f.insts.get(f.insts.len - 1).lhs);
            if (bound == 33) {
                try testing.expectEqual(op, result.op);
                continue;
            }
            try testing.expectEqual(if (op == .cmp_ult) Op.cmp_eq else Op.cmp_ne, result.op);
            const mask = f.insts.get(result.lhs);
            try testing.expectEqual(Op.bit_and, mask.op);
            try testing.expectEqual(@as(u64, 0x1a0), f.insts.get(mask.rhs).constVal());
        }
    }
}

test "a right shift of a rotation shares the left shift without duplicating it" {
    for ([_]bool{ false, true }) |direct_roli| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "shift_rot", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.load128(.u32x4, try b.param(0), 0);
        const s13 = try b.v128(.vsplat64, try b.constU64(0x0000_000d_0000_000d), NONE);
        const rot = if (direct_roli)
            try b.turned(.vroli, x, .{ .width = 32, .by = 7 })
        else blk: {
            const s7 = try b.v128(.vsplat64, try b.constU64(0x0000_0007_0000_0007), NONE);
            const s25 = try b.v128(.vsplat64, try b.constU64(0x0000_0019_0000_0019), NONE);
            break :blk try b.v128(.vor128, try b.v128(.vshl_u32x4, x, s7), try b.v128(.vshr_u32x4, x, s25));
        };
        const shifted = try b.v128(.vshr_u32x4, rot, s13);
        try b.store128(try b.param(1), rot, 0);
        try b.store128(try b.param(2), shifted, 0);
        try b.ret(null);
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        // Pass 1 rewrites `shri(roli)` to `shri(shli)` (anchored before `roli`); pass 2 expands `roli`
        // to `vor128(shli, shri)`; pass 3 verifies fixed-point stability with no refolding oscillation.
        _ = try @import("pass.zig").optimizePass(.release, a, f, a, &.{}, false, null);
        _ = try @import("pass.zig").optimizePass(.release, a, f, a, &.{}, false, null);
        const stable = try @import("pass.zig").optimizePass(.release, a, f, a, &.{}, false, null);
        try testing.expectEqual(@as(u32, 0), stable.folded);
        try ssa.validateFunc(a, f, null);
        var shli_count: u32 = 0;
        var roli_count: u32 = 0;
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            if (op != .v128) continue;
            const vop = ssa.VectorOp.decode(aux) orelse continue;
            if (vop == .vshli) shli_count += 1;
            if (vop == .vroli) roli_count += 1;
        }
        try testing.expectEqual(@as(u32, 1), shli_count);
        try testing.expectEqual(@as(u32, 0), roli_count);
        var interp = ssa.Interp.init(a, &m, .{});
        const in_slot = try interp.allocate(16, 16);
        const out_rot_a = try interp.allocate(16, 16);
        const out_sh_a = try interp.allocate(16, 16);
        const out_rot_b = try interp.allocate(16, 16);
        const out_sh_b = try interp.allocate(16, 16);
        try interp.store(.{ .slot = in_slot }, 0, 8, .{ .word = 0x8123_4567_89ab_cdef });
        try interp.store(.{ .slot = in_slot }, 8, 8, .{ .word = 0x0f1e_2d3c_4b5a_6978 });
        _ = try interp.call(orig_id, &.{ .{ .slot = in_slot }, .{ .slot = out_rot_a }, .{ .slot = out_sh_a } });
        _ = try interp.call(opt_id, &.{ .{ .slot = in_slot }, .{ .slot = out_rot_b }, .{ .slot = out_sh_b } });
        for ([_]u32{ 0, 8 }) |off| {
            try testing.expectEqual(
                try (try interp.load(.{ .slot = out_rot_a }, off, 8)).bits(),
                try (try interp.load(.{ .slot = out_rot_b }, off, 8)).bits(),
            );
            try testing.expectEqual(
                try (try interp.load(.{ .slot = out_sh_a }, off, 8)).bits(),
                try (try interp.load(.{ .slot = out_sh_b }, off, 8)).bits(),
            );
        }
    }
    // Half-width rotations lower to a single REV on AArch64 and must stay `vroli` without
    // materializing a redundant `vshli`, while still converting a constant-splat outer shift to `vshri`.
    for ([_]bool{ false, true }) |splat_shift| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "half_rot", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.load128(.u32x4, try b.param(0), 0);
        const rot = try b.turned(.vroli, x, .{ .width = 32, .by = 16 });
        const shifted = if (splat_shift)
            try b.v128(.vshr_u32x4, rot, try b.v128(.vsplat64, try b.constU64(0x0000_0014_0000_0014), NONE))
        else
            try b.turned(.vshri, rot, .{ .width = 32, .by = 20 });
        try b.store128(try b.param(1), rot, 0);
        try b.store128(try b.param(2), shifted, 0);
        try b.ret(null);
        var f = try b.finish();
        _ = try @import("pass.zig").optimizePass(.release, a, &f, a, &.{}, false, null);
        _ = try @import("pass.zig").optimizePass(.release, a, &f, a, &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        var roli_count: u32 = 0;
        var shli_count: u32 = 0;
        var shri_count: u32 = 0;
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            if (op != .v128) continue;
            const vop = ssa.VectorOp.decode(aux) orelse continue;
            if (vop == .vroli) roli_count += 1;
            if (vop == .vshli) shli_count += 1;
            if (vop == .vshri) shri_count += 1;
        }
        try testing.expectEqual(@as(u32, 1), roli_count);
        try testing.expectEqual(@as(u32, 0), shli_count);
        try testing.expectEqual(@as(u32, 1), shri_count);
    }
}

test "comparisons against a three-way comparison fold to a single scalar comparison" {
    const a = testing.allocator;
    const Form = enum { sub_ult, sub_lt, sub_ule, sub_le, mask8_ult, mask8_lt, sext8_lt, neg_ult, select_lt };
    const cmp_ops = [_]Op{ .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule };
    const consts = [_]u64{ 0, 1, 255, math.maxInt(u64), 2 };
    const corners = [_]u64{ 0, 1, 2, 0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, math.maxInt(u64) };
    for (std.enums.values(Form)) |form| {
        for (cmp_ops) |cmp_op| {
            for (consts) |cval| {
                for ([_]bool{ false, true }) |const_lhs| {
                    var b = try ssa.SsaBuilder.init(a, "three_way", &.{ .u64, .u64 }, .i1);
                    defer b.deinit();
                    b.switchToBlock(try b.createBlock());
                    const x = try b.param(0);
                    const y = try b.param(1);
                    const ord = switch (form) {
                        .sub_ult => try b.sub(try b.cmp(.cmp_ult, y, x), try b.cmp(.cmp_ult, x, y)),
                        .sub_lt => try b.sub(try b.cmp(.cmp_lt, y, x), try b.cmp(.cmp_lt, x, y)),
                        .sub_ule => try b.sub(try b.cmp(.cmp_ule, y, x), try b.cmp(.cmp_ule, x, y)),
                        .sub_le => try b.sub(try b.cmp(.cmp_le, y, x), try b.cmp(.cmp_le, x, y)),
                        .mask8_ult => try b.bitAnd(
                            try b.sub(try b.cmp(.cmp_ult, y, x), try b.cmp(.cmp_ult, x, y)),
                            try b.constU64(0xff),
                        ),
                        .mask8_lt => try b.bitAnd(
                            try b.sub(try b.cmp(.cmp_lt, y, x), try b.cmp(.cmp_lt, x, y)),
                            try b.constU64(0xff),
                        ),
                        .sext8_lt => blk: {
                            const raw = try b.bitAnd(
                                try b.sub(try b.cmp(.cmp_lt, y, x), try b.cmp(.cmp_lt, x, y)),
                                try b.constU64(0xff),
                            );
                            const sh = try b.constU64(56);
                            break :blk try b.asr(try b.shl(raw, sh), sh);
                        },
                        .neg_ult => try b.sub(
                            try b.constU64(0),
                            try b.sub(try b.cmp(.cmp_ult, y, x), try b.cmp(.cmp_ult, x, y)),
                        ),
                        .select_lt => try b.select(
                            .u64,
                            try b.cmp(.cmp_lt, x, y),
                            try b.constU64(math.maxInt(u64)),
                            try b.select(.u64, try b.cmp(.cmp_eq, x, y), try b.constU64(0), try b.constU64(1)),
                        ),
                    };
                    const k = try b.constU64(cval);
                    const res = if (const_lhs) try b.cmp(cmp_op, k, ord) else try b.cmp(cmp_op, ord, k);
                    try b.ret(res);
                    var m: ssa.Module = .{};
                    defer m.deinit(a);
                    const orig_id = try m.addFunction(a, try b.finish());
                    const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
                    const f = &m.functions.items[opt_id];
                    errdefer std.debug.print(
                        "failed form={s} cmp={s} cval={d} const_lhs={} ops={any}\n",
                        .{ @tagName(form), @tagName(cmp_op), cval, const_lhs, f.insts.items(.op) },
                    );
                    _ = try @import("pipeline.zig").optimizeFunc(a, f);
                    try ssa.validateFunc(a, f, null);
                    var cmps: u32 = 0;
                    for (f.insts.items(.op)) |op| {
                        if (op.isCompare()) cmps += 1;
                        try testing.expect(op != .sub and op != .select and op != .bit_and);
                    }
                    try testing.expect(cmps <= 1);
                    for (corners) |vx| {
                        for (corners) |vy| {
                            var vm = ssa.Interp.init(a, &m, .{});
                            const want = try (try vm.call(orig_id, &.{ .{ .word = vx }, .{ .word = vy } })).bits();
                            const got = try (try vm.call(opt_id, &.{ .{ .word = vx }, .{ .word = vy } })).bits();
                            try testing.expectEqual(want, got);
                        }
                    }
                }
            }
        }
    }
}

test "select reuses dominating inverse comparison and folds negated conditions" {
    const a = testing.allocator;
    const Case = struct { first: Op, second: Op, swap_second: bool };
    const cases = [_]Case{
        .{ .first = .cmp_ult, .second = .cmp_ule, .swap_second = true },
        .{ .first = .cmp_ule, .second = .cmp_ult, .swap_second = true },
        .{ .first = .cmp_lt, .second = .cmp_le, .swap_second = true },
        .{ .first = .cmp_le, .second = .cmp_lt, .swap_second = true },
        .{ .first = .cmp_eq, .second = .cmp_ne, .swap_second = false },
        .{ .first = .cmp_ne, .second = .cmp_eq, .swap_second = false },
    };
    const corners = [_]u64{ 0, 1, 0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, math.maxInt(u64) };
    for (cases) |tc| {
        for ([_]bool{ false, true }) |extra_use| {
            var b = try ssa.SsaBuilder.init(a, "inv_cmp_select", &.{ .u64, .u64, .u64, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const y = try b.param(1);
            const tval = try b.param(2);
            const fval = try b.param(3);
            const c1 = try b.cmp(tc.first, x, y);
            const c2 = if (tc.swap_second) try b.cmp(tc.second, y, x) else try b.cmp(tc.second, x, y);
            const s1 = try b.select(.u64, c1, tval, fval);
            const s2 = try b.select(.u64, c2, tval, fval);
            const base = try b.add(s1, s2);
            try b.ret(if (extra_use) try b.add(base, c2) else base);
            var m: ssa.Module = .{};
            defer m.deinit(a);
            const orig_id = try m.addFunction(a, try b.finish());
            const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
            const f = &m.functions.items[opt_id];
            _ = try @import("pipeline.zig").optimizeFunc(a, f);
            try ssa.validateFunc(a, f, null);
            var cmps: usize = 0;
            for (f.insts.items(.op)) |op| {
                if (op.isCompare()) cmps += 1;
            }
            // Single-use inverse compare dies when select flips onto `c1`; multi-use stays alive.
            try testing.expectEqual(@as(usize, if (extra_use) 2 else 1), cmps);
            for (corners) |vx| {
                for (corners) |vy| {
                    var vm = ssa.Interp.init(a, &m, .{});
                    const args = [_]ssa.Interp.Value{
                        .{ .word = vx },
                        .{ .word = vy },
                        .{ .word = 11 },
                        .{ .word = 37 },
                    };
                    try testing.expectEqual(
                        try (try vm.call(orig_id, &args)).bits(),
                        try (try vm.call(opt_id, &args)).bits(),
                    );
                }
            }
        }
    }

    // `select(bit_xor(x & 1, 1), t, f)` flips onto `select(x & 1, f, t)` without relying on cmp rules.
    {
        var b = try ssa.SsaBuilder.init(a, "xor_select", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const flag = try b.bitAnd(try b.param(0), try b.constU64(1));
        const inv = try b.bitXor(flag, try b.constU64(1));
        const tval = try b.param(1);
        const fval = try b.param(2);
        try b.ret(try b.select(.u64, inv, tval, fval));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);
        try testing.expectEqual(@as(usize, 0), mem.countScalar(Op, f.insts.items(.op), .bit_xor));
        for ([_]u64{ 0, 1, 2, 3 }) |x| {
            var vm = ssa.Interp.init(a, &m, .{});
            const args = [_]ssa.Interp.Value{ .{ .word = x }, .{ .word = 11 }, .{ .word = 37 } };
            try testing.expectEqual(
                try (try vm.call(orig_id, &args)).bits(),
                try (try vm.call(opt_id, &args)).bits(),
            );
        }
    }

    // Mixed-width signed `.u16` comparisons must NOT reuse an inverse comparison.
    {
        var b = try ssa.SsaBuilder.init(a, "mixed_u16_inv", &.{ .u64, .u16 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const c1 = try b.cmp(.cmp_lt, x, y);
        const c2 = try b.cmp(.cmp_le, y, x);
        const s = try b.select(.u64, c2, try b.constU64(11), try b.constU64(37));
        try b.ret(try b.add(c1, s));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .cmp_le));
    }

    // Pointer-typed boolean phi (`select(cmp_eq(p, 0), ...)`) must NOT become `select(p, ...)` (invalid SSA).
    {
        var b = try ssa.SsaBuilder.init(a, "ptr_bool_sel", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const b1 = try b.createBlock();
        const b2 = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        try b.branch(try b.cmp(.cmp_ne, try b.param(0), try b.constU64(0)), b1, b2);
        b.switchToBlock(b1);
        try b.writeVar(0, b1, try b.constTyped(.ptr, 0));
        try b.jump(join);
        b.switchToBlock(b2);
        try b.writeVar(0, b2, try b.constTyped(.ptr, 1));
        try b.jump(join);
        b.switchToBlock(join);
        const p = try b.readVar(0, join);
        const z = try b.cmp(.cmp_eq, p, try b.constU64(0));
        try b.ret(try b.select(.u64, z, try b.constU64(11), try b.constU64(37)));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
    }
}

test "gvn phi distributive reuses existing same-block phi across binary, invariant, and gep forms" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const pass = @import("pass.zig");
    const pipeline = @import("pipeline.zig");
    const corners = [_]u64{ 0, 1, 7, 15, math.maxInt(u64) };

    // 1. `add(phi(a0, a1), phi(b0, b1))` with commutative swap on arm 1, plus `Known` copy on phi operand.
    {
        var b = try ssa.SsaBuilder.init(a, "phi_add_comm", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const x0 = try b.param(1);
        const y0 = try b.param(2);
        const x1 = try b.param(3);
        const y1 = try b.param(4);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        const s0 = try b.add(x0, y0);
        try b.writeVar(0, left, x0);
        try b.writeVar(1, left, y0);
        try b.writeVar(2, left, s0);
        try b.jump(join);
        b.switchToBlock(right);
        // Commutative swap on arm 1: `y1 + x1`.
        const s1 = try b.add(y1, x1);
        try b.writeVar(0, right, x1);
        try b.writeVar(1, right, y1);
        try b.writeVar(2, right, s1);
        try b.jump(join);
        b.switchToBlock(join);
        const px = try b.know(try b.readVar(0, join), .{ .nonzero = true });
        const py = try b.readVar(1, join);
        const pz = try b.readVar(2, join);
        const dup = try b.add(px, py);
        // Use both `pz` and `dup` so `pz` stays live before GVN runs.
        try b.ret(try b.bitXor(dup, pz));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        const stats = try pass.optimizePass(.release, a, f, a, &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        try testing.expect(stats.cse_hits >= 1);
        // `dup ^ pz` collapses to `pz ^ pz == 0` once `dup` aliases `pz`.
        const ret_val = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try testing.expectEqual(Op.const_u64, ret_val.op);
        try testing.expectEqual(@as(u64, 0), ret_val.constVal());
        for ([_]u64{ 2, 7, 14, math.maxInt(u64) }) |vx| {
            var vm = ssa.Interp.init(a, &m, .{});
            const args = [_]ssa.Interp.Value{
                .{ .word = vx & 1 },
                .{ .word = vx },
                .{ .word = 13 },
                .{ .word = vx | 1 },
                .{ .word = 41 },
            };
            try testing.expectEqual(
                try (try vm.call(orig_id, &args)).bits(),
                try (try vm.call(opt_id, &args)).bits(),
            );
        }
    }

    // 2. Constant-folded arm (`10 + 20 -> 30`) + algebraic identity arm (`x + 0 -> x`) + affine arm (`(x+1)+4 -> x+5`).
    {
        var b = try ssa.SsaBuilder.init(a, "phi_add_const_ident_affine", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const br2 = try b.createBlock();
        const arm0 = try b.createBlock();
        const arm1 = try b.createBlock();
        const arm2 = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const sel = try b.param(0);
        const x = try b.param(1);
        try b.branch(try b.cmp(.cmp_eq, sel, try b.constU64(0)), arm0, br2);
        b.switchToBlock(br2);
        try b.branch(try b.cmp(.cmp_eq, sel, try b.constU64(1)), arm1, arm2);
        b.switchToBlock(arm0);
        try b.writeVar(0, arm0, try b.constU64(10));
        try b.writeVar(1, arm0, try b.constU64(20));
        try b.writeVar(2, arm0, try b.constU64(30));
        try b.jump(join);
        b.switchToBlock(arm1);
        try b.writeVar(0, arm1, x);
        try b.writeVar(1, arm1, try b.constU64(0));
        try b.writeVar(2, arm1, x);
        try b.jump(join);
        b.switchToBlock(arm2);
        try b.writeVar(0, arm2, try b.add(x, try b.constU64(1)));
        try b.writeVar(1, arm2, try b.constU64(4));
        try b.writeVar(2, arm2, try b.add(x, try b.constU64(5)));
        try b.jump(join);
        b.switchToBlock(join);
        const pa = try b.readVar(0, join);
        const pb = try b.readVar(1, join);
        const pz = try b.readVar(2, join);
        const sum = try b.add(pa, pb);
        try b.ret(try b.sub(sum, pz));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try pass.optimizePass(.release, a, f, a, &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        const ret_val = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try testing.expectEqual(Op.const_u64, ret_val.op);
        try testing.expectEqual(@as(u64, 0), ret_val.constVal());
        for ([_]u64{ 0, 1, 2 }) |s| {
            for (corners) |vx| {
                var vm = ssa.Interp.init(a, &m, .{});
                const args = [_]ssa.Interp.Value{ .{ .word = s }, .{ .word = vx } };
                try testing.expectEqual(
                    try (try vm.call(orig_id, &args)).bits(),
                    try (try vm.call(opt_id, &args)).bits(),
                );
            }
        }
    }

    // 3. `op(phi(a0, a1), inv)` where `inv` strictly dominates `B`, plus unary `fneg(phi)` and `gep` matching stride.
    {
        var b = try ssa.SsaBuilder.init(a, "phi_inv_gep", &.{ .u64, .u64, .u64, .u64, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const a0 = try b.param(1);
        const a1 = try b.param(2);
        const inv = try b.param(3);
        const base = try b.param(4);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, a0);
        try b.writeVar(1, left, try b.sub(a0, inv));
        try b.writeVar(2, left, try b.gep(base, a0, 8));
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, a1);
        try b.writeVar(1, right, try b.sub(a1, inv));
        try b.writeVar(2, right, try b.gep(base, a1, 8));
        try b.jump(join);
        b.switchToBlock(join);
        const pa = try b.readVar(0, join);
        const pdiff = try b.readVar(1, join);
        const pptr = try b.readVar(2, join);
        const dup_diff = try b.sub(pa, inv);
        const dup_ptr = try b.gep(base, pa, 8);
        const v1 = try b.load64(pptr, 0);
        const v2 = try b.load64(dup_ptr, 0);
        try b.ret(try b.add(try b.add(dup_diff, pdiff), try b.add(v1, v2)));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        const stats = try pass.optimizePass(.release, a, &f, a, &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        try testing.expect(stats.cse_hits >= 2);
        // Only the two arm geps survive; `dup_ptr` in `join` was eliminated.
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, f.insts.items(.op), .gep));
        // Only the two arm subs survive; `dup_diff` in `join` was eliminated.
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, f.insts.items(.op), .sub));
    }

    // 3b. Unary `fneg(phi(a0, a1))` reuses existing `phi(fneg(a0), fneg(a1))`.
    {
        var b = try ssa.SsaBuilder.init(a, "phi_unary_fneg", &.{ .u64, .f64, .f64 }, .f64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const x0 = try b.param(1);
        const x1 = try b.param(2);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, x0);
        try b.writeVar(1, left, try b.fneg(x0));
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, x1);
        try b.writeVar(1, right, try b.fneg(x1));
        try b.jump(join);
        b.switchToBlock(join);
        const px = try b.readVar(0, join);
        const pneg = try b.readVar(1, join);
        const dup_neg = try b.fneg(px);
        try b.ret(try b.fadd(dup_neg, pneg));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        const stats = try pass.optimizePass(.release, a, f, a, &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        try testing.expect(stats.cse_hits >= 1);
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, f.insts.items(.op), .fneg));
        for ([_]u64{ 0, 1 }) |c| {
            var vm = ssa.Interp.init(a, &m, .{});
            const args = [_]ssa.Interp.Value{
                .{ .word = c },
                .{ .word = @bitCast(@as(f64, 3.5)) },
                .{ .word = @bitCast(@as(f64, -7.25)) },
            };
            try testing.expectEqual(
                try (try vm.call(orig_id, &args)).bits(),
                try (try vm.call(opt_id, &args)).bits(),
            );
        }
    }

    // 3c. Binary `fadd(phi(x0, x1), phi(y0, y1))` exact-order match.
    {
        var b = try ssa.SsaBuilder.init(a, "phi_binary_fadd", &.{ .u64, .f64, .f64, .f64, .f64 }, .f64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const x0 = try b.param(1);
        const y0 = try b.param(2);
        const x1 = try b.param(3);
        const y1 = try b.param(4);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, x0);
        try b.writeVar(1, left, y0);
        try b.writeVar(2, left, try b.fadd(x0, y0));
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, x1);
        try b.writeVar(1, right, y1);
        try b.writeVar(2, right, try b.fadd(x1, y1));
        try b.jump(join);
        b.switchToBlock(join);
        const px = try b.readVar(0, join);
        const py = try b.readVar(1, join);
        const ps = try b.readVar(2, join);
        const dup_s = try b.fadd(px, py);
        try b.ret(try b.fmul(dup_s, ps));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        const stats = try pass.optimizePass(.release, a, f, a, &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        try testing.expect(stats.cse_hits >= 1);
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, f.insts.items(.op), .fadd));
        for ([_]u64{ 0, 1 }) |c| {
            var vm = ssa.Interp.init(a, &m, .{});
            const args = [_]ssa.Interp.Value{
                .{ .word = c },
                .{ .word = @bitCast(@as(f64, 1.5)) },
                .{ .word = @bitCast(@as(f64, -0.0)) },
                .{ .word = @bitCast(@as(f64, -2.25)) },
                .{ .word = @bitCast(@as(f64, 4.75)) },
            };
            try testing.expectEqual(
                try (try vm.call(orig_id, &args)).bits(),
                try (try vm.call(opt_id, &args)).bits(),
            );
        }
    }

    // 4. Diamond bounds-check elimination: `pos + len` aliases `end`, letting `facts.zig` drop `end > limit`.
    {
        var b = try ssa.SsaBuilder.init(a, "phi_diamond_bounds", &.{ .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const arm0 = try b.createBlock();
        const arm1 = try b.createBlock();
        const ok0 = try b.createBlock();
        const ok1 = try b.createBlock();
        const join = try b.createBlock();
        const good = try b.createBlock();
        const fail = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const p0 = try b.param(1);
        const l0 = try b.param(2);
        const p1 = try b.param(3);
        const l1 = try b.param(4);
        const limit = try b.param(5);
        try b.branch(cond, arm0, arm1);
        b.switchToBlock(arm0);
        const e0 = try b.add(p0, l0);
        try b.branch(try b.cmp(.cmp_ule, e0, limit), ok0, fail);
        b.switchToBlock(ok0);
        try b.writeVar(0, ok0, p0);
        try b.writeVar(1, ok0, l0);
        try b.writeVar(2, ok0, e0);
        try b.jump(join);
        b.switchToBlock(arm1);
        const e1 = try b.add(p1, l1);
        try b.branch(try b.cmp(.cmp_ule, e1, limit), ok1, fail);
        b.switchToBlock(ok1);
        try b.writeVar(0, ok1, p1);
        try b.writeVar(1, ok1, l1);
        try b.writeVar(2, ok1, e1);
        try b.jump(join);
        b.switchToBlock(join);
        const pos = try b.readVar(0, join);
        const len = try b.readVar(1, join);
        const end = try b.readVar(2, join);
        const dup_end = try b.add(pos, len);
        // Re-check `dup_end <= limit` after the diamond merge.
        try b.branch(try b.cmp(.cmp_ule, dup_end, limit), good, fail);
        b.switchToBlock(good);
        try b.ret(end);
        b.switchToBlock(fail);
        try b.ret(try b.constU64(0));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try pipeline.optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);
        // The duplicate `add` and duplicate `cmp_ule` in `join` are both gone (only the 2 arm checks remain).
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, f.insts.items(.op), .add));
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, f.insts.items(.op), .cmp_ule));
        for ([_]u64{ 0, 1 }) |c| {
            for ([_]u64{ 5, 10, 50 }) |lim| {
                var vm = ssa.Interp.init(a, &m, .{});
                const args = [_]ssa.Interp.Value{
                    .{ .word = c },
                    .{ .word = 3 },
                    .{ .word = 4 },
                    .{ .word = 10 },
                    .{ .word = 20 },
                    .{ .word = lim },
                };
                try testing.expectEqual(
                    try (try vm.call(orig_id, &args)).bits(),
                    try (try vm.call(opt_id, &args)).bits(),
                );
            }
        }
    }

    // 5. Reversed `phi_incomings` predecessor order: matches accurately by block ID, never by slot index.
    {
        var b = try ssa.SsaBuilder.init(a, "phi_reordered_preds", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const a0 = try b.param(1);
        const b0 = try b.param(2);
        const a1 = try b.param(3);
        const b1 = try b.param(4);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, a0);
        try b.writeVar(1, left, b0);
        try b.writeVar(2, left, try b.sub(a0, b0));
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, a1);
        try b.writeVar(1, right, b1);
        try b.writeVar(2, right, try b.sub(a1, b1));
        try b.jump(join);
        b.switchToBlock(join);
        const pa = try b.readVar(0, join);
        const pb = try b.readVar(1, join);
        const pz = try b.readVar(2, join);
        const dup = try b.sub(pa, pb);
        try b.ret(try b.bitXor(dup, pz));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        // Flip the incoming order of the second and third phis in `join`.
        const jblk = f.blocks.items[join];
        const phi_b = jblk.inst_start + 2;
        const phi_z = jblk.inst_start + 3;
        try testing.expectEqual(Op.phi, f.insts.items(.op)[phi_b]);
        try testing.expectEqual(Op.phi, f.insts.items(.op)[phi_z]);
        const b_start = f.insts.items(.lhs)[phi_b];
        mem.swap(ssa.PhiIncoming, &f.phi_incomings.items[b_start], &f.phi_incomings.items[b_start + 1]);
        const z_start = f.insts.items(.lhs)[phi_z];
        mem.swap(ssa.PhiIncoming, &f.phi_incomings.items[z_start], &f.phi_incomings.items[z_start + 1]);
        try ssa.validateFunc(a, &f, null);
        _ = try pass.optimizePass(.release, a, &f, a, &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        const ret_val = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try testing.expectEqual(Op.const_u64, ret_val.op);
        try testing.expectEqual(@as(u64, 0), ret_val.constVal());
    }

    // 6. Loop header positive: inductive `z = phi(entry: a0 + b0, latch: a_next + b_next)` reused by `add(a, b)`.
    {
        var b = try ssa.SsaBuilder.init(a, "phi_loop_positive", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const a0 = try b.param(1);
        const b0 = try b.param(2);
        try b.writeVar(0, entry, a0);
        try b.writeVar(1, entry, b0);
        try b.writeVar(2, entry, try b.add(a0, b0));
        try b.writeVar(3, entry, try b.constU64(0));
        try b.jump(header);
        b.switchToBlock(header);
        const pa = try b.readVar(0, header);
        const pb = try b.readVar(1, header);
        const pz = try b.readVar(2, header);
        const iv = try b.readVar(3, header);
        const dup = try b.add(pa, pb);
        try b.branch(try b.cmp(.cmp_ult, iv, n), body, exit);
        b.switchToBlock(body);
        const na = try b.add(pa, try b.constU64(3));
        const nb = try b.add(pb, try b.constU64(5));
        const nz = try b.add(na, nb);
        try b.writeVar(0, body, na);
        try b.writeVar(1, body, nb);
        try b.writeVar(2, body, nz);
        try b.writeVar(3, body, try b.add(iv, try b.constU64(1)));
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(try b.bitXor(dup, pz));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        const stats = try pass.optimizePass(.release, a, f, a, &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        try testing.expect(stats.cse_hits >= 1);
        for ([_]u64{ 0, 1, 4 }) |vn| {
            var vm = ssa.Interp.init(a, &m, .{});
            const args = [_]ssa.Interp.Value{ .{ .word = vn }, .{ .word = 11 }, .{ .word = 29 } };
            try testing.expectEqual(
                try (try vm.call(orig_id, &args)).bits(),
                try (try vm.call(opt_id, &args)).bits(),
            );
        }
    }
}

test "gvn phi distributive negative controls reject unsound matches" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const pass = @import("pass.zig");

    // 1. Non-commutative `sub` with swapped operands on arm 1 must NOT match.
    {
        var b = try ssa.SsaBuilder.init(a, "neg_sub_swap", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const a0 = try b.param(1);
        const b0 = try b.param(2);
        const a1 = try b.param(3);
        const b1 = try b.param(4);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, a0);
        try b.writeVar(1, left, b0);
        try b.writeVar(2, left, try b.sub(a0, b0));
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, a1);
        try b.writeVar(1, right, b1);
        // Swapped: `b1 - a1`, NOT `a1 - b1`.
        try b.writeVar(2, right, try b.sub(b1, a1));
        try b.jump(join);
        b.switchToBlock(join);
        const pa = try b.readVar(0, join);
        const pb = try b.readVar(1, join);
        const pz = try b.readVar(2, join);
        const diff = try b.sub(pa, pb);
        try b.ret(try b.add(diff, pz));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try pass.optimizePass(.release, a, f, a, &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        // All 3 subs must remain.
        try testing.expectEqual(@as(usize, 3), mem.countScalar(Op, f.insts.items(.op), .sub));
        var vm = ssa.Interp.init(a, &m, .{});
        const args = [_]ssa.Interp.Value{
            .{ .word = 0 },
            .{ .word = 10 },
            .{ .word = 3 },
            .{ .word = 20 },
            .{ .word = 5 },
        };
        try testing.expectEqual(
            try (try vm.call(orig_id, &args)).bits(),
            try (try vm.call(opt_id, &args)).bits(),
        );
    }

    // 2. `gep` with mismatched stride (`4` vs `8`) must NOT match.
    {
        var b = try ssa.SsaBuilder.init(a, "neg_gep_stride", &.{ .u64, .u64, .u64, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const a0 = try b.param(1);
        const a1 = try b.param(2);
        const base = try b.param(3);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, a0);
        try b.writeVar(1, left, try b.gep(base, a0, 4));
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, a1);
        try b.writeVar(1, right, try b.gep(base, a1, 4));
        try b.jump(join);
        b.switchToBlock(join);
        const pa = try b.readVar(0, join);
        const p4 = try b.readVar(1, join);
        const p8 = try b.gep(base, pa, 8);
        try b.ret(try b.add(try b.load64(p4, 0), try b.load64(p8, 0)));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try pass.optimizePass(.release, a, &f, a, &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(@as(usize, 3), mem.countScalar(Op, f.insts.items(.op), .gep));
    }

    // 3. One arm mismatching must NOT match.
    {
        var b = try ssa.SsaBuilder.init(a, "neg_one_arm", &.{ .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const a0 = try b.param(1);
        const b0 = try b.param(2);
        const a1 = try b.param(3);
        const b1 = try b.param(4);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, a0);
        try b.writeVar(1, left, b0);
        try b.writeVar(2, left, try b.add(a0, b0));
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, a1);
        try b.writeVar(1, right, b1);
        try b.writeVar(2, right, try b.add(try b.add(a1, b1), try b.constU64(1)));
        try b.jump(join);
        b.switchToBlock(join);
        const pa = try b.readVar(0, join);
        const pb = try b.readVar(1, join);
        const pz = try b.readVar(2, join);
        const sum = try b.add(pa, pb);
        try b.ret(try b.bitXor(sum, pz));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try pass.optimizePass(.release, a, &f, a, &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .bit_xor));
    }

    // 4. `inv` defined inside `B` (not strictly dominating `B`) must NOT match.
    {
        var b = try ssa.SsaBuilder.init(a, "neg_non_dom_inv", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const a0 = try b.param(1);
        const a1 = try b.param(2);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, a0);
        try b.writeVar(1, left, try b.add(a0, try b.constU64(1)));
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, a1);
        try b.writeVar(1, right, try b.add(a1, try b.constU64(1)));
        try b.jump(join);
        b.switchToBlock(join);
        const pa = try b.readVar(0, join);
        const pz = try b.readVar(1, join);
        // `local_val` is defined inside `join` (not strictly dominating `join`).
        const local_val = try b.add(pa, try b.constU64(7));
        const res = try b.add(pa, local_val);
        try b.ret(try b.bitXor(res, pz));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try pass.optimizePass(.release, a, &f, a, &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        try testing.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .bit_xor));
    }

    // 5. Loop-header self-referential PHI `z = phi(entry: a0 + inv, latch: z)` where `a` increments must NOT match!
    {
        var b = try ssa.SsaBuilder.init(a, "neg_loop_self_phi", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const inv = try b.param(1);
        const z0 = try b.add(try b.constU64(0), inv);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, z0);
        try b.jump(header);
        b.switchToBlock(header);
        const idx = try b.readVar(0, header);
        const z = try b.readVar(1, header);
        const cur_sum = try b.add(idx, inv);
        try b.branch(try b.cmp(.cmp_ult, idx, n), body, exit);
        b.switchToBlock(body);
        try b.writeVar(0, body, try b.add(idx, try b.constU64(1)));
        try b.writeVar(1, body, z);
        try b.jump(header);
        b.switchToBlock(exit);
        try b.ret(try b.add(cur_sum, z));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try pass.optimizePass(.release, a, f, a, &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        for ([_]u64{ 0, 1, 5 }) |vn| {
            var vm = ssa.Interp.init(a, &m, .{});
            const args = [_]ssa.Interp.Value{ .{ .word = vn }, .{ .word = 100 } };
            try testing.expectEqual(
                try (try vm.call(orig_id, &args)).bits(),
                try (try vm.call(opt_id, &args)).bits(),
            );
        }
    }

    // 6. Mismatched type (`.ptr` phi vs `.u64` result) must NOT alias across distinct IR types.
    {
        var b = try ssa.SsaBuilder.init(a, "neg_type_mismatch", &.{ .u64, .ptr, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const p0 = try b.param(1);
        const p1 = try b.param(2);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, try b.reinterpret(p0, .u64));
        try b.writeVar(1, left, p0);
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, try b.reinterpret(p1, .u64));
        try b.writeVar(1, right, p1);
        try b.jump(join);
        b.switchToBlock(join);
        const pw = try b.readVar(0, join);
        const pp = try b.readVar(1, join);
        // `pw + 0` has type `.u64`, whereas `pp` has type `.ptr`.
        const zero = try b.constU64(0);
        const sum = try b.add(pw, zero);
        try b.ret(try b.add(sum, try b.load64(pp, 0)));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try pass.optimizePass(.release, a, &f, a, &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        const ret_inst = f.insts.get(f.insts.len - 1);
        try testing.expectEqual(IrType.u64, f.insts.items(.ty)[ret_inst.lhs]);
    }

    // 7. Scoped Borrow copy wrapping a PHI operand must NOT be stripped to alias an unborrowed PHI.
    {
        var b = try ssa.SsaBuilder.init(a, "neg_borrow_copy", &.{ .u64, .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const p0 = try b.param(1);
        const p1 = try b.param(2);
        const idx = try b.param(3);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, p0);
        try b.writeVar(1, left, try b.gep(p0, idx, 8));
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, p1);
        try b.writeVar(1, right, try b.gep(p1, idx, 8));
        try b.jump(join);
        b.switchToBlock(join);
        const pp = try b.readVar(0, join);
        const pg = try b.readVar(1, join);
        const marker = try b.reinterpret(pp, .ptr);
        const borrowed_gep = try b.gep(marker, idx, 8);
        try b.ret(try b.add(try b.load64(pg, 0), try b.load64(borrowed_gep, 0)));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        const reint_id = mem.findScalar(Op, f.insts.items(.op), .reinterpret).?;
        const base_phi = f.insts.items(.lhs)[reint_id];
        f.insts.set(reint_id, .{
            .op = .copy,
            .ty = .ptr,
            .lhs = base_phi,
            .rhs = @bitCast(ssa.Borrow{ .input = 1, .exclusive = true, .alignment = 8, .bytes = 8 }),
            .aux = 1,
        });
        try ssa.validateFunc(a, &f, null);
        _ = try pass.optimizePass(.release, a, &f, a, &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        // `borrowed_gep` must survive so the Borrow copy's provenance stays intact.
        try testing.expectEqual(@as(usize, 3), mem.countScalar(Op, f.insts.items(.op), .gep));
    }

    // 8. Pointer vs integer constant provenance: `const(.ptr, 0)` must NOT equate with `const(.u64, 0)`.
    {
        var b = try ssa.SsaBuilder.init(a, "neg_ptr_const_prov", &.{ .u64, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const p = try b.param(1);
        const idx = try b.param(2);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, try b.constTyped(.ptr, 0));
        try b.writeVar(1, left, try b.constU64(0));
        try b.writeVar(2, left, try b.constU64(0));
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, p);
        try b.writeVar(1, right, idx);
        try b.writeVar(2, right, try b.gep(p, idx, 1));
        try b.jump(join);
        b.switchToBlock(join);
        const pp = try b.readVar(0, join);
        const pi = try b.readVar(1, join);
        const pz = try b.readVar(2, join);
        const dup = try b.gep(pp, pi, 1);
        try b.ret(try b.add(try b.load64(pz, 0), try b.load64(dup, 0)));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        // Force `pz` to `.ptr` while keeping its arm-0 incoming as `.u64` constant 0 (valid via sameRegister).
        const jblk = f.blocks.items[join];
        const phi_z = jblk.inst_start + 3;
        f.insts.items(.ty)[phi_z] = .ptr;
        try ssa.validateFunc(a, &f, null);
        _ = try pass.optimizePass(.release, a, &f, a, &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        // Must NOT equate `const(.ptr, 0)` with `const(.u64, 0)` on arm 0, so `dup` gep stays.
        try testing.expectEqual(@as(usize, 2), mem.countScalar(Op, f.insts.items(.op), .gep));
    }

    // 9. Affine offset extraction must NOT accept `.ptr`-typed constants in place of `.u64` offsets.
    {
        var b = try ssa.SsaBuilder.init(a, "neg_affine_ptr_offset", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(0);
        const x = try b.param(1);
        const y = try b.param(2);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        try b.writeVar(0, left, x);
        try b.writeVar(1, left, try b.add(x, try b.constTyped(.ptr, 8)));
        try b.jump(join);
        b.switchToBlock(right);
        try b.writeVar(0, right, y);
        try b.writeVar(1, right, try b.add(y, try b.constU64(8)));
        try b.jump(join);
        b.switchToBlock(join);
        const pa = try b.readVar(0, join);
        const pz = try b.readVar(1, join);
        const dup = try b.add(pa, try b.constU64(8));
        try b.ret(try b.bitXor(dup, pz));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        _ = try pass.optimizePass(.release, a, &f, a, &.{}, false, null);
        try ssa.validateFunc(a, &f, null);
        // Must NOT equate `add(x, ptr(8))` with `add(a, u64(8))`, so `dup ^ pz` stays live.
        try testing.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .bit_xor));
    }
}

test "scalar folds redundant masked selects and factors common pure ops out of select" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const pass = @import("pass.zig");
    const corners = [_]u64{ 0, 1, 2, 8, 9, 10, 15, 16, 64, 127, 128, 129, 255, math.maxInt(u64) };

    // 1. Redundant mask select folding: valid bounds fold, tight non-power-of-two counterexamples stay.
    const MaskCase = struct {
        cmp_op: Op,
        c: u64,
        mask: u64,
        const_lhs: bool,
        swap_arms: bool,
        expect_fold: bool,
    };
    const mask_cases = [_]MaskCase{
        .{ .cmp_op = .cmp_ult, .c = 128, .mask = 0x7f, .const_lhs = false, .swap_arms = false, .expect_fold = true },
        .{ .cmp_op = .cmp_ult, .c = 128, .mask = 0xff, .const_lhs = false, .swap_arms = false, .expect_fold = true },
        .{ .cmp_op = .cmp_ult, .c = 128, .mask = 0x3f, .const_lhs = false, .swap_arms = false, .expect_fold = false },
        .{ .cmp_op = .cmp_ule, .c = 127, .mask = 0x7f, .const_lhs = false, .swap_arms = false, .expect_fold = true },
        .{ .cmp_op = .cmp_ule, .c = 128, .mask = 0x7f, .const_lhs = false, .swap_arms = false, .expect_fold = false },
        .{ .cmp_op = .cmp_ult, .c = 10, .mask = 15, .const_lhs = false, .swap_arms = false, .expect_fold = true },
        .{ .cmp_op = .cmp_ult, .c = 10, .mask = 9, .const_lhs = false, .swap_arms = false, .expect_fold = false },
        .{ .cmp_op = .cmp_ult, .c = 1, .mask = 0x55, .const_lhs = false, .swap_arms = false, .expect_fold = true },
        .{ .cmp_op = .cmp_ult, .c = 0, .mask = 0x7f, .const_lhs = false, .swap_arms = false, .expect_fold = true },
        .{ .cmp_op = .cmp_ule, .c = 128, .mask = 0x7f, .const_lhs = true, .swap_arms = true, .expect_fold = true },
        .{ .cmp_op = .cmp_ult, .c = 127, .mask = 0x7f, .const_lhs = true, .swap_arms = true, .expect_fold = true },
        .{ .cmp_op = .cmp_ult, .c = 128, .mask = 0x7f, .const_lhs = false, .swap_arms = true, .expect_fold = false },
        .{ .cmp_op = .cmp_eq, .c = 10, .mask = 0b1010, .const_lhs = false, .swap_arms = false, .expect_fold = true },
        .{ .cmp_op = .cmp_eq, .c = 10, .mask = 0b1000, .const_lhs = false, .swap_arms = false, .expect_fold = false },
    };
    for (mask_cases) |tc| {
        var b = try ssa.SsaBuilder.init(a, "sel_mask", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const cv = try b.constU64(tc.c);
        const cmp = if (tc.const_lhs) try b.cmp(tc.cmp_op, cv, x) else try b.cmp(tc.cmp_op, x, cv);
        const masked = try b.bitAnd(x, try b.constU64(tc.mask));
        const res = if (tc.swap_arms)
            try b.select(.u64, cmp, masked, x)
        else
            try b.select(.u64, cmp, x, masked);
        try b.ret(res);
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try pass.optimizePass(.release, a, f, a, &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        errdefer std.debug.print("mask case failed: {any} ops={any}\n", .{ tc, f.insts.items(.op) });
        try testing.expectEqual(tc.expect_fold, mem.countScalar(Op, f.insts.items(.op), .select) == 0);
        for (corners) |vx| {
            var vm = ssa.Interp.init(a, &m, .{});
            try testing.expectEqual(
                try (try vm.call(orig_id, &.{.{ .word = vx }})).bits(),
                try (try vm.call(opt_id, &.{.{ .word = vx }})).bits(),
            );
        }
    }

    // 2. Common-op factoring: `select(c, op(x, a), op(x, b)) -> op(x, select(c, a, b))` and sub operand order.
    const ops_to_test = [_]Op{ .add, .sub, .bit_and, .bit_or, .bit_xor };
    for (ops_to_test) |op| {
        for ([_]bool{ false, true }) |extra_uses| {
            var b = try ssa.SsaBuilder.init(a, "factor_sel", &.{ .u64, .u64, .u64, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const cond = try b.param(0);
            const common = try b.param(1);
            const lhs_v = try b.param(2);
            const rhs_v = try b.param(3);
            const left_op = try b.binop(op, .u64, common, lhs_v);
            const right_op = if (op == .sub)
                try b.binop(op, .u64, common, rhs_v)
            else
                try b.binop(op, .u64, rhs_v, common);
            const sel = try b.select(.u64, cond, left_op, right_op);
            try b.ret(if (extra_uses) try b.mul(sel, try b.mul(left_op, right_op)) else sel);
            var m: ssa.Module = .{};
            defer m.deinit(a);
            const orig_id = try m.addFunction(a, try b.finish());
            const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
            const f = &m.functions.items[opt_id];
            _ = try pass.optimizePass(.release, a, f, a, &.{}, false, null);
            try ssa.validateFunc(a, f, null);
            // Single-use arms factor to 1 `op`; both arms live elsewhere must stay at 2 `op`s.
            try testing.expectEqual(@as(usize, if (extra_uses) 2 else 1), mem.countScalar(Op, f.insts.items(.op), op));
            for ([_][4]u64{ .{ 0, 100, 7, 19 }, .{ 1, 100, 7, 19 }, .{ 1, 0, 1, 2 } }) |args_w| {
                var vm = ssa.Interp.init(a, &m, .{});
                const args = [_]ssa.Interp.Value{
                    .{ .word = args_w[0] },
                    .{ .word = args_w[1] },
                    .{ .word = args_w[2] },
                    .{ .word = args_w[3] },
                };
                try testing.expectEqual(
                    try (try vm.call(orig_id, &args)).bits(),
                    try (try vm.call(opt_id, &args)).bits(),
                );
            }
        }
    }

    // 3. Non-commutative `sub(x, a)` vs `sub(b, x)` must NOT factor, while `sub(a, x)` vs `sub(b, x)` DOES.
    for ([_]bool{ false, true }) |matching_rhs| {
        var b = try ssa.SsaBuilder.init(a, "sub_order", &.{ .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const cond = try b.param(0);
        const x = try b.param(1);
        const av = try b.param(2);
        const bv = try b.param(3);
        const l = if (matching_rhs) try b.sub(av, x) else try b.sub(x, av);
        const r = try b.sub(bv, x);
        try b.ret(try b.select(.u64, cond, l, r));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try pass.optimizePass(.release, a, f, a, &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        try testing.expectEqual(@as(usize, if (matching_rhs) 1 else 2), mem.countScalar(Op, f.insts.items(.op), .sub));
        for ([_][4]u64{ .{ 0, 10, 30, 5 }, .{ 1, 10, 30, 5 } }) |args_w| {
            var vm = ssa.Interp.init(a, &m, .{});
            const args = [_]ssa.Interp.Value{
                .{ .word = args_w[0] },
                .{ .word = args_w[1] },
                .{ .word = args_w[2] },
                .{ .word = args_w[3] },
            };
            try testing.expectEqual(
                try (try vm.call(orig_id, &args)).bits(),
                try (try vm.call(opt_id, &args)).bits(),
            );
        }
    }

    // 4. Combined factoring + mask fold: `select(b < 128, acc + b, acc + (b & 0x7f))` -> `acc + (b & 0x7f)`.
    {
        var b = try ssa.SsaBuilder.init(a, "combined_mask", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const acc = try b.param(0);
        const x = try b.param(1);
        const cmp = try b.cmp(.cmp_ult, x, try b.constU64(128));
        const l = try b.add(acc, x);
        const masked = try b.bitAnd(x, try b.constU64(0x7f));
        const r = try b.add(acc, masked);
        try b.ret(try b.select(.u64, cmp, l, r));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try pass.optimizePass(.release, a, f, a, &.{}, false, null);
        try ssa.validateFunc(a, f, null);
        try testing.expectEqual(@as(usize, 0), mem.countScalar(Op, f.insts.items(.op), .select));
        try testing.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .add));
        try testing.expectEqual(@as(usize, 1), mem.countScalar(Op, f.insts.items(.op), .bit_and));
        for (corners) |vx| {
            var vm = ssa.Interp.init(a, &m, .{});
            const args = [_]ssa.Interp.Value{ .{ .word = 42 }, .{ .word = vx } };
            try testing.expectEqual(
                try (try vm.call(orig_id, &args)).bits(),
                try (try vm.call(opt_id, &args)).bits(),
            );
        }
    }
}
