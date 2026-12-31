//! Pairs independent 128-bit SSA vector operations into 256-bit AVX2 YMM operations (and 4x adjacent
//! 128-bit operations into 512-bit AVX-512 ZMM operations when AVX-512F/BW/DQ/VL are available) while
//! lowering vector values to 16-, 32-, and 64-byte homes for `vector_homes.registersFor`.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const ssa = @import("../../ir/ssa/mod.zig");
const vector_homes = @import("../vector_homes.zig");
const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;
const Function = ssa.Function;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const lang = std.lang;

const window_max: usize = 32;
const chain_max: usize = 16;
const rounds_max: usize = 8;
const phi_linear_max: usize = 64;

const PairKind = enum { load, store, v128, vfma, encoded256, widen_f32, phi };
const InputKind = enum { none, pair, broadcast };

const Input = struct {
    kind: InputKind = .none,
    /// Pair index for `.pair`, source instruction ID for `.broadcast`.
    ref: u32 = NONE,
};

const Pair = struct {
    kind: PairKind,
    lo: Id,
    hi: Id,
    /// Instruction slot in `source` where the combined 256-bit op is emitted (`NONE` for `.phi`).
    emit_at: Id,
    block: u32,
    lhs: Input = .{},
    rhs: Input = .{},
    acc: Input = .{},
    alive: bool = true,
};

const QuadInputKind = enum { none, quad, bcast_v128, bcast_pair };

const QuadInput = struct {
    kind: QuadInputKind = .none,
    /// Quad index for `.quad`, source instruction ID for `.bcast_v128`, pair index for `.bcast_pair`.
    ref: u32 = NONE,
};

const Quad = struct {
    kind: PairKind,
    /// Pair indices for the low (bytes 0..31) and high (bytes 32..63) 256-bit halves.
    lo: u32,
    hi: u32,
    /// Instruction slot in `source` where the combined 512-bit op is emitted (`NONE` for `.phi`).
    emit_at: Id,
    block: u32,
    lhs: QuadInput = .{},
    rhs: QuadInput = .{},
    alive: bool = true,
};

const QuadPick = struct {
    mask: QuadInput,
    yes: QuadInput,
    no: QuadInput,
    inner: [2]u32,
};

const MaskPairKind = enum {
    /// `bit_or(vmask_u8x16(lo), shl(vmask_u8x16(hi), 16))` -> `vpmovmskb r32, ymm(pair)`.
    combine16,
    /// `bit_or(bit_or(base, shl(vmask_u8x16(lo), 32)), shl(vmask_u8x16(hi), 48))` -> `base | (vpmovmskb(pair) << 32)`.
    combine48,
    /// Zero-tested `vmask_u8x16(vor128(lo, hi))` -> `vpmovmskb r32, ymm(pair)`.
    or_nonzero,
};

const MaskPair = struct {
    kind: MaskPairKind,
    root: Id,
    pair: u32,
    base: Id = NONE,
    skipped: [5]Id = @splat(NONE),
    alive: bool = true,
};

const MaskQuad = struct {
    root: Id,
    quad: u32,
    lo_mp: u32,
    hi_mp: u32,
    skipped_shl: Id = NONE,
};

const Slot = struct {
    pair: u32 = NONE,
    lane: u1 = 0,
};

/// Whether `op` has exact per-128-bit-lane semantics when widened to 256-bit AVX2 YMM.
fn pairableV128(op: ssa.VectorOp, aux: u32, can_sra64: bool) bool {
    return switch (op) {
        .vand128,
        .vor128,
        .vxor128,
        .vadd_u8x16,
        .vadd_u16x8,
        .vadd_u32x4,
        .vadd_u64x2,
        .vsub_u8x16,
        .vsub_u16x8,
        .vsub_u32x4,
        .vsub_u64x2,
        .vmul_u8x16,
        .vmul_u16x8,
        .vmul_u32x4,
        .vmul_u64x2,
        .veq_u8x16,
        .veq_u16x8,
        .veq_u32x4,
        .vgt_i8x16,
        .vgt_i16x8,
        .vgt_i32x4,
        .vqadd_u8x16,
        .vqadd_u16x8,
        .vqadd_i8x16,
        .vqadd_i16x8,
        .vqsub_u8x16,
        .vqsub_u16x8,
        .vqsub_i8x16,
        .vqsub_i16x8,
        .vadd_f32x4,
        .vadd_f64x2,
        .vsub_f32x4,
        .vsub_f64x2,
        .vmul_f32x4,
        .vmul_f64x2,
        .vdiv_f32x4,
        .vdiv_f64x2,
        .vshl_u32x4,
        .vshr_u32x4,
        .vshr_i32x4,
        .vshl_u64x2,
        .vshr_u64x2,
        .tbl,
        => true,
        .vshr_i64x2 => can_sra64,
        .vshli, .vshri, .vsari, .vroli => ssa.VectorOp.turn(aux) != null,
        else => false,
    };
}

fn isSplat128(f: *const Function, id: Id) bool {
    if (f.insts.items(.op)[id] != .v128) return false;
    const op = ssa.VectorOp.decode(f.insts.items(.aux)[id]) orelse return false;
    return op == .vsplat64 or op == .vsplat32 or op == .splat;
}

const Analyzer = struct {
    a: Allocator,
    f: *const Function,
    can_sra64: bool,
    can_fma: bool,
    block_of: []u32,
    first_use_in_block: []u32,
    scalar_uses: []u32,
    dom: ssa.DomInfo,
    slot_of: []Slot,
    pairs: ArrayList(Pair) = .empty,
    mask_pairs: ArrayList(MaskPair) = .empty,
    mask_quads: ArrayList(MaskQuad) = .empty,
    mask_pair_of: []u32,
    mask_quad_of: []u32,
    skip_scalar: []bool,
    /// Stage 2 (AVX-512): maps pair index -> quad slot, and source `emit_at` -> live pair index.
    qslot_of: []Slot = &.{},
    pair_emit_at: []u32 = &.{},
    quads: ArrayList(Quad) = .empty,

    fn init(a: Allocator, f: *const Function, can_sra64: bool, can_fma: bool) !Analyzer {
        const n = f.insts.len;
        const block_of = try a.alloc(u32, n);
        @memset(block_of, NONE);
        for (f.blocks.items, 0..) |blk, b| {
            @memset(block_of[blk.inst_start..blk.inst_end], @intCast(b));
        }
        const first_use = try a.alloc(u32, n);
        @memset(first_use, NONE);
        const scalar_uses = try a.alloc(u32, n);
        @memset(scalar_uses, 0);
        for (f.blocks.items, 0..) |blk, b| {
            for (blk.inst_start + 1..blk.inst_end) |i| {
                const op = f.insts.items(.op)[i];
                const is_phi = op == .phi;
                const unary_v128 = op == .v128 and if (ssa.VectorOp.decode(f.insts.items(.aux)[i])) |vop|
                    !vop.binary() and !vop.hasConstArg()
                else
                    false;
                var it = f.operands(i);
                var idx: usize = 0;
                while (it.next()) |use| : (idx += 1) {
                    if (unary_v128 and idx == 1) continue;
                    const v = use.value;
                    if (v < n) {
                        scalar_uses[v] +|= 1;
                        if (!is_phi and block_of[v] == b and first_use[v] == NONE) {
                            first_use[v] = @intCast(i);
                        }
                    }
                }
            }
        }
        const slot_of = try a.alloc(Slot, n);
        @memset(slot_of, .{});
        const mask_pair_of = try a.alloc(u32, n);
        @memset(mask_pair_of, NONE);
        const mask_quad_of = try a.alloc(u32, n);
        @memset(mask_quad_of, NONE);
        const skip_scalar = try a.alloc(bool, n);
        @memset(skip_scalar, false);
        const dom = try ssa.computeDominators(a, f);
        return .{
            .a = a,
            .f = f,
            .can_sra64 = can_sra64,
            .can_fma = can_fma,
            .block_of = block_of,
            .first_use_in_block = first_use,
            .scalar_uses = scalar_uses,
            .dom = dom,
            .slot_of = slot_of,
            .mask_pair_of = mask_pair_of,
            .mask_quad_of = mask_quad_of,
            .skip_scalar = skip_scalar,
        };
    }

    fn addPair(self: *Analyzer, p: Pair) !u32 {
        assert(p.lo != p.hi);
        assert(self.slot_of[p.lo].pair == NONE);
        assert(self.slot_of[p.hi].pair == NONE);
        const idx: u32 = @intCast(self.pairs.items.len);
        try self.pairs.append(self.a, p);
        self.slot_of[p.lo] = .{ .pair = idx, .lane = 0 };
        self.slot_of[p.hi] = .{ .pair = idx, .lane = 1 };
        return idx;
    }

    fn peelCopy(self: *const Analyzer, id: Id) Id {
        var cur = id;
        var steps: usize = 0;
        while (steps < 8 and self.f.insts.items(.op)[cur] == .copy) : (steps += 1) {
            const next = self.f.insts.items(.lhs)[cur];
            if (next == cur or next >= self.f.insts.len) break;
            cur = next;
        }
        return cur;
    }

    fn matchInput(self: *const Analyzer, lo: Id, hi: Id) ?Input {
        const alo = self.peelCopy(lo);
        const ahi = self.peelCopy(hi);
        const sl = self.slot_of[alo];
        const sh = self.slot_of[ahi];
        if (sl.pair != NONE and sl.pair == sh.pair and sl.lane == 0 and sh.lane == 1 and
            self.pairs.items[sl.pair].alive)
        {
            return .{ .kind = .pair, .ref = sl.pair };
        }
        if (alo == ahi) {
            const ty = self.f.insts.items(.ty)[alo];
            if (ty.isVector() and ty.byteWidth() == 16) {
                return .{ .kind = .broadcast, .ref = alo };
            }
        }
        return null;
    }

    /// Position in block `blk` where an operand becomes available (0 if defined in a dominating block or phi).
    fn availInBlock(self: *const Analyzer, blk: u32, in: Input) u32 {
        return switch (in.kind) {
            .none => 0,
            .pair => blk_p: {
                const p = self.pairs.items[in.ref];
                if (p.block != blk or p.kind == .phi) break :blk_p 0;
                break :blk_p p.emit_at;
            },
            .broadcast => blk_b: {
                const v = in.ref;
                if (self.block_of[v] != blk or self.f.insts.items(.op)[v] == .phi) break :blk_b 0;
                const sl = self.slot_of[v];
                if (sl.pair != NONE and self.pairs.items[sl.pair].alive) {
                    const p = self.pairs.items[sl.pair];
                    break :blk_b if (p.kind == .phi) 0 else p.emit_at;
                }
                break :blk_b v;
            },
        };
    }

    /// Safe unique emit slot in `blk` for a pure pair `(lo, hi)` given its matched inputs.
    fn computeEmitPos(self: *const Analyzer, blk: u32, lo: Id, hi: Id, lhs: Input, rhs: Input) ?Id {
        return self.computeEmitPosDep(blk, lo, hi, @max(self.availInBlock(blk, lhs), self.availInBlock(blk, rhs)));
    }

    fn computeEmitPos3(self: *const Analyzer, blk: u32, lo: Id, hi: Id, a: Input, b: Input, c: Input) ?Id {
        const dep = @max(@max(self.availInBlock(blk, a), self.availInBlock(blk, b)), self.availInBlock(blk, c));
        return self.computeEmitPosDep(blk, lo, hi, dep);
    }

    fn availValueInBlock(self: *const Analyzer, blk: u32, v: Id) u32 {
        if (self.block_of[v] != blk or self.f.insts.items(.op)[v] == .phi) return 0;
        const sl = self.slot_of[v];
        if (sl.pair != NONE and self.pairs.items[sl.pair].alive) {
            const p = self.pairs.items[sl.pair];
            return if (p.kind == .phi) 0 else p.emit_at;
        }
        return v;
    }

    fn computeEmitPosDep(self: *const Analyzer, blk: u32, lo: Id, hi: Id, dep: u32) ?Id {
        assert(self.block_of[lo] == blk);
        assert(self.block_of[hi] == blk);
        const first = @min(lo, hi);
        const second = @max(lo, hi);
        if (dep < first) return first;
        if (dep < second) {
            const fu = self.first_use_in_block[first];
            if (fu == NONE or fu > second) return second;
        }
        return null;
    }

    fn seedLoads(self: *Analyzer) !void {
        const ops = self.f.insts.items(.op);
        const lhs = self.f.insts.items(.lhs);
        const rhs = self.f.insts.items(.rhs);
        const tys = self.f.insts.items(.ty);
        for (self.f.blocks.items, 0..) |blk, b| {
            var i = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                if ((ops[i] != .load128 and ops[i] != .peek128) or self.slot_of[i].pair != NONE) continue;
                if (!tys[i].isVector() or tys[i].byteWidth() != 16) continue;
                const stop = @min(blk.inst_end, i + 1 + window_max);
                var j = i + 1;
                while (j < stop) : (j += 1) {
                    if (ops[j] == ops[i] and self.slot_of[j].pair == NONE and lhs[j] == lhs[i] and
                        tys[j].isVector() and tys[j].byteWidth() == 16)
                    {
                        if (@as(u64, rhs[i]) + 16 == rhs[j]) {
                            _ = try self.addPair(.{
                                .kind = .load,
                                .lo = i,
                                .hi = j,
                                .emit_at = i,
                                .block = @intCast(b),
                            });
                            break;
                        }
                        if (@as(u64, rhs[j]) + 16 == rhs[i]) {
                            _ = try self.addPair(.{
                                .kind = .load,
                                .lo = j,
                                .hi = i,
                                .emit_at = i,
                                .block = @intCast(b),
                            });
                            break;
                        }
                    }
                    // Stop before any write, side-effecting, or trapping op so moving the second load to `i` is exact.
                    if ((ops[j].isSideEffecting() and ops[j] != .nop) or
                        ops[j] == .udiv or ops[j] == .sdiv or ops[j] == .urem) break;
                }
            }
        }
    }

    fn seedWidens(self: *Analyzer) !void {
        const ops = self.f.insts.items(.op);
        const lhs = self.f.insts.items(.lhs);
        const aux = self.f.insts.items(.aux);
        const lo_aux = ssa.VectorOp.vf32_to_f64_lo.encode();
        const hi_aux = ssa.VectorOp.vf32_to_f64_hi.encode();
        for (self.f.blocks.items, 0..) |blk, b| {
            const b_id: u32 = @intCast(b);
            var i = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                if (ops[i] != .v128 or self.slot_of[i].pair != NONE) continue;
                if (aux[i] != lo_aux and aux[i] != hi_aux) continue;
                const want_aux = if (aux[i] == lo_aux) hi_aux else lo_aux;
                const src_i = self.peelCopy(lhs[i]);
                const stop = @min(blk.inst_end, i + 1 + window_max);
                var j = i + 1;
                while (j < stop) : (j += 1) {
                    if (ops[j] != .v128 or aux[j] != want_aux or self.slot_of[j].pair != NONE) continue;
                    if (self.peelCopy(lhs[j]) != src_i) continue;
                    const lo = if (aux[i] == lo_aux) i else j;
                    const hi = if (aux[i] == lo_aux) j else i;
                    const dep = self.availValueInBlock(b_id, src_i);
                    const emit_at = self.computeEmitPosDep(b_id, lo, hi, dep) orelse continue;
                    _ = try self.addPair(.{
                        .kind = .widen_f32,
                        .lo = lo,
                        .hi = hi,
                        .emit_at = emit_at,
                        .block = b_id,
                    });
                    break;
                }
            }
        }
    }

    /// Whether swapping the two operands is bit-exact for every lane (excludes ordered ops and IEEE-754 FP ops
    /// whose NaN payload propagation depends on operand order).
    fn bitCommutative(op: ssa.VectorOp) bool {
        if (op.ordered()) return false;
        return switch (op) {
            .vadd_f32x4, .vadd_f64x2, .vmul_f32x4, .vmul_f64x2 => false,
            else => true,
        };
    }

    fn matchV128Pair(
        self: *const Analyzer,
        blk: u32,
        lo: Id,
        hi: Id,
    ) ?struct { lhs: Input, rhs: Input, emit_at: Id } {
        const x = self.f.insts.get(lo);
        const y = self.f.insts.get(hi);
        if (x.op != .v128 or y.op != .v128 or x.aux != y.aux) return null;
        const op = ssa.VectorOp.decode(x.aux) orelse return null;
        if (!pairableV128(op, x.aux, self.can_sra64)) return null;
        if (!op.binary()) {
            const lin = self.matchInput(x.lhs, y.lhs) orelse return null;
            if (lin.kind != .pair) return null;
            const emit_at = self.computeEmitPos(blk, lo, hi, lin, .{}) orelse return null;
            return .{ .lhs = lin, .rhs = .{}, .emit_at = emit_at };
        }
        if (self.matchInput(x.lhs, y.lhs)) |lin| {
            if (self.matchInput(x.rhs, y.rhs)) |rin| {
                if (lin.kind == .pair or rin.kind == .pair) {
                    if (self.computeEmitPos(blk, lo, hi, lin, rin)) |emit_at| {
                        return .{ .lhs = lin, .rhs = rin, .emit_at = emit_at };
                    }
                }
            }
        }
        if (bitCommutative(op)) {
            if (self.matchInput(x.lhs, y.rhs)) |lin| {
                if (self.matchInput(x.rhs, y.lhs)) |rin| {
                    if (lin.kind == .pair or rin.kind == .pair) {
                        if (self.computeEmitPos(blk, lo, hi, lin, rin)) |emit_at| {
                            return .{ .lhs = lin, .rhs = rin, .emit_at = emit_at };
                        }
                    }
                }
            }
        }
        return null;
    }

    fn matchVfmaPair(
        self: *const Analyzer,
        blk: u32,
        lo: Id,
        hi: Id,
    ) ?struct { lhs: Input, rhs: Input, acc: Input, emit_at: Id } {
        if (!self.can_fma) return null;
        const x = self.f.insts.get(lo);
        const y = self.f.insts.get(hi);
        if (x.op != .vfma or y.op != .vfma or x.ty != y.ty) return null;
        const ain = self.matchInput(x.aux, y.aux) orelse return null;
        const lin = self.matchInput(x.lhs, y.lhs) orelse return null;
        const rin = self.matchInput(x.rhs, y.rhs) orelse return null;
        if (lin.kind != .pair and rin.kind != .pair and ain.kind != .pair) return null;
        const emit_at = self.computeEmitPos3(blk, lo, hi, lin, rin, ain) orelse return null;
        return .{ .lhs = lin, .rhs = rin, .acc = ain, .emit_at = emit_at };
    }

    fn propagateEncoded256(self: *Analyzer, require_paired: bool) !bool {
        var changed = false;
        const ops = self.f.insts.items(.op);
        const aux = self.f.insts.items(.aux);
        for (self.f.blocks.items, 0..) |blk, b| {
            const b_id: u32 = @intCast(b);
            var i = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                if (ops[i] != .encoded or self.slot_of[i].pair != NONE) continue;
                const xi = ssa.Encoded.X86.decode(@bitCast(aux[i])) orelse continue;
                if (!xi.isWide256()) continue;
                const args_i = self.f.callArgsOf(i);
                if (args_i.len != 4) continue;
                const stop = @min(blk.inst_end, i + 1 + window_max);
                var j = i + 1;
                while (j < stop) : (j += 1) {
                    if (ops[j] != .encoded or self.slot_of[j].pair != NONE) continue;
                    const xj = ssa.Encoded.X86.decode(@bitCast(aux[j])) orelse continue;
                    if (xj.kind != xi.kind or xj.opcode != xi.opcode or xj.onto == xi.onto) continue;
                    const args_j = self.f.callArgsOf(j);
                    if (!mem.eql(Id, args_i, args_j)) continue;
                    const lo = if (!xi.onto) i else j;
                    const hi = if (!xi.onto) j else i;
                    const lin = self.matchInput(args_i[0], args_i[1]);
                    const rin = self.matchInput(args_i[2], args_i[3]);
                    if (require_paired and (lin == null or rin == null)) continue;
                    var dep: u32 = 0;
                    for (args_i) |v| dep = @max(dep, self.availValueInBlock(b_id, v));
                    const emit_at = self.computeEmitPosDep(b_id, lo, hi, dep) orelse continue;
                    _ = try self.addPair(.{
                        .kind = .encoded256,
                        .lo = lo,
                        .hi = hi,
                        .emit_at = emit_at,
                        .block = b_id,
                        .lhs = lin orelse .{},
                        .rhs = rin orelse .{},
                    });
                    changed = true;
                    break;
                }
            }
        }
        return changed;
    }

    fn propagateV128(self: *Analyzer) !bool {
        var changed = false;
        const ops = self.f.insts.items(.op);
        const aux = self.f.insts.items(.aux);
        const tys = self.f.insts.items(.ty);
        for (self.f.blocks.items, 0..) |blk, b| {
            const b_id: u32 = @intCast(b);
            var i = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                if (self.slot_of[i].pair != NONE) continue;
                if (ops[i] == .vfma and self.can_fma) {
                    const stop = @min(blk.inst_end, i + 1 + window_max);
                    var j = i + 1;
                    while (j < stop) : (j += 1) {
                        if (ops[j] != .vfma or tys[j] != tys[i] or self.slot_of[j].pair != NONE) continue;
                        if (self.matchVfmaPair(b_id, i, j)) |m| {
                            _ = try self.addPair(.{
                                .kind = .vfma,
                                .lo = i,
                                .hi = j,
                                .emit_at = m.emit_at,
                                .block = b_id,
                                .lhs = m.lhs,
                                .rhs = m.rhs,
                                .acc = m.acc,
                            });
                            changed = true;
                            break;
                        }
                        if (self.matchVfmaPair(b_id, j, i)) |m| {
                            _ = try self.addPair(.{
                                .kind = .vfma,
                                .lo = j,
                                .hi = i,
                                .emit_at = m.emit_at,
                                .block = b_id,
                                .lhs = m.lhs,
                                .rhs = m.rhs,
                                .acc = m.acc,
                            });
                            changed = true;
                            break;
                        }
                    }
                    continue;
                }
                if (ops[i] != .v128) continue;
                const op = ssa.VectorOp.decode(aux[i]) orelse continue;
                if (!pairableV128(op, aux[i], self.can_sra64)) continue;
                const stop = @min(blk.inst_end, i + 1 + window_max);
                var j = i + 1;
                while (j < stop) : (j += 1) {
                    if (ops[j] != .v128 or aux[j] != aux[i] or self.slot_of[j].pair != NONE) continue;
                    if (self.matchV128Pair(b_id, i, j)) |m| {
                        _ = try self.addPair(.{
                            .kind = .v128,
                            .lo = i,
                            .hi = j,
                            .emit_at = m.emit_at,
                            .block = b_id,
                            .lhs = m.lhs,
                            .rhs = m.rhs,
                        });
                        changed = true;
                        break;
                    }
                    if (self.matchV128Pair(b_id, j, i)) |m| {
                        _ = try self.addPair(.{
                            .kind = .v128,
                            .lo = j,
                            .hi = i,
                            .emit_at = m.emit_at,
                            .block = b_id,
                            .lhs = m.lhs,
                            .rhs = m.rhs,
                        });
                        changed = true;
                        break;
                    }
                }
            }
        }
        return changed;
    }

    fn phiIncomingForHint(self: *const Analyzer, phi_id: Id, pred: u32, hint: usize) ?Id {
        const args = self.f.phiArgsOf(phi_id);
        if (hint < args.len and args[hint].block == pred) return args[hint].value;
        if (args.len > phi_linear_max) return null;
        for (args) |inc| {
            if (inc.block == pred) return inc.value;
        }
        return null;
    }

    fn phiIncomingFor(self: *const Analyzer, phi_id: Id, pred: u32) ?Id {
        return self.phiIncomingForHint(phi_id, pred, 0);
    }

    fn propagateJoinPhis(self: *Analyzer) !bool {
        var changed = false;
        const ops = self.f.insts.items(.op);
        const tys = self.f.insts.items(.ty);
        for (self.f.blocks.items, 0..) |blk, b| {
            const b_id: u32 = @intCast(b);
            var phi_end = blk.inst_start + 1;
            while (phi_end < blk.inst_end and ops[phi_end] == .phi) : (phi_end += 1) {}
            if (phi_end <= blk.inst_start + 2) continue;
            var i = blk.inst_start + 1;
            while (i < phi_end) : (i += 1) {
                if (self.slot_of[i].pair != NONE or !tys[i].isVector() or tys[i].byteWidth() != 16) continue;
                const args_i = self.f.phiArgsOf(i);
                if (args_i.len > phi_linear_max) continue;
                var j = i + 1;
                while (j < @min(phi_end, i + 1 + 16)) : (j += 1) {
                    if (self.slot_of[j].pair != NONE or !tys[j].isVector() or tys[j].byteWidth() != 16) continue;
                    const args_j = self.f.phiArgsOf(j);
                    if (args_i.len != args_j.len) continue;
                    for ([2][2]Id{ .{ i, j }, .{ j, i } }) |cand| {
                        var has_pair = false;
                        const ok = for (self.f.phiArgsOf(cand[0]), 0..) |inc_lo, k| {
                            const v_hi = self.phiIncomingForHint(cand[1], inc_lo.block, k) orelse break false;
                            const m = self.matchInput(inc_lo.value, v_hi) orelse break false;
                            if (m.kind == .pair) has_pair = true;
                        } else has_pair;
                        if (ok) {
                            _ = try self.addPair(.{
                                .kind = .phi,
                                .lo = cand[0],
                                .hi = cand[1],
                                .emit_at = NONE,
                                .block = b_id,
                            });
                            changed = true;
                            break;
                        }
                    }
                    if (self.slot_of[i].pair != NONE) break;
                }
            }
        }
        return changed;
    }

    const ChainStep = struct {
        kind: enum { v128, vfma } = .v128,
        lo: Id,
        hi: Id,
        block: u32,
        other_is_rhs: bool = false,
        other: Input = .{},
        fma_lhs: Input = .{},
        fma_rhs: Input = .{},
    };

    /// Traces a backedge chain from `(v_lo, v_hi)` backward to `(p_lo, p_hi)`.
    /// Every step must be an unpaired pairable `v128` or `vfma` in the same block with already-paired other operands.
    fn traceBackedgeChain(
        self: *const Analyzer,
        p_lo: Id,
        p_hi: Id,
        start_lo: Id,
        start_hi: Id,
        out: *[chain_max]ChainStep,
    ) ?usize {
        var cur_lo = self.peelCopy(start_lo);
        var cur_hi = self.peelCopy(start_hi);
        var len: usize = 0;
        const ops = self.f.insts.items(.op);
        const aux = self.f.insts.items(.aux);
        const tys = self.f.insts.items(.ty);
        while (cur_lo != p_lo or cur_hi != p_hi) {
            cur_lo = self.peelCopy(cur_lo);
            cur_hi = self.peelCopy(cur_hi);
            if (cur_lo == p_lo and cur_hi == p_hi) break;
            if (len >= chain_max) return null;
            if (cur_lo == cur_hi) return null;
            if (self.slot_of[cur_lo].pair != NONE or self.slot_of[cur_hi].pair != NONE) return null;
            if (self.block_of[cur_lo] != self.block_of[cur_hi]) return null;
            for (out[0..len]) |prev| {
                if (prev.lo == cur_lo or prev.hi == cur_lo or prev.lo == cur_hi or prev.hi == cur_hi) return null;
            }
            if (ops[cur_lo] == .vfma and ops[cur_hi] == .vfma and self.can_fma and tys[cur_lo] == tys[cur_hi]) {
                const x = self.f.insts.get(cur_lo);
                const y = self.f.insts.get(cur_hi);
                const blk = self.block_of[cur_lo];
                const matched: ?[2]Input = if (self.matchInput(x.lhs, y.lhs)) |lin|
                    if (self.matchInput(x.rhs, y.rhs)) |rin| .{ lin, rin } else null
                else
                    null;
                const pair_in = matched orelse return null;
                out[len] = .{
                    .kind = .vfma,
                    .lo = cur_lo,
                    .hi = cur_hi,
                    .block = blk,
                    .fma_lhs = pair_in[0],
                    .fma_rhs = pair_in[1],
                };
                len += 1;
                cur_lo = x.aux;
                cur_hi = y.aux;
                continue;
            }
            if (ops[cur_lo] != .v128 or ops[cur_hi] != .v128 or aux[cur_lo] != aux[cur_hi]) return null;
            const op = ssa.VectorOp.decode(aux[cur_lo]) orelse return null;
            if (!pairableV128(op, aux[cur_lo], self.can_sra64) or !op.binary()) return null;
            const x = self.f.insts.get(cur_lo);
            const y = self.f.insts.get(cur_hi);
            const blk = self.block_of[cur_lo];
            // Check `(lhs, rhs)` and (if commutative) swapped order.
            if (self.matchInput(x.rhs, y.rhs)) |other| {
                out[len] = .{ .lo = cur_lo, .hi = cur_hi, .block = blk, .other_is_rhs = true, .other = other };
                len += 1;
                cur_lo = x.lhs;
                cur_hi = y.lhs;
                continue;
            }
            if (self.matchInput(x.lhs, y.lhs)) |other| {
                out[len] = .{ .lo = cur_lo, .hi = cur_hi, .block = blk, .other_is_rhs = false, .other = other };
                len += 1;
                cur_lo = x.rhs;
                cur_hi = y.rhs;
                continue;
            }
            if (bitCommutative(op)) {
                if (self.matchInput(x.rhs, y.lhs)) |other| {
                    out[len] = .{ .lo = cur_lo, .hi = cur_hi, .block = blk, .other_is_rhs = true, .other = other };
                    len += 1;
                    cur_lo = x.lhs;
                    cur_hi = y.rhs;
                    continue;
                }
                if (self.matchInput(x.lhs, y.rhs)) |other| {
                    out[len] = .{ .lo = cur_lo, .hi = cur_hi, .block = blk, .other_is_rhs = false, .other = other };
                    len += 1;
                    cur_lo = x.rhs;
                    cur_hi = y.lhs;
                    continue;
                }
            }
            return null;
        }
        return if (len > 0) len else null;
    }

    fn tryLoopPhiPair(self: *Analyzer, p_lo: Id, p_hi: Id) !bool {
        if (p_lo == p_hi) return false;
        const ops = self.f.insts.items(.op);
        const tys = self.f.insts.items(.ty);
        if (ops[p_lo] != .phi or ops[p_hi] != .phi) return false;
        if (self.slot_of[p_lo].pair != NONE or self.slot_of[p_hi].pair != NONE) return false;
        if (self.block_of[p_lo] != self.block_of[p_hi]) return false;
        if (!tys[p_lo].isVector() or tys[p_lo].byteWidth() != 16) return false;
        if (!tys[p_hi].isVector() or tys[p_hi].byteWidth() != 16) return false;
        const head = self.block_of[p_lo];
        const args_lo = self.f.phiArgsOf(p_lo);
        if (args_lo.len > phi_linear_max or args_lo.len != self.f.phiArgsOf(p_hi).len) return false;

        var chains_buf: [4][chain_max]ChainStep = undefined;
        var chain_lens: [4]usize = undefined;
        var num_back: usize = 0;
        for (args_lo, 0..) |inc_lo, k| {
            const v_hi = self.phiIncomingForHint(p_hi, inc_lo.block, k) orelse return false;
            if (!self.dom.dominates(head, inc_lo.block)) continue; // Entry edge: free or packed once outside loop.
            if (self.matchInput(inc_lo.value, v_hi) != null) continue;
            if (num_back >= chains_buf.len) return false;
            const len = self.traceBackedgeChain(p_lo, p_hi, inc_lo.value, v_hi, &chains_buf[num_back]) orelse
                return false;
            chain_lens[num_back] = len;
            num_back += 1;
        }
        if (num_back == 0) return false;

        // Require at least one step across the backedge chains to consume a genuine `.pair` (not all broadcasts).
        var any_paired_input = false;
        for (0..num_back) |c_idx| {
            for (chains_buf[c_idx][0..chain_lens[c_idx]]) |step| {
                if (step.kind == .vfma) {
                    if (step.fma_lhs.kind == .pair or step.fma_rhs.kind == .pair) any_paired_input = true;
                } else if (step.other.kind == .pair) {
                    any_paired_input = true;
                }
            }
        }
        if (!any_paired_input) return false;

        // Speculatively commit the phi and chains, rolling back if any emit position conflicts.
        const saved_len = self.pairs.items.len;
        const phi_pair = try self.addPair(.{
            .kind = .phi,
            .lo = p_lo,
            .hi = p_hi,
            .emit_at = NONE,
            .block = head,
        });
        var ok = true;
        commit_all: for (0..num_back) |c_idx| {
            var prev_pair = phi_pair;
            var k = chain_lens[c_idx];
            while (k > 0) {
                k -= 1;
                const step = chains_buf[c_idx][k];
                // A second backedge might reuse an already-paired prefix.
                if (self.slot_of[step.lo].pair != NONE) {
                    const sl = self.slot_of[step.lo];
                    const sh = self.slot_of[step.hi];
                    if (sl.pair == sh.pair and sl.lane == 0 and sh.lane == 1) {
                        prev_pair = sl.pair;
                        continue;
                    }
                    ok = false;
                    break :commit_all;
                }
                if (self.slot_of[step.hi].pair != NONE) {
                    ok = false;
                    break :commit_all;
                }
                const chain_in: Input = .{ .kind = .pair, .ref = prev_pair };
                if (step.kind == .vfma) {
                    const emit_at = self.computeEmitPos3(
                        step.block,
                        step.lo,
                        step.hi,
                        step.fma_lhs,
                        step.fma_rhs,
                        chain_in,
                    ) orelse {
                        ok = false;
                        break :commit_all;
                    };
                    prev_pair = try self.addPair(.{
                        .kind = .vfma,
                        .lo = step.lo,
                        .hi = step.hi,
                        .emit_at = emit_at,
                        .block = step.block,
                        .lhs = step.fma_lhs,
                        .rhs = step.fma_rhs,
                        .acc = chain_in,
                    });
                } else {
                    const lhs_in = if (step.other_is_rhs) chain_in else step.other;
                    const rhs_in = if (step.other_is_rhs) step.other else chain_in;
                    const emit_at = self.computeEmitPos(step.block, step.lo, step.hi, lhs_in, rhs_in) orelse {
                        ok = false;
                        break :commit_all;
                    };
                    prev_pair = try self.addPair(.{
                        .kind = .v128,
                        .lo = step.lo,
                        .hi = step.hi,
                        .emit_at = emit_at,
                        .block = step.block,
                        .lhs = lhs_in,
                        .rhs = rhs_in,
                    });
                }
            }
        }
        if (!ok) {
            for (self.pairs.items[saved_len..]) |p| {
                self.slot_of[p.lo] = .{};
                self.slot_of[p.hi] = .{};
            }
            self.pairs.items.len = saved_len;
            return false;
        }
        return true;
    }

    fn discoverLoopPhis(self: *Analyzer) !bool {
        var changed = false;
        const ops = self.f.insts.items(.op);
        const aux = self.f.insts.items(.aux);
        const tys = self.f.insts.items(.ty);
        for (self.f.blocks.items) |blk| {
            var i = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                if (self.slot_of[i].pair != NONE) continue;
                if (ops[i] == .vfma and self.can_fma) {
                    const x = self.f.insts.get(i);
                    const stop = @min(blk.inst_end, i + 1 + window_max);
                    var j = i + 1;
                    while (j < stop) : (j += 1) {
                        if (ops[j] != .vfma or tys[j] != tys[i] or self.slot_of[j].pair != NONE) continue;
                        const y = self.f.insts.get(j);
                        var paired = false;
                        for ([2][6]Id{
                            .{ x.aux, y.aux, x.lhs, y.lhs, x.rhs, y.rhs },
                            .{ y.aux, x.aux, y.lhs, x.lhs, y.rhs, x.rhs },
                        }) |c| {
                            const m0 = self.matchInput(c[2], c[3]) orelse continue;
                            const m1 = self.matchInput(c[4], c[5]) orelse continue;
                            if (m0.kind != .pair and m1.kind != .pair) continue;
                            if (try self.tryLoopPhiPair(self.peelCopy(c[0]), self.peelCopy(c[1]))) {
                                changed = true;
                                paired = true;
                                break;
                            }
                        }
                        if (paired) break;
                    }
                    continue;
                }
                if (ops[i] != .v128) continue;
                const op = ssa.VectorOp.decode(aux[i]) orelse continue;
                if (!pairableV128(op, aux[i], self.can_sra64) or !op.binary()) continue;
                const x = self.f.insts.get(i);
                const stop = @min(blk.inst_end, i + 1 + window_max);
                var j = i + 1;
                while (j < stop) : (j += 1) {
                    if (ops[j] != .v128 or aux[j] != aux[i] or self.slot_of[j].pair != NONE) continue;
                    const y = self.f.insts.get(j);
                    const cands = [_][4]Id{
                        .{ x.lhs, y.lhs, x.rhs, y.rhs },
                        .{ x.rhs, y.rhs, x.lhs, y.lhs },
                        .{ y.lhs, x.lhs, y.rhs, x.rhs },
                        .{ y.rhs, x.rhs, y.lhs, x.lhs },
                    };
                    var paired = false;
                    for (cands) |c| {
                        const known = self.matchInput(c[2], c[3]) orelse continue;
                        if (known.kind != .pair) continue;
                        if (try self.tryLoopPhiPair(self.peelCopy(c[0]), self.peelCopy(c[1]))) {
                            changed = true;
                            paired = true;
                            break;
                        }
                    }
                    if (paired) break;
                }
            }
        }
        return changed;
    }

    fn pairStores(self: *Analyzer) !void {
        const ops = self.f.insts.items(.op);
        const lhs = self.f.insts.items(.lhs);
        const rhs = self.f.insts.items(.rhs);
        const aux = self.f.insts.items(.aux);
        for (self.f.blocks.items, 0..) |blk, b| {
            var i = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                if (ops[i] != .store128 or self.slot_of[i].pair != NONE) continue;
                const stop = @min(blk.inst_end, i + 1 + window_max);
                var j = i + 1;
                while (j < stop) : (j += 1) {
                    if (ops[j] == .store128 and self.slot_of[j].pair == NONE and lhs[j] == lhs[i]) {
                        const lo_first = @as(u64, aux[i]) + 16 == aux[j];
                        const hi_first = @as(u64, aux[j]) + 16 == aux[i];
                        if (lo_first or hi_first) {
                            const lo = if (lo_first) i else j;
                            const hi = if (lo_first) j else i;
                            if (self.matchInput(rhs[lo], rhs[hi])) |val_in| {
                                if (val_in.kind == .pair or isSplat128(self.f, val_in.ref)) {
                                    _ = try self.addPair(.{
                                        .kind = .store,
                                        .lo = lo,
                                        .hi = hi,
                                        .emit_at = j,
                                        .block = @intCast(b),
                                        .lhs = val_in,
                                    });
                                    break;
                                }
                            }
                        }
                        break;
                    }
                    if ((ops[j].isSideEffecting() and ops[j] != .nop) or
                        ops[j].readsMemory() or
                        ops[j].accessWidth() != 0 or
                        ops[j] == .udiv or ops[j] == .sdiv or ops[j] == .urem) break;
                }
            }
        }
    }

    fn isConstVal(self: *const Analyzer, id: Id, want: u64) bool {
        return id < self.f.insts.len and self.f.insts.items(.op)[id] == .const_u64 and self.f.constValueAt(id) == want;
    }

    fn pairAvailAt(self: *const Analyzer, p_idx: u32, blk: u32, at: Id) bool {
        const p = self.pairs.items[p_idx];
        if (!p.alive) return false;
        if (p.block == blk) return p.kind == .phi or p.emit_at < at;
        return p.kind != .phi and self.dom.dominates(p.block, blk);
    }

    fn quadAvailAt(self: *const Analyzer, q_idx: u32, blk: u32, at: Id) bool {
        const q = self.quads.items[q_idx];
        if (!q.alive) return false;
        if (q.block == blk) return q.kind == .phi or q.emit_at < at;
        return q.kind != .phi and self.dom.dominates(q.block, blk);
    }

    fn discoverMaskPairs(self: *Analyzer) !void {
        const ops = self.f.insts.items(.op);
        const tys = self.f.insts.items(.ty);
        const lhs = self.f.insts.items(.lhs);
        const rhs = self.f.insts.items(.rhs);
        const aux = self.f.insts.items(.aux);
        const n = ops.len;
        const mask_enc = ssa.VectorOp.vmask_u8x16.encode();
        const vor_enc = ssa.VectorOp.vor128.encode();

        var has_mask = false;
        for (ops, aux) |op, ax| {
            if (op == .v128 and ax == mask_enc) {
                has_mask = true;
                break;
            }
        }
        if (!has_mask) return;

        // Track values observed by anything other than a zero/non-zero test (`branch` or `cmp_eq/ne 0`).
        const non_zero_tested = try self.a.alloc(bool, n);
        @memset(non_zero_tested, false);
        for (0..n) |u| {
            const ux = self.f.insts.get(u);
            var it = self.f.operands(u);
            while (it.next()) |in| {
                if (in.value >= n) continue;
                const zt = (ux.op == .branch and ux.lhs == in.value) or
                    ((ux.op == .cmp_eq or ux.op == .cmp_ne) and
                        ((ux.lhs == in.value and self.isConstVal(ux.rhs, 0)) or
                            (ux.rhs == in.value and self.isConstVal(ux.lhs, 0))));
                if (!zt) non_zero_tested[in.value] = true;
            }
        }

        // Pass 1: combine `bit_or(vmask_u8x16(lo), shl(vmask_u8x16(hi), 16))` into 256-bit `vpmovmskb`.
        for (0..n) |i| {
            const id: Id = @intCast(i);
            if (ops[i] != .bit_or or tys[i] != .u64 or self.skip_scalar[i]) continue;
            const blk = self.block_of[i];
            for ([2][2]Id{ .{ lhs[i], rhs[i] }, .{ rhs[i], lhs[i] } }) |cand| {
                const m0 = cand[0];
                const sh1 = cand[1];
                if (ops[m0] != .v128 or aux[m0] != mask_enc or self.scalar_uses[m0] != 1 or self.block_of[m0] != blk) {
                    continue;
                }
                if (ops[sh1] != .shl or tys[sh1] != .u64 or !self.isConstVal(rhs[sh1], 16) or
                    self.scalar_uses[sh1] != 1 or self.block_of[sh1] != blk) continue;
                const m1 = lhs[sh1];
                if (ops[m1] != .v128 or aux[m1] != mask_enc or self.scalar_uses[m1] != 1 or self.block_of[m1] != blk) {
                    continue;
                }
                const pm = self.matchInput(lhs[m0], lhs[m1]) orelse continue;
                if (pm.kind != .pair or !self.pairAvailAt(pm.ref, blk, id)) continue;
                const mp_idx: u32 = @intCast(self.mask_pairs.items.len);
                try self.mask_pairs.append(self.a, .{
                    .kind = .combine16,
                    .root = id,
                    .pair = pm.ref,
                    .skipped = .{ m0, m1, sh1, NONE, NONE },
                });
                self.mask_pair_of[id] = mp_idx;
                self.skip_scalar[m0] = true;
                self.skip_scalar[m1] = true;
                self.skip_scalar[sh1] = true;
                break;
            }
        }

        // Pass 2: left-associated `bit_or(bit_or(base, shl(m2, 32)), shl(m3, 48))` -> `base | (vpmovmskb(P_hi) << 32)`.
        for (0..n) |i| {
            const id: Id = @intCast(i);
            if (ops[i] != .bit_or or tys[i] != .u64 or self.skip_scalar[i] or self.mask_pair_of[i] != NONE) continue;
            const blk = self.block_of[i];
            for ([2][2]Id{ .{ lhs[i], rhs[i] }, .{ rhs[i], lhs[i] } }) |cand| {
                const mid = cand[0];
                const sh48 = cand[1];
                if (ops[mid] != .bit_or or tys[mid] != .u64 or self.scalar_uses[mid] != 1 or
                    self.block_of[mid] != blk or self.skip_scalar[mid] or self.mask_pair_of[mid] != NONE) continue;
                if (ops[sh48] != .shl or tys[sh48] != .u64 or !self.isConstVal(rhs[sh48], 48) or
                    self.scalar_uses[sh48] != 1 or self.block_of[sh48] != blk) continue;
                const m3 = lhs[sh48];
                if (ops[m3] != .v128 or aux[m3] != mask_enc or self.scalar_uses[m3] != 1 or self.block_of[m3] != blk) {
                    continue;
                }
                var matched = false;
                for ([2][2]Id{ .{ lhs[mid], rhs[mid] }, .{ rhs[mid], lhs[mid] } }) |mc| {
                    const base_id = mc[0];
                    const sh32 = mc[1];
                    if (ops[sh32] != .shl or tys[sh32] != .u64 or !self.isConstVal(rhs[sh32], 32) or
                        self.scalar_uses[sh32] != 1 or self.block_of[sh32] != blk) continue;
                    const m2 = lhs[sh32];
                    if (ops[m2] != .v128 or aux[m2] != mask_enc or self.scalar_uses[m2] != 1 or
                        self.block_of[m2] != blk) continue;
                    const pm = self.matchInput(lhs[m2], lhs[m3]) orelse continue;
                    if (pm.kind != .pair or !self.pairAvailAt(pm.ref, blk, id)) continue;
                    const mp_idx: u32 = @intCast(self.mask_pairs.items.len);
                    try self.mask_pairs.append(self.a, .{
                        .kind = .combine48,
                        .root = id,
                        .pair = pm.ref,
                        .base = base_id,
                        .skipped = .{ mid, m2, sh32, m3, sh48 },
                    });
                    self.mask_pair_of[id] = mp_idx;
                    self.skip_scalar[mid] = true;
                    self.skip_scalar[m2] = true;
                    self.skip_scalar[sh32] = true;
                    self.skip_scalar[m3] = true;
                    self.skip_scalar[sh48] = true;
                    matched = true;
                    break;
                }
                if (matched) break;
            }
        }

        // Pass 3: zero-tested `vmask_u8x16(vor128(lo, hi))` -> direct 256-bit `vpmovmskb` on pair `(lo, hi)`.
        for (0..n) |i| {
            const id: Id = @intCast(i);
            if (ops[i] != .v128 or aux[i] != mask_enc or self.skip_scalar[i]) continue;
            if (self.scalar_uses[i] == 0 or non_zero_tested[i]) continue;
            const blk = self.block_of[i];
            const or_vec = lhs[i];
            if (ops[or_vec] != .v128 or aux[or_vec] != vor_enc or self.scalar_uses[or_vec] != 1 or
                self.block_of[or_vec] != blk) continue;
            if (self.slot_of[or_vec].pair != NONE) continue;
            const ox = self.f.insts.get(or_vec);
            const pm = blk_m: {
                if (self.matchInput(ox.lhs, ox.rhs)) |m| if (m.kind == .pair) break :blk_m m;
                if (self.matchInput(ox.rhs, ox.lhs)) |m| if (m.kind == .pair) break :blk_m m;
                break :blk_m null;
            } orelse continue;
            if (!self.pairAvailAt(pm.ref, blk, id)) continue;
            const mp_idx: u32 = @intCast(self.mask_pairs.items.len);
            try self.mask_pairs.append(self.a, .{
                .kind = .or_nonzero,
                .root = id,
                .pair = pm.ref,
                .skipped = .{ or_vec, NONE, NONE, NONE, NONE },
            });
            self.mask_pair_of[id] = mp_idx;
            self.skip_scalar[or_vec] = true;
        }
    }

    fn discoverMaskQuads(self: *Analyzer) !void {
        const ops = self.f.insts.items(.op);
        const tys = self.f.insts.items(.ty);
        const lhs = self.f.insts.items(.lhs);
        const rhs = self.f.insts.items(.rhs);
        const mps = self.mask_pairs.items;
        if (mps.len < 2) return;

        // Form A: balanced `bit_or(lo_mp, shl(hi_mp, 32))` -> single 512-bit `vpmovb2m + kmovq`.
        for (0..ops.len) |i| {
            const id: Id = @intCast(i);
            if (ops[i] != .bit_or or tys[i] != .u64 or self.skip_scalar[i] or self.mask_pair_of[i] != NONE) continue;
            const blk = self.block_of[i];
            for ([2][2]Id{ .{ lhs[i], rhs[i] }, .{ rhs[i], lhs[i] } }) |cand| {
                const lo_id = cand[0];
                const shi = cand[1];
                const lo_idx = self.mask_pair_of[lo_id];
                if (lo_idx == NONE or !mps[lo_idx].alive or mps[lo_idx].kind != .combine16) continue;
                if (self.scalar_uses[lo_id] != 1 or self.block_of[lo_id] != blk) continue;
                if (ops[shi] != .shl or tys[shi] != .u64 or !self.isConstVal(rhs[shi], 32) or
                    self.scalar_uses[shi] != 1 or self.block_of[shi] != blk) continue;
                const hi_id = lhs[shi];
                const hi_idx = self.mask_pair_of[hi_id];
                if (hi_idx == NONE or !mps[hi_idx].alive or mps[hi_idx].kind != .combine16) continue;
                if (self.scalar_uses[hi_id] != 1 or self.block_of[hi_id] != blk) continue;
                const qm = self.matchQuadInput(
                    .{ .kind = .pair, .ref = mps[lo_idx].pair },
                    .{ .kind = .pair, .ref = mps[hi_idx].pair },
                ) orelse continue;
                if (qm.kind != .quad or !self.quadAvailAt(qm.ref, blk, id)) continue;
                const mq_idx: u32 = @intCast(self.mask_quads.items.len);
                try self.mask_quads.append(self.a, .{
                    .root = id,
                    .quad = qm.ref,
                    .lo_mp = lo_idx,
                    .hi_mp = hi_idx,
                    .skipped_shl = shi,
                });
                self.mask_quad_of[id] = mq_idx;
                mps[lo_idx].alive = false;
                mps[hi_idx].alive = false;
                self.skip_scalar[lo_id] = true;
                self.skip_scalar[hi_id] = true;
                self.skip_scalar[shi] = true;
                break;
            }
        }

        // Form B: left-associated `.combine48` whose `base` is a single-use `.combine16` in the same block.
        for (mps, 0..) |*hi_mp, hi_i| {
            if (!hi_mp.alive or hi_mp.kind != .combine48) continue;
            const lo_id = hi_mp.base;
            const lo_idx = self.mask_pair_of[lo_id];
            if (lo_idx == NONE or !mps[lo_idx].alive or mps[lo_idx].kind != .combine16) continue;
            const blk = self.block_of[hi_mp.root];
            if (self.scalar_uses[lo_id] != 1 or self.block_of[lo_id] != blk) continue;
            const qm = self.matchQuadInput(
                .{ .kind = .pair, .ref = mps[lo_idx].pair },
                .{ .kind = .pair, .ref = hi_mp.pair },
            ) orelse continue;
            if (qm.kind != .quad or !self.quadAvailAt(qm.ref, blk, hi_mp.root)) continue;
            const mq_idx: u32 = @intCast(self.mask_quads.items.len);
            try self.mask_quads.append(self.a, .{
                .root = hi_mp.root,
                .quad = qm.ref,
                .lo_mp = lo_idx,
                .hi_mp = @intCast(hi_i),
            });
            self.mask_quad_of[hi_mp.root] = mq_idx;
            mps[lo_idx].alive = false;
            hi_mp.alive = false;
            self.skip_scalar[lo_id] = true;
        }
    }

    /// Drops any `.load` pair that feeds zero paired ops/stores/phis/masks so we never load 256-bit just to unpack it.
    fn pruneUnconsumedLoads(self: *Analyzer) !usize {
        const used = try self.a.alloc(bool, self.pairs.items.len);
        @memset(used, false);
        for (self.pairs.items) |p| {
            if (!p.alive) continue;
            if (p.lhs.kind == .pair) used[p.lhs.ref] = true;
            if (p.rhs.kind == .pair) used[p.rhs.ref] = true;
            if (p.acc.kind == .pair) used[p.acc.ref] = true;
            if (p.kind == .phi) {
                for (self.f.phiArgsOf(p.lo), 0..) |inc_lo, k| {
                    const v_hi = self.phiIncomingForHint(p.hi, inc_lo.block, k) orelse continue;
                    if (self.matchInput(inc_lo.value, v_hi)) |m| {
                        if (m.kind == .pair) used[m.ref] = true;
                    }
                }
            }
        }
        for (self.mask_pairs.items) |mp| {
            if (mp.alive) used[mp.pair] = true;
        }
        var live: usize = 0;
        for (self.pairs.items, used, 0..) |*p, u, idx| {
            if ((p.kind == .load or p.kind == .widen_f32) and !u) {
                p.alive = false;
                self.slot_of[p.lo] = .{};
                self.slot_of[p.hi] = .{};
                continue;
            }
            if (p.alive) {
                assert(self.slot_of[p.lo].pair == idx);
                live += 1;
            }
        }
        return live;
    }

    fn run(self: *Analyzer, widen_512: bool) !usize {
        try self.seedLoads();
        try self.seedWidens();
        for (0..rounds_max) |_| {
            var changed = false;
            if (try self.propagateV128()) changed = true;
            if (try self.propagateEncoded256(true)) changed = true;
            if (try self.propagateJoinPhis()) changed = true;
            if (try self.discoverLoopPhis()) changed = true;
            if (!changed) break;
        }
        if (try self.propagateEncoded256(false)) {
            for (0..rounds_max) |_| {
                var changed = false;
                if (try self.propagateV128()) changed = true;
                if (try self.propagateEncoded256(false)) changed = true;
                if (try self.propagateJoinPhis()) changed = true;
                if (try self.discoverLoopPhis()) changed = true;
                if (!changed) break;
            }
        }
        try self.pairStores();
        try self.discoverMaskPairs();
        const live_pairs = try self.pruneUnconsumedLoads();
        if (live_pairs >= 2 and widen_512) {
            try self.runQuads();
        }
        return live_pairs;
    }

    fn isLiveQuadPair(self: *const Analyzer, p_idx: u32) bool {
        if (self.qslot_of.len == 0) return false;
        const qs = self.qslot_of[p_idx];
        return qs.pair != NONE and self.quads.items[qs.pair].alive;
    }

    fn addQuad(self: *Analyzer, q: Quad) !u32 {
        assert(q.lo != q.hi);
        assert(self.qslot_of[q.lo].pair == NONE);
        assert(self.qslot_of[q.hi].pair == NONE);
        const idx: u32 = @intCast(self.quads.items.len);
        try self.quads.append(self.a, q);
        self.qslot_of[q.lo] = .{ .pair = idx, .lane = 0 };
        self.qslot_of[q.hi] = .{ .pair = idx, .lane = 1 };
        return idx;
    }

    fn matchQuadInput(self: *const Analyzer, in_lo: Input, in_hi: Input) ?QuadInput {
        if (in_lo.kind == .pair and in_hi.kind == .pair) {
            const sl = self.qslot_of[in_lo.ref];
            const sh = self.qslot_of[in_hi.ref];
            if (sl.pair != NONE and sl.pair == sh.pair and sl.lane == 0 and sh.lane == 1 and
                self.quads.items[sl.pair].alive)
            {
                return .{ .kind = .quad, .ref = sl.pair };
            }
            if (in_lo.ref == in_hi.ref) return .{ .kind = .bcast_pair, .ref = in_lo.ref };
        }
        if (in_lo.kind == .broadcast and in_hi.kind == .broadcast and in_lo.ref == in_hi.ref) {
            return .{ .kind = .bcast_v128, .ref = in_lo.ref };
        }
        return null;
    }

    fn quadAvailInBlock(self: *const Analyzer, blk: u32, in: QuadInput) u32 {
        return switch (in.kind) {
            .none => 0,
            .quad => blk_q: {
                const q = self.quads.items[in.ref];
                if (q.block != blk or q.kind == .phi) break :blk_q 0;
                break :blk_q q.emit_at;
            },
            .bcast_pair => blk_bp: {
                const p = self.pairs.items[in.ref];
                if (p.block != blk or p.kind == .phi) break :blk_bp 0;
                if (self.isLiveQuadPair(in.ref)) {
                    const q = self.quads.items[self.qslot_of[in.ref].pair];
                    break :blk_bp if (q.kind == .phi) 0 else q.emit_at;
                }
                break :blk_bp p.emit_at;
            },
            .bcast_v128 => blk_bv: {
                const v = in.ref;
                if (self.block_of[v] != blk or self.f.insts.items(.op)[v] == .phi) break :blk_bv 0;
                const sl = self.slot_of[v];
                if (sl.pair != NONE and self.pairs.items[sl.pair].alive) {
                    if (self.isLiveQuadPair(sl.pair)) {
                        const q = self.quads.items[self.qslot_of[sl.pair].pair];
                        break :blk_bv if (q.kind == .phi) 0 else q.emit_at;
                    }
                    const p = self.pairs.items[sl.pair];
                    break :blk_bv if (p.kind == .phi) 0 else p.emit_at;
                }
                break :blk_bv v;
            },
        };
    }

    fn computeQuadEmitPos(self: *const Analyzer, blk: u32, lo_p: u32, hi_p: u32, lhs: QuadInput, rhs: QuadInput) ?Id {
        const pl = self.pairs.items[lo_p];
        const ph = self.pairs.items[hi_p];
        assert(pl.block == blk and ph.block == blk);
        const first_p = if (pl.emit_at < ph.emit_at) pl else ph;
        const first = @min(pl.emit_at, ph.emit_at);
        const second = @max(pl.emit_at, ph.emit_at);
        const dep = @max(self.quadAvailInBlock(blk, lhs), self.quadAvailInBlock(blk, rhs));
        if (dep < first) return first;
        if (dep < second) {
            const fu0 = self.first_use_in_block[first_p.lo];
            const fu1 = self.first_use_in_block[first_p.hi];
            if ((fu0 == NONE or fu0 > second) and (fu1 == NONE or fu1 > second)) return second;
        }
        return null;
    }

    fn seedQuadLoads(self: *Analyzer) !void {
        const ops = self.f.insts.items(.op);
        const lhs = self.f.insts.items(.lhs);
        const rhs = self.f.insts.items(.rhs);
        for (self.f.blocks.items, 0..) |blk, b| {
            var i = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                const pi = self.pair_emit_at[i];
                if (pi == NONE or self.qslot_of[pi].pair != NONE) continue;
                const p_i = self.pairs.items[pi];
                if (!p_i.alive or p_i.kind != .load) continue;
                const stop = @min(blk.inst_end, i + 1 + window_max * 2);
                var j = i + 1;
                while (j < stop) : (j += 1) {
                    const pj = self.pair_emit_at[j];
                    if (pj != NONE and self.qslot_of[pj].pair == NONE) {
                        const p_j = self.pairs.items[pj];
                        if (p_j.alive and p_j.kind == .load and ops[p_j.lo] == ops[p_i.lo] and
                            lhs[p_j.lo] == lhs[p_i.lo])
                        {
                            if (@as(u64, rhs[p_i.lo]) + 32 == rhs[p_j.lo]) {
                                _ = try self.addQuad(.{
                                    .kind = .load,
                                    .lo = pi,
                                    .hi = pj,
                                    .emit_at = i,
                                    .block = @intCast(b),
                                });
                                break;
                            }
                            if (@as(u64, rhs[p_j.lo]) + 32 == rhs[p_i.lo]) {
                                _ = try self.addQuad(.{
                                    .kind = .load,
                                    .lo = pj,
                                    .hi = pi,
                                    .emit_at = i,
                                    .block = @intCast(b),
                                });
                                break;
                            }
                        }
                    }
                    if ((ops[j].isSideEffecting() and ops[j] != .nop) or
                        ops[j] == .udiv or ops[j] == .sdiv or ops[j] == .urem) break;
                }
            }
        }
    }

    fn matchQuadV128(
        self: *const Analyzer,
        blk: u32,
        lo_p: u32,
        hi_p: u32,
    ) ?struct { lhs: QuadInput, rhs: QuadInput, emit_at: Id } {
        const pl = self.pairs.items[lo_p];
        const ph = self.pairs.items[hi_p];
        if (!pl.alive or !ph.alive or pl.kind != .v128 or ph.kind != .v128) return null;
        const aux_lo = self.f.insts.items(.aux)[pl.lo];
        if (aux_lo != self.f.insts.items(.aux)[ph.lo]) return null;
        const op = ssa.VectorOp.decode(aux_lo) orelse return null;
        if (!pairableV128(op, aux_lo, self.can_sra64)) return null;
        if (!op.binary()) {
            const lin = self.matchQuadInput(pl.lhs, ph.lhs) orelse return null;
            if (lin.kind != .quad) return null;
            const emit_at = self.computeQuadEmitPos(blk, lo_p, hi_p, lin, .{}) orelse return null;
            return .{ .lhs = lin, .rhs = .{}, .emit_at = emit_at };
        }
        if (self.matchQuadInput(pl.lhs, ph.lhs)) |lin| {
            if (self.matchQuadInput(pl.rhs, ph.rhs)) |rin| {
                if (lin.kind == .quad or rin.kind == .quad) {
                    if (self.computeQuadEmitPos(blk, lo_p, hi_p, lin, rin)) |emit_at| {
                        return .{ .lhs = lin, .rhs = rin, .emit_at = emit_at };
                    }
                }
            }
        }
        if (bitCommutative(op)) {
            if (self.matchQuadInput(pl.lhs, ph.rhs)) |lin| {
                if (self.matchQuadInput(pl.rhs, ph.lhs)) |rin| {
                    if (lin.kind == .quad or rin.kind == .quad) {
                        if (self.computeQuadEmitPos(blk, lo_p, hi_p, lin, rin)) |emit_at| {
                            return .{ .lhs = lin, .rhs = rin, .emit_at = emit_at };
                        }
                    }
                }
            }
        }
        return null;
    }

    fn propagateQuadV128(self: *Analyzer) !bool {
        var changed = false;
        for (self.f.blocks.items, 0..) |blk, b| {
            const b_id: u32 = @intCast(b);
            var i = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                const pi = self.pair_emit_at[i];
                if (pi == NONE or self.qslot_of[pi].pair != NONE) continue;
                const p_i = self.pairs.items[pi];
                if (!p_i.alive or p_i.kind != .v128) continue;
                const aux_i = self.f.insts.items(.aux)[p_i.lo];
                const stop = @min(blk.inst_end, i + 1 + window_max * 2);
                var j = i + 1;
                while (j < stop) : (j += 1) {
                    const pj = self.pair_emit_at[j];
                    if (pj == NONE or self.qslot_of[pj].pair != NONE) continue;
                    const p_j = self.pairs.items[pj];
                    if (!p_j.alive or p_j.kind != .v128 or self.f.insts.items(.aux)[p_j.lo] != aux_i) continue;
                    if (self.matchQuadV128(b_id, pi, pj)) |m| {
                        _ = try self.addQuad(.{
                            .kind = .v128,
                            .lo = pi,
                            .hi = pj,
                            .emit_at = m.emit_at,
                            .block = b_id,
                            .lhs = m.lhs,
                            .rhs = m.rhs,
                        });
                        changed = true;
                        break;
                    }
                    if (self.matchQuadV128(b_id, pj, pi)) |m| {
                        _ = try self.addQuad(.{
                            .kind = .v128,
                            .lo = pj,
                            .hi = pi,
                            .emit_at = m.emit_at,
                            .block = b_id,
                            .lhs = m.lhs,
                            .rhs = m.rhs,
                        });
                        changed = true;
                        break;
                    }
                }
            }
        }
        return changed;
    }

    fn phiPairIncomingFor(self: *const Analyzer, p_idx: u32, pred: u32, hint: usize) ?Input {
        const p = self.pairs.items[p_idx];
        assert(p.kind == .phi);
        const v_lo = self.phiIncomingForHint(p.lo, pred, hint) orelse return null;
        const v_hi = self.phiIncomingForHint(p.hi, pred, hint) orelse return null;
        return self.matchInput(v_lo, v_hi);
    }

    fn propagateQuadJoinPhis(self: *Analyzer) !bool {
        var changed = false;
        const pairs = self.pairs.items;
        // Group live unquadded phi pairs by block in O(P) so candidate matching never scans across blocks.
        const head_by_blk = try self.a.alloc(u32, self.f.blocks.items.len);
        const next_in_blk = try self.a.alloc(u32, pairs.len);
        @memset(head_by_blk, NONE);
        @memset(next_in_blk, NONE);
        var idx = pairs.len;
        while (idx > 0) {
            idx -= 1;
            const p = pairs[idx];
            if (!p.alive or p.kind != .phi or self.qslot_of[idx].pair != NONE) continue;
            if (self.f.phiArgsOf(p.lo).len > phi_linear_max) continue;
            next_in_blk[idx] = head_by_blk[p.block];
            head_by_blk[p.block] = @intCast(idx);
        }
        for (head_by_blk) |first| {
            var pi = first;
            while (pi != NONE) : (pi = next_in_blk[pi]) {
                if (self.qslot_of[pi].pair != NONE) continue;
                const p_i = pairs[pi];
                const args_len = self.f.phiArgsOf(p_i.lo).len;
                var pj = next_in_blk[pi];
                while (pj != NONE) : (pj = next_in_blk[pj]) {
                    if (self.qslot_of[pj].pair != NONE) continue;
                    const p_j = pairs[pj];
                    if (self.f.phiArgsOf(p_j.lo).len != args_len) continue;
                    for ([2][2]u32{ .{ pi, pj }, .{ pj, pi } }) |cand| {
                        var has_quad = false;
                        const ok = for (self.f.phiArgsOf(pairs[cand[0]].lo), 0..) |inc, k| {
                            const in_lo = self.phiPairIncomingFor(cand[0], inc.block, k) orelse break false;
                            const in_hi = self.phiPairIncomingFor(cand[1], inc.block, k) orelse break false;
                            const qm = self.matchQuadInput(in_lo, in_hi) orelse break false;
                            if (qm.kind == .quad) has_quad = true;
                        } else has_quad;
                        if (ok) {
                            _ = try self.addQuad(.{
                                .kind = .phi,
                                .lo = cand[0],
                                .hi = cand[1],
                                .emit_at = NONE,
                                .block = p_i.block,
                            });
                            changed = true;
                            break;
                        }
                    }
                    if (self.qslot_of[pi].pair != NONE) break;
                }
            }
        }
        return changed;
    }

    const QuadChainStep = struct {
        lo: u32,
        hi: u32,
        block: u32,
        other_is_rhs: bool,
        other: QuadInput,
    };

    fn traceQuadBackedgeChain(
        self: *const Analyzer,
        phi_lo: u32,
        phi_hi: u32,
        start_lo: u32,
        start_hi: u32,
        out: *[chain_max]QuadChainStep,
    ) ?usize {
        var cur_lo = start_lo;
        var cur_hi = start_hi;
        var len: usize = 0;
        const pairs = self.pairs.items;
        const aux = self.f.insts.items(.aux);
        while (cur_lo != phi_lo or cur_hi != phi_hi) {
            if (len >= chain_max) return null;
            if (cur_lo == cur_hi) return null;
            if (self.qslot_of[cur_lo].pair != NONE or self.qslot_of[cur_hi].pair != NONE) return null;
            const pl = pairs[cur_lo];
            const ph = pairs[cur_hi];
            if (!pl.alive or !ph.alive or pl.kind != .v128 or ph.kind != .v128) return null;
            if (pl.block != ph.block or aux[pl.lo] != aux[ph.lo]) return null;
            const op = ssa.VectorOp.decode(aux[pl.lo]) orelse return null;
            if (!pairableV128(op, aux[pl.lo], self.can_sra64) or !op.binary()) return null;
            for (out[0..len]) |prev| {
                if (prev.lo == cur_lo or prev.hi == cur_lo or prev.lo == cur_hi or prev.hi == cur_hi) return null;
            }
            if (self.matchQuadInput(pl.rhs, ph.rhs)) |other| {
                if (pl.lhs.kind == .pair and ph.lhs.kind == .pair) {
                    out[len] = .{ .lo = cur_lo, .hi = cur_hi, .block = pl.block, .other_is_rhs = true, .other = other };
                    len += 1;
                    cur_lo = pl.lhs.ref;
                    cur_hi = ph.lhs.ref;
                    continue;
                }
            }
            if (self.matchQuadInput(pl.lhs, ph.lhs)) |other| {
                if (pl.rhs.kind == .pair and ph.rhs.kind == .pair) {
                    out[len] = .{
                        .lo = cur_lo,
                        .hi = cur_hi,
                        .block = pl.block,
                        .other_is_rhs = false,
                        .other = other,
                    };
                    len += 1;
                    cur_lo = pl.rhs.ref;
                    cur_hi = ph.rhs.ref;
                    continue;
                }
            }
            if (bitCommutative(op)) {
                if (self.matchQuadInput(pl.rhs, ph.lhs)) |other| {
                    if (pl.lhs.kind == .pair and ph.rhs.kind == .pair) {
                        out[len] = .{
                            .lo = cur_lo,
                            .hi = cur_hi,
                            .block = pl.block,
                            .other_is_rhs = true,
                            .other = other,
                        };
                        len += 1;
                        cur_lo = pl.lhs.ref;
                        cur_hi = ph.rhs.ref;
                        continue;
                    }
                }
                if (self.matchQuadInput(pl.lhs, ph.rhs)) |other| {
                    if (pl.rhs.kind == .pair and ph.lhs.kind == .pair) {
                        out[len] = .{
                            .lo = cur_lo,
                            .hi = cur_hi,
                            .block = pl.block,
                            .other_is_rhs = false,
                            .other = other,
                        };
                        len += 1;
                        cur_lo = pl.rhs.ref;
                        cur_hi = ph.lhs.ref;
                        continue;
                    }
                }
            }
            return null;
        }
        return if (len > 0) len else null;
    }

    fn tryQuadLoopPhi(self: *Analyzer, phi_lo: u32, phi_hi: u32) !bool {
        if (phi_lo == phi_hi) return false;
        const pl = self.pairs.items[phi_lo];
        const ph = self.pairs.items[phi_hi];
        if (!pl.alive or !ph.alive or pl.kind != .phi or ph.kind != .phi) return false;
        if (self.qslot_of[phi_lo].pair != NONE or self.qslot_of[phi_hi].pair != NONE) return false;
        if (pl.block != ph.block) return false;
        const head = pl.block;
        const args_lo = self.f.phiArgsOf(pl.lo);
        if (args_lo.len > phi_linear_max or args_lo.len != self.f.phiArgsOf(ph.lo).len) return false;

        var chains_buf: [4][chain_max]QuadChainStep = undefined;
        var chain_lens: [4]usize = undefined;
        var num_back: usize = 0;
        for (args_lo, 0..) |inc, k| {
            if (!self.dom.dominates(head, inc.block)) continue;
            const in_lo = self.phiPairIncomingFor(phi_lo, inc.block, k) orelse return false;
            const in_hi = self.phiPairIncomingFor(phi_hi, inc.block, k) orelse return false;
            if (self.matchQuadInput(in_lo, in_hi) != null) continue;
            if (in_lo.kind != .pair or in_hi.kind != .pair) return false;
            if (num_back >= chains_buf.len) return false;
            const len = self.traceQuadBackedgeChain(
                phi_lo,
                phi_hi,
                in_lo.ref,
                in_hi.ref,
                &chains_buf[num_back],
            ) orelse return false;
            chain_lens[num_back] = len;
            num_back += 1;
        }
        if (num_back == 0) return false;

        var any_quad_input = false;
        for (0..num_back) |c_idx| {
            for (chains_buf[c_idx][0..chain_lens[c_idx]]) |step| {
                if (step.other.kind == .quad) any_quad_input = true;
            }
        }
        if (!any_quad_input) return false;

        const saved_len = self.quads.items.len;
        const phi_quad = try self.addQuad(.{
            .kind = .phi,
            .lo = phi_lo,
            .hi = phi_hi,
            .emit_at = NONE,
            .block = head,
        });
        var ok = true;
        commit_all: for (0..num_back) |c_idx| {
            var prev_quad = phi_quad;
            var k = chain_lens[c_idx];
            while (k > 0) {
                k -= 1;
                const step = chains_buf[c_idx][k];
                if (self.qslot_of[step.lo].pair != NONE) {
                    const sl = self.qslot_of[step.lo];
                    const sh = self.qslot_of[step.hi];
                    if (sl.pair == sh.pair and sl.lane == 0 and sh.lane == 1) {
                        prev_quad = sl.pair;
                        continue;
                    }
                    ok = false;
                    break :commit_all;
                }
                if (self.qslot_of[step.hi].pair != NONE) {
                    ok = false;
                    break :commit_all;
                }
                const chain_in: QuadInput = .{ .kind = .quad, .ref = prev_quad };
                const lhs_in = if (step.other_is_rhs) chain_in else step.other;
                const rhs_in = if (step.other_is_rhs) step.other else chain_in;
                const emit_at = self.computeQuadEmitPos(step.block, step.lo, step.hi, lhs_in, rhs_in) orelse {
                    ok = false;
                    break :commit_all;
                };
                prev_quad = try self.addQuad(.{
                    .kind = .v128,
                    .lo = step.lo,
                    .hi = step.hi,
                    .emit_at = emit_at,
                    .block = step.block,
                    .lhs = lhs_in,
                    .rhs = rhs_in,
                });
            }
        }
        if (!ok) {
            for (self.quads.items[saved_len..]) |q| {
                self.qslot_of[q.lo] = .{};
                self.qslot_of[q.hi] = .{};
            }
            self.quads.items.len = saved_len;
            return false;
        }
        return true;
    }

    fn discoverQuadLoopPhis(self: *Analyzer) !bool {
        var changed = false;
        const aux = self.f.insts.items(.aux);
        for (self.f.blocks.items) |blk| {
            var i = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                const pi = self.pair_emit_at[i];
                if (pi == NONE or self.qslot_of[pi].pair != NONE) continue;
                const p_i = self.pairs.items[pi];
                if (!p_i.alive or p_i.kind != .v128) continue;
                const op = ssa.VectorOp.decode(aux[p_i.lo]) orelse continue;
                if (!pairableV128(op, aux[p_i.lo], self.can_sra64) or !op.binary()) continue;
                const stop = @min(blk.inst_end, i + 1 + window_max * 2);
                var j = i + 1;
                while (j < stop) : (j += 1) {
                    const pj = self.pair_emit_at[j];
                    if (pj == NONE or self.qslot_of[pj].pair != NONE) continue;
                    const p_j = self.pairs.items[pj];
                    if (!p_j.alive or p_j.kind != .v128 or aux[p_j.lo] != aux[p_i.lo]) continue;
                    const cands = [_][4]Input{
                        .{ p_i.lhs, p_j.lhs, p_i.rhs, p_j.rhs },
                        .{ p_i.rhs, p_j.rhs, p_i.lhs, p_j.lhs },
                        .{ p_j.lhs, p_i.lhs, p_j.rhs, p_i.rhs },
                        .{ p_j.rhs, p_i.rhs, p_j.lhs, p_i.lhs },
                    };
                    var quadded = false;
                    for (cands) |c| {
                        if (c[0].kind != .pair or c[1].kind != .pair) continue;
                        const known = self.matchQuadInput(c[2], c[3]) orelse continue;
                        if (known.kind != .quad) continue;
                        if (try self.tryQuadLoopPhi(c[0].ref, c[1].ref)) {
                            changed = true;
                            quadded = true;
                            break;
                        }
                    }
                    if (quadded) break;
                }
            }
        }
        return changed;
    }

    fn pairQuadStores(self: *Analyzer) !void {
        const ops = self.f.insts.items(.op);
        const lhs = self.f.insts.items(.lhs);
        const aux = self.f.insts.items(.aux);
        for (self.f.blocks.items, 0..) |blk, b| {
            var i = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                const pi = self.pair_emit_at[i];
                if (pi == NONE or self.qslot_of[pi].pair != NONE) continue;
                const p_i = self.pairs.items[pi];
                if (!p_i.alive or p_i.kind != .store) continue;
                const stop = @min(blk.inst_end, i + 1 + window_max * 2);
                var j = i + 1;
                while (j < stop) : (j += 1) {
                    const pj = self.pair_emit_at[j];
                    if (pj != NONE and self.qslot_of[pj].pair == NONE) {
                        const p_j = self.pairs.items[pj];
                        if (p_j.alive and p_j.kind == .store and lhs[p_j.lo] == lhs[p_i.lo]) {
                            const lo_first = @as(u64, aux[p_i.lo]) + 32 == aux[p_j.lo];
                            const hi_first = @as(u64, aux[p_j.lo]) + 32 == aux[p_i.lo];
                            if (lo_first or hi_first) {
                                const lo_p = if (lo_first) pi else pj;
                                const hi_p = if (lo_first) pj else pi;
                                if (self.matchQuadInput(
                                    self.pairs.items[lo_p].lhs,
                                    self.pairs.items[hi_p].lhs,
                                )) |val_in| {
                                    if (val_in.kind == .quad or
                                        (val_in.kind == .bcast_v128 and isSplat128(self.f, val_in.ref)))
                                    {
                                        _ = try self.addQuad(.{
                                            .kind = .store,
                                            .lo = lo_p,
                                            .hi = hi_p,
                                            .emit_at = j,
                                            .block = @intCast(b),
                                            .lhs = val_in,
                                        });
                                        break;
                                    }
                                }
                            }
                        }
                        if (p_j.alive and p_j.kind == .store) break;
                    }
                    // Allow skipping the non-emit_at half of the adjacent partner store pair being merged.
                    if (ops[j] == .store128) {
                        const sl = self.slot_of[j];
                        if (sl.pair != NONE and self.qslot_of[sl.pair].pair == NONE) {
                            const cand = self.pairs.items[sl.pair];
                            if (cand.alive and cand.kind == .store and j != cand.emit_at and
                                lhs[cand.lo] == lhs[p_i.lo] and
                                (@as(u64, aux[p_i.lo]) + 32 == aux[cand.lo] or
                                    @as(u64, aux[cand.lo]) + 32 == aux[p_i.lo]))
                            {
                                continue;
                            }
                        }
                    }
                    if ((ops[j].isSideEffecting() and ops[j] != .nop) or
                        ops[j].readsMemory() or
                        ops[j].accessWidth() != 0 or
                        ops[j] == .udiv or ops[j] == .sdiv or ops[j] == .urem) break;
                }
            }
        }
    }

    fn pruneUnconsumedQuadLoads(self: *Analyzer) !void {
        const used = try self.a.alloc(bool, self.quads.items.len);
        @memset(used, false);
        for (self.quads.items) |q| {
            if (!q.alive) continue;
            if (q.lhs.kind == .quad) used[q.lhs.ref] = true;
            if (q.rhs.kind == .quad) used[q.rhs.ref] = true;
            if (q.kind == .phi) {
                const pl = self.pairs.items[q.lo];
                for (self.f.phiArgsOf(pl.lo), 0..) |inc, k| {
                    const in_lo = self.phiPairIncomingFor(q.lo, inc.block, k) orelse continue;
                    const in_hi = self.phiPairIncomingFor(q.hi, inc.block, k) orelse continue;
                    if (self.matchQuadInput(in_lo, in_hi)) |qm| {
                        if (qm.kind == .quad) used[qm.ref] = true;
                    }
                }
            }
        }
        for (self.mask_quads.items) |mq| used[mq.quad] = true;
        for (self.quads.items, used, 0..) |*q, u, idx| {
            if (q.kind == .load and !u) {
                q.alive = false;
                self.qslot_of[q.lo] = .{};
                self.qslot_of[q.hi] = .{};
                continue;
            }
            if (q.alive) assert(self.qslot_of[q.lo].pair == idx);
        }
    }

    fn runQuads(self: *Analyzer) !void {
        self.qslot_of = try self.a.alloc(Slot, self.pairs.items.len);
        @memset(self.qslot_of, .{});
        self.pair_emit_at = try self.a.alloc(u32, self.f.insts.len);
        @memset(self.pair_emit_at, NONE);
        for (self.pairs.items, 0..) |p, idx| {
            if (!p.alive or p.emit_at == NONE) continue;
            assert(self.pair_emit_at[p.emit_at] == NONE);
            self.pair_emit_at[p.emit_at] = @intCast(idx);
        }
        try self.seedQuadLoads();
        for (0..rounds_max) |_| {
            var changed = false;
            if (try self.propagateQuadV128()) changed = true;
            if (try self.propagateQuadJoinPhis()) changed = true;
            if (try self.discoverQuadLoopPhis()) changed = true;
            if (!changed) break;
        }
        try self.pairQuadStores();
        try self.discoverMaskQuads();
        try self.pruneUnconsumedQuadLoads();
    }
};

const Builder = struct {
    a: Allocator,
    scratch: Allocator,
    source: *const Function,
    out: Function,
    map: ArrayList(Id) = .empty,
    /// Per-block lazy 128-bit and 256-bit extraction caches.
    extracted: std.AutoHashMapUnmanaged(Id, Id) = .empty,
    extracted256: std.AutoHashMapUnmanaged(u32, Id) = .empty,
    /// Virtual IDs for 32-byte homes of each pair (`wide_home[p]`) and paired phi incoming (`wide_inc[p]`).
    wide_home: []Id,
    wide_inc: []Id,
    /// Virtual IDs for 64-byte homes of each quad (`quad_home[q]`) and quad phi incoming (`quad_inc[q]`).
    quad_home: []Id,
    quad_inc: []Id,
    /// Virtual ID for 32-byte broadcast home of a source value used as `(v, v)`, or `NONE`.
    bcast_home: []Id,
    /// Virtual ID for 64-byte broadcast home of a source v128 (`(v,v,v,v)`) or pair (`(p,p)`), or `NONE`.
    bcast512_v128: []Id,
    bcast512_pair: []Id,
    slot_of: []const Slot,
    pairs: []const Pair,
    qslot_of: []const Slot,
    quads: []const Quad,

    const slot16: ssa.Inst = .{ .op = .stack_alloc, .ty = .ptr, .lhs = 16, .rhs = 16 };
    const slot32: ssa.Inst = .{ .op = .stack_alloc, .ty = .ptr, .lhs = 32, .rhs = 16 };
    const slot64: ssa.Inst = .{ .op = .stack_alloc, .ty = .ptr, .lhs = 64, .rhs = 16 };

    fn emit(b: *Builder, x: ssa.Inst) !void {
        if (b.out.insts.len >= NONE) return error.UnsupportedOp;
        try b.out.insts.append(b.a, x);
    }

    fn reserve(b: *Builder) !Id {
        if (b.map.items.len >= NONE) return error.UnsupportedOp;
        try b.map.append(b.a, NONE);
        return @intCast(b.map.items.len - 1);
    }

    fn bind(b: *Builder, virt: Id, x: ssa.Inst) !void {
        if (b.out.insts.len >= NONE) return error.UnsupportedOp;
        b.map.items[virt] = @intCast(b.out.insts.len);
        try b.emit(x);
    }

    fn fresh(b: *Builder, x: ssa.Inst) !Id {
        if (b.map.items.len >= NONE or b.out.insts.len >= NONE) return error.UnsupportedOp;
        try b.map.append(b.a, @intCast(b.out.insts.len));
        try b.emit(x);
        return @intCast(b.map.items.len - 1);
    }

    fn vector(b: *Builder, op: ssa.VectorOp, ty: ssa.IrType, args: []const Id) !void {
        return b.encoded(op.encode(), ty, args);
    }

    fn vectorWide(b: *Builder, op: ssa.VectorOp, ty: ssa.IrType, args: []const Id) !void {
        return b.encoded(op.encodeWide(), ty, args);
    }

    fn vectorWide512(b: *Builder, op: ssa.VectorOp, ty: ssa.IrType, args: []const Id) !void {
        return b.encoded(op.encodeWide512(), ty, args);
    }

    fn freshVectorWide(b: *Builder, op: ssa.VectorOp, ty: ssa.IrType, args: []const Id) !Id {
        if (b.map.items.len >= NONE or b.out.insts.len >= NONE) return error.UnsupportedOp;
        try b.map.append(b.a, @intCast(b.out.insts.len));
        try b.vectorWide(op, ty, args);
        return @intCast(b.map.items.len - 1);
    }

    fn isLiveQuadPair(b: *const Builder, p_idx: u32) bool {
        if (b.qslot_of.len == 0) return false;
        const qs = b.qslot_of[p_idx];
        return qs.pair != NONE and b.quads[qs.pair].alive;
    }

    fn encoded(b: *Builder, aux: u32, ty: ssa.IrType, args: []const Id) !void {
        if (b.out.call_args.items.len + args.len >= NONE) return error.UnsupportedOp;
        const start: u32 = @intCast(b.out.call_args.items.len);
        try b.out.call_args.appendSlice(b.a, args);
        try b.emit(.{ .op = .vector, .ty = ty, .lhs = start, .rhs = @intCast(args.len), .aux = aux });
    }

    fn address(b: *Builder, base: Id, offset: u32) !Id {
        if (offset == 0) return base;
        const by = try b.fresh(ssa.Inst.makeConst(.u64, offset));
        return b.fresh(.{ .op = .add, .ty = .ptr, .lhs = base, .rhs = by });
    }

    /// Resolves a source 128-bit vector value `v` to a 16-byte home virtual ID, lazily extracting it from its
    /// 256-bit pair (and 512-bit quad if widened) home in the current block.
    fn resolve128(b: *Builder, v: Id) !Id {
        const sl = b.slot_of[v];
        if (sl.pair == NONE or !b.pairs[sl.pair].alive) return v;
        if (b.extracted.get(v)) |cached| return cached;
        const h32 = try b.resolvePair256(sl.pair);
        const h16 = try b.fresh(slot16);
        try b.vector(if (sl.lane == 0) .vlo128 else .vhi128, .void, &.{ h32, h16 });
        try b.extracted.put(b.scratch, v, h16);
        return h16;
    }

    /// Resolves a live pair `p_idx` to a 32-byte home virtual ID, lazily extracting it from its 512-bit quad
    /// in the current block if `p_idx` was widened into a quad.
    fn resolvePair256(b: *Builder, p_idx: u32) !Id {
        if (!b.isLiveQuadPair(p_idx)) return b.wide_home[p_idx];
        if (b.extracted256.get(p_idx)) |cached| return cached;
        const qs = b.qslot_of[p_idx];
        const h32 = try b.fresh(slot32);
        try b.vector(if (qs.lane == 0) .vlo256 else .vhi256, .void, &.{ b.quad_home[qs.pair], h32 });
        try b.extracted256.put(b.scratch, p_idx, h32);
        return h32;
    }

    /// Resolves a paired `Input` (`.pair` or `.broadcast`) to its 32-byte home virtual ID.
    fn resolve256(b: *Builder, in: Input) !Id {
        return switch (in.kind) {
            .pair => b.resolvePair256(in.ref),
            .broadcast => b.bcast_home[in.ref],
            .none => unreachable,
        };
    }

    /// Resolves a `QuadInput` to its 64-byte home virtual ID.
    fn resolve512(b: *Builder, in: QuadInput) Id {
        return switch (in.kind) {
            .quad => b.quad_home[in.ref],
            .bcast_v128 => b.bcast512_v128[in.ref],
            .bcast_pair => b.bcast512_pair[in.ref],
            .none => unreachable,
        };
    }

    fn emitBroadcast(b: *Builder, v: Id) !void {
        const bh = b.bcast_home[v];
        if (bh != NONE) {
            try b.bind(bh, slot32);
            const x = b.source.insts.get(v);
            if (isSplat128(b.source, v)) {
                const op = ssa.VectorOp.decode(x.aux).?;
                try b.vectorWide(op, .void, &.{ x.lhs, bh });
            } else {
                const h16 = try b.resolve128(v);
                try b.vector(.vpair256, .void, &.{ h16, h16, bh });
            }
        }
        const bh64 = b.bcast512_v128[v];
        if (bh64 != NONE) {
            try b.bind(bh64, slot64);
            const x = b.source.insts.get(v);
            if (isSplat128(b.source, v)) {
                const op = ssa.VectorOp.decode(x.aux).?;
                try b.vectorWide512(op, .void, &.{ x.lhs, bh64 });
            } else {
                assert(bh != NONE);
                try b.vector(.vpair512, .void, &.{ bh, bh, bh64 });
            }
        }
    }

    fn emitBroadcastPair(b: *Builder, p_idx: u32) !void {
        const bh64 = b.bcast512_pair[p_idx];
        if (bh64 == NONE) return;
        try b.bind(bh64, slot64);
        const h32 = try b.resolvePair256(p_idx);
        try b.vector(.vpair512, .void, &.{ h32, h32, bh64 });
    }
};

fn countVectorUses(a: Allocator, an: *const Analyzer) ![]u32 {
    const f = an.f;
    const slot_of = an.slot_of;
    const pairs = an.pairs.items;
    const uses = try a.alloc(u32, f.insts.len);
    @memset(uses, 0);
    for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.rhs), 0..) |op, l, r, i| {
        const sl = slot_of[i];
        if (sl.pair != NONE and pairs[sl.pair].alive) continue;
        if (an.skip_scalar[i] or an.mask_pair_of[i] != NONE or an.mask_quad_of[i] != NONE) continue;
        switch (op) {
            .v128 => {
                uses[l] += 1;
                if (ssa.VectorOp.decode(f.insts.items(.aux)[i])) |vop| {
                    if (vop.binary() or vop.hasConstArg()) uses[r] += 1;
                }
            },
            .vfma => {
                uses[l] += 1;
                uses[r] += 1;
                uses[f.insts.items(.aux)[i]] += 1;
            },
            .encoded => for (f.callArgsOf(@intCast(i))) |v| {
                uses[v] += 1;
            },
            .store128 => uses[r] += 1,
            .copy => uses[l] += 1,
            .phi => for (f.phiArgsOf(@intCast(i))) |inc| {
                uses[inc.value] += 1;
            },
            else => {},
        }
    }
    // Paired phis whose incoming edges fall back to `vpair256`, `widen_f32` pairs, and encoded256 pairs with
    // unpacked inputs still read their 128-bit homes.
    for (pairs) |p| {
        if (!p.alive) continue;
        if (p.kind == .widen_f32) {
            uses[f.insts.items(.lhs)[p.lo]] += 1;
            continue;
        }
        if (p.kind == .encoded256) {
            const args = f.callArgsOf(p.lo);
            if (p.lhs.kind == .none) {
                uses[args[0]] += 1;
                uses[args[1]] += 1;
            }
            if (p.rhs.kind == .none) {
                uses[args[2]] += 1;
                uses[args[3]] += 1;
            }
            continue;
        }
        if (p.kind != .phi) continue;
        for (f.phiArgsOf(p.lo), 0..) |inc_lo, k| {
            const v_hi = an.phiIncomingForHint(p.hi, inc_lo.block, k) orelse continue;
            if (an.matchInput(inc_lo.value, v_hi) == null) {
                uses[inc_lo.value] += 1;
                uses[v_hi] += 1;
            }
        }
    }
    return uses;
}

fn reserveQuadInput(b: *Builder, in: QuadInput) !void {
    switch (in.kind) {
        .bcast_v128 => {
            if (b.bcast512_v128[in.ref] == NONE) b.bcast512_v128[in.ref] = try b.reserve();
            if (!isSplat128(b.source, in.ref) and b.bcast_home[in.ref] == NONE) {
                b.bcast_home[in.ref] = try b.reserve();
            }
        },
        .bcast_pair => {
            if (b.bcast512_pair[in.ref] == NONE) b.bcast512_pair[in.ref] = try b.reserve();
        },
        .quad, .none => {},
    }
}

fn foldQuadPicks(
    s: Allocator,
    an: *const Analyzer,
    b: *const Builder,
    unpaired_uses: []const u32,
    quad_picks: []?QuadPick,
    skip_quad: []bool,
) !void {
    const quads = an.quads.items;
    const pairs = an.pairs.items;
    const aux = an.f.insts.items(.aux);
    if (quads.len == 0 or !@import("../../ir/opt.zig").passes.runs(.picks)) return;

    const q_uses = try s.alloc(u32, quads.len);
    @memset(q_uses, 0);
    for (quads) |q| {
        if (!q.alive) continue;
        if (q.lhs.kind == .quad) q_uses[q.lhs.ref] += 1;
        if (q.rhs.kind == .quad) q_uses[q.rhs.ref] += 1;
        if (q.kind == .phi) {
            const pl = pairs[q.lo];
            for (an.f.phiArgsOf(pl.lo), 0..) |inc, k| {
                const in_lo = an.phiPairIncomingFor(q.lo, inc.block, k);
                const in_hi = an.phiPairIncomingFor(q.hi, inc.block, k);
                if (in_lo != null and in_hi != null) {
                    if (an.matchQuadInput(in_lo.?, in_hi.?)) |qm| {
                        if (qm.kind == .quad) q_uses[qm.ref] += 1;
                        continue;
                    }
                }
                // Fallback phi edge builds a 512-bit value via `vpair512` from separately resolved
                // lo/hi halves; keep any live quad supplying either half or its lanes intact.
                for ([2]u32{ q.lo, q.hi }) |p_idx| {
                    const p = pairs[p_idx];
                    const v0 = an.phiIncomingForHint(p.lo, inc.block, k) orelse continue;
                    const v1 = an.phiIncomingForHint(p.hi, inc.block, k) orelse continue;
                    if (an.matchInput(v0, v1)) |pm| {
                        if (pm.kind == .pair and an.isLiveQuadPair(pm.ref)) {
                            q_uses[an.qslot_of[pm.ref].pair] += 2;
                        }
                    } else {
                        for ([2]Id{ v0, v1 }) |v| {
                            const sl = an.slot_of[v];
                            if (sl.pair != NONE and an.isLiveQuadPair(sl.pair)) {
                                q_uses[an.qslot_of[sl.pair].pair] += 2;
                            }
                        }
                    }
                }
            }
        }
    }
    // Any non-quad pair or unpaired consumer reading a quad's lanes prevents eliding it.
    for (pairs, 0..) |p, idx| {
        if (!p.alive or an.isLiveQuadPair(@intCast(idx))) continue;
        if (p.lhs.kind == .pair and an.isLiveQuadPair(p.lhs.ref)) q_uses[an.qslot_of[p.lhs.ref].pair] += 2;
        if (p.rhs.kind == .pair and an.isLiveQuadPair(p.rhs.ref)) q_uses[an.qslot_of[p.rhs.ref].pair] += 2;
        if (p.acc.kind == .pair and an.isLiveQuadPair(p.acc.ref)) q_uses[an.qslot_of[p.acc.ref].pair] += 2;
        if (p.kind == .phi) {
            for (an.f.phiArgsOf(p.lo), 0..) |inc, k| {
                const v_hi = an.phiIncomingForHint(p.hi, inc.block, k) orelse continue;
                if (an.matchInput(inc.value, v_hi)) |m| {
                    if (m.kind == .pair and an.isLiveQuadPair(m.ref)) q_uses[an.qslot_of[m.ref].pair] += 2;
                } else {
                    for ([2]Id{ inc.value, v_hi }) |v| {
                        const sl = an.slot_of[v];
                        if (sl.pair != NONE and an.isLiveQuadPair(sl.pair)) {
                            q_uses[an.qslot_of[sl.pair].pair] += 2;
                        }
                    }
                }
            }
        }
    }
    for (an.mask_pairs.items) |mp| {
        if (mp.alive and an.isLiveQuadPair(mp.pair)) q_uses[an.qslot_of[mp.pair].pair] += 2;
    }
    for (an.mask_quads.items) |mq| {
        q_uses[mq.quad] += 2;
    }
    for (quads, 0..) |q, qi| {
        if (!q.alive) continue;
        const pl = pairs[q.lo];
        const ph = pairs[q.hi];
        if (b.bcast512_pair[q.lo] != NONE or b.bcast512_pair[q.hi] != NONE) q_uses[qi] += 2;
        for ([4]Id{ pl.lo, pl.hi, ph.lo, ph.hi }) |v| {
            if (unpaired_uses[v] != 0 or b.bcast_home[v] != NONE or b.bcast512_v128[v] != NONE) q_uses[qi] += 2;
        }
    }

    const eqInput = struct {
        fn eq(x: QuadInput, y: QuadInput) bool {
            return x.kind == y.kind and x.ref == y.ref;
        }
    }.eq;
    const isQuadOp = struct {
        fn ok(qs: []const Quad, ps: []const Pair, auxs: []const u32, qi: u32, want: ssa.VectorOp) bool {
            const q = qs[qi];
            return q.alive and q.kind == .v128 and auxs[ps[q.lo].lo] == want.encode();
        }
    }.ok;

    var back = quads.len;
    while (back > 0) {
        back -= 1;
        const q_id: u32 = @intCast(back);
        if (skip_quad[q_id] or !isQuadOp(quads, pairs, aux, q_id, .vxor128)) continue;
        const outer = quads[q_id];
        const outer_pair = [2]QuadInput{ outer.lhs, outer.rhs };
        const matched: ?QuadPick = blk: for ([2][2]QuadInput{ outer_pair, .{ outer_pair[1], outer_pair[0] } }) |o| {
            if (o[1].kind != .quad) continue;
            const kept_id = o[1].ref;
            if (skip_quad[kept_id] or q_uses[kept_id] != 1 or !isQuadOp(quads, pairs, aux, kept_id, .vand128)) continue;
            const kept = quads[kept_id];
            if (kept.block != outer.block or kept.emit_at >= outer.emit_at) continue;
            const kept_pair = [2]QuadInput{ kept.lhs, kept.rhs };
            for ([2][2]QuadInput{ kept_pair, .{ kept_pair[1], kept_pair[0] } }) |k| {
                if (k[1].kind != .quad) continue;
                const diff_id = k[1].ref;
                if (skip_quad[diff_id] or q_uses[diff_id] != 1 or !isQuadOp(quads, pairs, aux, diff_id, .vxor128)) {
                    continue;
                }
                const diff = quads[diff_id];
                if (diff.block != outer.block or diff.emit_at >= kept.emit_at) continue;
                if (eqInput(diff.lhs, o[0])) {
                    break :blk .{ .mask = k[0], .yes = diff.rhs, .no = o[0], .inner = .{ kept_id, diff_id } };
                }
                if (eqInput(diff.rhs, o[0])) {
                    break :blk .{ .mask = k[0], .yes = diff.lhs, .no = o[0], .inner = .{ kept_id, diff_id } };
                }
            }
        } else null;
        if (matched) |pk| {
            if (quad_picks[pk.inner[0]] != null or quad_picks[pk.inner[1]] != null) continue;
            if ((pk.mask.kind == .quad and skip_quad[pk.mask.ref]) or
                (pk.yes.kind == .quad and skip_quad[pk.yes.ref]) or
                (pk.no.kind == .quad and skip_quad[pk.no.ref])) continue;
            quad_picks[q_id] = pk;
            skip_quad[pk.inner[0]] = true;
            skip_quad[pk.inner[1]] = true;
        }
    }
}

fn togetherScalar(f: *const Function, incoming: []const Id, before: []const Id, home: Id, p: Id) bool {
    var shared = false;
    for (before) |q| {
        if (incoming[q] != home) continue;
        for (f.phiArgsOf(q)) |x| {
            for (f.phiArgsOf(p)) |y| {
                if (x.block != y.block) continue;
                if (x.value != y.value) return false;
                shared = true;
            }
        }
    }
    return shared;
}

fn togetherPaired(an: *const Analyzer, wide_inc: []const Id, before: []const u32, home: Id, p_idx: u32) bool {
    const p = an.pairs.items[p_idx];
    var shared = false;
    for (before) |q_idx| {
        if (wide_inc[q_idx] != home) continue;
        const q = an.pairs.items[q_idx];
        for (an.f.phiArgsOf(q.lo), 0..) |x_lo, k| {
            const y_lo = an.phiIncomingFor(p.lo, x_lo.block) orelse continue;
            const y_hi = an.phiIncomingFor(p.hi, x_lo.block) orelse return false;
            const x_hi = an.phiIncomingForHint(q.hi, x_lo.block, k) orelse return false;
            if (an.peelCopy(x_lo.value) != an.peelCopy(y_lo) or
                an.peelCopy(x_hi) != an.peelCopy(y_hi)) return false;
            shared = true;
        }
    }
    return shared;
}

fn togetherQuad(an: *const Analyzer, quad_inc: []const Id, before: []const u32, home: Id, q_idx: u32) bool {
    const q = an.quads.items[q_idx];
    const q_lo = an.pairs.items[q.lo];
    const q_hi = an.pairs.items[q.hi];
    var shared = false;
    for (before) |r_idx| {
        if (quad_inc[r_idx] != home) continue;
        const r = an.quads.items[r_idx];
        const r_lo = an.pairs.items[r.lo];
        const r_hi = an.pairs.items[r.hi];
        for (an.f.phiArgsOf(r_lo.lo), 0..) |x0, k| {
            const y0 = an.phiIncomingFor(q_lo.lo, x0.block) orelse continue;
            const y1 = an.phiIncomingFor(q_lo.hi, x0.block) orelse return false;
            const y2 = an.phiIncomingFor(q_hi.lo, x0.block) orelse return false;
            const y3 = an.phiIncomingFor(q_hi.hi, x0.block) orelse return false;
            const x1 = an.phiIncomingForHint(r_lo.hi, x0.block, k) orelse return false;
            const x2 = an.phiIncomingForHint(r_hi.lo, x0.block, k) orelse return false;
            const x3 = an.phiIncomingForHint(r_hi.hi, x0.block, k) orelse return false;
            if (an.peelCopy(x0.value) != an.peelCopy(y0) or
                an.peelCopy(x1) != an.peelCopy(y1) or
                an.peelCopy(x2) != an.peelCopy(y2) or
                an.peelCopy(x3) != an.peelCopy(y3)) return false;
            shared = true;
        }
    }
    return shared;
}

fn edgeAlreadyWrote(out: *const Function, first: usize, dst: Id) bool {
    for (out.insts.items(.op)[first..], out.insts.items(.lhs)[first..], out.insts.items(.rhs)[first..]) |op, l, r| {
        if (op == .vector and r != 0 and out.call_args.items[l + r - 1] == dst) return true;
    }
    return false;
}

fn resolvePairIncoming256(b: *Builder, an: *const Analyzer, pair: Pair, pred: u32) !Id {
    const v_lo = an.phiIncomingFor(pair.lo, pred).?;
    const v_hi = an.phiIncomingFor(pair.hi, pred).?;
    if (an.matchInput(v_lo, v_hi)) |m| return b.resolve256(m);
    const h32 = try b.fresh(Builder.slot32);
    const h_lo = try b.resolve128(v_lo);
    const h_hi = try b.resolve128(v_hi);
    try b.vector(.vpair256, .void, &.{ h_lo, h_hi, h32 });
    return h32;
}

/// Lowers `source` with 256-bit AVX2 YMM pairing (and 512-bit AVX-512 ZMM quad-pairing when AVX-512F/BW/DQ/VL
/// are available) when profitable. Returns `null` when no pairs are formed so the caller falls back to 128-bit.
pub fn lower(a: Allocator, source: *const Function, cpu: CpuFeatures) !?Function {
    if (!cpu.avx or !cpu.avx2) return null;
    const widen_512 = cpu.avx512f and cpu.avx512bw and cpu.avx512dq and cpu.avx512vl;
    const ops = source.insts.items(.op);
    const tys = source.insts.items(.ty);
    var count: u64 = 0;
    for (tys, ops) |t, op| count += @intFromBool(t.isVector() or op == .store128 or op == .v128);
    if (count < 2) return null;
    ssa.validateFunc(a, source, null) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.UnsupportedOp,
    };
    const phi_edges: u64 = source.phi_incomings.items.len;
    const est_insts = @as(u64, source.insts.len) + 12 * count + 6 * phi_edges;
    const est_args = @as(u64, source.call_args.items.len) + 8 * count + 6 * phi_edges;
    if (est_insts >= NONE or est_args >= NONE) return null;

    var scratch_arena = heap.ArenaAllocator.init(a);
    defer scratch_arena.deinit();
    const s = scratch_arena.allocator();

    var an = try Analyzer.init(s, source, cpu.avx512f and cpu.avx512vl, cpu.fma);
    const live_pairs = try an.run(widen_512);
    if (live_pairs == 0) return null;

    const pairs = an.pairs.items;
    const slot_of = an.slot_of;
    const quads = an.quads.items;
    const qslot_of = an.qslot_of;
    const unpaired_uses = try countVectorUses(s, &an);

    // Map each `emit_at` instruction index in `source` to its live pair/quad index (unique by construction).
    const emit_pair = try s.alloc(u32, source.insts.len);
    @memset(emit_pair, NONE);
    for (pairs, 0..) |p, idx| {
        if (!p.alive or p.emit_at == NONE or an.isLiveQuadPair(@intCast(idx))) continue;
        assert(emit_pair[p.emit_at] == NONE);
        emit_pair[p.emit_at] = @intCast(idx);
    }
    const emit_quad = try s.alloc(u32, source.insts.len);
    @memset(emit_quad, NONE);
    for (quads, 0..) |q, idx| {
        if (!q.alive or q.emit_at == NONE) continue;
        assert(emit_quad[q.emit_at] == NONE);
        assert(emit_pair[q.emit_at] == NONE);
        emit_quad[q.emit_at] = @intCast(idx);
    }

    // Reserve virtual IDs for all 32/64-byte homes, phi incomings, and broadcast homes.
    var b: Builder = .{
        .a = a,
        .scratch = s,
        .source = source,
        .out = source.emptyBody(),
        .wide_home = try s.alloc(Id, pairs.len),
        .wide_inc = try s.alloc(Id, pairs.len),
        .quad_home = try s.alloc(Id, quads.len),
        .quad_inc = try s.alloc(Id, quads.len),
        .bcast_home = try s.alloc(Id, source.insts.len),
        .bcast512_v128 = try s.alloc(Id, source.insts.len),
        .bcast512_pair = try s.alloc(Id, pairs.len),
        .slot_of = slot_of,
        .pairs = pairs,
        .qslot_of = qslot_of,
        .quads = quads,
    };
    errdefer b.out.deinit(a);
    defer b.map.deinit(a);
    const out = &b.out;
    try out.blocks.appendSlice(a, source.blocks.items);
    try out.block_preds.appendSlice(a, source.block_preds.items);
    try out.phi_incomings.appendSlice(a, source.phi_incomings.items);
    try b.map.resize(a, source.insts.len);
    @memset(b.map.items, NONE);
    @memset(b.wide_home, NONE);
    @memset(b.wide_inc, NONE);
    @memset(b.quad_home, NONE);
    @memset(b.quad_inc, NONE);
    @memset(b.bcast_home, NONE);
    @memset(b.bcast512_v128, NONE);
    @memset(b.bcast512_pair, NONE);
    try out.insts.ensureTotalCapacity(a, source.insts.len + @as(usize, @intCast(6 * count)));

    for (pairs, 0..) |p, idx| {
        if (!p.alive or an.isLiveQuadPair(@intCast(idx))) continue;
        if (p.kind != .store) b.wide_home[idx] = try b.reserve();
        if (p.lhs.kind == .broadcast and b.bcast_home[p.lhs.ref] == NONE) {
            b.bcast_home[p.lhs.ref] = try b.reserve();
        }
        if (p.rhs.kind == .broadcast and b.bcast_home[p.rhs.ref] == NONE) {
            b.bcast_home[p.rhs.ref] = try b.reserve();
        }
        if (p.acc.kind == .broadcast and b.bcast_home[p.acc.ref] == NONE) {
            b.bcast_home[p.acc.ref] = try b.reserve();
        }
        if (p.kind == .phi) {
            for (source.phiArgsOf(p.lo), 0..) |inc_lo, k| {
                const v_hi = an.phiIncomingForHint(p.hi, inc_lo.block, k) orelse continue;
                if (an.matchInput(inc_lo.value, v_hi)) |m| {
                    if (m.kind == .broadcast and b.bcast_home[m.ref] == NONE) {
                        b.bcast_home[m.ref] = try b.reserve();
                    }
                }
            }
        }
    }
    for (quads, 0..) |q, idx| {
        if (!q.alive) continue;
        if (q.kind != .store) b.quad_home[idx] = try b.reserve();
        try reserveQuadInput(&b, q.lhs);
        try reserveQuadInput(&b, q.rhs);
        if (q.kind == .phi) {
            const pl = pairs[q.lo];
            for (source.phiArgsOf(pl.lo), 0..) |inc, k| {
                const in_lo = an.phiPairIncomingFor(q.lo, inc.block, k);
                const in_hi = an.phiPairIncomingFor(q.hi, inc.block, k);
                if (in_lo != null and in_hi != null) {
                    if (an.matchQuadInput(in_lo.?, in_hi.?)) |qm| {
                        try reserveQuadInput(&b, qm);
                        continue;
                    }
                }
                // Fallback `vpair512` may read 256-bit broadcasts from either half pair.
                if (in_lo) |il| {
                    if (il.kind == .broadcast and b.bcast_home[il.ref] == NONE) {
                        b.bcast_home[il.ref] = try b.reserve();
                    }
                }
                if (in_hi) |ih| {
                    if (ih.kind == .broadcast and b.bcast_home[ih.ref] == NONE) {
                        b.bcast_home[ih.ref] = try b.reserve();
                    }
                }
            }
        }
    }

    // Fold 512-bit `no ^ (mask & (yes ^ no))` trees into single-instruction `vpternlogq` (`vpick128`).
    const quad_picks = try s.alloc(?QuadPick, quads.len);
    @memset(quad_picks, null);
    const skip_quad = try s.alloc(bool, quads.len);
    @memset(skip_quad, false);
    try foldQuadPicks(s, &an, &b, unpaired_uses, quad_picks, skip_quad);

    // Preserve `vpick128` folding for unpaired `no ^ (mask & (yes ^ no))` trees, matching `vector_homes.lower`.
    const picks = try s.alloc(?vector_homes.Pick, source.insts.len);
    @memset(picks, null);
    const skip_pick = try s.alloc(bool, source.insts.len);
    @memset(skip_pick, false);
    var back = if (@import("../../ir/opt.zig").passes.runs(.picks)) source.insts.len else 0;
    while (back > 0) {
        back -= 1;
        if (skip_pick[back] or ops[back] != .v128) continue;
        const sl = slot_of[back];
        if (sl.pair != NONE and pairs[sl.pair].alive) continue;
        const pick = vector_homes.Pick.of(source, unpaired_uses, @intCast(back)) orelse continue;
        const in0_live = slot_of[pick.inner[0]].pair != NONE and pairs[slot_of[pick.inner[0]].pair].alive;
        const in1_live = slot_of[pick.inner[1]].pair != NONE and pairs[slot_of[pick.inner[1]].pair].alive;
        if (in0_live or in1_live) continue;
        if (b.bcast_home[pick.inner[0]] != NONE or b.bcast_home[pick.inner[1]] != NONE) continue;
        if (b.bcast512_v128[pick.inner[0]] != NONE or b.bcast512_v128[pick.inner[1]] != NONE) continue;
        picks[back] = pick;
        skip_pick[pick.inner[0]] = true;
        skip_pick[pick.inner[1]] = true;
    }

    // Collect unpaired vector phis, non-quad paired phis, and quad phis.
    const incoming16 = try s.alloc(Id, source.insts.len);
    @memset(incoming16, NONE);
    var unpaired_phis: ArrayList(Id) = .empty;
    for (ops, tys, 0..) |op, t, p| {
        if (op == .phi and t.isVector()) {
            const sl = slot_of[p];
            if (sl.pair == NONE or !pairs[sl.pair].alive) {
                try unpaired_phis.append(s, @intCast(p));
            }
        }
    }
    var paired_phis: ArrayList(u32) = .empty;
    for (pairs, 0..) |p, idx| {
        if (p.alive and p.kind == .phi and !an.isLiveQuadPair(@intCast(idx))) {
            try paired_phis.append(s, @intCast(idx));
        }
    }
    var quad_phis: ArrayList(u32) = .empty;
    for (quads, 0..) |q, idx| {
        if (q.alive and q.kind == .phi) try quad_phis.append(s, @intCast(idx));
    }
    const has_phis = unpaired_phis.items.len != 0 or paired_phis.items.len != 0 or quad_phis.items.len != 0;

    // Preserve peek128 stack object room via `vector_homes.peeked`.
    var room: std.AutoHashMapUnmanaged(Id, u32) = .empty;
    for (ops, 0..) |op, k| {
        if (op == .peek128) {
            if (vector_homes.peeked(source, k)) |p| {
                const known = try room.getOrPutValue(s, p.object, source.insts.items(.lhs)[p.object]);
                known.value_ptr.* = @max(known.value_ptr.*, p.bytes);
            }
        }
    }

    for (source.blocks.items, out.blocks.items, 0..) |block, *to, n| {
        b.extracted.clearRetainingCapacity();
        b.extracted256.clearRetainingCapacity();
        to.inst_start = @intCast(out.insts.len);
        var moves: u32 = block.inst_end - 1;
        const last = ops[moves];
        if (last == .unwind or
            (last == .branch and moves - 1 == source.insts.items(.lhs)[moves] and ops[moves - 1].isCompare()))
        {
            moves -= 1;
        }
        const body = for (block.inst_start + 1..block.inst_end) |k| {
            if (ops[k] != (if (n == 0) ssa.Op.param else ssa.Op.phi)) break k;
        } else unreachable;

        for (block.inst_start..block.inst_end) |at| {
            const id: Id = @intCast(at);
            var x = source.insts.get(at);

            if (has_phis and at == body) {
                if (n == 0) {
                    for (unpaired_phis.items, 0..) |p, k| {
                        try b.bind(p, Builder.slot16);
                        const before = unpaired_phis.items[0..if (k < 256) k else 0];
                        incoming16[p] = for (before[before.len -| 16..]) |q| {
                            if (togetherScalar(source, incoming16, before, incoming16[q], p)) break incoming16[q];
                        } else try b.fresh(Builder.slot16);
                    }
                    for (paired_phis.items, 0..) |p_idx, k| {
                        try b.bind(b.wide_home[p_idx], Builder.slot32);
                        const before = paired_phis.items[0..if (k < 256) k else 0];
                        b.wide_inc[p_idx] = for (before[before.len -| 16..]) |q_idx| {
                            if (togetherPaired(&an, b.wide_inc, before, b.wide_inc[q_idx], p_idx)) {
                                break b.wide_inc[q_idx];
                            }
                        } else try b.fresh(Builder.slot32);
                    }
                    for (quad_phis.items, 0..) |q_idx, k| {
                        try b.bind(b.quad_home[q_idx], Builder.slot64);
                        const before = quad_phis.items[0..if (k < 256) k else 0];
                        b.quad_inc[q_idx] = for (before[before.len -| 16..]) |r_idx| {
                            if (togetherQuad(&an, b.quad_inc, before, b.quad_inc[r_idx], q_idx)) {
                                break b.quad_inc[r_idx];
                            }
                        } else try b.fresh(Builder.slot64);
                    }
                }
                for (block.inst_start + 1..body) |p| {
                    if (ops[p] != .phi or !tys[p].isVector()) continue;
                    const sl = slot_of[p];
                    if (sl.pair != NONE and pairs[sl.pair].alive) {
                        if (b.isLiveQuadPair(sl.pair)) {
                            const qs = qslot_of[sl.pair];
                            if (sl.lane == 0 and qs.lane == 0) {
                                const quad = quads[qs.pair];
                                try b.vectorWide512(.vload128, .void, &.{ b.quad_inc[qs.pair], b.quad_home[qs.pair] });
                                try b.emitBroadcastPair(quad.lo);
                                try b.emitBroadcastPair(quad.hi);
                                try b.emitBroadcast(pairs[quad.lo].lo);
                                try b.emitBroadcast(pairs[quad.lo].hi);
                                try b.emitBroadcast(pairs[quad.hi].lo);
                                try b.emitBroadcast(pairs[quad.hi].hi);
                            }
                        } else if (sl.lane == 0) {
                            try b.vectorWide(.vload128, .void, &.{ b.wide_inc[sl.pair], b.wide_home[sl.pair] });
                            try b.emitBroadcastPair(sl.pair);
                            try b.emitBroadcast(pairs[sl.pair].lo);
                            try b.emitBroadcast(pairs[sl.pair].hi);
                        }
                    } else {
                        try b.vector(.vload128, .void, &.{ incoming16[p], @intCast(p) });
                        try b.emitBroadcast(@intCast(p));
                    }
                }
                try readExitWide(&b, @intCast(n), &an, incoming16);
            }

            if (has_phis and at == moves) {
                const targets: [2]u32 = switch (last) {
                    .jump, .unwind => .{ source.insts.items(.aux)[block.inst_end - 1], NONE },
                    .branch => .{
                        source.insts.items(.rhs)[block.inst_end - 1],
                        source.insts.items(.aux)[block.inst_end - 1],
                    },
                    else => .{ NONE, NONE },
                };
                const first = out.insts.len;
                for (targets, 0..) |target, k| {
                    if (target == NONE or (k == 1 and target == targets[0])) continue;
                    var p = source.blocks.items[target].inst_start + 1;
                    while (ops[p] == .phi) : (p += 1) {
                        if (!tys[p].isVector()) continue;
                        const sl = slot_of[p];
                        if (sl.pair != NONE and pairs[sl.pair].alive) {
                            if (b.isLiveQuadPair(sl.pair)) {
                                const qs = qslot_of[sl.pair];
                                if (sl.lane != 0 or qs.lane != 0) continue;
                                if (edgeAlreadyWrote(out, first, b.quad_inc[qs.pair])) continue;
                                const quad = quads[qs.pair];
                                const in_lo = an.phiPairIncomingFor(quad.lo, @intCast(n), 0);
                                const in_hi = an.phiPairIncomingFor(quad.hi, @intCast(n), 0);
                                if (in_lo != null and in_hi != null) {
                                    if (an.matchQuadInput(in_lo.?, in_hi.?)) |qm| {
                                        try b.vectorWide512(
                                            .vload128,
                                            .void,
                                            &.{ b.resolve512(qm), b.quad_inc[qs.pair] },
                                        );
                                        continue;
                                    }
                                }
                                const h_lo = try resolvePairIncoming256(&b, &an, pairs[quad.lo], @intCast(n));
                                const h_hi = try resolvePairIncoming256(&b, &an, pairs[quad.hi], @intCast(n));
                                try b.vector(.vpair512, .void, &.{ h_lo, h_hi, b.quad_inc[qs.pair] });
                            } else {
                                if (sl.lane != 0) continue;
                                if (edgeAlreadyWrote(out, first, b.wide_inc[sl.pair])) continue;
                                const pair = pairs[sl.pair];
                                const v_lo = an.phiIncomingFor(pair.lo, @intCast(n)) orelse continue;
                                const v_hi = an.phiIncomingFor(pair.hi, @intCast(n)) orelse continue;
                                if (an.matchInput(v_lo, v_hi)) |m| {
                                    try b.vectorWide(.vload128, .void, &.{ try b.resolve256(m), b.wide_inc[sl.pair] });
                                } else {
                                    const h_lo = try b.resolve128(v_lo);
                                    const h_hi = try b.resolve128(v_hi);
                                    try b.vector(.vpair256, .void, &.{ h_lo, h_hi, b.wide_inc[sl.pair] });
                                }
                            }
                        } else {
                            if (edgeAlreadyWrote(out, first, incoming16[p])) continue;
                            for (source.phiArgsOf(p)) |inc| {
                                if (inc.block != n) continue;
                                const src_sl = slot_of[inc.value];
                                if (src_sl.pair != NONE and pairs[src_sl.pair].alive) {
                                    const h32 = try b.resolvePair256(src_sl.pair);
                                    try b.vector(
                                        if (src_sl.lane == 0) .vlo128 else .vhi128,
                                        .void,
                                        &.{ h32, incoming16[p] },
                                    );
                                } else {
                                    try b.vector(.vload128, .void, &.{ inc.value, incoming16[p] });
                                }
                                break;
                            }
                        }
                    }
                }
            }

            if (x.op == .phi and x.ty.isVector()) continue;

            // Emit any live 512-bit quad scheduled at this instruction slot.
            if (emit_quad[id] != NONE) {
                const q_idx = emit_quad[id];
                const quad = quads[q_idx];
                assert(quad.alive);
                if (!skip_quad[q_idx]) {
                    const pl = pairs[quad.lo];
                    const ph = pairs[quad.hi];
                    if (quad_picks[q_idx]) |pk| {
                        try b.bind(b.quad_home[q_idx], Builder.slot64);
                        try b.vectorWide512(.vload128, .void, &.{ b.resolve512(pk.mask), b.quad_home[q_idx] });
                        try b.vectorWide512(
                            .vpick128,
                            .void,
                            &.{ b.resolve512(pk.yes), b.resolve512(pk.no), b.quad_home[q_idx] },
                        );
                    } else switch (quad.kind) {
                        .load => {
                            const lx = source.insts.get(pl.lo);
                            try b.bind(b.quad_home[q_idx], Builder.slot64);
                            const from = try b.address(lx.lhs, lx.rhs);
                            try b.vectorWide512(.vload128, .void, &.{ from, b.quad_home[q_idx] });
                        },
                        .store => {
                            const sx = source.insts.get(pl.lo);
                            const dest = try b.address(sx.lhs, sx.aux);
                            try b.vectorWide512(.vstore128, .void, &.{ b.resolve512(quad.lhs), dest });
                        },
                        .v128 => {
                            const vx = source.insts.get(pl.lo);
                            const vop = ssa.VectorOp.decode(vx.aux).?;
                            try b.bind(b.quad_home[q_idx], Builder.slot64);
                            if (vop.binary()) {
                                try b.encoded(
                                    vx.aux | ssa.VectorOp.wide512_flag,
                                    .void,
                                    &.{ b.resolve512(quad.lhs), b.resolve512(quad.rhs), b.quad_home[q_idx] },
                                );
                            } else {
                                try b.encoded(
                                    vx.aux | ssa.VectorOp.wide512_flag,
                                    .void,
                                    &.{ b.resolve512(quad.lhs), b.quad_home[q_idx] },
                                );
                            }
                        },
                        .phi, .vfma, .encoded256, .widen_f32 => unreachable,
                    }
                    if (quad.kind != .store) {
                        try b.emitBroadcastPair(quad.lo);
                        try b.emitBroadcastPair(quad.hi);
                        try b.emitBroadcast(pl.lo);
                        try b.emitBroadcast(pl.hi);
                        try b.emitBroadcast(ph.lo);
                        try b.emitBroadcast(ph.hi);
                    }
                }
                b.map.items[id] = @intCast(out.insts.len);
                try b.emit(.{ .op = .nop, .ty = .void });
                continue;
            }

            // Emit any live 256-bit pair (not widened into a quad) scheduled at this instruction slot.
            if (emit_pair[id] != NONE) {
                const p_idx = emit_pair[id];
                const pair = pairs[p_idx];
                assert(pair.alive);
                switch (pair.kind) {
                    .load => {
                        const lx = source.insts.get(pair.lo);
                        try b.bind(b.wide_home[p_idx], Builder.slot32);
                        const from = try b.address(lx.lhs, lx.rhs);
                        try b.vectorWide(.vload128, .void, &.{ from, b.wide_home[p_idx] });
                    },
                    .store => {
                        const sx = source.insts.get(pair.lo);
                        const dest = try b.address(sx.lhs, sx.aux);
                        try b.vectorWide(.vstore128, .void, &.{ try b.resolve256(pair.lhs), dest });
                    },
                    .v128 => {
                        const vx = source.insts.get(pair.lo);
                        const vop = ssa.VectorOp.decode(vx.aux).?;
                        try b.bind(b.wide_home[p_idx], Builder.slot32);
                        if (vop.binary()) {
                            try b.encoded(
                                vx.aux | ssa.VectorOp.wide_flag,
                                .void,
                                &.{ try b.resolve256(pair.lhs), try b.resolve256(pair.rhs), b.wide_home[p_idx] },
                            );
                        } else {
                            try b.encoded(
                                vx.aux | ssa.VectorOp.wide_flag,
                                .void,
                                &.{ try b.resolve256(pair.lhs), b.wide_home[p_idx] },
                            );
                        }
                    },
                    .vfma => {
                        const fx = source.insts.get(pair.lo);
                        const vop: ssa.VectorOp = if (fx.ty == .f32x4) .vmla_f32x4 else .vmla_f64x2;
                        try b.bind(b.wide_home[p_idx], Builder.slot32);
                        try b.vectorWide(.vload128, .void, &.{ try b.resolve256(pair.acc), b.wide_home[p_idx] });
                        try b.vectorWide(vop, .void, &.{
                            try b.resolve256(pair.lhs),
                            try b.resolve256(pair.rhs),
                            b.wide_home[p_idx],
                        });
                    },
                    .encoded256 => {
                        const ex = source.insts.get(pair.lo);
                        const args = source.callArgsOf(pair.lo);
                        const lhs32 = if (pair.lhs.kind != .none)
                            try b.resolve256(pair.lhs)
                        else blk: {
                            const tmp32 = try b.fresh(Builder.slot32);
                            try b.vector(.vpair256, .void, &.{
                                try b.resolve128(args[0]),
                                try b.resolve128(args[1]),
                                tmp32,
                            });
                            break :blk tmp32;
                        };
                        const rhs32 = if (pair.rhs.kind != .none)
                            try b.resolve256(pair.rhs)
                        else blk: {
                            const tmp32 = try b.fresh(Builder.slot32);
                            try b.vector(.vpair256, .void, &.{
                                try b.resolve128(args[2]),
                                try b.resolve128(args[3]),
                                tmp32,
                            });
                            break :blk tmp32;
                        };
                        var lo_code: ssa.Encoded = @bitCast(ex.aux);
                        lo_code.onto = false;
                        const word = try b.fresh(ssa.Inst.makeConst(.u64, lo_code.encode()));
                        try b.bind(b.wide_home[p_idx], Builder.slot32);
                        try b.vectorWide(.vcode2, .void, &.{ lhs32, rhs32, word, b.wide_home[p_idx] });
                    },
                    .widen_f32 => {
                        const vx = source.insts.get(pair.lo);
                        try b.bind(b.wide_home[p_idx], Builder.slot32);
                        const src16 = try b.resolve128(vx.lhs);
                        try b.vectorWide(.vf32_to_f64_lo, .void, &.{ src16, b.wide_home[p_idx] });
                    },
                    .phi => unreachable,
                }
                if (pair.kind != .store) {
                    try b.emitBroadcastPair(p_idx);
                    try b.emitBroadcast(pair.lo);
                    try b.emitBroadcast(pair.hi);
                }
                b.map.items[id] = @intCast(out.insts.len);
                try b.emit(.{ .op = .nop, .ty = .void });
                continue;
            }

            // Skip the partner instruction of a live pair (already emitted at `emit_at`).
            if (slot_of[id].pair != NONE and pairs[slot_of[id].pair].alive) {
                b.map.items[id] = @intCast(out.insts.len);
                try b.emit(.{ .op = .nop, .ty = .void });
                continue;
            }

            // Skip scalar/vector intermediates subsumed by a 256-bit `MaskPair` or 512-bit `MaskQuad`.
            if (an.skip_scalar[id]) {
                b.map.items[id] = @intCast(out.insts.len);
                try b.emit(.{ .op = .nop, .ty = .void });
                continue;
            }
            if (an.mask_quad_of[id] != NONE) {
                const mq = an.mask_quads.items[an.mask_quad_of[id]];
                assert(quads[mq.quad].alive);
                b.map.items[id] = @intCast(out.insts.len);
                try b.vectorWide512(.vmask_u8x16, .u64, &.{b.quad_home[mq.quad]});
                continue;
            }
            if (an.mask_pair_of[id] != NONE) {
                const mp = an.mask_pairs.items[an.mask_pair_of[id]];
                assert(mp.alive);
                const h32 = try b.resolvePair256(mp.pair);
                if (mp.kind == .combine48) {
                    const hi_mask = try b.freshVectorWide(.vmask_u8x16, .u64, &.{h32});
                    const c32 = try b.fresh(ssa.Inst.makeConst(.u64, 32));
                    const shifted = try b.fresh(.{ .op = .shl, .ty = .u64, .lhs = hi_mask, .rhs = c32 });
                    b.map.items[id] = @intCast(out.insts.len);
                    try b.emit(.{ .op = .bit_or, .ty = .u64, .lhs = mp.base, .rhs = shifted });
                } else {
                    b.map.items[id] = @intCast(out.insts.len);
                    try b.vectorWide(.vmask_u8x16, .u64, &.{h32});
                }
                continue;
            }

            // Unpaired vector instructions (same lowering as `vector_homes.lower`, resolving any paired inputs).
            if (skip_pick[id]) {
                b.map.items[id] = @intCast(out.insts.len);
                try b.emit(.{ .op = .nop, .ty = .void });
                continue;
            }
            if (picks[id]) |pick| {
                try b.bind(id, Builder.slot16);
                const mask = try b.resolve128(pick.mask);
                const yes = try b.resolve128(pick.yes);
                const no = try b.resolve128(pick.no);
                try b.vector(.vload128, .void, &.{ mask, id });
                try b.vector(.vpick128, .void, &.{ yes, no, id });
                try b.emitBroadcast(id);
                continue;
            }
            if (x.op == .store128) {
                const val = try b.resolve128(x.rhs);
                try b.vector(.vstore128, .void, &.{ val, try b.address(x.lhs, x.aux) });
                continue;
            }
            if (x.op == .v128) {
                const vop = ssa.VectorOp.decode(x.aux) orelse return error.UnsupportedOp;
                if (isSplat128(source, id) and
                    (b.bcast_home[id] != NONE or b.bcast512_v128[id] != NONE) and
                    unpaired_uses[id] == 0)
                {
                    try b.emitBroadcast(id);
                    b.map.items[id] = @intCast(out.insts.len);
                    try b.emit(.{ .op = .nop, .ty = .void });
                    continue;
                }
                if (x.ty.isVector()) try b.bind(id, Builder.slot16);
                const inputs = vop.arity() - @intFromBool(vop.vectorResult());
                var args: [3]Id = .{ x.lhs, x.rhs, NONE };
                for (0..inputs) |j| {
                    if (!vop.scalarInput(j)) args[j] = try b.resolve128(args[j]);
                }
                if (vop.vectorResult()) args[inputs] = id else b.map.items[id] = @intCast(out.insts.len);
                try b.encoded(x.aux, vop.resultType(), args[0..vop.arity()]);
                if (x.ty.isVector()) try b.emitBroadcast(id);
                continue;
            }
            if (x.op == .vfma) {
                const vop: ssa.VectorOp = if (x.ty == .f32x4) .vmla_f32x4 else .vmla_f64x2;
                try b.bind(id, Builder.slot16);
                const lhs = try b.resolve128(x.lhs);
                const rhs = try b.resolve128(x.rhs);
                const acc = try b.resolve128(x.aux);
                try b.vector(.vload128, .void, &.{ acc, id });
                try b.vector(vop, .void, &.{ lhs, rhs, id });
                try b.emitBroadcast(id);
                continue;
            }
            if (x.op == .encoded and x.ty.isVector()) {
                const code: ssa.Encoded = @bitCast(x.aux);
                const args = source.callArgsOf(id);
                if (ssa.Encoded.X86.decode(code)) |x86_enc| {
                    if (x86_enc.isWide256()) {
                        const a32 = try b.fresh(Builder.slot32);
                        const b32 = try b.fresh(Builder.slot32);
                        const r32 = try b.fresh(Builder.slot32);
                        try b.vector(.vpair256, .void, &.{
                            try b.resolve128(args[0]),
                            try b.resolve128(args[1]),
                            a32,
                        });
                        try b.vector(.vpair256, .void, &.{
                            try b.resolve128(args[2]),
                            try b.resolve128(args[3]),
                            b32,
                        });
                        var lo_code = code;
                        lo_code.onto = false;
                        const word = try b.fresh(ssa.Inst.makeConst(.u64, lo_code.encode()));
                        try b.vectorWide(.vcode2, .void, &.{ a32, b32, word, r32 });
                        try b.bind(id, Builder.slot16);
                        try b.vector(if (code.onto) .vhi128 else .vlo128, .void, &.{ r32, id });
                        try b.emitBroadcast(id);
                        continue;
                    }
                }
                const word = try b.fresh(ssa.Inst.makeConst(.u64, x.aux));
                try b.bind(id, Builder.slot16);
                if (code.onto) try b.vector(.vload128, .void, &.{ try b.resolve128(args[0]), id });
                var all: [ssa.Encoded.most + 2]Id = undefined;
                const sources = args[@intFromBool(code.onto)..];
                for (sources, 0..) |sv, j| all[j] = try b.resolve128(sv);
                all[sources.len..][0..2].* = .{ word, id };
                try b.vector(.encoded(code.onto, args.len), .void, all[0 .. sources.len + 2]);
                try b.emitBroadcast(id);
                continue;
            }
            if (x.ty.isVector()) {
                if (x.op == .copy and unpaired_uses[id] == 0 and
                    b.bcast_home[id] == NONE and b.bcast512_v128[id] == NONE)
                {
                    b.map.items[id] = @intCast(out.insts.len);
                    try b.emit(.{ .op = .nop, .ty = .void });
                    continue;
                }
                try b.bind(id, Builder.slot16);
                const from = switch (x.op) {
                    .load128, .peek128 => try b.address(x.lhs, x.rhs),
                    .copy => try b.resolve128(x.lhs),
                    else => return error.UnsupportedOp,
                };
                try b.vector(.vload128, .void, &.{ from, id });
                try b.emitBroadcast(id);
                continue;
            }
            if (x.op.operands() == .arguments or x.op.operands() == .indirect) {
                const orig_args = source.callArgsOf(id);
                if (out.call_args.items.len + orig_args.len >= NONE) return error.UnsupportedOp;
                const start: u32 = @intCast(out.call_args.items.len);
                try out.call_args.appendSlice(a, orig_args);
                x.lhs = start;
            }
            if (x.op == .stack_alloc) x.lhs = room.get(id) orelse x.lhs;
            if (out.insts.len >= NONE) return error.UnsupportedOp;
            b.map.items[id] = @intCast(out.insts.len);
            try b.emit(x);
        }
        if (out.insts.len >= NONE) return error.UnsupportedOp;
        to.inst_end = @intCast(out.insts.len);
    }
    ssa.remap.values(out, b.map.items);
    if (@import("builtin").is_test) {
        ssa.validateFunc(a, out, null) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => unreachable,
        };
    }
    return b.out;
}

/// Keeps loop-exit reads from holding both a backedge value and its phi live across the backedge.
fn readExitWide(b: *Builder, n: ssa.BlockId, an: *const Analyzer, incoming16: []const Id) !void {
    const f = b.source;
    const preds = f.predsOf(n);
    if (preds.len != 1 or preds[0] == n) return;
    const pred = preds[0];
    const loop = f.blocks.items[pred];
    const end = f.insts.get(loop.inst_end - 1);
    if (end.op != .branch or (end.rhs != pred and end.aux != pred)) return;
    const first = b.out.insts.len;
    const ops = f.insts.items(.op);
    var p = loop.inst_start + 1;
    while (ops[p] == .phi) : (p += 1) {
        if (!f.insts.items(.ty)[p].isVector()) continue;
        const sl = b.slot_of[p];
        if (sl.pair != NONE and b.pairs[sl.pair].alive) {
            if (b.isLiveQuadPair(sl.pair)) {
                const qs = b.qslot_of[sl.pair];
                if (sl.lane != 0 or qs.lane != 0) continue;
                const quad = b.quads[qs.pair];
                const in_lo = an.phiPairIncomingFor(quad.lo, pred, 0) orelse continue;
                const in_hi = an.phiPairIncomingFor(quad.hi, pred, 0) orelse continue;
                const qm = an.matchQuadInput(in_lo, in_hi) orelse continue;
                if (qm.kind != .quad) continue;
                const back_quad = b.quads[qm.ref];
                if (back_quad.kind == .phi or back_quad.block != pred) continue;
                if (b.quad_home[qm.ref] != NONE and !edgeAlreadyWrote(&b.out, first, b.quad_home[qm.ref])) {
                    try b.vectorWide512(.vload128, .void, &.{ b.quad_inc[qs.pair], b.quad_home[qm.ref] });
                }
            } else {
                if (sl.lane != 0) continue;
                const pair = b.pairs[sl.pair];
                const v_lo = an.phiIncomingFor(pair.lo, pred) orelse continue;
                const v_hi = an.phiIncomingFor(pair.hi, pred) orelse continue;
                const m = an.matchInput(v_lo, v_hi) orelse continue;
                if (m.kind != .pair or b.isLiveQuadPair(m.ref)) continue;
                const back_pair = b.pairs[m.ref];
                if (back_pair.kind == .phi or back_pair.block != pred) continue;
                if (b.wide_home[m.ref] != NONE and !edgeAlreadyWrote(&b.out, first, b.wide_home[m.ref])) {
                    try b.vectorWide(.vload128, .void, &.{ b.wide_inc[sl.pair], b.wide_home[m.ref] });
                }
            }
        } else {
            for (f.phiArgsOf(p)) |inc| {
                if (inc.block != pred) continue;
                if (inc.value <= p or inc.value >= loop.inst_end or ops[inc.value] == .phi) continue;
                const v_sl = b.slot_of[inc.value];
                if (v_sl.pair != NONE and b.pairs[v_sl.pair].alive) continue;
                if (!edgeAlreadyWrote(&b.out, first, inc.value)) {
                    try b.vector(.vload128, .void, &.{ incoming16[p], inc.value });
                }
            }
        }
    }
}

const testing = std.testing;
const decode = @import("regalloc_decode.zig");
const x86 = @import("../x86_64.zig");

pub const Avx2Stats = struct {
    loads_256: usize = 0,
    mem_ops_256: usize = 0,
    stores_256: usize = 0,
    loads_512: usize = 0,
    stores_512: usize = 0,
    vex_l1_total: usize = 0,
    evex_256_total: usize = 0,
    evex_512_total: usize = 0,
    vpaddq_256: usize = 0,
    vpaddq_512: usize = 0,
    vpaddd_512: usize = 0,
    vaddpd_256: usize = 0,
    vaddpd_512: usize = 0,
    vmulpd_256: usize = 0,
    vmulpd_512: usize = 0,
    vfmadd231pd_256: usize = 0,
    vfmadd231pd_512: usize = 0,
    vpmulld_256: usize = 0,
    vpmulld_512: usize = 0,
    vpmullq_512: usize = 0,
    vextracti128: usize = 0,
    vextract64x4: usize = 0,
    vpbroadcast: usize = 0,
    vpbroadcast_512: usize = 0,
    vpcmpeqb_k_512: usize = 0,
    vpcmp_k_512: usize = 0,
    vpmovm2_512: usize = 0,
    vpmovb2m_512: usize = 0,
    vpmovmskb_256: usize = 0,
    vpshufb_256: usize = 0,
    vpshufb_512: usize = 0,
    kmovq: usize = 0,
    vpternlog_512: usize = 0,
    vzeroupper: usize = 0,
    vzeroupper_before_all_exits: bool = true,
};

pub fn inspectAvx2(code: []const u8) Avx2Stats {
    var stats: Avx2Stats = .{};
    const dec = decode.Decoder{ .code = code };
    const DecInst = struct {
        pos: u32,
        next: u32,
        step: @import("../regalloc_check.zig").Step,
        is_l1: bool,
        is_vzero: bool,
    };
    var insts: [4096]DecInst = undefined;
    var n_insts: usize = 0;
    var pos: u32 = 0;
    while (pos < code.len) {
        const s = dec.decode(pos) orelse unreachable;
        const inst = code[pos..s.next];
        var is_l1 = false;
        const is_vzero = s.kind == .vzeroupper;
        if (is_vzero) {
            stats.vzeroupper += 1;
        } else if (inst.len >= 5 and inst[0] == 0x62) {
            const map: u8 = inst[1] & 0x03;
            const pp: u8 = inst[2] & 0x03;
            const ll: u8 = (inst[3] >> 5) & 0x03;
            const op: u8 = inst[4];
            if (ll == 1 or ll == 2) {
                is_l1 = true;
                if (ll == 1) {
                    stats.evex_256_total += 1;
                    if (s.kind == .load and s.width == 32) {
                        stats.loads_256 += 1;
                        if (s.mem_arith != .none) stats.mem_ops_256 += 1;
                    }
                    if (s.kind == .store and s.width == 32) stats.stores_256 += 1;
                    if (map == 1 and pp == 1 and op == 0xd4) stats.vpaddq_256 += 1;
                    if (map == 1 and pp == 1 and op == 0x58) stats.vaddpd_256 += 1;
                    if (map == 1 and pp == 1 and op == 0x59) stats.vmulpd_256 += 1;
                    if (map == 2 and pp == 1 and op == 0xb8) stats.vfmadd231pd_256 += 1;
                    if (map == 2 and pp == 1 and op == 0x40) stats.vpmulld_256 += 1;
                    if (map == 2 and pp == 1 and op == 0x00) stats.vpshufb_256 += 1;
                    if (map == 2 and pp == 1 and (op == 0x58 or op == 0x59 or op == 0x78 or op == 0x7a or op == 0x7c)) {
                        stats.vpbroadcast += 1;
                    }
                    if (map == 3 and pp == 1 and op == 0x39) stats.vextracti128 += 1;
                } else {
                    stats.evex_512_total += 1;
                    if (s.kind == .load and s.width == 64) stats.loads_512 += 1;
                    if (s.kind == .store and s.width == 64) stats.stores_512 += 1;
                    if (map == 1 and pp == 1 and op == 0xd4) stats.vpaddq_512 += 1;
                    if (map == 1 and pp == 1 and op == 0xfe) stats.vpaddd_512 += 1;
                    if (map == 1 and pp == 1 and op == 0x58) stats.vaddpd_512 += 1;
                    if (map == 1 and pp == 1 and op == 0x59) stats.vmulpd_512 += 1;
                    if (map == 2 and pp == 1 and op == 0xb8) stats.vfmadd231pd_512 += 1;
                    if (map == 2 and pp == 1 and op == 0x40) {
                        if ((inst[2] & 0x80) != 0) stats.vpmullq_512 += 1 else stats.vpmulld_512 += 1;
                    }
                    if (map == 2 and pp == 1 and (op == 0x58 or op == 0x59 or op == 0x78 or op == 0x7a or op == 0x7c)) {
                        stats.vpbroadcast_512 += 1;
                    }
                    if (map == 3 and pp == 1 and (op == 0x3b or op == 0x1b)) stats.vextract64x4 += 1;
                    if (map == 3 and pp == 1 and op == 0x25) stats.vpternlog_512 += 1;
                    if (map == 1 and pp == 1 and op == 0x74) stats.vpcmpeqb_k_512 += 1;
                    if ((map == 1 and
                        pp == 1 and
                        (op == 0x74 or op == 0x75 or op == 0x76 or op == 0x64 or op == 0x65 or op == 0x66)) or
                        (map == 2 and pp == 1 and (op == 0x29 or op == 0x37)))
                    {
                        stats.vpcmp_k_512 += 1;
                    }
                    if (map == 2 and pp == 2 and (op == 0x28 or op == 0x38)) stats.vpmovm2_512 += 1;
                    if (map == 2 and pp == 2 and op == 0x29) stats.vpmovb2m_512 += 1;
                    if (map == 2 and pp == 1 and op == 0x00) stats.vpshufb_512 += 1;
                }
            }
        } else if ((inst.len >= 4 and inst[0] == 0xc4) or (inst.len >= 3 and inst[0] == 0xc5)) {
            const c5 = inst[0] == 0xc5;
            const map: u8 = if (c5) 1 else inst[1] & 0x1f;
            const l_pp = if (c5) inst[1] else inst[2];
            const l_bit = (l_pp & 4) != 0;
            const pp = l_pp & 3;
            const op = if (c5) inst[2] else inst[3];
            if (!l_bit and map == 1 and pp == 3 and op == 0x93 and !c5 and (l_pp & 0x80) != 0) {
                stats.kmovq += 1;
            }
            if (l_bit) {
                is_l1 = true;
                stats.vex_l1_total += 1;
                if (s.kind == .load and s.width == 32) {
                    stats.loads_256 += 1;
                    if (s.mem_arith != .none) stats.mem_ops_256 += 1;
                }
                if (s.kind == .store and s.width == 32) stats.stores_256 += 1;
                if (map == 1 and pp == 1 and op == 0xd4) stats.vpaddq_256 += 1;
                if (map == 1 and pp == 1 and op == 0x58) stats.vaddpd_256 += 1;
                if (map == 1 and pp == 1 and op == 0x59) stats.vmulpd_256 += 1;
                if (map == 2 and pp == 1 and op == 0xb8) stats.vfmadd231pd_256 += 1;
                if (map == 2 and pp == 1 and op == 0x40) stats.vpmulld_256 += 1;
                if (map == 2 and pp == 1 and op == 0x00) stats.vpshufb_256 += 1;
                if (map == 1 and pp == 1 and op == 0xd7) stats.vpmovmskb_256 += 1;
                if (map == 2 and pp == 1 and (op == 0x58 or op == 0x59 or op == 0x78)) stats.vpbroadcast += 1;
                if (map == 3 and pp == 1 and op == 0x39) stats.vextracti128 += 1;
            }
        }
        assert(n_insts < insts.len);
        insts[n_insts] = .{ .pos = pos, .next = s.next, .step = s, .is_l1 = is_l1, .is_vzero = is_vzero };
        n_insts += 1;
        pos = s.next;
    }
    // CFG fixed-point propagation of dirty-upper-YMM state across every reachable control-flow path.
    var reached: [4096]bool = @splat(false);
    var dirty_in: [4096]bool = @splat(false);
    if (n_insts > 0) reached[0] = true;
    var changed = true;
    var round: usize = 0;
    while (changed and round <= n_insts + 4) : (round += 1) {
        changed = false;
        for (insts[0..n_insts], 0..) |it, idx| {
            if (!reached[idx]) continue;
            const dirty_out = if (it.is_vzero) false else dirty_in[idx] or it.is_l1;
            const s = it.step;
            // Unpatched external tail-call `jmp rel32` relocations have `disp32 == 0` (`s.target == s.next`).
            const is_ext_jump = s.kind == .jump and (s.target < 0 or s.target >= code.len or s.target == s.next);
            const is_boundary = switch (s.kind) {
                .ret, .call, .call_reg, .jump_reg, .syscall => true,
                .jump => is_ext_jump,
                else => false,
            };
            if (is_boundary and dirty_out) stats.vzeroupper_before_all_exits = false;
            const falls_through = switch (s.kind) {
                .ret, .trap, .jump, .jump_reg => false,
                else => true,
            };
            if (falls_through and idx + 1 < n_insts) {
                if (!reached[idx + 1] or (dirty_out and !dirty_in[idx + 1])) {
                    reached[idx + 1] = true;
                    dirty_in[idx + 1] = dirty_in[idx + 1] or dirty_out;
                    changed = true;
                }
            }
            if ((s.kind == .jump or s.kind == .cond) and !is_ext_jump) {
                const target_pos: u32 = @intCast(s.target);
                for (insts[0..n_insts], 0..) |t_it, t_idx| {
                    if (t_it.pos == target_pos) {
                        if (!reached[t_idx] or (dirty_out and !dirty_in[t_idx])) {
                            reached[t_idx] = true;
                            dirty_in[t_idx] = dirty_in[t_idx] or dirty_out;
                            changed = true;
                        }
                        break;
                    }
                }
            }
        }
    }
    return stats;
}

test "x86 AVX2 YMM pairs array_sum loop_lanes into 256-bit vmovdqu and vpaddq with vzeroupper" {
    const a = testing.allocator;
    const host = @import("builtin");
    const opt = @import("../../ir/opt.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);

    var b = try ssa.SsaBuilder.init(a, "array_sum", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const ptr = try b.param(0);
    const n = try b.param(1);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const idx = try b.readVar(0, head);
    const acc = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, idx, n), body, exit);
    b.switchToBlock(body);
    const elem = try b.load64(try b.gep(ptr, idx, 8), 0);
    try b.writeVar(1, body, try b.add(acc, elem));
    try b.writeVar(0, body, try b.add(idx, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(acc);
    const id = try m.addFunction(a, try b.finish());
    try testing.expect(try opt.testing.loop_lanes.run(a, &m.functions.items[id], a));
    _ = try opt.optimizeModule(a, &m);

    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };
    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        var base_img = try x86.compileModuleFor(a, &m, mode, .{});
        defer base_img.deinit(a);
        const base_stats = inspectAvx2(base_img.functionBytes(id));
        try testing.expectEqual(@as(usize, 0), base_stats.vex_l1_total);
        try testing.expectEqual(@as(usize, 0), base_stats.vzeroupper);

        var avx2_img = try x86.compileModuleFor(a, &m, mode, avx2_cpu);
        defer avx2_img.deinit(a);
        const avx2_stats = inspectAvx2(avx2_img.functionBytes(id));
        try testing.expect(avx2_stats.loads_256 >= 4);
        try testing.expect(avx2_stats.vpaddq_256 >= 4);
        try testing.expect(avx2_stats.vextracti128 >= 1);
        try testing.expect(avx2_stats.vzeroupper >= 1);
        try testing.expect(avx2_stats.vzeroupper_before_all_exits);

        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var arena = try @import("../jit.zig").JitArena.load(a, &avx2_img);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try arena.getFn(*const fn ([*]const u64, u64) callconv(abi) u64, id);
                var data: [512]u64 = undefined;
                for (&data, 0..) |*slot, k| slot.* = @as(u64, k) *% 0x9e37_79b9_7f4a_7c15 +% 13;
                for ([_]usize{ 0, 1, 2, 3, 4, 7, 15, 16, 31, 32, 33, 63, 64, 65, 128, 131, 512 }) |len| {
                    var want: u64 = 0;
                    for (data[0..len]) |v| want +%= v;
                    try testing.expectEqual(want, run(&data, len));
                }
            }
        }
    }
}

test "x86 AVX2 YMM pairs f64 dot product (vmulpd+vaddpd and vfmadd231pd) bit-exactly on SysV and Win64" {
    const a = testing.allocator;
    const host = @import("builtin");
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Strict 2x128-bit f64 dot product -> pairs into 256-bit vmovdqu + vmulpd + vaddpd + vextracti128.
    var b = try ssa.SsaBuilder.init(a, "dot_f64", &.{ .ptr, .ptr, .u64 }, .f64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const pa = try b.param(0);
    const pb = try b.param(1);
    const n4 = try b.param(2);
    const zero = try b.v128(.vsplat64, try b.constU64(0), ssa.NONE);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .f64x2);
    try b.declareVar(2, .f64x2);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, zero);
    try b.writeVar(2, entry, zero);
    try b.branch(try b.cmp(.cmp_ult, try b.constU64(0), n4), head, exit);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const acc0 = try b.readVar(1, head);
    const acc1 = try b.readVar(2, head);
    const off_a = try b.gep(pa, i, 32);
    const off_b = try b.gep(pb, i, 32);
    const a0 = try b.load128(.f64x2, off_a, 0);
    const a1 = try b.load128(.f64x2, off_a, 16);
    const b0 = try b.load128(.f64x2, off_b, 0);
    const b1 = try b.load128(.f64x2, off_b, 16);
    const p0 = try b.v128(.vmul_f64x2, a0, b0);
    const p1 = try b.v128(.vmul_f64x2, a1, b1);
    const next0 = try b.v128(.vadd_f64x2, acc0, p0);
    const next1 = try b.v128(.vadd_f64x2, acc1, p1);
    const next_i = try b.add(i, try b.constU64(1));
    try b.writeVar(0, head, next_i);
    try b.writeVar(1, head, next0);
    try b.writeVar(2, head, next1);
    try b.branch(try b.cmp(.cmp_ult, next_i, n4), head, exit);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.sealBlock(exit);
    const sum128 = try b.v128(.vadd_f64x2, try b.readVar(1, exit), try b.readVar(2, exit));
    try b.ret(try b.v128(.vsum_f64x2, sum128, ssa.NONE));
    const dot_id = try m.addFunction(a, try b.finish());

    // 2. Explicit 256-bit FMA3 dot product (vfmadd231pd ymm).
    var fm: ssa.Module = .{};
    defer fm.deinit(a);
    var fb = try ssa.SsaBuilder.init(a, "dot_f64_fma", &.{ .ptr, .ptr, .u64 }, .f64);
    defer fb.deinit();
    const fe = try fb.createBlock();
    const fh = try fb.createBlock();
    const fx = try fb.createBlock();
    fb.switchToBlock(fe);
    const fpa = try fb.param(0);
    const fpb = try fb.param(1);
    const fn4 = try fb.param(2);
    const facc = try fb.stackAlloc(32, 16);
    const fa_tmp = try fb.stackAlloc(32, 16);
    const fb_tmp = try fb.stackAlloc(32, 16);
    const flo = try fb.stackAlloc(16, 16);
    const fhi = try fb.stackAlloc(16, 16);
    const fsum = try fb.stackAlloc(16, 16);
    const fzero = try fb.constU64(0);
    _ = try fb.vector(.vsplat64, fzero, ssa.NONE, facc);
    fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide_flag;
    try fb.declareVar(0, .u64);
    try fb.writeVar(0, fe, try fb.constU64(0));
    try fb.branch(try fb.cmp(.cmp_ult, try fb.constU64(0), fn4), fh, fx);
    fb.switchToBlock(fh);
    const fi = try fb.readVar(0, fh);
    const foff_a = try fb.gep(fpa, fi, 32);
    const foff_b = try fb.gep(fpb, fi, 32);
    _ = try fb.vector(.vload128, foff_a, ssa.NONE, fa_tmp);
    fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide_flag;
    _ = try fb.vector(.vload128, foff_b, ssa.NONE, fb_tmp);
    fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide_flag;
    _ = try fb.vector(.vmla_f64x2, fa_tmp, fb_tmp, facc);
    fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide_flag;
    const fnext_i = try fb.add(fi, try fb.constU64(1));
    try fb.writeVar(0, fh, fnext_i);
    try fb.branch(try fb.cmp(.cmp_ult, fnext_i, fn4), fh, fx);
    try fb.sealBlock(fh);
    fb.switchToBlock(fx);
    try fb.sealBlock(fx);
    _ = try fb.vector(.vlo128, facc, ssa.NONE, flo);
    _ = try fb.vector(.vhi128, facc, ssa.NONE, fhi);
    _ = try fb.vector(.vadd_f64x2, flo, fhi, fsum);
    try fb.ret(try fb.vector(.vsum_f64x2, fsum, ssa.NONE, ssa.NONE));
    const fma_id = try fm.addFunction(a, try fb.finish());

    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };
    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        var base_img = try x86.compileModuleFor(a, &m, mode, .{});
        defer base_img.deinit(a);
        try testing.expectEqual(@as(usize, 0), inspectAvx2(base_img.functionBytes(dot_id)).vex_l1_total);

        var avx2_img = try x86.compileModuleFor(a, &m, mode, avx2_cpu);
        defer avx2_img.deinit(a);
        const st = inspectAvx2(avx2_img.functionBytes(dot_id));
        try testing.expect(st.loads_256 >= 2);
        try testing.expect(st.vmulpd_256 >= 1);
        try testing.expect(st.vaddpd_256 >= 1);
        try testing.expect(st.vextracti128 >= 1);
        try testing.expect(st.vzeroupper >= 1);
        try testing.expect(st.vzeroupper_before_all_exits);

        var fma_img = try x86.compileModuleFor(a, &fm, mode, avx2_cpu);
        defer fma_img.deinit(a);
        const fst = inspectAvx2(fma_img.functionBytes(fma_id));
        try testing.expect(fst.loads_256 >= 2);
        try testing.expect(fst.vfmadd231pd_256 >= 1);
        try testing.expect(fst.vextracti128 >= 1);
        try testing.expect(fst.vzeroupper >= 1);
        try testing.expect(fst.vzeroupper_before_all_exits);

        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2 and CpuFeatures.native().fma) {
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var base_jit = try @import("../jit.zig").JitArena.load(a, &base_img);
                defer base_jit.deinit();
                var avx2_jit = try @import("../jit.zig").JitArena.load(a, &avx2_img);
                defer avx2_jit.deinit();
                var fma_jit = try @import("../jit.zig").JitArena.load(a, &fma_img);
                defer fma_jit.deinit();
                const run_base = try base_jit.getFn(
                    *const fn ([*]const f64, [*]const f64, u64) callconv(abi) f64,
                    dot_id,
                );
                const run_avx2 = try avx2_jit.getFn(
                    *const fn ([*]const f64, [*]const f64, u64) callconv(abi) f64,
                    dot_id,
                );
                const run_fma = try fma_jit.getFn(
                    *const fn ([*]const f64, [*]const f64, u64) callconv(abi) f64,
                    fma_id,
                );

                var xs: [64]f64 = undefined;
                var ys: [64]f64 = undefined;
                for (&xs, &ys, 0..) |*xv, *yv, k| {
                    xv.* = @as(f64, @floatFromInt(k + 1)) * 0.375 - 7.125;
                    yv.* = @as(f64, @floatFromInt(64 - k)) * 0.25 + 1.0 + 0x1p-27;
                }
                for ([_]u64{ 0, 1, 2, 7, 16 }) |n_blocks| {
                    const got_base = run_base(&xs, &ys, n_blocks);
                    const got_avx2 = run_avx2(&xs, &ys, n_blocks);
                    try testing.expectEqual(@as(u64, @bitCast(got_base)), @as(u64, @bitCast(got_avx2)));

                    var lanes: [4]f64 = .{ 0, 0, 0, 0 };
                    for (0..@intCast(n_blocks)) |blk| {
                        for (0..4) |lane| {
                            lanes[lane] = @mulAdd(f64, xs[blk * 4 + lane], ys[blk * 4 + lane], lanes[lane]);
                        }
                    }
                    const want_fma = (lanes[0] + lanes[2]) + (lanes[1] + lanes[3]);
                    try testing.expectEqual(
                        @as(u64, @bitCast(want_fma)),
                        @as(u64, @bitCast(run_fma(&xs, &ys, n_blocks))),
                    );
                }
            }
        }
    }
}

test "x86 AVX2 YMM vector map, shifts, calls, tail-calls, and Win64 callee-saved XMM preservation" {
    const a = testing.allocator;
    const host = @import("builtin");
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // Helper callee for direct, indirect, and tail calls.
    var hb = try ssa.SsaBuilder.init(a, "callee", &.{.u64}, .u64);
    defer hb.deinit();
    hb.switchToBlock(try hb.createBlock());
    try hb.ret(try hb.add(try hb.param(0), try hb.constU64(5)));
    const callee_id = try m.addFunction(a, try hb.finish());

    // 1. 256-bit map combining mul_u32x4, bitwise, immediate shifts, AVX2 variable shifts, broadcast, and 32B store.
    var mb = try ssa.SsaBuilder.init(a, "map_256", &.{ .ptr, .ptr, .ptr, .u64 }, .void);
    defer mb.deinit();
    mb.switchToBlock(try mb.createBlock());
    const px = try mb.param(0);
    const py = try mb.param(1);
    const pz = try mb.param(2);
    const k = try mb.param(3);
    const x0 = try mb.load128(.u32x4, px, 0);
    const x1 = try mb.load128(.u32x4, px, 16);
    const y0 = try mb.load128(.u32x4, py, 0);
    const y1 = try mb.load128(.u32x4, py, 16);
    const kb = try mb.v128(.vsplat32, k, ssa.NONE);
    const mul0 = try mb.v128(.vmul_u32x4, x0, y0);
    const mul1 = try mb.v128(.vmul_u32x4, x1, y1);
    const xor0 = try mb.v128(.vxor128, mul0, kb);
    const xor1 = try mb.v128(.vxor128, mul1, kb);
    const sh0 = try mb.v128(.vshl_u32x4, xor0, y0);
    const sh1 = try mb.v128(.vshl_u32x4, xor1, y1);
    const r0 = try mb.turned(.vshri, sh0, .{ .width = 32, .by = 3 });
    const r1 = try mb.turned(.vshri, sh1, .{ .width = 32, .by = 3 });
    const f0 = try mb.v128(.vadd_u32x4, r0, x0);
    const f1 = try mb.v128(.vadd_u32x4, r1, x1);
    try mb.store128(pz, f0, 0);
    try mb.store128(pz, f1, 16);
    try mb.ret(NONE);
    const map_id = try m.addFunction(a, try mb.finish());

    // 2. Function with 256-bit YMM live across a direct call, an indirect call, and ending in a tail call.
    var cb = try ssa.SsaBuilder.init(a, "with_calls", &.{ .ptr, .ptr, .u64 }, .u64);
    defer cb.deinit();
    cb.switchToBlock(try cb.createBlock());
    const cp = try cb.param(0);
    const cq = try cb.param(1);
    const cv = try cb.param(2);
    const ca0 = try cb.load128(.u64x2, cp, 0);
    const ca1 = try cb.load128(.u64x2, cp, 16);
    const cs0 = try cb.v128(.vadd_u64x2, ca0, ca0);
    const cs1 = try cb.v128(.vadd_u64x2, ca1, ca1);
    const c1 = try cb.call(callee_id, .u64, &.{cv});
    const fn_ptr = try cb.fnPtr(callee_id);
    const c2 = try cb.callIndirect(fn_ptr, .u64, &.{c1});
    const cs2_0 = try cb.v128(.vadd_u64x2, cs0, ca0);
    const cs2_1 = try cb.v128(.vadd_u64x2, cs1, ca1);
    try cb.store128(cq, cs2_0, 0);
    try cb.store128(cq, cs2_1, 16);
    const tail_call = try cb.call(callee_id, .u64, &.{c2});
    cb.insts.items(.rhs)[tail_call] |= ssa.TAIL;
    try cb.ret(tail_call);
    cb.insts.items(.rhs)[cb.insts.len - 1] = ssa.TAIL;
    const calls_id = try m.addFunction(a, try cb.finish());

    // 3. Negative control: single 128-bit op (no pair) must emit zero L=1 and zero vzeroupper even under AVX2.
    var nb = try ssa.SsaBuilder.init(a, "single_128", &.{ .ptr, .ptr }, .void);
    defer nb.deinit();
    nb.switchToBlock(try nb.createBlock());
    const np = try nb.param(0);
    const nq = try nb.param(1);
    const nv = try nb.load128(.u64x2, np, 0);
    try nb.store128(nq, try nb.v128(.vadd_u64x2, nv, nv), 0);
    try nb.ret(NONE);
    const single_id = try m.addFunction(a, try nb.finish());

    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };
    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        var avx2_img = try x86.compileModuleFor(a, &m, mode, avx2_cpu);
        defer avx2_img.deinit(a);

        const mst = inspectAvx2(avx2_img.functionBytes(map_id));
        try testing.expect(mst.loads_256 >= 2);
        try testing.expect(mst.stores_256 >= 1);
        try testing.expect(mst.vpmulld_256 >= 1);
        try testing.expect(mst.vpbroadcast >= 1);
        try testing.expect(mst.vzeroupper >= 1);
        try testing.expect(mst.vzeroupper_before_all_exits);

        const cst = inspectAvx2(avx2_img.functionBytes(calls_id));
        try testing.expect(cst.loads_256 >= 1);
        try testing.expect(cst.stores_256 >= 1);
        try testing.expect(cst.vpaddq_256 >= 2);
        // Only 2 vzeroupper sites: before first call and before tail call (second consecutive call is already clean).
        try testing.expectEqual(@as(usize, 2), cst.vzeroupper);
        try testing.expect(cst.vzeroupper_before_all_exits);

        const nst = inspectAvx2(avx2_img.functionBytes(single_id));
        try testing.expectEqual(@as(usize, 0), nst.vex_l1_total);
        try testing.expectEqual(@as(usize, 0), nst.vzeroupper);

        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var arena = try @import("../jit.zig").JitArena.load(a, &avx2_img);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run_map = try arena.getFn(
                    *const fn ([*]const u32, [*]const u32, [*]u32, u64) callconv(abi) void,
                    map_id,
                );
                const run_calls = try arena.getFn(
                    *const fn ([*]const u64, [*]u64, u64) callconv(abi) u64,
                    calls_id,
                );
                const xs = [8]u32{ 11, 22, 33, 44, 55, 66, 77, 88 };
                const ys = [8]u32{ 3, 5, 7, 11, 13, 17, 19, 23 };
                var zs: [8]u32 = @splat(0);
                const kval: u32 = 0x1234_5678;
                run_map(&xs, &ys, &zs, kval);
                for (0..8) |lane| {
                    const prod = xs[lane] *% ys[lane];
                    const xored = prod ^ kval;
                    const shifted = xored << @as(u5, @truncate(ys[lane]));
                    const want = (shifted >> 3) +% xs[lane];
                    try testing.expectEqual(want, zs[lane]);
                }

                const cin = [4]u64{ 10, 20, 30, 40 };
                var cout: [4]u64 = @splat(0);
                try testing.expectEqual(@as(u64, 22), run_calls(&cin, &cout, 7));
                try testing.expectEqual([4]u64{ 30, 60, 90, 120 }, cout);
            }
        }
    }
}

test "x86 AVX2 YMM regression: memchr barrier and unequal splat loop phi" {
    const a = testing.allocator;
    const host = @import("builtin");
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };

    // 1. Store pairing must not move a store past an aliasing `memchr` read.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "store_memchr_store", &.{ .ptr, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        const a0 = try b.load128(.u8x16, src, 0);
        const a1 = try b.load128(.u8x16, src, 16);
        try b.store128(dst, a0, 0);
        const found = try b.memchr(dst, try b.constU64(0x42), try b.constU64(16));
        try b.store128(dst, a1, 16);
        try b.ret(found);
        const id = try m.addFunction(a, try b.finish());

        var img = try x86.compileModuleFor(a, &m, .native, avx2_cpu);
        defer img.deinit(a);
        const st = inspectAvx2(img.functionBytes(id));
        try testing.expectEqual(@as(usize, 0), st.stores_256);
        try testing.expectEqual(@as(usize, 0), st.vpbroadcast);
        try testing.expectEqual(@as(usize, 0), st.loads_256);
        try testing.expectEqual(@as(usize, 0), st.vzeroupper);
        try testing.expect(st.vzeroupper_before_all_exits);
        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var arena = try @import("../jit.zig").JitArena.load(a, &img);
                defer arena.deinit();
                const f = try arena.getFn(*const fn ([*]const u8, [*]u8) callconv(.{ .x86_64_sysv = .{} }) u64, id);
                var src_buf: [32]u8 = @splat(0x11);
                src_buf[5] = 0x42;
                var dst_buf: [32]u8 = @splat(0x00);
                try testing.expectEqual(@as(u64, 5), f(&src_buf, &dst_buf));
                try testing.expectEqualSlices(u8, &src_buf, &dst_buf);
            }
        }
    }

    // 2. Unequal loop-entry splats with a shared broadcast consumer must keep the 128-bit splat home.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "unequal_splat_phi", &.{ .ptr, .ptr, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const pin = try b.param(0);
        const pout = try b.param(1);
        const n = try b.param(2);
        const k = try b.param(3);
        const m_val = try b.param(4);
        const s = try b.v128(.vsplat64, k, NONE);
        const t = try b.v128(.vsplat64, m_val, NONE);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64x2);
        try b.declareVar(2, .u64x2);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, s);
        try b.writeVar(2, entry, t);
        try b.branch(try b.cmp(.cmp_ult, try b.constU64(0), n), head, exit);
        b.switchToBlock(head);
        const idx = try b.readVar(0, head);
        const acc0 = try b.readVar(1, head);
        const acc1 = try b.readVar(2, head);
        const ptr_i = try b.gep(pin, idx, 32);
        const l0 = try b.load128(.u64x2, ptr_i, 0);
        const l1 = try b.load128(.u64x2, ptr_i, 16);
        const x0 = try b.v128(.vxor128, l0, s);
        const x1 = try b.v128(.vxor128, l1, s);
        const n0 = try b.v128(.vadd_u64x2, acc0, x0);
        const n1 = try b.v128(.vadd_u64x2, acc1, x1);
        const out_i = try b.gep(pout, idx, 32);
        try b.store128(out_i, x0, 0);
        try b.store128(out_i, x1, 16);
        const next_idx = try b.add(idx, try b.constU64(1));
        try b.writeVar(0, head, next_idx);
        try b.writeVar(1, head, n0);
        try b.writeVar(2, head, n1);
        try b.branch(try b.cmp(.cmp_ult, next_idx, n), head, exit);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        const fin = try b.v128(.vadd_u64x2, try b.readVar(1, exit), try b.readVar(2, exit));
        try b.ret(try b.v128(.vsum_u64x2, fin, NONE));
        const id = try m.addFunction(a, try b.finish());

        var base_img = try x86.compileModuleFor(a, &m, .native, .{});
        defer base_img.deinit(a);
        var avx2_img = try x86.compileModuleFor(a, &m, .native, avx2_cpu);
        defer avx2_img.deinit(a);
        const st = inspectAvx2(avx2_img.functionBytes(id));
        try testing.expect(st.loads_256 >= 1);
        try testing.expect(st.stores_256 >= 1);
        try testing.expect(st.vzeroupper_before_all_exits);
        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var a1 = try @import("../jit.zig").JitArena.load(a, &base_img);
                defer a1.deinit();
                var a2 = try @import("../jit.zig").JitArena.load(a, &avx2_img);
                defer a2.deinit();
                const F = *const fn ([*]const u64, [*]u64, u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64;
                const f1 = try a1.getFn(F, id);
                const f2 = try a2.getFn(F, id);
                const inp = [8]u64{ 1, 2, 3, 4, 5, 6, 7, 8 };
                var out1: [8]u64 = @splat(0);
                var out2: [8]u64 = @splat(0);
                try testing.expectEqual(f1(&inp, &out1, 2, 0xaa, 0xbb), f2(&inp, &out2, 2, 0xaa, 0xbb));
                try testing.expectEqual(out1, out2);
            }
        }
    }
}

test "x86 AVX2 YMM regression: wide vmul_u64x2, 64-bit vsari, negative disp, and narrow u16 addr" {
    const a = testing.allocator;
    const host = @import("builtin");
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };
    // 3. Wide `vmul_u64x2` and wide 64-bit `vsari` emit 256-bit `vpshufd ymm` and pass `regalloc_check` + JIT.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "wide_mul64_sar64", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const pc = try b.param(2);
        const a0 = try b.load128(.u64x2, pa, 0);
        const a1 = try b.load128(.u64x2, pa, 16);
        const b0 = try b.load128(.u64x2, pb, 0);
        const b1 = try b.load128(.u64x2, pb, 16);
        const m0 = try b.v128(.vmul_u64x2, a0, b0);
        const m1 = try b.v128(.vmul_u64x2, a1, b1);
        const s0 = try b.turned(.vsari, m0, .{ .width = 64, .by = 17 });
        const s1 = try b.turned(.vsari, m1, .{ .width = 64, .by = 17 });
        try b.store128(pc, s0, 0);
        try b.store128(pc, s1, 16);
        try b.ret(NONE);
        const id = try m.addFunction(a, try b.finish());

        var img = try x86.compileModuleFor(a, &m, .native, avx2_cpu);
        defer img.deinit(a);
        const st = inspectAvx2(img.functionBytes(id));
        try testing.expectEqual(@as(usize, 2), st.loads_256);
        try testing.expectEqual(@as(usize, 1), st.stores_256);
        try testing.expectEqual(true, st.vzeroupper_before_all_exits);
        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var arena = try @import("../jit.zig").JitArena.load(a, &img);
                defer arena.deinit();
                const f = try arena.getFn(
                    *const fn ([*]const u64, [*]const u64, [*]u64) callconv(.{ .x86_64_sysv = .{} }) void,
                    id,
                );
                const xs = [4]u64{ 0x1_0000_0003, 0xffff_ffff_ffff_fff5, 0x8000_0000_0000_0001, 0x1234_5678_9abc_def0 };
                const ys = [4]u64{ 0x2_0000_0007, 3, 5, 0x0fed_cba9_8765_4321 };
                var got: [4]u64 = @splat(0);
                f(&xs, &ys, &got);
                for (0..4) |lane| {
                    const prod: i64 = @bitCast(xs[lane] *% ys[lane]);
                    const want: u64 = @bitCast(prod >> 17);
                    try testing.expectEqual(want, got[lane]);
                }
            }
        }
    }

    // 4. Negative displacement vector load/store folds cleanly; narrow `.u16` add must NOT fold past truncation.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "neg_disp_vec", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src_end = try b.param(0);
        const dst_end = try b.param(1);
        const minus32 = try b.constU64(@bitCast(@as(i64, -32)));
        const src = try b.add(src_end, minus32);
        const dst = try b.add(dst_end, minus32);
        const v0 = try b.load128(.u64x2, src, 0);
        const v1 = try b.load128(.u64x2, src, 16);
        try b.store128(dst, v0, 0);
        try b.store128(dst, v1, 16);
        try b.ret(NONE);
        const id = try m.addFunction(a, try b.finish());

        var img = try x86.compileModuleFor(a, &m, .native, avx2_cpu);
        defer img.deinit(a);
        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var arena = try @import("../jit.zig").JitArena.load(a, &img);
                defer arena.deinit();
                const f = try arena.getFn(*const fn ([*]const u64, [*]u64) callconv(.{ .x86_64_sysv = .{} }) void, id);
                const src_arr = [4]u64{ 101, 202, 303, 404 };
                var dst_arr: [4]u64 = @splat(0);
                f(src_arr[0..].ptr + 4, dst_arr[0..].ptr + 4);
                try testing.expectEqual(src_arr, dst_arr);
            }
        }

        // Narrow `.u16` add must NOT fold into vector `[base + disp]` (would skip 16-bit wrap).
        var nm: ssa.Module = .{};
        defer nm.deinit(a);
        var nb = try ssa.SsaBuilder.init(a, "narrow_u16_vec_addr", &.{.u16}, .void);
        defer nb.deinit();
        nb.switchToBlock(try nb.createBlock());
        const base16 = try nb.param(0);
        const off16 = try nb.constTyped(.u16, 0x20);
        const wrapped = try nb.binop(.add, .u16, base16, off16);
        const dst16 = try nb.stackAlloc(16, 16);
        _ = try nb.vector(.vload128, wrapped, NONE, dst16);
        try nb.ret(NONE);
        const nid = try nm.addFunction(a, try nb.finish());
        var nimg = try x86.compileModuleFor(a, &nm, .native, .{});
        defer nimg.deinit(a);
        const ncode = nimg.functionBytes(nid);
        const ndec = decode.Decoder{ .code = ncode };
        var npos: u32 = 0;
        var saw_zero_disp_load = false;
        while (npos < ncode.len) {
            const ns = ndec.decode(npos) orelse unreachable;
            if (ns.kind == .load and ns.width == 16 and ns.disp == 0) saw_zero_disp_load = true;
            try testing.expectEqual(false, ns.kind == .load and ns.width == 16 and ns.disp == 0x20);
            npos = ns.next;
        }
        try testing.expectEqual(@as(usize, 0), @as(usize, if (saw_zero_disp_load) 0 else 1));
    }
}

test "x86 AVX2 YMM regression: validation, AArch64 rejection, CFG vzeroupper, and regalloc_check mutations" {
    const a = testing.allocator;
    // 5. Validation rejects undersized 16B stack_alloc on wide ops, wide ops on `.syscall`, and AArch64 rejects wide.
    {
        var b = try ssa.SsaBuilder.init(a, "bad_wide_slot", &.{.ptr}, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const small = try b.stackAlloc(16, 16);
        _ = try b.vector(.vload128, p, NONE, small);
        b.insts.items(.aux)[b.insts.len - 1] |= ssa.VectorOp.wide_flag;
        try b.ret(NONE);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expectError(error.TypeMismatch, ssa.validateFunc(a, &f, null));

        var m_arm: ssa.Module = .{};
        defer m_arm.deinit(a);
        var ab = try ssa.SsaBuilder.init(a, "wide_for_arm", &.{.ptr}, .void);
        defer ab.deinit();
        ab.switchToBlock(try ab.createBlock());
        const ap = try ab.param(0);
        const big = try ab.stackAlloc(32, 16);
        _ = try ab.vector(.vload128, ap, NONE, big);
        ab.insts.items(.aux)[ab.insts.len - 1] |= ssa.VectorOp.wide_flag;
        try ab.ret(NONE);
        _ = try m_arm.addFunction(a, try ab.finish());
        const arm64 = @import("../aarch64.zig");
        try testing.expectError(error.UnsupportedOp, arm64.compileModule(a, &m_arm, .native, .{}));
    }

    // 6. CFG-aware `inspectAvx2` catches a branch that skips `vzeroupper` before a shared `ret`.
    {
        // vmovdqa ymm4, ymm5 (5B) | test rdi, rdi (3B) | je +3 (2B -> ret) | vzeroupper (3B) | ret (1B)
        const bad_cfg = "\xc4\xe1\x7d\x6f\xe5\x48\x85\xff\x74\x03\xc5\xf8\x77\xc3";
        try testing.expect(!inspectAvx2(bad_cfg).vzeroupper_before_all_exits);
        // Same with vzeroupper before the branch -> both paths clean.
        const good_cfg = "\xc4\xe1\x7d\x6f\xe5\xc5\xf8\x77\x48\x85\xff\x74\x00\xc3";
        try testing.expect(inspectAvx2(good_cfg).vzeroupper_before_all_exits);
    }

    // 7. `regalloc_check` rejects (a) mutating a 256-bit `vmovdqa ymm` move into 128-bit `vmovdqa xmm`
    //    and (b) inserting `vzeroupper` between a 256-bit definition and its 256-bit store.
    {
        const checker = @import("../regalloc_check.zig");
        const MutateWitness = struct {
            a: Allocator,
            checked_narrow: bool = false,
            checked_vzero: bool = false,
            checked_narrow_store: bool = false,
            witness: decode.Witness = .{ .see = see },

            fn see(w: *decode.Witness, in: checker.Input, isa: decode.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(self.a);
                defer arena.deinit();
                const tmp = arena.allocator();
                const code = isa.code;
                // (a) Find `vmovdqa ymm, ymm` (`c4 e1 7d 6f ...` or `c5 fd/7d 6f ...`) and downgrade L=1 -> L=0.
                var pos: u32 = 0;
                while (pos < code.len) {
                    const s = isa.decode(pos) orelse break;
                    const inst = code[pos..s.next];
                    const is_c5 = inst.len == 4 and inst[0] == 0xc5 and (inst[1] & 0x7f) == 0x7d and inst[2] == 0x6f;
                    const is_c4 = inst.len == 5 and inst[0] == 0xc4 and (inst[1] & 0x1f) == 1 and inst[2] == 0x7d and
                        inst[3] == 0x6f;
                    if (is_c5 or is_c4) {
                        const mutated = tmp.dupe(u8, code) catch unreachable;
                        const l_idx: usize = if (is_c5) 1 else 2;
                        mutated[pos + l_idx] &= ~@as(u8, 4);
                        const err = checker.For(decode.Decoder).prove(tmp, in, .{ .code = mutated });
                        if (err) |_| unreachable else |e| assert(e == error.WrongAllocation);
                        self.checked_narrow = true;
                        break;
                    }
                    pos = s.next;
                }
                // (b) Find `vmovdqu [base], ymm` (`c4 ... 7f ...`) and test both:
                //     - inserting `vzeroupper` right before it, and
                //     - downgrading the store itself from L=1 (`ymm`, 32B) to L=0 (`xmm`, 16B).
                pos = 0;
                while (pos < code.len) {
                    const s = isa.decode(pos) orelse break;
                    if (s.kind == .store and s.width == 32) {
                        var mutated: ArrayList(u8) = .empty;
                        mutated.appendSlice(tmp, code[0..pos]) catch unreachable;
                        mutated.appendSlice(tmp, "\xc5\xf8\x77") catch unreachable;
                        mutated.appendSlice(tmp, code[pos..]) catch unreachable;
                        const marks = tmp.dupe(checker.Mark, in.marks) catch unreachable;
                        for (marks) |*mk| {
                            if (mk.pos > pos) mk.pos += 3;
                        }
                        var min = in;
                        min.marks = marks;
                        min.body_end = in.body_end + 3;
                        min.end = in.end + 3;
                        const err = checker.For(decode.Decoder).prove(tmp, min, .{ .code = mutated.items });
                        if (err) |_| unreachable else |e| assert(e == error.WrongAllocation);
                        self.checked_vzero = true;

                        const narrowed_store = tmp.dupe(u8, code) catch unreachable;
                        const l_idx: usize = if (narrowed_store[pos] == 0xc5) 1 else blk: {
                            assert(narrowed_store[pos] == 0xc4);
                            break :blk 2;
                        };
                        assert((narrowed_store[pos + l_idx] & 4) != 0);
                        narrowed_store[pos + l_idx] &= ~@as(u8, 4);
                        const err2 = checker.For(decode.Decoder).prove(tmp, in, .{ .code = narrowed_store });
                        if (err2) |_| unreachable else |e| assert(e == error.WrongAllocation);
                        self.checked_narrow_store = true;
                        break;
                    }
                    pos = s.next;
                }
            }
        };

        var mm: ssa.Module = .{};
        defer mm.deinit(a);
        // Keep `s0` live across `s1`'s copy by storing both `s0` and `s1`, forcing a real `vmovdqa ymm5, ymm4`.
        var fb = try ssa.SsaBuilder.init(a, "mut_wide", &.{ .ptr, .ptr, .ptr }, .void);
        defer fb.deinit();
        fb.switchToBlock(try fb.createBlock());
        const p = try fb.param(0);
        const q = try fb.param(1);
        const r = try fb.param(2);
        const s0 = try fb.stackAlloc(32, 16);
        const s1 = try fb.stackAlloc(32, 16);
        _ = try fb.vector(.vload128, p, NONE, s0);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide_flag;
        _ = try fb.vector(.vload128, s0, NONE, s1);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide_flag;
        _ = try fb.vector(.vstore128, s1, q, NONE);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide_flag;
        _ = try fb.vector(.vstore128, s0, r, NONE);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide_flag;
        try fb.ret(NONE);
        _ = try mm.addFunction(a, try fb.finish());

        var mw = MutateWitness{ .a = a };
        decode.witness = &mw.witness;
        defer decode.witness = null;
        var mimg = try x86.compileModuleFor(a, &mm, .native, .{ .avx = true, .avx2 = true });
        defer mimg.deinit(a);
        try testing.expect(mw.checked_narrow);
        try testing.expect(mw.checked_vzero);
        try testing.expect(mw.checked_narrow_store);
    }
}

test "x86 AVX2 YMM regression: Win64 callee-saved XMM6..XMM15 preservation under high YMM pressure" {
    const a = testing.allocator;
    const host = @import("builtin");
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };
    // 8. Direct Win64 `xmm6..xmm15` sentinel preservation check under high YMM pressure (x86-64 AVX2 host).
    if (comptime host.cpu.arch == .x86_64) {
        if (CpuFeatures.native().avx2) {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            var b = try ssa.SsaBuilder.init(a, "win64_pressure", &.{ .ptr, .u64 }, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const head = try b.createBlock();
            const exit = try b.createBlock();
            b.switchToBlock(entry);
            const ptr = try b.param(0);
            const iters = try b.binop(.lsr, .u64, try b.param(1), try b.constU64(5));
            const zero = try b.v128(.vsplat64, try b.constU64(0), NONE);
            try b.declareVar(0, .u64);
            try b.writeVar(0, entry, try b.constU64(0));
            // Eight loop-carried 256-bit accumulators (16 v128 phis) force Win64 allocation of xmm6..xmm11+.
            for (0..8) |k| {
                try b.declareVar(@intCast(1 + 2 * k), .u64x2);
                try b.declareVar(@intCast(2 + 2 * k), .u64x2);
                try b.writeVar(@intCast(1 + 2 * k), entry, zero);
                try b.writeVar(@intCast(2 + 2 * k), entry, zero);
            }
            try b.branch(try b.cmp(.cmp_ult, try b.constU64(0), iters), head, exit);
            b.switchToBlock(head);
            const idx = try b.readVar(0, head);
            const base = try b.gep(ptr, idx, 256);
            for (0..8) |k| {
                const off: u32 = @intCast(k * 32);
                const cur_lo = try b.readVar(@intCast(1 + 2 * k), head);
                const cur_hi = try b.readVar(@intCast(2 + 2 * k), head);
                const ld_lo = try b.load128(.u64x2, base, off);
                const ld_hi = try b.load128(.u64x2, base, off + 16);
                try b.writeVar(@intCast(1 + 2 * k), head, try b.v128(.vadd_u64x2, cur_lo, ld_lo));
                try b.writeVar(@intCast(2 + 2 * k), head, try b.v128(.vadd_u64x2, cur_hi, ld_hi));
            }
            const next_idx = try b.add(idx, try b.constU64(1));
            try b.writeVar(0, head, next_idx);
            try b.branch(try b.cmp(.cmp_ult, next_idx, iters), head, exit);
            try b.sealBlock(head);
            b.switchToBlock(exit);
            try b.sealBlock(exit);
            var acc_lo = try b.readVar(1, exit);
            var acc_hi = try b.readVar(2, exit);
            for (1..8) |k| {
                acc_lo = try b.v128(.vadd_u64x2, acc_lo, try b.readVar(@intCast(1 + 2 * k), exit));
                acc_hi = try b.v128(.vadd_u64x2, acc_hi, try b.readVar(@intCast(2 + 2 * k), exit));
            }
            const sum_v = try b.v128(.vadd_u64x2, acc_lo, acc_hi);
            try b.ret(try b.v128(.vsum_u64x2, sum_v, NONE));
            const id = try m.addFunction(a, try b.finish());

            var img = try x86.compileModuleFor(a, &m, .native_windows, avx2_cpu);
            defer img.deinit(a);
            var arena = try @import("../jit.zig").JitArena.load(a, &img);
            defer arena.deinit();
            const fn_ptr = try arena.getFn(*const fn ([*]const u64, u64) callconv(.{ .x86_64_win = .{} }) u64, id);

            var data: [64]u64 = undefined;
            var want: u64 = 0;
            for (&data, 0..) |*slot, k| {
                slot.* = @as(u64, k) *% 17 +% 3;
                want +%= slot.*;
            }
            // Confirm the Win64 function actually allocates high YMM registers (xmm6..xmm13 saves in prologue).
            const wcode = img.functionBytes(id);
            const wdec = decode.Decoder{ .code = wcode };
            var wpos: u32 = 0;
            var saved_xmm_mask: u16 = 0;
            while (wpos < wcode.len) {
                const ws = wdec.decode(wpos) orelse unreachable;
                if (ws.kind == .store and ws.width == 16 and ws.a >= 32 + 6 and ws.a < 32 + 16) {
                    saved_xmm_mask |= @as(u16, 1) << @intCast(ws.a - 32);
                }
                wpos = ws.next;
            }
            try testing.expect(@popCount(saved_xmm_mask) >= 6);

            var fx: [512]u8 align(16) = @splat(0);
            asm volatile ("fxsave64 0(%%rax)"
                :
                : [p] "{rax}" (&fx),
                : .{ .memory = true });
            var want_sentinels: [10][2]u64 = undefined;
            for (&want_sentinels, 0..) |*s, k| {
                const r: u64 = 6 + k;
                s.* = .{ 0x1111_2222_3333_0000 | r, 0xaaaa_bbbb_cccc_0000 | r };
                const off = 160 + (6 + k) * 16;
                mem.writeInt(u64, fx[off..][0..8], s.*[0], .little);
                mem.writeInt(u64, fx[off + 8 ..][0..8], s.*[1], .little);
            }
            const got = asm volatile (
                \\fxrstor64 0(%%r15)
                \\movq %%r12, %%rcx
                \\movq %%r13, %%rdx
                \\pushq %%r14
                \\movq %%rsp, %%r14
                \\andq $-16, %%rsp
                \\subq $32, %%rsp
                \\callq *%%rbx
                \\movq %%r14, %%rsp
                \\popq %%r14
                \\fxsave64 0(%%r15)
                : [ret] "={rax}" (-> u64),
                : [target] "{rbx}" (fn_ptr),
                  [arg0] "{r12}" (&data),
                  [arg1] "{r13}" (@as(u64, data.len)),
                  [sptr] "{r15}" (&fx),
                : .{
                  .rcx = true,
                  .rdx = true,
                  .r8 = true,
                  .r9 = true,
                  .r10 = true,
                  .r11 = true,
                  .xmm0 = true,
                  .xmm1 = true,
                  .xmm2 = true,
                  .xmm3 = true,
                  .xmm4 = true,
                  .xmm5 = true,
                  .xmm6 = true,
                  .xmm7 = true,
                  .xmm8 = true,
                  .xmm9 = true,
                  .xmm10 = true,
                  .xmm11 = true,
                  .xmm12 = true,
                  .xmm13 = true,
                  .xmm14 = true,
                  .xmm15 = true,
                  .cc = true,
                  .memory = true,
                });
            try testing.expectEqual(want, got);
            for (want_sentinels, 0..) |s, k| {
                const off = 160 + (6 + k) * 16;
                try testing.expectEqual(s[0], mem.readInt(u64, fx[off..][0..8], .little));
                try testing.expectEqual(s[1], mem.readInt(u64, fx[off + 8 ..][0..8], .little));
            }
        }
    }
}

const avx512_full_cpu: CpuFeatures = .{
    .avx = true,
    .avx2 = true,
    .fma = true,
    .bmi1 = true,
    .avx512f = true,
    .avx512bw = true,
    .avx512dq = true,
    .avx512vl = true,
};

fn hostHasAvx512Full() bool {
    const h = CpuFeatures.native();
    return h.avx and h.avx2 and h.fma and h.bmi1 and h.avx512f and h.avx512bw and h.avx512dq and h.avx512vl;
}

test "x86 AVX-512 ZMM quads array_sum and clamp_loop into 512-bit ops with parity and vzeroupper" {
    const a = testing.allocator;
    const host = @import("builtin");
    const opt = @import("../../ir/opt.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. array_sum (u64): 4x v128 accumulators + 8x load128 from loop_lanes widen into 512-bit ZMM.
    const sum_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "array_sum_zmm", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const n = try b.param(1);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const idx = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, idx, n), body, exit);
        b.switchToBlock(body);
        const elem = try b.load64(try b.gep(ptr, idx, 8), 0);
        try b.writeVar(1, body, try b.add(acc, elem));
        try b.writeVar(0, body, try b.add(idx, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(acc);
        const id = try m.addFunction(a, try b.finish());
        try testing.expect(try opt.testing.loop_lanes.run(a, &m.functions.items[id], a));
        break :blk id;
    };

    // 2. clamp_loop (u32): 4x v128 loads, two clamped selects (folded to vpternlogq), and 4x stores widen to 512-bit
    //    ZMM.
    const clamp_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "clamp_loop_zmm", &.{ .ptr, .u64, .u64, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const n = try b.param(1);
        const mask32 = try b.constU64(0xffff_ffff);
        const lo = try b.binop(.bit_and, .u64, try b.param(2), mask32);
        const hi = try b.binop(.bit_and, .u64, try b.param(3), mask32);
        try b.declareVar(0, .u64);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const idx = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, idx, n), body, exit);
        b.switchToBlock(body);
        const addr = try b.gep(ptr, idx, 4);
        const raw = try b.load32(addr, 0);
        const above_lo = try b.select(.u64, try b.cmp(.cmp_ult, raw, lo), lo, raw);
        const clamped = try b.select(.u64, try b.cmp(.cmp_ult, hi, above_lo), hi, above_lo);
        try b.store32(addr, clamped, 0);
        try b.writeVar(0, body, try b.add(idx, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(NONE);
        const id = try m.addFunction(a, try b.finish());
        try testing.expect(try opt.testing.loop_lanes.run(a, &m.functions.items[id], a));
        break :blk id;
    };
    _ = try opt.optimizeModule(a, &m);

    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };
    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        var sse_img = try x86.compileModuleFor(a, &m, mode, .{});
        defer sse_img.deinit(a);
        var avx2_img = try x86.compileModuleFor(a, &m, mode, avx2_cpu);
        defer avx2_img.deinit(a);
        var zmm_img = try x86.compileModuleFor(a, &m, mode, avx512_full_cpu);
        defer zmm_img.deinit(a);

        // array_sum: SSE2 has 0 wide, AVX2 has 256-bit only, AVX-512 has 512-bit ZMM loads/vpaddq/vextract64x4.
        const sum_sse = inspectAvx2(sse_img.functionBytes(sum_id));
        const sum_avx2 = inspectAvx2(avx2_img.functionBytes(sum_id));
        const sum_zmm = inspectAvx2(zmm_img.functionBytes(sum_id));
        try testing.expectEqual(@as(usize, 0), sum_sse.vex_l1_total + sum_sse.evex_256_total + sum_sse.evex_512_total);
        try testing.expect(sum_avx2.loads_256 >= 4);
        try testing.expect(sum_avx2.vpaddq_256 >= 4);
        try testing.expectEqual(@as(usize, 0), sum_avx2.loads_512);
        try testing.expect(sum_zmm.loads_512 >= 2);
        try testing.expect(sum_zmm.vpaddq_512 >= 2);
        try testing.expect(sum_zmm.vextract64x4 >= 1);
        try testing.expect(sum_zmm.vzeroupper >= 1);
        try testing.expect(sum_zmm.vzeroupper_before_all_exits);

        // clamp_loop: AVX-512 widens to 512-bit loads, stores, opmask compares, vpmovm2d, and vpternlogq picks.
        const clamp_avx2 = inspectAvx2(avx2_img.functionBytes(clamp_id));
        const clamp_zmm = inspectAvx2(zmm_img.functionBytes(clamp_id));
        try testing.expectEqual(@as(usize, 0), clamp_avx2.loads_512);
        try testing.expect(clamp_zmm.loads_512 >= 1);
        try testing.expect(clamp_zmm.stores_512 >= 1);
        try testing.expect(clamp_zmm.vpcmp_k_512 >= 2);
        try testing.expect(clamp_zmm.vpmovm2_512 >= 2);
        try testing.expect(clamp_zmm.vpternlog_512 >= 2);
        try testing.expect(clamp_zmm.vzeroupper >= 1);
        try testing.expect(clamp_zmm.vzeroupper_before_all_exits);

        if (comptime host.cpu.arch == .x86_64) {
            if (hostHasAvx512Full()) {
                const cc: std.builtin.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var sse_jit = try @import("../jit.zig").JitArena.load(a, &sse_img);
                defer sse_jit.deinit();
                var avx2_jit = try @import("../jit.zig").JitArena.load(a, &avx2_img);
                defer avx2_jit.deinit();
                var zmm_jit = try @import("../jit.zig").JitArena.load(a, &zmm_img);
                defer zmm_jit.deinit();
                const sum_sse_fn = try sse_jit.getFn(*const fn ([*]const u64, u64) callconv(cc) u64, sum_id);
                const sum_avx2_fn = try avx2_jit.getFn(*const fn ([*]const u64, u64) callconv(cc) u64, sum_id);
                const sum_zmm_fn = try zmm_jit.getFn(*const fn ([*]const u64, u64) callconv(cc) u64, sum_id);
                const clamp_sse_fn = try sse_jit.getFn(*const fn ([*]u32, u64, u64, u64) callconv(cc) void, clamp_id);
                const clamp_avx2_fn = try avx2_jit.getFn(*const fn ([*]u32, u64, u64, u64) callconv(cc) void, clamp_id);
                const clamp_zmm_fn = try zmm_jit.getFn(*const fn ([*]u32, u64, u64, u64) callconv(cc) void, clamp_id);

                var u64_buf: [257]u64 = undefined;
                for (&u64_buf, 0..) |*slot, k| slot.* = @as(u64, k) *% 0x9e37_79b9_7f4a_7c15 +% 13;
                for ([_]usize{ 0, 1, 7, 8, 15, 16, 31, 32, 63, 64, 129, 257 }) |n| {
                    var want: u64 = 0;
                    for (u64_buf[0..n]) |v| want +%= v;
                    try testing.expectEqual(want, sum_sse_fn(&u64_buf, n));
                    try testing.expectEqual(want, sum_avx2_fn(&u64_buf, n));
                    try testing.expectEqual(want, sum_zmm_fn(&u64_buf, n));
                }

                const lo_u: u32 = 50;
                const hi_u: u32 = 220;
                for ([_]usize{ 0, 1, 3, 4, 15, 16, 17, 31, 32, 63, 64, 131 }) |n| {
                    var ref_buf: [131]u32 = undefined;
                    var avx2_buf: [131]u32 = undefined;
                    var zmm_buf: [131]u32 = undefined;
                    for (0..n) |k| {
                        const bits: u32 = @intCast((k * 13) % 350);
                        ref_buf[k] = bits;
                        avx2_buf[k] = bits;
                        zmm_buf[k] = bits;
                    }
                    clamp_sse_fn(&ref_buf, n, lo_u, hi_u);
                    clamp_avx2_fn(&avx2_buf, n, lo_u, hi_u);
                    clamp_zmm_fn(&zmm_buf, n, lo_u, hi_u);
                    try testing.expectEqualSlices(u32, ref_buf[0..n], avx2_buf[0..n]);
                    try testing.expectEqualSlices(u32, ref_buf[0..n], zmm_buf[0..n]);
                }
            }
        }
    }
}

test "x86 AVX-512 ZMM covers dot_f64, FMA, vector ops, calls, Win64 XMM6..15, and verifier checks" {
    const a = testing.allocator;
    const host = @import("builtin");
    const opt = @import("../../ir/opt.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const callee_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "zmm_callee", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(7)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 1a. dot_f64: 4x v128 f64 lanes widen to 512-bit vmulpd + vaddpd + vextract64x4.
    const dot_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "dot_f64_zmm", &.{ .ptr, .ptr, .u64 }, .f64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const pa = try b.param(0);
        const pb = try b.param(1);
        const n8 = try b.param(2);
        const zero = try b.v128(.vsplat64, try b.constU64(0), NONE);
        try b.declareVar(0, .u64);
        try b.writeVar(0, entry, try b.constU64(0));
        for (0..4) |k| {
            try b.declareVar(@intCast(1 + k), .f64x2);
            try b.writeVar(@intCast(1 + k), entry, zero);
        }
        try b.branch(try b.cmp(.cmp_ult, try b.constU64(0), n8), head, exit);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const off_a = try b.gep(pa, i, 64);
        const off_b = try b.gep(pb, i, 64);
        for (0..4) |k| {
            const acc = try b.readVar(@intCast(1 + k), head);
            const ak = try b.load128(.f64x2, off_a, @intCast(k * 16));
            const bk = try b.load128(.f64x2, off_b, @intCast(k * 16));
            const pk = try b.v128(.vmul_f64x2, ak, bk);
            try b.writeVar(@intCast(1 + k), head, try b.v128(.vadd_f64x2, acc, pk));
        }
        const next_i = try b.add(i, try b.constU64(1));
        try b.writeVar(0, head, next_i);
        try b.branch(try b.cmp(.cmp_ult, next_i, n8), head, exit);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        const s01 = try b.v128(.vadd_f64x2, try b.readVar(1, exit), try b.readVar(2, exit));
        const s23 = try b.v128(.vadd_f64x2, try b.readVar(3, exit), try b.readVar(4, exit));
        const sum_v = try b.v128(.vadd_f64x2, s01, s23);
        try b.ret(try b.v128(.vsum_f64x2, sum_v, NONE));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 1b. dot_f64_fma: explicit 512-bit vmla_f64x2 lowers to vfmadd231pd zmm + vextract64x4 + vextracti128.
    var fm: ssa.Module = .{};
    defer fm.deinit(a);
    const dot_fma_id = blk: {
        var fb = try ssa.SsaBuilder.init(a, "dot_f64_fma_zmm", &.{ .ptr, .ptr, .u64 }, .f64);
        defer fb.deinit();
        const fe = try fb.createBlock();
        const fh = try fb.createBlock();
        const fx = try fb.createBlock();
        fb.switchToBlock(fe);
        const fpa = try fb.param(0);
        const fpb = try fb.param(1);
        const fn8 = try fb.param(2);
        const facc = try fb.stackAlloc(64, 16);
        const fa_tmp = try fb.stackAlloc(64, 16);
        const fb_tmp = try fb.stackAlloc(64, 16);
        const flo256 = try fb.stackAlloc(32, 16);
        const fhi256 = try fb.stackAlloc(32, 16);
        const fsum256 = try fb.stackAlloc(32, 16);
        const flo128 = try fb.stackAlloc(16, 16);
        const fhi128 = try fb.stackAlloc(16, 16);
        const fsum128 = try fb.stackAlloc(16, 16);
        const fzero = try fb.constU64(0);
        _ = try fb.vector(.vsplat64, fzero, NONE, facc);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide512_flag;
        try fb.declareVar(0, .u64);
        try fb.writeVar(0, fe, try fb.constU64(0));
        try fb.branch(try fb.cmp(.cmp_ult, try fb.constU64(0), fn8), fh, fx);
        fb.switchToBlock(fh);
        const fi = try fb.readVar(0, fh);
        const foff_a = try fb.gep(fpa, fi, 64);
        const foff_b = try fb.gep(fpb, fi, 64);
        _ = try fb.vector(.vload128, foff_a, NONE, fa_tmp);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide512_flag;
        _ = try fb.vector(.vload128, foff_b, NONE, fb_tmp);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide512_flag;
        _ = try fb.vector(.vmla_f64x2, fa_tmp, fb_tmp, facc);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide512_flag;
        const fnext = try fb.add(fi, try fb.constU64(1));
        try fb.writeVar(0, fh, fnext);
        try fb.branch(try fb.cmp(.cmp_ult, fnext, fn8), fh, fx);
        try fb.sealBlock(fh);
        fb.switchToBlock(fx);
        try fb.sealBlock(fx);
        _ = try fb.vector(.vlo256, facc, NONE, flo256);
        _ = try fb.vector(.vhi256, facc, NONE, fhi256);
        _ = try fb.vector(.vadd_f64x2, flo256, fhi256, fsum256);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide_flag;
        _ = try fb.vector(.vlo128, fsum256, NONE, flo128);
        _ = try fb.vector(.vhi128, fsum256, NONE, fhi128);
        _ = try fb.vector(.vadd_f64x2, flo128, fhi128, fsum128);
        try fb.ret(try fb.vector(.vsum_f64x2, fsum128, NONE, NONE));
        break :blk try fm.addFunction(a, try fb.finish());
    };

    // 2. Vector ops at 512-bit: vpmullq, vpmulld, vprold, vpsraq, vpandn, veq_i32x4, vmul_u8x16, 64B stores.
    const ops_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "zmm_ops", &.{ .ptr, .ptr, .ptr, .u64 }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const dst = try b.param(2);
        const sh = try b.param(3);
        const s64 = try b.v128(.vsplat64, sh, NONE);
        var a_v: [4]Id = undefined;
        var b_v: [4]Id = undefined;
        for (0..4) |k| {
            a_v[k] = try b.load128(.u64x2, pa, @intCast(k * 16));
            b_v[k] = try b.load128(.u64x2, pb, @intCast(k * 16));
        }
        var mixed: [4]Id = undefined;
        for (0..4) |k| {
            const m64 = try b.v128(.vmul_u64x2, a_v[k], b_v[k]);
            const m32 = try b.v128(.vmul_u32x4, m64, b_v[k]);
            const rot = try b.turned(.vroli, m32, .{ .width = 32, .by = 7 });
            const sra = try b.v128(.vshr_i64x2, rot, s64);
            const eq = try b.v128(.veq_u32x4, sra, b_v[k]);
            const m8 = try b.v128(.vmul_u8x16, a_v[k], b_v[k]);
            mixed[k] = try b.v128(.vor128, try b.v128(.vxor128, sra, m8), eq);
        }
        for (0..4) |k| try b.store128(dst, mixed[k], @intCast(k * 16));
        try b.ret(NONE);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. 512-bit ZMM live across direct call, indirect call, and tail call.
    const calls_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "zmm_calls", &.{ .ptr, .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        const fp = try b.param(2);
        const x = try b.param(3);
        var v: [4]Id = undefined;
        for (0..4) |k| v[k] = try b.load128(.u64x2, src, @intCast(k * 16));
        const r1 = try b.call(callee_id, .u64, &.{x});
        const r2 = try b.callIndirect(fp, .u64, &.{r1});
        var w: [4]Id = undefined;
        for (0..4) |k| w[k] = try b.load128(.u64x2, src, @intCast(k * 16));
        for (0..4) |k| {
            const added = try b.v128(.vadd_u64x2, v[k], w[k]);
            try b.store128(dst, added, @intCast(k * 16));
        }
        const tail = try b.call(callee_id, .u64, &.{r2});
        try b.tailRet(tail);
        break :blk try m.addFunction(a, try b.finish());
    };
    _ = try opt.optimizeModule(a, &m);

    const avx512_nofma: CpuFeatures = .{
        .avx = true,
        .avx2 = true,
        .avx512f = true,
        .avx512bw = true,
        .avx512dq = true,
        .avx512vl = true,
    };
    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        var sse_img = try x86.compileModuleFor(a, &m, mode, .{});
        defer sse_img.deinit(a);
        var nofma_img = try x86.compileModuleFor(a, &m, mode, avx512_nofma);
        defer nofma_img.deinit(a);
        var fma_img = try x86.compileModuleFor(a, &m, mode, avx512_full_cpu);
        defer fma_img.deinit(a);
        var dot_fma_img = try x86.compileModuleFor(a, &fm, mode, avx512_full_cpu);
        defer dot_fma_img.deinit(a);

        const dot_nofma = inspectAvx2(nofma_img.functionBytes(dot_id));
        const dot_fma = inspectAvx2(dot_fma_img.functionBytes(dot_fma_id));
        try testing.expect(dot_nofma.vmulpd_512 >= 1);
        try testing.expect(dot_nofma.vaddpd_512 >= 1);
        try testing.expectEqual(@as(usize, 0), dot_nofma.vfmadd231pd_512);
        try testing.expect(dot_nofma.vextract64x4 >= 1);
        try testing.expect(dot_nofma.vzeroupper_before_all_exits);
        try testing.expect(dot_fma.vfmadd231pd_512 >= 1);
        try testing.expect(dot_fma.vextract64x4 >= 1);
        try testing.expect(dot_fma.vzeroupper_before_all_exits);

        const ops_stats = inspectAvx2(fma_img.functionBytes(ops_id));
        try testing.expect(ops_stats.loads_512 >= 2);
        try testing.expect(ops_stats.stores_512 >= 1);
        try testing.expect(ops_stats.vpmullq_512 >= 1);
        try testing.expect(ops_stats.vpmulld_512 >= 1);
        try testing.expect(ops_stats.vpcmp_k_512 >= 1);
        try testing.expect(ops_stats.vpmovm2_512 >= 1);
        try testing.expect(ops_stats.vzeroupper_before_all_exits);

        const calls_stats = inspectAvx2(fma_img.functionBytes(calls_id));
        try testing.expect(calls_stats.loads_512 >= 2);
        try testing.expect(calls_stats.stores_512 >= 1);
        // First call needs vzeroupper; second consecutive call is already clean; tail call after ZMM ops needs
        // vzeroupper.
        try testing.expectEqual(@as(usize, 2), calls_stats.vzeroupper);
        try testing.expect(calls_stats.vzeroupper_before_all_exits);

        if (comptime host.cpu.arch == .x86_64) {
            if (hostHasAvx512Full()) {
                const cc: std.builtin.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var sse_jit = try @import("../jit.zig").JitArena.load(a, &sse_img);
                defer sse_jit.deinit();
                var nofma_jit = try @import("../jit.zig").JitArena.load(a, &nofma_img);
                defer nofma_jit.deinit();
                var fma_jit = try @import("../jit.zig").JitArena.load(a, &fma_img);
                defer fma_jit.deinit();
                var dot_fma_jit = try @import("../jit.zig").JitArena.load(a, &dot_fma_img);
                defer dot_fma_jit.deinit();

                const dot_sse_fn = try sse_jit.getFn(
                    *const fn ([*]const f64, [*]const f64, u64) callconv(cc) f64,
                    dot_id,
                );
                const dot_nofma_fn = try nofma_jit.getFn(
                    *const fn ([*]const f64, [*]const f64, u64) callconv(cc) f64,
                    dot_id,
                );
                const dot_fma_fn = try dot_fma_jit.getFn(
                    *const fn ([*]const f64, [*]const f64, u64) callconv(cc) f64,
                    dot_fma_id,
                );
                var fa: [64]f64 = undefined;
                var fb: [64]f64 = undefined;
                for (0..fa.len) |k| {
                    fa[k] = @floatFromInt(@as(i32, @intCast(k % 9)) - 4);
                    fb[k] = @floatFromInt(@as(i32, @intCast((k * 3) % 7)) - 3);
                }
                for ([_]usize{ 0, 1, 2, 4, 8 }) |n8| {
                    const want = dot_sse_fn(&fa, &fb, n8);
                    try testing.expectEqual(want, dot_nofma_fn(&fa, &fb, n8));
                    try testing.expectEqual(want, dot_fma_fn(&fa, &fb, n8));
                }

                const ops_sse_fn = try sse_jit.getFn(
                    *const fn ([*]const u64, [*]const u64, [*]u64, u64) callconv(cc) void,
                    ops_id,
                );
                const ops_zmm_fn = try fma_jit.getFn(
                    *const fn ([*]const u64, [*]const u64, [*]u64, u64) callconv(cc) void,
                    ops_id,
                );
                const in_a = [_]u64{
                    0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 0x8000_0001_7fff_fffe, 0x1357_9bdf_2468_ace0,
                    0xdead_beef_cafe_babe, 0x1111_2222_3333_4444, 0x9999_8888_7777_6666, 0x00ff_00ff_ff00_ff00,
                };
                const in_b = [_]u64{
                    0x0000_0003_0000_0005, 0x7fff_0001_8000_0002, 0x0102_0304_0506_0708, 0xf0e0_d0c0_b0a0_9080,
                    0x0011_2233_4455_6677, 0x8899_aabb_ccdd_eeff, 0x5555_5555_aaaa_aaaa, 0x1234_5678_9abc_def0,
                };
                for ([_]u64{ 0, 1, 5, 31, 63 }) |sh| {
                    var ref_out: [8]u64 = @splat(0);
                    var zmm_out: [8]u64 = @splat(0);
                    ops_sse_fn(&in_a, &in_b, &ref_out, sh);
                    ops_zmm_fn(&in_a, &in_b, &zmm_out, sh);
                    try testing.expectEqualSlices(u64, &ref_out, &zmm_out);
                }

                const calls_zmm_fn = try fma_jit.getFn(
                    *const fn ([*]const u64, [*]u64, *const anyopaque, u64) callconv(cc) u64,
                    calls_id,
                );
                const callee_ptr = try fma_jit.getFn(*const fn (u64) callconv(cc) u64, callee_id);
                var call_out: [8]u64 = @splat(0);
                try testing.expectEqual(@as(u64, 100 + 21), calls_zmm_fn(&in_a, &call_out, @ptrCast(callee_ptr), 100));
                for (0..8) |k| try testing.expectEqual(in_a[k] +% in_a[k], call_out[k]);
            }
        }
    }

    // 4. Negative verifier witness tests for 512-bit ZMM width and vzeroupper preservation.
    {
        const checker = @import("../regalloc_check.zig");
        const Mutate512 = struct {
            witness: decode.Witness = .{ .see = run },
            a: Allocator,
            checked_narrow_mov: bool = false,
            checked_narrow_load: bool = false,
            checked_vzero: bool = false,
            checked_narrow_store: bool = false,

            fn run(w: *decode.Witness, in: checker.Input, isa: decode.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(self.a);
                defer arena.deinit();
                const tmp = arena.allocator();
                const code = isa.code;
                var pos: u32 = 0;
                while (pos < code.len) {
                    const s = isa.decode(pos) orelse break;
                    if (s.kind == .load and s.width == 64 and s.rd == 32 and code[pos] == 0x62) {
                        // Downgrade 64B scratch load (`zmm0`) EVEX L'L=2 to 32B L'L=1 feeding a 64B store.
                        const mutated = tmp.dupe(u8, code) catch unreachable;
                        mutated[pos + 3] = (mutated[pos + 3] & ~@as(u8, 0x60)) | 0x20;
                        const err = checker.For(decode.Decoder).prove(tmp, in, .{ .code = mutated });
                        if (err) |_| unreachable else |e| assert(e == error.WrongAllocation);
                        self.checked_narrow_load = true;
                        break;
                    }
                    pos = s.next;
                }
                pos = 0;
                while (pos < code.len) {
                    const s = isa.decode(pos) orelse break;
                    if (s.kind == .move and s.width == 64 and code[pos] == 0x62) {
                        // Downgrade EVEX L'L from 2 (512-bit) to 1 (256-bit): upper 256 bits are lost.
                        const mutated = tmp.dupe(u8, code) catch unreachable;
                        mutated[pos + 3] = (mutated[pos + 3] & ~@as(u8, 0x60)) | 0x20;
                        const err = checker.For(decode.Decoder).prove(tmp, in, .{ .code = mutated });
                        if (err) |_| unreachable else |e| assert(e == error.WrongAllocation);
                        self.checked_narrow_mov = true;
                        break;
                    }
                    pos = s.next;
                }
                pos = 0;
                while (pos < code.len) {
                    const s = isa.decode(pos) orelse break;
                    if (s.kind == .store and s.width == 64 and code[pos] == 0x62) {
                        // (a) Insert vzeroupper right before live 64B store.
                        var mutated: ArrayList(u8) = .empty;
                        mutated.appendSlice(tmp, code[0..pos]) catch unreachable;
                        mutated.appendSlice(tmp, "\xc5\xf8\x77") catch unreachable;
                        mutated.appendSlice(tmp, code[pos..]) catch unreachable;
                        const marks = tmp.dupe(checker.Mark, in.marks) catch unreachable;
                        for (marks) |*mk| {
                            if (mk.pos > pos) {
                                mk.pos += 3;
                            }
                        }
                        var min = in;
                        min.marks = marks;
                        min.body_end = in.body_end + 3;
                        min.end = in.end + 3;
                        const err = checker.For(decode.Decoder).prove(tmp, min, .{ .code = mutated.items });
                        if (err) |_| unreachable else |e| assert(e == error.WrongAllocation);
                        self.checked_vzero = true;

                        // (b) Downgrade 64B store EVEX L'L=2 to 32B L'L=1.
                        const narrowed = tmp.dupe(u8, code) catch unreachable;
                        narrowed[pos + 3] = (narrowed[pos + 3] & ~@as(u8, 0x60)) | 0x20;
                        const err2 = checker.For(decode.Decoder).prove(tmp, in, .{ .code = narrowed });
                        if (err2) |_| unreachable else |e| assert(e == error.WrongAllocation);
                        self.checked_narrow_store = true;
                        break;
                    }
                    pos = s.next;
                }
            }
        };

        var mm: ssa.Module = .{};
        defer mm.deinit(a);
        var fb = try ssa.SsaBuilder.init(a, "mut_wide512", &.{ .ptr, .ptr, .ptr }, .void);
        defer fb.deinit();
        fb.switchToBlock(try fb.createBlock());
        const p = try fb.param(0);
        const q = try fb.param(1);
        const r = try fb.param(2);
        const s0 = try fb.stackAlloc(64, 16);
        const s1 = try fb.stackAlloc(64, 16);
        _ = try fb.vector(.vload128, p, NONE, s0);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide512_flag;
        _ = try fb.vector(.vload128, s0, NONE, s1);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide512_flag;
        _ = try fb.vector(.vstore128, s1, q, NONE);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide512_flag;
        _ = try fb.vector(.vstore128, s0, r, NONE);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide512_flag;
        // Memory-to-memory 64B copy via scratch zmm0 to verify truncated scratch load rejection.
        _ = try fb.vector(.vload128, p, NONE, q);
        fb.insts.items(.aux)[fb.insts.len - 1] |= ssa.VectorOp.wide512_flag;
        try fb.ret(NONE);
        _ = try mm.addFunction(a, try fb.finish());

        var mw = Mutate512{ .a = a };
        decode.witness = &mw.witness;
        defer decode.witness = null;
        var mimg = try x86.compileModuleFor(a, &mm, .native, avx512_full_cpu);
        defer mimg.deinit(a);
        try testing.expect(mw.checked_narrow_load);
        try testing.expect(mw.checked_narrow_mov);
        try testing.expect(mw.checked_vzero);
        try testing.expect(mw.checked_narrow_store);

        // Explicit memory-backed vpair512/vlo256/vhi256 must compile cleanly with AVX + AVX512F (without AVX2).
        {
            var pm: ssa.Module = .{};
            defer pm.deinit(a);
            var pb = try ssa.SsaBuilder.init(a, "vpair512_no_avx2", &.{ .ptr, .ptr, .ptr }, .void);
            defer pb.deinit();
            pb.switchToBlock(try pb.createBlock());
            const p0 = try pb.param(0);
            const p1 = try pb.param(1);
            const p2 = try pb.param(2);
            const zslot = try pb.stackAlloc(64, 16);
            _ = try pb.vector(.vpair512, p0, p1, zslot);
            _ = try pb.vector(.vlo256, zslot, NONE, p2);
            _ = try pb.vector(.vhi256, zslot, NONE, p0);
            try pb.ret(NONE);
            _ = try pm.addFunction(a, try pb.finish());
            var pimg = try x86.compileModuleFor(a, &pm, .native, .{ .avx = true, .avx512f = true });
            defer pimg.deinit(a);
        }

        // AArch64 and baseline x86-64 reject wide512_flag.
        try testing.expectError(error.UnsupportedOp, x86.compileModuleFor(a, &mm, .native, .{}));
        try testing.expectError(
            error.UnsupportedOp,
            @import("../aarch64.zig").compileModule(a, &mm, .native, .native()),
        );
    }

    // 5. Win64 ZMM register allocation: 8 live ZMMs use caller-saved zmm4..5/16..21 (0 xmm6..15 saves),
    //    while 20 live ZMMs spill into zmm6..7 and preserve xmm6..15 across the Win64 ABI boundary.
    {
        for ([_]usize{ 8, 20 }) |n_acc| {
            var wm: ssa.Module = .{};
            defer wm.deinit(a);
            var wb = try ssa.SsaBuilder.init(a, "win64_zmm_pressure", &.{ .ptr, .u64 }, .u64);
            defer wb.deinit();
            const entry = try wb.createBlock();
            const head = try wb.createBlock();
            const exit = try wb.createBlock();
            wb.switchToBlock(entry);
            const ptr = try wb.param(0);
            const iters = try wb.param(1);
            const zero = try wb.v128(.vsplat64, try wb.constU64(0), NONE);
            try wb.declareVar(0, .u64);
            try wb.writeVar(0, entry, try wb.constU64(0));
            for (0..n_acc * 4) |v| {
                try wb.declareVar(@intCast(1 + v), .u64x2);
                try wb.writeVar(@intCast(1 + v), entry, zero);
            }
            try wb.branch(try wb.cmp(.cmp_ult, try wb.constU64(0), iters), head, exit);
            wb.switchToBlock(head);
            const idx = try wb.readVar(0, head);
            const base = try wb.gep(ptr, idx, @intCast(n_acc * 64));
            for (0..n_acc) |k| {
                const off: u32 = @intCast(k * 64);
                for (0..4) |lane| {
                    const vid: u32 = @intCast(1 + k * 4 + lane);
                    const cur = try wb.readVar(vid, head);
                    const ld = try wb.load128(.u64x2, base, off + @as(u32, @intCast(lane * 16)));
                    try wb.writeVar(vid, head, try wb.v128(.vadd_u64x2, cur, ld));
                }
            }
            const next_idx = try wb.add(idx, try wb.constU64(1));
            try wb.writeVar(0, head, next_idx);
            try wb.branch(try wb.cmp(.cmp_ult, next_idx, iters), head, exit);
            try wb.sealBlock(head);
            wb.switchToBlock(exit);
            try wb.sealBlock(exit);
            var sum_lanes: [4]Id = undefined;
            for (0..4) |lane| sum_lanes[lane] = try wb.readVar(@intCast(1 + lane), exit);
            for (1..n_acc) |k| {
                for (0..4) |lane| {
                    sum_lanes[lane] = try wb.v128(
                        .vadd_u64x2,
                        sum_lanes[lane],
                        try wb.readVar(@intCast(1 + k * 4 + lane), exit),
                    );
                }
            }
            const s01 = try wb.v128(.vadd_u64x2, sum_lanes[0], sum_lanes[1]);
            const s23 = try wb.v128(.vadd_u64x2, sum_lanes[2], sum_lanes[3]);
            try wb.ret(try wb.v128(.vsum_u64x2, try wb.v128(.vadd_u64x2, s01, s23), NONE));
            const wid = try wm.addFunction(a, try wb.finish());

            var wimg = try x86.compileModuleFor(a, &wm, .native_windows, avx512_full_cpu);
            defer wimg.deinit(a);
            const wcode = wimg.functionBytes(wid);
            const wstats = inspectAvx2(wcode);
            try testing.expect(wstats.loads_512 >= n_acc);
            try testing.expect(wstats.vpaddq_512 >= n_acc);
            try testing.expect(wstats.vzeroupper_before_all_exits);

            const wdec = decode.Decoder{ .code = wcode };
            var wpos: u32 = 0;
            var saved_xmm_mask: u16 = 0;
            while (wpos < wcode.len) {
                const ws = wdec.decode(wpos) orelse unreachable;
                if (ws.kind == .store and ws.width == 16 and ws.a >= 32 + 6 and ws.a < 32 + 16) {
                    saved_xmm_mask |= @as(u16, 1) << @intCast(ws.a - 32);
                }
                wpos = ws.next;
            }
            if (n_acc == 8) {
                try testing.expectEqual(@as(u16, 0), saved_xmm_mask);
            } else {
                try testing.expect(@popCount(saved_xmm_mask) >= 2);
                if (comptime host.cpu.arch == .x86_64) {
                    if (hostHasAvx512Full()) {
                        var wjit = try @import("../jit.zig").JitArena.load(a, &wimg);
                        defer wjit.deinit();
                        const fn_ptr = try wjit.getFn(
                            *const fn ([*]const u64, u64) callconv(.{ .x86_64_win = .{} }) u64,
                            wid,
                        );
                        var data: [20 * 8 * 2]u64 = undefined;
                        var want: u64 = 0;
                        for (&data, 0..) |*slot, k| {
                            slot.* = @as(u64, k) *% 29 +% 11;
                            want +%= slot.*;
                        }
                        var fx: [512]u8 align(16) = @splat(0);
                        asm volatile ("fxsave64 0(%%rax)"
                            :
                            : [p] "{rax}" (&fx),
                            : .{ .memory = true });
                        var want_sentinels: [10][2]u64 = undefined;
                        for (&want_sentinels, 0..) |*s, k| {
                            const r: u64 = 6 + k;
                            s.* = .{ 0x2222_3333_4444_0000 | r, 0xbbbb_cccc_dddd_0000 | r };
                            const off = 160 + (6 + k) * 16;
                            mem.writeInt(u64, fx[off..][0..8], s.*[0], .little);
                            mem.writeInt(u64, fx[off + 8 ..][0..8], s.*[1], .little);
                        }
                        const got = asm volatile (
                            \\fxrstor64 0(%%r15)
                            \\movq %%r12, %%rcx
                            \\movq %%r13, %%rdx
                            \\pushq %%r14
                            \\movq %%rsp, %%r14
                            \\andq $-16, %%rsp
                            \\subq $32, %%rsp
                            \\callq *%%rbx
                            \\movq %%r14, %%rsp
                            \\popq %%r14
                            \\fxsave64 0(%%r15)
                            : [ret] "={rax}" (-> u64),
                            : [target] "{rbx}" (fn_ptr),
                              [arg0] "{r12}" (&data),
                              [arg1] "{r13}" (@as(u64, 2)),
                              [sptr] "{r15}" (&fx),
                            : .{
                              .rcx = true,
                              .rdx = true,
                              .r8 = true,
                              .r9 = true,
                              .r10 = true,
                              .r11 = true,
                              .xmm0 = true,
                              .xmm1 = true,
                              .xmm2 = true,
                              .xmm3 = true,
                              .xmm4 = true,
                              .xmm5 = true,
                              .xmm6 = true,
                              .xmm7 = true,
                              .xmm8 = true,
                              .xmm9 = true,
                              .xmm10 = true,
                              .xmm11 = true,
                              .xmm12 = true,
                              .xmm13 = true,
                              .xmm14 = true,
                              .xmm15 = true,
                              .cc = true,
                              .memory = true,
                            });
                        try testing.expectEqual(want, got);
                        for (want_sentinels, 0..) |s, k| {
                            const off = 160 + (6 + k) * 16;
                            try testing.expectEqual(s[0], mem.readInt(u64, fx[off..][0..8], .little));
                            try testing.expectEqual(s[1], mem.readInt(u64, fx[off + 8 ..][0..8], .little));
                        }
                    }
                }
            }
        }
    }
}

test "x86 AVX2 YMM pairs loop_lanes u8 xor reduction and slp 8x u32 straight-line kernel bit-exactly" {
    const a = testing.allocator;
    const host = @import("builtin");
    const opt = @import("../../ir/opt.zig");
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };

    // 1. u8 XOR reduction vectorized by loop_lanes -> paired into 256-bit AVX2 vmovdqu + vpxor.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "xor_bytes", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const n = try b.param(1);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const idx = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, idx, n), body, exit);
        b.switchToBlock(body);
        const elem = try b.load8(try b.gep(ptr, idx, 1), 0);
        try b.writeVar(1, body, try b.bitXor(acc, elem));
        try b.writeVar(0, body, try b.add(idx, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(acc);
        const id = try m.addFunction(a, try b.finish());
        try testing.expect(try opt.testing.loop_lanes.run(a, &m.functions.items[id], a));
        _ = try opt.optimizeModule(a, &m);

        var avx2_img = try x86.compileModuleFor(a, &m, .native, avx2_cpu);
        defer avx2_img.deinit(a);
        const stats = inspectAvx2(avx2_img.functionBytes(id));
        try testing.expect(stats.loads_256 >= 4);
        try testing.expect(stats.vex_l1_total >= 8);
        try testing.expect(stats.vzeroupper_before_all_exits);

        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var arena = try @import("../jit.zig").JitArena.load(a, &avx2_img);
                defer arena.deinit();
                const run_fn = try arena.getFn(*const fn ([*]const u8, u64) callconv(.{ .x86_64_sysv = .{} }) u64, id);
                var data: [600]u8 = undefined;
                for (&data, 0..) |*slot, k| slot.* = @truncate(k *% 131 +% 7);
                for ([_]usize{ 0, 1, 15, 16, 31, 32, 63, 64, 127, 255, 256, 257, 600 }) |len| {
                    var want: u64 = 0;
                    for (data[0..len]) |v| want ^= v;
                    try testing.expectEqual(want, run_fn(&data, len));
                }
            }
        }
    }

    // 2. 8x u32 straight-line kernel vectorized by slp -> paired into 256-bit AVX2 vmovdqu + vpaddd + vmovdqu.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "add8_u32", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        var sums: [8]Id = undefined;
        for (0..8) |k| {
            const off: u32 = @intCast(k * 4);
            sums[k] = try b.add(try b.load32(pa, off), try b.load32(pb, off));
        }
        for (0..8) |k| {
            try b.store32(po, sums[k], @intCast(k * 4));
        }
        try b.ret(NONE);
        var f = try b.finish();
        f.param_noalias_mask = 0b111;
        const id = try m.addFunction(a, f);
        try testing.expect(try opt.testing.slp.run(a, &m.functions.items[id], a));
        _ = try opt.optimizeModule(a, &m);

        var avx2_img = try x86.compileModuleFor(a, &m, .native, avx2_cpu);
        defer avx2_img.deinit(a);
        const stats = inspectAvx2(avx2_img.functionBytes(id));
        try testing.expect(stats.loads_256 >= 2);
        try testing.expect(stats.stores_256 >= 1);
        try testing.expect(stats.vzeroupper_before_all_exits);

        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var arena = try @import("../jit.zig").JitArena.load(a, &avx2_img);
                defer arena.deinit();
                const run_fn = try arena.getFn(
                    *const fn ([*]const u32, [*]const u32, [*]u32) callconv(.{ .x86_64_sysv = .{} }) void,
                    id,
                );
                const va = [_]u32{ 10, 20, 30, 40, 0xffff_ffff, 100, 200, 300 };
                const vb = [_]u32{ 1, 2, 3, 4, 5, 6, 7, 8 };
                var vo: [8]u32 = @splat(0);
                run_fn(&va, &vb, &vo);
                for (0..8) |k| try testing.expectEqual(va[k] +% vb[k], vo[k]);
            }
        }
    }
}

test "x86 AVX2 YMM pairs rotated vfma loops across backedge copies and optimizes deep vfma chains" {
    const a = testing.allocator;
    const host = @import("builtin");
    const opt = @import("../../ir/opt.zig");
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };

    // 1. Rotated `vfma` loop with `.copy` on the backedge pairs into 256-bit `vfmadd231ps`/`vfmadd231pd`
    //    on both SysV and Win64, passes `regalloc_check`, and executes bit-exactly.
    inline for (.{
        .{ ssa.IrType.f32x4, f32, 8 },
        .{ ssa.IrType.f64x2, f64, 4 },
    }) |spec| {
        const ty = spec[0];
        const Elem = spec[1];
        const lanes = spec[2];
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "fma_loop", &.{ .ptr, .ptr, .u64, .ptr }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const pa = try b.param(0);
        const pb = try b.param(1);
        const iters = try b.param(2);
        const pout = try b.param(3);
        const zero_bits = try b.v128(.vsplat64, try b.constU64(0), NONE);
        try b.declareVar(0, .u64);
        try b.declareVar(1, ty);
        try b.declareVar(2, ty);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, zero_bits);
        try b.writeVar(2, entry, zero_bits);
        try b.jump(head);

        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc0 = try b.readVar(1, head);
        const acc1 = try b.readVar(2, head);
        try b.branch(try b.cmp(.cmp_ult, i, iters), body, exit);

        b.switchToBlock(body);
        const off = try b.gep(pa, i, 32);
        const off_b = try b.gep(pb, i, 32);
        const a0 = try b.load128(ty, off, 0);
        const a1 = try b.load128(ty, off, 16);
        const b0 = try b.load128(ty, off_b, 0);
        const b1 = try b.load128(ty, off_b, 16);
        try b.writeVar(1, body, try b.vfma(ty, a0, b0, acc0));
        try b.writeVar(2, body, try b.vfma(ty, a1, b1, acc1));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);

        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.store128(pout, acc0, 0);
        try b.store128(pout, acc1, 16);
        try b.ret(NONE);

        const id = try m.addFunction(a, try b.finish());
        _ = try opt.optimizeModule(a, &m);
        var sysv_img = try x86.compileModuleFor(a, &m, .native, avx2_cpu);
        defer sysv_img.deinit(a);
        const stats = inspectAvx2(sysv_img.functionBytes(id));
        try testing.expect(stats.loads_256 >= 2);
        try testing.expect(stats.stores_256 >= 1);
        try testing.expect(stats.vfmadd231pd_256 >= 1);
        try testing.expect(stats.vzeroupper_before_all_exits);

        var win_img = try x86.compileModuleFor(a, &m, .native_windows, avx2_cpu);
        defer win_img.deinit(a);
        try testing.expect(inspectAvx2(win_img.functionBytes(id)).vzeroupper_before_all_exits);

        if (comptime host.cpu.arch == .x86_64) {
            const hcpu = CpuFeatures.native();
            if (hcpu.avx2 and hcpu.fma) {
                var arena = try @import("../jit.zig").JitArena.load(a, &sysv_img);
                defer arena.deinit();
                const run_fn = try arena.getFn(
                    *const fn ([*]const Elem, [*]const Elem, u64, [*]Elem) callconv(.{ .x86_64_sysv = .{} }) void,
                    id,
                );
                var va: [4 * lanes]Elem = undefined;
                var vb: [4 * lanes]Elem = undefined;
                for (0..4 * lanes) |k| {
                    va[k] = @as(Elem, @floatFromInt(k + 1)) * 0.75;
                    vb[k] = @as(Elem, @floatFromInt(4 * lanes - k)) * 0.125;
                }
                var got: [lanes]Elem = @splat(0);
                var want: [lanes]Elem = @splat(0);
                run_fn(&va, &vb, 4, &got);
                for (0..4) |step| {
                    for (0..lanes) |lane| {
                        want[lane] = @mulAdd(Elem, va[step * lanes + lane], vb[step * lanes + lane], want[lane]);
                    }
                }
                for (0..lanes) |lane| try testing.expectEqual(want[lane], got[lane]);
            }
        }
    }

    // 2. Straight-line chain of >16 distinct `.vfma` ops must size the GVN table cleanly without looping.
    {
        var b = try ssa.SsaBuilder.init(a, "deep_vfma_chain", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        const x = try b.load128(.f32x4, pa, 0);
        const y = try b.load128(.f32x4, pb, 0);
        var acc = try b.load128(.f32x4, po, 0);
        for (0..20) |_| acc = try b.vfma(.f32x4, x, y, acc);
        try b.store128(po, acc, 0);
        try b.ret(NONE);
        var f = try b.finish();
        defer f.deinit(a);
        _ = try opt.optimizeFunc(a, &f);
        try testing.expectEqual(@as(usize, 20), mem.countScalar(ssa.Op, f.insts.items(.op), .vfma));
    }
}

test "x86 256-bit encoded vendor ops lower cleanly across baseline AVX, AVX2, AVX-512, and guarded CFGs" {
    const a = testing.allocator;
    const host = @import("builtin");
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };
    const avx512_cpu: CpuFeatures = .{
        .avx = true,
        .avx2 = true,
        .fma = true,
        .avx512f = true,
        .avx512bw = true,
        .avx512dq = true,
        .avx512vl = true,
    };

    // 1. Paired and single-half 256-bit `Encoded.X86` ops (`vpshufb`, `vpsllvq`, and AVX1-only `vpermilps`).
    const vpshufb_lo = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x00, .onto = false }).encode();
    const vpshufb_hi = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x00, .onto = true }).encode();
    const vpsllvq_lo = (ssa.Encoded.X86{ .kind = .vex256_66_0f38_w1, .opcode = 0x47, .onto = false }).encode();
    const vpsllvq_hi = (ssa.Encoded.X86{ .kind = .vex256_66_0f38_w1, .opcode = 0x47, .onto = true }).encode();
    const vpermilps_lo = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x0c, .onto = false }).encode();
    const vpermilps_hi = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x0c, .onto = true }).encode();

    // `vpermilps` on AVX-only target (no AVX2) must emit AVX1 `vinsertf128`/`vextractf128` (0x18/0x19), never AVX2 0x38/0x39.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "vpermilps_avx1", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        const a0 = try b.load128(.u8x16, pa, 0);
        const a1 = try b.load128(.u8x16, pa, 16);
        const b0 = try b.load128(.u8x16, pb, 0);
        const b1 = try b.load128(.u8x16, pb, 16);
        try b.store128(po, try b.encoded(vpermilps_lo, .u8x16, &.{ a0, a1, b0, b1 }), 0);
        try b.store128(po, try b.encoded(vpermilps_hi, .u8x16, &.{ a0, a1, b0, b1 }), 16);
        try b.ret(NONE);
        const id = try m.addFunction(a, try b.finish());
        var img = try x86.compileModuleFor(a, &m, .native, .{ .avx = true });
        defer img.deinit(a);
        const code = img.functionBytes(id);
        try testing.expect(inspectAvx2(code).vzeroupper_before_all_exits);
        // Verify no AVX2-only `vinserti128` (`0x38`) or `vextracti128` (`0x39`) in 0F3A map.
        var pos: u32 = 0;
        const isa = decode.Decoder{ .code = code };
        while (pos < code.len) {
            const st = isa.decode(pos) orelse break;
            if (code[pos] == 0xc4 and (code[pos + 1] & 0x1f) == 3) {
                try testing.expect(code[pos + 3] != 0x38 and code[pos + 3] != 0x39);
            }
            pos = st.next;
        }
    }

    inline for (.{
        .{ vpshufb_lo, vpshufb_hi, false },
        .{ vpsllvq_lo, vpsllvq_hi, false },
        .{ vpshufb_lo, vpshufb_hi, true },
    }) |spec| {
        const lo_code = spec[0];
        const hi_code = spec[1];
        const hi_only = spec[2];
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "vex256_op", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        const a0 = try b.load128(.u8x16, pa, 0);
        const a1 = try b.load128(.u8x16, pa, 16);
        const b0 = try b.load128(.u8x16, pb, 0);
        const b1 = try b.load128(.u8x16, pb, 16);
        const hi = try b.encoded(hi_code, .u8x16, &.{ a0, a1, b0, b1 });
        if (hi_only) {
            try b.store128(po, hi, 0);
        } else {
            const lo = try b.encoded(lo_code, .u8x16, &.{ a0, a1, b0, b1 });
            try b.store128(po, lo, 0);
            try b.store128(po, hi, 16);
        }
        try b.ret(NONE);
        const id = try m.addFunction(a, try b.finish());

        for ([_]struct { mode: x86.CodegenMode, cpu: CpuFeatures }{
            .{ .mode = .native, .cpu = .{} },
            .{ .mode = .native, .cpu = avx2_cpu },
            .{ .mode = .native, .cpu = avx512_cpu },
            .{ .mode = .native_windows, .cpu = avx2_cpu },
        }) |cfg| {
            var img = try x86.compileModuleFor(a, &m, cfg.mode, cfg.cpu);
            defer img.deinit(a);
            const stats = inspectAvx2(img.functionBytes(id));
            try testing.expect(stats.vex_l1_total >= 1);
            try testing.expect(stats.vzeroupper_before_all_exits);
            if (!hi_only and cfg.cpu.avx2) {
                try testing.expect(stats.loads_256 >= 2);
                try testing.expect(stats.stores_256 >= 1);
            }
        }

        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var img = try x86.compileModuleFor(a, &m, .native, avx2_cpu);
                defer img.deinit(a);
                var arena = try @import("../jit.zig").JitArena.load(a, &img);
                defer arena.deinit();
                const run_fn = try arena.getFn(
                    *const fn ([*]const u8, [*]const u8, [*]u8) callconv(.{ .x86_64_sysv = .{} }) void,
                    id,
                );
                if (lo_code.encode() == vpshufb_lo.encode()) {
                    var src: [32]u8 = undefined;
                    var mask: [32]u8 = undefined;
                    for (0..32) |k| {
                        src[k] = @intCast(k + 10);
                        mask[k] = @intCast(15 - (k % 16));
                    }
                    var got: [32]u8 = @splat(0);
                    run_fn(&src, &mask, &got);
                    if (hi_only) {
                        for (0..16) |k| try testing.expectEqual(src[16 + (15 - k)], got[k]);
                    } else {
                        for (0..16) |k| {
                            try testing.expectEqual(src[15 - k], got[k]);
                            try testing.expectEqual(src[16 + (15 - k)], got[16 + k]);
                        }
                    }
                } else {
                    const src = [4]u64{ 1, 3, 5, 7 };
                    const sh = [4]u64{ 1, 4, 8, 12 };
                    var got: [4]u64 = @splat(0);
                    run_fn(mem.sliceAsBytes(&src).ptr, mem.sliceAsBytes(&sh).ptr, mem.sliceAsBytes(&got).ptr);
                    for (0..4) |k| try testing.expectEqual(src[k] << @as(u6, @intCast(sh[k])), got[k]);
                }
            }
        }
    }

    // 2. Guarded diamond CFG on baseline `cpu = .{}`: `vzeroupper` must stay inside the AVX2 arm and never reach
    //    the scalar fallback arm or shared return block.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "guarded_avx2_diamond", &.{ .u64, .ptr, .ptr, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const flag = try b.param(0);
        const pa = try b.param(1);
        const pb = try b.param(2);
        const po = try b.param(3);
        try b.declareVar(0, .u64);
        try b.branch(flag, fast, slow);

        b.switchToBlock(fast);
        const a0 = try b.load128(.u8x16, pa, 0);
        const a1 = try b.load128(.u8x16, pa, 16);
        const b0 = try b.load128(.u8x16, pb, 0);
        const b1 = try b.load128(.u8x16, pb, 16);
        try b.store128(po, try b.encoded(vpshufb_lo, .u8x16, &.{ a0, a1, b0, b1 }), 0);
        try b.store128(po, try b.encoded(vpshufb_hi, .u8x16, &.{ a0, a1, b0, b1 }), 16);
        try b.writeVar(0, fast, try b.constU64(1));
        try b.jump(join);

        b.switchToBlock(slow);
        try b.store64(po, try b.load64(pa, 0), 0);
        try b.writeVar(0, slow, try b.constU64(2));
        try b.jump(join);

        b.switchToBlock(join);
        try b.sealBlock(join);
        try b.ret(try b.readVar(0, join));
        const id = try m.addFunction(a, try b.finish());

        var img = try x86.compileModuleFor(a, &m, .native, .{});
        defer img.deinit(a);
        const code = img.functionBytes(id);
        const st = inspectAvx2(code);
        try testing.expect(st.vzeroupper == 1);
        try testing.expect(st.vzeroupper_before_all_exits);
        // The single `vzeroupper` must precede the scalar branch/shared `ret` (inside `fast`, before `slow`/`join`).
        const vzero_pos = mem.indexOf(u8, code, "\xc5\xf8\x77").?;
        const ret_pos = mem.lastIndexOfScalar(u8, code, 0xc3).?;
        try testing.expect(vzero_pos + 3 < ret_pos);
    }
}

test "x86 AVX-512 quad-pick preserves intermediate feeding a paired vfma accumulator and rejects swapped fma3" {
    const a = testing.allocator;
    const checker = @import("../regalloc_check.zig");
    const avx512_cpu: CpuFeatures = .{
        .avx = true,
        .avx2 = true,
        .fma = true,
        .avx512f = true,
        .avx512bw = true,
        .avx512dq = true,
        .avx512vl = true,
    };

    // 1. ZMM selection intermediate (`diff = yes ^ no`) also feeding a paired `vfma` accumulator must not be elided.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "quad_pick_fma_acc", &.{ .ptr, .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pm = try b.param(0);
        const py = try b.param(1);
        const pn = try b.param(2);
        const po = try b.param(3);
        var diff: [4]Id = undefined;
        var out_sel: [4]Id = undefined;
        for (0..4) |k| {
            const off: u32 = @intCast(k * 16);
            const mask = try b.load128(.u8x16, pm, off);
            const yes = try b.load128(.u8x16, py, off);
            const no = try b.load128(.u8x16, pn, off);
            diff[k] = try b.v128(.vxor128, yes, no);
            const kept = try b.v128(.vand128, mask, diff[k]);
            out_sel[k] = try b.v128(.vxor128, no, kept);
        }
        for (0..4) |k| try b.store128(po, out_sel[k], @intCast(k * 16));
        const a0 = try b.load128(.f32x4, py, 0);
        const a1 = try b.load128(.f32x4, py, 16);
        const b0 = try b.load128(.f32x4, pn, 0);
        const b1 = try b.load128(.f32x4, pn, 16);
        try b.store128(po, try b.vfma(.f32x4, a0, b0, diff[0]), 64);
        try b.store128(po, try b.vfma(.f32x4, a1, b1, diff[1]), 80);
        try b.ret(NONE);
        _ = try m.addFunction(a, try b.finish());
        var img = try x86.compileModuleFor(a, &m, .native, avx512_cpu);
        defer img.deinit(a);
    }

    // 2. Mutation test: swapping accumulator and multiplicand in `vfmadd231ps` or `vfmadd213ps` fails `regalloc_check`.
    {
        const MutateFma = struct {
            witness: decode.Witness = .{ .see = see },
            a: Allocator,
            checked_231: bool = false,
            checked_213: bool = false,

            fn see(w: *decode.Witness, in: checker.Input, isa: decode.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(self.a);
                defer arena.deinit();
                const tmp = arena.allocator();
                const code = isa.code;
                var pos: u32 = 0;
                while (pos < code.len) {
                    const s = isa.decode(pos) orelse break;
                    if (s.order == .fma3 and code[pos] == 0xc4) {
                        const mutated = tmp.dupe(u8, code) catch unreachable;
                        // Flip opcode between `vfmadd231ps` (0xb8) and `vfmadd213ps` (0xa8): swaps acc with
                        // multiplicand!
                        mutated[pos + 3] = if (code[pos + 3] == 0xb8) 0xa8 else 0xb8;
                        const err = checker.For(decode.Decoder).prove(tmp, in, .{ .code = mutated });
                        if (err) |_| unreachable else |e| assert(e == error.WrongAllocation);
                        if (code[pos + 3] == 0xb8) self.checked_231 = true else self.checked_213 = true;
                        break;
                    }
                    pos = s.next;
                }
            }
        };

        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "mut_fma3", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const pc = try b.param(2);
        const x = try b.load128(.f32x4, pa, 0);
        const y = try b.load128(.f32x4, pb, 0);
        const z = try b.load128(.f32x4, pc, 0);
        try b.store128(pc, try b.vfma(.f32x4, x, y, z), 0);
        try b.ret(NONE);
        _ = try m.addFunction(a, try b.finish());

        var mf = MutateFma{ .a = a };
        decode.witness = &mf.witness;
        defer decode.witness = null;
        var img_213 = try x86.compileModuleFor(a, &m, .native, .{});
        defer img_213.deinit(a);
        var img_231 = try x86.compileModuleFor(a, &m, .native, .{ .avx = true, .avx2 = true, .fma = true });
        defer img_231.deinit(a);
        try testing.expect(mf.checked_213);
        try testing.expect(mf.checked_231);
    }
}

test "x86 AVX2 256-bit memory-operand folding across ALU, FMA, vpshufb, SIB, unaligned, pressure, and anti-aliasing" {
    const a = testing.allocator;
    const host = @import("builtin");
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };
    // AVX-512F+VL without BW/DQ keeps 256-bit YMM pairing while opening `ymm16..31` EVEX registers.
    const avx512_vl_cpu: CpuFeatures = .{
        .avx = true,
        .avx2 = true,
        .fma = true,
        .avx512f = true,
        .avx512vl = true,
    };

    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. 8x f32 FMA dot product with SIB-indexed addressing (`gep(base, idx, 4)` + `vfmadd231ps ymm, ymm,
    //    [base+idx*4]`).
    const fma_f32_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "dot_fma_f32", &.{ .ptr, .ptr, .u64, .ptr }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const pa = try b.param(0);
        const pb = try b.param(1);
        const n = try b.param(2);
        const out = try b.param(3);
        const zero = try b.v128(.vsplat32, try b.constU64(0), NONE);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .f32x4);
        try b.declareVar(2, .f32x4);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, zero);
        try b.writeVar(2, entry, zero);
        try b.branch(try b.cmp(.cmp_ult, try b.constU64(0), n), head, exit);
        b.switchToBlock(head);
        const idx = try b.readVar(0, head);
        const acc0 = try b.readVar(1, head);
        const acc1 = try b.readVar(2, head);
        const ptr_a = try b.gep(pa, idx, 4);
        const ptr_b = try b.gep(pb, idx, 4);
        const a0 = try b.load128(.f32x4, ptr_a, 0);
        const a1 = try b.load128(.f32x4, ptr_a, 16);
        const b0 = try b.load128(.f32x4, ptr_b, 0);
        const b1 = try b.load128(.f32x4, ptr_b, 16);
        const n0 = try b.vfma(.f32x4, a0, b0, acc0);
        const n1 = try b.vfma(.f32x4, a1, b1, acc1);
        const next_idx = try b.add(idx, try b.constU64(8));
        try b.writeVar(0, head, next_idx);
        try b.writeVar(1, head, n0);
        try b.writeVar(2, head, n1);
        try b.branch(try b.cmp(.cmp_ult, next_idx, n), head, exit);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.store128(out, try b.readVar(1, exit), 0);
        try b.store128(out, try b.readVar(2, exit), 16);
        try b.ret(NONE);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Commutative + non-commutative + bitwise + vpmulld + vpshufb + unaligned offset checks:
    //    - `acc = ((a + b) - c) ^ (d * e)` with folded RHS/LHS loads
    //    - `lhs_sub = load(c) - acc` (LHS load MUST NOT fold into non-commutative `vpsubd`!)
    //    - `shuf = vpshufb(tbl, load(mask))` (RHS folds into `vpshufb ymm, ymm, [mem]`)
    const alu_ops_id = blk: {
        const vpshufb_lo = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x00, .onto = false }).encode();
        const vpshufb_hi = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x00, .onto = true }).encode();
        var b = try ssa.SsaBuilder.init(a, "alu_memop", &.{ .ptr, .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const pc = try b.param(2);
        const po = try b.param(3);
        const a0 = try b.load128(.u32x4, pa, 0);
        const a1 = try b.load128(.u32x4, pa, 16);
        const b0 = try b.load128(.u32x4, pb, 0);
        const b1 = try b.load128(.u32x4, pb, 16);
        const sum0 = try b.v128(.vadd_u32x4, a0, b0);
        const sum1 = try b.v128(.vadd_u32x4, a1, b1);
        const c0 = try b.load128(.u32x4, pc, 0);
        const c1 = try b.load128(.u32x4, pc, 16);
        const sub0 = try b.v128(.vsub_u32x4, sum0, c0);
        const sub1 = try b.v128(.vsub_u32x4, sum1, c1);
        const d0 = try b.load128(.u32x4, pa, 32);
        const d1 = try b.load128(.u32x4, pa, 48);
        const mul0 = try b.v128(.vmul_u32x4, d0, sub0); // LHS folds (commutative)!
        const mul1 = try b.v128(.vmul_u32x4, d1, sub1);
        const e0 = try b.load128(.u32x4, pb, 32);
        const e1 = try b.load128(.u32x4, pb, 48);
        const xor0 = try b.v128(.vxor128, mul0, e0);
        const xor1 = try b.v128(.vxor128, mul1, e1);
        // Non-commutative LHS load: `load(pc+32) - xor` (must preserve exact operand order!).
        const f0 = try b.load128(.u32x4, pc, 32);
        const f1 = try b.load128(.u32x4, pc, 48);
        const lsub0 = try b.v128(.vsub_u32x4, f0, xor0);
        const lsub1 = try b.v128(.vsub_u32x4, f1, xor1);
        try b.store128(po, lsub0, 0);
        try b.store128(po, lsub1, 16);
        // 256-bit `vpshufb(tbl, load(pb+64))` folds RHS mask load directly into `vpshufb ymm, ymm, [pb+64]`.
        const m0 = try b.load128(.u8x16, pb, 64);
        const m1 = try b.load128(.u8x16, pb, 80);
        const sh0 = try b.encoded(vpshufb_lo, .u8x16, &.{ lsub0, lsub1, m0, m1 });
        const sh1 = try b.encoded(vpshufb_hi, .u8x16, &.{ lsub0, lsub1, m0, m1 });
        try b.store128(po, sh0, 32);
        try b.store128(po, sh1, 48);
        try b.ret(NONE);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Anti-aliasing negative control: intervening store between `vload128` and `vadd_u32x4` MUST NOT fold.
    const alias_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "alias_guard", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const out = try b.param(1);
        const old0 = try b.load128(.u32x4, p, 0);
        const old1 = try b.load128(.u32x4, p, 16);
        const k = try b.v128(.vsplat32, try b.constU64(100), NONE);
        // Overwrite `p[0..32]` BEFORE consuming `old0`/`old1`.
        try b.store128(p, k, 0);
        try b.store128(p, k, 16);
        const s0 = try b.v128(.vadd_u32x4, k, old0);
        const s1 = try b.v128(.vadd_u32x4, k, old1);
        try b.store128(out, s0, 0);
        try b.store128(out, s1, 16);
        try b.ret(NONE);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 4. High register pressure (14 live 256-bit accumulators on AVX2, forcing spills + folded memory ops).
    const pressure_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "pressure_14", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        var lo_acc: [14]Id = undefined;
        var hi_acc: [14]Id = undefined;
        for (0..14) |k| {
            const off: u32 = @intCast(k * 32);
            lo_acc[k] = try b.load128(.u32x4, pa, off);
            hi_acc[k] = try b.load128(.u32x4, pa, off + 16);
        }
        for (0..14) |k| {
            const off: u32 = @intCast(k * 32);
            const x0 = try b.load128(.u32x4, pb, off);
            const x1 = try b.load128(.u32x4, pb, off + 16);
            lo_acc[k] = try b.v128(.vadd_u32x4, lo_acc[k], x0);
            hi_acc[k] = try b.v128(.vadd_u32x4, hi_acc[k], x1);
        }
        for (0..14) |k| {
            const off: u32 = @intCast(k * 32);
            try b.store128(po, lo_acc[k], off);
            try b.store128(po, hi_acc[k], off + 16);
        }
        try b.ret(NONE);
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        var img = try x86.compileModuleFor(a, &m, mode, avx2_cpu);
        defer img.deinit(a);

        const st_fma = inspectAvx2(img.functionBytes(fma_f32_id));
        try testing.expect(st_fma.mem_ops_256 >= 1);
        try testing.expect(st_fma.vzeroupper_before_all_exits);

        const st_alu = inspectAvx2(img.functionBytes(alu_ops_id));
        // `vadd`, `vsub` (RHS), `vmul` (LHS commutative), `vxor`, `vpshufb` (RHS) all fold -> >= 5 mem ops!
        try testing.expect(st_alu.mem_ops_256 >= 5);
        try testing.expect(st_alu.vzeroupper_before_all_exits);

        const st_alias = inspectAvx2(img.functionBytes(alias_id));
        try testing.expectEqual(@as(usize, 0), st_alias.mem_ops_256);

        const st_pres = inspectAvx2(img.functionBytes(pressure_id));
        try testing.expect(st_pres.mem_ops_256 >= 14);
        try testing.expect(st_pres.vzeroupper_before_all_exits);

        // Also compile under AVX-512F+VL so EVEX `ymm16..31` 256-bit memory ops are verified by `regalloc_check`.
        var img512 = try x86.compileModuleFor(a, &m, mode, avx512_vl_cpu);
        defer img512.deinit(a);
        try testing.expect(inspectAvx2(img512.functionBytes(pressure_id)).mem_ops_256 >= 14);

        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2 and CpuFeatures.native().fma) {
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var jit = try @import("../jit.zig").JitArena.load(a, &img);
                defer jit.deinit();

                // 1. Live JIT `dot_fma_f32` on deliberately UNALIGNED byte offsets (+1/+3 bytes).
                const run_fma = try jit.getFn(
                    *const fn ([*]const u8, [*]const u8, u64, [*]u8) callconv(abi) void,
                    fma_f32_id,
                );
                var raw_a: [256 * 4 + 7]u8 = @splat(0);
                var raw_b: [256 * 4 + 7]u8 = @splat(0);
                var raw_out: [32 + 5]u8 = @splat(0);
                var want_fma: [8]f32 = @splat(0.0);
                for (0..64) |k| {
                    const av: f32 = @as(f32, @floatFromInt(k + 1)) * 0.25 - 3.5;
                    const bv: f32 = @as(f32, @floatFromInt(64 - k)) * 0.5 + 0.125;
                    mem.writeInt(u32, raw_a[1 + k * 4 ..][0..4], @bitCast(av), .little);
                    mem.writeInt(u32, raw_b[3 + k * 4 ..][0..4], @bitCast(bv), .little);
                    want_fma[k % 8] = @mulAdd(f32, av, bv, want_fma[k % 8]);
                }
                run_fma(raw_a[1..].ptr, raw_b[3..].ptr, 64, raw_out[5..].ptr);
                for (0..8) |lane| {
                    const got_bits = mem.readInt(u32, raw_out[5 + lane * 4 ..][0..4], .little);
                    try testing.expectEqual(@as(u32, @bitCast(want_fma[lane])), got_bits);
                }

                // 2. Live JIT `alu_memop` (unaligned +1/+2/+3 bytes) verifying exact ALU, LHS-sub, and vpshufb.
                const run_alu = try jit.getFn(
                    *const fn ([*]const u8, [*]const u8, [*]const u8, [*]u8) callconv(abi) void,
                    alu_ops_id,
                );
                var ba: [96 + 3]u8 = @splat(0);
                var bb: [96 + 3]u8 = @splat(0);
                var bc: [96 + 3]u8 = @splat(0);
                var bo: [64 + 3]u8 = @splat(0);
                var ua: [16]u32 = undefined;
                var ub: [16]u32 = undefined;
                var uc: [16]u32 = undefined;
                for (0..16) |k| {
                    ua[k] = @as(u32, @intCast(k + 1)) *% 0x1020_3041;
                    ub[k] = @as(u32, @intCast(k + 5)) *% 0x0103_0507;
                    uc[k] = @as(u32, @intCast(k + 9)) *% 0x1113_1719;
                    mem.writeInt(u32, ba[1 + k * 4 ..][0..4], ua[k], .little);
                    mem.writeInt(u32, bb[2 + k * 4 ..][0..4], ub[k], .little);
                    mem.writeInt(u32, bc[3 + k * 4 ..][0..4], uc[k], .little);
                }
                var mask_bytes: [32]u8 = undefined;
                for (0..32) |k| {
                    mask_bytes[k] = if (k % 5 == 0) 0x80 else @intCast((k * 7 + 3) & 15);
                    bb[2 + 64 + k] = mask_bytes[k];
                }
                run_alu(ba[1..].ptr, bb[2..].ptr, bc[3..].ptr, bo[1..].ptr);
                var want_lsub_bytes: [32]u8 = undefined;
                for (0..8) |k| {
                    const sum = ua[k] +% ub[k];
                    const sub = sum -% uc[k];
                    const prod = ua[k + 8] *% sub;
                    const x = prod ^ ub[k + 8];
                    const lsub = uc[k + 8] -% x;
                    mem.writeInt(u32, want_lsub_bytes[k * 4 ..][0..4], lsub, .little);
                    const got = mem.readInt(u32, bo[1 + k * 4 ..][0..4], .little);
                    try testing.expectEqual(lsub, got);
                }
                for (0..32) |k| {
                    const lane_base = k & ~@as(usize, 15);
                    const want_shuf: u8 = if (mask_bytes[k] & 0x80 != 0)
                        0
                    else
                        want_lsub_bytes[lane_base + (mask_bytes[k] & 15)];
                    try testing.expectEqual(want_shuf, bo[1 + 32 + k]);
                }

                // 3. Live JIT `alias_guard` proves pre-store values are read despite subsequent overwrite.
                const run_alias = try jit.getFn(*const fn ([*]u32, [*]u32) callconv(abi) void, alias_id);
                var alias_buf = [8]u32{ 1, 2, 3, 4, 5, 6, 7, 8 };
                var alias_out: [8]u32 = @splat(0);
                run_alias(&alias_buf, &alias_out);
                for (0..8) |k| {
                    try testing.expectEqual(@as(u32, @intCast(100 + k + 1)), alias_out[k]);
                    try testing.expectEqual(@as(u32, 100), alias_buf[k]);
                }

                // 4. Live JIT `pressure_14` verifies 14 simultaneous 256-bit accumulators.
                const run_pres = try jit.getFn(
                    *const fn ([*]const u32, [*]const u32, [*]u32) callconv(abi) void,
                    pressure_id,
                );
                var pa_buf: [14 * 8]u32 = undefined;
                var pb_buf: [14 * 8]u32 = undefined;
                var po_buf: [14 * 8]u32 = @splat(0);
                for (0..pa_buf.len) |k| {
                    pa_buf[k] = @as(u32, @intCast(k)) *% 17 +% 3;
                    pb_buf[k] = @as(u32, @intCast(k)) *% 29 +% 11;
                }
                run_pres(&pa_buf, &pb_buf, &po_buf);
                for (0..pa_buf.len) |k| {
                    try testing.expectEqual(pa_buf[k] +% pb_buf[k], po_buf[k]);
                }
            }
        }
    }
}

test "x86 regalloc_check rejects corrupted 256-bit folded memory operands" {
    const a = testing.allocator;
    const checker = @import("../regalloc_check.zig");
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };

    const MutKind = enum {
        wrong_disp,
        wrong_base,
        wrong_index,
        wrong_scale,
        narrow_width,
        swap_fma_acc,
        wrong_fma_elem_width,
        wrong_mem_arith_ord_to_any,
        wrong_mem_arith_any_to_ord,
        wrong_mem_arith_fma_to_any,
    };

    const Dec = decode.Decoder;
    const MutIsa = struct {
        inner: Dec,
        kind: MutKind,
        target_pos: *?u32,

        pub fn given(self: @This(), pos: u32, code: ssa.Encoded, sources: u8, words: bool) ?checker.Step {
            var s = self.inner.given(pos, code, sources, words) orelse return null;
            self.mutate(pos, &s);
            return s;
        }

        pub fn decode(self: @This(), pos: u32) ?checker.Step {
            var s = self.inner.decode(pos) orelse return null;
            self.mutate(pos, &s);
            return s;
        }

        fn mutate(self: @This(), pos: u32, s: *checker.Step) void {
            if (self.target_pos.*) |tp| {
                if (pos != tp) return;
            }
            if (s.kind != .load or s.width != 32 or s.mem_arith == .none) return;
            switch (self.kind) {
                .wrong_disp => {
                    s.disp += 32;
                    self.target_pos.* = pos;
                },
                .wrong_base => {
                    s.base = if (s.base == 7) 6 else 7;
                    self.target_pos.* = pos;
                },
                .wrong_index => if (s.index != checker.NO) {
                    s.index = if (s.index == 7) 6 else 7;
                    self.target_pos.* = pos;
                },
                .wrong_scale => if (s.index != checker.NO) {
                    s.scale = if (s.scale == 2) 3 else 2;
                    self.target_pos.* = pos;
                },
                .narrow_width => {
                    s.width = 16;
                    self.target_pos.* = pos;
                },
                .swap_fma_acc => if (s.mem_arith == .fma3_f32 or s.mem_arith == .fma3_f64) {
                    const tmp = s.a;
                    s.a = s.c;
                    s.c = tmp;
                    self.target_pos.* = pos;
                },
                .wrong_fma_elem_width => if (s.mem_arith == .fma3_f32) {
                    s.mem_arith = .fma3_f64;
                    self.target_pos.* = pos;
                },
                .wrong_mem_arith_ord_to_any => if (s.mem_arith == .ordered) {
                    s.mem_arith = .any;
                    self.target_pos.* = pos;
                },
                .wrong_mem_arith_any_to_ord => if (s.mem_arith == .any) {
                    s.mem_arith = .ordered;
                    self.target_pos.* = pos;
                },
                .wrong_mem_arith_fma_to_any => if (s.mem_arith == .fma3_f32 or s.mem_arith == .fma3_f64) {
                    s.mem_arith = .any;
                    s.a = checker.NO;
                    self.target_pos.* = pos;
                },
            }
        }
    };

    const MutWitness = struct {
        witness: decode.Witness = .{ .see = see },
        a: Allocator,
        kind: MutKind,
        fired: bool = false,
        rejected: bool = false,

        fn see(w: *decode.Witness, in: checker.Input, isa: decode.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            var arena = heap.ArenaAllocator.init(self.a);
            defer arena.deinit();
            var target_pos: ?u32 = null;
            const err = checker.For(MutIsa).prove(
                arena.allocator(),
                in,
                .{ .inner = isa, .kind = self.kind, .target_pos = &target_pos },
            );
            if (target_pos != null) {
                self.fired = true;
                if (err) |_| unreachable else |e| {
                    assert(e == error.WrongAllocation);
                    self.rejected = true;
                }
            }
        }
    };

    // Build 3 tiny modules: (1) SIB-indexed commutative add, (2) ordered sub with disp, (3) FMA3 with disp.
    var m_add: ssa.Module = .{};
    defer m_add.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "neg_add_sib", &.{ .ptr, .ptr, .u64, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const idx = try b.param(2);
        const po = try b.param(3);
        const p = try b.gep(pb, idx, 4);
        const a0 = try b.load128(.u32x4, pa, 0);
        const a1 = try b.load128(.u32x4, pa, 16);
        const b0 = try b.load128(.u32x4, p, 0);
        const b1 = try b.load128(.u32x4, p, 16);
        try b.store128(po, try b.v128(.vadd_u32x4, a0, b0), 0);
        try b.store128(po, try b.v128(.vadd_u32x4, a1, b1), 16);
        try b.ret(NONE);
        _ = try m_add.addFunction(a, try b.finish());
    }
    var m_sub: ssa.Module = .{};
    defer m_sub.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "neg_sub", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const po = try b.param(2);
        const a0 = try b.load128(.f32x4, pa, 0);
        const a1 = try b.load128(.f32x4, pa, 16);
        const b0 = try b.load128(.f32x4, pb, 32);
        const b1 = try b.load128(.f32x4, pb, 48);
        try b.store128(po, try b.v128(.vsub_f32x4, a0, b0), 0);
        try b.store128(po, try b.v128(.vsub_f32x4, a1, b1), 16);
        try b.ret(NONE);
        _ = try m_sub.addFunction(a, try b.finish());
    }
    var m_fma: ssa.Module = .{};
    defer m_fma.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "neg_fma", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const pc = try b.param(2);
        const a0 = try b.load128(.f32x4, pa, 0);
        const a1 = try b.load128(.f32x4, pa, 16);
        const b0 = try b.load128(.f32x4, pb, 32);
        const b1 = try b.load128(.f32x4, pb, 48);
        const c0 = try b.load128(.f32x4, pc, 0);
        const c1 = try b.load128(.f32x4, pc, 16);
        try b.store128(pc, try b.vfma(.f32x4, a0, b0, c0), 0);
        try b.store128(pc, try b.vfma(.f32x4, a1, b1, c1), 16);
        try b.ret(NONE);
        _ = try m_fma.addFunction(a, try b.finish());
    }

    const cases = [_]struct { m: *const ssa.Module, kind: MutKind }{
        .{ .m = &m_add, .kind = .wrong_disp },
        .{ .m = &m_add, .kind = .wrong_base },
        .{ .m = &m_add, .kind = .wrong_index },
        .{ .m = &m_add, .kind = .wrong_scale },
        .{ .m = &m_add, .kind = .narrow_width },
        .{ .m = &m_add, .kind = .wrong_mem_arith_any_to_ord },
        .{ .m = &m_sub, .kind = .wrong_disp },
        .{ .m = &m_sub, .kind = .wrong_mem_arith_ord_to_any },
        .{ .m = &m_fma, .kind = .wrong_disp },
        .{ .m = &m_fma, .kind = .swap_fma_acc },
        .{ .m = &m_fma, .kind = .wrong_fma_elem_width },
        .{ .m = &m_fma, .kind = .wrong_mem_arith_fma_to_any },
    };
    for (cases) |tc| {
        var mw = MutWitness{ .a = a, .kind = tc.kind };
        decode.witness = &mw.witness;
        defer decode.witness = null;
        var img = try x86.compileModuleFor(a, tc.m, .native, avx2_cpu);
        defer img.deinit(a);
        try testing.expect(mw.fired);
        try testing.expect(mw.rejected);
    }

    // Negative controls for pending 256-bit load alias barriers: deferring a 256-bit load across
    // an intervening frame `store_imm`, frame register `store`, or non-frame `store_imm` must be
    // rejected directly at the intervening store instruction (including dynamic `stack_alloc` GEPs).
    const StoreBarrierWitness = struct {
        witness: decode.Witness = .{ .see = see },
        a: Allocator,
        rejected_at_store: bool = false,

        fn see(w: *decode.Witness, in: checker.Input, isa: decode.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            var arena = heap.ArenaAllocator.init(self.a);
            defer arena.deinit();
            const aa = arena.allocator();
            const ops_arr = in.f.insts.items(.op);
            const aux_arr = in.f.insts.items(.aux);
            // Locate the second wide `vload128` (immediately before the intervening store) and the store.
            var store_inst: u32 = NONE;
            var load_inst: u32 = NONE;
            for (ops_arr, 0..) |op, idx| {
                const i: u32 = @intCast(idx);
                if (op == .store32) store_inst = i;
                if (op == .vector and ssa.VectorOp.isWide(aux_arr[i])) {
                    if (ssa.VectorOp.decode(aux_arr[i])) |vop| {
                        if (vop == .vload128 and store_inst == NONE) load_inst = i;
                    }
                }
            }
            assert(load_inst != NONE and store_inst != NONE);
            var load_mark: ?usize = null;
            for (in.marks, 0..) |m, k| {
                if (m.inst == load_inst) {
                    load_mark = k;
                    break;
                }
            }
            const lm = load_mark orelse unreachable;
            const load_start = in.marks[lm].pos;
            const load_end = if (lm + 1 < in.marks.len) in.marks[lm + 1].pos else in.body_end;
            assert(load_end > load_start);
            const load_len = load_end - load_start;

            // Splice out `load_inst`'s emitted bytes so `regalloc_check` defers the 256-bit load and reaches `store_inst`.
            const mut_code = aa.alloc(u8, isa.code.len - load_len) catch unreachable;
            @memcpy(mut_code[0..load_start], isa.code[0..load_start]);
            @memcpy(mut_code[load_start..], isa.code[load_end..]);

            const mut_marks = aa.dupe(checker.Mark, in.marks) catch unreachable;
            for (mut_marks) |*m| {
                if (m.pos >= load_end) m.pos -= load_len;
            }
            const mut_starts = aa.dupe(u32, in.starts) catch unreachable;
            for (mut_starts) |*st| {
                if (st.* >= load_end) st.* -= load_len;
            }
            var mut_in = in;
            mut_in.marks = mut_marks;
            mut_in.starts = mut_starts;
            mut_in.body_end -= load_len;
            mut_in.end -= load_len;

            var fault: checker.Fault = undefined;
            if (checker.For(Dec).run(aa, mut_in, .{ .code = mut_code }, &fault)) |_| {
                unreachable;
            } else |e| {
                assert(e == error.WrongAllocation);
                assert(fault.inst == store_inst);
                assert(fault.kind == .unsupported);
                self.rejected_at_store = true;
            }
        }
    };

    const StoreCase = enum {
        stack_gep_store_imm,
        stack_gep_store_reg,
        stack_gep_dst_store_reg,
        heap_store_imm,
        heap_store_reg,
    };
    for ([_]StoreCase{
        .stack_gep_store_imm,
        .stack_gep_store_reg,
        .stack_gep_dst_store_reg,
        .heap_store_imm,
        .heap_store_reg,
    }) |sc| {
        var m_sb: ssa.Module = .{};
        defer m_sb.deinit(a);
        {
            var b = try ssa.SsaBuilder.init(a, "neg_store_barrier", &.{ .ptr, .ptr, .u64, .u32, .ptr }, .void);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const pa = try b.param(0);
            const pb = try b.param(1);
            const idx = try b.param(2);
            const val = try b.param(3);
            const po = try b.param(4);
            const buf = try b.stackAlloc(64, 16);
            // Initialize stack buffer so the load is well-formed.
            const init_v = try b.load128(.u32x4, pb, 0);
            try b.store128(buf, init_v, 0);
            try b.store128(buf, init_v, 16);
            try b.store128(buf, init_v, 32);
            try b.store128(buf, init_v, 48);
            const p_src = switch (sc) {
                .heap_store_imm, .heap_store_reg => pb,
                .stack_gep_dst_store_reg => buf,
                .stack_gep_store_imm, .stack_gep_store_reg => try b.gep(buf, idx, 4),
            };
            const a0 = try b.load128(.u32x4, pa, 0);
            const a1 = try b.load128(.u32x4, pa, 16);
            const b0 = try b.load128(.u32x4, p_src, 0);
            const b1 = try b.load128(.u32x4, p_src, 16);
            switch (sc) {
                .stack_gep_store_imm => try b.store32(buf, try b.constU64(7), 0),
                .stack_gep_store_reg => try b.store32(buf, val, 0),
                .stack_gep_dst_store_reg => try b.store32(try b.gep(buf, idx, 4), val, 0),
                .heap_store_imm => try b.store32(pa, try b.constU64(7), 0),
                .heap_store_reg => try b.store32(pa, val, 0),
            }
            try b.store128(po, try b.v128(.vadd_u32x4, a0, b0), 0);
            try b.store128(po, try b.v128(.vadd_u32x4, a1, b1), 16);
            try b.ret(NONE);
            _ = try m_sb.addFunction(a, try b.finish());
        }
        var sw = StoreBarrierWitness{ .a = a };
        decode.witness = &sw.witness;
        defer decode.witness = null;
        var img = try x86.compileModuleFor(a, &m_sb, .native, avx2_cpu);
        defer img.deinit(a);
        try testing.expect(sw.rejected_at_store);
    }
}

test "x86 AVX2 and AVX-512 share incoming homes across skippable loop and exit phis without extra copies" {
    const a = testing.allocator;
    const host = @import("builtin");
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };
    const avx512_cpu: CpuFeatures = .{
        .avx = true,
        .avx2 = true,
        .fma = true,
        .avx512f = true,
        .avx512bw = true,
        .avx512dq = true,
        .avx512vl = true,
    };

    // 1. Positive: skippable 2-lane AVX2/FMA (4x f32x4) loop where loop-header and exit phis share incoming values.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "skip_2lane_fma", &.{ .ptr, .ptr, .u64, .ptr }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const pa = try b.param(0);
        const pb = try b.param(1);
        const n = try b.param(2);
        const po = try b.param(3);
        const zero = try b.v128(.vsplat64, try b.constU64(0), NONE);
        try b.declareVar(0, .u64);
        for (1..5) |v| try b.declareVar(@intCast(v), .f32x4);
        try b.writeVar(0, entry, try b.constU64(0));
        for (1..5) |v| try b.writeVar(@intCast(v), entry, zero);
        try b.branch(try b.cmp(.cmp_ult, try b.constU64(0), n), head, exit);

        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const base_a = try b.gep(pa, i, 64);
        const base_b = try b.gep(pb, i, 64);
        for (0..4) |k| {
            const off: u32 = @intCast(k * 16);
            const acc = try b.readVar(@intCast(k + 1), head);
            const va = try b.load128(.f32x4, base_a, off);
            const vb = try b.load128(.f32x4, base_b, off);
            try b.writeVar(@intCast(k + 1), head, try b.vfma(.f32x4, va, vb, acc));
        }
        const next_i = try b.add(i, try b.constU64(1));
        try b.writeVar(0, head, next_i);
        try b.branch(try b.cmp(.cmp_ult, next_i, n), head, exit);
        try b.sealBlock(head);

        b.switchToBlock(exit);
        try b.sealBlock(exit);
        for (0..4) |k| try b.store128(po, try b.readVar(@intCast(k + 1), exit), @intCast(k * 16));
        try b.ret(NONE);
        const id = try m.addFunction(a, try b.finish());

        for ([_]struct { mode: x86.CodegenMode, cpu: CpuFeatures }{
            .{ .mode = .native, .cpu = avx2_cpu },
            .{ .mode = .native_windows, .cpu = avx2_cpu },
            .{ .mode = .native, .cpu = avx512_cpu },
        }) |cfg| {
            var img = try x86.compileModuleFor(a, &m, cfg.mode, cfg.cpu);
            defer img.deinit(a);
            const code = img.functionBytes(id);
            const stats = inspectAvx2(code);
            try testing.expect(stats.vzeroupper_before_all_exits);
            if (!cfg.cpu.avx512f) {
                // Find the hot loop span (backward branch target..branch) and assert zero 256-bit `vmovdqa` copies
                // inside it (without incoming-home sharing, each of the 2 YMM accumulators emits 2 copies/iter).
                var loop_start: u32 = 0;
                var loop_end: u32 = 0;
                var pos: u32 = 0;
                const isa = decode.Decoder{ .code = code };
                while (pos < code.len) {
                    const st = isa.decode(pos) orelse break;
                    if ((st.kind == .cond or st.kind == .jump) and st.target >= 0 and st.target < pos) {
                        loop_start = @intCast(st.target);
                        loop_end = st.next;
                        break;
                    }
                    pos = st.next;
                }
                try testing.expect(loop_end > loop_start);
                var loop_ymm_copies: usize = 0;
                pos = loop_start;
                while (pos < loop_end) {
                    const st = isa.decode(pos) orelse break;
                    const ins = code[pos..st.next];
                    if (ins.len >= 4 and ins[0] == 0xc5 and (ins[1] & 7) == 5 and
                        (ins[2] == 0x6f or ins[2] == 0x7f) and ins[3] >= 0xc0)
                    {
                        loop_ymm_copies += 1;
                    } else if (ins.len >= 5 and ins[0] == 0xc4 and (ins[1] & 0x1f) == 1 and
                        (ins[2] & 7) == 5 and (ins[3] == 0x6f or ins[3] == 0x7f) and ins[4] >= 0xc0)
                    {
                        loop_ymm_copies += 1;
                    }
                    pos = st.next;
                }
                try testing.expectEqual(@as(usize, 0), loop_ymm_copies);
            } else {
                try testing.expect(stats.vex_l1_total + stats.evex_256_total >= 4);
            }
        }

        if (comptime host.cpu.arch == .x86_64) {
            const hcpu = CpuFeatures.native();
            if (hcpu.avx2 and hcpu.fma) {
                var img = try x86.compileModuleFor(a, &m, .native, avx2_cpu);
                defer img.deinit(a);
                var arena = try @import("../jit.zig").JitArena.load(a, &img);
                defer arena.deinit();
                const run_fn = try arena.getFn(
                    *const fn ([*]const f32, [*]const f32, u64, [*]f32) callconv(.{ .x86_64_sysv = .{} }) void,
                    id,
                );
                var va: [7 * 16]f32 = undefined;
                var vb: [7 * 16]f32 = undefined;
                for (0..va.len) |k| {
                    va[k] = @as(f32, @floatFromInt(k + 1)) * 0.25;
                    vb[k] = @as(f32, @floatFromInt(va.len - k)) * 0.125;
                }
                for ([_]u64{ 0, 1, 2, 7 }) |cnt| {
                    var got: [16]f32 = @splat(-1.0);
                    var want: [16]f32 = @splat(0.0);
                    run_fn(&va, &vb, cnt, &got);
                    for (0..cnt) |step| {
                        for (0..16) |lane| {
                            want[lane] = @mulAdd(f32, va[step * 16 + lane], vb[step * 16 + lane], want[lane]);
                        }
                    }
                    for (0..16) |lane| try testing.expectEqual(want[lane], got[lane]);
                }
            }
        }
    }

    // 1b. AVX-512 quad skippable loop (4x f32x4 vmul+vadd): shares quad_inc across loop & exit phis.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "skip_quad_dot", &.{ .ptr, .ptr, .u64, .ptr }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const pa = try b.param(0);
        const pb = try b.param(1);
        const n = try b.param(2);
        const po = try b.param(3);
        const zero = try b.v128(.vsplat64, try b.constU64(0), NONE);
        try b.declareVar(0, .u64);
        for (1..5) |v| try b.declareVar(@intCast(v), .f32x4);
        try b.writeVar(0, entry, try b.constU64(0));
        for (1..5) |v| try b.writeVar(@intCast(v), entry, zero);
        try b.branch(try b.cmp(.cmp_ult, try b.constU64(0), n), head, exit);

        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const base_a = try b.gep(pa, i, 64);
        const base_b = try b.gep(pb, i, 64);
        for (0..4) |k| {
            const off: u32 = @intCast(k * 16);
            const acc = try b.readVar(@intCast(k + 1), head);
            const va = try b.load128(.f32x4, base_a, off);
            const vb = try b.load128(.f32x4, base_b, off);
            const prod = try b.v128(.vmul_f32x4, va, vb);
            try b.writeVar(@intCast(k + 1), head, try b.v128(.vadd_f32x4, acc, prod));
        }
        const next_i = try b.add(i, try b.constU64(1));
        try b.writeVar(0, head, next_i);
        try b.branch(try b.cmp(.cmp_ult, next_i, n), head, exit);
        try b.sealBlock(head);

        b.switchToBlock(exit);
        try b.sealBlock(exit);
        for (0..4) |k| try b.store128(po, try b.readVar(@intCast(k + 1), exit), @intCast(k * 16));
        try b.ret(NONE);
        const id = try m.addFunction(a, try b.finish());
        var img = try x86.compileModuleFor(a, &m, .native, avx512_cpu);
        defer img.deinit(a);
        const stats = inspectAvx2(img.functionBytes(id));
        try testing.expect(stats.evex_512_total >= 4);
        try testing.expect(stats.vzeroupper_before_all_exits);
    }

    // 2. Negative control: two paired phis disagreeing on a common predecessor must keep distinct incoming homes.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "disagree_paired_phis", &.{ .u64, .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const alt = try b.createBlock();
        const join_a = try b.createBlock();
        const join_b = try b.createBlock();
        b.switchToBlock(entry);
        const flag = try b.param(0);
        const pa = try b.param(1);
        const pb = try b.param(2);
        const po = try b.param(3);
        const a0 = try b.load128(.f32x4, pa, 0);
        const a1 = try b.load128(.f32x4, pa, 16);
        const b0 = try b.load128(.f32x4, pb, 0);
        const b1 = try b.load128(.f32x4, pb, 16);
        try b.declareVar(0, .f32x4);
        try b.declareVar(1, .f32x4);
        try b.declareVar(2, .f32x4);
        try b.declareVar(3, .f32x4);
        try b.writeVar(0, entry, a0);
        try b.writeVar(1, entry, a1);
        try b.writeVar(2, entry, b0);
        try b.writeVar(3, entry, b1);
        try b.branch(flag, join_a, alt);

        b.switchToBlock(alt);
        const s0 = try b.v128(.vadd_f32x4, a0, b0);
        const s1 = try b.v128(.vadd_f32x4, a1, b1);
        try b.writeVar(0, alt, s0);
        try b.writeVar(1, alt, s1);
        try b.writeVar(2, alt, s0);
        try b.writeVar(3, alt, s1);
        try b.branch(try b.cmp(.cmp_eq, flag, try b.constU64(0)), join_b, join_a);

        b.switchToBlock(join_a);
        try b.sealBlock(join_a);
        try b.store128(po, try b.readVar(0, join_a), 0);
        try b.store128(po, try b.readVar(1, join_a), 16);
        try b.ret(NONE);

        b.switchToBlock(join_b);
        try b.sealBlock(join_b);
        try b.store128(po, try b.readVar(2, join_b), 0);
        try b.store128(po, try b.readVar(3, join_b), 16);
        try b.ret(NONE);

        const id = try m.addFunction(a, try b.finish());
        var img = try x86.compileModuleFor(a, &m, .native, avx2_cpu);
        defer img.deinit(a);
        if (comptime host.cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var arena = try @import("../jit.zig").JitArena.load(a, &img);
                defer arena.deinit();
                const run_fn = try arena.getFn(
                    *const fn (u64, [*]const f32, [*]const f32, [*]f32) callconv(.{ .x86_64_sysv = .{} }) void,
                    id,
                );
                const va = [8]f32{ 1, 2, 3, 4, 5, 6, 7, 8 };
                const vb = [8]f32{ 10, 20, 30, 40, 50, 60, 70, 80 };
                var got: [8]f32 = @splat(0);
                run_fn(1, &va, &vb, &got);
                for (0..8) |k| try testing.expectEqual(va[k], got[k]);
                run_fn(0, &va, &vb, &got);
                for (0..8) |k| try testing.expectEqual(va[k] + vb[k], got[k]);
            }
        }
    }
}

test "avx2_pair shares rotated phi incoming homes to eliminate redundant backedge vmovdqa and runs unrolled 256-bit loops" {
    const a = testing.allocator;
    const avx2_fma: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };

    // 1. Rotated 256-bit `vfma` reduction loop with 2-pred exit phi shares `wide_inc` (zero YMM reg-reg copies).
    {
        var b = try ssa.SsaBuilder.init(a, "dot_fma_rotated", &.{ .ptr, .ptr, .u64 }, .f32);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const pa = try b.param(0);
        const pb = try b.param(1);
        const n = try b.param(2);
        const z = try b.v128(.vsplat64, try b.constU64(0), NONE);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .f32x4);
        try b.declareVar(2, .f32x4);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, z);
        try b.writeVar(2, entry, z);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const a0 = try b.readVar(1, head);
        const a1 = try b.readVar(2, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const ap = try b.gep(pa, i, 32);
        const bp = try b.gep(pb, i, 32);
        try b.writeVar(1, body, try b.vfma(.f32x4, try b.load128(.f32x4, ap, 0), try b.load128(.f32x4, bp, 0), a0));
        try b.writeVar(2, body, try b.vfma(.f32x4, try b.load128(.f32x4, ap, 16), try b.load128(.f32x4, bp, 16), a1));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        const merged = try b.v128(.vadd_f32x4, a0, a1);
        try b.ret(try b.reinterpret(try b.v128(.vword0, merged, NONE), .f32));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, try b.finish());
        const opt = @import("../../ir/opt.zig");
        _ = try opt.optimizeModule(a, &m);

        var img = try x86.compileModuleFor(a, &m, .native, avx2_fma);
        defer img.deinit(a);
        // Expect 256-bit FMA instructions and zero redundant YMM reg-reg `vmovdqa` copies (`C5 FD 6F` / `C5 7D 6F` /
        // `C4 C1 7D 6F`).
        const code = img.functionBytes(0);
        var fma_count: usize = 0;
        var vmovdqa_ymm: usize = 0;
        var pos: usize = 0;
        while (pos + 4 <= code.len) : (pos += 1) {
            if (code[pos] == 0xc4 and (code[pos + 1] & 0x1f) == 0x02 and code[pos + 3] == 0xb8) fma_count += 1;
            if (code[pos] == 0xc5 and (code[pos + 1] & 0x7f) == 0x7d and code[pos + 2] == 0x6f) vmovdqa_ymm += 1;
            if (code[pos] == 0xc4 and (code[pos + 1] & 0x1f) == 0x01 and (code[pos + 2] & 0x7f) == 0x7d and
                code[pos + 3] == 0x6f)
            {
                vmovdqa_ymm += 1;
            }
        }
        try testing.expect(fma_count >= 5);
        try testing.expectEqual(@as(usize, 0), vmovdqa_ymm);
    }

    // 2. End-to-end unrolled + 4x split 256-bit `sum_i32` compiles cleanly and passes JIT execution across 0..17.
    {
        var b = try ssa.SsaBuilder.init(a, "sum_i32_unrolled_jit", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const z = try b.v128(.vsplat64, try b.constU64(0), NONE);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u32x4);
        try b.declareVar(2, .u32x4);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, z);
        try b.writeVar(2, entry, z);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const a0 = try b.readVar(1, head);
        const a1 = try b.readVar(2, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const bp = try b.gep(p, i, 32);
        try b.writeVar(1, body, try b.v128(.vadd_u32x4, a0, try b.load128(.u32x4, bp, 0)));
        try b.writeVar(2, body, try b.v128(.vadd_u32x4, a1, try b.load128(.u32x4, bp, 16)));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(try b.v128(.vsum_u32x4, try b.v128(.vadd_u32x4, a0, a1), NONE));

        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, try b.finish());
        const opt = @import("../../ir/opt.zig");
        _ = try opt.optimizeModule(a, &m);

        var img = try x86.compileModuleFor(a, &m, .native, avx2_fma);
        defer img.deinit(a);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var jit = try @import("../jit.zig").JitArena.load(a, &img);
                defer jit.deinit();
                const func = try jit.getFn(*const fn ([*]const u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
                var buf: [18 * 8]u32 = undefined;
                for (0..buf.len) |k| buf[k] = @truncate(@as(u64, k + 1) *% 2654435761);
                for (0..18) |n_val| {
                    var lanes: [4]u32 = @splat(0);
                    for (0..n_val * 8) |k| lanes[k & 3] +%= buf[k];
                    const want: u64 = @as(u64, lanes[0]) + lanes[1] + lanes[2] + lanes[3];
                    try testing.expectEqual(want, func(&buf, n_val));
                }
            }
        }
    }

    // 3. End-to-end unrolled 256-bit `.encoded` (`vpshufb`) map loop passes JIT execution across 0..17.
    {
        const vpshufb_lo = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x00, .onto = false }).encode();
        const vpshufb_hi = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x00, .onto = true }).encode();
        var b = try ssa.SsaBuilder.init(a, "pshufb_unrolled_jit", &.{ .ptr, .ptr, .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const src = try b.param(0);
        const dst = try b.param(1);
        const lut = try b.param(2);
        const n = try b.param(3);
        const t0 = try b.load128(.u8x16, lut, 0);
        const t1 = try b.load128(.u8x16, lut, 16);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const sp = try b.gep(src, i, 32);
        const dp = try b.gep(dst, i, 32);
        const x0 = try b.load128(.u8x16, sp, 0);
        const x1 = try b.load128(.u8x16, sp, 16);
        try b.store128(dp, try b.encoded(vpshufb_lo, .u8x16, &.{ t0, t1, x0, x1 }), 0);
        try b.store128(dp, try b.encoded(vpshufb_hi, .u8x16, &.{ t0, t1, x0, x1 }), 16);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(NONE);

        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, try b.finish());
        const opt = @import("../../ir/opt.zig");
        _ = try opt.optimizeModule(a, &m);

        var img = try x86.compileModuleFor(a, &m, .native, avx2_fma);
        defer img.deinit(a);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var jit = try @import("../jit.zig").JitArena.load(a, &img);
                defer jit.deinit();
                const func = try jit.getFn(
                    *const fn ([*]const u8, [*]u8, [*]const u8, u64) callconv(.{ .x86_64_sysv = .{} }) void,
                    0,
                );
                var lut_buf: [32]u8 = undefined;
                for (0..16) |k| {
                    lut_buf[k] = "0123456789abcdef"[k];
                    lut_buf[k + 16] = "fedcba9876543210"[k];
                }
                var src_buf: [18 * 32]u8 = undefined;
                for (0..src_buf.len) |k| src_buf[k] = @truncate((k * 7 + 3) & 0x0f);
                for (0..18) |n_val| {
                    var dst_buf: [18 * 32]u8 = @splat(0xaa);
                    func(&src_buf, &dst_buf, &lut_buf, n_val);
                    for (0..n_val * 32) |k| {
                        const lane_base: usize = if ((k & 16) == 0) 0 else 16;
                        try testing.expectEqual(lut_buf[lane_base + src_buf[k]], dst_buf[k]);
                    }
                    for (n_val * 32..dst_buf.len) |k| try testing.expectEqual(@as(u8, 0xaa), dst_buf[k]);
                }
            }
        }
    }

    // 4. `togetherScalar` / `togetherPaired` / `edgeAlreadyWrote`: matching shared predecessors share one incoming
    //    slot and emit one write, while conflicting shared predecessors keep independent incoming slots.
    {
        var arena = heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const s = arena.allocator();
        var f: Function = .{ .name = "together_edges" };
        for (0..2) |i| try f.insts.append(s, .{ .op = .phi, .ty = .u64x2, .lhs = @intCast(i * 2), .rhs = 2 });
        for (0..4) |i| try f.phi_incomings.append(s, .{ .block = @intCast(i), .value = @intCast(i + 2) });
        const incoming = [_]Id{ 9, NONE };
        try testing.expect(!togetherScalar(&f, &incoming, &.{0}, 9, 1));
        f.phi_incomings.items[2].block = 1;
        try testing.expect(!togetherScalar(&f, &incoming, &.{0}, 9, 1));
        f.phi_incomings.items[2].value = 3;
        try testing.expect(togetherScalar(&f, &incoming, &.{0}, 9, 1));

        for ([_]bool{ false, true }) |conflict| {
            var b = try ssa.SsaBuilder.init(
                a,
                if (conflict) "pair_conflict" else "pair_share",
                &.{ .ptr, .u64, .u64 },
                .void,
            );
            defer b.deinit();
            const entry = try b.createBlock();
            const left = try b.createBlock();
            const right = try b.createBlock();
            const join_a = try b.createBlock();
            const join_b = try b.createBlock();
            b.switchToBlock(entry);
            const p = try b.param(0);
            const c0 = try b.param(1);
            const c1 = try b.param(2);
            const x0 = try b.load128(.u64x2, p, 0);
            const x1 = try b.load128(.u64x2, p, 16);
            const y0 = try b.load128(.u64x2, p, 32);
            const y1 = try b.load128(.u64x2, p, 48);
            try b.declareVar(0, .u64x2);
            try b.declareVar(1, .u64x2);
            try b.declareVar(2, .u64x2);
            try b.declareVar(3, .u64x2);
            try b.branch(c0, left, right);
            b.switchToBlock(left);
            try b.writeVar(0, left, x0);
            try b.writeVar(1, left, x1);
            try b.writeVar(2, left, if (conflict) y0 else x0);
            try b.writeVar(3, left, if (conflict) y1 else x1);
            try b.branch(c1, join_a, join_b);
            b.switchToBlock(right);
            try b.writeVar(0, right, y0);
            try b.writeVar(1, right, y1);
            try b.writeVar(2, right, if (conflict) x0 else y0);
            try b.writeVar(3, right, if (conflict) x1 else y1);
            try b.branch(c1, join_a, join_b);
            try b.sealBlock(join_a);
            try b.sealBlock(join_b);
            b.switchToBlock(join_a);
            try b.store128(p, try b.readVar(0, join_a), 64);
            try b.store128(p, try b.readVar(1, join_a), 80);
            try b.ret(NONE);
            b.switchToBlock(join_b);
            try b.store128(p, try b.readVar(2, join_b), 64);
            try b.store128(p, try b.readVar(3, join_b), 80);
            try b.ret(NONE);
            var df = try b.finish();
            defer df.deinit(a);
            var lowered = (try lower(a, &df, avx2_fma)).?;
            defer lowered.deinit(a);
            try ssa.validateFunc(a, &lowered, null);
            var slots32: usize = 0;
            for (lowered.insts.items(.op), lowered.insts.items(.lhs)) |op, sz| {
                if (op == .stack_alloc and sz == 32) slots32 += 1;
            }
            if (conflict) try testing.expect(slots32 >= 6) else try testing.expect(slots32 <= 5);
        }
    }
}

test "avx2_pair folds paired f32-to-f64 widens into 256-bit vcvtps2pd mem-ops and verifies regalloc_check" {
    const a = testing.allocator;
    const checker = @import("../regalloc_check.zig");
    const host = @import("builtin");
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true };
    const avx512_vl_cpu: CpuFeatures = .{
        .avx = true,
        .avx2 = true,
        .fma = true,
        .avx512f = true,
        .avx512vl = true,
    };

    var m: ssa.Module = .{};
    defer m.deinit(a);
    const fn_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "dot_widen_vec", &.{ .ptr, .ptr, .u64 }, .f64);
        defer b.deinit();
        try b.declareVar(0, .u64);
        try b.declareVar(1, .f64x2);
        try b.declareVar(2, .f64x2);
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();

        b.switchToBlock(entry);
        const pa = try b.param(0);
        const pb = try b.param(1);
        const n = try b.param(2);
        const zero = try b.constU64(0);
        const zv = try b.v128(.vsplat64, zero, NONE);
        try b.writeVar(0, entry, zero);
        try b.writeVar(1, entry, zv);
        try b.writeVar(2, entry, zv);
        try b.branch(try b.cmp(.cmp_ult, zero, n), loop, exit);

        b.switchToBlock(loop);
        const idx = try b.readVar(0, loop);
        const acc0 = try b.readVar(1, loop);
        const acc1 = try b.readVar(2, loop);
        const off = try b.shl(idx, try b.constU64(4));
        const va = try b.load128(.f32x4, try b.add(pa, off), 0);
        const vb = try b.load128(.f32x4, try b.add(pb, off), 0);
        const fa0 = try b.v128(.vf32_to_f64_lo, va, NONE);
        const fa1 = try b.v128(.vf32_to_f64_hi, va, NONE);
        const fb0 = try b.v128(.vf32_to_f64_lo, vb, NONE);
        const fb1 = try b.v128(.vf32_to_f64_hi, vb, NONE);
        const p0 = try b.v128(.vmul_f64x2, fa0, fb0);
        const p1 = try b.v128(.vmul_f64x2, fa1, fb1);
        try b.writeVar(1, loop, try b.v128(.vadd_f64x2, acc0, p0));
        try b.writeVar(2, loop, try b.v128(.vadd_f64x2, acc1, p1));
        const next_i = try b.add(idx, try b.constU64(1));
        try b.writeVar(0, loop, next_i);
        try b.branch(try b.cmp(.cmp_ult, next_i, n), loop, exit);
        try b.sealBlock(loop);

        b.switchToBlock(exit);
        try b.sealBlock(exit);
        const s0 = try b.v128(.vsum_f64x2, try b.readVar(1, exit), NONE);
        const s1 = try b.v128(.vsum_f64x2, try b.readVar(2, exit), NONE);
        try b.ret(try b.fadd(s0, s1));
        break :blk try m.addFunction(a, try b.finish());
    };

    // Verify SSE2 baseline, AVX-128, AVX2 (folded `vcvtps2pd ymm, [mem]`), and AVX-512VL all compile & pass check.
    for ([_]CpuFeatures{ .{}, .{ .avx = true }, avx2_cpu, avx512_vl_cpu }) |cpu| {
        var img = try x86.compileModuleFor(a, &m, .native, cpu);
        defer img.deinit(a);
        const bytes = img.functionBytes(fn_id);
        const dec = decode.Decoder{ .code = bytes };
        var pos: u32 = 0;
        var widen_mem_ops: usize = 0;
        while (pos < bytes.len) {
            const st = dec.decode(pos).?;
            if (st.kind == .load and st.mem_arith == .widen_f32_f64 and st.width == 32) {
                widen_mem_ops += 1;
            }
            pos = st.next;
        }
        if (cpu.avx2) {
            try testing.expectEqual(@as(usize, 2), widen_mem_ops);
        } else {
            try testing.expectEqual(@as(usize, 0), widen_mem_ops);
        }
    }

    // Live JIT parity across SSE2 and AVX2 on unaligned buffers with -0.0, subnormals, and normal values.
    if (comptime host.cpu.arch == .x86_64) {
        for ([_]CpuFeatures{ .{}, avx2_cpu }) |cpu| {
            if (cpu.avx2 and !CpuFeatures.native().avx2) continue;
            var img = try x86.compileModuleFor(a, &m, .native, cpu);
            defer img.deinit(a);
            var jit = try @import("../jit.zig").JitArena.load(a, &img);
            defer jit.deinit();
            const run_dot = try jit.getFn(
                *const fn ([*]const u8, [*]const u8, u64) callconv(.{ .x86_64_sysv = .{} }) f64,
                fn_id,
            );
            var raw_a: [16 * 4 + 3]u8 = @splat(0);
            var raw_b: [16 * 4 + 3]u8 = @splat(0);
            var acc: [4]f64 = .{ 0.0, 0.0, 0.0, 0.0 };
            const sub: f32 = @bitCast(@as(u32, 0x0000_0001));
            for (0..16) |k| {
                const av: f32 = if (k == 0) -0.0 else if (k == 1) sub else @as(f32, @floatFromInt(k + 1)) * -0.375;
                const bv: f32 = if (k == 0) 1.0 else @as(f32, @floatFromInt(20 - k)) * 0.25;
                mem.writeInt(u32, raw_a[1 + k * 4 ..][0..4], @bitCast(av), .little);
                mem.writeInt(u32, raw_b[3 + k * 4 ..][0..4], @bitCast(bv), .little);
                acc[k % 4] += @as(f64, av) * @as(f64, bv);
            }
            const want: f64 = (acc[0] + acc[1]) + (acc[2] + acc[3]);
            const got = run_dot(raw_a[1..].ptr, raw_b[3..].ptr, 4);
            try testing.expectEqual(@as(u64, @bitCast(want)), @as(u64, @bitCast(got)));
            try testing.expectEqual(@as(u64, 0), @as(u64, @bitCast(run_dot(raw_a[1..].ptr, raw_b[3..].ptr, 0))));
            // Distinct qNaN payloads, sNaN, +Inf/-Inf, and -0.0 must match scalar SSE2 bit-for-bit under AVX2.
            var nf_a: [16]u8 = @splat(0);
            var nf_b: [16]u8 = @splat(0);
            const a_bits = [4]u32{ 0x7fc0_0011, 0x7f80_0001, 0x7f80_0000, 0x8000_0000 };
            const b_bits = [4]u32{ 0x7fc0_0022, 0x3f80_0000, 0x3f80_0000, 0x3f80_0000 };
            for (0..4) |k| {
                mem.writeInt(u32, nf_a[k * 4 ..][0..4], a_bits[k], .little);
                mem.writeInt(u32, nf_b[k * 4 ..][0..4], b_bits[k], .little);
            }
            const nf_got = run_dot(&nf_a, &nf_b, 1);
            var nf_want_acc: [4]f64 = .{ 0.0, 0.0, 0.0, 0.0 };
            for (0..4) |k| {
                const fa: f32 = @bitCast(a_bits[k]);
                const fb: f32 = @bitCast(b_bits[k]);
                nf_want_acc[k] += @as(f64, fa) * @as(f64, fb);
            }
            const nf_want = (nf_want_acc[0] + nf_want_acc[1]) + (nf_want_acc[2] + nf_want_acc[3]);
            try testing.expectEqual(@as(u64, @bitCast(nf_want)), @as(u64, @bitCast(nf_got)));
        }
    }

    // Negative verifier controls: corrupting folded `vcvtps2pd` disp, width, or mem_arith must fail regalloc_check.
    const MutKind = enum { wrong_disp, narrow_width, wrong_mem_arith, non_unary_c };
    const Dec = decode.Decoder;
    const MutIsa = struct {
        inner: Dec,
        kind: MutKind,
        hit: *bool,

        pub fn given(self: @This(), pos: u32, code: ssa.Encoded, sources: u8, words: bool) ?checker.Step {
            return self.inner.given(pos, code, sources, words);
        }

        pub fn decode(self: @This(), pos: u32) ?checker.Step {
            var s = self.inner.decode(pos) orelse return null;
            if (s.kind == .load and s.mem_arith == .widen_f32_f64) {
                self.hit.* = true;
                switch (self.kind) {
                    .wrong_disp => s.disp += 16,
                    .narrow_width => s.width = 16,
                    .wrong_mem_arith => s.mem_arith = .any,
                    .non_unary_c => s.c = checker.FP + 4,
                }
            }
            return s;
        }
    };
    const WitnessBox = struct {
        w: decode.Witness,
        kind: MutKind,
        called: bool = false,
        hit: bool = false,
        rejected: bool = false,

        fn see(base: *decode.Witness, in: checker.Input, isa: decode.Decoder) void {
            const self: *@This() = @fieldParentPtr("w", base);
            self.called = true;
            var hit = false;
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const res = checker.For(MutIsa).prove(
                arena.allocator(),
                in,
                .{ .inner = isa, .kind = self.kind, .hit = &hit },
            );
            if (hit) {
                self.hit = true;
                if (res) |_| {} else |e| if (e == error.WrongAllocation) self.rejected = true;
            }
        }
    };
    for ([_]MutKind{ .wrong_disp, .narrow_width, .wrong_mem_arith, .non_unary_c }) |kind| {
        var box: WitnessBox = .{ .w = .{ .see = WitnessBox.see }, .kind = kind };
        decode.witness = &box.w;
        defer decode.witness = null;
        var img = try x86.compileModuleFor(a, &m, .native, avx2_cpu);
        defer img.deinit(a);
        try testing.expect(box.called and box.hit and box.rejected);
    }

    // Also verify reg-reg 256-bit `vcvtps2pd ymm, xmm` negative checks (wrong width, extra operand, non-FP source).
    var m_rr: ssa.Module = .{};
    defer m_rr.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "widen_rr", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        const v = try b.load128(.f32x4, src, 0);
        // Extra use of `v` keeps `vload128` unfolded so AVX2 emits reg-reg `vcvtps2pd ymm, xmm`.
        try b.store128(dst, v, 32);
        const lo = try b.v128(.vf32_to_f64_lo, v, NONE);
        const hi = try b.v128(.vf32_to_f64_hi, v, NONE);
        try b.store128(dst, lo, 0);
        try b.store128(dst, hi, 16);
        try b.ret(NONE);
        _ = try m_rr.addFunction(a, try b.finish());
    }
    const RrMutKind = enum { wide512_on_256, extra_b, non_fp_src };
    const RrMutIsa = struct {
        inner: Dec,
        kind: RrMutKind,
        hit: *bool,

        pub fn given(self: @This(), pos: u32, code: ssa.Encoded, sources: u8, words: bool) ?checker.Step {
            return self.inner.given(pos, code, sources, words);
        }

        pub fn decode(self: @This(), pos: u32) ?checker.Step {
            var s = self.inner.decode(pos) orelse return null;
            if (s.kind == .op and s.width == 32 and s.b == checker.NO and s.c == checker.NO and
                s.rd >= checker.FP and s.a >= checker.FP)
            {
                self.hit.* = true;
                switch (self.kind) {
                    .wide512_on_256 => s.width = 64,
                    .extra_b => s.b = s.a,
                    .non_fp_src => s.a = 0,
                }
            }
            return s;
        }
    };
    const RrWitnessBox = struct {
        w: decode.Witness,
        kind: RrMutKind,
        hit: bool = false,
        rejected: bool = false,

        fn see(base: *decode.Witness, in: checker.Input, isa: decode.Decoder) void {
            const self: *@This() = @fieldParentPtr("w", base);
            var hit = false;
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const res = checker.For(RrMutIsa).prove(
                arena.allocator(),
                in,
                .{ .inner = isa, .kind = self.kind, .hit = &hit },
            );
            if (hit) {
                self.hit = true;
                if (res) |_| {} else |e| if (e == error.WrongAllocation) self.rejected = true;
            }
        }
    };
    for ([_]RrMutKind{ .wide512_on_256, .extra_b, .non_fp_src }) |kind| {
        var box: RrWitnessBox = .{ .w = .{ .see = RrWitnessBox.see }, .kind = kind };
        decode.witness = &box.w;
        defer decode.witness = null;
        var img = try x86.compileModuleFor(a, &m_rr, .native, avx2_cpu);
        defer img.deinit(a);
        try testing.expect(box.hit and box.rejected);
    }
}

test "x86 avx2_pair widens peek128 byte-scans, tbl lookups, mask64/joined_masks, and prefix nonzero" {
    const a = testing.allocator;
    const host = @import("builtin");

    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. 64-byte `peek128` span+equality byte-scan (`mask64` shape from `loop_search`: `< 32 || == '"' || == '\\'`).
    const scan_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "peek_scan64", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ptr = try b.param(0);
        const c_bias = try b.v128(.vsplat64, try b.constU64(0x8080_8080_8080_8080), NONE);
        const c_lim = try b.v128(.vsplat64, try b.constU64(0xa0a0_a0a0_a0a0_a0a0), NONE);
        const c_q = try b.v128(.vsplat64, try b.constU64(0x2222_2222_2222_2222), NONE);
        const c_bs = try b.v128(.vsplat64, try b.constU64(0x5c5c_5c5c_5c5c_5c5c), NONE);
        var ms: [4]Id = undefined;
        for (&ms, 0..) |*dst, k| {
            const x = try b.peek128(ptr, @intCast(16 * k));
            const ctrl = try b.v128(.vgt_i8x16, c_lim, try b.v128(.vsub_u8x16, x, c_bias));
            const eq_q = try b.v128(.veq_u8x16, x, c_q);
            const eq_bs = try b.v128(.veq_u8x16, x, c_bs);
            const hit = try b.v128(.vor128, try b.v128(.vor128, ctrl, eq_q), eq_bs);
            dst.* = try b.v128(.vmask_u8x16, hit, NONE);
        }
        const lo = try b.bitOr(ms[0], try b.shl(ms[1], try b.constU64(16)));
        const hi = try b.bitOr(ms[2], try b.shl(ms[3], try b.constU64(16)));
        try b.ret(try b.bitOr(lo, try b.shl(hi, try b.constU64(32))));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. 64-byte `peek128` nibble-table `tbl` byte-scan (`vpshufb` 256/512 + `vmask_u8x16` 256/512).
    const tbl_scan_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "peek_tbl_scan64", &.{ .ptr, .ptr, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ptr = try b.param(0);
        const t_lo = try b.load128(.u8x16, try b.param(1), 0);
        const t_hi = try b.load128(.u8x16, try b.param(2), 0);
        const half = try b.v128(.vsplat64, try b.constU64(0x0f0f_0f0f_0f0f_0f0f), NONE);
        const zero = try b.v128(.vsplat64, try b.constU64(0), NONE);
        var ms: [4]Id = undefined;
        for (&ms, 0..) |*dst, k| {
            const x = try b.peek128(ptr, @intCast(16 * k));
            const hi_nib = try b.turned(.vshri, x, .{ .width = 8, .by = 4 });
            const lo_nib = try b.v128(.vand128, x, half);
            const common = try b.v128(.vand128, try b.v128(.tbl, t_lo, lo_nib), try b.v128(.tbl, t_hi, hi_nib));
            dst.* = try b.v128(.vmask_u8x16, try b.v128(.vgt_i8x16, common, zero), NONE);
        }
        const lo = try b.bitOr(ms[0], try b.shl(ms[1], try b.constU64(16)));
        const hi = try b.bitOr(ms[2], try b.shl(ms[3], try b.constU64(16)));
        try b.ret(try b.bitOr(lo, try b.shl(hi, try b.constU64(32))));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Direct 32-byte `tbl` store covering out-of-range indices `16..255` (must yield 0).
    const tbl_store_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "tbl_wide_store", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const tbl = try b.load128(.u8x16, try b.param(0), 0);
        const src = try b.param(1);
        const dst = try b.param(2);
        const x0 = try b.load128(.u8x16, src, 0);
        const x1 = try b.load128(.u8x16, src, 16);
        try b.store128(dst, try b.v128(.tbl, tbl, x0), 0);
        try b.store128(dst, try b.v128(.tbl, tbl, x1), 16);
        try b.ret(NONE);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 4. Left-associated 64-bit `joined_masks`: `((m0 | (m1 << 16)) | (m2 << 32)) | (m3 << 48)`.
    const joined_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "joined_masks64", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ptr = try b.param(0);
        const needle = try b.v128(.splat, try b.param(1), NONE);
        var ms: [4]Id = undefined;
        for (&ms, 0..) |*dst, k| {
            const x = try b.load128(.u8x16, ptr, @intCast(16 * k));
            dst.* = try b.v128(.vmask_u8x16, try b.v128(.veq_u8x16, x, needle), NONE);
        }
        const a01 = try b.bitOr(ms[0], try b.shl(ms[1], try b.constU64(16)));
        const a012 = try b.bitOr(a01, try b.shl(ms[2], try b.constU64(32)));
        try b.ret(try b.bitOr(a012, try b.shl(ms[3], try b.constU64(48))));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 5. `loop_search.prefix` ASCII nonzero check: 4x `peek128` -> balanced OR -> `max(_ & 0x80)` -> branch.
    const prefix_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "prefix_ascii64", &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hit = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const p0 = try b.peek128(ptr, 0);
        const p1 = try b.peek128(ptr, 16);
        const p2 = try b.peek128(ptr, 32);
        const p3 = try b.peek128(ptr, 48);
        const lo_hi = try b.v128(.vor128, p0, p2);
        const hi_hi = try b.v128(.vor128, p1, p3);
        const diff = try b.v128(.vor128, lo_hi, hi_hi);
        const hi_bits = try b.v128(.vsplat64, try b.constU64(0x8080_8080_8080_8080), NONE);
        const mx = try b.v128(.max, try b.v128(.vand128, diff, hi_bits), NONE);
        try b.branch(mx, hit, ok);
        b.switchToBlock(hit);
        try b.ret(try b.constU64(1));
        b.switchToBlock(ok);
        try b.ret(try b.constU64(0));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 6. Negative controls: swapped `m1 | (m0 << 16)` and intervening store between `peek128`s.
    const swapped_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_swapped_mask", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ptr = try b.param(0);
        const needle = try b.v128(.splat, try b.param(1), NONE);
        const v0 = try b.load128(.u8x16, ptr, 0);
        const v1 = try b.load128(.u8x16, ptr, 16);
        const m0 = try b.v128(.vmask_u8x16, try b.v128(.veq_u8x16, v0, needle), NONE);
        const m1 = try b.v128(.vmask_u8x16, try b.v128(.veq_u8x16, v1, needle), NONE);
        try b.ret(try b.bitOr(m1, try b.shl(m0, try b.constU64(16))));
        break :blk try m.addFunction(a, try b.finish());
    };

    const barrier_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_peek_store_barrier", &.{ .ptr, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ptr = try b.param(0);
        const v0 = try b.peek128(ptr, 0);
        try b.store8(try b.param(1), try b.constU64(0x80), 0);
        const v1 = try b.peek128(ptr, 16);
        const m0 = try b.v128(.vmask_u8x16, v0, NONE);
        const m1 = try b.v128(.vmask_u8x16, v1, NONE);
        try b.ret(try b.bitOr(m0, try b.shl(m1, try b.constU64(16))));
        break :blk try m.addFunction(a, try b.finish());
    };

    const multi_use_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_multi_use_mask", &.{ .ptr, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ptr = try b.param(0);
        const v0 = try b.load128(.u8x16, ptr, 0);
        const v1 = try b.load128(.u8x16, ptr, 16);
        const m0 = try b.v128(.vmask_u8x16, v0, NONE);
        const m1 = try b.v128(.vmask_u8x16, v1, NONE);
        try b.store64(try b.param(1), m0, 0);
        try b.ret(try b.bitOr(m0, try b.shl(m1, try b.constU64(16))));
        break :blk try m.addFunction(a, try b.finish());
    };

    const narrow_shl_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_narrow_shl_mask", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ptr = try b.param(0);
        const v0 = try b.load128(.u8x16, ptr, 0);
        const v1 = try b.load128(.u8x16, ptr, 16);
        const m0 = try b.v128(.vmask_u8x16, v0, NONE);
        const m1 = try b.v128(.vmask_u8x16, v1, NONE);
        const sh16 = try b.binop(.shl, .u16, m1, try b.constU64(16));
        try b.ret(try b.bitOr(m0, sh16));
        break :blk try m.addFunction(a, try b.finish());
    };

    const div_store_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_div_store_barrier", &.{ .ptr, .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        const v0 = try b.peek128(src, 0);
        const v1 = try b.peek128(src, 16);
        try b.store128(dst, v0, 0);
        const q = try b.udiv(try b.param(2), try b.param(3));
        try b.store128(dst, v1, 16);
        try b.ret(q);
        break :blk try m.addFunction(a, try b.finish());
    };

    const avx2_cpu: CpuFeatures = .{ .ssse3 = true, .sse4_1 = true, .avx = true, .avx2 = true };
    const avx512_cpu: CpuFeatures = .{
        .ssse3 = true,
        .sse4_1 = true,
        .avx = true,
        .avx2 = true,
        .avx512f = true,
        .avx512bw = true,
        .avx512dq = true,
        .avx512vl = true,
    };
    const avx512_nobw_cpu: CpuFeatures = .{
        .ssse3 = true,
        .sse4_1 = true,
        .avx = true,
        .avx2 = true,
        .avx512f = true,
        .avx512vl = true,
    };

    inline for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        // AVX2 verification + JIT execution.
        var img2 = try x86.compileModuleFor(a, &m, mode, avx2_cpu);
        defer img2.deinit(a);
        const s_scan2 = inspectAvx2(img2.functionBytes(scan_id));
        if (mode == .native) {
            try testing.expectEqual(@as(usize, 2), s_scan2.loads_256);
        } else {
            try testing.expect(s_scan2.loads_256 >= 2);
        }
        try testing.expectEqual(@as(usize, 2), s_scan2.vpmovmskb_256);
        try testing.expectEqual(@as(usize, 0), s_scan2.vextracti128);
        try testing.expect(s_scan2.vzeroupper_before_all_exits);

        const s_tbl2 = inspectAvx2(img2.functionBytes(tbl_scan_id));
        if (mode == .native) {
            try testing.expectEqual(@as(usize, 2), s_tbl2.loads_256);
        } else {
            try testing.expect(s_tbl2.loads_256 >= 2);
        }
        try testing.expectEqual(@as(usize, 4), s_tbl2.vpshufb_256);
        try testing.expectEqual(@as(usize, 2), s_tbl2.vpmovmskb_256);
        try testing.expectEqual(@as(usize, 0), s_tbl2.vextracti128);
        try testing.expect(s_tbl2.vzeroupper_before_all_exits);

        const s_tstore2 = inspectAvx2(img2.functionBytes(tbl_store_id));
        try testing.expectEqual(@as(usize, 1), s_tstore2.vpshufb_256);
        try testing.expectEqual(@as(usize, 1), s_tstore2.stores_256);
        try testing.expect(s_tstore2.vzeroupper_before_all_exits);

        const s_join2 = inspectAvx2(img2.functionBytes(joined_id));
        try testing.expectEqual(@as(usize, 2), s_join2.vpmovmskb_256);
        try testing.expectEqual(@as(usize, 0), s_join2.vextracti128);

        const s_pref2 = inspectAvx2(img2.functionBytes(prefix_id));
        try testing.expectEqual(@as(usize, 1), s_pref2.vpmovmskb_256);
        try testing.expectEqual(@as(usize, 0), s_pref2.vextracti128);
        try testing.expect(s_pref2.vzeroupper_before_all_exits);

        // Negative controls must NOT emit 256-bit vpmovmskb or merge stores across trapping division.
        try testing.expectEqual(@as(usize, 0), inspectAvx2(img2.functionBytes(swapped_id)).vpmovmskb_256);
        try testing.expectEqual(@as(usize, 0), inspectAvx2(img2.functionBytes(barrier_id)).loads_256);
        try testing.expectEqual(@as(usize, 0), inspectAvx2(img2.functionBytes(barrier_id)).vpmovmskb_256);
        try testing.expectEqual(@as(usize, 0), inspectAvx2(img2.functionBytes(multi_use_id)).vpmovmskb_256);
        try testing.expectEqual(@as(usize, 0), inspectAvx2(img2.functionBytes(narrow_shl_id)).vpmovmskb_256);
        try testing.expectEqual(@as(usize, 0), inspectAvx2(img2.functionBytes(div_store_id)).stores_256);

        // AVX-512BW verification (full 64-byte ZMM single-pass scan + vpmovb2m + kmovq).
        var img512 = try x86.compileModuleFor(a, &m, mode, avx512_cpu);
        defer img512.deinit(a);
        const s_scan512 = inspectAvx2(img512.functionBytes(scan_id));
        try testing.expectEqual(@as(usize, 1), s_scan512.loads_512);
        try testing.expectEqual(@as(usize, 1), s_scan512.vpmovb2m_512);
        try testing.expectEqual(@as(usize, 1), s_scan512.kmovq);
        try testing.expectEqual(@as(usize, 0), s_scan512.vextract64x4);
        try testing.expect(s_scan512.vzeroupper_before_all_exits);

        const s_tbl512 = inspectAvx2(img512.functionBytes(tbl_scan_id));
        try testing.expectEqual(@as(usize, 1), s_tbl512.loads_512);
        try testing.expectEqual(@as(usize, 2), s_tbl512.vpshufb_512);
        try testing.expectEqual(@as(usize, 1), s_tbl512.vpmovb2m_512);
        try testing.expectEqual(@as(usize, 1), s_tbl512.kmovq);
        try testing.expectEqual(@as(usize, 0), s_tbl512.vextract64x4);

        const s_join512 = inspectAvx2(img512.functionBytes(joined_id));
        try testing.expectEqual(@as(usize, 1), s_join512.loads_512);
        try testing.expectEqual(@as(usize, 1), s_join512.vpmovb2m_512);
        try testing.expectEqual(@as(usize, 1), s_join512.kmovq);

        // AVX-512F+VL without BW must still compile and pass regalloc_check cleanly.
        var img_nobw = try x86.compileModuleFor(a, &m, mode, avx512_nobw_cpu);
        defer img_nobw.deinit(a);
        try testing.expect(inspectAvx2(img_nobw.functionBytes(scan_id)).vzeroupper_before_all_exits);

        if (comptime host.cpu.arch == .x86_64) {
            const host_cpu = CpuFeatures.native();
            if (host_cpu.avx and host_cpu.avx2) {
                const abi: std.builtin.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var jit = try @import("../jit.zig").JitArena.load(a, &img2);
                defer jit.deinit();
                const runScan = try jit.getFn(*const fn ([*]const u8) callconv(abi) u64, scan_id);
                const runTblScan = try jit.getFn(
                    *const fn ([*]const u8, [*]const u8, [*]const u8) callconv(abi) u64,
                    tbl_scan_id,
                );
                const runTblStore = try jit.getFn(
                    *const fn ([*]const u8, [*]const u8, [*]u8) callconv(abi) void,
                    tbl_store_id,
                );
                const runJoined = try jit.getFn(*const fn ([*]const u8, u64) callconv(abi) u64, joined_id);
                const runPrefix = try jit.getFn(*const fn ([*]const u8) callconv(abi) u64, prefix_id);
                const runSwapped = try jit.getFn(*const fn ([*]const u8, u64) callconv(abi) u64, swapped_id);
                const runBarrier = try jit.getFn(*const fn ([*]const u8, [*]u8) callconv(abi) u64, barrier_id);
                const runMulti = try jit.getFn(*const fn ([*]const u8, [*]u64) callconv(abi) u64, multi_use_id);
                const runNarrowShl = try jit.getFn(*const fn ([*]const u8) callconv(abi) u64, narrow_shl_id);

                // 1. Test `peek_scan64` at every position 0..63, unaligned offsets, and all special byte classes.
                var buf_unaligned: [71]u8 = @splat('A');
                for ([_]usize{ 0, 1, 3, 7 }) |unalign| {
                    const slice = buf_unaligned[unalign..][0..64];
                    @memset(slice, 'A');
                    try testing.expectEqual(@as(u64, 0), runScan(slice.ptr));
                    for (0..64) |bit| {
                        for ([_]u8{ 0x00, 0x1f, '"', '\\' }) |ch| {
                            slice[bit] = ch;
                            try testing.expectEqual(@as(u64, 1) << @intCast(bit), runScan(slice.ptr));
                        }
                        for ([_]u8{ ' ', 0x7f, 0x80, 0xff }) |plain| {
                            slice[bit] = plain;
                            try testing.expectEqual(@as(u64, 0), runScan(slice.ptr));
                        }
                        slice[bit] = 'A';
                    }
                }

                // 2. Test `peek_tbl_scan64` nibble-table lookup across all 256 byte values.
                var t_lo_buf: [16]u8 = @splat(0);
                var t_hi_buf: [16]u8 = @splat(0);
                // Match whitespace {' ', '\t', '\n', '\r'} via nibble tables:
                // ' ' = 0x20, '\t' = 0x09, '\n' = 0x0a, '\r' = 0x0d.
                t_hi_buf[0] = 1;
                t_hi_buf[2] = 2;
                t_lo_buf[0] = 2;
                t_lo_buf[9] = 1;
                t_lo_buf[10] = 1;
                t_lo_buf[13] = 1;
                for (0..4) |chunk| {
                    var b64: [64]u8 = undefined;
                    var want: u64 = 0;
                    for (&b64, 0..) |*slot, idx| {
                        const byte: u8 = @intCast(chunk * 64 + idx);
                        slot.* = byte;
                        if (byte == ' ' or byte == '\t' or byte == '\n' or byte == '\r') {
                            want |= @as(u64, 1) << @intCast(idx);
                        }
                    }
                    try testing.expectEqual(want, runTblScan(&b64, &t_lo_buf, &t_hi_buf));
                }

                // 3. Test `tbl_wide_store` across all 256 byte index values (0..15 lookup, 16..255 -> 0).
                const hex_lut = "0123456789abcdef".*;
                for (0..8) |block| {
                    var in32: [32]u8 = undefined;
                    var out32: [32]u8 = @splat(0xaa);
                    for (&in32, 0..) |*slot, idx| slot.* = @intCast(block * 32 + idx);
                    runTblStore(&hex_lut, &in32, &out32);
                    for (in32, out32) |iv, ov| {
                        const want: u8 = if (iv < 16) hex_lut[iv] else 0;
                        try testing.expectEqual(want, ov);
                    }
                }

                // 4. Test `joined_masks64` across all 64 positions + all-miss + all-hit.
                var jbuf: [64]u8 = @splat('x');
                try testing.expectEqual(@as(u64, 0), runJoined(&jbuf, ':'));
                for (0..64) |bit| {
                    jbuf[bit] = ':';
                    try testing.expectEqual(@as(u64, 1) << @intCast(bit), runJoined(&jbuf, ':'));
                    jbuf[bit] = 'x';
                }
                @memset(&jbuf, ':');
                try testing.expectEqual(math.maxInt(u64), runJoined(&jbuf, ':'));

                // 5. Test `prefix_ascii64` at every position 0..63.
                var pbuf: [64]u8 = @splat(0x7f);
                try testing.expectEqual(@as(u64, 0), runPrefix(&pbuf));
                for (0..64) |pos| {
                    pbuf[pos] = 0x80;
                    try testing.expectEqual(@as(u64, 1), runPrefix(&pbuf));
                    pbuf[pos] = 0x7f;
                }

                // 6. Test negative controls produce exact semantics.
                var sbuf: [32]u8 = @splat(0);
                sbuf[2] = 'Z';
                sbuf[19] = 'Z';
                try testing.expectEqual((@as(u64, 1) << 18) | (@as(u64, 1) << 3), runSwapped(&sbuf, 'Z'));

                var bbuf: [32]u8 = @splat(0);
                // Store mutates bbuf[16] between the two peeks: barrier prevents hoisting peek(16) before store!
                try testing.expectEqual(@as(u64, 1) << 16, runBarrier(&bbuf, @ptrCast(&bbuf[16])));

                var mbuf: [32]u8 = @splat(0);
                mbuf[5] = 0x80;
                mbuf[20] = 0x80;
                var saved_lo: u64 = 0;
                try testing.expectEqual((@as(u64, 1) << 5) | (@as(u64, 1) << 20), runMulti(&mbuf, @ptrCast(&saved_lo)));
                try testing.expectEqual(@as(u64, 1) << 5, saved_lo);

                var nbuf: [32]u8 = @splat(0);
                nbuf[16] = 0x80; // m0 = 0, m1 = 1; u16 shl by 16 wraps shift count mod 16 -> 1 (not 65536).
                try testing.expectEqual(@as(u64, 1), runNarrowShl(&nbuf));
            }
        }
    }

    // Negative verifier mutations: truncating wide `vpmovmskb`, `vpmovb2m`, or `kmovq` must fail `regalloc_check`.
    {
        const checker = @import("../regalloc_check.zig");
        const Dec = decode.Decoder;
        const MaskMutKind = enum { narrow_pmovmskb256, narrow_vpmovb2m512, narrow_kmovq };
        const MaskMutIsa = struct {
            inner: Dec,
            kind: MaskMutKind,
            hit: *bool,

            pub fn given(self: @This(), pos: u32, code: ssa.Encoded, sources: u8, words: bool) ?checker.Step {
                return self.inner.given(pos, code, sources, words);
            }

            pub fn decode(self: @This(), pos: u32) ?checker.Step {
                var s = self.inner.decode(pos) orelse return null;
                switch (self.kind) {
                    .narrow_pmovmskb256 => if (s.kind == .op and s.width == 32 and s.rd < checker.FP and
                        s.a >= checker.FP and s.a < checker.FP + 32)
                    {
                        self.hit.* = true;
                        s.width = 16;
                    },
                    .narrow_vpmovb2m512 => if (s.kind == .op and s.width == 64 and
                        s.rd >= checker.K0 and s.rd < checker.K0 + 8 and
                        s.a >= checker.FP and s.a < checker.FP + 32 and s.b == checker.NO)
                    {
                        self.hit.* = true;
                        s.width = 32;
                    },
                    .narrow_kmovq => if (s.kind == .op and s.width == 8 and
                        s.a >= checker.K0 and s.a < checker.K0 + 8 and s.rd < checker.FP)
                    {
                        self.hit.* = true;
                        s.width = 4;
                    },
                }
                return s;
            }
        };
        const MaskWitnessBox = struct {
            w: decode.Witness,
            kind: MaskMutKind,
            hit: bool = false,
            rejected: bool = false,

            fn see(base: *decode.Witness, in: checker.Input, isa: decode.Decoder) void {
                const self: *@This() = @fieldParentPtr("w", base);
                var hit = false;
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                const res = checker.For(MaskMutIsa).prove(
                    arena.allocator(),
                    in,
                    .{ .inner = isa, .kind = self.kind, .hit = &hit },
                );
                if (hit) {
                    self.hit = true;
                    if (res) |_| {} else |e| if (e == error.WrongAllocation) self.rejected = true;
                }
            }
        };
        for ([_]struct { kind: MaskMutKind, cpu: CpuFeatures }{
            .{ .kind = .narrow_pmovmskb256, .cpu = avx2_cpu },
            .{ .kind = .narrow_vpmovb2m512, .cpu = avx512_cpu },
            .{ .kind = .narrow_kmovq, .cpu = avx512_cpu },
        }) |tc| {
            var box: MaskWitnessBox = .{ .w = .{ .see = MaskWitnessBox.see }, .kind = tc.kind };
            decode.witness = &box.w;
            defer decode.witness = null;
            var img = try x86.compileModuleFor(a, &m, .native, tc.cpu);
            defer img.deinit(a);
            try testing.expect(box.hit and box.rejected);
        }
    }
}
