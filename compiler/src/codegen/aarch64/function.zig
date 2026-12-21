const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const Op = ssa.Op;
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const types = @import("types.zig");
const CodegenMode = types.CodegenMode;
const CodegenError = types.CodegenError;
const frame = @import("frame.zig");
const SP = types.SP;
const XZR = types.XZR;
const SCR0 = types.SCR0;
const SCR1 = types.SCR1;
const SCR2 = types.SCR2;
const GlobalPatch = types.GlobalPatch;
const ExternPatch = types.ExternPatch;
const CallPatch = types.CallPatch;
const FnAddrPatch = types.FnAddrPatch;
const RodataPatch = types.RodataPatch;
const BranchPatch = types.BranchPatch;
const Move = types.Move;
const regalloc = @import("regalloc.zig");
const arithmetic = @import("arithmetic.zig");
const emit = @import("emit.zig");
const dstRegOr = emit.dstRegOr;
const emitFuelCheck = emit.emitFuelCheck;
const emitImm64 = emit.emitImm64;
const memoryOffset = emit.memoryOffset;
const emitLoadFromLoc = emit.emitLoadFromLoc;
const emitStoreToLoc = emit.emitStoreToLoc;
const emitLoadMem = emit.emitLoadMem;
const emitStoreMem = emit.emitStoreMem;
const collectPhiMoves = emit.collectPhiMoves;
const emitParallelMoves = emit.emitParallelMoves;
const emitMemchr = emit.emitMemchr;
const enc = @import("enc.zig");

pub fn compileFunction(
    allocator: Allocator,
    scratch: Allocator,
    patch_allocator: Allocator,
    original: *const Function,
    mode: CodegenMode,
    callee_clobbers: ?[]const u32,
    code: *std.ArrayListUnmanaged(u32),
    call_patches: *std.ArrayListUnmanaged(CallPatch),
    fn_addr_patches: *std.ArrayListUnmanaged(FnAddrPatch),
    rodata_patches: *std.ArrayListUnmanaged(RodataPatch),
    global_patches: *std.ArrayListUnmanaged(GlobalPatch),
    extern_patches: *std.ArrayListUnmanaged(ExternPatch),
) CodegenError!u32 {
    // The shared optimizer also feeds cross-target and sandbox builds.
    // Materialize native-only instructions in worker-local storage.
    var lowered: ?Function = null;
    const reductions = @import("../../ir/opt/reductions.zig");
    var sum: reductions.Sum = .wrapping;
    var page_safe = false;
    if (mode == .native) {
        lowered = try reductions.lower(scratch, original, &sum);
        if (original.blocks.items.len == 6 and original.insts.len <= 128) {
            var copy = try @import("../../ir/verify_packet.zig").cloneFunction(scratch, original);
            page_safe = @import("../../ir/opt/autovec.zig").runPageSafe(&copy);
            if (page_safe) lowered = copy else copy.deinit(scratch);
        }
    }
    defer if (lowered) |*f| f.deinit(scratch);
    const scalars: []emit.Scalar = if (mode == .native and enc.hasCssc()) try arithmetic.scalarize(scratch, original, &lowered) else &.{};
    const func = if (lowered) |*f| f else original;
    const n_insts = func.insts.len;
    const n_blocks = func.blocks.items.len;
    const cold: []const bool = if (mode == .native) try @import("branch.zig").coldBlocks(scratch, func) else &.{};
    if (n_insts == 0 or n_blocks == 0) return 0;

    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);

    const allocation = try regalloc.allocate(scratch, func, mode, callee_clobbers);
    const locs = allocation.locs;
    const use_count = allocation.use_count;
    try arithmetic.prune(scratch, func, scalars, use_count);
    const delayed = try scratch.alloc(u32, allocation.single_user.len);
    @memset(delayed, NONE);
    const has_calls = allocation.has_calls;
    const vectors: []const u5 = if (mode == .native and !has_calls) try regalloc.vectorSlots(scratch, func, use_count) else &.{};
    const locals_base = allocation.locals_base;
    const spills_base = allocation.spills_base;
    const frame_size = allocation.frame_size;
    try frame.prologue(allocator, scratch, code, func, mode, &allocation);
    const block_word_off = try scratch.alloc(u32, n_blocks);
    @memset(block_word_off, 0);

    var last_use: std.ArrayListUnmanaged(u32) = .empty;
    var branch_patches: std.ArrayListUnmanaged(BranchPatch) = .empty;
    const dom = if (mode.isSfi()) try @import("../../ir/opt.zig").computeDominators(scratch, func) else null;
    var div_trap_patches: std.ArrayListUnmanaged(u32) = .empty;
    var fuel_trap_patches: std.ArrayListUnmanaged(u32) = .empty;
    var phi_moves: std.ArrayListUnmanaged(Move) = .empty;

    for (func.blocks.items, 0..) |blk, b_idx_usize| {
        const b_idx: BlockId = @intCast(b_idx_usize);
        block_word_off[b_idx] = @intCast(code.items.len);

        var i: u32 = blk.inst_start + 1;
        if (mode == .native and blk.inst_end - i == 4 and try emitByteFill(allocator, code, func, allocation, b_idx, i)) i += 3;
        while (i < blk.inst_end) : (i += 1) {
            const op = ops[i];
            const dst = locs[i];
            if (scalars.len != 0) switch (scalars[i]) {
                .ordinary => {},
                .dead => continue,
                else => {
                    try emit.emitScalar(allocator, code, func, locs[lhss[i]], dst, scalars[i]);
                    continue;
                },
            };
            if (mode == .native and (op == .shl or op == .lsr) and use_count[i] == 1) fuse: {
                // Rematerialized constants emit no code and cannot overwrite either input.
                var second = i + 1;
                while (second < blk.inst_end and locs[second].tag == .remat) second += 1;
                if (second >= blk.inst_end or use_count[second] != 1) break :fuse;
                const left = if (op == .shl) i else second;
                const right = if (op == .lsr) i else second;
                if (ops[left] != .shl or ops[right] != .lsr) break :fuse;
                var join = second + 1;
                while (join < blk.inst_end and locs[join].tag == .remat) join += 1;
                if (join >= blk.inst_end or ops[join] != .bit_or) break :fuse;
                if (!((lhss[join] == left and rhss[join] == right) or
                    (lhss[join] == right and rhss[join] == left))) break :fuse;
                if (ops[rhss[left]] != .const_u64 or ops[rhss[right]] != .const_u64) break :fuse;
                const k = func.constValueAt(rhss[right]);
                if (k == 0 or k >= 64 or func.constValueAt(rhss[left]) != 64 - k) break :fuse;
                const hi = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[left]], SCR0);
                const lo = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[right]], SCR1);
                const rd = dstRegOr(locs[join], SCR0);
                try code.append(allocator, enc.extrReg(rd, hi, lo, @intCast(k)));
                try emitStoreToLoc(allocator, code, locs[join], rd);
                i = join;
                continue;
            }
            const fused: ?u32 = if (mode == .native and delayed[i] != NONE) delayed[i] else null;
            if (mode == .native and use_count[i] == 1) {
                const user = allocation.single_user[i];
                if (user > i and user < blk.inst_end and delayed[user] == NONE and canDelay(func, allocation, i, user)) {
                    delayed[user] = i;
                    continue;
                }
            }
            if (fused) |p| switch (ops[p]) {
                .gep => {
                    try @import("indexed.zig").indexed(allocator, code, func, mode, locs, p, i);
                    continue;
                },
                .shl, .lsr => {
                    try arithmetic.shifted(allocator, code, func, mode, locs, p, i);
                    continue;
                },
                else => {},
            };
            if (mode == .native and (op == .add or op == .sub) and blk.inst_end - i >= 2) {
                const sub = op == .sub;
                const carry = i + 1;
                const flag_op: Op = if (sub) .subs_b else .adds_c;
                if (ops[carry] == flag_op and lhss[carry] == lhss[i] and rhss[carry] == rhss[i]) {
                    var last = carry;
                    var x: ?ValueId = null;
                    var y: ?ValueId = null;
                    const next = carry + 1;
                    if (use_count[carry] == 1 and next < blk.inst_end and ops[next] == op) {
                        if (rhss[next] == carry or (!sub and lhss[next] == carry)) {
                            x = if (rhss[next] == carry) lhss[next] else rhss[next];
                            last = next;
                        } else if (use_count[next] == 1 and next + 1 < blk.inst_end and ops[next + 1] == op and
                            ((lhss[next + 1] == next and rhss[next + 1] == carry) or
                                (!sub and lhss[next + 1] == carry and rhss[next + 1] == next)))
                        {
                            x = lhss[next];
                            y = rhss[next];
                            last = next + 1;
                        }
                    }

                    // High inputs are live across the low definition (or use
                    // that result itself). Commit it before reusing scratch.
                    // All spill and rematerialization sequences preserve NZCV.
                    const a = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
                    const b = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR1);
                    const lo = dstRegOr(dst, SCR0);
                    try code.append(allocator, if (sub) enc.subsReg(lo, a, b) else enc.addsReg(lo, a, b));
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, lo);

                    const rx = if (x) |v| try emitLoadFromLoc(allocator, code, func, mode, locs[v], SCR0) else XZR;
                    const ry = if (y) |v| try emitLoadFromLoc(allocator, code, func, mode, locs[v], SCR1) else XZR;
                    const hi = dstRegOr(locs[last], SCR0);
                    if (sub and last == carry) {
                        try code.append(allocator, enc.sbcReg(SCR2, XZR, XZR));
                        try code.append(allocator, enc.subReg(hi, XZR, SCR2));
                    } else {
                        try code.append(allocator, if (sub) enc.sbcReg(hi, rx, ry) else enc.adcReg(hi, rx, ry));
                    }
                    if (locs[last].tag != .reg) try emitStoreToLoc(allocator, code, locs[last], hi);
                    i = last;
                    continue;
                }
            }
            switch (op) {
                .block, .phi, .param, .stack_alloc, .nop => {},
                .atomic_fence => {
                    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                    try code.append(allocator, enc.dmbIsh());
                },
                .atomic_load, .atomic_store => {
                    if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                    const ptr = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR1);
                    const load = op == .atomic_load;
                    const rt = if (load) dstRegOr(dst, SCR0) else try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR0);
                    try code.append(allocator, switch (func.insts.items(.ty)[i]) {
                        .u64 => if (load) enc.ldar64(rt, ptr) else enc.stlr64(rt, ptr),
                        .u32 => if (load) enc.ldar32(rt, ptr) else enc.stlr32(rt, ptr),
                        .u8 => if (load) enc.ldarb(rt, ptr) else enc.stlrb(rt, ptr),
                        .void, .ptr, .i1 => return error.UnsupportedOp,
                    });
                    if (load and dst.tag != .none) try emitStoreToLoc(allocator, code, dst, rt);
                },
                .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas => {
                    if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                    // x0 address, x1 operand/expected, x2 replacement, x3 old value, w4 status.
                    const cas = op == .atomic_cas;
                    const ty = func.insts.items(.ty)[i];
                    phi_moves.clearRetainingCapacity();
                    try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 0 }, .src = locs[lhss[i]] });
                    try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 1 }, .src = locs[rhss[i]] });
                    if (cas) try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 2 }, .src = locs[auxs[i]] });
                    try emitParallelMoves(allocator, code, func, mode, phi_moves.items);
                    if (cas and ty == .u8) try code.append(allocator, enc.andMaskImm(1, 1, 8));
                    const retry = code.items.len;
                    try code.append(allocator, switch (ty) {
                        .u64 => enc.ldaxr64(3, 0),
                        .u32 => enc.ldaxr32(3, 0),
                        .u8 => enc.ldaxrb(3, 0),
                        .void, .ptr, .i1 => return error.UnsupportedOp,
                    });
                    try code.append(allocator, switch (op) {
                        .atomic_cas => if (ty == .u64) enc.cmpReg(3, 1) else enc.cmpWReg(3, 1),
                        .atomic_rmw_add => enc.addReg(2, 3, 1),
                        .atomic_rmw_sub => enc.subReg(2, 3, 1),
                        .atomic_rmw_and => enc.andReg(2, 3, 1),
                        .atomic_rmw_or => enc.orrReg(2, 3, 1),
                        .atomic_rmw_xor => enc.eorReg(2, 3, 1),
                        .atomic_rmw_xchg => enc.movReg(2, 1),
                        else => unreachable,
                    });
                    const mismatch = code.items.len;
                    if (cas) try code.append(allocator, 0);
                    try code.append(allocator, switch (ty) {
                        .u64 => enc.stlxr64(4, 2, 0),
                        .u32 => enc.stlxr32(4, 2, 0),
                        .u8 => enc.stlxrb(4, 2, 0),
                        .void, .ptr, .i1 => unreachable,
                    });
                    try code.append(allocator, enc.cbnzW(4, -@as(i19, @intCast(code.items.len - retry))));
                    if (cas) {
                        try code.append(allocator, enc.b(2));
                        code.items[mismatch] = enc.bCond(.ne, @intCast(code.items.len - mismatch));
                        try code.append(allocator, enc.clrex());
                    }
                    if (dst.tag != .none) try emitStoreToLoc(allocator, code, dst, 3);
                },

                .const_u64 => {
                    if (dst.tag == .remat) continue;
                    const rd = dstRegOr(dst, SCR0);
                    try emitImm64(allocator, code, rd, func.constValueAt(i), mode);
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .fn_ptr => {
                    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                    const rd = dstRegOr(dst, SCR0);
                    const patch_idx: u32 = @intCast(code.items.len);
                    try code.appendSlice(allocator, &.{ enc.NOP, enc.NOP });
                    try fn_addr_patches.append(patch_allocator, .{ .word_idx = patch_idx, .target_fn = auxs[i], .rd = rd });
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .str_ptr => {
                    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                    const rd = dstRegOr(dst, SCR0);
                    const patch_idx: u32 = @intCast(code.items.len);
                    try code.appendSlice(allocator, &.{ enc.NOP, enc.NOP });
                    try rodata_patches.append(patch_allocator, .{ .word_idx = patch_idx, .rodata_offset = lhss[i], .rd = rd });
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .global_addr, .extern_addr => {
                    if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                    const rd = dstRegOr(dst, SCR0);
                    const patch_idx: u32 = @intCast(code.items.len);
                    try code.appendSlice(allocator, &.{ enc.NOP, enc.NOP, enc.NOP, enc.NOP });
                    if (op == .extern_addr) {
                        try extern_patches.append(allocator, .{ .word_idx = patch_idx, .sym_id = lhss[i], .rd = rd });
                    } else {
                        try global_patches.append(allocator, .{ .word_idx = patch_idx, .offset = lhss[i], .rd = rd });
                    }
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .copy => {
                    const src_r = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
                    try emitStoreToLoc(allocator, code, dst, src_r);
                },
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
                => {
                    try arithmetic.integer(allocator, code, func, mode, locs, i, scratch, &div_trap_patches);
                    // Preserve the local SSA death proof across a loop backedge.
                    // A register MUL ends with its result word. The word pass also
                    // checks adjacency and the actual operand registers.
                    if (mode == .native and op == .mul and dst.tag == .reg and use_count[i] == 1 and
                        i + 1 < blk.inst_end and allocation.single_user[i] == i + 1 and
                        (ops[i + 1] == .add or ops[i + 1] == .sub))
                        try last_use.append(scratch, @intCast(code.items.len - 1));
                },
                .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => try arithmetic.compare(allocator, code, func, mode, locs, i),
                .fadd, .fsub, .fmul, .fdiv => try arithmetic.floatBinary(allocator, code, func, mode, locs, i),
                .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => try arithmetic.compare(allocator, code, func, mode, locs, i),
                .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => try arithmetic.convert(allocator, code, func, mode, locs, i),
                .select => {
                    const user = if (mode == .native and use_count[i] == 1) allocation.single_user[i] else NONE;
                    try arithmetic.select(allocator, code, func, mode, locs, i, fused, user != NONE and ops[user] == .store8 and rhss[user] == i);
                },
                .gep => {
                    const rbase = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
                    const ridx = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR1);
                    const scale = auxs[i];
                    const rd = dstRegOr(dst, SCR0);
                    switch (scale) {
                        1 => try code.append(allocator, enc.addReg(rd, rbase, ridx)),
                        2 => try code.append(allocator, enc.addRegLsl(rd, rbase, ridx, 1)),
                        4 => try code.append(allocator, enc.addRegLsl(rd, rbase, ridx, 2)),
                        8 => try code.append(allocator, enc.addRegLsl(rd, rbase, ridx, 3)),
                        else => {
                            try emitImm64(allocator, code, SCR2, scale, mode);
                            try code.append(allocator, enc.mulReg(SCR2, ridx, SCR2));
                            try code.append(allocator, enc.addReg(rd, rbase, SCR2));
                        },
                    }
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .load8, .load32, .load64 => {
                    const ptr_loc = locs[lhss[i]];
                    if (mode.isSfi() and ptr_loc.tag != .stack_obj) {
                        return error.UnconfinedMemForbiddenInSfi;
                    }
                    const off = rhss[i];
                    const total_off = try memoryOffset(mode, op, ptr_loc, off, lhss[lhss[i]], locals_base, spills_base, frame_size);
                    if (mode == .native and op == .load64 and i + 1 < blk.inst_end and
                        ops[i + 1] == .load64 and lhss[i + 1] == lhss[i] and rhss[i + 1] == off + 8 and
                        dst.tag == .reg and locs[i + 1].tag == .reg and dst.val != locs[i + 1].val and
                        (total_off & 7) == 0 and (total_off >> 3) <= 63)
                    {
                        const base_reg: u5 = if (ptr_loc.tag == .stack_obj) SP else try emitLoadFromLoc(allocator, code, func, mode, ptr_loc, SCR1);
                        try code.append(allocator, enc.ldp64(@intCast(dst.val), @intCast(locs[i + 1].val), base_reg, @intCast(total_off >> 3)));
                        i += 1;
                        continue;
                    }
                    const rd = dstRegOr(dst, SCR0);
                    const base_reg: u5 = if (ptr_loc.tag == .stack_obj) SP else try emitLoadFromLoc(allocator, code, func, mode, ptr_loc, SCR1);
                    try emitLoadMem(allocator, code, op, rd, base_reg, total_off);
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .store8, .store32, .store64 => {
                    const ptr_loc = locs[lhss[i]];
                    if (mode.isSfi() and ptr_loc.tag != .stack_obj) {
                        return error.UnconfinedMemForbiddenInSfi;
                    }
                    const off = auxs[i];
                    const total_off = try memoryOffset(mode, op, ptr_loc, off, lhss[lhss[i]], locals_base, spills_base, frame_size);
                    if (mode == .native and op == .store64 and i + 1 < blk.inst_end and
                        ops[i + 1] == .store64 and lhss[i + 1] == lhss[i] and auxs[i + 1] == off + 8 and
                        (total_off & 7) == 0 and (total_off >> 3) <= 63)
                    {
                        const base_reg: u5 = if (ptr_loc.tag == .stack_obj) SP else try emitLoadFromLoc(allocator, code, func, mode, ptr_loc, SCR1);
                        const first = try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[rhss[i]], SCR0);
                        const second = try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[rhss[i + 1]], SCR2);
                        try code.append(allocator, enc.stp64(first, second, base_reg, @intCast(total_off >> 3)));
                        i += 1;
                        continue;
                    }
                    const val_reg = try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[rhss[i]], SCR0);
                    const base_reg: u5 = if (ptr_loc.tag == .stack_obj) SP else try emitLoadFromLoc(allocator, code, func, mode, ptr_loc, SCR1);
                    try emitStoreMem(allocator, code, op, val_reg, base_reg, total_off);
                },
                .sfi_load8, .sfi_load64 => {
                    const ridx = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR1);
                    const rd = dstRegOr(dst, SCR0);
                    if (op == .sfi_load8) {
                        try code.append(allocator, enc.sfiLdrbUxtw(rd, ridx));
                    } else {
                        try code.append(allocator, enc.sfiLdr64Uxtw(rd, ridx));
                    }
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .sfi_store8, .sfi_store64 => {
                    const ridx = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR1);
                    const rval = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR0);
                    if (op == .sfi_store8) {
                        try code.append(allocator, enc.sfiStrbUxtw(rval, ridx));
                    } else {
                        try code.append(allocator, enc.sfiStr64Uxtw(rval, ridx));
                    }
                },
                .call, .call_indirect => {
                    if (op == .call_indirect and mode.isSfi()) return error.UnsupportedOp;
                    const args = func.callArgsOf(i);
                    if (mode.isSfi()) {
                        // Charge x27 fuel proportional to stack frame size (1 unit per 16 bytes)
                        // so recursive calls cannot exhaust the stack before fuel runs out.
                        const call_fuel: u12 = @intCast(@max(@as(u32, 1), @min(@as(u32, 4095), frame_size >> 4)));
                        try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, call_fuel);
                    }
                    // Store overflow arguments before shuffling registers. These slots are
                    // disjoint from all sources and this keeps x17 free for indirect calls.
                    const register_count = @min(args.len, 8);
                    for (args[register_count..], 0..) |a, slot| {
                        const src = try emitLoadFromLoc(allocator, code, func, mode, locs[a], SCR0);
                        try code.append(allocator, enc.str64Imm(src, SP, @intCast(slot)));
                    }
                    phi_moves.clearRetainingCapacity();
                    for (args[0..register_count], 0..) |a, ai| {
                        try phi_moves.append(scratch, .{
                            .dst = .{ .tag = .reg, .val = @intCast(ai) },
                            .src = locs[a],
                        });
                    }
                    if (op == .call_indirect) {
                        try phi_moves.append(scratch, .{
                            .dst = .{ .tag = .reg, .val = SCR1 },
                            .src = locs[auxs[i]],
                        });
                    }
                    try emitParallelMoves(allocator, code, func, mode, phi_moves.items);
                    if (op == .call_indirect) {
                        try code.append(allocator, enc.blr(SCR1));
                    } else {
                        const patch_idx: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try call_patches.append(patch_allocator, .{ .word_idx = patch_idx, .callee = auxs[i] });
                    }

                    if (dst.tag != .none) {
                        try emitStoreToLoc(allocator, code, dst, 0);
                    }
                },
                .syscall => {
                    if (auxs[i] == ssa.SMULH) {
                        const args = func.callArgsOf(i);
                        if (args.len != 2) return error.UnsupportedOp;
                        const x = try emitLoadFromLoc(allocator, code, func, mode, locs[args[0]], SCR0);
                        const y = try emitLoadFromLoc(allocator, code, func, mode, locs[args[1]], SCR1);
                        const rd = dstRegOr(dst, SCR0);
                        try code.append(allocator, enc.smulhReg(rd, x, y));
                        try emitStoreToLoc(allocator, code, dst, rd);
                        continue;
                    }
                    if (ssa.Neon.decode(auxs[i])) |neon| {
                        @branchHint(.unlikely);
                        if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                        const args = func.callArgsOf(i);
                        const wide_bytes = neon == .sum and sum == .bytes;
                        const wide_words = neon == .sum and sum == .words;
                        const count = neon.arity();
                        if (args.len != count) return error.UnsupportedOp;
                        const out_reg: u5 = if (neon.vectorResult() and vectors.len != 0) vectors[args[count - 1]] else 0;
                        // Only a read-modify-write needs v0 distinct from both inputs.
                        const load_acc = (neon == .vmla_f64x2 or neon == .vmla_u32x4) and out_reg == 0;
                        var inputs: [2]u5 = if (load_acc) .{ 1, 2 } else .{ 0, 1 };
                        const scalar = neon == .splat or neon == .vsplat64 or neon == .vsplat32 or neon == .viota64;
                        for (inputs[0..if (neon.binary() and neon != .vstore128) @as(usize, 2) else 1], 0..) |*reg, j| {
                            const v = args[j];
                            if (!scalar and vectors.len != 0 and vectors[v] != 0) {
                                reg.* = vectors[v];
                            } else {
                                const base = try emitLoadFromLoc(allocator, code, func, mode, locs[v], SCR0);
                                switch (neon) {
                                    .load, .vload128 => reg.* = out_reg,
                                    .splat, .vsplat64, .vsplat32, .viota64 => {
                                        const dup = enc.dup16B(out_reg, base);
                                        const size: u32 = if (neon == .splat) 1 else if (neon == .vsplat32) 4 else 8;
                                        try code.append(allocator, dup + ((size - 1) << 16));
                                        if (neon == .viota64) {
                                            try code.append(allocator, enc.addImm(SCR1, base, 1, false));
                                            try code.append(allocator, 0x4e181c00 | (@as(u32, SCR1) << 5) | out_reg);
                                        }
                                        continue;
                                    },
                                    else => {},
                                }
                                try code.append(allocator, enc.ldrQ(reg.*, base, 0));
                            }
                        }
                        const n = inputs[0];
                        const m = inputs[1];
                        if (load_acc) {
                            const base = try emitLoadFromLoc(allocator, code, func, mode, locs[args[2]], SCR0);
                            try code.append(allocator, enc.ldrQ(0, base, 0));
                        }
                        const inst: ?u32 = switch (neon) {
                            .load, .vload128 => if (n == out_reg) null else enc.orr16B(out_reg, n, n),
                            .vstore128 => {
                                if (vectors.len != 0 and vectors[args[1]] != 0) {
                                    try code.append(allocator, enc.orr16B(vectors[args[1]], n, n));
                                } else {
                                    const base = try emitLoadFromLoc(allocator, code, func, mode, locs[args[1]], SCR0);
                                    try code.append(allocator, enc.strQ(n, base, 0));
                                }
                                continue;
                            },
                            .splat, .vsplat64, .vsplat32, .viota64 => null,
                            .vadd_u64x2 => enc.neonBinary(0x4ee08400, out_reg, n, m),
                            .vadd_u32x4 => enc.neonBinary(0x4ea08400, out_reg, n, m),
                            .vmla_u32x4 => enc.neonBinary(0x4ea09400, out_reg, n, m),
                            .vadd_f64x2 => enc.neonBinary(0x4e60d400, out_reg, n, m),
                            .vmla_f64x2 => enc.neonBinary(0x4e60cc00, out_reg, n, m),
                            .vmul_u64x2 => blk_mul: {
                                try code.appendSlice(allocator, &enc.mul2D(out_reg, n, m));
                                break :blk_mul null;
                            },
                            .vsum_u64x2 => 0x5ef1b800 | (@as(u32, n) << 5),
                            .eq => enc.cmeq16B(out_reg, n, m),
                            .and_, .vand128 => enc.neonBinary(0x4e201c00, out_reg, n, m),
                            .or_ => enc.orr16B(out_reg, n, m),
                            .xor, .vxor128 => enc.eor16B(out_reg, n, m),
                            .tbl => enc.neonBinary(0x4e000000, out_reg, n, m),
                            .pmax => enc.neonBinary(0x6e20a400, out_reg, n, m),
                            .rev16 => enc.neonBinary(0x4e201800, out_reg, n, 0),
                            .max => enc.umaxv16B(0, n),
                            .min => 0x6e31a800 | (@as(u32, n) << 5),
                            .sum => (if (wide_bytes) @as(u32, 0x6e303800) else if (wide_words) @as(u32, 0x6eb03800) else @as(u32, 0x4e31b800)) | (@as(u32, n) << 5),
                            .shrn => blk_shift: {
                                if (ops[args[1]] != .const_u64) return error.UnsupportedOp;
                                const shift = func.constValueAt(args[1]);
                                if (shift == 0 or shift > 8) return error.UnsupportedOp;
                                break :blk_shift 0x0f008400 | (@as(u32, n) << 5) | (@as(u32, @intCast(16 - shift)) << 16);
                            },
                        };
                        if (inst) |word| try code.append(allocator, word);
                        if (out_reg != 0) continue;
                        if (neon.vectorResult()) {
                            const out = try emitLoadFromLoc(allocator, code, func, mode, locs[args[count - 1]], SCR0);
                            try code.append(allocator, enc.strQ(0, out, 0));
                        } else if (dst.tag != .none) {
                            const rd = dstRegOr(dst, SCR0);
                            try code.append(allocator, if (neon == .shrn) 0x4e083c00 | @as(u32, rd) else if (wide_bytes) enc.umovHalf(rd) else if (wide_words or neon == .vsum_u64x2) enc.fmovDToGpr(rd, 0) else enc.umovW_B0(rd, 0));
                            try emitStoreToLoc(allocator, code, dst, rd);
                        }
                        continue;
                    }
                    if (mode.isSfi()) return error.SyscallForbiddenInSfi;

                    const args = func.callArgsOf(i);
                    if (args.len > 6) return error.TooManyCallArgs;
                    phi_moves.clearRetainingCapacity();
                    for (args, 0..) |a, ai| {
                        try phi_moves.append(scratch, .{
                            .dst = .{ .tag = .reg, .val = @intCast(ai) },
                            .src = locs[a],
                        });
                    }
                    try emitParallelMoves(allocator, code, func, mode, phi_moves.items);
                    // Darwin uses negative trap numbers for Mach and positive
                    // syscall numbers for BSD. SSA stores the low 32 bits.
                    const trap: i32 = @bitCast(auxs[i]);
                    try emitImm64(allocator, code, 16, @bitCast(@as(i64, trap)), mode);
                    try code.append(allocator, enc.svc(0x80));
                    if (trap < 0) {
                        // Mach returns its result directly, without BSD carry.
                        if (dst.tag != .none) try emitStoreToLoc(allocator, code, dst, 0);
                        continue;
                    }
                    // Darwin returns positive errno with carry set.
                    // fork marks the child in x1. pipe returns a pair in
                    // x0/x1, packed low/high for the scalar SSA syscall ABI.
                    // These instructions preserve NZCV for errno handling.
                    if (auxs[i] == 2 or auxs[i] == 42) {
                        try code.append(allocator, enc.bCond(.cs, 3));
                        if (auxs[i] == 2) {
                            try code.append(allocator, enc.cbz(1, 2));
                            try code.append(allocator, enc.movReg(0, XZR));
                        } else {
                            try code.append(allocator, enc.lslImm(1, 1, 32));
                            try code.append(allocator, enc.orrReg(0, 0, 1));
                        }
                    }
                    try code.append(allocator, enc.bCond(.cc, 2));
                    try code.append(allocator, enc.subReg(0, XZR, 0));
                    if (dst.tag != .none) {
                        try emitStoreToLoc(allocator, code, dst, 0);
                    }
                },
                .memchr => {
                    if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                    phi_moves.clearRetainingCapacity();
                    try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 0 }, .src = locs[lhss[i]] });
                    try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 1 }, .src = locs[rhss[i]] });
                    try phi_moves.append(scratch, .{ .dst = .{ .tag = .reg, .val = 2 }, .src = locs[auxs[i]] });
                    try emitParallelMoves(allocator, code, func, mode, phi_moves.items);

                    try emitMemchr(allocator, code, page_safe);
                    if (dst.tag != .none) try emitStoreToLoc(allocator, code, dst, 3);
                },
                .jump => {
                    const target = auxs[i];
                    try collectPhiMoves(scratch, func, b_idx, target, locs, &phi_moves);
                    try emitParallelMoves(allocator, code, func, mode, phi_moves.items);
                    if (mode.isSfi() and (target <= b_idx or dom.?.dominates(target, b_idx))) {
                        // Place `subs x27, x27, #1; b.lt <exit>` immediately before backward `b`
                        // so `sc-sfi-verify`'s adjacent back-edge guard pattern matches verbatim!
                        try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, 1);
                    }
                    if (target != b_idx + 1) {
                        const patch_idx: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try branch_patches.append(scratch, .{ .word_idx = patch_idx, .target_block = target, .kind = .b });
                    }
                },
                .branch => {
                    const t_blk = rhss[i];
                    const f_blk = auxs[i];

                    // Check whether either edge needs phi moves (handles critical edges cleanly!).
                    var t_moves: std.ArrayListUnmanaged(Move) = .empty;
                    var f_moves: std.ArrayListUnmanaged(Move) = .empty;
                    try collectPhiMoves(scratch, func, b_idx, t_blk, locs, &t_moves);
                    try collectPhiMoves(scratch, func, b_idx, f_blk, locs, &f_moves);

                    if (mode == .native) {
                        try @import("branch.zig").native(cold, allocator, code, scratch, &branch_patches, func, locs, i, b_idx + 1, t_moves.items, f_moves.items, fused);
                        continue;
                    }
                    const cond_reg = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR2);
                    if (mode.isSfi() and t_moves.items.len == 0 and f_moves.items.len == 0) {
                        if (mode.isSfi() and (t_blk <= b_idx or dom.?.dominates(t_blk, b_idx))) {
                            try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, 1);
                        }
                        const p1: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try branch_patches.append(scratch, .{ .word_idx = p1, .target_block = t_blk, .kind = .cbnz, .rt = cond_reg });
                        if (mode.isSfi() and (f_blk <= b_idx or dom.?.dominates(f_blk, b_idx))) {
                            try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, 1);
                        }
                        const p2: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try branch_patches.append(scratch, .{ .word_idx = p2, .target_block = f_blk, .kind = .b });
                    } else {
                        // cbz cond_reg, .false_edge
                        const skip_true_idx: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try emitParallelMoves(allocator, code, func, mode, t_moves.items);
                        if (mode.isSfi() and (t_blk <= b_idx or dom.?.dominates(t_blk, b_idx))) {
                            try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, 1);
                        }
                        const pt: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try branch_patches.append(scratch, .{ .word_idx = pt, .target_block = t_blk, .kind = .b });

                        // .false_edge:
                        const false_edge_idx: u32 = @intCast(code.items.len);
                        const skip_delta: i64 = @as(i64, false_edge_idx) - @as(i64, skip_true_idx);
                        code.items[skip_true_idx] = enc.cbz(cond_reg, @intCast(skip_delta));
                        try emitParallelMoves(allocator, code, func, mode, f_moves.items);
                        if (mode.isSfi() and (f_blk <= b_idx or dom.?.dominates(f_blk, b_idx))) {
                            try emitFuelCheck(allocator, code, scratch, &fuel_trap_patches, 1);
                        }
                        const pf: u32 = @intCast(code.items.len);
                        try code.append(allocator, enc.NOP);
                        try branch_patches.append(scratch, .{ .word_idx = pf, .target_block = f_blk, .kind = .b });
                    }
                },
                .ret => {
                    if (lhss[i] != NONE) {
                        const rret = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], 0);
                        if (rret != 0) try code.append(allocator, enc.movReg(0, rret));
                    }
                    try frame.epilogue(allocator, code, mode, &allocation);
                },
            }
        }
    }

    try frame.finish(allocator, code, mode, &allocation, div_trap_patches.items, fuel_trap_patches.items, branch_patches.items, block_word_off);
    if (cold.len != 0) @import("branch.zig").hintCold(cold, code.items, branch_patches.items);
    if (mode == .native) code.items.len = try @import("peephole.zig").optimize(scratch, code.items, .strict, .{
        .last_use = last_use.items,
        .calls = call_patches.items,
        .functions = fn_addr_patches.items,
        .rodata = rodata_patches.items,
        .globals = global_patches.items,
        .externs = extern_patches.items,
    });
    return frame_size;
}

fn canDelay(func: *const Function, a: regalloc.Allocation, i: u32, u: u32) bool {
    const ops = func.insts.items(.op);
    const lhs = func.insts.items(.lhs);
    const rhs = func.insts.items(.rhs);
    const aux = func.insts.items(.aux);
    const op = ops[u];
    switch (ops[i]) {
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => if (lhs[u] != i or (op != .branch and op != .select)) return false,
        .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => if (lhs[u] != i or op != .branch) return false,
        .gep => {
            if (lhs[u] != i or a.locs[lhs[i]].tag == .stack_obj) return false;
            const size: u32 = switch (op) {
                .load8, .store8 => 1,
                .load32, .store32 => 4,
                .load64, .store64 => 8,
                else => return false,
            };
            const off = switch (op) {
                .load8, .load32, .load64 => rhs[u],
                else => aux[u],
            };
            if (off != 0 or (aux[i] != 1 and aux[i] != size)) return false;
        },
        .shl, .lsr => {
            switch (op) {
                .sub => if (rhs[u] != i) return false,
                .add, .bit_and, .bit_or, .bit_xor => {},
                else => return false,
            }
            // A carry chain can consume either of the next two high additions.
            if (op == .add or op == .sub) {
                const carry: Op = if (op == .add) .adds_c else .subs_b;
                if (ops[u - 1] == carry or ops[u - 2] == carry) return false;
            }
            if (ops[rhs[i]] != .const_u64) return false;
            const k = func.constValueAt(rhs[i]);
            if (k == 0 or k > 63) return false;
        },
        else => return false,
    }
    // Expired registers and spill slots survive gaps that emit no code.
    for ([_]u32{ lhs[i], rhs[i] }) |v| {
        const tag = a.locs[v].tag;
        if (tag == .remat or tag == .stack_obj or a.iv_end[v] >= u) continue;
        for (a.locs[i + 1 .. u]) |gap| if (gap.tag != .remat) return false;
    }
    return true;
}

// A single-entry latch with no effects except base[i] = byte and i += 1.
// The unsigned header test proves i < end. Keep the original backedge
// (including its phi move), returning to the header with i == end.
fn emitByteFill(a: Allocator, code: *std.ArrayListUnmanaged(u32), f: *const Function, alloc: regalloc.Allocation, body: u32, i: u32) !bool {
    const s = &f.insts;
    const addr = s.get(i);
    const step = s.get(i + 1);
    const store = s.get(i + 2);
    const back = s.get(i + 3);
    if (addr.op != .gep or addr.aux != 1 or step.op != .add or step.lhs != addr.rhs or store.op != .store8 or store.lhs != i or store.aux != 0 or back.op != .jump) return false;
    if (alloc.use_count[i] != 1 or alloc.use_count[i + 1] != 1) return false;
    const one = s.get(step.rhs);
    const byte = s.get(store.rhs);
    if (one.op != .const_u64 or one.constVal() != 1 or byte.op != .const_u64) return false;
    const preds = f.predsOf(body);
    if (preds.len != 1 or preds[0] != back.aux) return false;
    const header = f.blocks.items[back.aux];
    const idx = addr.rhs;
    if (addr.lhs == idx or s.get(idx).ty != .u64) return false;
    if (header.inst_start + 1 != idx or header.inst_end != idx + 3 or s.get(idx).op != .phi) return false;
    const test_inst = s.get(idx + 1);
    const branch = s.get(idx + 2);
    if (test_inst.op != .cmp_ult or test_inst.lhs != idx or test_inst.rhs == idx or branch.op != .branch or branch.lhs != idx + 1 or branch.rhs != body or branch.aux == body) return false;
    for (f.phiArgsOf(idx)) |arg| {
        if (arg.block == body and arg.value == i + 1) break;
    } else return false;
    const locs = alloc.locs;
    if (locs[addr.lhs].tag != .reg or locs[idx].tag != .reg or locs[test_inst.rhs].tag != .reg) return false;
    const base: u5 = @intCast(locs[addr.lhs].val);
    const start: u5 = @intCast(locs[idx].val);
    const end: u5 = @intCast(locs[test_inst.rhs].val);
    try emitImm64(a, code, SCR2, (byte.constVal() & 255) * 0x0101010101010101, .native);
    // For at least eight bytes, cover the tail with a final overlapping
    // word ending exactly at end. No load or store crosses the range.
    try code.appendSlice(a, &.{
        enc.movReg(SCR0, start),
        enc.subReg(SCR1, end, start),
        enc.cmpImm(SCR1, 8),
        enc.bCond(.cc, 8),
        enc.subImm(SCR1, end, 8, false),
        enc.strRegShift(SCR2, base, SCR0, false),
        enc.addImm(SCR0, SCR0, 8, false),
        enc.cmpReg(SCR0, SCR1),
        enc.bCond(.cc, -3),
        enc.strRegShift(SCR2, base, SCR1, false),
        enc.b(5),
        enc.strbReg(SCR2, base, SCR0),
        enc.addImm(SCR0, SCR0, 1, false),
        enc.cmpReg(SCR0, end),
        enc.bCond(.cc, -3),
    });
    try emitStoreToLoc(a, code, locs[i + 1], end);
    return true;
}
