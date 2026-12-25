const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const Function = ssa.Function;
const types = @import("types.zig");
const CodegenMode = types.CodegenMode;
const CodegenError = types.CodegenError;
const FP = types.FP;
const LR = types.LR;
const SP = types.SP;
const XZR = types.XZR;
const BranchPatch = types.BranchPatch;
const Move = types.Move;
const regalloc = @import("regalloc.zig");
const emit = @import("emit.zig");
const emitSubSp = emit.emitSubSp;
const emitAddSp = emit.emitAddSp;
const emitStoreToLoc = emit.emitStoreToLoc;
const emitParallelMoves = emit.emitParallelMoves;
const enc = @import("enc.zig");
const tables = @import("../unwind_tables.zig");
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const math = std.math;

/// Pair transfers address 64 nonnegative eight-byte offsets. The last save ends where locals begin.
/// If it falls outside that range, reserve the outgoing arguments after the saves and release them first.
fn splitBytes(allocation: *const regalloc.Allocation) u32 {
    return if (allocation.locals_base > 64 * 8) allocation.outgoing_bytes else 0;
}

pub fn prologue(
    allocator: Allocator,
    scratch: Allocator,
    code: *ArrayListUnmanaged(u32),
    func: *const Function,
    mode: CodegenMode,
    allocation: *const regalloc.Allocation,
) CodegenError!void {
    const n_insts = func.insts.len;
    const ops = func.insts.items(.op);
    const auxs = func.insts.items(.aux);
    const locs = allocation.locs;
    const saved_callee = allocation.saved_callee;
    const saved_callee_len = allocation.saved_callee_len;
    const has_calls = allocation.has_calls;
    const split = splitBytes(allocation);
    const outgoing_bytes = allocation.outgoing_bytes - split;
    const frame_size = allocation.frame_size;
    const lr_save_bytes = allocation.lr_save_bytes;
    if (mode.isSfi()) {
        // Strict SFI (IX-7 / SC-22): never write x18 (Darwin platform reg) or x29 (FP).
        if (mode == .sfi_aarch64_v1) {
            try code.append(allocator, enc.BTI_C);
        }
        if (frame_size > 0) {
            try emitSubSp(allocator, code, frame_size);
        }
        if (has_calls) {
            // `SAVE = str x30, [sp, #0]` (0xf900_03fe) must sit at pc == 1 for `sc-sfi-verify`.
            try code.append(allocator, enc.str64Imm(LR, SP, 0));
        }
        for (0..saved_callee_len) |ci| {
            const off_words: u12 = @intCast((lr_save_bytes + ci * 8) / 8);
            try code.append(allocator, enc.str64Imm(saved_callee[ci], SP, off_words));
        }
    } else {
        if (frame_size != split) try emitSubSp(allocator, code, frame_size - split);
        if (has_calls) {
            try code.append(allocator, enc.stp64(FP, LR, SP, @intCast(outgoing_bytes / 8)));
            try code.append(allocator, enc.addImm(FP, SP, @intCast(outgoing_bytes), false));
        }

        var p_idx: usize = 0;
        while (p_idx < saved_callee_len) : (p_idx += 2) {
            const r1 = saved_callee[p_idx];
            const r2 = if (p_idx + 1 < saved_callee_len) saved_callee[p_idx + 1] else XZR;
            const off_words: i7 = @intCast((outgoing_bytes + lr_save_bytes + (p_idx / 2) * 16) / 8);
            try code.append(allocator, enc.stp64(r1, r2, SP, off_words));
        }
        try savedVectors(allocator, code, allocation, outgoing_bytes, .store);
    }

    if (split != 0) try emitSubSp(allocator, code, split);
    var entry_moves: ArrayListUnmanaged(Move) = .empty;
    const Cursor = @import("calls.zig").Cursor;
    var slots: [ssa.MAX_PARAMS]Cursor.Slot = undefined;
    var cursor: Cursor = .{};
    for (func.param_types[0..func.param_count], 0..) |ty, i| {
        slots[i] = cursor.next(if (mode.isSfi()) .u64 else ty);
    }
    var saved_args = false;
    for (0..n_insts) |i| {
        if (ops[i] == .stack_alloc and auxs[i] != ssa.NONE) {
            const slot = locs[i];
            const size = ssa.convention.of(.aapcs64).saved();
            if (mode.isSfi() or
                saved_args or
                auxs[i] != @backingInt(ssa.convention.Target.aapcs64) or
                func.insts.items(.lhs)[i] != size or
                slot.tag != .stack_obj or
                slot.val % 16 != 0 or
                slot.val + size > frame_size)
            {
                return error.UnsupportedOp;
            }
            saved_args = true;
            try emit.emitAddImmLarge(allocator, code, types.SCR0, SP, slot.val);
            for (0..8) |j| {
                try code.append(allocator, enc.str64Imm(@intCast(j), types.SCR0, @intCast(j)));
                try code.append(allocator, enc.strQ(@intCast(j), types.SCR0, @intCast(4 + j)));
            }
        }
        if (ops[i] != .param or locs[i].tag == .none) continue;
        const index = auxs[i];
        if (index >= func.param_count or (mode.isSfi() and index >= 8)) return error.TooManyCallArgs;
        switch (slots[index]) {
            .gp => |r| {
                if (mode.isSfi()) {
                    try emitStoreToLoc(allocator, code, locs[i], r);
                } else if (locs[i].tag != .reg or locs[i].val != r) {
                    try entry_moves.append(scratch, .{ .dst = locs[i], .src = .{ .tag = .reg, .val = r } });
                }
            },
            .stack => |offset| if (func.param_types[index] != .f32) {
                try entry_moves.append(scratch, .{
                    .dst = locs[i],
                    .src = .{ .tag = .spill, .val = frame_size + offset },
                });
            },
            .fp, .high => {},
        }
    }
    if (mode == .native) try emitParallelMoves(allocator, code, func, mode, entry_moves.items);
    // A SIMD destination's GPR home may still contain a GP argument until
    // the parallel move completes. Stack f32 has only four defined bytes.
    if (cursor.fp != 0) {
        for (0..n_insts) |i| {
            if (ops[i] != .param or locs[i].tag == .none) continue;
            const index = auxs[i];
            const ty = func.param_types[index];
            const dst = emit.dstRegOr(locs[i], types.SCR0);
            switch (slots[index]) {
                .gp => continue,
                .fp => |r| try code.append(allocator, enc.precision(enc.fmovDToGpr(dst, r), ty == .f32)),
                .high => |r| try code.append(allocator, enc.fmovHighToGpr(dst, r)),
                .stack => |offset| {
                    if (ty != .f32) continue;
                    try emit.emitLoadMem(allocator, code, .load32, dst, SP, frame_size + offset);
                },
            }
            try emitStoreToLoc(allocator, code, locs[i], dst);
        }
    }
}

/// The low halves of vector registers that the caller wants back, behind its other registers. A half has its own
/// eight bytes, two and two together.
fn savedVectors(
    allocator: Allocator,
    code: *ArrayListUnmanaged(u32),
    allocation: *const regalloc.Allocation,
    outgoing_bytes: u32,
    way: enum { store, load },
) CodegenError!void {
    var at = outgoing_bytes + allocation.vectorsAt();
    var left = allocation.saved_vectors;
    while (left != 0) : (at += 16) {
        const first: u5 = @intCast(8 + @ctz(left));
        left &= left - 1;
        if (left == 0) {
            const word = if (way == .store)
                enc.strD(first, SP, @intCast(at / 8))
            else
                enc.ldrD(first, SP, @intCast(at / 8));
            return code.append(allocator, word);
        }
        const second: u5 = @intCast(8 + @ctz(left));
        left &= left - 1;
        const offset: i7 = @intCast(at / 8);
        try code.append(
            allocator,
            if (way == .store) enc.stpD(first, second, SP, offset) else enc.ldpD(first, second, SP, offset),
        );
    }
}

/// Where `prologue` leaves what the caller needs back, from the frame pointer up.
pub fn unwinding(mode: CodegenMode, allocation: *const regalloc.Allocation) ?tables.Frame {
    if (mode.isSfi() or !allocation.has_calls) return null;
    var f: tables.Frame = .{ .base = FP, .size = allocation.frame_size - allocation.outgoing_bytes };
    f.save(FP, 0);
    f.save(LR, 8);
    for (allocation.saved_callee[0..allocation.saved_callee_len], 0..) |r, i| {
        f.save(r, @intCast(allocation.lr_save_bytes + i * 8));
    }
    var left = allocation.saved_vectors;
    var at = allocation.vectorsAt();
    while (left != 0) : (left &= left - 1) {
        f.save(@as(u8, tables.arm_vectors + 8) + @ctz(left), at);
        at += 8;
    }
    return f;
}

pub fn epilogue(
    allocator: Allocator,
    code: *ArrayListUnmanaged(u32),
    mode: CodegenMode,
    allocation: *const regalloc.Allocation,
) CodegenError!void {
    try undo(allocator, code, mode, allocation);
    try code.append(allocator, enc.RET);
}

/// What a return takes back of the prologue, before its `ret` or the jump of a tail call.
pub fn undo(
    allocator: Allocator,
    code: *ArrayListUnmanaged(u32),
    mode: CodegenMode,
    allocation: *const regalloc.Allocation,
) CodegenError!void {
    const saved_callee = allocation.saved_callee;
    const saved_callee_len = allocation.saved_callee_len;
    const has_calls = allocation.has_calls;
    const split = splitBytes(allocation);
    const outgoing_bytes = allocation.outgoing_bytes - split;
    const frame_size = allocation.frame_size;
    const lr_save_bytes = allocation.lr_save_bytes;
    if (mode.isSfi()) {
        for (0..saved_callee_len) |ci| {
            const off_words: u12 = @intCast((lr_save_bytes + ci * 8) / 8);
            try code.append(allocator, enc.ldr64Imm(saved_callee[ci], SP, off_words));
        }
        if (has_calls) {
            try code.append(allocator, enc.ldr64Imm(LR, SP, 0));
        }
        if (frame_size > 0) {
            try emitAddSp(allocator, code, frame_size);
        }
    } else {
        // Restore callee-saved regs, restore FP/LR, deallocate frame.
        if (split != 0) try emitAddSp(allocator, code, split);
        var rp_idx: usize = 0;
        while (rp_idx < saved_callee_len) : (rp_idx += 2) {
            const r1 = saved_callee[rp_idx];
            const r2 = if (rp_idx + 1 < saved_callee_len) saved_callee[rp_idx + 1] else XZR;
            const off_words: i7 = @intCast((outgoing_bytes + lr_save_bytes + (rp_idx / 2) * 16) / 8);
            try code.append(allocator, enc.ldp64(r1, r2, SP, off_words));
        }
        try savedVectors(allocator, code, allocation, outgoing_bytes, .load);
        if (has_calls) try code.append(allocator, enc.ldp64(FP, LR, SP, @intCast(outgoing_bytes / 8)));
        if (frame_size != split) try emitAddSp(allocator, code, frame_size - split);
    }
}

pub fn finish(
    allocator: Allocator,
    code: *ArrayListUnmanaged(u32),
    mode: CodegenMode,
    allocation: *const regalloc.Allocation,
    div_trap_patches: []const u32,
    fuel_trap_patches: []const u32,
    branch_patches: []const BranchPatch,
    block_word_off: []const u32,
) CodegenError!void {
    const has_calls = allocation.has_calls;
    const frame_size = allocation.frame_size;
    // Guard4g division failures share the verifier-compatible fuel exit.
    if (fuel_trap_patches.len > 0 or div_trap_patches.len > 0) {
        const trap_word: u32 = @intCast(code.items.len);
        if (mode == .sc_sfi_guard4g) {
            // Clean `sc-sfi-verify` exit sequence: `[ldr x30, [sp, #0];] [add sp, sp, #frame;] ret`.
            if (has_calls) {
                try code.append(allocator, enc.ldr64Imm(LR, SP, 0));
            }
            if (frame_size > 0) {
                try emitAddSp(allocator, code, frame_size);
            }
            try code.append(allocator, enc.RET);
        } else {
            try code.append(allocator, enc.brk(1));
        }
        for (div_trap_patches) |patch| {
            const delta = math.cast(i26, trap_word - patch) orelse return error.BranchOutOfRange;
            code.items[patch] = enc.b(delta);
        }
        for (fuel_trap_patches) |p_idx_w| {
            const delta: i64 = @as(i64, trap_word) - @as(i64, p_idx_w);
            if (delta < math.minInt(i19) or delta > math.maxInt(i19)) return error.BranchOutOfRange;
            code.items[p_idx_w] = enc.bCond(.lt, @intCast(delta));
        }
    }

    // Patch all intra-function block branches.
    for (branch_patches) |bp| {
        const target_word: i64 = block_word_off[bp.target_block];
        const delta: i64 = target_word - @as(i64, bp.word_idx);
        switch (bp.kind) {
            .b => {
                if (delta < math.minInt(i26) or delta > math.maxInt(i26)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.b(@intCast(delta));
            },
            .b_cond => {
                if (delta < math.minInt(i19) or delta > math.maxInt(i19)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.bCond(bp.cond, @intCast(delta));
            },
            .cbz => {
                if (delta < math.minInt(i19) or delta > math.maxInt(i19)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.cbz(bp.rt, @intCast(delta));
            },
            .cbnz => {
                if (delta < math.minInt(i19) or delta > math.maxInt(i19)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.cbnz(bp.rt, @intCast(delta));
            },
        }
    }
}
