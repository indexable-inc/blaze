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
const BranchPatch = types.BranchPatch;
const Move = types.Move;
const regalloc = @import("regalloc.zig");
const passes = @import("../../ir/opt.zig").passes;
const emit = @import("emit.zig");
const emitSubSp = emit.emitSubSp;
const emitAddSp = emit.emitAddSp;
const emitStoreToLoc = emit.emitStoreToLoc;
const emitParallelMoves = emit.emitParallelMoves;
const enc = @import("enc.zig");
const tables = @import("../unwind_tables.zig");

pub fn prologue(allocator: Allocator, scratch: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, allocation: *const regalloc.Allocation) CodegenError!void {
    const n_insts = func.insts.len;
    const ops = func.insts.items(.op);
    const auxs = func.insts.items(.aux);
    const locs = allocation.locs;
    const saved_callee = allocation.saved_callee;
    const saved_callee_len = allocation.saved_callee_len;
    const has_calls = allocation.has_calls;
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
        const home: Home = .of(allocation);
        if (home.top != 0) try emitSubSp(allocator, code, home.top);
        if (has_calls) {
            try code.append(allocator, enc.stp64(FP, LR, SP, @intCast(home.at / 8)));
            try code.append(allocator, enc.addImm(FP, SP, @intCast(home.at), false));
        }
        for (0..saved_callee_len / 2) |k| {
            const low, const high = home.both(&saved_callee, k);
            try code.append(allocator, enc.stp64(low, high, SP, home.pair(k)));
        }
        if (home.rest != 0) try emitSubSp(allocator, code, home.rest);
    }

    var entry_moves: std.ArrayListUnmanaged(Move) = .empty;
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
            if (mode.isSfi() or saved_args or auxs[i] != @backingInt(ssa.convention.Target.aapcs64) or func.insts.items(.lhs)[i] != size or slot.tag != .stack_obj or slot.val % 16 != 0 or slot.val + size > frame_size) return error.UnsupportedOp;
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
    if (cursor.fp != 0) for (0..n_insts) |i| {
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
    };
}

/// What a native frame keeps for the caller: the frame record and pairs of saved registers. With `frame_words` they are
/// at its upper end, the record on top and the first register of a pair above the second: the order that macOS knows.
/// Without, the record is under the pairs, and the locals are above both.
const Home = struct {
    /// How far the first step moves SP. A pair of registers is stored at most 504 bytes from it.
    top: u32,
    /// How far the second one does, in a larger frame.
    rest: u32,
    /// Bytes of the frame record.
    link: u32,
    /// Where the frame record is after the first step, or would be.
    at: u32,
    on_top: bool,

    fn of(allocation: *const regalloc.Allocation) Home {
        std.debug.assert(allocation.saved_callee_len % 2 == 0);
        const size = allocation.frame_size;
        const link = allocation.lr_save_bytes;
        if (!passes.runs(.frame_words)) {
            const outgoing = allocation.outgoing_bytes;
            const rest = if (outgoing > 400) outgoing else 0;
            return .{ .top = size - rest, .rest = rest, .link = link, .at = outgoing - rest, .on_top = false };
        }
        const area: u32 = @intCast(link + allocation.saved_callee_len * 8);
        const top = if (size <= 512) size else area;
        return .{ .top = top, .rest = size - top, .link = link, .at = top - link, .on_top = true };
    }

    fn pair(h: Home, k: usize) i7 {
        return @intCast((if (h.on_top) h.at - 16 * (k + 1) else h.at + h.link + 16 * k) / 8);
    }
    /// The registers of a pair, the one at the lower address first.
    fn both(h: Home, saved: []const u5, k: usize) [2]u5 {
        return if (h.on_top) .{ saved[2 * k + 1], saved[2 * k] } else .{ saved[2 * k], saved[2 * k + 1] };
    }
};

/// Where `prologue` leaves what the caller needs back.
pub fn unwinding(mode: CodegenMode, allocation: *const regalloc.Allocation) ?tables.Frame {
    if (mode.isSfi() or !allocation.has_calls) return null;
    const on_top = passes.runs(.frame_words);
    var f: tables.Frame = .{ .base = FP, .size = if (on_top) 16 else allocation.frame_size - allocation.outgoing_bytes };
    f.save(FP, 0);
    f.save(LR, 8);
    for (allocation.saved_callee[0..allocation.saved_callee_len], 0..) |r, i| {
        if (on_top) f.keep(r, @intCast(24 + i * 8)) else f.save(r, @intCast(16 + i * 8));
    }
    return f;
}

pub fn epilogue(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), mode: CodegenMode, allocation: *const regalloc.Allocation) CodegenError!void {
    const saved_callee = allocation.saved_callee;
    const saved_callee_len = allocation.saved_callee_len;
    const has_calls = allocation.has_calls;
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
        try code.append(allocator, enc.RET);
    } else {
        const home: Home = .of(allocation);
        if (home.rest != 0) try emitAddSp(allocator, code, home.rest);
        for (0..saved_callee_len / 2) |k| {
            const low, const high = home.both(&saved_callee, k);
            try code.append(allocator, enc.ldp64(low, high, SP, home.pair(k)));
        }
        if (has_calls) try code.append(allocator, enc.ldp64(FP, LR, SP, @intCast(home.at / 8)));
        if (home.top != 0) try emitAddSp(allocator, code, home.top);
        try code.append(allocator, enc.RET);
    }
}

pub fn finish(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), mode: CodegenMode, allocation: *const regalloc.Allocation, div_trap_patches: []const u32, fuel_trap_patches: []const u32, branch_patches: []const BranchPatch, block_word_off: []const u32) CodegenError!void {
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
            const delta = std.math.cast(i26, trap_word - patch) orelse return error.BranchOutOfRange;
            code.items[patch] = enc.b(delta);
        }
        for (fuel_trap_patches) |p_idx_w| {
            const delta: i64 = @as(i64, trap_word) - @as(i64, p_idx_w);
            if (delta < std.math.minInt(i19) or delta > std.math.maxInt(i19)) return error.BranchOutOfRange;
            code.items[p_idx_w] = enc.bCond(.lt, @intCast(delta));
        }
    }

    // Patch all intra-function block branches.
    for (branch_patches) |bp| {
        const target_word: i64 = block_word_off[bp.target_block];
        const delta: i64 = target_word - @as(i64, bp.word_idx);
        switch (bp.kind) {
            .b => {
                if (delta < std.math.minInt(i26) or delta > std.math.maxInt(i26)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.b(@intCast(delta));
            },
            .b_cond => {
                if (delta < std.math.minInt(i19) or delta > std.math.maxInt(i19)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.bCond(bp.cond, @intCast(delta));
            },
            .cbz => {
                if (delta < std.math.minInt(i19) or delta > std.math.maxInt(i19)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.cbz(bp.rt, @intCast(delta));
            },
            .cbnz => {
                if (delta < std.math.minInt(i19) or delta > std.math.maxInt(i19)) return error.BranchOutOfRange;
                code.items[bp.word_idx] = enc.cbnz(bp.rt, @intCast(delta));
            },
        }
    }
}
