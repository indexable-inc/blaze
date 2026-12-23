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
const check = @import("regalloc_decode.zig");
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
const Calls = @import("calls.zig");
const enc = @import("enc.zig");

pub fn compileFunction(
    allocator: Allocator,
    scratch: Allocator,
    patch_allocator: Allocator,
    original: *const Function,
    syscall_target: CodegenMode,
    cpu: types.CpuFeatures,
    callee_clobbers: ?[]const u32,
    code: *std.ArrayListUnmanaged(u32),
    call_patches: *std.ArrayListUnmanaged(CallPatch),
    fn_addr_patches: *std.ArrayListUnmanaged(FnAddrPatch),
    rodata_patches: *std.ArrayListUnmanaged(RodataPatch),
    global_patches: *std.ArrayListUnmanaged(GlobalPatch),
    extern_patches: *std.ArrayListUnmanaged(ExternPatch),
    unwind: *types.Unwind,
) CodegenError!u32 {
    if (original.machine) |m| {
        if (syscall_target.isSfi() or m.code.len % 4 != 0) return error.UnsupportedOp;
        for (try code.addManyAsSlice(allocator, m.code.len / 4), 0..) |*w, i| w.* = std.mem.readInt(u32, m.code[i * 4 ..][0..4], .little);
        for (m.refs) |r| switch (r.kind) {
            .call => |id| try call_patches.append(patch_allocator, .{ .word_idx = r.at / 4, .callee = id }),
            .function => |id| try fn_addr_patches.append(patch_allocator, .{ .word_idx = r.at / 4, .target_fn = id, .rd = r.register, .part = r.part }),
            .rodata => |at| if (r.part != .site) return error.UnsupportedOp else try rodata_patches.append(patch_allocator, .{ .word_idx = r.at / 4, .rodata_offset = at, .rd = r.register }),
            .global => |at| try global_patches.append(patch_allocator, .{ .word_idx = r.at / 4, .target = .{ .global = at }, .rd = r.register, .part = r.part }),
            .external => |id| try extern_patches.append(patch_allocator, .{ .word_idx = r.at / 4, .sym_id = id, .rd = r.register, .part = r.part }),
        };
        return m.frame;
    }
    // Scalar locations cannot preserve vector lanes across spills or calls.
    if (original.ret_type.isVector()) return error.UnsupportedOp;
    for (original.param_types[0..original.param_count]) |ty| if (ty.isVector()) return error.UnsupportedOp;
    if (original.convention != .system) return error.UnsupportedOp;
    for (original.insts.items(.ty)) |ty| if (ty.isVector() or ty.convention() != .system) return error.UnsupportedOp;
    // Linux and Darwin share the native register and frame conventions.
    const mode: CodegenMode = if (syscall_target == .linux) .native else syscall_target;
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
    const scalars: []emit.Scalar = if (mode == .native) try arithmetic.scalarize(scratch, original, &lowered, cpu.cssc) else &.{};
    const func = if (lowered) |*f| f else original;
    const landings = &unwind.landings;
    const n_insts = func.insts.len;
    const n_blocks = func.blocks.items.len;
    const cold: []const bool = if (mode == .native) try @import("branch.zig").coldBlocks(scratch, func, cpu) else &.{};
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
    unwind.frame = frame.unwinding(mode, &allocation);
    const block_word_off = try scratch.alloc(u32, n_blocks);
    @memset(block_word_off, 0);

    var last_use: std.ArrayListUnmanaged(u32) = .empty;
    var branch_patches: std.ArrayListUnmanaged(BranchPatch) = .empty;
    const dom = if (mode.isSfi()) try @import("../../ir/opt.zig").computeDominators(scratch, func) else null;
    var div_trap_patches: std.ArrayListUnmanaged(u32) = .empty;
    var fuel_trap_patches: std.ArrayListUnmanaged(u32) = .empty;
    var phi_moves: std.ArrayListUnmanaged(Move) = .empty;

    var marks: std.ArrayListUnmanaged(check.Mark) = .empty;
    const calls: Calls = .{ .allocator = allocator, .code = code, .func = func, .mode = mode, .locs = locs, .landings = landings, .landing_allocator = patch_allocator };

    for (func.blocks.items, 0..) |blk, b_idx_usize| {
        const b_idx: BlockId = @intCast(b_idx_usize);
        block_word_off[b_idx] = @intCast(code.items.len);

        var i: u32 = blk.inst_start + 1;
        const fill: u32 = @intCast(code.items.len);
        if (mode == .native and blk.inst_end - i == 4 and try emitByteFill(allocator, code, func, allocation, b_idx, i)) {
            // The loop bound comes from the header's compare, not from an operand.
            if (check.on) try marks.append(scratch, .{ .inst = i, .pos = fill, .extra = rhss[rhss[i] + 1] });
            i += 3;
        }
        while (i < blk.inst_end) : (i += 1) {
            if (check.on) try marks.append(scratch, .{ .inst = i, .pos = @intCast(code.items.len) });
            const op = ops[i];
            const dst = locs[i];
            if (scalars.len != 0) switch (scalars[i]) {
                .ordinary => {},
                .dead => continue,
                .cnt, .ctz, .clz, .cnt32, .ctz32, .clz32, .abs => {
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
                .block, .phi, .param, .argument_area, .stack_alloc, .nop => {},
                .atomic_fence => {
                    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                    const fence = ssa.Barrier.decode(func.insts.items(.aux)[i]) orelse return error.UnsupportedOp;
                    switch (fence.kind) {
                        .compiler => {},
                        // All threads of one program are in the inner shareable domain.
                        .full => try code.append(allocator, (ssa.Barrier{ .kind = .dmb, .option = 11 }).aarch64().?),
                        .dmb, .dsb, .isb, .hint, .pause, .lfence, .mfence, .sfence, .breakpoint => try code.append(allocator, fence.aarch64() orelse return error.UnsupportedOp),
                    }
                },
                .atomic_load, .atomic_store => {
                    if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                    const ptr = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR1);
                    const load = op == .atomic_load;
                    const rt = if (load) dstRegOr(dst, SCR0) else try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR0);
                    try code.append(allocator, switch (func.insts.items(.ty)[i]) {
                        .u64 => if (load) enc.ldar64(rt, ptr) else enc.stlr64(rt, ptr),
                        .u32 => if (load) enc.ldar32(rt, ptr) else enc.stlr32(rt, ptr),
                        .u16 => if (load) enc.ldarh(rt, ptr) else enc.stlrh(rt, ptr),
                        .u8 => if (load) enc.ldarb(rt, ptr) else enc.stlrb(rt, ptr),
                        .void, .ptr, .i1, .f32, .f64, .u8x8, .u8x16, .u16x4, .u16x8, .u32x2, .u32x4, .u64x1, .u64x2, .f32x2, .f32x4, .f64x1, .f64x2, .pair64, .pair_ff, .pair_if, .pair_fi, .pair_quad, .floats3, .floats4, .quad_lo, .quad_hi, .arm_result, .variadic_ptr, .sysv_ptr, .win64_ptr => return error.UnsupportedOp,
                    });
                    if (load and dst.tag != .none) try emitStoreToLoc(allocator, code, dst, rt);
                },
                .atomic_rmw_add => try calls.atomic(i, .add),
                .atomic_rmw_sub => try calls.atomic(i, .sub),
                .atomic_rmw_xchg => try calls.atomic(i, .xchg),
                .atomic_rmw_and => try calls.atomic(i, .@"and"),
                .atomic_rmw_or => try calls.atomic(i, .@"or"),
                .atomic_rmw_xor => try calls.atomic(i, .xor),
                .atomic_cas => try calls.atomic(i, .cas),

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
                        try global_patches.append(allocator, .{ .word_idx = patch_idx, .target = .{ .global = lhss[i] }, .rd = rd });
                    }
                    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                },
                .thread_addr => {
                    if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                    const patch_idx: u32 = @intCast(code.items.len);
                    try code.appendSlice(allocator, &.{ enc.NOP, enc.NOP, enc.NOP, enc.NOP });
                    try global_patches.append(allocator, .{ .word_idx = patch_idx, .target = .{ .thread = lhss[i] }, .rd = 0 });
                    try emitStoreToLoc(allocator, code, dst, 0);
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
                .reinterpret, .float_resize, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => try arithmetic.convert(allocator, code, func, mode, locs, i),
                .select => {
                    const user = if (mode == .native and use_count[i] == 1) allocation.single_user[i] else NONE;
                    try arithmetic.select(allocator, code, func, mode, cpu, locs, i, fused, user != NONE and ops[user] == .store8 and rhss[user] == i);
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
                .load8, .load16, .load32, .load64 => {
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
                .store8, .store16, .store32, .store64 => {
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

                .call, .call_indirect => try calls.call(i, if (op == .call) .{ .direct = auxs[i] } else .{ .indirect = auxs[i] }, frame_size, scratch, &fuel_trap_patches, patch_allocator, call_patches),
                .syscall => try calls.syscall(i, vectors, sum, syscall_target),
                .memchr => try calls.memchr(i, page_safe),
                // The unwinder put it in x0, which nothing before this has written.
                .caught => if (dst.tag != .none) try emitStoreToLoc(allocator, code, dst, 0),
                .jump, .unwind => {
                    if (op == .unwind and mode.isSfi()) return error.UnsupportedOp;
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
                .trap => try code.append(allocator, enc.brk(3)),
                .ret => {
                    if (func.ret_type.isPair()) {
                        if (mode.isSfi() or !func.pairSlot(lhss[i], func.ret_type)) return error.UnsupportedOp;
                        const slot = locs[lhss[i]];
                        if (slot.tag != .stack_obj) return error.UnsupportedOp;
                        if (func.ret_type.parts() != 2) {
                            for (0..func.ret_type.parts()) |k| {
                                try emitLoadMem(allocator, code, .load64, 0, SP, slot.val + 8 * @as(u32, @intCast(k)));
                                try code.append(allocator, enc.fmovGprToD(@intCast(k), 0));
                            }
                        } else {
                            try emitLoadMem(allocator, code, .load64, 0, SP, slot.val);
                            try emitLoadMem(allocator, code, .load64, 1, SP, slot.val + 8);
                            switch (func.ret_type) {
                                .pair_ff => try code.appendSlice(allocator, &.{ enc.fmovGprToD(0, 0), enc.fmovGprToD(1, 1) }),
                                .pair_quad => try code.appendSlice(allocator, &.{ enc.fmovGprToD(0, 0), enc.fmovGprToHigh(0, 1) }),
                                .pair64 => {},
                                else => return error.UnsupportedOp,
                            }
                        }
                    } else if (lhss[i] != NONE) {
                        const rret = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], 0);
                        if (mode == .native and func.ret_type.isFloat()) {
                            try code.append(allocator, enc.precision(enc.fmovGprToD(0, rret), func.ret_type == .f32));
                        } else if (rret != 0) try code.append(allocator, enc.movReg(0, rret));
                    }
                    try frame.epilogue(allocator, code, mode, &allocation);
                },
            }
        }
    }

    try frame.finish(allocator, code, mode, &allocation, div_trap_patches.items, fuel_trap_patches.items, branch_patches.items, block_word_off);
    types.Landing.place(landings.items, block_word_off);
    const proved = if (check.on) try check.input(scratch, func, mode, &allocation, callee_clobbers, .{
        .code = code.items,
        .marks = marks.items,
        .starts = block_word_off,
        .vectors = vectors,
        .branches = branch_patches.items,
        .trapped = div_trap_patches.items.len + fuel_trap_patches.items.len != 0,
        .calls = call_patches.items,
        .functions = fn_addr_patches.items,
        .rodata = rodata_patches.items,
        .globals = global_patches.items,
        .externs = extern_patches.items,
        .landings = landings.items,
    }, syscall_target == .linux) else {};
    if (check.on) try check.verify(scratch, proved, code.items);
    if (mode != .native) return frame_size;

    const old: []const u32 = if (check.on) try scratch.dupe(u32, code.items) else &.{};
    const old_landings: []const types.Landing = if (check.on) try scratch.dupe(types.Landing, landings.items) else &.{};
    const cuts: []u32 = if (check.on) try scratch.alloc(u32, old.len) else &.{};
    if (cold.len != 0) @import("branch.zig").hintCold(cold, code.items, branch_patches.items);
    const relocations: @import("peephole.zig").Patches = .{
        .last_use = last_use.items,
        .calls = call_patches.items,
        .functions = fn_addr_patches.items,
        .rodata = rodata_patches.items,
        .globals = global_patches.items,
        .externs = extern_patches.items,
        .landings = landings.items,
        .cuts = cuts,
    };
    code.items.len = try @import("peephole.zig").optimize(scratch, code.items, .strict, relocations);
    if (check.on) try check.peephole_check.prove(scratch, .{
        .old = .{ .words = old, .patches = proved.patches, .landings = old_landings },
        .new = .{ .words = code.items, .patches = try check.relocations(scratch, relocations), .landings = landings.items },
        .calls = try check.calls(scratch, proved, old),
        .returned = check.returned(proved),
        .cuts = cuts,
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
                .load16, .store16 => 2,
                .load32, .store32 => 4,
                .load64, .store64 => 8,
                else => return false,
            };
            const off = switch (op) {
                .load8, .load16, .load32, .load64 => rhs[u],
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
