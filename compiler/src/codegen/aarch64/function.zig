const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const Trace = @import("../../ir/explain.zig").Trace;
const Function = ssa.Function;
const BlockId = ssa.BlockId;
const NONE = ssa.NONE;
const types = @import("types.zig");
const common = @import("../common.zig");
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
const vector_homes = @import("../vector_homes.zig");
const mir = @import("../mfunc.zig");
const selection = @import("selection.zig");
const arithmetic = @import("arithmetic.zig");
const emit = @import("emit.zig");
const peephole = @import("peephole.zig");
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

const DomInfo = ssa.DomInfo;
const opt = @import("../../ir/opt.zig");
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const assert = std.debug.assert;

fn emitPrecompiled(
    allocator: Allocator,
    patch_allocator: Allocator,
    m: *const ssa.Machine,
    syscall_target: CodegenMode,
    code: *ArrayListUnmanaged(u32),
    call_patches: *ArrayListUnmanaged(CallPatch),
    fn_addr_patches: *ArrayListUnmanaged(FnAddrPatch),
    rodata_patches: *ArrayListUnmanaged(RodataPatch),
    global_patches: *ArrayListUnmanaged(GlobalPatch),
    extern_patches: *ArrayListUnmanaged(ExternPatch),
) CodegenError!u32 {
    if (syscall_target.isSfi() or m.code.len % 4 != 0) return error.UnsupportedOp;
    for (try code.addManyAsSlice(allocator, m.code.len / 4), 0..) |*w, i| {
        w.* = std.mem.readInt(u32, m.code[i * 4 ..][0..4], .little);
    }
    for (m.refs) |r| switch (r.kind) {
        .call => |id| try call_patches.append(patch_allocator, .{ .word_idx = r.at / 4, .callee = id }),
        .function => |id| try fn_addr_patches.append(patch_allocator, .{
            .word_idx = r.at / 4,
            .target_fn = id,
            .rd = r.register,
            .part = r.part,
        }),
        .rodata => |at| if (r.part != .site)
            return error.UnsupportedOp
        else
            try rodata_patches.append(patch_allocator, .{
                .word_idx = r.at / 4,
                .rodata_offset = at,
                .rd = r.register,
            }),
        .global => |at| try global_patches.append(patch_allocator, .{
            .word_idx = r.at / 4,
            .target = .{ .global = at },
            .rd = r.register,
            .part = r.part,
        }),
        .external => |id| try extern_patches.append(patch_allocator, .{
            .word_idx = r.at / 4,
            .sym_id = id,
            .rd = r.register,
            .part = r.part,
        }),
        .thread => |t| if (r.part == .site)
            return error.UnsupportedOp
        else
            try global_patches.append(patch_allocator, .{
                .word_idx = r.at / 4,
                .target = .{ .thread = t.number },
                .offset = t.offset,
                .rd = r.register,
                .part = r.part,
            }),
    };
    return m.frame;
}

const Emitter = struct {
    allocator: Allocator,
    scratch: Allocator,
    patch_allocator: Allocator,
    func: *const Function,
    ref_sites: common.RefSites,
    mode: CodegenMode,
    syscall_target: CodegenMode,
    cpu: types.CpuFeatures,
    callee_clobbers: ?[]const u32,
    allocation: regalloc.Allocation,
    machine: *mir.MFunc,
    scalars: []const emit.Scalar,
    vectors: vector_homes.Given,
    cold: []const bool,
    dom: ?DomInfo,
    code: *ArrayListUnmanaged(u32),
    calls: Calls,
    call_patches: *ArrayListUnmanaged(CallPatch),
    fn_addr_patches: *ArrayListUnmanaged(FnAddrPatch),
    rodata_patches: *ArrayListUnmanaged(RodataPatch),
    global_patches: *ArrayListUnmanaged(GlobalPatch),
    extern_patches: *ArrayListUnmanaged(ExternPatch),
    landings: *ArrayListUnmanaged(types.Landing),
    literals: u32 = 0,
    last_use: ArrayListUnmanaged(u32) = .empty,
    branch_patches: ArrayListUnmanaged(BranchPatch) = .empty,
    div_trap_patches: ArrayListUnmanaged(u32) = .empty,
    fuel_trap_patches: ArrayListUnmanaged(u32) = .empty,
    phi_moves: ArrayListUnmanaged(Move) = .empty,
    marks: ArrayListUnmanaged(check.Mark) = .empty,

    /// What the flags say: whether `value` is true, under `cond`. Row `at` found or left that.
    flags: ?struct { value: u32, cond: types.Cond, at: u32 } = null,

    const Selected = union(enum) { done: u32, expand: types.Asked };

    fn emitBlock(e: *Emitter, b_idx: BlockId, blk: ssa.BlockInfo) CodegenError!void {
        const rhss = e.func.insts.items(.rhs);
        var i: u32 = blk.inst_start + 1;
        const fill: u32 = @intCast(e.code.items.len);
        if (e.mode == .native and
            blk.inst_end - i == 4 and
            try emitByteFill(e.allocator, e.code, e.func, e.allocation, b_idx, i))
        {
            // The loop bound comes from the header's compare, not from an operand.
            if (check.on) try e.marks.append(e.scratch, .{ .inst = i, .pos = fill, .extra = rhss[rhss[i] + 1] });
            i += 3;
        }
        if (e.mode == .native) selection.block(e.machine, e.func, e.allocation, e.scalars, &e.vectors, i, blk.inst_end);
        var held: mir.VReg = .zero;
        e.flags = null;
        while (i < blk.inst_end) : (i += 1) {
            const first = i;
            defer if (e.flags) |s| if (s.at != first and !selection.keepsFlags(e.machine, e.func, e.scalars, first)) {
                e.flags = null;
            };
            // The `ret` of a tail call is the jump of its call, and the check reads both as one.
            if (check.on and held == .zero and !(e.func.insts.items(.op)[i] == .ret and rhss[i] == ssa.TAIL)) {
                try e.marks.append(e.scratch, .{ .inst = i, .pos = @intCast(e.code.items.len) });
            }
            if (e.scalars.len != 0) switch (e.scalars[i]) {
                .ordinary => {},
                .dead => continue,
                .cnt,
                .ctz,
                .clz,
                .cnt32,
                .ctz32,
                .clz32,
                .rbit,
                .rbit32,
                .rev,
                .rev32,
                .rev16,
                .rev16_mask,
                .abs,
                => {
                    try emit.emitScalar(
                        e.allocator,
                        e.code,
                        e.func,
                        e.allocation.locs[e.func.insts.items(.lhs)[i]],
                        e.allocation.locs[i],
                        e.scalars[i],
                        e.cpu.cssc,
                    );
                    continue;
                },
            };
            const saves = e.allocation.savesAt(i);
            for (saves) |x| {
                assert(x.register < 32);
                if (x.store and x.place.tag == .spill) {
                    try emitStoreToLoc(e.allocator, e.code, x.place, @intCast(x.register));
                }
            }
            switch (try e.emitSelected(e.machine.get(i), i, blk.inst_end, &held)) {
                .done => |last| i = last,
                .expand => |asked| i = try e.emitInst(b_idx, i, blk.inst_end, asked),
            }
            if (saves.len == 0) continue;
            // What loses registers is one instruction of its own.
            assert(i == first);
            for (saves) |x| {
                if (x.load) {
                    assert(x.register < 32);
                    const r = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, x.place, @intCast(x.register));
                    assert(r == x.register);
                }
            }
        }
        assert(held == .zero);
    }

    fn emitSelected(e: *Emitter, inst: mir.Inst, i: u32, blk_end: u32, held: *mir.VReg) CodegenError!Selected {
        const ops = e.func.insts.items(.op);
        const lhss = e.func.insts.items(.lhs);
        const rhss = e.func.insts.items(.rhs);
        const locs = e.allocation.locs;
        const dst = locs[i];
        switch (inst.op) {
            .expand => return .{ .expand = .value },
            .folded => return .{ .done = i },
            .cmp_branch, .cmp_select => return .{ .expand = .{ .comparison = inst.lhs.id() } },
            .flag_branch, .flag_select => {
                assert(e.flags.?.value == inst.lhs.id());
                return .{ .expand = e.asksFlags() };
            },
            .cmp_value => {
                e.says(i, i, try arithmetic.compare(e.allocator, e.code, e.func, e.mode, locs, i));
                return .{ .done = i };
            },
            .cmp_flags => {
                e.says(i, i, try arithmetic.flags(e.allocator, e.code, e.func, e.mode, locs, i));
                return .{ .done = i };
            },
            .neon => {
                try e.calls.vector(i, inst);
                return .{ .done = i };
            },
            .fp => {
                try arithmetic.emitFloat(e.allocator, e.code, e.func, e.mode, locs, i, inst, held.*);
                held.* = if (inst.fp.forward) mir.VReg.of(i) else .zero;
                return .{ .done = i };
            },
            .ldr_index, .str_index => {
                try @import("indexed.zig").indexed(e.allocator, e.code, e.func, e.mode, locs, inst, i);
                return .{ .done = i };
            },
            .add, .sub, .and_, .orr, .eor, .ubfx, .sbfx, .bic, .orn, .eon, .minus => {
                try arithmetic.shifted(e.allocator, e.code, e.func, e.mode, locs, inst, i);
                if (e.mode == .native and
                    (inst.op == .add or inst.op == .sub) and
                    dst.tag == .reg and
                    e.allocation.use_count[i] == 1 and
                    i + 1 < blk_end and
                    e.allocation.single_user[i] == i + 1 and
                    ops[i + 1] == .bit_and and
                    ops[rhss[i + 1]] == .const_u64 and
                    e.func.constValueAt(rhss[i + 1]) ==
                        0xffff_ffff)
                    try e.last_use.append(e.scratch, @intCast(e.code.items.len - 1));
                return .{ .done = i };
            },
            .extr => {
                const hi = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[inst.lhs.id()], SCR0);
                const lo = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[inst.rhs.id()], SCR1);
                const rd = dstRegOr(locs[inst.result.id()], SCR0);
                try e.code.append(e.allocator, enc.extrReg(rd, hi, lo, inst.shift.amount));
                try emitStoreToLoc(e.allocator, e.code, locs[inst.result.id()], rd);
                return .{ .done = inst.result.id() };
            },
            .adds_flags, .subs_flags, .signed_value => {
                assert(ops[i] == .add or ops[i] == .sub);
                const sub = ops[i] == .sub;
                const a = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[lhss[i]], SCR0);
                const rd = dstRegOr(dst, SCR0);
                const other = locs[rhss[i]];
                if (other.tag == .remat and e.func.constValueAt(other.val) <= arithmetic.compare_limit) {
                    const k: u12 = @intCast(e.func.constValueAt(other.val));
                    try e.code.append(e.allocator, if (sub) enc.subsImm(rd, a, k) else enc.addsImm(rd, a, k, false));
                } else {
                    const b = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, other, SCR1);
                    try e.code.append(e.allocator, if (sub) enc.subsReg(rd, a, b) else enc.addsReg(rd, a, b));
                }
                if (dst.tag != .reg) try emitStoreToLoc(e.allocator, e.code, dst, rd);
                if (inst.result != .zero) {
                    const last = inst.result.id();
                    const over = ssa.overflow.group(e.func, i, last).?;
                    const cond: types.Cond = if (over) .vs else .vc;
                    if (inst.op == .signed_value) {
                        const result = dstRegOr(locs[last], SCR0);
                        try e.code.append(e.allocator, enc.cset(result, cond));
                        if (locs[last].tag != .reg) try emitStoreToLoc(e.allocator, e.code, locs[last], result);
                    }
                    e.says(i, last, cond);
                    return .{ .done = last };
                }
                // A sum that wraps has a carry. A difference that wraps has none.
                e.says(i, i + 1, if (sub) .cc else .cs);
                return .{ .done = i + 1 };
            },
            .adds_adc, .subs_sbc => {
                const sub = inst.op == .subs_sbc;
                const last = inst.result.id();
                // High inputs are live across the low definition (or use
                // that result itself). Commit it before reusing scratch.
                // All spill and rematerialization sequences preserve NZCV.
                const a = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[lhss[i]], SCR0);
                const lo = dstRegOr(dst, SCR0);
                const b = locs[rhss[i]];
                const small: ?u12 = if (b.tag == .remat) std.math.cast(u12, e.func.constValueAt(b.val)) else null;
                if (small) |c| {
                    try e.code.append(e.allocator, if (sub) enc.subsImm(lo, a, c) else enc.addsImm(lo, a, c, false));
                } else {
                    const from = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, b, SCR1);
                    try e.code.append(e.allocator, if (sub) enc.subsReg(lo, a, from) else enc.addsReg(lo, a, from));
                }
                if (dst.tag != .reg) try emitStoreToLoc(e.allocator, e.code, dst, lo);

                // A final carry or high sum takes at most two more rows.
                // Consume each complete middle limb at its original position,
                // writing only the surviving sum and keeping carry in NZCV.
                var p = i + 2;
                while (last + 1 - p >= selection.limb_rows) : (p += selection.limb_rows) {
                    const x = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[lhss[p]], SCR0);
                    const y = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[rhss[p]], SCR1);
                    const sum = locs[p + 2];
                    const rd = dstRegOr(sum, SCR0);
                    try e.code.append(e.allocator, enc.adcsReg(rd, x, y));
                    if (sum.tag != .reg) try emitStoreToLoc(e.allocator, e.code, sum, rd);
                }

                const rx = if (inst.lhs != .zero)
                    try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[inst.lhs.id()], SCR0)
                else
                    XZR;
                const ry = if (inst.rhs != .zero)
                    try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[inst.rhs.id()], SCR1)
                else
                    XZR;
                const hi = dstRegOr(locs[last], SCR0);
                if (sub and last == i + 1) {
                    try e.code.append(e.allocator, enc.sbcReg(SCR2, XZR, XZR));
                    try e.code.append(e.allocator, enc.subReg(hi, XZR, SCR2));
                } else {
                    try e.code.append(e.allocator, if (sub) enc.sbcReg(hi, rx, ry) else enc.adcReg(hi, rx, ry));
                    // The check of a sum: nobody but the branch behind it asks for the carry.
                    if (!sub and
                        last == i + 1 and
                        e.allocation.use_count[last] == 1 and
                        last + 1 < blk_end and
                        ops[last + 1] == .branch and
                        lhss[last + 1] == last)
                        try e.last_use.append(e.scratch, @intCast(e.code.items.len - 1));
                }
                if (locs[last].tag != .reg) try emitStoreToLoc(e.allocator, e.code, locs[last], hi);
                return .{ .done = last };
            },
        }
    }

    /// Row `at` leaves flags that say whether `value` is true.
    fn says(e: *Emitter, at: u32, value: u32, cond: types.Cond) void {
        e.flags = .{ .value = value, .cond = cond, .at = at };
    }

    /// For the row that was marked last, which reads the flags instead of its condition.
    fn asksFlags(e: *Emitter) types.Asked {
        if (check.on) e.marks.items[e.marks.items.len - 1].flags = true;
        return .{ .flags = e.flags.?.cond };
    }

    fn emitInst(e: *Emitter, b_idx: BlockId, i: u32, blk_end: u32, asked: types.Asked) CodegenError!u32 {
        const ops = e.func.insts.items(.op);
        const lhss = e.func.insts.items(.lhs);
        const rhss = e.func.insts.items(.rhs);
        const auxs = e.func.insts.items(.aux);
        const locs = e.allocation.locs;
        const op = ops[i];
        const dst = locs[i];
        switch (op) {
            .block, .phi, .param, .argument_area, .stack_alloc, .nop => {},
            .atomic_fence,
            .atomic_load,
            .atomic_store,
            .atomic_rmw_add,
            .atomic_rmw_sub,
            .atomic_rmw_xchg,
            .atomic_rmw_and,
            .atomic_rmw_or,
            .atomic_rmw_xor,
            .atomic_cas,
            => try e.emitAtomic(i),
            .const_u64, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .thread_addr => try e.emitAddress(i),
            .copy => {
                const src = locs[lhss[i]];
                // A coalesced spill already holds the whole word, just as on a phi edge.
                if (dst.tag == .spill and std.meta.eql(src, dst)) return i;
                const src_r = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, src, SCR0);
                try emitStoreToLoc(e.allocator, e.code, dst, src_r);
            },
            .add,
            .sub,
            .mul,
            .umulh,
            .smulh,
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
            .ror,
            .ror32,
            => {
                try arithmetic.integer(e.allocator, e.code, e.func, e.mode, locs, i, e.scratch, &e.div_trap_patches);
                // Preserve the local SSA death proof across a loop backedge.
                // A register ALU op ends with its result word. The word pass also
                // checks adjacency and the actual operand registers.
                if (e.mode == .native and dst.tag == .reg and e.allocation.use_count[i] == 1 and
                    i + 1 < blk_end and e.allocation.single_user[i] == i + 1)
                {
                    const next_op = ops[i + 1];
                    const is_madd = op == .mul and (next_op == .add or next_op == .sub);
                    const is_narrow32 = (op == .add or op == .sub or op == .mul) and
                        next_op == .bit_and and
                        ops[rhss[i + 1]] == .const_u64 and
                        e.func.constValueAt(rhss[i + 1]) == 0xffff_ffff;
                    if (is_madd or is_narrow32 or decidesBranch(e.func, e.allocation, i)) {
                        try e.last_use.append(e.scratch, @intCast(e.code.items.len - 1));
                    }
                }
            },
            .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => {
                const cond = try arithmetic.compare(e.allocator, e.code, e.func, e.mode, locs, i);
                if (e.mode == .native) e.says(i, i, cond);
            },
            .fadd, .fsub, .fmul, .fdiv, .fneg, .fsqrt => try arithmetic.emitFloat(
                e.allocator,
                e.code,
                e.func,
                e.mode,
                locs,
                i,
                selection.float(e.func, i).?,
                .zero,
            ),
            .reinterpret, .float_resize, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => try arithmetic.convert(
                e.allocator,
                e.code,
                e.func,
                e.mode,
                locs,
                i,
            ),
            .select => {
                const user = if (e.mode == .native and e.allocation.use_count[i] == 1)
                    e.allocation.single_user[i]
                else
                    NONE;
                const c = lhss[i];
                const known = if (e.flags) |s| s.value == c else false;
                // With more readers than this one the comparison has to leave its flags.
                const extrema = e.cpu.cssc and e.allocation.use_count[c] == 1;
                const folded: ?u32 = if (e.mode != .native) null else for ([_]u32{ rhss[i], auxs[i] }) |v| {
                    if (e.machine.get(v).op == .folded) break v;
                } else null;
                const cond = try arithmetic.select(
                    e.allocator,
                    e.code,
                    e.func,
                    e.mode,
                    extrema,
                    locs,
                    i,
                    if (asked == .value and known) e.asksFlags() else asked,
                    folded,
                    user != NONE and ops[user] == .store8 and rhss[user] == i,
                );
                if (cond) |s| e.says(i, c, s) else e.flags = null;
            },
            .gep,
            .load8,
            .load16,
            .load32,
            .load64,
            .store8,
            .store16,
            .store32,
            .store64,
            .sfi_load8,
            .sfi_load64,
            .sfi_store8,
            .sfi_store64,
            => return e.emitMemory(i, blk_end),
            .call, .call_indirect => try e.calls.call(
                i,
                if (op == .call) .{ .direct = auxs[i] } else .{ .indirect = auxs[i] },
                &e.allocation,
                e.scratch,
                &e.fuel_trap_patches,
                e.patch_allocator,
                e.call_patches,
            ),
            .vector => return if (e.mode.isSfi()) error.UnconfinedMemForbiddenInSfi else error.UnsupportedOp,
            .v128, .vfma, .load128, .peek128, .store128 => return error.UnsupportedOp,
            .encoded => try e.calls.encoded(i),
            .syscall => try e.calls.syscall(i, e.syscall_target),
            .memchr => try e.calls.memchr(i),
            // The unwinder put it in x0, which nothing before this has written.
            .caught => if (dst.tag != .none) try emitStoreToLoc(e.allocator, e.code, dst, 0),
            .jump, .unwind, .branch, .trap, .ret => try e.emitControl(b_idx, i, asked),
        }
        return i;
    }

    fn emitAtomic(e: *Emitter, i: u32) CodegenError!void {
        const op = e.func.insts.items(.op)[i];
        const locs = e.allocation.locs;
        switch (op) {
            .atomic_fence => {
                if (e.mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                const fence = ssa.Barrier.decode(e.func.insts.items(.aux)[i]) orelse return error.UnsupportedOp;
                switch (fence.kind) {
                    // The peephole moves plain loads past each other, and stops at a word that is none.
                    .compiler => try e.code.append(e.allocator, enc.NOP),
                    // All threads of one program are in the inner shareable domain.
                    .full => try e.code.append(e.allocator, (ssa.Barrier{ .kind = .dmb, .option = 11 }).aarch64().?),
                    .dmb, .dsb, .isb, .hint, .pause, .lfence, .mfence, .sfence, .breakpoint => try e.code.append(
                        e.allocator,
                        fence.aarch64() orelse return error.UnsupportedOp,
                    ),
                }
            },
            .atomic_load, .atomic_store => {
                if (e.mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                const dst = locs[i];
                const ptr = try emitLoadFromLoc(
                    e.allocator,
                    e.code,
                    e.func,
                    e.mode,
                    locs[e.func.insts.items(.lhs)[i]],
                    SCR1,
                );
                const load = op == .atomic_load;
                const rt = if (load)
                    dstRegOr(dst, SCR0)
                else
                    try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[e.func.insts.items(.rhs)[i]], SCR0);
                const width = e.func.insts.items(.ty)[i].atomicWidth() orelse return error.UnsupportedOp;
                try e.code.append(e.allocator, if (load) enc.ldar(width, rt, ptr) else enc.stlr(width, rt, ptr));
                if (load and dst.tag != .none) try emitStoreToLoc(e.allocator, e.code, dst, rt);
            },
            .atomic_rmw_add => try e.calls.atomic(i, .add),
            .atomic_rmw_sub => try e.calls.atomic(i, .sub),
            .atomic_rmw_xchg => try e.calls.atomic(i, .xchg),
            .atomic_rmw_and => try e.calls.atomic(i, .@"and"),
            .atomic_rmw_or => try e.calls.atomic(i, .@"or"),
            .atomic_rmw_xor => try e.calls.atomic(i, .xor),
            .atomic_cas => try e.calls.atomic(i, .cas),
            else => unreachable,
        }
    }

    fn emitAddress(e: *Emitter, i: u32) CodegenError!void {
        const op = e.func.insts.items(.op)[i];
        const lhs = e.func.insts.items(.lhs)[i];
        const aux = e.func.insts.items(.aux)[i];
        const dst = e.allocation.locs[i];
        switch (op) {
            .const_u64 => {
                if (dst.tag == .remat) return;
                const rd = dstRegOr(dst, SCR0);
                try emitImm64(e.allocator, e.code, rd, e.func.constValueAt(i), e.mode);
                if (dst.tag != .reg) try emitStoreToLoc(e.allocator, e.code, dst, rd);
            },
            .fn_ptr, .str_ptr => {
                if (e.mode == .sc_sfi_guard4g) return error.UnsupportedOp;
                const rd = dstRegOr(dst, SCR0);
                const patch_idx: u32 = @intCast(e.code.items.len);
                try e.code.appendSlice(e.allocator, &.{ enc.NOP, enc.NOP });
                if (op == .fn_ptr) {
                    try e.fn_addr_patches.append(e.patch_allocator, .{
                        .word_idx = patch_idx,
                        .target_fn = aux,
                        .rd = rd,
                        .site = e.ref_sites.at(e.func, i),
                    });
                } else {
                    try e.rodata_patches.append(e.patch_allocator, .{
                        .word_idx = patch_idx,
                        .rodata_offset = lhs,
                        .rd = rd,
                        .site = e.ref_sites.at(e.func, i),
                    });
                }
                if (dst.tag != .reg) try emitStoreToLoc(e.allocator, e.code, dst, rd);
            },
            .global_addr, .extern_addr => {
                if (e.mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                const rd = dstRegOr(dst, SCR0);
                const patch_idx: u32 = @intCast(e.code.items.len);
                try e.code.appendSlice(e.allocator, &.{ enc.NOP, enc.NOP });
                if (op == .extern_addr) {
                    try e.extern_patches.append(e.allocator, .{
                        .word_idx = patch_idx,
                        .sym_id = lhs,
                        .rd = rd,
                        .site = e.ref_sites.at(e.func, i),
                    });
                } else {
                    try e.global_patches.append(e.allocator, .{
                        .word_idx = patch_idx,
                        .target = .{ .global = lhs },
                        .rd = rd,
                        .site = e.ref_sites.at(e.func, i),
                    });
                }
                if (dst.tag != .reg) try emitStoreToLoc(e.allocator, e.code, dst, rd);
            },
            .thread_addr => {
                if (e.mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
                const patch_idx: u32 = @intCast(e.code.items.len);
                try e.code.appendSlice(e.allocator, &.{ enc.NOP, enc.NOP, enc.NOP, enc.NOP });
                try e.global_patches.append(e.allocator, .{
                    .word_idx = patch_idx,
                    .target = .{ .thread = lhs },
                    .rd = 0,
                    .site = e.ref_sites.at(e.func, i),
                });
                try emitStoreToLoc(e.allocator, e.code, dst, 0);
            },
            else => unreachable,
        }
    }

    fn emitMemory(e: *Emitter, i: u32, blk_end: u32) CodegenError!u32 {
        const ops = e.func.insts.items(.op);
        const lhss = e.func.insts.items(.lhs);
        const rhss = e.func.insts.items(.rhs);
        const auxs = e.func.insts.items(.aux);
        const locs = e.allocation.locs;
        const op = ops[i];
        const dst = locs[i];
        switch (op) {
            .gep => {
                const rbase = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[lhss[i]], SCR0);
                const ridx = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[rhss[i]], SCR1);
                const scale = auxs[i];
                const rd = dstRegOr(dst, SCR0);
                switch (scale) {
                    1 => try e.code.append(e.allocator, enc.addReg(rd, rbase, ridx)),
                    2 => try e.code.append(e.allocator, enc.addRegLsl(rd, rbase, ridx, 1)),
                    4 => try e.code.append(e.allocator, enc.addRegLsl(rd, rbase, ridx, 2)),
                    8 => try e.code.append(e.allocator, enc.addRegLsl(rd, rbase, ridx, 3)),
                    else => {
                        try emitImm64(e.allocator, e.code, SCR2, scale, e.mode);
                        try e.code.append(e.allocator, enc.mulReg(SCR2, ridx, SCR2));
                        try e.code.append(e.allocator, enc.addReg(rd, rbase, SCR2));
                    },
                }
                if (dst.tag != .reg) try emitStoreToLoc(e.allocator, e.code, dst, rd);
            },
            .load8, .load16, .load32, .load64 => {
                const ptr_loc = locs[lhss[i]];
                if (e.mode.isSfi() and ptr_loc.tag != .stack_obj) return error.UnconfinedMemForbiddenInSfi;
                const off = rhss[i];
                const total_off = try memoryOffset(
                    e.mode,
                    op,
                    ptr_loc,
                    off,
                    lhss[lhss[i]],
                    e.allocation.locals_base,
                    e.allocation.spills_base,
                    e.allocation.frame_size,
                );
                const base_reg: u5 = if (ptr_loc.tag == .stack_obj)
                    SP
                else
                    try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, ptr_loc, SCR1);
                if (e.mode == .native and op == .load64 and i + 1 < blk_end and
                    ops[i + 1] == .load64 and lhss[i + 1] == lhss[i] and rhss[i + 1] == off + 8 and
                    dst.tag == .reg and locs[i + 1].tag == .reg and dst.val != locs[i + 1].val and
                    (total_off & 7) == 0 and (total_off >> 3) <= 63)
                {
                    try e.code.append(
                        e.allocator,
                        enc.ldp64(@intCast(dst.val), @intCast(locs[i + 1].val), base_reg, @intCast(total_off >> 3)),
                    );
                    return i + 1;
                }
                const rd = dstRegOr(dst, SCR0);
                try emitLoadMem(e.allocator, e.code, op, rd, base_reg, total_off);
                if (dst.tag != .reg) try emitStoreToLoc(e.allocator, e.code, dst, rd);
            },
            .store8, .store16, .store32, .store64 => {
                const ptr_loc = locs[lhss[i]];
                if (e.mode.isSfi() and ptr_loc.tag != .stack_obj) return error.UnconfinedMemForbiddenInSfi;
                const off = auxs[i];
                const total_off = try memoryOffset(
                    e.mode,
                    op,
                    ptr_loc,
                    off,
                    lhss[lhss[i]],
                    e.allocation.locals_base,
                    e.allocation.spills_base,
                    e.allocation.frame_size,
                );
                if (e.mode == .native and op == .store64 and i + 1 < blk_end and
                    ops[i + 1] == .store64 and lhss[i + 1] == lhss[i] and auxs[i + 1] == off + 8 and
                    (total_off & 7) == 0 and (total_off >> 3) <= 63)
                {
                    const base_reg: u5 = if (ptr_loc.tag == .stack_obj)
                        SP
                    else
                        try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, ptr_loc, SCR1);
                    const first = try emit.emitLoadFromLocZero(
                        e.allocator,
                        e.code,
                        e.func,
                        e.mode,
                        locs[rhss[i]],
                        SCR0,
                    );
                    const second = try emit.emitLoadFromLocZero(
                        e.allocator,
                        e.code,
                        e.func,
                        e.mode,
                        locs[rhss[i + 1]],
                        SCR2,
                    );
                    try e.code.append(e.allocator, enc.stp64(first, second, base_reg, @intCast(total_off >> 3)));
                    return i + 1;
                }
                const val_reg = try emit.emitLoadFromLocZero(e.allocator, e.code, e.func, e.mode, locs[rhss[i]], SCR0);
                const base_reg: u5 = if (ptr_loc.tag == .stack_obj)
                    SP
                else
                    try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, ptr_loc, SCR1);
                try emitStoreMem(e.allocator, e.code, op, val_reg, base_reg, total_off);
            },
            .sfi_load8, .sfi_load64 => {
                const ridx = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[lhss[i]], SCR1);
                const rd = dstRegOr(dst, SCR0);
                try e.code.append(
                    e.allocator,
                    if (op == .sfi_load8) enc.sfiLdrbUxtw(rd, ridx) else enc.sfiLdr64Uxtw(rd, ridx),
                );
                if (dst.tag != .reg) try emitStoreToLoc(e.allocator, e.code, dst, rd);
            },
            .sfi_store8, .sfi_store64 => {
                const ridx = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[lhss[i]], SCR1);
                const rval = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[rhss[i]], SCR0);
                try e.code.append(
                    e.allocator,
                    if (op == .sfi_store8) enc.sfiStrbUxtw(rval, ridx) else enc.sfiStr64Uxtw(rval, ridx),
                );
            },
            else => unreachable,
        }
        return i;
    }

    fn emitControl(e: *Emitter, b_idx: BlockId, i: u32, asked: types.Asked) CodegenError!void {
        const op = e.func.insts.items(.op)[i];
        const lhs = e.func.insts.items(.lhs)[i];
        const rhs = e.func.insts.items(.rhs)[i];
        const aux = e.func.insts.items(.aux)[i];
        const locs = e.allocation.locs;
        switch (op) {
            .jump, .unwind => {
                if (op == .unwind and e.mode.isSfi()) return error.UnsupportedOp;
                try collectPhiMoves(e.scratch, e.func, b_idx, aux, locs, &e.phi_moves);
                try emitParallelMoves(e.allocator, e.code, e.func, e.mode, e.phi_moves.items);
                if (e.mode.isSfi() and (aux <= b_idx or e.dom.?.dominates(aux, b_idx))) {
                    // Place `subs x27, x27, #1; b.lt <exit>` immediately before backward `b`
                    // so `sc-sfi-verify`'s adjacent back-edge guard pattern matches verbatim!
                    try emitFuelCheck(e.allocator, e.code, e.scratch, &e.fuel_trap_patches, 1);
                }
                if (aux != b_idx + 1) try e.appendBranch(aux, .b, 0);
            },
            .branch => try e.emitBranch(b_idx, i, lhs, rhs, aux, asked),
            .trap => try e.code.append(e.allocator, enc.brk(3)),
            // Its call jumped already. Without the call right before it, the frame would grow.
            .ret => if (rhs != ssa.TAIL)
                try e.emitRet(lhs)
            else if (i == 0 or !e.func.tailCall(i - 1))
                return error.TailCallLost,
            else => unreachable,
        }
    }

    fn appendBranch(e: *Emitter, target: BlockId, kind: @FieldType(BranchPatch, "kind"), rt: u5) CodegenError!void {
        const patch_idx: u32 = @intCast(e.code.items.len);
        try e.code.append(e.allocator, enc.NOP);
        try e.branch_patches.append(e.scratch, .{
            .word_idx = patch_idx,
            .target_block = target,
            .kind = kind,
            .rt = rt,
        });
    }

    fn emitBranch(
        e: *Emitter,
        b_idx: BlockId,
        i: u32,
        cond: u32,
        t_blk: BlockId,
        f_blk: BlockId,
        asked: types.Asked,
    ) CodegenError!void {
        const locs = e.allocation.locs;
        var t_moves: ArrayListUnmanaged(Move) = .empty;
        var f_moves: ArrayListUnmanaged(Move) = .empty;
        try collectPhiMoves(e.scratch, e.func, b_idx, t_blk, locs, &t_moves);
        try collectPhiMoves(e.scratch, e.func, b_idx, f_blk, locs, &f_moves);

        if (e.mode == .native) {
            return @import("branch.zig").native(
                e.cold,
                e.allocator,
                e.code,
                e.scratch,
                &e.branch_patches,
                e.func,
                locs,
                i,
                b_idx + 1,
                t_moves.items,
                f_moves.items,
                asked,
            );
        }
        const cond_reg = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[cond], SCR2);
        const direct = t_moves.items.len == 0 and f_moves.items.len == 0;
        const skip = e.code.items.len;
        if (!direct) try e.code.append(e.allocator, enc.NOP);
        inline for (.{ t_blk, f_blk }, .{ t_moves.items, f_moves.items }, 0..) |target, moves, edge| {
            if (!direct) {
                if (edge == 1) e.code.items[skip] = enc.cbz(cond_reg, @intCast(e.code.items.len - skip));
                try emitParallelMoves(e.allocator, e.code, e.func, e.mode, moves);
            }
            if (target <= b_idx or e.dom.?.dominates(target, b_idx)) {
                try emitFuelCheck(e.allocator, e.code, e.scratch, &e.fuel_trap_patches, 1);
            }
            try e.appendBranch(
                target,
                if (edge == 0 and direct) .cbnz else .b,
                if (edge == 0 and direct) cond_reg else 0,
            );
        }
    }

    fn emitRet(e: *Emitter, lhs: u32) CodegenError!void {
        const locs = e.allocation.locs;
        if (e.func.ret_type.isPair()) {
            if (e.mode.isSfi() or !e.func.pairSlot(lhs, e.func.ret_type)) return error.UnsupportedOp;
            const slot = locs[lhs];
            if (slot.tag != .stack_obj) return error.UnsupportedOp;
            if (e.func.ret_type.parts() != 2) {
                for (0..e.func.ret_type.parts()) |k| {
                    try emitLoadMem(e.allocator, e.code, .load64, 0, SP, slot.val + 8 * @as(u32, @intCast(k)));
                    try e.code.append(e.allocator, enc.fmovGprToD(@intCast(k), 0));
                }
            } else {
                try emitLoadMem(e.allocator, e.code, .load64, 0, SP, slot.val);
                try emitLoadMem(e.allocator, e.code, .load64, 1, SP, slot.val + 8);
                switch (e.func.ret_type) {
                    .pair_ff => try e.code.appendSlice(e.allocator, &.{ enc.fmovGprToD(0, 0), enc.fmovGprToD(1, 1) }),
                    .pair_quad => try e.code.appendSlice(
                        e.allocator,
                        &.{ enc.fmovGprToD(0, 0), enc.fmovGprToHigh(0, 1) },
                    ),
                    .pair64 => {},
                    else => return error.UnsupportedOp,
                }
            }
        } else if (lhs != NONE) {
            if (e.mode == .native and e.func.ret_type.isFloat()) {
                if (arithmetic.floatHome(locs[lhs])) |vr| {
                    if (vr != 0) {
                        try e.code.append(e.allocator, enc.precision(enc.fmovDReg(0, vr), e.func.ret_type == .f32));
                    }
                } else {
                    const rret = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[lhs], 0);
                    try e.code.append(e.allocator, enc.precision(enc.fmovGprToD(0, rret), e.func.ret_type == .f32));
                }
            } else {
                const rret = try emitLoadFromLoc(e.allocator, e.code, e.func, e.mode, locs[lhs], 0);
                if (rret != 0) try e.code.append(e.allocator, enc.movReg(0, rret));
            }
        }
        try frame.epilogue(e.allocator, e.code, e.mode, &e.allocation);
    }

    fn finalize(e: *Emitter, block_word_off: []const u32, trace: ?*Trace) CodegenError!void {
        try frame.finish(
            e.allocator,
            e.code,
            e.mode,
            &e.allocation,
            e.div_trap_patches.items,
            e.fuel_trap_patches.items,
            e.branch_patches.items,
            block_word_off,
        );
        types.Landing.place(e.landings.items, block_word_off);
        const proved = if (check.on) try check.input(e.scratch, e.func, e.mode, &e.allocation, e.callee_clobbers, .{
            .code = e.code.items,
            .marks = e.marks.items,
            .starts = block_word_off,
            .vectors = e.vectors.registers,
            .branches = e.branch_patches.items,
            .trapped = e.div_trap_patches.items.len + e.fuel_trap_patches.items.len != 0,
            .calls = e.call_patches.items,
            .functions = e.fn_addr_patches.items,
            .rodata = e.rodata_patches.items,
            .globals = e.global_patches.items,
            .externs = e.extern_patches.items,
            .landings = e.landings.items,
        }, e.syscall_target == .linux) else {};
        if (check.on) try check.verify(e.scratch, proved, e.code.items);
        if (e.mode != .native) return;
        // The check of the peephole follows a call that comes back, and the jump of a tail call does not, so the words
        // stay as they are.
        for (e.func.insts.items(.op), e.func.insts.items(.rhs)) |op, rhs| {
            if (op == .ret and rhs == ssa.TAIL) {
                if (trace) |t| {
                    const same = try e.scratch.alloc(u32, e.code.items.len);
                    for (same, 0..) |*to, k| to.* = @intCast(k);
                    try @import("../explain.zig").save(
                        t,
                        proved,
                        check.Decoder{ .words = e.code.items },
                        e.code.items,
                        same,
                        proved.patches,
                    );
                    t.length = e.code.items.len;
                }
                return;
            }
        }

        const old: []const u32 = if (check.on) try e.scratch.dupe(u32, e.code.items) else &.{};
        const old_landings: []const types.Landing = if (check.on)
            try e.scratch.dupe(types.Landing, e.landings.items)
        else
            &.{};
        const placed = if (trace) |t| t.loops != null else false;
        const cuts: []u32 = if (check.on or placed) try e.scratch.alloc(u32, e.code.items.len) else &.{};
        if (e.cold.len != 0) @import("branch.zig").hintCold(e.cold, e.code.items, e.branch_patches.items);
        const relocations: peephole.Patches = .{
            .last_use = e.last_use.items,
            .calls = e.call_patches.items,
            .functions = e.fn_addr_patches.items,
            .rodata = e.rodata_patches.items,
            .globals = e.global_patches.items,
            .externs = e.extern_patches.items,
            .landings = e.landings.items,
            .cuts = cuts,
            .literals = &e.literals,
        };
        e.code.items.len = try peephole.optimize(e.scratch, e.code.items, .strict, relocations);
        const patches = if (check.on) try check.relocations(e.scratch, relocations) else {};
        if (check.on) try check.peephole_check.prove(e.scratch, .{
            .old = .{ .words = old, .patches = proved.patches, .landings = old_landings },
            .new = .{ .words = e.code.items, .patches = patches, .landings = e.landings.items },
            .calls = try check.calls(e.scratch, proved, old),
            .returned = check.returned(proved),
            .cuts = cuts,
        });
        if (placed) try e.writeLoops(trace.?, block_word_off, cuts);
        if (trace) |t| {
            if (t.enabled) {
                try @import("../explain.zig").save(t, proved, check.Decoder{ .words = old }, old, cuts, patches);
                t.length = e.code.items.len;
            }
        }
    }

    fn writeLoops(e: *Emitter, t: *Trace, before: []const u32, cuts: []const u32) CodegenError!void {
        const starts = try e.scratch.alloc(u32, before.len + 1);
        starts[before.len] = @intCast(e.code.items.len);
        var k = before.len;
        while (k != 0) {
            k -= 1;
            // A word that a rewrite moved or took along has no place. The next one that has one stands for it.
            var at = before[k];
            while (at < cuts.len and cuts[at] == NONE) at += 1;
            starts[k] = if (at < cuts.len) @min(cuts[at], starts[k + 1]) else starts[k + 1];
        }
        var out: std.Io.Writer.Allocating = .init(t.arena.allocator());
        opt.writeLoops(&out.writer, e.scratch, e.func, t.loops.?.callees, starts) catch return error.OutOfMemory;
        t.loops.?.text = out.written();
    }
};

/// Whether all that `v`, one bit of a word, is for is the branch behind it: by itself or compared with 0.
fn decidesBranch(f: *const Function, a: regalloc.Allocation, v: u32) bool {
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    if (ops[v] != .bit_and or ops[rhs[v]] != .const_u64 or @popCount(f.constValueAt(rhs[v])) != 1) return false;
    if (ops[v + 1] == .branch) return lhs[v + 1] == v;
    if (ops[v + 1] != .cmp_eq and ops[v + 1] != .cmp_ne) return false;
    return v + 2 < f.insts.len and a.use_count[v + 1] == 1 and ops[v + 2] == .branch and lhs[v + 2] == v + 1;
}

pub const BuildOpts = struct {
    build_local_opt: bool = false,
    module: ?*const ssa.Module = null,
};

pub fn compileFunction(
    allocator: Allocator,
    scratch: Allocator,
    patch_allocator: Allocator,
    source: *const Function,
    syscall_target: CodegenMode,
    cpu: types.CpuFeatures,
    callee_clobbers: ?[]const u32,
    code: *ArrayListUnmanaged(u32),
    call_patches: *ArrayListUnmanaged(CallPatch),
    fn_addr_patches: *ArrayListUnmanaged(FnAddrPatch),
    rodata_patches: *ArrayListUnmanaged(RodataPatch),
    global_patches: *ArrayListUnmanaged(GlobalPatch),
    extern_patches: *ArrayListUnmanaged(ExternPatch),
    unwind: *types.Unwind,
    trace: ?*Trace,
) CodegenError!u32 {
    return compileFunctionWithOpts(
        allocator,
        scratch,
        patch_allocator,
        source,
        syscall_target,
        cpu,
        callee_clobbers,
        .{},
        code,
        call_patches,
        fn_addr_patches,
        rodata_patches,
        global_patches,
        extern_patches,
        unwind,
        trace,
    );
}

pub fn compileFunctionWithOpts(
    allocator: Allocator,
    scratch: Allocator,
    patch_allocator: Allocator,
    source: *const Function,
    syscall_target: CodegenMode,
    cpu: types.CpuFeatures,
    callee_clobbers: ?[]const u32,
    build_opts: BuildOpts,
    code: *ArrayListUnmanaged(u32),
    call_patches: *ArrayListUnmanaged(CallPatch),
    fn_addr_patches: *ArrayListUnmanaged(FnAddrPatch),
    rodata_patches: *ArrayListUnmanaged(RodataPatch),
    global_patches: *ArrayListUnmanaged(GlobalPatch),
    extern_patches: *ArrayListUnmanaged(ExternPatch),
    unwind: *types.Unwind,
    trace: ?*Trace,
) CodegenError!u32 {
    if (source.machine) |m| {
        return emitPrecompiled(
            allocator,
            patch_allocator,
            m,
            syscall_target,
            code,
            call_patches,
            fn_addr_patches,
            rodata_patches,
            global_patches,
            extern_patches,
        );
    }
    // Linux and Darwin share the native register and frame conventions.
    const mode: CodegenMode = if (syscall_target == .linux) .native else syscall_target;
    // The shared optimizer also feeds cross-target and sandbox builds.
    // Materialize native-only instructions in worker-local storage.
    var ref_sites = common.RefSites.init(source);
    var mapped: ?Function = null;
    defer if (mapped) |*m_fn| m_fn.deinit(scratch);
    if (mode == .native and build_opts.build_local_opt and opt.mayMap(source) and opt.canDeferMap(source)) {
        if (ref_sites.has_refs) {
            var tagged = try ref_sites.tag(scratch, source);
            defer tagged.deinit(scratch);
            mapped = opt.mapFunc(scratch, scratch, &tagged) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.SilentChange,
                error.BrokenFunction,
                error.No,
                error.InvalidRewrite,
                => return error.WrongAllocation,
            };
            if (mapped != null) try ref_sites.extract(scratch, &mapped.?);
        } else {
            mapped = opt.mapFunc(scratch, scratch, source) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.SilentChange,
                error.BrokenFunction,
                error.No,
                error.InvalidRewrite,
                => return error.WrongAllocation,
            };
        }
        if (mapped) |*m_fn| if (trace) |t| try t.record(m_fn, "vector");
    }
    const f_mapped = if (mapped) |*m_fn| m_fn else source;
    var build_opt: ?Function = null;
    defer if (build_opt) |*o_fn| o_fn.deinit(scratch);
    if (mode == .native and
        build_opts.build_local_opt and
        f_mapped.insts.len != 0 and
        f_mapped.blocks.items.len != 0)
    {
        var copy = if (ref_sites.has_refs) try ref_sites.tag(scratch, f_mapped) else try f_mapped.clone(scratch);
        errdefer copy.deinit(scratch);
        try opt.optimizeBuildFunc(scratch, &copy, scratch, trace);
        if (ref_sites.has_refs) try ref_sites.extract(scratch, &copy);
        build_opt = copy;
    }
    const f_opt = if (build_opt) |*o_fn| o_fn else f_mapped;
    var colored: ?Function = null;
    defer if (colored) |*c_fn| c_fn.deinit(scratch);
    if (mode == .native and
        build_opts.build_local_opt and
        opt.passes.runs(.stack_coloring) and
        opt.stackColoringHasCandidates(f_opt))
    {
        const seq = try ref_sites.snapshot(scratch, f_opt);
        var copy = try f_opt.clone(scratch);
        errdefer copy.deinit(scratch);
        if (try opt.stackColoringFunc(scratch, &copy, build_opts.module, &.{}, scratch)) {
            try ref_sites.restoreOrder(scratch, seq, &copy);
            if (trace) |t| try t.record(&copy, "stack_coloring");
            colored = copy;
        } else {
            copy.deinit(scratch);
        }
    }
    const f_ready = if (colored) |*c_fn| c_fn else f_opt;
    var loops = if (mode == .native) try opt.lowerLoops(scratch, f_ready) else null;
    defer if (loops) |*f| f.deinit(scratch);
    if (loops != null and ref_sites.has_refs) {
        var tagged = try ref_sites.tag(scratch, f_ready);
        defer tagged.deinit(scratch);
        loops.?.deinit(scratch);
        loops = null;
        loops = (try opt.lowerLoops(scratch, &tagged)).?;
        try ref_sites.extract(scratch, &loops.?);
    }
    if (mode == .native) {
        const pre_sel = if (loops) |*f| f else f_ready;
        const pre_sel_seq = try ref_sites.snapshot(scratch, pre_sel);
        try selection.testBits(scratch, f_ready, &loops);
        if (cpu.sha3) try selection.maskedXor(scratch, f_ready, &loops);
        if (loops) |*l| try ref_sites.restoreOrder(scratch, pre_sel_seq, l);
    }
    const looped = if (loops) |*f| f else f_ready;
    var homes = try vector_homes.lower(scratch, looped);
    defer if (homes) |*h| h.deinit(scratch);
    if (homes) |*h| {
        if (mode == .native and opt.passes.runs(.late_constants)) {
            if (try vector_homes.constants(scratch, scratch, h, callee_clobbers orelse &.{})) |moved| {
                h.deinit(scratch);
                h.* = moved;
            }
        }
    }
    if (homes) |*h| {
        if (mode == .native and opt.passes.runs(.vector_splits)) {
            if (try vector_homes.split(scratch, scratch, h, callee_clobbers orelse &.{})) |parted| {
                h.deinit(scratch);
                h.* = parted;
            }
        }
        const seq = try ref_sites.snapshot(scratch, looped);
        try ref_sites.restoreOrder(scratch, seq, h);
    }
    const original = if (homes) |*h| h else looped;
    // Scalar locations cannot preserve vector lanes across spills or calls.
    if (original.ret_type.isVector()) return error.UnsupportedOp;
    for (original.param_types[0..original.param_count]) |ty| if (ty.isVector()) return error.UnsupportedOp;
    if (original.convention != .system) return error.UnsupportedOp;
    for (original.insts.items(.ty)) |ty| if (ty.isVector() or ty.convention() != .system) return error.UnsupportedOp;
    var lowered: ?Function = null;
    defer if (lowered) |*f| f.deinit(scratch);
    const pre_arith_seq = try ref_sites.snapshot(scratch, original);
    if (mode == .native) try @import("../rotations.zig").lower(scratch, original, &lowered);
    if (mode == .native) try @import("../low_parts.zig").lower(scratch, original, &lowered);
    if (mode == .native) try @import("../carries.zig").lower(scratch, original, &lowered);
    if (lowered) |*l| try ref_sites.restoreOrder(scratch, pre_arith_seq, l);
    if (mode == .native) {
        const pre_join = if (lowered) |*f| f else original;
        var joined: ?Function = null;
        try opt.joined_branches.lower(scratch, pre_join, &joined, .conditional_compare);
        if (joined != null) {
            if (ref_sites.has_refs) {
                var tagged = try ref_sites.tag(scratch, pre_join);
                defer tagged.deinit(scratch);
                joined.?.deinit(scratch);
                joined = null;
                try opt.joined_branches.lower(scratch, &tagged, &joined, .conditional_compare);
                try ref_sites.extract(scratch, &joined.?);
            }
            if (lowered) |*old| old.deinit(scratch);
            lowered = joined;
        }
    }
    const pre_sel2_seq = try ref_sites.snapshot(scratch, if (lowered) |*f| f else original);
    if (mode == .native) try selection.gatherLoads(scratch, original, &lowered);
    var scalars: []emit.Scalar = if (mode == .native)
        try arithmetic.scalarize(scratch, original, &lowered, cpu.cssc)
    else
        &.{};
    if (lowered) |*l| try ref_sites.restoreOrder(scratch, pre_sel2_seq, l);
    const whole = if (lowered) |*f| f else original;
    if (whole.insts.len == 0 or whole.blocks.items.len == 0) return 0;
    const split = try regalloc.Splits.run(scratch, whole, mode, callee_clobbers);
    const func = split.plan.func;
    if (split.map.len != 0) try ref_sites.remapByMap(scratch, whole, func.insts.len, split.map);
    if (scalars.len != 0 and split.map.len != 0) {
        const moved = try scratch.alloc(emit.Scalar, split.plan.func.insts.len);
        @memset(moved, .ordinary);
        for (scalars, split.map) |kind, to| moved[to] = kind;
        scalars = moved;
    }
    if (trace) |t| if (t.enabled and func != source) try t.lower(func);
    const cold: []const bool = if (mode == .native) try @import("branch.zig").coldBlocks(scratch, func, cpu) else &.{};
    var machine: mir.MFunc = if (mode == .native) try mir.MFunc.init(scratch, func.blocks.items) else .{};
    defer machine.deinit(scratch);
    if (mode == .native) selection.prepare(&machine, func);
    var allocation = try regalloc.settle(scratch, split.plan, mode);
    try opt.BitCount.prune(scratch, func, scalars, allocation.use_count);
    const vectors: vector_homes.Given = if (mode == .native)
        try vector_homes.registers(scratch, func, allocation.use_count, split.plan.often)
    else
        .{};
    // Leave room for all four pairs, including the signed offset of the last store.
    const saved_bytes = 8 * @sizeOf(f64);
    const last_pair = allocation.outgoing_bytes + allocation.vectorsAt() + saved_bytes - 2 * @sizeOf(f64);
    const extra = if (mode == .native and last_pair <= @sizeOf(f64) * @as(u32, std.math.maxInt(i7)) and
        allocation.frame_size <= std.math.maxInt(u24) - saved_bytes)
        @import("../regalloc.zig").savedInputs(&machine, func, allocation.use_count, split.plan.depth, &vectors)
    else
        0;
    if (vectors.registers.len != 0 or extra != 0) try allocation.leaveOut(func, vectors.registers, extra);
    try frame.prologue(allocator, scratch, code, func, mode, &allocation);
    unwind.frame = frame.unwinding(mode, &allocation);

    const block_word_off = try scratch.alloc(u32, func.blocks.items.len);
    @memset(block_word_off, 0);
    var emitter = Emitter{
        .allocator = allocator,
        .scratch = scratch,
        .patch_allocator = patch_allocator,
        .func = func,
        .ref_sites = ref_sites,
        .mode = mode,
        .syscall_target = syscall_target,
        .cpu = cpu,
        .callee_clobbers = callee_clobbers,
        .allocation = allocation,
        .machine = &machine,
        .scalars = scalars,
        .vectors = vectors,
        .cold = cold,
        .dom = if (mode.isSfi()) try ssa.computeDominators(scratch, func) else null,
        .code = code,
        .calls = .{
            .allocator = allocator,
            .code = code,
            .func = func,
            .ref_sites = ref_sites,
            .mode = mode,
            .locs = allocation.locs,
            .landings = &unwind.landings,
            .landing_allocator = patch_allocator,
        },
        .call_patches = call_patches,
        .fn_addr_patches = fn_addr_patches,
        .rodata_patches = rodata_patches,
        .global_patches = global_patches,
        .extern_patches = extern_patches,
        .landings = &unwind.landings,
    };
    for (func.blocks.items, 0..) |blk, b_idx| {
        block_word_off[b_idx] = @intCast(code.items.len);
        try emitter.emitBlock(@intCast(b_idx), blk);
    }
    try emitter.finalize(block_word_off, trace);
    unwind.literals = emitter.literals;
    return allocation.frame_size;
}

// A single-entry latch with no effects except base[i] = byte and i += 1.
// The unsigned header test proves i < end. Keep the original backedge
// (including its phi move), returning to the header with i == end.
fn emitByteFill(
    a: Allocator,
    code: *ArrayListUnmanaged(u32),
    f: *const Function,
    alloc: regalloc.Allocation,
    body: u32,
    i: u32,
) !bool {
    const s = &f.insts;
    const addr = s.get(i);
    const step = s.get(i + 1);
    const store = s.get(i + 2);
    const back = s.get(i + 3);
    if (addr.op != .gep or
        addr.aux != 1 or
        step.op != .add or
        step.lhs != addr.rhs or
        store.op != .store8 or
        store.lhs != i or
        store.aux != 0 or
        back.op != .jump)
    {
        return false;
    }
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
    if (test_inst.op != .cmp_ult or
        test_inst.lhs != idx or
        test_inst.rhs == idx or
        branch.op != .branch or
        branch.lhs != idx + 1 or
        branch.rhs != body or
        branch.aux == body)
    {
        return false;
    }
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
