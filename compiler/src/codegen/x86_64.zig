/// Vectors of 16 bytes are values here: `v128`, `load128` and `store128`.
pub const VECTOR_VALUES = true;
pub const enc = @import("x86_64/enc.zig");
pub const Reg = enc.Reg;
pub const Cond = enc.Cond;
const sfi = @import("x86_64/sfi.zig");
pub const IXTV1_MAGIC = sfi.IXTV1_MAGIC;
pub const IXTV1_VERSION = sfi.IXTV1_VERSION;
pub const ISA_X86_64 = sfi.ISA_X86_64;
pub const FLAGS_STRICT_SFI = sfi.FLAGS_STRICT_SFI;
pub const Ixtv1Summary = sfi.Ixtv1Summary;
pub const emitIxtv1Packet = sfi.emitIxtv1Packet;
pub const verifyIxtv1Packet = sfi.verifyIxtv1Packet;
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const regalloc_check = @import("regalloc_check.zig");
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const math = std.math;
const mem = std.mem;
const testing = std.testing;
const assert = std.debug.assert;
const heap = std.heap;
const lang = std.lang;
const fmt = std.fmt;
const native_store = @import("native_store.zig");

/// The system the code is for: what C means there, and how its stack grows. A function or a call can
/// name another convention.
pub const CodegenMode = enum {
    native,
    native_windows,
    sfi_x86_64_v1_strict,

    pub inline fn isSfi(self: CodegenMode) bool {
        return self == .sfi_x86_64_v1_strict;
    }
};
pub const CodegenError = error{
    TailCallLost,
    WorkerPoolUnavailable,
    SyscallForbiddenInSfi,
    UnconfinedMemForbiddenInSfi,
    DirectCallForbiddenInSfi,
    BranchOutOfRange,
    RipOutOfRange,
    FrameTooLarge,
    TooManyCallArgs,
    UnsupportedOp,
    WrongAllocation,
    NoUnwindTables,
    AdrOutOfRange,
    InvalidRewrite,
    OutOfMemory,
};

const image = @import("x86_64/module.zig");
pub const CompiledModule = image.CompiledModule;
pub const GlobalPatch = common.GlobalPatch;
pub const ExternPatch = common.ExternPatch;

const StoreImm = union(enum) { b8: u8, b16: u16, b32: u32, b64: i32 };

fn storeImmValue(c: *const Lower, op: ssa.Op, val_id: u32) ?StoreImm {
    if (c.strict or c.f.insts.items(.op)[val_id] != .const_u64) return null;
    const val = c.f.constValueAt(val_id);
    return switch (op) {
        .store8 => .{ .b8 = @truncate(val) },
        .store16 => .{ .b16 = @truncate(val) },
        .store32 => .{ .b32 = @truncate(val) },
        .store64 => if (math.cast(i32, @as(i64, @bitCast(val)))) |v| .{ .b64 = v } else null,
        else => null,
    };
}

fn tryStoreImmBase(c: *Lower, op: ssa.Op, val_id: u32, base: Reg, disp: i32) CodegenError!bool {
    const imm_val = storeImmValue(c, op, val_id) orelse return false;
    switch (imm_val) {
        .b8 => |v| try enc.storeImmBase8(c.b, c.a, base, disp, v),
        .b16 => |v| try enc.storeImmBase16(c.b, c.a, base, disp, v),
        .b32 => |v| try enc.storeImmBase32(c.b, c.a, base, disp, v),
        .b64 => |v| try enc.storeImmBase64(c.b, c.a, base, disp, v),
    }
    return true;
}

fn tryStoreImmIndexed(
    c: *Lower,
    op: ssa.Op,
    val_id: u32,
    base: Reg,
    index: Reg,
    scale: enc.Scale,
    disp: i32,
) CodegenError!bool {
    const imm_val = storeImmValue(c, op, val_id) orelse return false;
    switch (imm_val) {
        .b8 => |v| try enc.storeImmIndexed8(c.b, c.a, base, index, scale, disp, v),
        .b16 => |v| try enc.storeImmIndexed16(c.b, c.a, base, index, scale, disp, v),
        .b32 => |v| try enc.storeImmIndexed32(c.b, c.a, base, index, scale, disp, v),
        .b64 => |v| try enc.storeImmIndexed64(c.b, c.a, base, index, scale, disp, v),
    }
    return true;
}

fn memoryOp(c: *Lower, i: usize, x: ssa.Inst) CodegenError!Reg {
    const b = c.b;
    const a = c.a;
    switch (x.op) {
        .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => {
            // The index is always a scratch copy. Zero-extension must never
            // truncate an SSA value still live across the access.
            try c.read(x.lhs, .rax);
            if (x.op == .sfi_load64) {
                try enc.sfiLoad64(b, a, .rax, .rax);
                return .rax;
            }
            if (x.op == .sfi_load8) {
                try enc.sfiLoad8(b, a, .r10, .rax);
                try enc.movReg64(b, a, .rax, .r10);
                return .rax;
            }
            try c.read(x.rhs, .r10);
            if (x.op == .sfi_store8) {
                try enc.sfiStore8(b, a, .rax, .r10);
            } else {
                try enc.sfiStore64(b, a, .rax, .r10);
            }
            return .rax;
        },
        else => {},
    }
    const store = x.op == .store8 or x.op == .store16 or x.op == .store32 or x.op == .store64;
    const width: u32 = x.op.accessWidth();
    const off = if (store) x.aux else x.rhs;
    var base: Reg = .r10;
    var disp: i32 = 0;
    if (c.strict) {
        if (c.loc[x.lhs].tag != .stack_obj) return error.UnconfinedMemForbiddenInSfi;
        const obj: i32 = @intCast(c.loc[x.lhs].val);
        if (width != 1 and width != 4 and width != 8) return error.UnsupportedOp;
        const size = c.f.insts.get(x.lhs).lhs;
        if (off > size or width > size - off) return error.UnconfinedMemForbiddenInSfi;
        base = .rsp;
        disp = obj + @as(i32, @intCast(off));
    } else if (off <= math.maxInt(i32) and isGpReg(c.loc[x.lhs])) {
        base = reg(c.loc[x.lhs]);
        disp = @intCast(off);
    } else if (off <= math.maxInt(i32) and width != 0 and width <= 8) {
        if (c.stackSlotAddr(x.lhs, @intCast(off), width, true)) |sa| {
            base = sa.base;
            disp = sa.disp;
        } else {
            try c.read(x.lhs, base);
            disp = @intCast(off);
        }
    } else {
        try c.read(x.lhs, base);
        // x86 sign-extends disp32, while SSA offsets are unsigned.
        if (off > math.maxInt(i32)) {
            try enc.movImm32(b, a, .r11, off);
            try enc.addReg64(b, a, base, .r11);
        } else disp = @intCast(off);
    }
    if (store and try tryStoreImmBase(c, x.op, x.rhs, base, disp)) return .rax;
    if (store and !c.strict and (x.op == .store32 or (x.op == .store64 and c.f.insts.items(.ty)[x.rhs] != .f32))) {
        if (floats.xmmHome(c.loc[x.rhs])) |src| {
            try floats.storeXmmMem(c, src, base, disp, x.op == .store32);
            return .rax;
        }
    }
    // Narrow `.u16` results of wider loads stay in rax so the trailing `scalar.narrow` runs.
    const direct_load = !c.strict and isGpReg(c.loc[i]) and (x.ty != .u16 or x.op == .load8 or x.op == .load16);
    const target: Reg = if (store)
        (if (!c.strict and isGpReg(c.loc[x.rhs])) reg(c.loc[x.rhs]) else blk: {
            try c.read(x.rhs, .rax);
            break :blk .rax;
        })
    else if (direct_load)
        reg(c.loc[i])
    else
        .rax;
    switch (x.op) {
        .load8 => {
            if (!c.strict) {
                try enc.loadBase8Z(b, a, target, base, disp);
            } else {
                try enc.xorReg32(b, a, target, target);
                try enc.loadBase8(b, a, target, base, disp);
            }
        },
        .load16 => try enc.loadBase16(b, a, target, base, disp),
        .load32 => try enc.loadBase32(b, a, target, base, disp),
        .load64 => try enc.loadBase64(b, a, target, base, disp),
        .store8 => try enc.storeBase8(b, a, target, base, disp),
        .store16 => try enc.storeBase16(b, a, target, base, disp),
        .store32 => try enc.storeBase32(b, a, target, base, disp),
        .store64 => try enc.storeBase64(b, a, target, base, disp),
        else => return error.UnsupportedOp,
    }
    return target;
}

fn resolveLoadAddr(c: *Lower, x: ssa.Inst) CodegenError!struct { base: Reg, disp: i32 } {
    assert(!c.strict);
    const width: u32 = x.op.accessWidth();
    const off = x.rhs;
    if (off <= math.maxInt(i32) and isGpReg(c.loc[x.lhs])) {
        return .{ .base = reg(c.loc[x.lhs]), .disp = @intCast(off) };
    }
    if (off <= math.maxInt(i32) and width != 0 and width <= 8) {
        if (c.stackSlotAddr(x.lhs, @intCast(off), width, true)) |sa| return .{ .base = sa.base, .disp = sa.disp };
    }
    const base: Reg = .r10;
    try c.read(x.lhs, base);
    if (off > math.maxInt(i32)) {
        try enc.movImm32(c.b, c.a, .r11, off);
        try enc.addReg64(c.b, c.a, base, .r11);
        return .{ .base = base, .disp = 0 };
    }
    return .{ .base = base, .disp = @intCast(off) };
}

fn loadFloatMem(c: *Lower, x: ssa.Inst, dst: u4, single: bool) CodegenError!void {
    const addr = try resolveLoadAddr(c, x);
    try floats.loadXmmMem(c, dst, addr.base, addr.disp, single);
}

fn locEq(a: Loc, b: Loc) bool {
    return a.tag != .none and a.tag == b.tag and a.val == b.val;
}

/// Folds a single-use `load64`/`load32` + `reinterpret` directly into an adjacent scalar FP op
/// (`(v)add/(v)mul/(v)sub/(v)div` with memory operand). Returns true when folded (caller skips `R` and `F`).
fn tryFoldMemFp(
    c: *Lower,
    machine: *const Selected,
    inst_end: u32,
    inst_index: usize,
    ssa_inst: ssa.Inst,
    selected: mir.Inst,
    want_ty: ssa.IrType,
    held: *mir.VReg,
) CodegenError!bool {
    const r_idx = inst_index + 1;
    const f_idx = inst_index + 2;
    if (held.* != .zero or f_idx >= inst_end) return false;
    if (c.use_count[r_idx] != 1) return false;
    if (c.counts.len != 0 and c.counts[f_idx] != .ordinary) return false;
    const f_row = machine.m.get(@intCast(f_idx));
    const single = want_ty == .f32;
    if (f_row.op != .fp or (f_row.fp.bank == .s) != single) return false;
    const opcode: u8 = switch (f_row.fp.op) {
        .add => 0x58,
        .sub => 0x5c,
        .mul => 0x59,
        .div => 0x5e,
        .neg, .sqrt => return false,
    };
    const is_rhs = f_row.rhs.id() == r_idx;
    const is_lhs = f_row.lhs.id() == r_idx;
    if (is_rhs == is_lhs) return false;
    if (!is_rhs and (f_row.fp.op == .sub or f_row.fp.op == .div)) return false;
    const other_id = if (is_rhs) f_row.lhs.id() else f_row.rhs.id();
    // Only need home-disjointness when `other_id` adds no non-constant dependency beyond `L`'s address.
    const distinct_other = c.f.insts.items(.op)[other_id] != .const_u64 and
        other_id != ssa_inst.lhs and
        (selected.op != .ldr_index or
            (other_id != selected.lhs.id() and (selected.rhs == .zero or other_id != selected.rhs.id())));
    if (!distinct_other) {
        var end_fp = f_idx;
        while (machine.m.get(@intCast(end_fp)).fp.forward) {
            end_fp += 1;
            assert(end_fp < inst_end);
        }
        if (locEq(c.loc[inst_index], c.loc[end_fp]) or locEq(c.loc[r_idx], c.loc[end_fp])) return false;
    }
    const dst = c.loc[f_idx];
    const target: u4 = if (f_row.fp.forward) 0 else floats.xmmHome(dst) orelse 0;
    const left: u4 = if (c.cpu.avx)
        try c.loadXmm(other_id, 0, single)
    else blk: {
        const l = try c.loadXmm(other_id, target, single);
        if (l != target) try floats.movaps(c, target, l);
        break :blk target;
    };
    if (selected.op == .ldr_index) {
        const disp = machine.memDisp(inst_index, ssa_inst.rhs);
        const resolved = try resolveIndexedBase(
            c,
            selected.lhs.id(),
            disp,
            selected.rhs != .zero,
            ssa_inst.op.accessWidth(),
        );
        if (selected.rhs == .zero) {
            try floats.fpOpMem(c, single, opcode, target, left, resolved.base, resolved.disp);
        } else {
            const index = try c.regOr(selected.rhs.id(), .r11);
            const scale: enc.Scale = @fromBackingInt(@intCast(selected.shift.amount));
            try floats.fpOpIndexed(c, single, opcode, target, left, resolved.base, index, scale, resolved.disp);
        }
    } else {
        const addr = try resolveLoadAddr(c, ssa_inst);
        try floats.fpOpMem(c, single, opcode, target, left, addr.base, addr.disp);
    }
    if (!f_row.fp.forward and floats.xmmHome(dst) == null) {
        try floats.storeXmmResult(c, dst, 0, single);
    }
    held.* = if (f_row.fp.forward) mir.VReg.of(@intCast(f_idx)) else .zero;
    return true;
}

/// Resolves an indexed-memory base operand, folding a local `.stack_obj` or rematerialized
/// `add(stack_alloc, imm)` directly into `[rsp/rbp + disp]` with checked `i32` displacement
/// (and object-bounds checking when no SIB index is present).
fn resolveIndexedBase(
    c: *Lower,
    base_id: u32,
    disp: i32,
    has_index: bool,
    width: u32,
) CodegenError!struct { base: Reg, disp: i32 } {
    if (has_index or width != 0) {
        if (c.stackSlotAddr(base_id, disp, if (has_index) 0 else width, !has_index)) |sa| {
            return .{ .base = sa.base, .disp = sa.disp };
        }
    }
    return .{ .base = try c.regOr(base_id, .r10), .disp = disp };
}

fn emitMemAluBase(c: *Lower, op: mir.Op, is_load32: bool, target: Reg, base: Reg, disp: i32) CodegenError!void {
    if (is_load32) {
        switch (op) {
            inline .add, .sub, .and_, .orr, .eor => |k| try @field(enc, aluPrefix(k) ++ "Base32")(
                c.b,
                c.a,
                target,
                base,
                disp,
            ),
            else => unreachable,
        }
        return;
    }
    switch (op) {
        inline .add, .sub, .and_, .orr, .eor => |k| try @field(enc, aluPrefix(k) ++ "Base64")(
            c.b,
            c.a,
            target,
            base,
            disp,
        ),
        else => unreachable,
    }
}

fn emitMemAluIndexed(
    c: *Lower,
    op: mir.Op,
    is_load32: bool,
    target: Reg,
    base: Reg,
    index: Reg,
    scale: enc.Scale,
    disp: i32,
) CodegenError!void {
    if (is_load32) {
        switch (op) {
            inline .add, .sub, .and_, .orr, .eor => |k| try @field(enc, aluPrefix(k) ++ "Indexed32")(
                c.b,
                c.a,
                target,
                base,
                index,
                scale,
                disp,
            ),
            else => unreachable,
        }
        return;
    }
    switch (op) {
        inline .add, .sub, .and_, .orr, .eor => |k| try @field(enc, aluPrefix(k) ++ "Indexed64")(
            c.b,
            c.a,
            target,
            base,
            index,
            scale,
            disp,
        ),
        else => unreachable,
    }
}

/// Folds a single-use `load64` or `load32` directly into an adjacent integer ALU op (`add`/`sub`/`and`/`or`/`xor`).
/// For `load32`, emits 32-bit `op r32, DWORD PTR [mem]` (which zero-extends bits 32..63) only when the upper
/// 32 bits are provably zero or unobserved (`and`, `or`/`xor` with `inLow32Phi` other operand, `narrow32` mask,
/// or `!needs_hi32`).
fn tryFoldMemAlu(
    c: *Lower,
    machine: *const Selected,
    inst_end: u32,
    inst_index: usize,
    ssa_inst: ssa.Inst,
    selected: mir.Inst,
    held: mir.VReg,
    skip: *u8,
) CodegenError!bool {
    const next_idx = inst_index + 1;
    const is_load32 = ssa_inst.op == .load32;
    if (held != .zero or (ssa_inst.op != .load64 and !is_load32) or ssa_inst.ty == .u16 or next_idx >= inst_end) {
        return false;
    }
    if (c.counts.len != 0 and c.counts[next_idx] != .ordinary) return false;

    // A `load32` feeding `alu` + `& 0xffff_ffff` (folded into `next_idx + 1` by `tryFoldNarrow32`)
    // lowers to a single 32-bit memory-operand ALU op covering both SSA instructions.
    var u_idx = next_idx;
    var has_mask32 = false;
    if (is_load32 and machine.m.op(@intCast(next_idx)) == .folded) {
        const mask_idx = next_idx + 1;
        if (mask_idx >= inst_end) return false;
        if (c.counts.len != 0 and c.counts[mask_idx] != .ordinary) return false;
        if (c.use_count[next_idx] != 1 or c.single_user[next_idx] != mask_idx) return false;
        if (machine.narrow32At(mask_idx) != @as(u32, @intCast(next_idx))) return false;
        if (regalloc.Save.atInst(c.call_saves, @intCast(next_idx)).len != 0 or
            regalloc.Save.atInst(c.call_saves, @intCast(mask_idx)).len != 0)
        {
            return false;
        }
        u_idx = mask_idx;
        has_mask32 = true;
    } else if (regalloc.Save.atInst(c.call_saves, @intCast(u_idx)).len != 0) {
        return false;
    }

    const u_inst = c.f.insts.get(u_idx);
    if (u_inst.ty == .u16) return false;
    const u_row = machine.m.get(@intCast(u_idx));
    if (u_row.shift.amount != 0 or
        machine.dispAt(u_idx) != null or
        (!has_mask32 and machine.narrow32At(u_idx) != null) or
        machine.bmiAt(u_idx) != .none or
        machine.threeWayAt(u_idx).kind != .none or
        machine.flagCarryAt(u_idx).op != .none)
    {
        return false;
    }
    switch (u_row.op) {
        .add, .sub, .and_, .orr, .eor => {},
        else => return false,
    }
    const is_rhs = u_row.rhs.id() == inst_index;
    const is_lhs = u_row.lhs.id() == inst_index;
    if (is_rhs == is_lhs) return false;
    if (!is_rhs and u_row.op == .sub) return false;
    const other_id = if (is_rhs) u_row.lhs.id() else u_row.rhs.id();
    // Skip when the other operand is a constant (which folds directly as an immediate).
    if (c.f.insts.items(.op)[other_id] == .const_u64) return false;
    if (is_load32 and !has_mask32) {
        const sound32 = switch (u_row.op) {
            .and_ => true,
            .orr, .eor => inLow32Phi(c.f, other_id) or machine.low32Only(c.f, u_idx),
            .add, .sub => machine.low32Only(c.f, u_idx),
            else => unreachable,
        };
        if (!sound32) return false;
    }
    const same_dep = other_id == ssa_inst.lhs or
        (selected.op == .ldr_index and
            (other_id == selected.lhs.id() or (selected.rhs != .zero and other_id == selected.rhs.id())));
    if (!has_mask32 and same_dep and locEq(c.loc[inst_index], c.loc[u_idx])) return false;

    const base_gp: ?Reg = if (selected.op == .ldr_index)
        (if (isGpReg(c.loc[selected.lhs.id()])) reg(c.loc[selected.lhs.id()]) else null)
    else if (isGpReg(c.loc[ssa_inst.lhs]))
        reg(c.loc[ssa_inst.lhs])
    else
        null;
    const index_gp: ?Reg = if (selected.op == .ldr_index and
        selected.rhs != .zero and
        isGpReg(c.loc[selected.rhs.id()]))
        reg(c.loc[selected.rhs.id()])
    else
        null;

    const dst = c.loc[u_idx];
    const target: Reg = if (isGpReg(dst)) blk: {
        const dr = reg(dst);
        const already_in_dst = isGpReg(c.loc[other_id]) and reg(c.loc[other_id]) == dr;
        break :blk if (already_in_dst or (dr != base_gp and dr != index_gp)) dr else .rax;
    } else .rax;

    try c.read(other_id, target);
    if (selected.op == .ldr_index) {
        const disp = machine.memDisp(inst_index, ssa_inst.rhs);
        const resolved = try resolveIndexedBase(
            c,
            selected.lhs.id(),
            disp,
            selected.rhs != .zero,
            ssa_inst.op.accessWidth(),
        );
        if (selected.rhs == .zero) {
            try emitMemAluBase(c, u_row.op, is_load32, target, resolved.base, resolved.disp);
        } else {
            const index = try c.regOr(selected.rhs.id(), .r11);
            const scale: enc.Scale = @fromBackingInt(@intCast(selected.shift.amount));
            try emitMemAluIndexed(c, u_row.op, is_load32, target, resolved.base, index, scale, resolved.disp);
        }
    } else {
        const addr = try resolveLoadAddr(c, ssa_inst);
        try emitMemAluBase(c, u_row.op, is_load32, target, addr.base, addr.disp);
    }
    try c.emitMove(dst, register(target));
    skip.* = if (has_mask32) 2 else 1;
    return true;
}

const MemCmpPlan = struct {
    cc: Cond,
    is_rhs: bool,
    other_id: u32,
    mode: enum { branch, select, value, carry },
};

fn matchMemCmp(
    c: *const Lower,
    machine: *const Selected,
    inst_end: u32,
    inst_index: usize,
    ssa_inst: ssa.Inst,
    selected: mir.Inst,
    held: mir.VReg,
) ?MemCmpPlan {
    const u_idx = inst_index + 1;
    if (held != .zero or ssa_inst.op != .load64 or ssa_inst.ty == .u16 or u_idx >= inst_end) return null;
    if (c.counts.len != 0 and c.counts[u_idx] != .ordinary) return null;
    const u_inst = c.f.insts.get(u_idx);
    const cc = condition(u_inst.op) orelse return null;
    if (u_inst.ty == .u16 or c.f.insts.items(.ty)[u_inst.lhs] == .u16) return null;
    if (machine.testAndAt(u_idx) != null) return null;
    const is_rhs = u_inst.rhs == inst_index;
    const is_lhs = u_inst.lhs == inst_index;
    if (is_rhs == is_lhs) return null;
    const other_id = if (is_rhs) u_inst.lhs else u_inst.rhs;
    if (c.f.insts.items(.op)[other_id] == .const_u64) return null;

    const u_op = machine.m.op(@intCast(u_idx));
    const mode: @FieldType(MemCmpPlan, "mode") = if (u_op == .folded) blk: {
        const sel_idx = u_idx + 1;
        if (sel_idx >= inst_end) return null;
        if (c.counts.len != 0 and c.counts[sel_idx] != .ordinary) return null;
        if (machine.m.op(@intCast(sel_idx)) != .cmp_select or
            machine.m.get(@intCast(sel_idx)).lhs.id() != u_idx)
        {
            return null;
        }
        break :blk .select;
    } else if (u_op == .cmp_flags and
        machine.flagCarryAt(u_idx).cmp_kind == .cmp_ab and
        c.use_count[u_idx] == 1 and
        u_idx + 1 < inst_end and
        c.single_user[u_idx] == u_idx + 1 and
        (c.counts.len == 0 or c.counts[u_idx + 1] == .ordinary) and
        machine.flagCarryAt(u_idx + 1).op != .none and
        regalloc.Save.atInst(c.call_saves, @intCast(u_idx + 1)).len == 0)
        .carry
    else if (u_op == .expand and
        c.use_count[u_idx] == 1 and
        u_idx + 1 < inst_end and
        c.f.insts.items(.op)[u_idx + 1] == .branch and
        c.f.insts.items(.lhs)[u_idx + 1] == u_idx)
        .branch
    else if (u_op == .expand and machine.flagSelectUses(u_idx) == 0)
        .value
    else
        return null;

    const same_dep = other_id == ssa_inst.lhs or
        (selected.op == .ldr_index and
            (other_id == selected.lhs.id() or (selected.rhs != .zero and other_id == selected.rhs.id())));
    if (mode == .value and same_dep and locEq(c.loc[inst_index], c.loc[u_idx])) return null;
    if (mode == .select or mode == .carry) {
        const user_idx = u_idx + 1;
        const user_inst = c.f.insts.get(user_idx);
        const extra_deps: [2]u32 = if (mode == .select)
            .{ user_inst.rhs, user_inst.aux }
        else blk: {
            const acc = machine.m.get(@intCast(user_idx)).lhs.id();
            break :blk .{ acc, acc };
        };
        const user_adds_dep = blk: {
            for (extra_deps) |v| {
                if (c.f.insts.items(.op)[v] != .const_u64 and
                    v != other_id and
                    v != ssa_inst.lhs and
                    (selected.op != .ldr_index or
                        (v != selected.lhs.id() and (selected.rhs == .zero or v != selected.rhs.id()))))
                {
                    break :blk true;
                }
            }
            break :blk false;
        };
        if (same_dep and !user_adds_dep and locEq(c.loc[inst_index], c.loc[user_idx])) return null;
        if (!user_adds_dep and locEq(c.loc[u_idx], c.loc[user_idx])) return null;
    }
    return .{ .cc = cc, .is_rhs = is_rhs, .other_id = other_id, .mode = mode };
}

fn emitMemCmpOperand(
    c: *Lower,
    machine: *const Selected,
    inst_index: usize,
    ssa_inst: ssa.Inst,
    selected: mir.Inst,
    other_id: u32,
    is_rhs: bool,
) CodegenError!void {
    const other_reg = try c.regOr(other_id, .rax);
    if (selected.op == .ldr_index) {
        const disp = machine.memDisp(inst_index, ssa_inst.rhs);
        const resolved = try resolveIndexedBase(
            c,
            selected.lhs.id(),
            disp,
            selected.rhs != .zero,
            ssa_inst.op.accessWidth(),
        );
        if (selected.rhs == .zero) {
            if (is_rhs) {
                try enc.cmpBase64(c.b, c.a, other_reg, resolved.base, resolved.disp);
            } else {
                try enc.cmpMemBase64(c.b, c.a, resolved.base, resolved.disp, other_reg);
            }
            return;
        }
        const index = try c.regOr(selected.rhs.id(), .r11);
        const scale: enc.Scale = @fromBackingInt(@intCast(selected.shift.amount));
        if (is_rhs) {
            try enc.cmpIndexed64(c.b, c.a, other_reg, resolved.base, index, scale, resolved.disp);
        } else {
            try enc.cmpMemIndexed64(c.b, c.a, resolved.base, index, scale, resolved.disp, other_reg);
        }
        return;
    }
    const addr = try resolveLoadAddr(c, ssa_inst);
    if (is_rhs) {
        try enc.cmpBase64(c.b, c.a, other_reg, addr.base, addr.disp);
    } else {
        try enc.cmpMemBase64(c.b, c.a, addr.base, addr.disp, other_reg);
    }
}

const FlagCond = struct {
    cc: Cond,
    uses: u8 = 1,
};

/// Folds a single-use `load64` directly into an adjacent integer comparison (`cmp reg, [mem]` or `cmp [mem], reg`),
/// including fused `cmp + branch`, fused `cmp + select`, and standalone boolean `cmp`.
fn tryFoldMemCmp(
    c: *Lower,
    machine: *const Selected,
    inst_end: u32,
    inst_index: usize,
    ssa_inst: ssa.Inst,
    selected: mir.Inst,
    held: mir.VReg,
    fused: *?Cond,
    skip: *u8,
) CodegenError!bool {
    const plan = matchMemCmp(c, machine, inst_end, inst_index, ssa_inst, selected, held) orelse return false;
    try emitMemCmpOperand(c, machine, inst_index, ssa_inst, selected, plan.other_id, plan.is_rhs);
    const u_idx = inst_index + 1;
    switch (plan.mode) {
        .branch => {
            fused.* = plan.cc;
            skip.* = 1;
        },
        .select => {
            const sel_idx = u_idx + 1;
            const sel_inst = c.f.insts.get(sel_idx);
            const result = try emitCmov(c, plan.cc, c.loc[sel_idx], sel_inst.ty, sel_inst.rhs, sel_inst.aux);
            if (sel_inst.ty == .u16 and result == .rax) try scalar.narrow(c);
            try c.emitMoveKind(c.loc[sel_idx], register(result), sel_inst.ty == .f32);
            skip.* = 2;
        },
        .value => {
            const u_inst = c.f.insts.get(u_idx);
            const dst = c.loc[u_idx];
            const target: Reg = if (isGpReg(dst) and u_inst.ty != .u16) reg(dst) else .rax;
            try enc.movImm32(c.b, c.a, target, 0);
            try enc.setccReg(c.b, c.a, plan.cc, target);
            if (u_inst.ty == .u16 and target == .rax) try scalar.narrow(c);
            try c.emitMoveKind(dst, register(target), u_inst.ty == .f32);
            skip.* = 1;
        },
        .carry => {
            const add_idx = u_idx + 1;
            const acc = machine.m.get(@intCast(add_idx)).lhs.id();
            try emitFlagCarry(c, add_idx, acc, machine.flagCarryAt(add_idx).op);
            skip.* = 2;
        },
    }
    return true;
}

const scalar = @import("x86_64/scalar.zig");
const alive_ = @import("alive.zig");
const mir = @import("mfunc.zig");
const selection = @import("selection.zig");

fn isNativeMem(op: ssa.Op) bool {
    return switch (op) {
        .load8, .load16, .load32, .load64, .store8, .store16, .store32, .store64 => true,
        else => false,
    };
}

fn survive(c: *const Lower, m: *const mir.MFunc, values: [2]u32, i: u32, u: u32) bool {
    const inst_ops = c.f.insts.items(.op);
    const alive = c.alive.?;
    for (values, 0..) |v, vi| {
        if (vi == 1 and v == values[0]) continue;
        const loc = c.loc[v];
        if (loc.tag == .remat or loc.tag == .stack_obj or alive_.holds(alive.of(v), alive_.reads(u))) continue;
        if (loc.tag != .reg and loc.tag != .spill) return false;
        for (i + 1..u) |g| {
            for (regalloc.Save.atInst(c.call_saves, @intCast(g))) |save| {
                if (save.store and save.place.tag == loc.tag and save.place.val == loc.val) return false;
                if (save.load and loc.tag == .reg and loc.val == save.register) return false;
            }
            const gap_op = m.op(@intCast(g));
            if (gap_op == .folded) continue;
            if (gap_op == .adds_adc or gap_op == .subs_sbc) {
                const lo_id: usize = if (inst_ops[g] == .cmp_ult) g + 1 else g;
                const hi_id: usize = m.get(@intCast(g)).result.id();
                if (locEq(c.loc[lo_id], loc) or locEq(c.loc[hi_id], loc)) return false;
                continue;
            }
            if (gap_op == .adds_flags or gap_op == .subs_flags or gap_op == .signed_value) {
                const row = m.get(@intCast(g));
                if (row.lhs != .zero and locEq(c.loc[row.lhs.id()], loc)) return false;
                if (gap_op == .signed_value and locEq(c.loc[row.result.id()], loc)) return false;
                continue;
            }
            if (c.counts.len != 0 and c.counts[g] == .dead) continue;
            const gap = c.loc[g];
            if (gap.tag == loc.tag and gap.val == loc.val) return false;
            if (loc.tag == .reg) switch (inst_ops[g]) {
                .call,
                .call_indirect,
                .syscall,
                .memchr,
                .thread_addr,
                .v128,
                .encoded,
                .caught,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                .atomic_cas,
                => return false,
                .vector => {
                    const aux_g = c.f.insts.items(.aux)[g];
                    const vop_g = ssa.VectorOp.decode(aux_g);
                    const preserves_gpr = ssa.VectorOp.isWideAny(aux_g) or
                        vop_g == .vload128 or vop_g == .load or vop_g == .vstore128 or
                        vop_g == .vpair256 or vop_g == .vlo128 or vop_g == .vhi128 or
                        vop_g == .vpair512 or vop_g == .vlo256 or vop_g == .vhi256;
                    if (!preserves_gpr) return false;
                },
                else => {},
            };
        }
        // Pre-instruction call-save stores at `u` execute before `u` reads its operands.
        for (regalloc.Save.atInst(c.call_saves, u)) |save| {
            if (save.store and save.place.tag == loc.tag and save.place.val == loc.val) return false;
        }
    }
    return true;
}

const Selected = struct {
    const BmiKind = enum(u8) { none, blsr, blsi, blsmsk, bzhi };
    const ThreeWay = packed struct(u8) {
        kind: enum(u2) { none, unsigned, signed } = .none,
        mask8: bool = false,
        _: u5 = 0,
    };
    const FlagCarry = packed struct(u8) {
        op: enum(u3) { none, adc0, sbb0, sbb_m1, adc_m1 } = .none,
        cmp_kind: enum(u2) { cmp_ab, cmp_ba_imm, cmp_zero } = .cmp_ab,
        _: u3 = 0,
    };
    const OverflowPlan = struct {
        kind: enum(u8) { none, add_sub, mul_u64, mul_i64 } = .none,
        is_sub: bool = false,
        narrow32: bool = false,
        materialize: bool = false,
        cc: Cond = .o,
        value: u32 = ssa.NONE,
        last: u32 = ssa.NONE,
        a: u32 = ssa.NONE,
        b: u32 = ssa.NONE,
    };
    const VecMemEntry = struct {
        load_inst: u32 = ssa.NONE,
        arg_idx: u8 = 0,
        addr: floats.VecMemAddr = .{ .base = ssa.NONE },
    };

    m: mir.MFunc = .{},
    /// Signed displacement for folded 3-operand LEA (`add`) and indexed memory (`ldr_index`/`str_index`).
    disp: []?i32 = &.{},
    /// Folded single-use 256-bit `vload128` memory operand attached to a consuming vector ALU/FMA/shuffle op.
    vec_mem: []VecMemEntry = &.{},
    /// Folded `bit_and` instruction index for `cmp_eq`/`cmp_ne` against zero (`ssa.NONE` when absent).
    test_and: []u32 = &.{},
    /// Folded `load8`/`load16`/`load32` instruction index for a sign-extending load `.sbfx` (`ssa.NONE` when absent).
    sext_load: []u32 = &.{},
    /// Folded producer instruction index for 32-bit narrow ALU/mul/shift lowering (`ssa.NONE` when absent).
    narrow32: []u32 = &.{},
    /// Selected BMI1/BMI2 scalar bit-manipulation op for an `.and_`/`.eor` row.
    bmi: []BmiKind = &.{},
    /// Selected three-way integer comparison (`(p < q) - (q < p)`, optionally `& 0xff`).
    three_way: []ThreeWay = &.{},
    /// Flag-producing comparison (`.cmp_flags`) or flag-consuming carry increment/decrement (`adc`/`sbb`).
    flag_carry: []FlagCarry = &.{},
    /// Number of `.flag_select` consumers fed by the comparison at index `i`.
    flag_select_uses: []u8 = &.{},
    /// Selected hardware-flag overflow group keyed at the group's first SSA row.
    overflow: []OverflowPlan = &.{},
    /// True when bits 32..63 of SSA value `i` may be observed by any consumer in the function.
    needs_hi32: []bool = &.{},

    fn low32Only(self: *const Selected, f: *const ssa.Function, i: usize) bool {
        return f.insts.items(.ty)[i] == .u32 or (i < self.needs_hi32.len and !self.needs_hi32[i]);
    }

    fn flagSelectUses(self: *const Selected, i: usize) u8 {
        return if (i < self.flag_select_uses.len) self.flag_select_uses[i] else 0;
    }

    fn setFlagSelectUses(self: *Selected, a: Allocator, i: usize, count: u8) !void {
        if (self.flag_select_uses.len == 0) {
            self.flag_select_uses = try a.alloc(u8, self.m.rows.len);
            @memset(self.flag_select_uses, 0);
        }
        self.flag_select_uses[i] = count;
    }

    fn dispAt(self: *const Selected, i: usize) ?i32 {
        return if (i < self.disp.len) self.disp[i] else null;
    }

    fn setDisp(self: *Selected, a: Allocator, i: usize, d: i32) !void {
        if (self.disp.len == 0) {
            self.disp = try a.alloc(?i32, self.m.rows.len);
            @memset(self.disp, null);
        }
        self.disp[i] = d;
    }

    fn testAndAt(self: *const Selected, i: usize) ?u32 {
        if (i >= self.test_and.len) return null;
        const v = self.test_and[i];
        return if (v == ssa.NONE) null else v;
    }

    fn setTestAnd(self: *Selected, a: Allocator, i: usize, and_id: u32) !void {
        if (self.test_and.len == 0) {
            self.test_and = try a.alloc(u32, self.m.rows.len);
            @memset(self.test_and, ssa.NONE);
        }
        self.test_and[i] = and_id;
    }

    fn sextLoadAt(self: *const Selected, i: usize) ?u32 {
        if (i >= self.sext_load.len) return null;
        const v = self.sext_load[i];
        return if (v == ssa.NONE) null else v;
    }

    fn setSextLoad(self: *Selected, a: Allocator, i: usize, load_id: u32) !void {
        if (self.sext_load.len == 0) {
            self.sext_load = try a.alloc(u32, self.m.rows.len);
            @memset(self.sext_load, ssa.NONE);
        }
        self.sext_load[i] = load_id;
    }

    fn narrow32At(self: *const Selected, i: usize) ?u32 {
        if (i >= self.narrow32.len) return null;
        const v = self.narrow32[i];
        return if (v == ssa.NONE) null else v;
    }

    fn setNarrow32(self: *Selected, a: Allocator, i: usize, src_id: u32) !void {
        if (self.narrow32.len == 0) {
            self.narrow32 = try a.alloc(u32, self.m.rows.len);
            @memset(self.narrow32, ssa.NONE);
        }
        self.narrow32[i] = src_id;
    }

    fn bmiAt(self: *const Selected, i: usize) BmiKind {
        return if (i < self.bmi.len) self.bmi[i] else .none;
    }

    fn setBmi(self: *Selected, a: Allocator, i: usize, kind: BmiKind) !void {
        if (self.bmi.len == 0) {
            self.bmi = try a.alloc(BmiKind, self.m.rows.len);
            @memset(self.bmi, .none);
        }
        self.bmi[i] = kind;
    }

    fn threeWayAt(self: *const Selected, i: usize) ThreeWay {
        return if (i < self.three_way.len) self.three_way[i] else .{};
    }

    fn setThreeWay(self: *Selected, a: Allocator, i: usize, tw: ThreeWay) !void {
        if (self.three_way.len == 0) {
            self.three_way = try a.alloc(ThreeWay, self.m.rows.len);
            @memset(self.three_way, .{});
        }
        self.three_way[i] = tw;
    }

    fn flagCarryAt(self: *const Selected, i: usize) FlagCarry {
        return if (i < self.flag_carry.len) self.flag_carry[i] else .{};
    }

    fn setFlagCarry(self: *Selected, a: Allocator, i: usize, fc: FlagCarry) !void {
        if (self.flag_carry.len == 0) {
            self.flag_carry = try a.alloc(FlagCarry, self.m.rows.len);
            @memset(self.flag_carry, .{});
        }
        self.flag_carry[i] = fc;
    }

    fn overflowAt(self: *const Selected, i: usize) ?OverflowPlan {
        if (i >= self.overflow.len) return null;
        const p = self.overflow[i];
        return if (p.kind == .none) null else p;
    }

    fn setOverflow(self: *Selected, a: Allocator, i: usize, plan: OverflowPlan) !void {
        if (self.overflow.len == 0) {
            self.overflow = try a.alloc(OverflowPlan, self.m.rows.len);
            @memset(self.overflow, .{});
        }
        self.overflow[i] = plan;
    }

    fn vecMemAt(self: *const Selected, i: usize) ?VecMemEntry {
        if (i >= self.vec_mem.len) return null;
        const e = self.vec_mem[i];
        return if (e.load_inst == ssa.NONE) null else e;
    }

    fn setVecMem(self: *Selected, a: Allocator, i: usize, entry: VecMemEntry) !void {
        if (self.vec_mem.len == 0) {
            self.vec_mem = try a.alloc(VecMemEntry, self.m.rows.len);
            @memset(self.vec_mem, .{});
        }
        self.vec_mem[i] = entry;
    }

    fn memDisp(self: *const Selected, i: usize, off: u32) i32 {
        return self.dispAt(i) orelse @intCast(off);
    }
};

fn emitIndexedMem(c: *Lower, i: usize, x: ssa.Inst, row: mir.Inst, disp: i32) CodegenError!Reg {
    assert(!c.strict);
    const b = c.b;
    const a = c.a;
    const store = row.op == .str_index;
    const resolved = try resolveIndexedBase(c, row.lhs.id(), disp, row.rhs != .zero, x.op.accessWidth());
    const base = resolved.base;
    const eff_disp = resolved.disp;
    if (row.rhs == .zero) {
        if (store and try tryStoreImmBase(c, x.op, x.rhs, base, eff_disp)) return .rax;
        if (store and (x.op == .store32 or (x.op == .store64 and c.f.insts.items(.ty)[x.rhs] != .f32))) {
            if (floats.xmmHome(c.loc[x.rhs])) |src| {
                try floats.storeXmmMem(c, src, base, eff_disp, x.op == .store32);
                return .rax;
            }
        }
        const direct_load = isGpReg(c.loc[i]) and (x.ty != .u16 or x.op == .load8 or x.op == .load16);
        const target: Reg = if (store)
            try c.regOr(x.rhs, .rax)
        else if (direct_load)
            reg(c.loc[i])
        else
            .rax;
        switch (x.op) {
            .load8 => try enc.loadBase8Z(b, a, target, base, eff_disp),
            .load16 => try enc.loadBase16(b, a, target, base, eff_disp),
            .load32 => try enc.loadBase32(b, a, target, base, eff_disp),
            .load64 => try enc.loadBase64(b, a, target, base, eff_disp),
            .store8 => try enc.storeBase8(b, a, target, base, eff_disp),
            .store16 => try enc.storeBase16(b, a, target, base, eff_disp),
            .store32 => try enc.storeBase32(b, a, target, base, eff_disp),
            .store64 => try enc.storeBase64(b, a, target, base, eff_disp),
            else => return error.UnsupportedOp,
        }
        return target;
    }
    const scale: enc.Scale = @fromBackingInt(@intCast(row.shift.amount));
    const index = try c.regOr(row.rhs.id(), .r11);
    if (store and try tryStoreImmIndexed(c, x.op, x.rhs, base, index, scale, eff_disp)) return .rax;
    if (store and (x.op == .store32 or (x.op == .store64 and c.f.insts.items(.ty)[x.rhs] != .f32))) {
        if (floats.xmmHome(c.loc[x.rhs])) |src| {
            try floats.storeXmmIndexed(c, src, base, index, scale, eff_disp, x.op == .store32);
            return .rax;
        }
    }
    const direct_load = isGpReg(c.loc[i]) and (x.ty != .u16 or x.op == .load8 or x.op == .load16);
    const target: Reg = if (store)
        try c.regOr(x.rhs, .rax)
    else if (direct_load)
        reg(c.loc[i])
    else
        .rax;
    switch (x.op) {
        .load8 => try enc.loadIndexed8Z(b, a, target, base, index, scale, eff_disp),
        .load16 => try enc.loadIndexed16(b, a, target, base, index, scale, eff_disp),
        .load32 => try enc.loadIndexed32(b, a, target, base, index, scale, eff_disp),
        .load64 => try enc.loadIndexed64(b, a, target, base, index, scale, eff_disp),
        .store8 => try enc.storeIndexed8(b, a, target, base, index, scale, eff_disp),
        .store16 => try enc.storeIndexed16(b, a, target, base, index, scale, eff_disp),
        .store32 => try enc.storeIndexed32(b, a, target, base, index, scale, eff_disp),
        .store64 => try enc.storeIndexed64(b, a, target, base, index, scale, eff_disp),
        else => return error.UnsupportedOp,
    }
    return target;
}

fn arithmetic(f: *const ssa.Function, i: u32) ?mir.Inst {
    if (selection.alu(f.insts.items(.op)[i])) |op| {
        return .{ .op = op, .lhs = .of(f.insts.items(.lhs)[i]), .rhs = .of(f.insts.items(.rhs)[i]) };
    }
    return selection.float(f, i);
}

fn invertSource(f: *const ssa.Function, i: u32) ?u32 {
    if (f.insts.items(.op)[i] != .bit_xor or f.insts.items(.ty)[i].byteWidth() != 8) return null;
    const l = f.insts.items(.lhs)[i];
    const r = f.insts.items(.rhs)[i];
    if (f.insts.items(.op)[r] == .const_u64 and f.constValueAt(r) == math.maxInt(u64)) return l;
    if (f.insts.items(.op)[l] == .const_u64 and f.constValueAt(l) == math.maxInt(u64)) return r;
    return null;
}

fn addSubImmParts(f: *const ssa.Function, i: u32) ?struct { base: u32, disp: i64 } {
    if (f.insts.items(.ty)[i].byteWidth() != 8) return null;
    const op = f.insts.items(.op)[i];
    const l = f.insts.items(.lhs)[i];
    const r = f.insts.items(.rhs)[i];
    if (op == .add) {
        if (imm32(f, r)) |d| {
            if (f.insts.items(.op)[l] != .const_u64 and f.insts.items(.ty)[l] != .u16) {
                return .{ .base = l, .disp = d };
            }
        }
        if (imm32(f, l)) |d| {
            if (f.insts.items(.op)[r] != .const_u64 and f.insts.items(.ty)[r] != .u16) {
                return .{ .base = r, .disp = d };
            }
        }
    } else if (op == .sub) {
        if (imm32(f, r)) |d| {
            if (f.insts.items(.op)[l] != .const_u64 and f.insts.items(.ty)[l] != .u16) {
                return .{ .base = l, .disp = -@as(i64, d) };
            }
        }
    }
    return null;
}

fn stackObjFitsDisp(c: *const Lower, base: u32, disp: i32, width: u32) bool {
    if (c.loc[base].tag != .stack_obj) return true;
    if (c.f.insts.items(.op)[base] != .stack_alloc) return false;
    if (disp < 0 or width == 0 or @as(u64, @intCast(disp)) + width > c.f.insts.items(.lhs)[base]) return false;
    return math.cast(i32, @as(i64, c.loc[base].val) + disp) != null;
}

fn addImmParts(f: *const ssa.Function, i: u32) ?struct { base: u32, disp: i32 } {
    if (f.insts.items(.op)[i] != .add or f.insts.items(.ty)[i].byteWidth() != 8) return null;
    const l = f.insts.items(.lhs)[i];
    const r = f.insts.items(.rhs)[i];
    if (imm32(f, r)) |d| {
        if (f.insts.items(.op)[l] != .const_u64) return .{ .base = l, .disp = d };
    }
    if (imm32(f, l)) |d| {
        if (f.insts.items(.op)[r] != .const_u64) return .{ .base = r, .disp = d };
    }
    return null;
}

const IndexedAddr = struct {
    base: u32,
    idx: u32,
    shift: mir.Shift = .{},
    disp: i32 = 0,
    has_disp: bool = false,
};

fn extractAddr(c: *const Lower, sel: *const Selected, i: u32) ?IndexedAddr {
    const f = c.f;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const aux = f.insts.items(.aux);
    if (f.insts.items(.ty)[i].byteWidth() != 8 or sel.narrow32At(i) != null) return null;
    if (sel.m.op(i) == .add) {
        const row = sel.m.get(i);
        const disp = sel.dispAt(i);
        if (row.shift.amount != 0 or disp != null) {
            return .{
                .base = row.lhs.id(),
                .idx = row.rhs.id(),
                .shift = row.shift,
                .disp = disp orelse 0,
                .has_disp = disp != null,
            };
        }
        if (inst_ops[lhs[i]] == .const_u64 or inst_ops[rhs[i]] == .const_u64) {
            return null;
        }
        var base = lhs[i];
        var idx = rhs[i];
        if (c.loc[idx].tag == .stack_obj) {
            if (c.loc[base].tag == .stack_obj) return null;
            mem.swap(u32, &base, &idx);
        }
        return .{ .base = base, .idx = idx };
    }
    if (inst_ops[i] == .gep and (aux[i] == 1 or aux[i] == 2 or aux[i] == 4 or aux[i] == 8)) {
        if (c.loc[rhs[i]].tag == .stack_obj) return null;
        return .{
            .base = lhs[i],
            .idx = rhs[i],
            .shift = .{ .amount = @intCast(@ctz(aux[i])), .how = .lsl },
        };
    }
    return null;
}

/// Folds `i` into `u` as a 3-operand LEA (`[base + idx*scale + disp]`) or indexed load/store.
/// Bounds displacement folding to one immediate step so `regalloc_check` stays within fixed pair/leaf limits.
fn tryFoldAddr(c: *const Lower, sel: *Selected, i: u32, u: u32, block_end: u32) !bool {
    if (c.loc[i].tag == .remat) return false;
    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const aux = f.insts.items(.aux);
    const tys = f.insts.items(.ty);
    // 0. `gep(base, add/sub(idx, imm32), scale)` and `add(base, shl(add/sub(idx, imm32), k))` -> 3-op LEA.
    //    64-bit wrapping `(idx +/- c) * 2^k == idx * 2^k +/- c * 2^k (mod 2^64)` holds for all `idx: u64`.
    if ((m.op(i) == .add or m.op(i) == .sub) and
        m.get(i).shift.amount == 0 and
        sel.dispAt(i) == null and
        sel.narrow32At(i) == null and
        sel.bmiAt(i) == .none and
        sel.threeWayAt(i).kind == .none and
        sel.flagCarryAt(i).op == .none)
    {
        if (addSubImmParts(f, i)) |idx_parts| {
            if (c.loc[idx_parts.base].tag != .stack_obj) {
                if (inst_ops[u] == .gep and
                    rhs[u] == i and
                    lhs[u] != i and
                    tys[u].byteWidth() == 8 and
                    m.op(u) == .expand and
                    sel.dispAt(u) == null and
                    inst_ops[lhs[u]] != .const_u64 and
                    (aux[u] == 1 or aux[u] == 2 or aux[u] == 4 or aux[u] == 8))
                {
                    if (math.cast(i32, idx_parts.disp * @as(i64, aux[u]))) |scaled| {
                        if (survive(c, m, .{ idx_parts.base, idx_parts.base }, i, u)) {
                            m.set(i, .{ .op = .folded });
                            m.set(u, .{
                                .op = .add,
                                .lhs = .of(lhs[u]),
                                .rhs = .of(idx_parts.base),
                                .shift = .{ .amount = @intCast(@ctz(aux[u])), .how = .lsl },
                            });
                            try sel.setDisp(c.tmp, u, scaled);
                            return true;
                        }
                    }
                    return false;
                }
                if (inst_ops[u] == .shl and
                    lhs[u] == i and
                    rhs[u] != i and
                    tys[u].byteWidth() == 8 and
                    m.op(u) == .expand and
                    sel.narrow32At(u) == null and
                    inst_ops[rhs[u]] == .const_u64 and
                    c.use_count[u] == 1)
                {
                    const k = f.constValueAt(rhs[u]);
                    const v = c.single_user[u];
                    if (k >= 1 and k <= 3 and v > u and v < block_end and
                        (c.counts.len == 0 or c.counts[v] == .ordinary) and
                        (c.pair_kind.len == 0 or c.pair_kind[v] == .none) and
                        inst_ops[v] == .add and
                        tys[v].byteWidth() == 8 and
                        m.op(v) == .add and
                        m.get(v).shift.amount == 0 and
                        sel.dispAt(v) == null and
                        sel.narrow32At(v) == null and
                        sel.bmiAt(v) == .none and
                        sel.threeWayAt(v).kind == .none and
                        sel.flagCarryAt(v).op == .none)
                    {
                        const v_row = m.get(v);
                        const vu = mir.VReg.of(u);
                        if (v_row.lhs != v_row.rhs and (v_row.lhs == vu or v_row.rhs == vu)) {
                            const base = if (v_row.lhs == vu) v_row.rhs.id() else v_row.lhs.id();
                            if (inst_ops[base] != .const_u64) {
                                if (math.cast(i32, idx_parts.disp * (@as(i64, 1) << @intCast(k)))) |scaled| {
                                    m.set(u, .{ .op = .folded });
                                    if (survive(c, m, .{ idx_parts.base, idx_parts.base }, i, v)) {
                                        m.set(i, .{ .op = .folded });
                                        m.set(v, .{
                                            .op = .add,
                                            .lhs = .of(base),
                                            .rhs = .of(idx_parts.base),
                                            .shift = .{ .amount = @intCast(k), .how = .lsl },
                                        });
                                        try sel.setDisp(c.tmp, v, scaled);
                                        return true;
                                    }
                                    m.set(u, .{ .op = .expand });
                                }
                            }
                        }
                    }
                    return false;
                }
            }
        }
    }
    // 1. `(add (add base idx*scale) imm32)` and `(add (gep base idx s) imm32)` -> 3-op LEA.
    //    `sub` is excluded so folded displacement never adds an extra `.arith` pair alongside scaled GEP/SHL.
    if (inst_ops[u] == .add and
        tys[u].byteWidth() == 8 and
        m.op(u) == .add and
        m.get(u).shift.amount == 0 and
        sel.dispAt(u) == null and
        lhs[u] != rhs[u])
    {
        if (imm32(f, if (lhs[u] == i) rhs[u] else lhs[u])) |d| {
            const addr = extractAddr(c, sel, i) orelse return false;
            if (!addr.has_disp and survive(c, m, .{ addr.base, addr.idx }, i, u)) {
                m.set(i, .{ .op = .folded });
                m.set(u, .{ .op = .add, .lhs = .of(addr.base), .rhs = .of(addr.idx), .shift = addr.shift });
                try sel.setDisp(c.tmp, u, d);
                return true;
            }
            return false;
        }
    }
    // 2. `(add (add/sub base imm32) other)` and `(add (add/sub base imm32) (shl idx k))` -> 3-op LEA.
    if ((m.op(i) == .add or m.op(i) == .sub) and
        m.get(i).shift.amount == 0 and
        sel.dispAt(i) == null and
        sel.narrow32At(i) == null and
        sel.bmiAt(i) == .none and
        sel.threeWayAt(i).kind == .none and
        sel.flagCarryAt(i).op == .none and
        inst_ops[u] == .add and
        tys[u].byteWidth() == 8 and
        m.op(u) == .add and
        sel.dispAt(u) == null)
    {
        if (addSubImmParts(f, i)) |parts| {
            if (math.cast(i32, parts.disp)) |d| {
                const u_row = m.get(u);
                const vi = mir.VReg.of(i);
                const fits_slot = (u_row.shift.amount != 0 and u_row.lhs == vi) or
                    (u_row.shift.amount == 0 and (u_row.lhs == vi or u_row.rhs == vi));
                if (u_row.lhs != u_row.rhs and fits_slot) {
                    var base = parts.base;
                    var idx = if (u_row.lhs == vi) u_row.rhs.id() else u_row.lhs.id();
                    if (inst_ops[idx] != .const_u64) {
                        if (c.loc[idx].tag == .stack_obj) {
                            if (u_row.shift.amount != 0 or c.loc[base].tag == .stack_obj) return false;
                            mem.swap(u32, &base, &idx);
                        }
                        if (survive(c, m, .{ parts.base, parts.base }, i, u)) {
                            m.set(i, .{ .op = .folded });
                            m.set(u, .{ .op = .add, .lhs = .of(base), .rhs = .of(idx), .shift = u_row.shift });
                            try sel.setDisp(c.tmp, u, d);
                            return true;
                        }
                    }
                }
            }
        }
    }
    // 3. Indexed or signed-displacement memory access (`load`/`store` from `add`/`gep`/3-op LEA/`add base imm32`).
    if (isNativeMem(inst_ops[u]) and lhs[u] == i and (!inst_ops[u].isStore() or rhs[u] != i)) {
        const off = if (inst_ops[u].isStore()) aux[u] else rhs[u];
        if (off > math.maxInt(i32)) return false;
        if (extractAddr(c, sel, i)) |addr| {
            const total = math.cast(i32, @as(i64, addr.disp) + @as(i64, off)) orelse return false;
            if (survive(c, m, .{ addr.base, addr.idx }, i, u)) {
                const mem_op: mir.Op = if (inst_ops[u].isStore()) .str_index else .ldr_index;
                m.set(i, .{ .op = .folded });
                m.set(u, .{ .op = mem_op, .lhs = .of(addr.base), .rhs = .of(addr.idx), .shift = addr.shift });
                if (addr.has_disp) try sel.setDisp(c.tmp, u, total);
                return true;
            }
            return false;
        }
        if (m.op(i) == .add and m.get(i).shift.amount == 0 and sel.dispAt(i) == null and sel.narrow32At(i) == null) {
            if (addImmParts(f, i)) |parts| {
                const total = math.cast(i32, @as(i64, parts.disp) + @as(i64, off)) orelse return false;
                if (stackObjFitsDisp(c, parts.base, total, inst_ops[u].accessWidth())) {
                    if (survive(c, m, .{ parts.base, parts.base }, i, u)) {
                        const mem_op: mir.Op = if (inst_ops[u].isStore()) .str_index else .ldr_index;
                        m.set(i, .{ .op = .folded });
                        m.set(u, .{ .op = mem_op, .lhs = .of(parts.base), .rhs = .zero });
                        try sel.setDisp(c.tmp, u, total);
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

/// Folds a 2-use address computation (`base + idx*scale [+ disp]` or `base + imm32`) directly into both
/// same-block native load/store users (e.g. swap/partition `load(left); ...; store(left)`), eliminating `lea`.
fn isMultiUseShlCandidate(c: *const Lower, sel: *const Selected, i: u32, max_users: u8) bool {
    const f = c.f;
    const inst_ops = f.insts.items(.op);
    if (inst_ops[i] != .shl or f.insts.items(.ty)[i].byteWidth() != 8) return false;
    if (sel.m.op(i) != .expand or c.loc[i].tag == .remat or sel.narrow32At(i) != null) return false;
    if (c.counts.len != 0 and c.counts[i] != .ordinary) return false;
    if (c.pair_kind.len != 0 and c.pair_kind[i] != .none) return false;
    if (c.use_count[i] < 2 or c.use_count[i] > max_users) return false;
    const r = f.insts.items(.rhs)[i];
    if (inst_ops[r] != .const_u64) return false;
    const k = f.constValueAt(r);
    if (k < 1 or k > 3) return false;
    const idx = f.insts.items(.lhs)[i];
    if (inst_ops[idx] == .const_u64 or c.loc[idx].tag == .stack_obj or c.loc[idx].tag == .remat) return false;
    if (c.loc[idx].tag == .spill and c.loc[i].tag != .spill) return false;
    return true;
}

/// Folds a multi-use 64-bit `shl(idx, k)` (`k` in `1..3`) into all of its same-block `add(base, shl)`
/// consumers as a scaled index (`shift = lsl k`) when every use in the function is such an `add`
/// and `idx` survives through the last consumer. Runs before single-use selection so each rewritten
/// `add` can subsequently fold into scaled SIB loads/stores (`[base + idx*2/4/8]`).
fn foldMultiUseShlAdd(c: *const Lower, sel: *Selected, block: ssa.BlockInfo) !void {
    const start = block.inst_start + 1;
    if (block.inst_end <= start) return;
    const max_users = 8;
    var has_candidate = false;
    var scan = start;
    while (scan < block.inst_end) : (scan += 1) {
        if (isMultiUseShlCandidate(c, sel, scan, max_users)) {
            has_candidate = true;
            break;
        }
    }
    if (!has_candidate) return;

    const ShlUsers = struct {
        users: [max_users]u32 = undefined,
        count: u8 = 0,
    };
    const table = try c.tmp.alloc(ShlUsers, block.inst_end - start);
    @memset(table, .{});

    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);

    var u = start;
    while (u < block.inst_end) : (u += 1) {
        if (inst_ops[u] != .add or tys[u].byteWidth() != 8 or m.op(u) != .add) continue;
        if (c.counts.len != 0 and c.counts[u] != .ordinary) continue;
        if (c.pair_kind.len != 0 and c.pair_kind[u] != .none) continue;
        const u_row = m.get(u);
        if (u_row.shift.amount != 0 or u_row.lhs == u_row.rhs) continue;
        if (sel.dispAt(u) != null or
            sel.narrow32At(u) != null or
            sel.bmiAt(u) != .none or
            sel.threeWayAt(u).kind != .none or
            sel.flagCarryAt(u).op != .none) continue;
        const operands = [2]u32{ u_row.lhs.id(), u_row.rhs.id() };
        for (operands, 0..) |shl_id, side| {
            if (shl_id < start or shl_id >= u) continue;
            if (!isMultiUseShlCandidate(c, sel, shl_id, max_users)) continue;
            if (inst_ops[operands[1 - side]] == .const_u64) continue;
            const slot = &table[shl_id - start];
            if (slot.count < max_users) {
                slot.users[slot.count] = u;
                slot.count += 1;
            }
        }
    }

    var i = start;
    while (i < block.inst_end) : (i += 1) {
        const slot = table[i - start];
        if (slot.count < 2 or slot.count != c.use_count[i]) continue;
        const k = f.constValueAt(rhs[i]);
        const idx = lhs[i];
        const users = slot.users[0..slot.count];
        // Re-check each consumer in case an earlier folded `shl` already claimed the same `add`.
        const all_ready = for (users) |uid| {
            if (m.op(uid) != .add or m.get(uid).shift.amount != 0) break false;
        } else true;
        if (!all_ready) continue;
        const last_user = users[users.len - 1];
        if (!alive_.holds(c.alive.?.of(idx), alive_.reads(last_user)) and last_user - i > 256) continue;
        if (!survive(c, m, .{ idx, idx }, i, last_user)) continue;
        const vi = mir.VReg.of(i);
        m.set(i, .{ .op = .folded });
        for (users) |uid| {
            const u_row = m.get(uid);
            const base = if (u_row.lhs == vi) u_row.rhs.id() else u_row.lhs.id();
            m.set(uid, .{
                .op = .add,
                .lhs = .of(base),
                .rhs = .of(idx),
                .shift = .{ .amount = @intCast(k), .how = .lsl },
            });
        }
    }
}

fn foldDualMemAddr(c: *const Lower, sel: *Selected, block: ssa.BlockInfo) !void {
    const start = block.inst_start + 1;
    if (block.inst_end <= start) return;
    const len = block.inst_end - start;
    const DualUsers = struct { u0: u32 = ssa.NONE, u1: u32 = ssa.NONE, count: u8 = 0 };
    const table = try c.tmp.alloc(DualUsers, len);
    @memset(table, .{});

    const f = c.f;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    // Single O(N) scan collecting native load/store users for every 2-use address in `block`.
    var u = start;
    while (u < block.inst_end) : (u += 1) {
        const uop = inst_ops[u];
        if (!isNativeMem(uop)) continue;
        const addr_id = lhs[u];
        if (addr_id < start or addr_id >= u or c.use_count[addr_id] != 2) continue;
        const slot = &table[addr_id - start];
        if ((uop.isStore() and rhs[u] == addr_id) or sel.m.op(u) != .expand or
            (c.counts.len != 0 and c.counts[u] != .ordinary))
        {
            slot.count = 3;
            continue;
        }
        if (slot.count == 0) {
            slot.u0 = u;
            slot.count = 1;
        } else if (slot.count == 1) {
            slot.u1 = u;
            slot.count = 2;
        } else {
            slot.count = 3;
        }
    }

    var i = start;
    while (i < block.inst_end) : (i += 1) {
        const slot = table[i - start];
        if (slot.count != 2) continue;
        try tryFoldDualAddrCandidate(c, sel, i, .{ slot.u0, slot.u1 });
    }
}

fn tryFoldDualAddrCandidate(c: *const Lower, sel: *Selected, i: u32, users: [2]u32) !void {
    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const rhs = f.insts.items(.rhs);
    const aux = f.insts.items(.aux);
    if (c.counts.len != 0 and c.counts[i] != .ordinary) return;
    if (m.op(i) == .folded) return;
    const idx_addr = extractAddr(c, sel, i);
    const imm_addr = if (idx_addr == null and
        m.op(i) == .add and
        m.get(i).shift.amount == 0 and
        sel.dispAt(i) == null and
        sel.narrow32At(i) == null)
        addImmParts(f, i)
    else
        null;
    if (idx_addr == null and imm_addr == null) return;
    var disps: [2]i32 = undefined;
    const base_disp: i64 = if (idx_addr) |a| a.disp else imm_addr.?.disp;
    for (users, 0..) |uid, k| {
        if (m.op(uid) != .expand) return;
        const off = if (inst_ops[uid].isStore()) aux[uid] else rhs[uid];
        if (off > math.maxInt(i32)) return;
        disps[k] = math.cast(i32, base_disp + @as(i64, off)) orelse return;
        if (imm_addr) |parts| {
            if (!stackObjFitsDisp(c, parts.base, disps[k], inst_ops[uid].accessWidth())) return;
        }
    }
    const vals: [2]u32 = if (idx_addr) |a| .{ a.base, a.idx } else .{ imm_addr.?.base, imm_addr.?.base };
    if (!survive(c, m, vals, i, users[1])) return;
    m.set(i, .{ .op = .folded });
    for (users, disps) |uid, total| {
        const mem_op: mir.Op = if (inst_ops[uid].isStore()) .str_index else .ldr_index;
        if (idx_addr) |a| {
            m.set(uid, .{ .op = mem_op, .lhs = .of(a.base), .rhs = .of(a.idx), .shift = a.shift });
            if (a.has_disp) try sel.setDisp(c.tmp, uid, total);
        } else {
            m.set(uid, .{ .op = mem_op, .lhs = .of(imm_addr.?.base), .rhs = .zero });
            try sel.setDisp(c.tmp, uid, total);
        }
    }
}

/// Fuses a multi-use integer comparison with same-block `select` consumers across flag-preserving ops.
/// When all uses of `cmp` are those selects, emits `.cmp_flags` (no `mov $0; setcc`); otherwise leaves
/// the boolean `cmp` intact (since `mov $0; setcc` preserves RFLAGS) and feeds `.flag_select` directly.
fn selectMultiCmpSelect(c: *const Lower, sel: *Selected, block: ssa.BlockInfo) !void {
    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const aux = f.insts.items(.aux);
    const tys = f.insts.items(.ty);
    var i = block.inst_start + 1;
    while (i < block.inst_end) : (i += 1) {
        if (m.op(i) != .expand or sel.testAndAt(i) != null) continue;
        if (condition(inst_ops[i]) == null or tys[lhs[i]] == .u16) continue;
        if (c.use_count[i] < 2) continue;
        if (c.counts.len != 0 and c.counts[i] != .ordinary) continue;
        if (regalloc.Save.atInst(c.call_saves, i).len != 0) continue;
        var users: [4]u32 = undefined;
        var found: usize = 0;
        var u = i + 1;
        while (u < block.inst_end) : (u += 1) {
            if (regalloc.Save.atInst(c.call_saves, u).len != 0) break;
            if (inst_ops[u] == .select and
                lhs[u] == i and
                rhs[u] != i and
                aux[u] != i and
                m.op(u) == .expand and
                tys[u] != .u16 and
                !tys[u].isFloat() and
                (c.counts.len == 0 or c.counts[u] == .ordinary))
            {
                if (found < users.len) {
                    users[found] = u;
                    found += 1;
                } else break;
                if (found == c.use_count[i]) break;
                continue;
            }
            if (!preservesFlags(c, sel, u)) break;
        }
        if (found == 0) continue;
        if (found == c.use_count[i]) {
            m.set(i, .{ .op = .cmp_flags });
            try sel.setFlagCarry(c.tmp, i, .{ .cmp_kind = .cmp_ab });
        }
        try sel.setFlagSelectUses(c.tmp, i, @intCast(found));
        for (users[0..found]) |uid| {
            m.set(uid, .{ .op = .flag_select, .lhs = .of(i) });
        }
    }
}

/// Ops safe to cross when sinking a `load8/16/32` into its single-use `shl`+`asr` consumer.
/// Stricter than `ssa.Op.isPureValue()`: excludes loads, stores, divisions, floating-point ops,
/// atomics, fences, and calls so no load is ever reordered past a memory write, another load,
/// FP status/rounding observation, or a trapping/synchronizing op.
fn isPureNonTrapping(op: ssa.Op) bool {
    return switch (op) {
        .const_u64,
        .copy,
        .nop,
        .reinterpret,
        .add,
        .sub,
        .mul,
        .umulh,
        .smulh,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .ror,
        .ror32,
        .gep,
        .cmp_eq,
        .cmp_ne,
        .cmp_lt,
        .cmp_le,
        .cmp_ult,
        .cmp_ule,
        .select,
        => true,
        else => false,
    };
}

/// Folds `load8/16/32 -> shl(56/48/32) -> asr(56/48/32)` into a single sign-extending memory load.
fn tryFoldLoadSext(c: *const Lower, sel: *Selected, i: u32, u: u32, block_end: u32) !bool {
    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    const op = inst_ops[i];
    const width: u8 = switch (op) {
        .load8 => 1,
        .load16 => 2,
        .load32 => 4,
        else => return false,
    };
    if (tys[i] == .u16 and op == .load32) return false;
    if (rhs[i] > math.maxInt(i32)) return false;
    const l_row = m.get(i);
    if (l_row.op != .expand and (l_row.op != .ldr_index or l_row.rhs == .zero)) return false;
    if (inst_ops[u] != .shl or m.op(u) != .expand or tys[u].byteWidth() != 8) return false;
    if (lhs[u] != i or rhs[u] == i or inst_ops[rhs[u]] != .const_u64) return false;
    if (c.use_count[u] != 1) return false;
    const a_idx = c.single_user[u];
    if (a_idx <= u or a_idx >= block_end) return false;
    if (c.counts.len != 0 and c.counts[a_idx] != .ordinary) return false;
    if (inst_ops[a_idx] != .asr or m.op(a_idx) != .expand or tys[a_idx].byteWidth() != 8) return false;
    if (lhs[a_idx] != u or rhs[a_idx] == u or inst_ops[rhs[a_idx]] != .const_u64) return false;
    const want_shift: u64 = 64 - @as(u64, width) * 8;
    if ((f.constValueAt(rhs[u]) & 63) != want_shift or (f.constValueAt(rhs[a_idx]) & 63) != want_shift) {
        return false;
    }
    for (i + 1..a_idx) |g| {
        if (g == u or m.op(@intCast(g)) == .folded) continue;
        if (c.counts.len != 0 and c.counts[g] == .dead) continue;
        if (!isPureNonTrapping(inst_ops[g])) return false;
    }
    const vals: [2]u32 = if (l_row.op == .ldr_index)
        .{ l_row.lhs.id(), l_row.rhs.id() }
    else
        .{ lhs[i], lhs[i] };
    // `u` will emit no code once folded, so ignore any register reuse by `u` during survival check.
    m.set(u, .{ .op = .folded });
    if (!survive(c, m, vals, i, a_idx)) {
        m.set(u, .{ .op = .expand });
        return false;
    }
    const field_end: u6 = @intCast(63 - want_shift);
    m.set(i, .{ .op = .folded });
    if (l_row.op == .ldr_index) {
        m.set(a_idx, .{
            .op = .sbfx,
            .lhs = l_row.lhs,
            .rhs = l_row.rhs,
            .shift = l_row.shift,
            .field_end = field_end,
        });
        try sel.setDisp(c.tmp, a_idx, sel.memDisp(i, rhs[i]));
    } else {
        m.set(a_idx, .{ .op = .sbfx, .lhs = .of(lhs[i]), .field_end = field_end });
    }
    try sel.setSextLoad(c.tmp, a_idx, i);
    return true;
}

/// True when SSA value `v` is guaranteed to satisfy `v <= max_val` (unsigned).
fn boundedU64(f: *const ssa.Function, v: u32, max_val: u64) bool {
    const x = f.insts.get(v);
    const inst_ops = f.insts.items(.op);
    return switch (x.op) {
        .const_u64 => f.constValueAt(v) <= max_val,
        .bit_and => (inst_ops[x.rhs] == .const_u64 and f.constValueAt(x.rhs) <= max_val) or
            (inst_ops[x.lhs] == .const_u64 and f.constValueAt(x.lhs) <= max_val),
        .lsr => x.ty != .u16 and inst_ops[x.rhs] == .const_u64 and blk: {
            const shift = f.constValueAt(x.rhs) & 63;
            break :blk shift != 0 and (@as(u64, math.maxInt(u64)) >> @intCast(shift)) <= max_val;
        },
        else => false,
    };
}

/// True when `i` computes `x - 1` (at 64-bit width, or mod 2^32 when `narrow32` is true).
fn isSubOne(f: *const ssa.Function, i: u32, x: u32, narrow32: bool) bool {
    const inst = f.insts.get(i);
    if (inst.ty.byteWidth() != 8) return false;
    const ops_ = f.insts.items(.op);
    if (inst.op == .sub) {
        return inst.lhs == x and ops_[inst.rhs] == .const_u64 and
            (if (narrow32) (f.constValueAt(inst.rhs) & 0xffff_ffff) == 1 else f.constValueAt(inst.rhs) == 1);
    }
    if (inst.op == .add) {
        const c_id = if (inst.lhs == x) inst.rhs else if (inst.rhs == x) inst.lhs else return false;
        if (ops_[c_id] != .const_u64) return false;
        const val = f.constValueAt(c_id);
        return if (narrow32) (val & 0xffff_ffff) == 0xffff_ffff else val == math.maxInt(u64);
    }
    return false;
}

/// True when `i` computes `0 - x` (at 64-bit width, or mod 2^32 when `narrow32` is true).
fn isNegOf(f: *const ssa.Function, i: u32, x: u32, narrow32: bool) bool {
    const inst = f.insts.get(i);
    if (inst.op != .sub or inst.ty.byteWidth() != 8 or inst.rhs != x) return false;
    if (f.insts.items(.op)[inst.lhs] != .const_u64) return false;
    const val = f.constValueAt(inst.lhs);
    return if (narrow32) (val & 0xffff_ffff) == 0 else val == 0;
}

/// Folds `x & (x - 1)` -> `blsr`, `x & (-x)` -> `blsi`, and `x ^ (x - 1)` -> `blsmsk`
/// (both 64-bit and 32-bit masked `u32` forms) when BMI1 is available.
fn tryFoldBmi1(c: *const Lower, sel: *Selected, i: u32, u: u32) !bool {
    if (!c.cpu.bmi1) return false;
    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    const u_op = inst_ops[u];
    if ((u_op != .bit_and and u_op != .bit_xor) or tys[u].byteWidth() != 8) return false;
    if (m.op(u) != (if (u_op == .bit_and) mir.Op.and_ else mir.Op.eor)) return false;
    if (sel.narrow32At(u) != null or sel.bmiAt(u) != .none or lhs[u] == rhs[u]) return false;
    const other = if (lhs[u] == i) rhs[u] else lhs[u];
    if (inst_ops[other] == .const_u64 or c.loc[other].tag == .remat) return false;

    const narrow_src = sel.narrow32At(i);
    const narrow = narrow_src != null;
    const prod = narrow_src orelse i;
    if (narrow and u_op == .bit_xor and !inLow32(f, other)) return false;
    const kind: Selected.BmiKind = if (isSubOne(f, prod, other, narrow))
        (if (u_op == .bit_and) .blsr else .blsmsk)
    else if (u_op == .bit_and and isNegOf(f, prod, other, narrow))
        .blsi
    else
        return false;
    if (!survive(c, m, .{ other, other }, i, u)) return false;
    m.set(i, .{ .op = .folded });
    m.set(u, .{ .op = if (u_op == .bit_and) .and_ else .eor, .lhs = .of(other), .rhs = .of(other) });
    try sel.setBmi(c.tmp, u, kind);
    if (narrow) try sel.setNarrow32(c.tmp, u, i);
    return true;
}

/// Folds `x & ((1 << n) - 1)` and its canonical `aegraph` form `x & ~((-1) << n)` (with optional 32-bit
/// narrowing masks) into BMI2 `bzhi` when `n` is provably in `0..63`.
fn tryFoldBzhi(c: *const Lower, sel: *Selected, i: u32, u: u32, block_end: u32) !bool {
    if (!c.cpu.bmi2) return false;
    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    if (inst_ops[i] != .shl or tys[i].byteWidth() != 8 or m.op(i) != .expand or sel.narrow32At(i) != null) {
        return false;
    }
    if (inst_ops[lhs[i]] != .const_u64) return false;
    const base_val = f.constValueAt(lhs[i]);
    const inv_form = base_val == math.maxInt(u64);
    if (base_val != 1 and !inv_form) return false;
    const n = rhs[i];
    if (inst_ops[n] == .const_u64 or c.loc[n].tag == .remat or !boundedU64(f, n, 63)) return false;

    // Optional single-use 32-bit mask around `1 << n` (sound when `n <= 31`).
    var sh_val = i;
    var mid_u = u;
    if (!inv_form and isMask32(f, i, u)) {
        if (!boundedU64(f, n, 31) or c.use_count[u] != 1) return false;
        const next_u = c.single_user[u];
        if (next_u <= u or next_u >= block_end) return false;
        if (c.counts.len != 0 and c.counts[next_u] != .ordinary) return false;
        sh_val = u;
        mid_u = next_u;
    }
    if (inv_form) {
        if (invertSource(f, mid_u) != sh_val or m.op(mid_u) != .eor) return false;
    } else {
        if (inst_ops[mid_u] != .sub or tys[mid_u].byteWidth() != 8 or m.op(mid_u) != .sub) return false;
        if (lhs[mid_u] != sh_val or inst_ops[rhs[mid_u]] != .const_u64 or f.constValueAt(rhs[mid_u]) != 1) {
            return false;
        }
    }
    if (c.use_count[mid_u] != 1) return false;
    var mask_val = mid_u;
    var and_u = c.single_user[mid_u];
    if (and_u <= mid_u or and_u >= block_end) return false;
    if (c.counts.len != 0 and c.counts[and_u] != .ordinary) return false;

    // Optional single-use 32-bit mask around the low-bits mask.
    var force_narrow32 = false;
    if (isMask32(f, mid_u, and_u)) {
        if (c.use_count[and_u] != 1) return false;
        const next_u = c.single_user[and_u];
        if (next_u <= and_u or next_u >= block_end) return false;
        if (c.counts.len != 0 and c.counts[next_u] != .ordinary) return false;
        mask_val = and_u;
        and_u = next_u;
        force_narrow32 = true;
    }
    if (inst_ops[and_u] != .bit_and or tys[and_u].byteWidth() != 8 or m.op(and_u) != .and_) return false;
    if (sel.narrow32At(and_u) != null or sel.bmiAt(and_u) != .none or lhs[and_u] == rhs[and_u]) return false;
    const x = if (lhs[and_u] == mask_val) rhs[and_u] else if (rhs[and_u] == mask_val) lhs[and_u] else return false;
    if (inst_ops[x] == .const_u64 or c.loc[x].tag == .remat) return false;
    if (x == i or x == sh_val or x == mid_u or x == mask_val) return false;

    const saved_sh = m.get(sh_val);
    const saved_mid = m.get(mid_u);
    const saved_mask = m.get(mask_val);
    if (sh_val != i) m.set(sh_val, .{ .op = .folded });
    m.set(mid_u, .{ .op = .folded });
    if (mask_val != mid_u) m.set(mask_val, .{ .op = .folded });
    if (!survive(c, m, .{ n, n }, i, and_u)) {
        if (sh_val != i) m.set(sh_val, saved_sh);
        m.set(mid_u, saved_mid);
        if (mask_val != mid_u) m.set(mask_val, saved_mask);
        return false;
    }
    m.set(i, .{ .op = .folded });
    m.set(and_u, .{ .op = .and_, .lhs = .of(x), .rhs = .of(n) });
    try sel.setBmi(c.tmp, and_u, .bzhi);
    if (force_narrow32) try sel.setNarrow32(c.tmp, and_u, mask_val);
    return true;
}

/// Matches a 128-bit/multi-limb carry (`add + cmp_ult/adds_c + add [+ add]`) or borrow
/// (`cmp_ult/sub + sub/subs_b + sub [+ sub]`) chain within one block into `.adds_adc` / `.subs_sbc`.
fn selectCarryChains(c: *const Lower, sel: *Selected, block: ssa.BlockInfo) void {
    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    var i = block.inst_start + 1;
    while (i + 2 < block.inst_end) : (i += 1) {
        if (c.counts.len != 0 and c.counts[i] != .ordinary) continue;
        const op0 = inst_ops[i];
        const op1 = inst_ops[i + 1];
        const is_sub = (op0 == .sub and (op1 == .subs_b or op1 == .cmp_ult)) or
            (op0 == .cmp_ult and op1 == .sub);
        const is_add = op0 == .add and (op1 == .adds_c or op1 == .cmp_ult);
        if (!is_add and !is_sub) continue;

        const lo_id: u32 = if (op0 == .cmp_ult) i + 1 else i;
        const c_id: u32 = if (op0 == .cmp_ult) i else i + 1;
        if (tys[lo_id].byteWidth() != 8 or c.use_count[c_id] != 1) continue;
        if (c.loc[lhs[lo_id]].tag == .stack_obj or c.loc[rhs[lo_id]].tag == .stack_obj) continue;
        const a_lo = lhs[lo_id];
        const b_lo = rhs[lo_id];
        const carry_ok = if (is_add)
            (op1 == .cmp_ult and lhs[c_id] == lo_id and (rhs[c_id] == a_lo or rhs[c_id] == b_lo)) or
                (op1 == .adds_c and
                    ((lhs[c_id] == a_lo and rhs[c_id] == b_lo) or (lhs[c_id] == b_lo and rhs[c_id] == a_lo)))
        else
            (lhs[c_id] == a_lo and rhs[c_id] == b_lo);
        if (!carry_ok) continue;

        const hi_op: ssa.Op = if (is_sub) .sub else .add;
        const h0 = i + 2;
        if (inst_ops[h0] != hi_op or tys[h0].byteWidth() != 8) continue;
        var x_hi: u32 = ssa.NONE;
        var y_hi: u32 = ssa.NONE;
        var last: u32 = h0;
        if (rhs[h0] == c_id and lhs[h0] != c_id) {
            x_hi = lhs[h0];
        } else if (!is_sub and lhs[h0] == c_id and rhs[h0] != c_id) {
            x_hi = rhs[h0];
        } else if (h0 + 1 < block.inst_end and
            c.use_count[h0] == 1 and
            lhs[h0] != c_id and
            rhs[h0] != c_id and
            inst_ops[h0 + 1] == hi_op and
            tys[h0 + 1].byteWidth() == 8 and
            ((lhs[h0 + 1] == h0 and rhs[h0 + 1] == c_id) or
                (!is_sub and lhs[h0 + 1] == c_id and rhs[h0 + 1] == h0)))
        {
            x_hi = lhs[h0];
            y_hi = rhs[h0];
            last = h0 + 1;
        } else continue;

        if (c.loc[x_hi].tag == .stack_obj or (y_hi != ssa.NONE and c.loc[y_hi].tag == .stack_obj)) continue;
        if (x_hi != lo_id and locEq(c.loc[lo_id], c.loc[x_hi])) continue;
        if (y_hi != ssa.NONE and y_hi != lo_id and locEq(c.loc[lo_id], c.loc[y_hi])) continue;
        if (locEq(c.loc[c_id], c.loc[lo_id])) continue;
        // `regalloc_check` commits group results in SSA order; reject when an earlier dead member shares
        // `last`'s home and has identical non-const dependencies (which would tag the home with that earlier id).
        const has_fresh_hi = (inst_ops[x_hi] != .const_u64 and x_hi != a_lo and x_hi != b_lo and x_hi != lo_id) or
            (y_hi != ssa.NONE and inst_ops[y_hi] != .const_u64 and y_hi != a_lo and y_hi != b_lo and y_hi != lo_id);
        if ((locEq(c.loc[c_id], c.loc[last]) or locEq(c.loc[lo_id], c.loc[last])) and !has_fresh_hi) continue;
        if (last != h0 and locEq(c.loc[h0], c.loc[last])) {
            if (x_hi == lo_id or y_hi == lo_id) continue;
            const has_fresh_lo = (inst_ops[a_lo] != .const_u64 and a_lo != x_hi and a_lo != y_hi) or
                (inst_ops[b_lo] != .const_u64 and b_lo != x_hi and b_lo != y_hi);
            if (!has_fresh_lo) continue;
        }
        const clean = for (i + 1..last + 1) |k| {
            if (c.counts.len != 0 and c.counts[k] != .ordinary) break false;
            if (regalloc.Save.atInst(c.call_saves, @intCast(k)).len != 0) break false;
        } else true;
        if (!clean) continue;

        m.set(i, .{
            .op = if (is_sub) .subs_sbc else .adds_adc,
            .lhs = .of(x_hi),
            .rhs = if (y_hi == ssa.NONE) .zero else .of(y_hi),
            .result = .of(last),
        });
        for (i + 1..last + 1) |k| m.set(@intCast(k), .{ .op = .folded });
        i = last;
    }
}

/// True when SSA value `v` is guaranteed to have bits 32..63 equal to zero, including
/// single-level phi nodes whose non-self incoming operands are all `inLow32`.
fn inLow32Phi(f: *const ssa.Function, v: u32) bool {
    if (inLow32(f, v)) return true;
    if (f.insts.items(.op)[v] != .phi) return false;
    var non_self: usize = 0;
    for (f.phiArgsOf(v)) |arg| {
        if (arg.value == v) continue;
        if (!inLow32(f, arg.value)) return false;
        non_self += 1;
    }
    return non_self != 0;
}

/// Linear-time backward worklist marking SSA values whose upper 32 bits (bits 32..63) may be observed.
fn computeNeedsHi32(c: *const Lower) ![]bool {
    const f = c.f;
    const inst_ops = f.insts.items(.op);
    if (mem.findScalar(ssa.Op, inst_ops, .load32) == null) return &.{};
    const n = inst_ops.len;
    const needs = try c.tmp.alloc(bool, n);
    @memset(needs, false);
    const work = try c.tmp.alloc(u32, n);
    var work_len: usize = 0;

    const Mark = struct {
        fn push(need: []bool, q: []u32, len: *usize, v: u32) void {
            if (v >= need.len or need[v]) return;
            assert(len.* < q.len);
            need[v] = true;
            q[len.*] = v;
            len.* += 1;
        }
    };

    for (0..n) |i| {
        if (c.counts.len != 0 and c.counts[i] == .dead) continue;
        const x = f.insts.get(i);
        if (c.counts.len != 0 and c.counts[i] != .ordinary) {
            var it = f.operands(i);
            while (it.next()) |ref| Mark.push(needs, work, &work_len, ref.value);
            continue;
        }
        switch (x.op) {
            .phi => {},
            .store8, .store16, .store32 => Mark.push(needs, work, &work_len, x.lhs),
            .ror32 => if (x.ty == .u64) {
                if (inst_ops[x.rhs] != .const_u64) Mark.push(needs, work, &work_len, x.rhs);
            } else {
                var it = f.operands(i);
                while (it.next()) |ref| Mark.push(needs, work, &work_len, ref.value);
            },
            .copy => if (x.ty != .u64 or x.rhs != ssa.NONE) Mark.push(needs, work, &work_len, x.lhs),
            .select => if (x.ty == .u64) {
                Mark.push(needs, work, &work_len, x.lhs);
            } else {
                var it = f.operands(i);
                while (it.next()) |ref| Mark.push(needs, work, &work_len, ref.value);
            },
            .add, .sub, .mul, .bit_and, .bit_or, .bit_xor => if (x.ty != .u64) {
                Mark.push(needs, work, &work_len, x.lhs);
                Mark.push(needs, work, &work_len, x.rhs);
            },
            .shl => if (x.ty == .u64) {
                if (inst_ops[x.rhs] != .const_u64) Mark.push(needs, work, &work_len, x.rhs);
            } else {
                Mark.push(needs, work, &work_len, x.lhs);
                Mark.push(needs, work, &work_len, x.rhs);
            },
            else => {
                var it = f.operands(i);
                while (it.next()) |ref| Mark.push(needs, work, &work_len, ref.value);
            },
        }
    }

    var head: usize = 0;
    while (head < work_len) : (head += 1) {
        const i = work[head];
        const x = f.insts.get(i);
        if (x.op == .phi) {
            for (f.phiArgsOf(i)) |arg| Mark.push(needs, work, &work_len, arg.value);
            continue;
        }
        if (x.ty != .u64) continue;
        switch (x.op) {
            .copy => if (x.rhs == ssa.NONE) Mark.push(needs, work, &work_len, x.lhs),
            .select => {
                Mark.push(needs, work, &work_len, x.rhs);
                Mark.push(needs, work, &work_len, x.aux);
            },
            .add, .sub, .mul, .bit_or, .bit_xor => {
                Mark.push(needs, work, &work_len, x.lhs);
                Mark.push(needs, work, &work_len, x.rhs);
            },
            .bit_and => {
                const r_mask32 = inst_ops[x.rhs] == .const_u64 and f.constValueAt(x.rhs) <= 0xffff_ffff;
                const l_mask32 = inst_ops[x.lhs] == .const_u64 and f.constValueAt(x.lhs) <= 0xffff_ffff;
                if (!r_mask32) Mark.push(needs, work, &work_len, x.lhs);
                if (!l_mask32) Mark.push(needs, work, &work_len, x.rhs);
            },
            .shl => {
                const clears_hi32 = inst_ops[x.rhs] == .const_u64 and (f.constValueAt(x.rhs) & 63) >= 32;
                if (!clears_hi32) Mark.push(needs, work, &work_len, x.lhs);
            },
            else => {},
        }
    }
    return needs;
}

/// True when SSA value `v` is guaranteed to have bits 32..63 equal to zero.
fn inLow32Depth(f: *const ssa.Function, v: u32, depth: u8) bool {
    if (depth >= 4) return false;
    const x = f.insts.get(v);
    const inst_ops = f.insts.items(.op);
    return switch (x.op) {
        .const_u64 => f.constValueAt(v) <= 0xffff_ffff,
        .load8, .load16, .load32, .ror32 => true,
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => true,
        .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .adds_c, .subs_b => true,
        .bit_and => (inst_ops[x.rhs] == .const_u64 and f.constValueAt(x.rhs) <= 0xffff_ffff) or
            (inst_ops[x.lhs] == .const_u64 and f.constValueAt(x.lhs) <= 0xffff_ffff) or
            inLow32Depth(f, x.lhs, depth + 1) or
            inLow32Depth(f, x.rhs, depth + 1),
        .bit_or, .bit_xor => inLow32Depth(f, x.lhs, depth + 1) and inLow32Depth(f, x.rhs, depth + 1),
        .select => inLow32Depth(f, x.rhs, depth + 1) and inLow32Depth(f, x.aux, depth + 1),
        .copy => x.rhs == ssa.NONE and inLow32Depth(f, x.lhs, depth + 1),
        .lsr => x.ty != .u16 and inst_ops[x.rhs] == .const_u64 and (f.constValueAt(x.rhs) & 63) >= 32,
        else => false,
    };
}

/// True when SSA value `v` is guaranteed to have bits 32..63 equal to zero.
fn inLow32(f: *const ssa.Function, v: u32) bool {
    return inLow32Depth(f, v, 0);
}

/// True when shift count `v` is guaranteed to satisfy `(v & 63) < 32`, matching 32-bit x86 shift masking.
fn shiftCountFits32(f: *const ssa.Function, v: u32) bool {
    const x = f.insts.get(v);
    const inst_ops = f.insts.items(.op);
    if (x.op == .const_u64) return (f.constValueAt(v) & 63) < 32;
    if (x.op == .bit_and) {
        if (inst_ops[x.rhs] == .const_u64 and f.constValueAt(x.rhs) <= 31) return true;
        if (inst_ops[x.lhs] == .const_u64 and f.constValueAt(x.lhs) <= 31) return true;
    }
    return false;
}

fn isMask32(f: *const ssa.Function, i: u32, u: u32) bool {
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    if (inst_ops[u] != .bit_and or tys[u] == .u16 or tys[i] == .u16 or lhs[u] == rhs[u]) return false;
    const mask_id = if (lhs[u] == i) rhs[u] else if (rhs[u] == i) lhs[u] else return false;
    return inst_ops[mask_id] == .const_u64 and f.constValueAt(mask_id) == 0xffff_ffff;
}

/// Folds `op(a, b) & 0xffff_ffff` (for ALU, mul, shl) and `(a & 0xffff_ffff) >> k` into single 32-bit x86-64 ops
/// whose 32-bit destination write automatically zero-extends bits 32..63.
fn tryFoldNarrow32(c: *const Lower, sel: *Selected, i: u32, u: u32) !bool {
    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    if (sel.narrow32At(u) != null or c.loc[i].tag == .remat) return false;
    if (isMask32(f, i, u) and m.op(u) == .and_) {
        const i_row = m.get(i);
        switch (i_row.op) {
            .add, .sub, .and_, .orr, .eor, .bic => {
                if (!survive(c, m, .{ i_row.lhs.id(), i_row.rhs.id() }, i, u)) return false;
                m.set(i, .{ .op = .folded });
                m.set(u, i_row);
                if (sel.dispAt(i)) |d| try sel.setDisp(c.tmp, u, d);
                if (sel.bmiAt(i) != .none) try sel.setBmi(c.tmp, u, sel.bmiAt(i));
                try sel.setNarrow32(c.tmp, u, i);
                return true;
            },
            .expand => switch (inst_ops[i]) {
                .mul => {
                    if (!survive(c, m, .{ lhs[i], rhs[i] }, i, u)) return false;
                    m.set(i, .{ .op = .folded });
                    m.set(u, .{ .op = .expand });
                    try sel.setNarrow32(c.tmp, u, i);
                    return true;
                },
                .shl => {
                    if (!shiftCountFits32(f, rhs[i])) return false;
                    if (inst_ops[rhs[i]] == .const_u64 and (f.constValueAt(rhs[i]) & 63) == 0) return false;
                    if (!survive(c, m, .{ lhs[i], rhs[i] }, i, u)) return false;
                    m.set(i, .{ .op = .folded });
                    m.set(u, .{ .op = .expand });
                    try sel.setNarrow32(c.tmp, u, i);
                    return true;
                },
                else => return false,
            },
            else => return false,
        }
    }
    if (inst_ops[i] == .bit_and and
        tys[i] != .u16 and
        m.op(i) == .and_ and
        sel.narrow32At(i) == null and
        inst_ops[u] == .lsr and
        tys[u] != .u16 and
        m.op(u) == .expand and
        lhs[u] == i and
        rhs[u] != i and
        shiftCountFits32(f, rhs[u]))
    {
        if (inst_ops[rhs[u]] == .const_u64 and (f.constValueAt(rhs[u]) & 63) == 0) return false;
        const zext = zeroExtendMask(c, lhs[i], rhs[i]) orelse return false;
        if (zext.width != .b32) return false;
        if (!survive(c, m, .{ zext.src, zext.src }, i, u)) return false;
        m.set(i, .{ .op = .folded });
        try sel.setNarrow32(c.tmp, u, i);
        return true;
    }
    return false;
}

/// Matches materialized three-way integer comparisons `sub(cmp(p, q), cmp(q, p))` (and optional `& 0xff`)
/// within one block so x86-64 emits a single `cmp` (`seta; sbb $0` unsigned, `setl; setg; sub` signed).
fn selectThreeWay(c: *const Lower, sel: *Selected, block: ssa.BlockInfo) !void {
    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    var i = block.inst_start + 1;
    while (i < block.inst_end) : (i += 1) {
        if (inst_ops[i] != .sub or tys[i].byteWidth() != 8 or m.op(i) != .sub) continue;
        if (c.counts.len != 0 and c.counts[i] != .ordinary) continue;
        if (m.get(i).shift.amount != 0 or sel.dispAt(i) != null or sel.narrow32At(i) != null or sel.bmiAt(i) != .none) {
            continue;
        }
        const c0 = lhs[i];
        const c1 = rhs[i];
        if (c0 == c1 or c0 <= block.inst_start or c0 >= i or c1 <= block.inst_start or c1 >= i) continue;
        if (m.op(c0) != .expand or m.op(c1) != .expand) continue;
        if (sel.testAndAt(c0) != null or sel.testAndAt(c1) != null) continue;
        if (c.counts.len != 0 and (c.counts[c0] != .ordinary or c.counts[c1] != .ordinary)) continue;
        if (c.use_count[c0] != 1 or c.use_count[c1] != 1 or c.single_user[c0] != i or c.single_user[c1] != i) continue;
        if (regalloc.Save.atInst(c.call_saves, c0).len != 0 or regalloc.Save.atInst(c.call_saves, c1).len != 0) {
            continue;
        }
        const op0 = inst_ops[c0];
        if (op0 != inst_ops[c1]) continue;
        const signed = switch (op0) {
            .cmp_ult, .cmp_ule => false,
            .cmp_lt, .cmp_le => true,
            else => continue,
        };
        const p = lhs[c0];
        const q = rhs[c0];
        if (lhs[c1] != q or rhs[c1] != p) continue;
        if (tys[p] == .u16 or tys[q] == .u16) continue;
        if (inst_ops[p] == .const_u64 and inst_ops[q] == .const_u64) continue;
        const first_c = @min(c0, c1);
        m.set(c0, .{ .op = .folded });
        m.set(c1, .{ .op = .folded });
        if (!survive(c, m, .{ p, q }, first_c, i)) {
            m.set(c0, .{ .op = .expand });
            m.set(c1, .{ .op = .expand });
            continue;
        }
        var final_id: u32 = i;
        var mask8 = false;
        if (c.use_count[i] == 1 and regalloc.Save.atInst(c.call_saves, i).len == 0) {
            const and_id = c.single_user[i];
            if (and_id > i and
                and_id < block.inst_end and
                inst_ops[and_id] == .bit_and and
                tys[and_id].byteWidth() == 8 and
                m.op(and_id) == .and_ and
                sel.narrow32At(and_id) == null and
                sel.bmiAt(and_id) == .none and
                (c.counts.len == 0 or c.counts[and_id] == .ordinary))
            {
                const other = if (lhs[and_id] == i) rhs[and_id] else if (rhs[and_id] == i) lhs[and_id] else ssa.NONE;
                if (other != ssa.NONE and inst_ops[other] == .const_u64 and f.constValueAt(other) == 0xff) {
                    const old_i = m.get(i);
                    m.set(i, .{ .op = .folded });
                    if (survive(c, m, .{ p, q }, first_c, and_id)) {
                        final_id = and_id;
                        mask8 = true;
                    } else {
                        m.set(i, old_i);
                    }
                }
            }
        }
        m.set(final_id, .{ .op = .sub, .lhs = .of(p), .rhs = .of(q) });
        try sel.setThreeWay(c.tmp, final_id, .{
            .kind = if (signed) .signed else .unsigned,
            .mask8 = mask8,
        });
    }
}

fn rematClobbersFlags(f: *const ssa.Function, loc: []const Loc, v: u32) bool {
    return loc[v].tag == .remat and f.insts.items(.op)[v] == .const_u64;
}

/// True when instruction `g` emits only RFLAGS-preserving x86-64 instructions (`mov`/`lea` or nothing).
fn preservesFlags(c: *const Lower, sel: *const Selected, g: u32) bool {
    const f = c.f;
    const m = &sel.m;
    if (m.op(g) == .folded) return true;
    if (c.counts.len != 0 and c.counts[g] == .dead) return true;
    if (c.counts.len != 0 and c.counts[g] != .ordinary) return false;
    const x = f.insts.get(g);
    const loc = c.loc;
    return switch (x.op) {
        .nop, .phi, .param, .stack_alloc, .argument_area => true,
        .const_u64, .fn_ptr, .str_ptr, .global_addr => loc[g].tag == .remat or loc[g].tag == .none,
        .copy => x.ty != .u16 and
            !x.ty.isFloat() and
            (loc[g].tag == .none or
                (!rematClobbersFlags(f, loc, x.lhs) and
                    floats.xmmHome(loc[g]) == null and
                    floats.xmmHome(loc[x.lhs]) == null)),
        .load8, .load16, .load32, .load64 => blk: {
            if (x.ty == .u16 or x.ty.isFloat() or floats.xmmHome(loc[g]) != null) break :blk false;
            const row = m.get(g);
            if (row.op == .ldr_index) {
                break :blk !rematClobbersFlags(f, loc, row.lhs.id()) and
                    (row.rhs == .zero or !rematClobbersFlags(f, loc, row.rhs.id()));
            }
            break :blk row.op == .expand and x.rhs <= math.maxInt(i32) and !rematClobbersFlags(f, loc, x.lhs);
        },
        .store8, .store16, .store32, .store64 => blk: {
            if (f.insts.items(.ty)[x.rhs].isFloat() or floats.xmmHome(loc[x.rhs]) != null) break :blk false;
            if (rematClobbersFlags(f, loc, x.rhs)) break :blk false;
            const row = m.get(g);
            if (row.op == .str_index) {
                break :blk !rematClobbersFlags(f, loc, row.lhs.id()) and
                    (row.rhs == .zero or !rematClobbersFlags(f, loc, row.rhs.id()));
            }
            break :blk row.op == .expand and x.aux <= math.maxInt(i32) and !rematClobbersFlags(f, loc, x.lhs);
        },
        .gep => x.ty != .u16 and
            m.op(g) == .expand and
            (x.aux == 1 or x.aux == 2 or x.aux == 4 or x.aux == 8) and
            !rematClobbersFlags(f, loc, x.lhs) and
            !rematClobbersFlags(f, loc, x.rhs),
        .add => blk: {
            if (loc[g].tag == .remat or loc[g].tag == .none) break :blk true;
            if (x.ty == .u16 or
                sel.bmiAt(g) != .none or
                sel.threeWayAt(g).kind != .none or
                sel.flagCarryAt(g).op != .none)
            {
                break :blk false;
            }
            const row = m.get(g);
            if (row.op != .add) break :blk false;
            if (row.shift.amount != 0 or sel.dispAt(g) != null) {
                break :blk !rematClobbersFlags(f, loc, row.lhs.id()) and !rematClobbersFlags(f, loc, row.rhs.id());
            }
            if (sel.narrow32At(g) == null and isGpReg(loc[g])) {
                const l = row.lhs.id();
                const r = row.rhs.id();
                if (imm32(f, r) != null and isGpReg(loc[l]) and loc[l].val != loc[g].val) break :blk true;
                if (imm32(f, r) == null and imm32(f, l) != null and isGpReg(loc[r]) and loc[r].val != loc[g].val) {
                    break :blk true;
                }
            }
            break :blk false;
        },
        else => false,
    };
}

/// Matches a single-use unsigned comparison (`cmp_ult`, `cmp_ule(C, x)`, `cmp_eq/ne(x, 0)`) whose CF flag
/// feeds a same-block `add`/`sub` across zero or more flag-preserving instructions (`cmp; ...; adc/sbb`).
fn selectFlagCarry(c: *const Lower, sel: *Selected, block: ssa.BlockInfo) !void {
    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const tys = f.insts.items(.ty);
    var i = block.inst_start + 1;
    while (i < block.inst_end) : (i += 1) {
        if (m.op(i) != .expand or sel.testAndAt(i) != null) continue;
        if (c.counts.len != 0 and c.counts[i] != .ordinary) continue;
        if (c.use_count[i] != 1) continue;
        const u = c.single_user[i];
        if (u <= i or u >= block.inst_end) continue;
        if (c.counts.len != 0 and c.counts[u] != .ordinary) continue;
        const u_op = inst_ops[u];
        if (u_op != .add and u_op != .sub) continue;
        if (tys[u].byteWidth() != 8) continue;
        const u_mir = m.op(u);
        if (u_mir != .add and u_mir != .sub) continue;
        if (m.get(u).shift.amount != 0 or
            sel.dispAt(u) != null or
            sel.narrow32At(u) != null or
            sel.bmiAt(u) != .none or
            sel.threeWayAt(u).kind != .none or
            sel.flagCarryAt(u).op != .none)
        {
            continue;
        }
        const is_sub = u_op == .sub;
        const acc = if (rhs[u] == i and lhs[u] != i)
            lhs[u]
        else if (!is_sub and lhs[u] == i and rhs[u] != i)
            rhs[u]
        else
            continue;
        if (c.loc[acc].tag == .stack_obj) continue;

        const i_op = inst_ops[i];
        switch (i_op) {
            .cmp_ult, .cmp_ule, .cmp_eq, .cmp_ne => {},
            else => continue,
        }
        const a = lhs[i];
        const b = rhs[i];
        if (tys[a] == .u16 or tys[b] == .u16) continue;
        if (inst_ops[a] == .const_u64 and inst_ops[b] == .const_u64) continue;
        const plan: struct { cmp_kind: @FieldType(Selected.FlagCarry, "cmp_kind"), invert: bool } = switch (i_op) {
            .cmp_ult => .{ .cmp_kind = .cmp_ab, .invert = false },
            .cmp_ule => blk: {
                if (inst_ops[a] != .const_u64) continue;
                const narrow32 = inLow32(f, a) and inLow32(f, b);
                const imm = if (narrow32) immU32(f, a) else imm32(f, a);
                if (imm == null) continue;
                break :blk .{ .cmp_kind = .cmp_ba_imm, .invert = true };
            },
            .cmp_eq, .cmp_ne => blk: {
                const rhs_zero = inst_ops[b] == .const_u64 and f.constValueAt(b) == 0;
                const lhs_zero = inst_ops[a] == .const_u64 and f.constValueAt(a) == 0;
                if (!rhs_zero and !lhs_zero) continue;
                break :blk .{ .cmp_kind = .cmp_zero, .invert = i_op == .cmp_ne };
            },
            else => unreachable,
        };

        var saves_ok = true;
        for (regalloc.Save.atInst(c.call_saves, i)) |save| {
            if (save.load) saves_ok = false;
        }
        for (regalloc.Save.atInst(c.call_saves, u)) |save| {
            if (save.store) saves_ok = false;
        }
        if (!saves_ok) continue;
        const clean_gap = for (i + 1..u) |g| {
            if (regalloc.Save.atInst(c.call_saves, @intCast(g)).len != 0) break false;
            if (!preservesFlags(c, sel, @intCast(g))) break false;
        } else true;
        if (!clean_gap) continue;

        const carry_op: @FieldType(Selected.FlagCarry, "op") = if (!plan.invert)
            (if (is_sub) .sbb0 else .adc0)
        else
            (if (is_sub) .adc_m1 else .sbb_m1);
        m.set(i, .{ .op = .cmp_flags });
        try sel.setFlagCarry(c.tmp, i, .{ .cmp_kind = plan.cmp_kind });
        m.set(u, .{ .op = u_mir, .lhs = .of(acc), .rhs = .of(i) });
        try sel.setFlagCarry(c.tmp, u, .{ .op = carry_op });
    }
}

/// Matches checked signed/unsigned add/sub and 64-bit checked multiply groups starting at `i`.
fn matchOverflow(c: *const Lower, block_end: u32, i: u32) ?Selected.OverflowPlan {
    const f = c.f;
    const ops_ = f.insts.items(.op);
    if (i + 4 < block_end) {
        if (ssa.overflow.group(f, i, i + 4)) |truth| {
            const ok = for (i + 1..i + 4) |k| {
                if (c.use_count[k] != 1) break false;
            } else true;
            if (ok) {
                const inst = f.insts.get(i);
                return .{
                    .kind = .add_sub,
                    .is_sub = inst.op == .sub,
                    .narrow32 = false,
                    .cc = if (truth) .o else .no,
                    .value = i,
                    .last = i + 4,
                    .a = inst.lhs,
                    .b = inst.rhs,
                };
            }
        }
    }
    for ([_]u32{ 5, 6 }) |span| {
        if (i + span >= block_end) continue;
        const g = ssa.overflow.group32(f, i, i + span) orelse continue;
        if (c.use_count[i] != 1) continue;
        const ok = for (i + 2..i + span) |k| {
            if (c.use_count[k] != 1) break false;
        } else true;
        if (!ok) continue;
        // `cmp_ule`/`cmp_ult` sees bits 32..63 of `(a ^ v) & (b ^ v)` / `(a ^ v) & (a ^ b)`; ensure they are 0.
        if (span == 5) {
            if (g.is_sub) {
                if (!inLow32Phi(f, g.a)) continue;
            } else if (!inLow32Phi(f, g.a) and !inLow32Phi(f, g.b)) continue;
        }
        return .{
            .kind = .add_sub,
            .is_sub = g.is_sub,
            .narrow32 = true,
            .cc = if (g.truth) .o else .no,
            .value = g.value,
            .last = i + span,
            .a = g.a,
            .b = g.b,
        };
    }
    for ([_]u32{ 3, 2, 1 }) |span| {
        if (i + span >= block_end) continue;
        const g = ssa.overflow.mulGroup(f, i, i + span) orelse continue;
        const val_id = g.value orelse ssa.NONE;
        const ok = for (i..i + span) |k| {
            if (k != val_id and c.use_count[k] != 1) break false;
        } else true;
        if (!ok) continue;
        return .{
            .kind = if (g.signed) .mul_i64 else .mul_u64,
            .cc = if (g.truth) .o else .no,
            .value = val_id,
            .last = i + span,
            .a = g.a,
            .b = g.b,
        };
    }
    for ([_]u32{ 2, 1 }) |span| {
        if (i + span >= block_end) continue;
        const g = ssa.overflow.unsignedAddSub(f, i, i + span) orelse continue;
        if (span == 2) {
            if (c.use_count[i] != 1) continue;
            if (g.is_sub) {
                if (!inLow32Phi(f, g.a) or !inLow32Phi(f, g.b)) continue;
            } else {
                const cmp = f.insts.get(i + span);
                const other = if (cmp.op == .cmp_ult) cmp.rhs else cmp.lhs;
                if (!inLow32Phi(f, other)) continue;
            }
        }
        if (ops_[i + span] == .adds_c or ops_[i + span] == .subs_b or
            ops_[i + span] == .cmp_ult or ops_[i + span] == .cmp_ule)
        {
            return .{
                .kind = .add_sub,
                .is_sub = g.is_sub,
                .narrow32 = g.narrow32,
                .cc = if (g.truth) .b else .ae,
                .value = g.value,
                .last = i + span,
                .a = g.a,
                .b = g.b,
            };
        }
    }
    return null;
}

/// Fuses checked signed/unsigned add/sub and 64-bit checked multiply overflow checks into
/// hardware flag-producing `add`/`sub`/`mul`/`imul` + `jcc`/`cmovcc`/`setcc`.
fn selectOverflow(c: *const Lower, sel: *Selected, block: ssa.BlockInfo) !void {
    const f = c.f;
    const m = &sel.m;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const aux = f.insts.items(.aux);
    const tys = f.insts.items(.ty);
    var i = block.inst_start + 1;
    while (i + 1 < block.inst_end) : (i += 1) {
        if (m.op(i) == .folded or m.op(i) == .adds_adc or m.op(i) == .subs_sbc) continue;
        if (c.counts.len != 0 and c.counts[i] != .ordinary) continue;
        var plan = matchOverflow(c, block.inst_end, i) orelse continue;
        if (c.loc[plan.a].tag == .stack_obj or c.loc[plan.b].tag == .stack_obj) continue;
        if (inst_ops[plan.a] == .const_u64 and inst_ops[plan.b] == .const_u64) continue;
        const clean = for (i..plan.last + 1) |k| {
            const kop = m.op(@intCast(k));
            if (kop == .folded or kop == .adds_adc or kop == .subs_sbc) break false;
            if (c.counts.len != 0 and c.counts[k] != .ordinary) break false;
            if (k > i and regalloc.Save.atInst(c.call_saves, @intCast(k)).len != 0) break false;
        } else true;
        if (!clean) continue;

        const user = plan.last + 1;
        const fuse_user = user < block.inst_end and
            c.use_count[plan.last] == 1 and
            (c.counts.len == 0 or c.counts[user] == .ordinary) and
            regalloc.Save.atInst(c.call_saves, user).len == 0 and
            m.op(user) != .folded and
            ((inst_ops[user] == .branch and lhs[user] == plan.last) or
                (inst_ops[user] == .select and lhs[user] == plan.last and rhs[user] != plan.last and
                    aux[user] != plan.last and tys[user] != .u16 and !tys[user].isFloat()));
        plan.materialize = !fuse_user;
        const val_vreg: mir.VReg = if (plan.value == ssa.NONE) .zero else .of(plan.value);
        m.set(i, .{
            .op = if (fuse_user) (if (plan.is_sub) .subs_flags else .adds_flags) else .signed_value,
            .lhs = val_vreg,
            .result = .of(plan.last),
        });
        for (i + 1..plan.last + 1) |k| m.set(@intCast(k), .{ .op = .folded });
        try sel.setOverflow(c.tmp, i, plan);
        if (fuse_user) {
            m.set(user, .{
                .op = if (inst_ops[user] == .branch) .flag_branch else .flag_select,
                .lhs = .of(plan.last),
            });
            i = user;
        } else {
            i = plan.last;
        }
    }
}

/// Folds single-use 256-bit `vload128` instructions directly into the ModRM memory operand of same-block
/// VEX/EVEX 256-bit ALU, FMA3, or `vcode2` consumers, eliminating redundant `vmovdqu` loads and YMM pressure.
fn selectWideVecMemFold(c: *const Lower, sel: *Selected, block: ssa.BlockInfo) !void {
    if (c.strict or !c.cpu.avx) return;
    const f = c.f;
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const aux = f.insts.items(.aux);
    const start = block.inst_start + 1;
    if (block.inst_end <= start) return;

    const max_in_flight: u8 = 8;
    const window_max: usize = 32;
    // Track consumer indices of folded loads so concurrent in-flight deferred loads stay within `regalloc_check`'s cap.
    var active_users: [max_in_flight]u32 = undefined;
    var active_len: usize = 0;

    var u = start;
    while (u < block.inst_end) : (u += 1) {
        if (inst_ops[u] != .vector or sel.m.op(u) != .expand) continue;
        if (c.counts.len != 0 and c.counts[u] != .ordinary) continue;
        if (!ssa.VectorOp.isWide(aux[u])) continue;
        const vop = ssa.VectorOp.decode(aux[u]) orelse continue;
        if (!floats.supportsWideMemFold(c.cpu, vop)) continue;
        if (regalloc.Save.atInst(c.call_saves, u).len != 0) continue;
        const args = f.callArgsOf(u);
        const is_widen = vop == .vf32_to_f64_lo;
        if (if (is_widen) args.len != 2 else args.len < 3) continue;
        if (vop == .vcode2) {
            if (args.len != 4 or inst_ops[args[2]] != .const_u64) continue;
            const raw = math.cast(u32, f.constValueAt(args[2])) orelse continue;
            const x86 = ssa.Encoded.X86.decode(@bitCast(raw)) orelse continue;
            if (!x86.isWide256() or x86.onto) continue;
        }
        const commutative = vop == .vmla_f32x4 or vop == .vmla_f64x2 or !vop.ordered();
        const cand_indices: []const u8 = if (is_widen) &.{0} else if (commutative) &.{ 1, 0 } else &.{1};
        const want_slot_bytes: u32 = if (is_widen) 16 else 32;

        // Prune completed folded intervals whose user is strictly before the earliest candidate load.
        for (cand_indices) |arg_idx| {
            const slot = args[arg_idx];
            if (slot >= inst_ops.len or inst_ops[slot] != .stack_alloc or lhs[slot] != want_slot_bytes) continue;
            if (c.use_count[slot] != 2) continue;

            const floor = if (u > start + window_max) u - @as(u32, @intCast(window_max)) else start;
            var k = u;
            while (k > floor) {
                k -= 1;
                const width_ok = if (is_widen)
                    !ssa.VectorOp.isWideAny(aux[k])
                else
                    ssa.VectorOp.isWide(aux[k]);
                if (inst_ops[k] == .vector and width_ok) {
                    if (ssa.VectorOp.decode(aux[k])) |vop_k| {
                        const k_args = f.callArgsOf(k);
                        if ((vop_k == .vload128 or vop_k == .load) and
                            k_args.len == 2 and
                            k_args[1] == slot)
                        {
                            const k_op = sel.m.op(k);
                            if (k_op != .expand and k_op != .neon) break;
                            if (c.counts.len != 0 and c.counts[k] != .ordinary) break;
                            if (regalloc.Save.atInst(c.call_saves, k).len != 0) break;
                            if (c.vecReg(k_args[0]) != null) break;

                            // Count overlapping in-flight folded loads in `[k, u]`.
                            var overlap: usize = 0;
                            for (0..active_len) |idx| {
                                if (active_users[idx] > k) overlap += 1;
                            }
                            if (overlap >= max_in_flight) break;

                            const addr: floats.VecMemAddr = if (k_op == .neon) blk: {
                                const row = sel.m.get(k);
                                break :blk .{
                                    .base = row.lhs.id(),
                                    .index = if (row.rhs == .zero) ssa.NONE else row.rhs.id(),
                                    .scale = @fromBackingInt(@intCast(row.shift.amount)),
                                    .disp = sel.dispAt(k) orelse 0,
                                };
                            } else .{ .base = k_args[0] };

                            const surv_vals: [2]u32 = .{
                                addr.base,
                                if (addr.index == ssa.NONE) addr.base else addr.index,
                            };
                            if (!survive(c, &sel.m, surv_vals, k, u)) break;

                            sel.m.set(k, .{ .op = .folded });
                            try sel.setVecMem(c.tmp, u, .{
                                .load_inst = k,
                                .arg_idx = arg_idx,
                                .addr = addr,
                            });
                            // Compact finished intervals before appending `u`.
                            var write_idx: usize = 0;
                            for (0..active_len) |idx| {
                                if (active_users[idx] > k) {
                                    active_users[write_idx] = active_users[idx];
                                    write_idx += 1;
                                }
                            }
                            active_users[write_idx] = u;
                            active_len = write_idx + 1;
                            break;
                        }
                    }
                }
                if (sel.m.op(k) == .folded) continue;
                if (inst_ops[k] == .vector) {
                    const vop_k = ssa.VectorOp.decode(aux[k]) orelse break;
                    if (vop_k == .vstore128 or vop_k == .cas128) break;
                    if (vop_k.vectorResult()) {
                        const k_args = f.callArgsOf(k);
                        if (c.vecReg(k_args[k_args.len - 1]) == null) break;
                    }
                    continue;
                }
                if (inst_ops[k].isSideEffecting()) break;
            }
            if (sel.vecMemAt(u) != null) break;
        }
    }
}

fn selectScalar(c: *const Lower) !Selected {
    const f = c.f;
    var sel: Selected = .{ .m = try mir.MFunc.init(c.tmp, f.blocks.items) };
    const m = &sel.m;
    m.begin(0, @intCast(f.insts.len));
    const inst_ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const aux = f.insts.items(.aux);
    const tys = f.insts.items(.ty);
    for (f.blocks.items) |block| {
        var i = block.inst_start + 1;
        while (i < block.inst_end) : (i += 1) {
            if (arithmetic(f, i)) |row| m.set(i, row);
        }
        selectCarryChains(c, &sel, block);
        try selectOverflow(c, &sel, block);
        try foldMultiUseShlAdd(c, &sel, block);
        i = block.inst_start + 1;
        while (i < block.inst_end) : (i += 1) {
            switch (m.op(i)) {
                .folded,
                .adds_adc,
                .subs_sbc,
                .adds_flags,
                .subs_flags,
                .signed_value,
                .flag_branch,
                .flag_select,
                => continue,
                else => {},
            }
            if (c.counts.len != 0 and c.counts[i] != .ordinary) continue;
            if (c.pair_kind.len != 0 and c.pair_kind[i] != .none) continue;
            if (c.use_count[i] != 1) continue;
            const u = c.single_user[i];
            if (u <= i or u >= block.inst_end) continue;
            if (c.counts.len != 0 and c.counts[u] != .ordinary) continue;
            if (c.pair_kind.len != 0 and c.pair_kind[u] != .none) continue;
            switch (m.op(u)) {
                .folded,
                .adds_adc,
                .subs_sbc,
                .adds_flags,
                .subs_flags,
                .signed_value,
                .flag_branch,
                .flag_select,
                => continue,
                else => {},
            }
            if (try tryFoldLoadSext(c, &sel, i, u, block.inst_end)) continue;
            if (condition(inst_ops[i]) != null and
                inst_ops[u] == .select and
                lhs[u] == i and
                rhs[u] != i and
                aux[u] != i)
            {
                const ok = if (sel.testAndAt(i)) |and_id|
                    survive(c, m, .{ lhs[and_id], rhs[and_id] }, i, u)
                else
                    survive(c, m, .{ lhs[i], rhs[i] }, i, u);
                if (ok) {
                    m.set(i, .{ .op = .folded });
                    m.set(u, .{ .op = .cmp_select, .lhs = .of(i) });
                }
                continue;
            }
            if (inst_ops[i] == .bit_and and
                tys[i] != .u16 and
                m.op(i) == .and_ and
                sel.narrow32At(i) == null and
                sel.bmiAt(i) == .none and
                (inst_ops[u] == .cmp_eq or inst_ops[u] == .cmp_ne) and
                tys[lhs[u]] != .u16 and
                lhs[u] != rhs[u] and
                sel.testAndAt(u) == null)
            {
                const other = if (lhs[u] == i) rhs[u] else lhs[u];
                if (inst_ops[other] == .const_u64 and
                    f.constValueAt(other) == 0 and
                    survive(c, m, .{ lhs[i], rhs[i] }, i, u))
                {
                    m.set(i, .{ .op = .folded });
                    try sel.setTestAnd(c.tmp, u, i);
                }
                continue;
            }
            if (c.cpu.bmi1 and
                inst_ops[u] == .bit_and and
                tys[u].byteWidth() == 8 and
                m.op(u) == .and_ and
                sel.narrow32At(u) == null and
                sel.bmiAt(u) == .none and
                lhs[u] != rhs[u])
            {
                if (invertSource(f, i)) |inv| {
                    const other = if (lhs[u] == i) rhs[u] else lhs[u];
                    if (survive(c, m, .{ inv, inv }, i, u)) {
                        m.set(i, .{ .op = .folded });
                        m.set(u, .{ .op = .bic, .lhs = .of(other), .rhs = .of(inv) });
                    }
                    continue;
                }
            }
            if (try tryFoldBmi1(c, &sel, i, u)) continue;
            if (try tryFoldBzhi(c, &sel, i, u, block.inst_end)) continue;
            if (inst_ops[i] == .shl and
                tys[i].byteWidth() == 8 and
                inst_ops[rhs[i]] == .const_u64 and
                inst_ops[u] == .add and
                tys[u].byteWidth() == 8 and
                m.op(u) == .add and
                m.get(u).shift.amount == 0)
            {
                const k = f.constValueAt(rhs[i]);
                const u_row = m.get(u);
                const vi = mir.VReg.of(i);
                if (k >= 1 and k <= 3 and u_row.lhs != u_row.rhs and (u_row.lhs == vi or u_row.rhs == vi)) {
                    const base = if (u_row.lhs == vi) u_row.rhs.id() else u_row.lhs.id();
                    const idx = lhs[i];
                    if (inst_ops[base] != .const_u64 and
                        inst_ops[idx] != .const_u64 and
                        c.loc[idx].tag != .stack_obj and
                        survive(c, m, .{ idx, idx }, i, u))
                    {
                        m.set(i, .{ .op = .folded });
                        m.set(u, .{
                            .op = .add,
                            .lhs = .of(base),
                            .rhs = .of(idx),
                            .shift = .{ .amount = @intCast(k), .how = .lsl },
                        });
                    }
                }
                continue;
            }
            if (inst_ops[i] == .shl and
                tys[i].byteWidth() == 8 and
                inst_ops[rhs[i]] == .const_u64 and
                inst_ops[u] == .asr and
                tys[u].byteWidth() == 8 and
                m.op(u) == .expand and
                lhs[u] == i and
                rhs[u] != i and
                inst_ops[rhs[u]] == .const_u64)
            {
                const k = f.constValueAt(rhs[i]) & 63;
                if ((k == 56 or k == 48 or k == 32) and
                    (f.constValueAt(rhs[u]) & 63) == k and
                    survive(c, m, .{ lhs[i], lhs[i] }, i, u))
                {
                    m.set(i, .{ .op = .folded });
                    m.set(u, .{ .op = .sbfx, .lhs = .of(lhs[i]), .field_end = @intCast(63 - k) });
                }
                continue;
            }
            if (inst_ops[u] == .vector and
                tys[i].byteWidth() == 8 and
                c.loc[i].tag != .remat and
                sel.m.op(u) == .expand)
            {
                if (ssa.VectorOp.decode(aux[u])) |vop| {
                    if (vop == .vload128 or vop == .load or vop == .vstore128) {
                        const vargs = f.callArgsOf(u);
                        const addr_idx: usize = if (vop == .vstore128) 1 else 0;
                        if (vargs.len == 2 and vargs[addr_idx] == i and c.vecReg(i) == null) {
                            if (c.cpu.avx) {
                                if (extractAddr(c, &sel, i)) |addr| {
                                    if (c.loc[addr.base].tag != .remat and
                                        c.loc[addr.idx].tag != .remat and
                                        survive(c, &sel.m, .{ addr.base, addr.idx }, i, u))
                                    {
                                        sel.m.set(i, .{ .op = .folded });
                                        sel.m.set(u, .{
                                            .op = .neon,
                                            .lhs = .of(addr.base),
                                            .rhs = .of(addr.idx),
                                            .shift = addr.shift,
                                        });
                                        if (addr.has_disp) try sel.setDisp(c.tmp, u, addr.disp);
                                        continue;
                                    }
                                }
                            }
                            if (inst_ops[i] == .add and
                                sel.m.op(i) == .add and
                                sel.m.get(i).shift.amount == 0 and
                                sel.dispAt(i) == null and
                                sel.narrow32At(i) == null)
                            {
                                if (addImmParts(f, i)) |parts| {
                                    const base = parts.base;
                                    const vec_bytes: u64 = if (ssa.VectorOp.isWide512(aux[u]))
                                        64
                                    else if (ssa.VectorOp.isWide(aux[u]))
                                        32
                                    else
                                        16;
                                    const stack_ok = c.loc[base].tag != .stack_obj or
                                        (!c.strict and
                                            inst_ops[base] == .stack_alloc and
                                            parts.disp >= 0 and
                                            @as(u64, @intCast(parts.disp)) + vec_bytes <= f.insts.items(.lhs)[base]);
                                    if (sel.m.op(base) != .folded and
                                        c.loc[base].tag != .remat and
                                        stack_ok and
                                        survive(c, &sel.m, .{ base, base }, i, u))
                                    {
                                        sel.m.set(i, .{ .op = .folded });
                                        sel.m.set(u, .{ .op = .neon, .lhs = .of(base), .rhs = .zero });
                                        try sel.setDisp(c.tmp, u, parts.disp);
                                    }
                                }
                            }
                        }
                    }
                }
                continue;
            }
            if (try tryFoldAddr(c, &sel, i, u, block.inst_end)) continue;
            _ = try tryFoldNarrow32(c, &sel, i, u);
        }
        try foldDualMemAddr(c, &sel, block);
        try selectWideVecMemFold(c, &sel, block);
        try selectThreeWay(c, &sel, block);
        try selectFlagCarry(c, &sel, block);
        try selectMultiCmpSelect(c, &sel, block);
        // Chain adjacent same-bank FP ops through xmm0 when the producer has no other uses.
        // Keep register-coalesced chains directly in their shared register (avoids an xmm0 detour),
        // while allowing spilled intermediates sharing a reused spill slot to forward through xmm0.
        const fps = m.rows.items(.fp);
        const lhss = m.rows.items(.lhs);
        const rhss = m.rows.items(.rhs);
        var chain_homes: [6]Loc = undefined;
        var chain_len: u8 = 0;
        var chain_pairs: u8 = 0;
        i = block.inst_start + 1;
        while (i + 1 < block.inst_end) : (i += 1) {
            if (m.op(i) != .fp or m.op(i + 1) != .fp) {
                chain_len = 0;
                chain_pairs = 0;
                continue;
            }
            const next = i + 1;
            const prod = mir.VReg.of(i);
            const sole = (c.use_count[i] == 1 and c.single_user[i] == next) or
                (c.use_count[i] == 2 and c.last_use[i] == next and lhss[next] == prod and rhss[next] == prod);
            if (chain_len == 0) {
                chain_homes[0] = c.loc[i];
                // Reserve up to 4 pairs when `tryFoldMemFp` can fuse a folded indexed load (`i - 2`) into `i`.
                const mem_pairs: u8 = if (i >= block.inst_start + 3 and m.op(i - 2) == .ldr_index) 4 else 0;
                chain_pairs = mem_pairs + @as(u8, @intFromBool(fps[i].op == .sub or fps[i].op == .div));
            }
            const next_loc = c.loc[next];
            const collides = for (chain_homes[0 .. chain_len + 1]) |prev| {
                if (prev.tag == .reg and next_loc.tag == .reg and prev.val == next_loc.val) break true;
            } else false;
            const next_pairs: u8 = @intFromBool(fps[next].op == .sub or fps[next].op == .div);
            // Do not forward into .neg: regalloc_check only grants own_consts when the group starts with .fneg.
            // Keep total ordered pairs within `regalloc_check`'s 8-pair group limit.
            if (chain_len < 5 and chain_pairs + next_pairs <= 8 and sole and !collides and
                fps[i].bank == fps[next].bank and fps[next].op != .neg and
                (lhss[next] == prod or rhss[next] == prod))
            {
                fps[i].forward = true;
                chain_len += 1;
                chain_pairs += next_pairs;
                chain_homes[chain_len] = next_loc;
            } else {
                chain_len = 0;
                chain_pairs = 0;
            }
        }
    }
    sel.needs_hi32 = try computeNeedsHi32(c);
    return sel;
}

fn aluPrefix(comptime op: mir.Op) []const u8 {
    return switch (op) {
        .add => "add",
        .sub => "sub",
        .and_ => "and",
        .orr => "or",
        .eor => "xor",
        else => unreachable,
    };
}

fn imm32(f: *const ssa.Function, v: u32) ?i32 {
    if (f.insts.items(.op)[v] != .const_u64) return null;
    return math.cast(i32, @as(i64, @bitCast(f.constValueAt(v))));
}

fn immU32(f: *const ssa.Function, v: u32) ?i32 {
    if (f.insts.items(.op)[v] != .const_u64) return null;
    const val = f.constValueAt(v);
    if (val > 0xffff_ffff) return null;
    return @bitCast(@as(u32, @intCast(val)));
}

fn immTrunc32(f: *const ssa.Function, v: u32) ?i32 {
    if (f.insts.items(.op)[v] != .const_u64) return null;
    return @bitCast(@as(u32, @truncate(f.constValueAt(v))));
}

const ZeroExtend = struct { src: u32, width: enum { b8, b16, b32 } };

fn zeroExtendMask(c: *const Lower, lhs: u32, rhs: u32) ?ZeroExtend {
    const inst_ops = c.f.insts.items(.op);
    for ([_][2]u32{ .{ lhs, rhs }, .{ rhs, lhs } }) |pair| {
        const src = pair[0];
        const mask_id = pair[1];
        if (inst_ops[mask_id] != .const_u64) continue;
        // Keep const-on-const on the ordinary ALU path so regalloc_check produces `.temp`.
        if (inst_ops[src] == .const_u64 or c.loc[src].tag == .remat) continue;
        return switch (c.f.constValueAt(mask_id)) {
            0xff => .{ .src = src, .width = .b8 },
            0xffff => .{ .src = src, .width = .b16 },
            0xffff_ffff => .{ .src = src, .width = .b32 },
            else => null,
        };
    }
    return null;
}

fn canFoldGpSpill(c: *const Lower, v: u32) bool {
    const ty = c.f.insts.items(.ty)[v];
    return c.loc[v].tag == .spill and !ty.isFloat() and ty != .u16;
}

fn emitAlu(
    c: *Lower,
    row: mir.Inst,
    lea_disp: ?i32,
    bmi: Selected.BmiKind,
    dst: Loc,
    ty: ssa.IrType,
    narrow32: bool,
) CodegenError!Reg {
    const direct = !c.strict and ty != .u16;
    assert(!narrow32 or direct);
    if (bmi != .none) {
        assert(direct);
        const target: Reg = if (isGpReg(dst)) reg(dst) else .rax;
        switch (bmi) {
            .blsr => {
                assert(c.cpu.bmi1);
                const src = try c.regOr(row.lhs.id(), .r10);
                if (narrow32)
                    try enc.blsrReg32(c.b, c.a, target, src)
                else
                    try enc.blsrReg64(c.b, c.a, target, src);
            },
            .blsi => {
                assert(c.cpu.bmi1);
                const src = try c.regOr(row.lhs.id(), .r10);
                if (narrow32)
                    try enc.blsiReg32(c.b, c.a, target, src)
                else
                    try enc.blsiReg64(c.b, c.a, target, src);
            },
            .blsmsk => {
                assert(c.cpu.bmi1);
                const src = try c.regOr(row.lhs.id(), .r10);
                if (narrow32)
                    try enc.blsmskReg32(c.b, c.a, target, src)
                else
                    try enc.blsmskReg64(c.b, c.a, target, src);
            },
            .bzhi => {
                assert(c.cpu.bmi2);
                const src = try c.regOr(row.lhs.id(), .r10);
                const idx = if (row.lhs == row.rhs) src else try c.regOr(row.rhs.id(), .r11);
                if (narrow32)
                    try enc.bzhiReg32(c.b, c.a, target, src, idx)
                else
                    try enc.bzhiReg64(c.b, c.a, target, src, idx);
            },
            .none => unreachable,
        }
        return target;
    }
    if (direct and row.op == .and_) {
        if (zeroExtendMask(c, row.lhs.id(), row.rhs.id())) |zext| {
            const target: Reg = if (isGpReg(dst)) reg(dst) else .rax;
            const src = try c.regOr(zext.src, target);
            switch (zext.width) {
                .b8 => try enc.movzx8(c.b, c.a, target, src),
                .b16 => try enc.movzx16(c.b, c.a, target, src),
                .b32 => try enc.movReg32(c.b, c.a, target, src),
            }
            return target;
        }
    }
    if (row.op == .bic) {
        assert(direct and c.cpu.bmi1);
        const target: Reg = if (isGpReg(dst)) reg(dst) else .rax;
        const src = try c.regOr(row.lhs.id(), .r10);
        const inv = try c.regOr(row.rhs.id(), .r11);
        if (narrow32)
            try enc.andnReg32(c.b, c.a, target, inv, src)
        else
            try enc.andnReg64(c.b, c.a, target, inv, src);
        return target;
    }
    if (row.op == .add and (row.shift.amount != 0 or lea_disp != null)) {
        assert(direct);
        const target: Reg = if (isGpReg(dst)) reg(dst) else .rax;
        const idx = try c.regOr(row.rhs.id(), .r11);
        const scale: enc.Scale = @fromBackingInt(@intCast(row.shift.amount));
        if (narrow32) {
            const base = try c.regOr(row.lhs.id(), .r10);
            try enc.leaIndexed32(c.b, c.a, target, base, idx, scale, lea_disp orelse 0);
        } else {
            const resolved = try resolveIndexedBase(c, row.lhs.id(), lea_disp orelse 0, true, 0);
            try enc.leaIndexed64(c.b, c.a, target, resolved.base, idx, scale, resolved.disp);
        }
        return target;
    }
    var lhs = row.lhs.id();
    var rhs = row.rhs.id();
    if (row.op == .sub and c.f.insts.items(.op)[lhs] == .const_u64 and
        c.loc[rhs].tag != .stack_obj and
        (if (narrow32) (c.f.constValueAt(lhs) & 0xffff_ffff) == 0 else direct and c.f.constValueAt(lhs) == 0))
    {
        const target: Reg = if (isGpReg(dst)) reg(dst) else .rax;
        try c.read(rhs, target);
        if (narrow32) try enc.neg32(c.b, c.a, target) else try enc.neg64(c.b, c.a, target);
        return target;
    }
    const commutative = row.op != .sub;
    var narrow_imm = narrow32;
    // Native group-1 arithmetic sign extends its immediate. Keep SFI's
    // existing register-only encoding and explicit stack addresses.
    var imm: ?i32 = if (!c.strict and c.loc[lhs].tag != .stack_obj) blk: {
        if (narrow32) break :blk immTrunc32(c.f, rhs);
        if (direct and row.op == .and_) {
            if (immU32(c.f, rhs)) |v| {
                narrow_imm = true;
                break :blk v;
            }
        }
        break :blk imm32(c.f, rhs);
    } else null;
    if (direct and imm == null and commutative and c.loc[rhs].tag != .stack_obj) {
        const swapped: ?i32 = if (narrow32)
            immTrunc32(c.f, lhs)
        else if (row.op == .and_) blk: {
            if (immU32(c.f, lhs)) |v| {
                narrow_imm = true;
                break :blk v;
            }
            break :blk imm32(c.f, lhs);
        } else imm32(c.f, lhs);
        if (swapped) |v| {
            mem.swap(u32, &lhs, &rhs);
            imm = v;
        }
    }
    if (direct and imm == null and commutative) {
        if (isGpReg(dst) and isGpReg(c.loc[rhs]) and c.loc[rhs].val == dst.val and
            !(isGpReg(c.loc[lhs]) and c.loc[lhs].val == dst.val))
        {
            mem.swap(u32, &lhs, &rhs);
        } else if (!narrow32 and canFoldGpSpill(c, lhs) and !canFoldGpSpill(c, rhs)) {
            mem.swap(u32, &lhs, &rhs);
        }
    }
    const lhs_loc = c.loc[lhs];
    const rhs_loc = c.loc[rhs];
    const aliases_rhs = imm == null and isGpReg(dst) and isGpReg(rhs_loc) and rhs_loc.val == dst.val and
        !(isGpReg(lhs_loc) and lhs_loc.val == dst.val);
    const target: Reg = if (direct and isGpReg(dst) and !aliases_rhs) reg(dst) else .rax;
    if (imm) |v| {
        if (direct and lhs_loc.tag == .reg and reg(lhs_loc) != target) {
            if (row.op == .add) {
                if (narrow_imm)
                    try enc.leaBase32(c.b, c.a, target, reg(lhs_loc), v)
                else
                    try enc.leaBase64(c.b, c.a, target, reg(lhs_loc), v);
                return target;
            }
            if (row.op == .sub and v != math.minInt(i32)) {
                if (narrow_imm)
                    try enc.leaBase32(c.b, c.a, target, reg(lhs_loc), -v)
                else
                    try enc.leaBase64(c.b, c.a, target, reg(lhs_loc), -v);
                return target;
            }
        }
        try c.read(lhs, target);
        if (narrow_imm) {
            switch (row.op) {
                inline .add, .sub, .and_, .orr, .eor => |op| try @field(enc, aluPrefix(op) ++ "Imm32")(
                    c.b,
                    c.a,
                    target,
                    v,
                ),
                else => unreachable,
            }
        } else {
            switch (row.op) {
                inline .add, .sub, .and_, .orr, .eor => |op| try @field(enc, aluPrefix(op) ++ "Imm64")(
                    c.b,
                    c.a,
                    target,
                    v,
                ),
                else => unreachable,
            }
        }
        return target;
    }
    if (row.op == .add and direct and dst.tag == .reg and lhs_loc.tag == .reg and rhs_loc.tag == .reg and
        reg(lhs_loc) != reg(dst) and reg(rhs_loc) != reg(dst))
    {
        if (narrow32)
            try enc.leaIndexed32(c.b, c.a, reg(dst), reg(lhs_loc), reg(rhs_loc), .x1, 0)
        else
            try enc.leaIndexed64(c.b, c.a, reg(dst), reg(lhs_loc), reg(rhs_loc), .x1, 0);
        return reg(dst);
    }
    try c.read(lhs, target);
    if (direct and !narrow32 and canFoldGpSpill(c, rhs) and (lhs != rhs or row.op == .eor)) {
        const addr = c.spillAddr(rhs_loc.val);
        switch (row.op) {
            inline .add, .sub, .and_, .orr, .eor => |op| try @field(enc, aluPrefix(op) ++ "Base64")(
                c.b,
                c.a,
                target,
                addr.base,
                addr.disp,
            ),
            else => unreachable,
        }
        return target;
    }
    // `xor r, r` decodes as an immediate zero rather than reading `r`.
    const rhs_reg: Reg = if (!c.strict and rhs_loc.tag == .reg and (row.op != .eor or reg(rhs_loc) != target))
        reg(rhs_loc)
    else if (!c.strict and lhs == rhs and row.op != .eor)
        target
    else blk: {
        try c.read(rhs, .r10);
        break :blk .r10;
    };
    if (narrow32) {
        switch (row.op) {
            inline .add, .sub, .and_, .orr, .eor => |op| try @field(enc, aluPrefix(op) ++ "Reg32")(
                c.b,
                c.a,
                target,
                rhs_reg,
            ),
            else => unreachable,
        }
    } else {
        switch (row.op) {
            inline .add, .sub, .and_, .orr, .eor => |op| try @field(enc, aluPrefix(op) ++ "Reg64")(
                c.b,
                c.a,
                target,
                rhs_reg,
            ),
            else => unreachable,
        }
    }
    return target;
}

/// Emits a single-`cmp` three-way integer comparison `(p < q) - (q < p)` (and optional `& 0xff`).
/// Unsigned uses `cmp q, p; seta dst8; sbb $0, dst` (3 instructions when `dst` is zeroed);
/// signed uses `cmp p, q; setl dst8; setg r11b; sub r11, dst`.
fn emitThreeWay(c: *Lower, row: mir.Inst, tw: Selected.ThreeWay, dst: Loc) CodegenError!Reg {
    assert(!c.strict);
    assert(tw.kind != .none);
    const b = c.b;
    const a = c.a;
    const p = row.lhs.id();
    const q = row.rhs.id();
    const target: Reg = if (isGpReg(dst)) reg(dst) else .rax;
    if (tw.kind == .unsigned) {
        const narrow32 = inLow32(c.f, p) and inLow32(c.f, q);
        const p_imm: ?i32 = if (p != q and c.f.insts.items(.op)[q] != .const_u64)
            (if (narrow32) immU32(c.f, p) else imm32(c.f, p))
        else
            null;
        const q_reg = try c.regOr(q, .rax);
        const p_reg: ?Reg = if (p_imm != null) null else if (p == q) q_reg else try c.regOr(p, .r10);
        const aliases = target == q_reg or (p_reg != null and target == p_reg.?);
        if (!aliases) try enc.xorReg32(b, a, target, target);
        if (p_imm) |v| {
            if (narrow32) try enc.cmpImm32(b, a, q_reg, v) else try enc.cmpImm64(b, a, q_reg, v);
        } else if (narrow32) {
            try enc.cmpReg32(b, a, q_reg, p_reg.?);
        } else {
            try enc.cmpReg64(b, a, q_reg, p_reg.?);
        }
        if (aliases) try enc.movImm32(b, a, target, 0);
        try enc.setccReg(b, a, .a, target);
        if (tw.mask8) try enc.sbbImm8(b, a, target, 0) else try enc.sbbImm64(b, a, target, 0);
        return target;
    }
    const q_imm: ?i32 = if (p != q and c.f.insts.items(.op)[p] != .const_u64) imm32(c.f, q) else null;
    const p_reg = try c.regOr(p, .rax);
    const q_reg: ?Reg = if (q_imm != null) null else if (p == q) p_reg else try c.regOr(q, .r10);
    const tmp: Reg = .r11;
    assert(target != tmp);
    assert(p_reg != tmp);
    assert(q_reg == null or q_reg.? != tmp);
    const aliases = target == p_reg or (q_reg != null and target == q_reg.?);
    try enc.xorReg32(b, a, tmp, tmp);
    if (!aliases) try enc.xorReg32(b, a, target, target);
    if (q_imm) |v| {
        try enc.cmpImm64(b, a, p_reg, v);
    } else {
        try enc.cmpReg64(b, a, p_reg, q_reg.?);
    }
    if (aliases) try enc.movImm32(b, a, target, 0);
    try enc.setccReg(b, a, .l, target);
    try enc.setccReg(b, a, .g, tmp);
    if (tw.mask8) try enc.subReg8(b, a, target, tmp) else try enc.subReg64(b, a, target, tmp);
    return target;
}

/// Emits a flag-only `cmp` whose CF feeds a later `adc`/`sbb` carry increment or decrement.
fn emitFlagCompare(c: *Lower, x: ssa.Inst, kind: @FieldType(Selected.FlagCarry, "cmp_kind")) CodegenError!void {
    assert(!c.strict);
    const b = c.b;
    const a = c.a;
    switch (kind) {
        .cmp_ab => {
            const narrow32 = (x.op == .cmp_eq or x.op == .cmp_ne or x.op == .cmp_ult or x.op == .cmp_ule) and
                inLow32(c.f, x.lhs) and inLow32(c.f, x.rhs);
            const rhs_imm: ?i32 = if (narrow32) immU32(c.f, x.rhs) else imm32(c.f, x.rhs);
            if (rhs_imm) |v| {
                const l = try c.regOr(x.lhs, .rax);
                if (narrow32) try enc.cmpImm32(b, a, l, v) else try enc.cmpImm64(b, a, l, v);
                return;
            }
            if (!narrow32 and x.lhs != x.rhs and canFoldGpSpill(c, x.rhs)) {
                const l = try c.regOr(x.lhs, .rax);
                const addr = c.spillAddr(c.loc[x.rhs].val);
                try enc.cmpBase64(b, a, l, addr.base, addr.disp);
                return;
            }
            if (!narrow32 and x.lhs != x.rhs and canFoldGpSpill(c, x.lhs)) {
                const r = try c.regOr(x.rhs, .rax);
                const addr = c.spillAddr(c.loc[x.lhs].val);
                try enc.cmpMemBase64(b, a, addr.base, addr.disp, r);
                return;
            }
            const l = try c.regOr(x.lhs, .rax);
            const r = if (x.lhs == x.rhs) l else try c.regOr(x.rhs, .r10);
            if (narrow32) try enc.cmpReg32(b, a, l, r) else try enc.cmpReg64(b, a, l, r);
        },
        .cmp_ba_imm => {
            const narrow32 = inLow32(c.f, x.lhs) and inLow32(c.f, x.rhs);
            const v = (if (narrow32) immU32(c.f, x.lhs) else imm32(c.f, x.lhs)).?;
            const r = try c.regOr(x.rhs, .rax);
            if (narrow32) try enc.cmpImm32(b, a, r, v) else try enc.cmpImm64(b, a, r, v);
        },
        .cmp_zero => {
            const x_id = if (c.f.insts.items(.op)[x.rhs] == .const_u64 and c.f.constValueAt(x.rhs) == 0)
                x.lhs
            else
                x.rhs;
            const r = try c.regOr(x_id, .rax);
            if (inLow32(c.f, x_id)) try enc.cmpImm32(b, a, r, 1) else try enc.cmpImm64(b, a, r, 1);
        },
    }
}

/// Consumes CF from an earlier `cmp` directly into `acc` via `adc $0` / `sbb $0` / `sbb $-1` / `adc $-1`.
fn emitFlagCarry(
    c: *Lower,
    inst_index: usize,
    acc: u32,
    op: @FieldType(Selected.FlagCarry, "op"),
) CodegenError!void {
    assert(!c.strict);
    assert(op != .none);
    const dst = c.loc[inst_index];
    const target: Reg = if (isGpReg(dst)) reg(dst) else .rax;
    try c.readNoFlags(acc, target);
    switch (op) {
        .adc0 => try enc.adcImm64(c.b, c.a, target, 0),
        .sbb0 => try enc.sbbImm64(c.b, c.a, target, 0),
        .sbb_m1 => try enc.sbbImm64(c.b, c.a, target, -1),
        .adc_m1 => try enc.adcImm64(c.b, c.a, target, -1),
        .none => unreachable,
    }
    try c.emitMove(dst, register(target));
}

/// Emits a 64-bit `add`/`sub` low limb (setting CF) followed by flag-preserving operand moves
/// and `adc`/`sbb` high limb, committing both `lo` and `hi` to their homes.
fn emitCarryChain(c: *Lower, inst_index: usize, row: mir.Inst) CodegenError!void {
    assert(!c.strict);
    const is_sub = row.op == .subs_sbc;
    const ops_ = c.f.insts.items(.op);
    const lo_id: usize = if (ops_[inst_index] == .cmp_ult) inst_index + 1 else inst_index;
    const lo_inst = c.f.insts.get(lo_id);
    const hi_id: usize = row.result.id();

    // 1. Emit low limb (`add` or `sub`, never `lea`) so CF holds the carry/borrow out.
    var a_lo = lo_inst.lhs;
    var b_lo = lo_inst.rhs;
    var lo_imm = imm32(c.f, b_lo);
    if (!is_sub and lo_imm == null) {
        if (imm32(c.f, a_lo)) |v| {
            mem.swap(u32, &a_lo, &b_lo);
            lo_imm = v;
        }
    }
    const lo_dst = c.loc[lo_id];
    if (!is_sub and lo_imm == null and isGpReg(lo_dst) and isGpReg(c.loc[b_lo]) and c.loc[b_lo].val == lo_dst.val and
        !(isGpReg(c.loc[a_lo]) and c.loc[a_lo].val == lo_dst.val))
    {
        mem.swap(u32, &a_lo, &b_lo);
    }
    const lo_alias_rhs = lo_imm == null and
        isGpReg(lo_dst) and
        isGpReg(c.loc[b_lo]) and
        c.loc[b_lo].val == lo_dst.val and
        !(isGpReg(c.loc[a_lo]) and c.loc[a_lo].val == lo_dst.val);
    const lo_target: Reg = if (isGpReg(lo_dst) and !lo_alias_rhs) reg(lo_dst) else .rax;
    try c.read(a_lo, lo_target);
    if (lo_imm) |v| {
        if (is_sub) try enc.subImm64(c.b, c.a, lo_target, v) else try enc.addImm64(c.b, c.a, lo_target, v);
    } else {
        const rhs_reg: Reg = if (isGpReg(c.loc[b_lo]))
            reg(c.loc[b_lo])
        else if (a_lo == b_lo)
            lo_target
        else blk: {
            try c.read(b_lo, .r10);
            break :blk .r10;
        };
        if (is_sub) try enc.subReg64(c.b, c.a, lo_target, rhs_reg) else try enc.addReg64(c.b, c.a, lo_target, rhs_reg);
    }
    // Commit `lo` without touching CF (`emitMove` on reg/spill/none never emits `xor`).
    try c.emitMove(lo_dst, register(lo_target));

    // 2. Emit high limb (`adc` or `sbb`) using flag-preserving reads (`readNoFlags`/`regOrNoFlags`).
    const hi_dst = c.loc[hi_id];
    var x_hi = row.lhs.id();
    if (row.rhs == .zero) {
        const hi_target: Reg = if (isGpReg(hi_dst)) reg(hi_dst) else .rax;
        try c.readNoFlags(x_hi, hi_target);
        if (is_sub) try enc.sbbImm64(c.b, c.a, hi_target, 0) else try enc.adcImm64(c.b, c.a, hi_target, 0);
        try c.emitMove(hi_dst, register(hi_target));
        return;
    }
    var y_hi = row.rhs.id();
    var hi_imm = imm32(c.f, y_hi);
    if (!is_sub and hi_imm == null) {
        if (imm32(c.f, x_hi)) |v| {
            mem.swap(u32, &x_hi, &y_hi);
            hi_imm = v;
        }
    }
    if (!is_sub and hi_imm == null and isGpReg(hi_dst) and isGpReg(c.loc[y_hi]) and c.loc[y_hi].val == hi_dst.val and
        !(isGpReg(c.loc[x_hi]) and c.loc[x_hi].val == hi_dst.val))
    {
        mem.swap(u32, &x_hi, &y_hi);
    }
    const hi_alias_rhs = hi_imm == null and
        isGpReg(hi_dst) and
        isGpReg(c.loc[y_hi]) and
        c.loc[y_hi].val == hi_dst.val and
        !(isGpReg(c.loc[x_hi]) and c.loc[x_hi].val == hi_dst.val);
    const hi_target: Reg = if (isGpReg(hi_dst) and !hi_alias_rhs) reg(hi_dst) else .rax;
    try c.readNoFlags(x_hi, hi_target);
    if (hi_imm) |v| {
        if (is_sub) try enc.sbbImm64(c.b, c.a, hi_target, v) else try enc.adcImm64(c.b, c.a, hi_target, v);
    } else {
        const rhs_reg: Reg = if (isGpReg(c.loc[y_hi]))
            reg(c.loc[y_hi])
        else if (x_hi == y_hi)
            hi_target
        else
            try c.regOrNoFlags(y_hi, .r10);
        if (is_sub) try enc.sbbReg64(c.b, c.a, hi_target, rhs_reg) else try enc.adcReg64(c.b, c.a, hi_target, rhs_reg);
    }
    try c.emitMove(hi_dst, register(hi_target));
}

/// Emits hardware-flag-setting `add`/`sub`/`mul`/`imul` for a checked-overflow group,
/// commits the arithmetic value without clobbering RFLAGS, and either leaves flags live
/// for an adjacent `.flag_branch`/`.flag_select` or materializes the boolean via `setcc`.
fn emitOverflow(c: *Lower, plan: Selected.OverflowPlan) CodegenError!void {
    assert(!c.strict);
    assert(plan.kind != .none);
    const val_dst: Loc = if (plan.value != ssa.NONE) c.loc[plan.value] else .{ .tag = .none, .val = 0 };
    switch (plan.kind) {
        .add_sub => {
            var a = plan.a;
            var b = plan.b;
            var imm = if (plan.narrow32) immTrunc32(c.f, b) else imm32(c.f, b);
            if (!plan.is_sub and imm == null) {
                if (if (plan.narrow32) immTrunc32(c.f, a) else imm32(c.f, a)) |v| {
                    mem.swap(u32, &a, &b);
                    imm = v;
                }
            }
            if (!plan.is_sub and
                imm == null and
                isGpReg(val_dst) and
                isGpReg(c.loc[b]) and
                c.loc[b].val == val_dst.val and
                !(isGpReg(c.loc[a]) and c.loc[a].val == val_dst.val))
            {
                mem.swap(u32, &a, &b);
            }
            const aliases_rhs = imm == null and
                isGpReg(val_dst) and
                isGpReg(c.loc[b]) and
                c.loc[b].val == val_dst.val and
                !(isGpReg(c.loc[a]) and c.loc[a].val == val_dst.val);
            const target: Reg = if (isGpReg(val_dst) and !aliases_rhs) reg(val_dst) else .rax;
            const stage_rhs_first = imm == null and a != b and isGpReg(c.loc[b]) and reg(c.loc[b]) == target;
            if (stage_rhs_first) try c.read(b, .r10);
            try c.read(a, target);
            if (imm) |v| {
                if (plan.narrow32) {
                    if (plan.is_sub) try enc.subImm32(c.b, c.a, target, v) else try enc.addImm32(c.b, c.a, target, v);
                } else if (plan.is_sub) {
                    try enc.subImm64(c.b, c.a, target, v);
                } else {
                    try enc.addImm64(c.b, c.a, target, v);
                }
            } else {
                const rhs_reg: Reg = if (stage_rhs_first)
                    .r10
                else if (isGpReg(c.loc[b]))
                    reg(c.loc[b])
                else if (a == b)
                    target
                else blk: {
                    try c.read(b, .r10);
                    break :blk .r10;
                };
                if (plan.narrow32) {
                    if (plan.is_sub) {
                        try enc.subReg32(c.b, c.a, target, rhs_reg);
                    } else {
                        try enc.addReg32(c.b, c.a, target, rhs_reg);
                    }
                } else if (plan.is_sub) {
                    try enc.subReg64(c.b, c.a, target, rhs_reg);
                } else {
                    try enc.addReg64(c.b, c.a, target, rhs_reg);
                }
            }
            try c.emitMove(val_dst, register(target));
        },
        .mul_u64 => {
            var a = plan.a;
            var b = plan.b;
            if ((isGpReg(c.loc[b]) and reg(c.loc[b]) == .rax) or
                (c.f.insts.items(.op)[a] == .const_u64 and c.f.insts.items(.op)[b] != .const_u64))
            {
                mem.swap(u32, &a, &b);
            }
            try c.read(a, .rax);
            const rhs_reg: Reg = if (isGpReg(c.loc[b]))
                reg(c.loc[b])
            else if (a == b)
                .rax
            else blk: {
                try c.read(b, .r10);
                break :blk .r10;
            };
            try enc.mulReg64(c.b, c.a, rhs_reg);
            if (plan.value != ssa.NONE) try c.emitMove(val_dst, register(.rax));
        },
        .mul_i64 => {
            var a = plan.a;
            var b = plan.b;
            const target: Reg = if (isGpReg(val_dst)) reg(val_dst) else .rax;
            if (isGpReg(c.loc[b]) and reg(c.loc[b]) == target and !(isGpReg(c.loc[a]) and reg(c.loc[a]) == target)) {
                mem.swap(u32, &a, &b);
            }
            try c.read(a, target);
            const rhs_reg: Reg = if (isGpReg(c.loc[b]))
                reg(c.loc[b])
            else if (a == b)
                target
            else blk: {
                try c.read(b, .r10);
                break :blk .r10;
            };
            try enc.imulReg64(c.b, c.a, target, rhs_reg);
            try c.emitMove(val_dst, register(target));
        },
        .none => unreachable,
    }
    if (plan.materialize) {
        const cmp_dst = c.loc[plan.last];
        const cmp_target: Reg = if (isGpReg(cmp_dst)) reg(cmp_dst) else .rax;
        try enc.movImm32(c.b, c.a, cmp_target, 0);
        try enc.setccReg(c.b, c.a, plan.cc, cmp_target);
        try c.emitMove(cmp_dst, register(cmp_target));
    }
}

const floats = @import("x86_64/enc_sse.zig");
const ops = @import("x86_64/ops.zig");

fn condition(op: ssa.Op) ?Cond {
    return switch (op) {
        .cmp_eq => .e,
        .cmp_ne => .ne,
        .cmp_lt => .l,
        .cmp_le => .le,
        .cmp_ult => .b,
        .cmp_ule => .be,
        else => null,
    };
}

fn swapCond(cc: Cond) Cond {
    return switch (cc) {
        .e => .e,
        .ne => .ne,
        .l => .g,
        .le => .ge,
        .b => .a,
        .be => .ae,
        else => unreachable,
    };
}

fn emitSbfx(c: *Lower, machine: *const Selected, i: usize, row: mir.Inst, dst: Loc) CodegenError!Reg {
    assert(!c.strict);
    assert(row.field_end == 7 or row.field_end == 15 or row.field_end == 31);
    const b = c.b;
    const a = c.a;
    const target: Reg = if (isGpReg(dst)) reg(dst) else .rax;
    if (machine.sextLoadAt(i)) |load_id| {
        if (row.rhs != .zero) {
            const disp = machine.memDisp(i, c.f.insts.items(.rhs)[load_id]);
            const resolved = try resolveIndexedBase(
                c,
                row.lhs.id(),
                disp,
                true,
                c.f.insts.items(.op)[load_id].accessWidth(),
            );
            const index = try c.regOr(row.rhs.id(), .r11);
            const scale: enc.Scale = @fromBackingInt(@intCast(row.shift.amount));
            switch (row.field_end) {
                7 => try enc.loadSextIndexed8(b, a, target, resolved.base, index, scale, resolved.disp),
                15 => try enc.loadSextIndexed16(b, a, target, resolved.base, index, scale, resolved.disp),
                31 => try enc.loadSextIndexed32(b, a, target, resolved.base, index, scale, resolved.disp),
                else => unreachable,
            }
            return target;
        }
        const addr = try resolveLoadAddr(c, c.f.insts.get(load_id));
        switch (row.field_end) {
            7 => try enc.loadSextBase8(b, a, target, addr.base, addr.disp),
            15 => try enc.loadSextBase16(b, a, target, addr.base, addr.disp),
            31 => try enc.loadSextBase32(b, a, target, addr.base, addr.disp),
            else => unreachable,
        }
        return target;
    }
    const src = try c.regOr(row.lhs.id(), target);
    switch (row.field_end) {
        7 => try enc.movsx8(b, a, target, src),
        15 => try enc.movsx16(b, a, target, src),
        31 => try enc.movsxd(b, a, target, src),
        else => unreachable,
    }
    return target;
}

fn emitTestAnd(c: *Lower, a: u32, b: u32, cc: Cond) CodegenError!Cond {
    var lhs = a;
    var rhs = b;
    if (c.f.insts.items(.op)[rhs] != .const_u64 and c.f.insts.items(.op)[lhs] == .const_u64) {
        mem.swap(u32, &lhs, &rhs);
    }
    if (c.f.insts.items(.op)[rhs] == .const_u64) {
        const mask = c.f.constValueAt(rhs);
        // 32-bit `test r32, imm32` sets ZF identically to 64-bit `(x & mask) == 0` when mask's high 32 bits are zero.
        if (mask <= 0xffff_ffff) {
            const l = try c.regOr(lhs, .rax);
            try enc.testImm32(c.b, c.a, l, @intCast(mask));
            return cc;
        }
        // Single high bit (32..63): `bt r64, bit` sets CF = bit in 5 bytes without clobbering r10.
        if (math.isPowerOfTwo(mask)) {
            const bit: u6 = @intCast(@ctz(mask));
            assert(bit >= 32);
            const l = try c.regOr(lhs, .rax);
            try enc.btImm64(c.b, c.a, l, bit);
            return switch (cc) {
                .e => .ae,
                .ne => .b,
                else => unreachable,
            };
        }
        if (math.cast(i32, @as(i64, @bitCast(mask)))) |v| {
            const l = try c.regOr(lhs, .rax);
            try enc.testImm64(c.b, c.a, l, v);
            return cc;
        }
    }
    const l = try c.regOr(lhs, .rax);
    const r = if (lhs == rhs) l else try c.regOr(rhs, .r10);
    try enc.testReg64(c.b, c.a, l, r);
    return cc;
}

fn emitCompare(c: *Lower, machine: *const Selected, idx: usize, x: ssa.Inst) CodegenError!Cond {
    const cc = condition(x.op).?;
    if (c.strict or c.f.insts.items(.ty)[x.lhs] == .u16) {
        try c.read(x.lhs, .rax);
        try c.read(x.rhs, .r10);
        try scalar.signed(c, x);
        try enc.cmpReg64(c.b, c.a, .rax, .r10);
        return cc;
    }
    if (machine.testAndAt(idx)) |and_id| {
        const and_inst = c.f.insts.get(and_id);
        return emitTestAnd(c, and_inst.lhs, and_inst.rhs, cc);
    }
    const narrow32_cmp = (x.op == .cmp_eq or x.op == .cmp_ne or x.op == .cmp_ult or x.op == .cmp_ule) and
        inLow32(c.f, x.lhs) and inLow32(c.f, x.rhs);
    if (narrow32_cmp) {
        if (immU32(c.f, x.rhs)) |v| {
            const l = try c.regOr(x.lhs, .rax);
            if (v == 0 and (x.op == .cmp_eq or x.op == .cmp_ne))
                try enc.testReg32(c.b, c.a, l, l)
            else
                try enc.cmpImm32(c.b, c.a, l, v);
            return cc;
        }
        if (immU32(c.f, x.lhs)) |v| {
            const r = try c.regOr(x.rhs, .rax);
            if (v == 0 and (x.op == .cmp_eq or x.op == .cmp_ne))
                try enc.testReg32(c.b, c.a, r, r)
            else
                try enc.cmpImm32(c.b, c.a, r, v);
            return swapCond(cc);
        }
        const l = try c.regOr(x.lhs, .rax);
        const r = try c.regOr(x.rhs, .r10);
        try enc.cmpReg32(c.b, c.a, l, r);
        return cc;
    }
    if (imm32(c.f, x.rhs)) |v| {
        const l = try c.regOr(x.lhs, .rax);
        try enc.cmpImm64(c.b, c.a, l, v);
        return cc;
    }
    if (imm32(c.f, x.lhs)) |v| {
        const r = try c.regOr(x.rhs, .rax);
        try enc.cmpImm64(c.b, c.a, r, v);
        return swapCond(cc);
    }
    if (x.lhs != x.rhs and canFoldGpSpill(c, x.rhs)) {
        const l = try c.regOr(x.lhs, .rax);
        const addr = c.spillAddr(c.loc[x.rhs].val);
        try enc.cmpBase64(c.b, c.a, l, addr.base, addr.disp);
        return cc;
    }
    if (x.lhs != x.rhs and canFoldGpSpill(c, x.lhs)) {
        const r = try c.regOr(x.rhs, .rax);
        const addr = c.spillAddr(c.loc[x.lhs].val);
        try enc.cmpMemBase64(c.b, c.a, addr.base, addr.disp, r);
        return cc;
    }
    const l = try c.regOr(x.lhs, .rax);
    const r = if (x.lhs == x.rhs) l else try c.regOr(x.rhs, .r10);
    try enc.cmpReg64(c.b, c.a, l, r);
    return cc;
}

/// Lowers `cc ? t_val : f_val` after RFLAGS are already set for `cc`.
/// Always keeps `f_val` in `dst` (`s.b`) and `t_val` in `src` (`s.a`) so `cmovcc` preserves `.choose` order.
fn emitCmov(c: *Lower, cc: Cond, dst: Loc, ty: ssa.IrType, t_val: u32, f_val: u32) CodegenError!Reg {
    assert(!c.strict);
    const target: Reg = if (ty != .u16 and isGpReg(dst)) reg(dst) else .rax;
    const t_loc = c.loc[t_val];
    const f_loc = c.loc[f_val];
    if (isGpReg(f_loc) and reg(f_loc) == target) {
        const src = try c.regOrNoFlags(t_val, .r10);
        try enc.cmovReg64(c.b, c.a, cc, target, src);
        return target;
    }
    if (isGpReg(t_loc) and reg(t_loc) == target) {
        try enc.movReg64(c.b, c.a, .r10, target);
        try c.readNoFlags(f_val, target);
        try enc.cmovReg64(c.b, c.a, cc, target, .r10);
        return target;
    }
    try c.readNoFlags(f_val, target);
    const src = try c.regOrNoFlags(t_val, .r10);
    try enc.cmovReg64(c.b, c.a, cc, target, src);
    return target;
}

fn emitShift(c: *Lower, i: usize, x: ssa.Inst, narrow32_src: ?u32) CodegenError!Reg {
    const a = c.a;
    const b = c.b;
    const dst = c.loc[i];
    var op = x.op;
    var lhs_id = x.lhs;
    var rhs_id = x.rhs;
    var narrow32 = false;
    if (narrow32_src) |src_id| {
        assert(!c.strict and x.ty != .u16);
        narrow32 = true;
        const src_inst = c.f.insts.get(src_id);
        if (x.op == .bit_and) {
            assert(src_inst.op == .shl);
            op = .shl;
            lhs_id = src_inst.lhs;
            rhs_id = src_inst.rhs;
        } else {
            assert(x.op == .lsr and src_inst.op == .bit_and);
            lhs_id = zeroExtendMask(c, src_inst.lhs, src_inst.rhs).?.src;
        }
    } else if (!c.strict and x.op == .lsr and x.ty != .u16 and
        inLow32(c.f, x.lhs) and shiftCountFits32(c.f, x.rhs) and
        !(c.f.insts.items(.op)[x.rhs] == .const_u64 and (c.f.constValueAt(x.rhs) & 63) == 0))
    {
        narrow32 = true;
    }
    // `scalar.signed` sign-extends a `.u16` left operand in rax, even when the shift result is wider.
    const needs_sext = op == .asr and c.f.insts.items(.ty)[lhs_id] == .u16;
    const target: Reg = if (!c.strict and x.ty != .u16 and !needs_sext and isGpReg(dst)) reg(dst) else .rax;
    const mask: u8 = if (x.ty == .u16) 15 else 63;
    assert(op != .ror32 or x.ty == .u64);
    assert(!needs_sext or target == .rax);
    if (c.f.insts.items(.op)[rhs_id] == .const_u64) {
        const k: u8 = @intCast(c.f.constValueAt(rhs_id) & mask);
        if (!c.strict and c.cpu.bmi2 and x.ty != .u16 and (op == .ror or op == .ror32) and
            (k != 0 or op == .ror32))
        {
            // Load spilled operands into scratch `r10` so `rorx` does not clobber the cached reload.
            const src = try c.regOr(lhs_id, if (c.loc[lhs_id].tag == .spill) .r10 else target);
            if (op == .ror)
                try enc.rorxImm64(b, a, target, src, k)
            else
                try enc.rorxImm32(b, a, target, src, k);
            return target;
        }
        try c.read(lhs_id, target);
        if (op == .asr) try scalar.signed(c, x);
        // A rotation of the low half still clears the other.
        if (k == 0 and op != .ror32) return target;
        if (narrow32) {
            assert(k >= 1 and k <= 31);
            switch (op) {
                .shl => try enc.shlImm32(b, a, target, k),
                .lsr => try enc.shrImm32(b, a, target, k),
                else => unreachable,
            }
            return target;
        }
        switch (op) {
            .shl => try enc.shlImm64(b, a, target, k),
            .lsr => try enc.shrImm64(b, a, target, k),
            .asr => try enc.sarImm64(b, a, target, k),
            .ror => try enc.rorImm64(b, a, target, k),
            .ror32 => try enc.rorImm32(b, a, target, k),
            else => unreachable,
        }
        return target;
    }
    if (!c.strict and c.cpu.bmi2 and x.ty != .u16 and !needs_sext and
        (op == .shl or op == .lsr or op == .asr))
    {
        const lhs_reg = try c.regOr(lhs_id, .r10);
        const rhs_reg = try c.regOr(rhs_id, .r11);
        if (narrow32) {
            switch (op) {
                .shl => try enc.shlxReg32(b, a, target, lhs_reg, rhs_reg),
                .lsr => try enc.shrxReg32(b, a, target, lhs_reg, rhs_reg),
                else => unreachable,
            }
            return target;
        }
        switch (op) {
            .shl => try enc.shlxReg64(b, a, target, lhs_reg, rhs_reg),
            .lsr => try enc.shrxReg64(b, a, target, lhs_reg, rhs_reg),
            .asr => try enc.sarxReg64(b, a, target, lhs_reg, rhs_reg),
            else => unreachable,
        }
        return target;
    }
    if (!c.strict) {
        // Read the shift count into rcx first so writing `target` cannot overwrite it.
        try c.read(rhs_id, .rcx);
        try c.read(lhs_id, target);
        if (op == .asr) try scalar.signed(c, x);
        if (mask == 15) try enc.andImm64(b, a, .rcx, 15);
        if (narrow32) {
            switch (op) {
                .shl => try enc.shlCl32(b, a, target),
                .lsr => try enc.shrCl32(b, a, target),
                else => unreachable,
            }
            return target;
        }
        switch (op) {
            .shl => try enc.shlCl64(b, a, target),
            .lsr => try enc.shrCl64(b, a, target),
            .asr => try enc.sarCl64(b, a, target),
            .ror => try enc.rorCl64(b, a, target),
            .ror32 => try enc.rorCl32(b, a, target),
            else => unreachable,
        }
        return target;
    }
    try c.read(lhs_id, .rax);
    if (op == .asr) try scalar.signed(c, x);
    try c.read(rhs_id, .r10);
    // Each stage skips precisely one four-byte REX.W C1 instruction.
    for ([_]u8{ 1, 2, 4, 8, 16, 32 }) |bit| {
        try enc.movReg64(b, a, .r11, .r10);
        try enc.andImm64(b, a, .r11, bit);
        try enc.testReg64(b, a, .r11, .r11);
        try enc.jccRel8(b, a, .e, 4);
        switch (op) {
            .shl => try enc.shlImm64(b, a, .rax, bit),
            .lsr => try enc.shrImm64(b, a, .rax, bit),
            .asr => try enc.sarImm64(b, a, .rax, bit),
            else => unreachable,
        }
    }
    return .rax;
}

const TwoLeaScales = struct { first: enc.Scale, second: enc.Scale };

fn twoLeaGepScales(stride: u64) ?TwoLeaScales {
    return switch (stride) {
        3 => .{ .first = .x2, .second = .x1 },
        5 => .{ .first = .x4, .second = .x1 },
        6 => .{ .first = .x2, .second = .x2 },
        9 => .{ .first = .x8, .second = .x1 },
        10 => .{ .first = .x4, .second = .x2 },
        12 => .{ .first = .x2, .second = .x4 },
        16 => .{ .first = .x1, .second = .x8 },
        18 => .{ .first = .x8, .second = .x2 },
        20 => .{ .first = .x4, .second = .x4 },
        24 => .{ .first = .x2, .second = .x8 },
        36 => .{ .first = .x8, .second = .x4 },
        40 => .{ .first = .x4, .second = .x8 },
        72 => .{ .first = .x8, .second = .x8 },
        else => null,
    };
}

fn emitMul(c: *Lower, dst: Loc, x: ssa.Inst, narrow32: bool) CodegenError!Reg {
    const a = c.a;
    const b = c.b;
    const direct = !c.strict and x.ty != .u16;
    assert(!narrow32 or direct);
    var lhs = x.lhs;
    var rhs = x.rhs;
    var mul_imm = if (narrow32) immTrunc32(c.f, rhs) else imm32(c.f, rhs);
    if (mul_imm == null) {
        if (if (narrow32) immTrunc32(c.f, lhs) else imm32(c.f, lhs)) |v| {
            mem.swap(u32, &lhs, &rhs);
            mul_imm = v;
        }
    }
    const target: Reg = if (direct and dst.tag == .reg) reg(dst) else .rax;
    if (mul_imm) |v| {
        const src = try c.regOr(lhs, target);
        if (direct) {
            if (v == -1) {
                if (target != src) {
                    if (narrow32)
                        try enc.movReg32(b, a, target, src)
                    else
                        try enc.movReg64(b, a, target, src);
                }
                if (narrow32)
                    try enc.neg32(b, a, target)
                else
                    try enc.neg64(b, a, target);
                return target;
            }
            if (v > 0) {
                const uv: u32 = @intCast(v);
                const shift: u8 = @ctz(uv);
                const odd = uv >> @intCast(shift);
                const lea_scale: ?enc.Scale = switch (odd) {
                    3 => .x2,
                    5 => .x4,
                    9 => .x8,
                    else => null,
                };
                if (lea_scale) |s| {
                    if (narrow32) {
                        try enc.leaIndexed32(b, a, target, src, src, s, 0);
                        if (shift != 0) try enc.shlImm32(b, a, target, shift);
                    } else {
                        try enc.leaIndexed64(b, a, target, src, src, s, 0);
                        if (shift != 0) try enc.shlImm64(b, a, target, shift);
                    }
                    return target;
                }
                const two_lea: ?[2]enc.Scale = switch (uv) {
                    15 => .{ .x2, .x4 },
                    25 => .{ .x4, .x4 },
                    27 => .{ .x2, .x8 },
                    45 => .{ .x4, .x8 },
                    81 => .{ .x8, .x8 },
                    else => null,
                };
                if (two_lea) |scales| {
                    if (narrow32) {
                        try enc.leaIndexed32(b, a, target, src, src, scales[0], 0);
                        try enc.leaIndexed32(b, a, target, target, target, scales[1], 0);
                    } else {
                        try enc.leaIndexed64(b, a, target, src, src, scales[0], 0);
                        try enc.leaIndexed64(b, a, target, target, target, scales[1], 0);
                    }
                    return target;
                }
            }
        }
        if (narrow32)
            try enc.imulImm32(b, a, target, src, v)
        else
            try enc.imulImm64(b, a, target, src, v);
        return target;
    }
    if (direct and dst.tag == .reg and c.loc[rhs].tag == .reg and c.loc[rhs].val == dst.val and
        !(c.loc[lhs].tag == .reg and c.loc[lhs].val == dst.val))
    {
        mem.swap(u32, &lhs, &rhs);
    }
    try c.read(lhs, target);
    const rhs_reg = try c.regOr(rhs, .r10);
    if (narrow32)
        try enc.imulReg32(b, a, target, rhs_reg)
    else
        try enc.imulReg64(b, a, target, rhs_reg);
    return target;
}

const DivMagic = struct { multiplier: u64, shift: u6, add: bool };

/// Granlund-Montgomery multiplier and shift for exact 64-bit integer division by non-power-of-two `d >= 3`.
fn divMagic(d: u64, comptime signed: bool) DivMagic {
    assert(d >= 3 and !math.isPowerOfTwo(d));
    const log: u6 = @intCast(63 - @clz(d));
    const k: u6 = log - @as(u6, @intFromBool(signed));
    const scale = @as(u128, 1) << (64 + @as(u7, k));
    const q = scale / d;
    const rest: u64 = @intCast(scale - q * d);
    if (d - rest <= @as(u64, 1) << log) return .{ .multiplier = @intCast(q + 1), .shift = k, .add = false };
    return .{
        .multiplier = @truncate(2 * q + @as(u128, @intFromBool(rest >= d - rest)) + 1),
        .shift = log,
        .add = true,
    };
}

/// Lowers native 64-bit constant `udiv`/`urem`/`sdiv` (non-zero divisor) to shifts, masks, or wide multiply.
fn emitConstDiv(c: *Lower, dst: Loc, x: ssa.Inst) CodegenError!?Reg {
    if (c.strict or x.ty == .u16 or c.f.insts.items(.ty)[x.lhs] == .u16) return null;
    if (c.f.insts.items(.op)[x.rhs] != .const_u64) return null;
    const d = c.f.constValueAt(x.rhs);
    if (d == 0) return null;
    const a = c.a;
    const b = c.b;
    const target: Reg = if (isGpReg(dst)) reg(dst) else .rax;
    if (d == 1) {
        try c.read(x.lhs, target);
        // Emit a 1-cycle ALU op so regalloc validation sees a produced `.temp` value.
        if (x.op == .urem)
            try enc.andImm32(b, a, target, 0)
        else
            try enc.orImm64(b, a, target, 0);
        return target;
    }
    if (x.op == .udiv or x.op == .urem) {
        if (math.isPowerOfTwo(d)) {
            if (x.op == .udiv) {
                try c.read(x.lhs, target);
                try enc.shrImm64(b, a, target, @intCast(@ctz(d)));
                return target;
            }
            const mask = d - 1;
            const const_lhs = c.f.insts.items(.op)[x.lhs] == .const_u64;
            if (!const_lhs and (mask == 0xff or mask == 0xffff or mask == 0xffff_ffff)) {
                const src = try c.regOr(x.lhs, target);
                switch (mask) {
                    0xff => try enc.movzx8(b, a, target, src),
                    0xffff => try enc.movzx16(b, a, target, src),
                    0xffff_ffff => try enc.movReg32(b, a, target, src),
                    else => unreachable,
                }
                return target;
            }
            try c.read(x.lhs, target);
            if (mask <= 0xffff_ffff) {
                try enc.andImm32(b, a, target, @bitCast(@as(u32, @intCast(mask))));
            } else {
                try enc.movImm64(b, a, .r10, mask);
                try enc.andReg64(b, a, target, .r10);
            }
            return target;
        }
        const m = divMagic(d, false);
        try c.read(x.lhs, .rax);
        if (m.add or x.op == .urem) try enc.movReg64(b, a, .r11, .rax);
        try enc.movImmAuto(b, a, .r10, m.multiplier);
        try enc.mulReg64(b, a, .r10);
        if (m.add) {
            // `high + ((x - high) >> 1)` via `neg + add` to stay order-independent with `r11` intact for `urem`.
            try enc.movReg64(b, a, .rax, .rdx);
            try enc.neg64(b, a, .rax);
            try enc.addReg64(b, a, .rax, .r11);
            try enc.shrImm64(b, a, .rax, 1);
            try enc.addReg64(b, a, .rdx, .rax);
        }
        if (m.shift != 0) try enc.shrImm64(b, a, .rdx, m.shift);
        if (x.op == .udiv) return .rdx;
        // `x - q * d == x + q * (-d) (mod 2^64)`.
        try enc.movImmAuto(b, a, .r10, 0 -% d);
        try enc.imulReg64(b, a, .r10, .rdx);
        try enc.addReg64(b, a, .r10, .r11);
        return .r10;
    }
    assert(x.op == .sdiv);
    if (d == math.maxInt(u64)) {
        // Wraps `MIN / -1 == MIN`, matching SSA/ARM semantics without faulting.
        try c.read(x.lhs, target);
        try enc.neg64(b, a, target);
        return target;
    }
    const negative = (d >> 63) != 0;
    const mag: u64 = if (negative) 0 -% d else d;
    if (math.isPowerOfTwo(mag)) {
        const k: u8 = @intCast(@ctz(mag));
        try c.read(x.lhs, .rax);
        try enc.movReg64(b, a, .r10, .rax);
        if (k == 1) {
            try enc.shrImm64(b, a, .r10, 63);
        } else {
            try enc.sarImm64(b, a, .r10, 63);
            try enc.shrImm64(b, a, .r10, 64 - k);
        }
        try enc.addReg64(b, a, .rax, .r10);
        try enc.sarImm64(b, a, .rax, k);
        if (negative) try enc.neg64(b, a, .rax);
        return .rax;
    }
    const m = divMagic(mag, true);
    try c.read(x.lhs, .rax);
    try enc.movReg64(b, a, .r11, .rax);
    try enc.movImmAuto(b, a, .r10, m.multiplier);
    try enc.imulWideReg64(b, a, .r10);
    if (m.add) try enc.addReg64(b, a, .rdx, .r11);
    if (m.shift != 0) try enc.sarImm64(b, a, .rdx, m.shift);
    try enc.shrImm64(b, a, .r11, 63);
    try enc.addReg64(b, a, .rdx, .r11);
    if (negative) try enc.neg64(b, a, .rdx);
    return .rdx;
}

/// Lowers remaining scalar integer ops; writes directly into `c.loc[i]` in native mode when safe,
/// otherwise stages through scratch registers (`rax`/`r10`/`r11`) and returns the result register.
fn instruction(c: *Lower, i: usize, x: ssa.Inst) CodegenError!Reg {
    const a = c.a;
    const b = c.b;
    switch (x.op) {
        .const_u64 => {
            try enc.movImmAuto(b, a, .rax, c.f.constValueAt(i));
            return .rax;
        },
        .copy => {
            try c.read(x.lhs, .rax);
            return .rax;
        },
        .shl, .lsr, .asr => return emitShift(c, i, x, null),
        .ror, .ror32 => return if (c.strict) error.UnsupportedOp else emitShift(c, i, x, null),
        .mul, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .select, .gep => {},
        .udiv, .sdiv, .urem, .umulh, .smulh => if (c.strict) return error.UnsupportedOp,
        else => return error.UnsupportedOp,
    }
    const dst = c.loc[i];
    const direct = !c.strict and x.ty != .u16;
    if (x.op == .mul and !c.strict) return emitMul(c, dst, x, false);
    if ((x.op == .udiv or x.op == .urem or x.op == .sdiv) and !c.strict) {
        if (try emitConstDiv(c, dst, x)) |r| return r;
    }
    if (x.op == .select and !c.strict) {
        const cr = try c.regOr(x.lhs, .rax);
        try enc.testReg64(b, a, cr, cr);
        return emitCmov(c, .ne, dst, x.ty, x.rhs, x.aux);
    }
    if (x.op == .gep and direct) {
        const target: Reg = if (dst.tag == .reg) reg(dst) else .rax;
        const idx = try c.regOr(x.rhs, .r11);
        const scale: ?enc.Scale = switch (x.aux) {
            1 => .x1,
            2 => .x2,
            4 => .x4,
            8 => .x8,
            else => null,
        };
        if (scale) |s| {
            const resolved = try resolveIndexedBase(c, x.lhs, 0, true, 0);
            try enc.leaIndexed64(b, a, target, resolved.base, idx, s, resolved.disp);
            return target;
        }
        const base = try c.regOr(x.lhs, .r10);
        if (twoLeaGepScales(x.aux)) |pair| {
            try enc.leaIndexed64(b, a, .r11, idx, idx, pair.first, 0);
            try enc.leaIndexed64(b, a, target, base, .r11, pair.second, 0);
            return target;
        }
        if (math.cast(i32, x.aux)) |k| {
            try enc.imulImm64(b, a, .r11, idx, k);
            try enc.leaIndexed64(b, a, target, base, .r11, .x1, 0);
            return target;
        }
        // Stride > maxInt(i32): split as 2 * (aux >> 1) + (aux & 1) in rax so `idx`
        // (which may live in scratch r11 when spilled) stays intact and imulImm64
        // preserves .arith index-operand ordering.
        const half: i32 = @intCast(x.aux >> 1);
        try enc.imulImm64(b, a, .rax, idx, half);
        if (x.aux & 1 == 0) {
            try enc.leaIndexed64(b, a, target, base, .rax, .x2, 0);
        } else {
            try enc.shlImm64(b, a, .rax, 1);
            try enc.addReg64(b, a, .rax, idx);
            try enc.leaIndexed64(b, a, target, base, .rax, .x1, 0);
        }
        return target;
    }
    try c.read(x.lhs, .rax);
    try c.read(x.rhs, .r10);
    try scalar.signed(c, x);
    switch (x.op) {
        .mul => try enc.imulReg64(b, a, .rax, .r10),

        .gep => {
            if (x.aux != 1) {
                try enc.movImm32(b, a, .r11, x.aux);
                try enc.imulReg64(b, a, .r10, .r11);
            }
            try enc.addReg64(b, a, .rax, .r10);
        },
        .smulh => {
            try enc.imulWideReg64(b, a, .r10);
            try enc.movReg64(b, a, .rax, .rdx);
        },
        .umulh => {
            if (x.ty == .u16) {
                try enc.imulReg64(b, a, .rax, .r10);
                try enc.shrImm64(b, a, .rax, 16);
                return .rax;
            }
            try enc.mulReg64(b, a, .r10);
            try enc.movReg64(b, a, .rax, .rdx);
        },
        .udiv, .urem => {
            try enc.xorReg32(b, a, .rdx, .rdx);
            try enc.divReg64(b, a, .r10);
            if (x.op == .urem) try enc.movReg64(b, a, .rax, .rdx);
        },
        .sdiv => {
            // Arm SDIV wraps MIN / -1. IDIV would fault on that pair.
            try enc.movImmAuto(b, a, .r11, math.maxInt(u64));
            try enc.cmpReg64(b, a, .r10, .r11);
            try enc.jccRel32(b, a, .ne, 0);
            const divide = b.items.len;
            try enc.neg64(b, a, .rax);
            try enc.jmpRel32(b, a, 0);
            const done = b.items.len;
            try patch(b, divide, done);
            try enc.cqo(b, a);
            try enc.idivReg64(b, a, .r10);
            try patch(b, done, b.items.len);
        },
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {
            const cc = condition(x.op).?;
            try enc.cmpReg64(b, a, .rax, .r10);
            try enc.movImm32(b, a, .rax, 1);
            try enc.jccRel8(b, a, cc, 5);
            try enc.movImm32(b, a, .rax, 0);
        },
        .select => {
            try c.read(x.aux, .r11);
            try enc.testReg64(b, a, .rax, .rax);
            try enc.jccRel8(b, a, .ne, 5);
            try enc.movReg64(b, a, .rax, .r11);
            try enc.jmpRel8(b, a, 3);
            try enc.movReg64(b, a, .rax, .r10);
        },
        else => unreachable,
    }
    return .rax;
}

/// Whether the instruction that ends with the disp32 after `before` reads eight bytes there: a `mov` into any
/// register, a call or a jump. Another would take the slot of an import for the import.
pub fn readsSlot(before: []const u8) bool {
    if (before.len >= 2 and before[before.len - 2] == 0xFF) {
        return before[before.len - 1] == 0x15 or before[before.len - 1] == 0x25;
    }
    if (before.len < 3) return false;
    const last = before[before.len - 3 ..];
    return last[0] & 0xF8 == 0x48 and last[1] == 0x8B and last[2] & 0xC7 == 0x05;
}

const BitCount = @import("../ir/opt.zig").BitCount;
const SwapWidth = enum { w16, w32, w64 };
/// What an instruction becomes that is not what its operation says.
const Scan = union(enum) { ordinary, dead, count: BitCount.Count, swap: struct { width: SwapWidth, src: u32 } };

pub const CpuFeatures = @import("../cpu_features.zig").CpuFeatures;

/// Finds bit counts answered by BSF/BSR (baseline), POPCNT/TZCNT/LZCNT (when `cpu` has them), and BSWAP/ROR16.
fn countBits(a: Allocator, original: *const ssa.Function, lowered: *?ssa.Function, cpu: CpuFeatures) ![]Scan {
    const source = if (lowered.*) |*l| l else original;
    const p = BitCount.init(source);
    var scans: []Scan = &.{};
    for (p.ops, 0..) |op, i| {
        const scan: Scan = switch (op) {
            .lsr => if (p.count(@intCast(i))) |found|
                if (found.kind == .ones and !cpu.popcnt) continue else .{ .count = found }
            else
                continue,
            .bit_or, .bit_and => if (p.reverseBytes(@intCast(i), u64)) |src|
                .{ .swap = .{ .width = .w64, .src = src } }
            else if (p.reverseBytes(@intCast(i), u32)) |src|
                .{ .swap = .{ .width = .w32, .src = src } }
            else if (p.reverseBytes(@intCast(i), u16)) |src|
                .{ .swap = .{ .width = .w16, .src = src } }
            else
                continue,
            else => continue,
        };
        // A mask of the low word around a swap of it has nothing to add.
        if (op == .bit_and and scans.len != 0 and (scans[p.l[i]] == .swap or scans[p.r[i]] == .swap)) continue;
        if (scans.len == 0) {
            scans = try a.alloc(Scan, p.ops.len);
            @memset(scans, .ordinary);
            if (lowered.* == null) lowered.* = try original.clone(a);
        }
        scans[i] = scan;
        const src = switch (scan) {
            .count => |x| x.src,
            .swap => |x| x.src,
            .ordinary, .dead => unreachable,
        };
        lowered.*.?.insts.set(i, .{ .op = .copy, .ty = source.insts.items(.ty)[i], .lhs = src });
    }
    if (scans.len != 0) {
        const l = &lowered.*.?;
        const counts = try @import("vector_homes.zig").useCounts(a, l);
        BitCount.markDead(l, scans, counts);
        for (scans, 0..) |scan, j| {
            if (scan == .dead) l.insts.set(j, .{ .op = .nop, .ty = .void });
        }
    }
    return scans;
}

/// What stands for the count of zero before the last step. BSR gives the place of the first one: `width - 1 - place` is `place
/// ^ (width - 1)`, and so is `width` from `2 * width - 1`.
fn countOfZero(x: BitCount.Count) u32 {
    const width: u32 = if (x.wide) 64 else 32;
    return if (x.kind == .trailing) width else 2 * width - 1;
}

fn directCount(cpu: CpuFeatures, x: BitCount.Count) bool {
    return switch (x.kind) {
        .ones => cpu.popcnt,
        .trailing => cpu.bmi1,
        .leading => cpu.lzcnt,
    };
}

/// Uses POPCNT/TZCNT/LZCNT when `c.cpu` has them; otherwise falls back to BSF/BSR + CMOVE.
/// Writes directly into `dst` when it is a GP register, avoiding an `rax` bounce.
fn emitCount(c: *Lower, x: BitCount.Count, dst: Loc) CodegenError!Reg {
    const b = c.b;
    const a = c.a;
    const width: u8 = if (x.wide) 64 else 32;
    const target: Reg = if (!c.strict and isGpReg(dst)) reg(dst) else .rax;
    const src = try c.regOr(x.src, target);
    if (directCount(c.cpu, x)) {
        switch (x.kind) {
            .ones => if (x.wide) try enc.popcntReg64(b, a, target, src) else try enc.popcntReg32(b, a, target, src),
            .trailing => if (x.wide) try enc.tzcntReg64(b, a, target, src) else try enc.tzcntReg32(b, a, target, src),
            .leading => if (x.wide) try enc.lzcntReg64(b, a, target, src) else try enc.lzcntReg32(b, a, target, src),
        }
        return target;
    }
    const last = x.kind == .trailing;
    try enc.movImm32(b, a, .r10, countOfZero(x));
    if (x.wide) {
        if (last) try enc.bsfReg64(b, a, target, src) else try enc.bsrReg64(b, a, target, src);
    } else if (last) try enc.bsfReg32(b, a, target, src) else try enc.bsrReg32(b, a, target, src);

    try enc.cmovReg64(b, a, .e, target, .r10);
    if (!last) try enc.xorImm64(b, a, target, width - 1);
    return target;
}

const Bytes = ArrayListUnmanaged(u8);
const Relocation = image.Relocation;
const patch = image.patch;

fn compileFunction(
    a: Allocator,
    f: *const ssa.Function,
    mode: CodegenMode,
    cpu: CpuFeatures,
    callee_clobbers: ?[]const u32,
    callee_fp_clobbers: ?[]const u16,
    opts: image.CompileOpts,
    result: *image.FunctionCode,
    trace: ?*@import("../ir/explain.zig").Trace,
) CodegenError!u32 {
    assert(!opts.allow_nonleaf_r15 or !mode.isSfi());
    if (f.machine) |m| {
        if (mode.isSfi()) return error.UnsupportedOp;
        try result.bytes.appendSlice(a, m.code);
        for (m.refs) |r| try result.refs.append(a, switch (r.kind) {
            .call => |id| .{ .call = .{ .word_idx = r.at, .callee = id } },
            .function => |id| .{ .function = .{ .word_idx = r.at, .target_fn = id, .rd = 0 } },
            .rodata => |at| .{ .data = .{ .word_idx = r.at, .rodata_offset = at, .rd = 0 } },
            .global => |at| .{ .global = .{ .word_idx = r.at, .target = .{ .global = at }, .rd = 0 } },
            .external => |id| .{ .external = .{ .word_idx = r.at, .sym_id = id, .rd = 0 } },
            // `Machine.fields` has them.
            .thread => return error.UnsupportedOp,
        });
        return m.frame;
    }
    var scratch = heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const tmp = scratch.allocator();
    const vector_homes = @import("vector_homes.zig");
    const avx2_pair = @import("x86_64/avx2_pair.zig");
    const x86_vecs = @import("x86_64/vector_registers.zig");
    const opt = @import("../ir/opt.zig");
    const fn_target = f.convention.target(if (mode == .native_windows) .win64 else .sysv);
    const use_avx512_regs = !mode.isSfi() and cpu.avx and cpu.avx512f and cpu.avx512vl;
    const vec_bank = if (use_avx512_regs)
        (if (fn_target == .win64) x86_vecs.win64_avx512 else x86_vecs.sysv_avx512)
    else
        (if (fn_target == .win64) x86_vecs.win64 else x86_vecs.sysv);
    var ref_sites = common.RefSites.init(f);
    var mapped: ?ssa.Function = null;
    if (!mode.isSfi() and opts.build_local_opt and opt.mayMap(f) and opt.canDeferMap(f)) {
        if (ref_sites.has_refs) {
            const tagged = try ref_sites.tag(tmp, f);
            mapped = opt.mapFunc(tmp, tmp, &tagged) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.SilentChange,
                error.BrokenFunction,
                error.No,
                error.InvalidRewrite,
                => return error.WrongAllocation,
            };
            if (mapped != null) try ref_sites.extract(tmp, &mapped.?);
        } else {
            mapped = opt.mapFunc(tmp, tmp, f) catch |err| switch (err) {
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
    const f_mapped = if (mapped) |*m_fn| m_fn else f;
    var build_opt: ?ssa.Function = null;
    if (!mode.isSfi() and opts.build_local_opt and f_mapped.insts.len != 0 and f_mapped.blocks.items.len != 0) {
        var copy = if (ref_sites.has_refs) try ref_sites.tag(tmp, f_mapped) else try f_mapped.clone(tmp);
        try opt.optimizeBuildFunc(tmp, &copy, tmp, trace);
        if (ref_sites.has_refs) try ref_sites.extract(tmp, &copy);
        build_opt = copy;
    }
    const f_opt = if (build_opt) |*o_fn| o_fn else f_mapped;
    var colored: ?ssa.Function = null;
    if (!mode.isSfi() and
        opts.build_local_opt and
        opt.passes.runs(.stack_coloring) and
        opt.stackColoringHasCandidates(f_opt))
    {
        const seq = try ref_sites.snapshot(tmp, f_opt);
        var copy = try f_opt.clone(tmp);
        if (try opt.stackColoringFunc(tmp, &copy, opts.module, &.{}, tmp)) {
            try ref_sites.restoreOrder(tmp, seq, &copy);
            if (trace) |t| try t.record(&copy, "stack_coloring");
            colored = copy;
        }
    }
    const f_ready = if (colored) |*c_fn| c_fn else f_opt;
    var loops = if (!mode.isSfi()) try opt.lowerLoops(tmp, f_ready) else null;
    if (loops != null and ref_sites.has_refs) {
        const tagged = try ref_sites.tag(tmp, f_ready);
        loops = (try opt.lowerLoops(tmp, &tagged)).?;
        try ref_sites.extract(tmp, &loops.?);
    }
    const looped = if (loops) |*l| l else f_ready;
    var masked = if (!mode.isSfi()) try @import("x86_64/vec_masks.zig").lower(tmp, looped) else null;
    const pre_homes = if (masked) |*m| m else looped;
    var homes = if (!mode.isSfi() and cpu.avx and cpu.avx2)
        try avx2_pair.lower(tmp, pre_homes, cpu) orelse try vector_homes.lower(tmp, pre_homes)
    else
        try vector_homes.lower(tmp, pre_homes);
    if (homes) |*h| {
        const masks = callee_clobbers orelse &.{};
        if (!mode.isSfi() and opt.passes.runs(.late_constants)) {
            if (try vector_homes.constants(tmp, tmp, h, masks)) |moved| h.* = moved;
        }
        if (!mode.isSfi() and opt.passes.runs(.vector_splits)) {
            if (try vector_homes.splitFor(vec_bank, tmp, tmp, h, masks)) |parted| h.* = parted;
        }
        const seq = try ref_sites.snapshot(tmp, looped);
        try ref_sites.restoreOrder(tmp, seq, h);
    }
    var c = Lower{
        .a = a,
        .tmp = tmp,
        .b = &result.bytes,
        .orig = f,
        .f = if (homes) |*h| h else pre_homes,
        .ref_sites = ref_sites,
        .mode = mode,
        .cpu = if (mode.isSfi()) .{} else cpu,
        .strict = mode.isSfi(),
        .callee_clobbers = callee_clobbers,
        .callee_fp_clobbers = callee_fp_clobbers,
        .split_cold = opts.split_cold and !mode.isSfi(),
        .allow_nonleaf_r15 = opts.allow_nonleaf_r15 and !mode.isSfi(),
        .refs = &result.refs,
        .landings = &result.landings,
        .split_branches = &result.split_branches,
    };
    var lowered: ?ssa.Function = null;
    if (!c.strict) {
        const pre_arith_seq = try c.ref_sites.snapshot(c.tmp, c.f);
        try @import("rotations.zig").lower(c.tmp, c.f, &lowered);
        try @import("low_parts.zig").lower(c.tmp, c.f, &lowered);
        try @import("carries.zig").lower(c.tmp, c.f, &lowered);
        if (lowered) |*l| {
            try c.ref_sites.restoreOrder(c.tmp, pre_arith_seq, l);
        }
        const pre_join = if (lowered) |*l| l else c.f;
        var joined: ?ssa.Function = null;
        try opt.joined_branches.lower(c.tmp, pre_join, &joined, .collapsed_only);
        if (joined != null) {
            if (c.ref_sites.has_refs) {
                const tagged = try c.ref_sites.tag(c.tmp, pre_join);
                var tagged_joined: ?ssa.Function = null;
                try opt.joined_branches.lower(c.tmp, &tagged, &tagged_joined, .collapsed_only);
                joined = tagged_joined.?;
                try c.ref_sites.extract(c.tmp, &joined.?);
            }
            lowered = joined;
        }
        c.counts = try countBits(c.tmp, c.f, &lowered, c.cpu);
    }
    if (lowered) |*l| c.f = l;
    if (trace) |t| if (t.enabled and c.f != f) try t.lower(c.f);
    try c.run(trace);
    if (!c.strict) {
        result.unwinding = c.unwinding();
        result.cold_split_offset = c.cold_split_offset;
    }
    return @intCast(c.frame);
}

pub fn compileModule(a: Allocator, m: *const ssa.Module, mode: CodegenMode) CodegenError!CompiledModule {
    return compileStored(a, m, mode, .{}, null);
}

pub fn compileModuleFor(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
) CodegenError!CompiledModule {
    return compileStored(a, m, mode, cpu, null);
}

pub fn compileFullAbi(a: Allocator, m: *const ssa.Module, mode: CodegenMode) CodegenError!CompiledModule {
    try regalloc_check.signatures(m);
    return image.compileFullAbi(a, m, mode, compileFunction);
}

pub fn compileStored(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
    store: ?*native_store.Store,
) CodegenError!CompiledModule {
    return compileStoredWithLayout(a, m, mode, cpu, store, false);
}

pub fn compileStoredWithLayout(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
    store: ?*native_store.Store,
    order_functions: bool,
) CodegenError!CompiledModule {
    return compileStoredWithOptions(a, m, mode, cpu, store, .{ .order_functions = order_functions });
}

pub fn compileStoredWithOptions(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
    store: ?*native_store.Store,
    options: image.BuildOptions,
) CodegenError!CompiledModule {
    try regalloc_check.signatures(m);
    return image.compileWithOptions(a, m, mode, cpu, compileFunction, store, options);
}

const common = @import("common.zig");
const regalloc = @import("regalloc.zig");
const Loc = common.Loc;
const tables = @import("unwind_tables.zig");

fn stackAddOffset(func: *const ssa.Function, v: ssa.ValueId) ?struct { base: ssa.ValueId, disp: i32 } {
    const inst_ops = func.insts.items(.op);
    if (inst_ops[v] != .add or func.insts.items(.ty)[v].byteWidth() != 8) return null;
    const lhs = func.insts.items(.lhs)[v];
    const rhs = func.insts.items(.rhs)[v];
    const pair: [2]ssa.ValueId = if (inst_ops[lhs] == .stack_alloc and inst_ops[rhs] == .const_u64)
        .{ lhs, rhs }
    else if (inst_ops[rhs] == .stack_alloc and inst_ops[lhs] == .const_u64)
        .{ rhs, lhs }
    else
        return null;
    const size = func.insts.items(.lhs)[pair[0]];
    const k = func.constValueAt(pair[1]);
    if (k > size or k > (1 << 28)) return null;
    return .{ .base = pair[0], .disp = @intCast(k) };
}

const AllocMode = enum {
    native,
    native_r15,
    sfi_x86_64_v1_strict,

    pub inline fn isSfi(self: AllocMode) bool {
        return self == .sfi_x86_64_v1_strict;
    }
};

fn ArchConfig(comptime win: bool, comptime bmi2: bool) type {
    return struct {
        pub const CodegenMode = AllocMode;
        pub const CodegenError = @import("x86_64.zig").CodegenError;
        pub const MAX_PARAMS = math.maxInt(u8);
        pub const row = ssa.convention.of(if (win) .win64 else .sysv);
        pub const LINK_REGISTER = false;
        pub const THREAD_LOST: ?u16 = null;

        /// All vector operations except `cas128` use only scratch GPRs (`rax`, `r10`, `r11`).
        pub fn vectorKeepsWords(op: ?ssa.VectorOp) bool {
            return if (op) |x| x != .cas128 else false;
        }

        pub fn savedVector(_: u5) bool {
            return false;
        }

        pub const REMAT_CONSTANTS = true;
        pub const FOLD_EXTERN_CALL = true;

        pub fn canRemat(func: *const ssa.Function, v: ssa.ValueId) bool {
            return switch (func.insts.items(.op)[v]) {
                .const_u64, .global_addr, .str_ptr, .fn_ptr, .extern_addr => true,
                .add => stackAddOffset(func, v) != null,
                else => false,
            };
        }

        pub fn rematCost(func: *const ssa.Function, v: ssa.ValueId) u32 {
            return switch (func.insts.items(.op)[v]) {
                .const_u64 => constMaterializeCost(func.constValueAt(v)),
                else => 1,
            };
        }

        pub fn canFoldConst(func: *const ssa.Function, c: ssa.ValueId, user: u32, is_rhs: bool) bool {
            const val = func.constValueAt(c);
            const x = func.insts.get(user);
            const fits_i32 = math.cast(i32, @as(i64, @bitCast(val))) != null;
            const inst_ops = func.insts.items(.op);
            return switch (x.op) {
                .add, .bit_and, .bit_or, .bit_xor => blk: {
                    const other = inst_ops[if (is_rhs) x.lhs else x.rhs];
                    const mask32 = x.op == .bit_and and x.ty != .u16 and val <= 0xffff_ffff and other != .const_u64;
                    break :blk (fits_i32 or mask32) and
                        other != .stack_alloc and
                        other != .argument_area and
                        (is_rhs or (x.ty != .u16 and other != .const_u64));
                },
                .sub => is_rhs and fits_i32 and inst_ops[x.lhs] != .stack_alloc and inst_ops[x.lhs] != .argument_area,
                .mul => fits_i32 and (is_rhs or inst_ops[x.rhs] != .const_u64),
                .udiv, .urem, .sdiv => is_rhs and val != 0 and x.ty != .u16 and func.insts.items(.ty)[x.lhs] != .u16,
                .shl, .lsr, .asr, .ror, .ror32 => is_rhs,
                .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => blk: {
                    const other_id = if (is_rhs) x.lhs else x.rhs;
                    const u32_cmp = (x.op == .cmp_eq or x.op == .cmp_ne or x.op == .cmp_ult or x.op == .cmp_ule) and
                        val <= 0xffff_ffff and inLow32(func, other_id);
                    break :blk (fits_i32 or u32_cmp) and
                        func.insts.items(.ty)[x.lhs] != .u16 and
                        (is_rhs or inst_ops[x.rhs] != .const_u64);
                },
                .store8, .store16, .store32 => is_rhs,
                .store64 => is_rhs and fits_i32,
                else => false,
            };
        }

        pub fn prefersRegister(_: *const ssa.Function, _: u32, _: []const u32) bool {
            return false;
        }

        pub fn constMaterializeCost(val: u64) u32 {
            return if (val <= 0xffff_ffff) 1 else 2;
        }

        pub fn canRepeat(_: ssa.VectorOp, _: u64) bool {
            return false;
        }

        /// Whether the back end saves live caller-saved registers around calls.
        pub const SAVES = true;
        pub const TWO_ADDRESS = true;
        pub const MAX_FRAME = math.maxInt(u24);

        pub fn guardedFrame(_: @This().CodegenMode) bool {
            return false;
        }

        pub fn validAlignment(al: u32) bool {
            return al <= 4096 and math.isPowerOfTwo(al);
        }

        pub const MAX_REGS = 16;
        pub const ARG_REGS: []const u5 = row.gp;
        pub const RESULT_REGS: []const u5 = row.result_gp;
        // rax, r10, r11 are scratch. rcx and rdx are added in native mode when unused by shifts/div/atomics.
        pub const CALLER_REGS: []const u5 = if (win) &.{ 8, 9 } else &.{ 7, 6, 8, 9 };
        pub const NATIVE_CALLER_REGS: []const u5 = if (win) &.{ 1, 2, 8, 9 } else &.{ 7, 6, 2, 1, 8, 9 };
        const NATIVE_CALLER_RDX: []const u5 = if (win) &.{ 2, 8, 9 } else &.{ 7, 6, 2, 8, 9 };
        const NATIVE_CALLER_RCX: []const u5 = if (win) &.{ 1, 8, 9 } else &.{ 7, 6, 1, 8, 9 };

        pub fn callerRegs(func: *const ssa.Function, mode: @This().CodegenMode) []const u5 {
            if (mode.isSfi()) return CALLER_REGS;
            const use_rdx = check.canUseRdx(func);
            const use_rcx = check.canUseRcx(func, bmi2);
            if (use_rdx and use_rcx) return NATIVE_CALLER_REGS;
            if (use_rdx) return NATIVE_CALLER_RDX;
            if (use_rcx) return NATIVE_CALLER_RCX;
            return CALLER_REGS;
        }

        // Indexed sandbox accesses read r15; non-SFI modules also allocate r15 in non-leaf functions.
        pub const CALLEE_REGS_NATIVE: []const u5 = &.{ 3, 5, 12, 13, 14, 15 };
        const CALLEE_REGS_NATIVE_NO_RBP: []const u5 = &.{ 3, 12, 13, 14, 15 };
        const CALLEE_REGS_NATIVE_NO_R15: []const u5 = &.{ 3, 5, 12, 13, 14 };
        const CALLEE_REGS_NATIVE_BASE: []const u5 = &.{ 3, 12, 13, 14 };
        pub const CALLEE_REGS_SFI: []const u5 = &.{};

        pub fn calleeRegs(func: *const ssa.Function, mode: AllocMode) []const u5 {
            if (mode.isSfi()) return CALLEE_REGS_SFI;
            const use_rbp = check.canUseRbp(func);
            const use_r15 = check.canUseR15(func, mode == .native_r15);
            if (use_rbp and use_r15) return CALLEE_REGS_NATIVE;
            if (use_r15) return CALLEE_REGS_NATIVE_NO_RBP;
            if (use_rbp) return CALLEE_REGS_NATIVE_NO_R15;
            return CALLEE_REGS_NATIVE_BASE;
        }

        // xmm0 and xmm1 are scalar scratch; xmm8 is scratch for SysV quad_lo/quad_hi shuffles.
        pub const FP_CALLER_REGS: []const u5 = if (win)
            &.{ 2, 3, 4, 5 }
        else
            &.{ 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15 };
        pub const FP_CALLEE_REGS_NATIVE: []const u5 = if (win) &.{ 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 } else &.{};

        fn fpArgMask(f: *const ssa.Function, i: usize) u16 {
            const all = f.callArgsOf(i);
            const pair = f.insts.items(.ty)[i].isPair();
            const args = if (pair and all.len != 0) all[1..] else all;
            const tys = f.insts.items(.ty);
            var mask: u16 = 0;
            if (win) {
                for (args[0..@min(args.len, row.gp.len)], 0..) |v, j| {
                    if (tys[v].isFloat()) mask |= @as(u16, 1) << @intCast(j);
                }
            } else {
                var fp_idx: usize = 0;
                for (args) |v| {
                    const ty = tys[v];
                    if (ty == .quad_hi) {
                        mask |= 1 << 8; // `scalar.toHigh` uses xmm8 scratch.
                        if (fp_idx > 0 and fp_idx <= row.fp.len) mask |= @as(u16, 1) << @intCast(fp_idx - 1);
                    } else if ((ty.isFloat() or ty == .quad_lo) and fp_idx < row.fp.len) {
                        mask |= @as(u16, 1) << @intCast(fp_idx);
                        fp_idx += 1;
                    }
                }
            }
            return mask;
        }

        pub fn fpClobbers(f: *const ssa.Function, i: usize, fp_masks: ?[]const u16) u16 {
            const sysv_fp: u16 = @intCast(ssa.convention.of(.sysv).clobbers.fp);
            const win_fp: u16 = @intCast(ssa.convention.of(.win64).clobbers.fp);
            return switch (f.insts.items(.op)[i]) {
                .call => blk: {
                    const conv = f.callConvention(i);
                    const full_fp: u16 = switch (conv) {
                        .sysv => sysv_fp,
                        .win64 => win_fp,
                        .system => if (win and f.convention == .system) win_fp else sysv_fp,
                    };
                    if (conv != .system or f.unwinds(i)) break :blk full_fp;
                    const masks = fp_masks orelse break :blk full_fp;
                    const target = f.insts.items(.aux)[i];
                    if (target >= masks.len) break :blk full_fp;
                    const res_fp = regalloc_check.fpResultMask(f.insts.items(.ty)[i], win);
                    break :blk (masks[target] | fpArgMask(f, i) | res_fp) & full_fp;
                },
                .call_indirect => switch (f.callConvention(i)) {
                    .sysv => sysv_fp,
                    .win64 => win_fp,
                    .system => if (win and f.convention == .system) win_fp else sysv_fp,
                },
                .syscall => sysv_fp,
                .vector => 0x000f,
                .memchr => 0x0003,
                else => 0,
            };
        }

        comptime {
            const saved = ssa.convention.set(CALLEE_REGS_NATIVE);
            if (saved & row.clobbers.gp != 0 or ssa.convention.set(NATIVE_CALLER_REGS) & ~row.clobbers.gp != 0) {
                @compileError("allocator register sets disagree with the calling convention");
            }
            const fp_saved = ssa.convention.set(FP_CALLEE_REGS_NATIVE);
            if (fp_saved & row.clobbers.fp != 0 or ssa.convention.set(FP_CALLER_REGS) & ~row.clobbers.fp != 0) {
                @compileError("allocator FP register sets disagree with the calling convention");
            }
        }
    };
}

const Config = ArchConfig(false, false);
const ConfigBmi2 = ArchConfig(false, true);
const Win = ArchConfig(true, false);
const WinBmi2 = ArchConfig(true, true);

fn register(r: Reg) Loc {
    return .{ .tag = .reg, .val = @backingInt(r) };
}

fn isGpReg(loc: Loc) bool {
    return loc.tag == .reg and loc.val < regalloc_check.FP;
}

fn reg(loc: Loc) Reg {
    return @fromBackingInt(@intCast(loc.val));
}

const check = @import("x86_64/regalloc_decode.zig");
const peephole = @import("x86_64/peephole.zig");
const Edge = check.Emitted.Edge;
const ShrinkWrapPlan = struct {
    fast_block: u32,
    slow_block: u32,
    fast_locs: []Loc,
    prologue_pos: u32 = 0,
};
const JumpTablePlan = struct {
    head: u32,
    scrutinee: u32,
    min_val: u64,
    span: u32,
    default_target: u32,
    exhaustive: bool = false,
    absorbed: []const u32,
    targets: []const u32,
    norm_pos: u32 = 0,
    cmp_pos: u32 = 0,
    lea_pos: u32 = 0,
    jmp_pos: u32 = 0,
    table_pos: u32 = 0,
};
const PairKind = enum(u8) { none, call, ret, member };
const Lower = struct {
    a: Allocator,
    tmp: Allocator,
    b: *Bytes,
    orig: *const ssa.Function,
    f: *const ssa.Function,
    ref_sites: common.RefSites,
    strict: bool,
    mode: CodegenMode,
    cpu: CpuFeatures = .{},
    callee_clobbers: ?[]const u32 = null,
    callee_fp_clobbers: ?[]const u16 = null,
    use_count: []const u32 = &.{},
    single_user: []const u32 = &.{},
    alive: ?*const alive_.Alive = null,
    last_use: []const u32 = &.{},
    counts: []Scan = &.{},
    /// Of the first saved register from RBP, which realigning SP leaves where the unwinder finds it.
    save_base: i32 = 0,
    vector_base: u32 = 0,
    register_save: ?usize = null,
    has_calls: bool = false,
    has_syscall: bool = false,
    has_arg_area: bool = false,
    has_thread: bool = false,
    has_fp: bool = false,
    push_saves: bool = false,
    has_ymm: bool = false,
    ymm_dirty: bool = false,
    block_ymm_dirty: []const bool = &.{},
    refs: *ArrayListUnmanaged(Relocation),
    landings: *ArrayListUnmanaged(common.Landing),
    split_cold: bool = false,
    allow_nonleaf_r15: bool = false,
    cold_split_offset: u32 = 0,
    cold_blocks: []const bool = &.{},
    split_branches: ?*ArrayListUnmanaged(image.SplitBranch) = null,
    loc: []const Loc = &.{},
    edges: ArrayListUnmanaged(Edge) = .empty,
    frame: i32 = 0,
    sub_frame: i32 = 0,
    spill_start: u32 = 0,
    spill_end: u32 = 0,
    alignment: u32 = 16,
    saves: []const u5 = &.{},
    call_saves: []const regalloc.Save = &.{},
    /// Vector registers that the caller keeps and that some call here or allocated home may change.
    vector_saves: u16 = 0,
    /// Promoted 128-bit/256-bit stack slots kept in vector registers (`4..15`, or `4..31` with AVX-512VL).
    vec_regs: []const u5 = &.{},
    /// Fused register-direct pair-call / pair-return fastpath roles (non-empty only when at least one slot is elided).
    pair_kind: []const PairKind = &.{},
    pair_skip: []const u8 = &.{},
    fuel: bool = false,
    real_loc: []const Loc = &.{},
    shrink_wrap: ?ShrinkWrapPlan = null,
    jump_tables: []JumpTablePlan = &.{},
    jt_by_head: []u32 = &.{},
    jt_absorbed: []bool = &.{},

    pub fn vecReg(c: *const Lower, v: u32) ?u5 {
        if (v >= c.vec_regs.len) return null;
        const r = c.vec_regs[v];
        return if (r == 0) null else r;
    }

    fn system(c: *const Lower) ssa.convention.Target {
        return if (c.mode == .native_windows) .win64 else .sysv;
    }

    fn target(c: *const Lower) ssa.convention.Target {
        return c.f.convention.target(c.system());
    }

    fn callRow(c: *const Lower, i: usize) *const ssa.convention.Convention {
        return ssa.convention.of(c.f.callConvention(i).target(c.system()));
    }

    fn row(c: *const Lower) *const ssa.convention.Convention {
        return ssa.convention.of(c.target());
    }

    /// Fallback BSF/BSR counts read their zero-input constant; native `cmp` zeroes its result register before `setcc`.
    fn ownConstant(c: *const Lower, machine: *const Selected, i: usize) ?u64 {
        if (c.counts.len != 0 and c.counts[i] == .count and !directCount(c.cpu, c.counts[i].count)) {
            return countOfZero(c.counts[i].count);
        }
        if (!c.strict and (condition(c.f.insts.items(.op)[i]) != null or machine.threeWayAt(i).kind != .none)) {
            return 0;
        }
        if (!c.strict) {
            if (machine.overflowAt(i)) |ovf| if (ovf.materialize) return 0;
        }
        return null;
    }

    fn plan(c: *Lower) !void {
        for (c.f.insts.items(.op), 0..) |op, i| switch (op) {
            .stack_alloc => {
                if (c.f.insts.items(.aux)[i] != ssa.NONE) {
                    const x = c.f.insts.get(i);
                    if (c.strict or
                        x.aux != @backingInt(c.target()) or
                        c.register_save != null or
                        x.ty != .ptr or
                        x.lhs != c.row().saved() or
                        x.rhs != 16)
                    {
                        return error.UnsupportedOp;
                    }
                    c.register_save = i;
                }
                if (c.strict and c.f.insts.items(.rhs)[i] > 16) return error.FrameTooLarge;
                c.alignment = @max(c.alignment, c.f.insts.items(.rhs)[i]);
            },
            .param => if (c.f.insts.items(.aux)[i] >= (if (c.strict)
                @as(u32, Config.ARG_REGS.len)
            else
                Config.MAX_PARAMS)) return error.TooManyCallArgs,
            .call, .call_indirect => {
                if (c.strict) return error.DirectCallForbiddenInSfi;
                c.has_calls = true;
            },
            .unwind, .caught => c.has_calls = true,
            .argument_area => c.has_arg_area = true,
            .syscall => {
                if (c.strict) return error.SyscallForbiddenInSfi;
                const aux = c.f.insts.items(.aux)[i];
                if (ssa.VectorOp.decode(aux)) |vop| {
                    if (ssa.VectorOp.isWideAny(aux) or
                        vop == .vpair256 or vop == .vlo128 or vop == .vhi128 or
                        vop == .vpair512 or vop == .vlo256 or vop == .vhi256)
                    {
                        return error.UnsupportedOp;
                    }
                } else if (aux != ssa.SMULH) {
                    c.has_syscall = true;
                }
            },
            .const_u64 => if (c.f.insts.items(.ty)[i] == .u16 and c.f.constValueAt(i) > 0xffff) {
                return error.UnsupportedOp;
            },
            .thread_addr => {
                if (c.strict) return error.UnconfinedMemForbiddenInSfi;
                c.has_thread = true;
            },
            .global_addr, .extern_addr => if (c.strict) return error.UnconfinedMemForbiddenInSfi,
            .memchr => {
                if (c.strict) return error.UnconfinedMemForbiddenInSfi;
                if (ops.memchrUsesUpper(c.f, i, c.strict, c.cpu)) c.has_ymm = true;
            },
            .vector => {
                if (c.strict) return error.UnconfinedMemForbiddenInSfi;
                const aux = c.f.insts.items(.aux)[i];
                const vop = ssa.VectorOp.decode(aux);
                const needs_512 = ssa.VectorOp.isWide512(aux) or
                    (vop != null and (vop.? == .vpair512 or vop.? == .vlo256 or vop.? == .vhi256));
                const needs_256 = ssa.VectorOp.isWide(aux) or
                    (vop != null and (vop.? == .vpair256 or vop.? == .vlo128 or vop.? == .vhi128));
                if (needs_512) {
                    if (!c.cpu.avx or !c.cpu.avx512f) return error.UnsupportedOp;
                    c.has_ymm = true;
                } else if (needs_256) {
                    if (!floats.allowsWideWithoutAvx2(vop) and (!c.cpu.avx or !c.cpu.avx2)) return error.UnsupportedOp;
                    c.has_ymm = true;
                }
            },
            else => {},
        };
        if (c.target() == .win64) return if (c.cpu.bmi2) c.allocate(WinBmi2) else c.allocate(Win);
        return if (c.cpu.bmi2) c.allocate(ConfigBmi2) else c.allocate(Config);
    }

    fn ipraMasks(c: *const Lower) ?[]const u32 {
        return if (c.target() == c.system()) c.callee_clobbers else null;
    }

    fn ipraFpMasks(c: *const Lower) ?[]const u16 {
        return if (c.target() == c.system()) c.callee_fp_clobbers else null;
    }

    fn allocate(c: *Lower, comptime Arch: type) !void {
        const ra = regalloc.For(Arch);
        const allocation = try c.tmp.create(ra.Allocation);
        const kind: AllocMode = if (c.strict)
            .sfi_x86_64_v1_strict
        else if (c.allow_nonleaf_r15)
            .native_r15
        else
            .native;
        const split = try @import("splits.zig").For(ra).runFp(c.tmp, c.f, kind, c.ipraMasks(), c.ipraFpMasks());
        if (split.map.len != 0) try c.follow(split.plan.func, split.map);
        c.cold_blocks = split.plan.cold;
        allocation.* = try ra.settle(c.tmp, split.plan, kind);
        if (!c.strict) {
            const vector_homes = @import("vector_homes.zig");
            const x86_vecs = @import("x86_64/vector_registers.zig");
            const use_avx512_regs = c.cpu.avx and c.cpu.avx512f and c.cpu.avx512vl;
            const base_bank = if (use_avx512_regs)
                (if (c.target() == .win64) x86_vecs.win64_avx512 else x86_vecs.sysv_avx512)
            else
                (if (c.target() == .win64) x86_vecs.win64 else x86_vecs.sysv);
            var occ_spans: std.ArrayList(vector_homes.Occupied.Live) = .empty;
            var occ_insts: std.ArrayList(vector_homes.Occupied.Inst) = .empty;
            const f_ops = c.f.insts.items(.op);
            for (allocation.locs, 0..) |loc, i| {
                const r = floats.xmmHome(loc) orelse continue;
                const spans = allocation.alive.of(i);
                if (spans.len != 0) try occ_spans.append(c.tmp, .{ .reg = r, .spans = spans });
                if (f_ops[i] == .phi) {
                    for (c.f.phiArgsOf(@intCast(i))) |inc| {
                        assert(inc.block < c.f.blocks.items.len);
                        const pred = c.f.blocks.items[inc.block];
                        assert(pred.inst_end > pred.inst_start);
                        try occ_insts.append(c.tmp, .{ .reg = r, .inst = pred.inst_end - 1 });
                    }
                }
            }
            const given = try vector_homes.registersForWithOccupied(
                base_bank,
                c.tmp,
                c.f,
                allocation.use_count,
                split.plan.often,
                .{ .spans = occ_spans.items, .insts = occ_insts.items },
            );
            c.vec_regs = given.registers;
            if (given.registers.len != 0) try allocation.leaveOut(c.f, given.registers, 0);
            try c.planPairFastpath(allocation);
        }
        // Home space precedes outgoing stack arguments. A SysV call or a syscall may change
        // registers that a Win64 function keeps for its caller. Compute outgoing space from each
        // callee's convention so a SysV caller passing 5+ args to a Win64 callee never overlaps saves.
        var home: u32 = 0;
        var outgoing_total: u32 = allocation.outgoing_bytes;
        var lost: struct { gp: u32, fp: u32 } = if (c.has_syscall)
            .{ .gp = ssa.convention.of(.sysv).clobbers.gp, .fp = 0 }
        else
            .{ .gp = 0, .fp = 0 };
        // xmm16..xmm31 are caller-saved on both SysV and Win64.
        for (c.vec_regs) |r| {
            if (r != 0 and r < 16) lost.fp |= @as(u32, 1) << r;
        }
        for (c.f.insts.items(.op), 0..) |op, i| {
            if (op == .call or op == .call_indirect) {
                const callee = c.callRow(i);
                home = @max(home, callee.shadow);
                const all = c.f.callArgsOf(i);
                const pair = c.f.insts.items(.ty)[i].isPair();
                const args = if (pair and all.len != 0) all[1..] else all;
                outgoing_total = @max(outgoing_total, common.alignUp(try scalar.outgoingEnd(c, args, callee), 16));
                lost.gp |= callee.clobbers.gp;
                lost.fp |= callee.clobbers.fp;
            }
        }
        outgoing_total = @max(outgoing_total, home + allocation.outgoing_bytes);
        lost.gp &= ~c.row().clobbers.gp;
        lost.fp |= allocation.saved_fp;
        lost.fp &= ~c.row().clobbers.fp;
        const extra_gp_start = allocation.saved_callee_len;
        while (lost.gp != 0) : (lost.gp &= lost.gp - 1) {
            allocation.saved_callee[allocation.saved_callee_len] = @intCast(@ctz(lost.gp));
            allocation.saved_callee_len += 1;
        }
        c.vector_saves = @intCast(lost.fp);
        const saves = @as(u32, @intCast(allocation.saved_callee_len)) * 8;
        const push_saves = !c.strict and c.alignment <= 16;
        var frame: u32 = 0;
        var sub_frame: u32 = 0;
        var spill_start: u32 = 0;
        var spill_end: u32 = 0;
        if (push_saves) {
            const outgoing_aligned = mem.alignForward(u32, outgoing_total, 16);
            const vec_end = outgoing_aligned + @as(u32, @popCount(lost.fp)) * 16;
            assert(allocation.frame_size >= allocation.locals_base);
            const locals_and_spills = allocation.frame_size - allocation.locals_base;
            const body_end = vec_end + locals_and_spills;
            c.has_fp = c.has_calls or c.has_syscall or c.has_arg_area or c.has_thread or c.register_save != null;
            if (c.has_fp) {
                frame = mem.alignForward(u32, body_end + saves, 16);
                sub_frame = frame - saves;
            } else if (body_end == 0) {
                frame = saves;
                sub_frame = 0;
            } else {
                // Leaf entry RSP is 8 mod 16; subtracting (8 mod 16) keeps body RSP 16-byte aligned.
                frame = mem.alignForward(u32, body_end + saves + 8, 16) - 8;
                sub_frame = frame - saves;
            }
            if (frame > Config.MAX_FRAME) return error.FrameTooLarge;
            const delta: i64 = @as(i64, vec_end) - @as(i64, allocation.locals_base);
            if (delta != 0) {
                const inst_ops = c.f.insts.items(.op);
                for (allocation.locs, 0..) |*loc, idx| {
                    if (inst_ops[idx] == .argument_area) continue;
                    if (loc.tag == .spill or loc.tag == .stack_obj) {
                        assert(loc.val >= allocation.locals_base);
                        loc.val = @intCast(@as(i64, loc.val) + delta);
                    }
                }
                for (allocation.saves) |*save| {
                    if (save.place.tag == .spill) {
                        assert(save.place.val >= allocation.locals_base);
                        save.place.val = @intCast(@as(i64, save.place.val) + delta);
                    }
                }
            }
            if (allocation.spills_base < allocation.frame_size) {
                spill_start = @intCast(@as(i64, allocation.spills_base) + delta);
                spill_end = @intCast(@as(i64, allocation.frame_size) + delta);
            }
            c.vector_base = outgoing_aligned;
            c.save_base = 0;
        } else {
            var extra = (outgoing_total - allocation.outgoing_bytes) +
                @as(u32, @intCast(allocation.saved_callee_len - extra_gp_start)) * 8;
            extra = mem.alignForward(u32, extra, 16) + @as(u32, @popCount(lost.fp)) * 16;
            // The allocator aligns stack objects relative to `locals_base`. Align that origin too.
            if (c.alignment > 16) {
                const origin = allocation.locals_base + extra;
                extra += mem.alignForward(u32, origin, c.alignment) - origin;
            }
            // Only the top of the frame lies at a known distance from RBP once SP is realigned.
            const top: u32 = if (c.alignment > 16) mem.alignForward(u32, saves, 16) else 0;
            frame = allocation.frame_size + extra + top;
            if (frame > Config.MAX_FRAME) return error.FrameTooLarge;
            if (extra != 0) {
                for (allocation.locs) |*loc| {
                    if (loc.tag == .spill or loc.tag == .stack_obj) loc.val += extra;
                }
                for (allocation.saves) |*save| {
                    if (save.place.tag == .spill) save.place.val += extra;
                }
            }
            if (allocation.spills_base < allocation.frame_size) {
                spill_start = allocation.spills_base + extra;
                spill_end = allocation.frame_size + extra;
            }
            c.save_base = @as(
                i32,
                @intCast(if (top != 0) frame - top else outgoing_total),
            ) - @as(i32, @intCast(frame));
            c.vector_base = outgoing_total + saves;
            c.has_fp = !c.strict and (frame != 0 or
                c.has_calls or
                c.has_syscall or
                c.has_arg_area or
                c.has_thread or
                allocation.saved_callee_len != 0 or
                c.vector_saves != 0 or
                c.alignment > 16);
            sub_frame = frame;
        }
        for (c.f.insts.items(.op), 0..) |op, i| {
            if (op != .argument_area) continue;
            allocation.locs[i].val = switch (@as(ssa.Area, @fromBackingInt(@intCast(c.f.insts.items(.aux)[i])))) {
                .incoming => c.row().shadow + frame + 16,
                .outgoing => ssa.convention.of(@as(
                    ssa.convention.Choice,
                    @fromBackingInt(@intCast(c.f.insts.items(.rhs)[i])),
                ).target(c.system())).shadow,
            };
        }
        c.use_count = allocation.use_count;
        c.single_user = allocation.single_user;
        c.alive = allocation.alive;
        c.last_use = allocation.alive.last;
        c.loc = allocation.locs;
        c.saves = allocation.saved_callee[0..allocation.saved_callee_len];
        c.call_saves = allocation.saves;
        c.frame = @intCast(frame);
        c.sub_frame = @intCast(sub_frame);
        c.spill_start = spill_start;
        c.spill_end = spill_end;
        c.push_saves = push_saves;
        if (spill_start < spill_end) {
            assert(spill_start % 8 == 0);
            assert(spill_end % 8 == 0);
            const inst_ops = c.f.insts.items(.op);
            for (allocation.locs, 0..) |loc, idx| {
                if (inst_ops[idx] == .argument_area) continue;
                if (loc.tag == .spill) {
                    assert(loc.val >= spill_start);
                    assert(loc.val + 8 <= spill_end);
                } else if (loc.tag == .stack_obj and inst_ops[idx] == .stack_alloc) {
                    assert(loc.val + c.f.insts.items(.lhs)[idx] <= spill_start);
                }
            }
            for (allocation.saves) |save| {
                if (save.place.tag == .spill) {
                    assert(save.place.val >= spill_start);
                    assert(save.place.val + 8 <= spill_end);
                }
            }
        }
        for (c.saves) |r| assert(r != @backingInt(Reg.rbp) or !c.has_fp);
    }

    /// Goes on with `f`, where instruction `i` of the old function is `map[i]`.
    fn follow(c: *Lower, f: *const ssa.Function, map: []const u32) !void {
        if (c.register_save) |i| c.register_save = map[i];
        try c.ref_sites.remapByMap(c.tmp, c.f, f.insts.len, map);
        c.f = f;
        if (c.counts.len == 0) return;
        const counts = try c.tmp.alloc(Scan, f.insts.len);
        @memset(counts, .ordinary);
        for (c.counts, map) |scan, to| {
            counts[to] = scan;
            // The copy that stands there reads the same word.
            const src = f.insts.items(.lhs)[to];
            switch (counts[to]) {
                .count => |*x| x.src = src,
                .swap => |*x| x.src = src,
                .ordinary, .dead => {},
            }
        }
        c.counts = counts;
    }

    fn saved(c: *const Lower, j: usize) i32 {
        if (c.push_saves) return -8 * @as(i32, @intCast(j + 1));
        return c.save_base + @as(i32, @intCast(j * 8));
    }

    /// Where the prologue leaves what the caller needs back. The system's unwinder keeps no vector registers.
    fn unwinding(c: *const Lower) ?tables.Frame {
        for (c.f.insts.items(.op)) |op| {
            if (op == .call or op == .call_indirect) break;
        } else return null;
        assert(c.has_fp);
        const link = 16;
        const numbers = [16]u8{ 0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15 };
        var f: tables.Frame = .{ .base = numbers[@backingInt(Reg.rbp)], .size = link };
        f.save(f.base, 0);
        for (c.saves, 0..) |r, j| f.keep(numbers[r], @intCast(link - c.saved(j)));
        return f;
    }

    pub fn spillAddr(c: *const Lower, offset: u32) struct { base: Reg, disp: i32 } {
        // Realigning SP leaves the caller's frame at a fixed distance from RBP only.
        const caller = c.alignment > 16 and offset >= @as(u32, @intCast(c.frame));
        return .{
            .base = if (caller) .rbp else .rsp,
            .disp = @as(i32, @intCast(offset)) - if (caller) c.frame else 0,
        };
    }

    /// Resolves a `.stack_obj` or rematerialized `add(stack_alloc, imm)` directly to a frame
    /// `[rsp/rbp + disp]` operand when `extra_disp` and `width_bytes` fit within `i32` (and object
    /// bounds when `check_bounds` is true).
    pub fn stackSlotAddr(
        c: *const Lower,
        v: u32,
        extra_disp: i32,
        width_bytes: u32,
        check_bounds: bool,
    ) ?struct { base: Reg, disp: i32 } {
        if (c.strict) return null;
        const loc = c.loc[v];
        var obj: u32 = v;
        var off: i64 = extra_disp;
        switch (loc.tag) {
            .stack_obj => {},
            .remat => {
                const info = stackAddOffset(c.f, loc.val) orelse return null;
                obj = info.base;
                if (c.loc[obj].tag != .stack_obj) return null;
                off += info.disp;
            },
            else => return null,
        }
        if (c.f.insts.items(.op)[obj] != .stack_alloc) return null;
        const sa = c.spillAddr(c.loc[obj].val);
        const total = math.cast(i32, @as(i64, sa.disp) + off) orelse return null;
        if (width_bytes != 0 and math.cast(i32, @as(i64, total) + @as(i64, width_bytes)) == null) return null;
        if (check_bounds) {
            if (off < 0) return null;
            const end = math.add(u64, @intCast(off), width_bytes) catch return null;
            if (end > c.f.insts.items(.lhs)[obj]) return null;
        }
        return .{ .base = sa.base, .disp = total };
    }

    pub fn loadXmm(c: *Lower, v: u32, scratch: u4, single: bool) CodegenError!u4 {
        const src = c.loc[v];
        if (floats.xmmHome(src)) |r| return r;
        try c.readXmm(v, scratch, single);
        return scratch;
    }

    pub fn readXmm(c: *Lower, v: u32, dst: u4, single: bool) CodegenError!void {
        const src = c.loc[v];
        switch (src.tag) {
            .reg => {
                if (floats.xmmHome(src)) |r| return floats.movaps(c, dst, r);
                return floats.movGprToXmm(c, dst, reg(src), single);
            },
            .spill => {
                const addr = c.spillAddr(src.val);
                // Spill slots are always eight bytes wide, so reload all eight bytes even for f32.
                return floats.loadXmmMem(c, dst, addr.base, addr.disp, false);
            },
            .stack_obj => {
                try c.read(v, .rax);
                return floats.movGprToXmm(c, dst, .rax, single);
            },
            .remat => {
                if (c.f.insts.items(.op)[src.val] == .const_u64) {
                    const val = c.f.constValueAt(src.val);
                    if (val == 0) return floats.pxorZero(c, dst);
                    try enc.movImmAuto(c.b, c.a, .rax, val);
                } else {
                    try c.emitRemat(.rax, src.val);
                }
                return floats.movGprToXmm(c, dst, .rax, single);
            },
            .none => return error.UnsupportedOp,
        }
    }

    pub fn read(c: *Lower, v: u32, r: Reg) !void {
        if (floats.xmmHome(c.loc[v])) |s| {
            return floats.movXmmToGpr(c, r, s, c.f.insts.items(.ty)[v] == .f32);
        }
        try c.emitMove(register(r), c.loc[v]);
    }

    pub fn regOr(c: *Lower, v: u32, scratch: Reg) CodegenError!Reg {
        if (!c.strict and isGpReg(c.loc[v])) return reg(c.loc[v]);
        try c.read(v, scratch);
        return scratch;
    }

    fn readNoFlags(c: *Lower, v: u32, r: Reg) CodegenError!void {
        const src = c.loc[v];
        if (src.tag == .remat and c.f.insts.items(.op)[src.val] == .const_u64 and c.f.constValueAt(src.val) == 0) {
            try enc.movImm32(c.b, c.a, r, 0);
            return;
        }
        if (floats.xmmHome(src)) |s| {
            return floats.movXmmToGpr(c, r, s, c.f.insts.items(.ty)[v] == .f32);
        }
        try c.emitMove(register(r), src);
    }

    fn regOrNoFlags(c: *Lower, v: u32, scratch: Reg) CodegenError!Reg {
        if (!c.strict and isGpReg(c.loc[v])) return reg(c.loc[v]);
        try c.readNoFlags(v, scratch);
        return scratch;
    }

    fn emitRemat(c: *Lower, r: Reg, v: u32) CodegenError!void {
        const inst = c.f.insts.get(v);
        switch (inst.op) {
            .const_u64 => {
                const val = c.f.constValueAt(v);
                assert(inst.ty != .u16 or val <= 0xffff);
                if (val == 0) try enc.xorReg32(c.b, c.a, r, r) else try enc.movImmAuto(c.b, c.a, r, val);
            },
            .global_addr, .str_ptr, .fn_ptr, .extern_addr => {
                if (c.strict) return error.UnsupportedOp;
                if (inst.op == .extern_addr) {
                    try enc.loadRipRel32(c.b, c.a, r, 0);
                } else {
                    try enc.leaRipRel32(c.b, c.a, r, 0);
                }
                const code_offset = math.cast(u32, c.b.items.len) orelse return error.RipOutOfRange;
                const rd: u5 = @backingInt(r);
                const site = c.refSite(v);
                try c.refs.append(c.a, switch (inst.op) {
                    .global_addr => .{ .global = .{
                        .word_idx = code_offset - 4,
                        .target = .{ .global = inst.lhs },
                        .rd = rd,
                        .site = site,
                    } },
                    .str_ptr => .{ .data = .{
                        .word_idx = code_offset - 4,
                        .rodata_offset = inst.lhs,
                        .rd = rd,
                        .site = site,
                    } },
                    .fn_ptr => .{ .function = .{
                        .word_idx = code_offset - 4,
                        .target_fn = inst.aux,
                        .rd = rd,
                        .site = site,
                    } },
                    .extern_addr => .{ .external = .{
                        .word_idx = code_offset - 4,
                        .sym_id = inst.lhs,
                        .rd = rd,
                        .site = site,
                    } },
                    else => unreachable,
                });
            },
            .add => {
                if (c.strict) return error.UnconfinedMemForbiddenInSfi;
                const info = stackAddOffset(c.f, v) orelse return error.UnsupportedOp;
                const base_loc = c.loc[info.base];
                assert(base_loc.tag == .stack_obj);
                const addr = c.spillAddr(base_loc.val);
                const disp = math.cast(i32, @as(i64, addr.disp) + info.disp) orelse return error.FrameTooLarge;
                try enc.leaBase64(c.b, c.a, r, addr.base, disp);
            },
            else => return error.UnsupportedOp,
        }
    }

    pub fn emitMove(c: *Lower, dst: Loc, src: Loc) CodegenError!void {
        return c.emitMoveKind(dst, src, false);
    }

    pub fn emitMoveKind(c: *Lower, dst: Loc, src: Loc, narrow32: bool) CodegenError!void {
        if (dst.tag == .none or (dst.tag == src.tag and dst.val == src.val)) return;
        assert(dst.tag != .remat);
        if (floats.xmmHome(dst)) |d| {
            switch (src.tag) {
                .reg => {
                    if (floats.xmmHome(src)) |s| return floats.movaps(c, d, s);
                    return floats.movGprToXmm(c, d, reg(src), narrow32);
                },
                .spill => {
                    const addr = c.spillAddr(src.val);
                    return floats.loadXmmMem(c, d, addr.base, addr.disp, false);
                },
                .stack_obj => {
                    try c.emitMove(register(.r10), src);
                    return floats.movGprToXmm(c, d, .r10, narrow32);
                },
                .remat => {
                    if (c.f.insts.items(.op)[src.val] == .const_u64) {
                        const val = c.f.constValueAt(src.val);
                        if (val == 0) return floats.pxorZero(c, d);
                        try enc.movImmAuto(c.b, c.a, .r10, val);
                    } else {
                        try c.emitRemat(.r10, src.val);
                    }
                    return floats.movGprToXmm(c, d, .r10, narrow32);
                },
                .none => return error.UnsupportedOp,
            }
        }
        if (floats.xmmHome(src)) |s| {
            switch (dst.tag) {
                .reg => return floats.movXmmToGpr(c, reg(dst), s, narrow32),
                .spill => {
                    if (narrow32) {
                        try floats.movXmmToGpr(c, .r10, s, true);
                        return enc.storeRsp64(c.b, c.a, .r10, @intCast(dst.val));
                    }
                    return floats.storeXmmMem(c, s, .rsp, @intCast(dst.val), false);
                },
                else => return error.UnsupportedOp,
            }
        }
        if (!c.strict and dst.tag == .spill and src.tag == .remat and c.f.insts.items(.op)[src.val] == .const_u64) {
            const v = c.f.constValueAt(src.val);
            assert(c.f.insts.items(.ty)[src.val] != .u16 or v <= 0xffff);
            if (math.cast(i32, @as(i64, @bitCast(v)))) |imm_v| {
                return enc.storeImmBase64(c.b, c.a, .rsp, @intCast(dst.val), imm_v);
            }
        }
        const r: Reg = if (dst.tag == .reg) reg(dst) else if (src.tag == .reg) reg(src) else .r10;
        switch (src.tag) {
            .reg => if (reg(src) != r) try enc.movReg64(c.b, c.a, r, reg(src)),
            .spill, .stack_obj => {
                const addr = c.spillAddr(src.val);
                if (src.tag == .spill) {
                    try enc.loadBase64(c.b, c.a, r, addr.base, addr.disp);
                } else {
                    if (c.strict) return error.UnconfinedMemForbiddenInSfi;
                    try enc.leaBase64(c.b, c.a, r, addr.base, addr.disp);
                }
            },
            .remat => try c.emitRemat(r, src.val),
            .none => return error.UnsupportedOp,
        }
        if (dst.tag == .spill) try enc.storeRsp64(c.b, c.a, r, @intCast(dst.val));
    }

    pub fn parallel(c: *Lower, moves: []const common.Move) !void {
        // r11 may hold an indirect target throughout argument shuffling.
        try common.emitParallelMoves(c.tmp, moves, @backingInt(Reg.rax), c);
    }

    fn finish(c: *Lower) !void {
        try c.undo();
        try enc.ret(c.b, c.a);
    }

    /// What a return takes back of the prologue, before its `ret` or the jump of a tail call.
    fn undo(c: *Lower) !void {
        if (!c.push_saves) {
            for (c.saves, 0..) |r, j| try enc.loadBase64(c.b, c.a, @fromBackingInt(@intCast(r)), .rbp, c.saved(j));
        }
        try c.vectors(floats.loadRspXmm16);
        if (c.alignment > 16) {
            try enc.movReg64(c.b, c.a, .rsp, .rbp);
        } else {
            const adj = if (c.push_saves) c.sub_frame else c.frame;
            if (adj != 0) try enc.addImm64(c.b, c.a, .rsp, adj);
        }
        if (c.push_saves) {
            var j = c.saves.len;
            while (j > 0) {
                j -= 1;
                try enc.popReg(c.b, c.a, @fromBackingInt(@intCast(c.saves[j])));
            }
        }
        if (c.has_fp) try enc.popReg(c.b, c.a, .rbp);
    }

    fn vectors(c: *Lower, comptime move: anytype) !void {
        var at = c.vector_base;
        var left = c.vector_saves;
        while (left != 0) : (left &= left - 1) {
            try move(c, @intCast(@ctz(left)), @intCast(at));
            at += 16;
        }
    }

    fn carry(c: *Lower, from: usize, to: u32) !void {
        var moves: ArrayListUnmanaged(common.Move) = .empty;
        try common.collectPhiMoves(c.tmp, c.f, @intCast(from), to, c.loc, &moves);
        try c.parallel(moves.items);
    }

    fn hop(c: *Lower, to: u32) !void {
        try enc.jmpRel32(c.b, c.a, 0);
        try c.edges.append(c.tmp, .{ .end = c.b.items.len, .block = to });
    }

    fn edge(c: *Lower, from: usize, to: u32) !void {
        try c.carry(from, to);
        if (c.strict and to <= from) {
            c.fuel = true;
            try enc.sfiSubFuel(c.b, c.a, 1);
            try enc.jccRel32(c.b, c.a, .l, 0);
            try c.edges.append(c.tmp, .{ .end = c.b.items.len, .block = null });
        }
        try c.hop(to);
    }

    fn dirtiesUpper(c: *const Lower, i: usize) bool {
        return switch (c.f.insts.items(.op)[i]) {
            .memchr => ops.memchrUsesUpper(c.f, i, c.strict, c.cpu),
            .vector => blk: {
                const aux = c.f.insts.items(.aux)[i];
                if (ssa.VectorOp.isWideAny(aux)) break :blk true;
                const vop = ssa.VectorOp.decode(aux) orelse break :blk false;
                break :blk vop == .vpair256 or vop == .vlo128 or vop == .vhi128 or
                    vop == .vpair512 or vop == .vlo256 or vop == .vhi256;
            },
            else => false,
        };
    }

    fn isUpperBoundary(c: *const Lower, i: usize) bool {
        return switch (c.f.insts.items(.op)[i]) {
            .call, .call_indirect, .thread_addr => true,
            .syscall => blk: {
                const aux = c.f.insts.items(.aux)[i];
                break :blk aux != ssa.SMULH and ssa.Neon.decode(aux) == null;
            },
            .ret => c.f.insts.items(.rhs)[i] != ssa.TAIL,
            else => false,
        };
    }

    /// Exact forward CFG dataflow: `block_ymm_dirty[b]` is true iff any 256/512-bit instruction can
    /// reach entry of block `b` without an intervening `vzeroupper` boundary. When baseline `cpu.avx` is
    /// false, YMM ops live inside runtime-guarded blocks, so dirty state never crosses block boundaries
    /// (preventing `vzeroupper` from reaching a scalar fallback path on non-AVX CPUs).
    fn computeYmmDirty(c: *Lower) !void {
        if (!c.has_ymm or !c.cpu.avx) {
            c.block_ymm_dirty = &.{};
            return;
        }
        const blocks = c.f.blocks.items;
        const dirty_in = try c.tmp.alloc(bool, blocks.len);
        const dirty_out = try c.tmp.alloc(bool, blocks.len);
        const through = try c.tmp.alloc(bool, blocks.len);
        const work = try c.tmp.alloc(u32, blocks.len);
        @memset(dirty_in, false);
        var work_len: usize = 0;
        for (blocks, 0..) |blk, b| {
            var dirty = false;
            var killed = false;
            for (blk.inst_start..blk.inst_end) |i| {
                if (c.isUpperBoundary(i)) {
                    dirty = false;
                    killed = true;
                } else if (c.dirtiesUpper(i)) {
                    dirty = true;
                }
            }
            dirty_out[b] = dirty;
            through[b] = !killed;
            if (dirty) {
                work[work_len] = @intCast(b);
                work_len += 1;
            }
        }
        while (work_len > 0) {
            work_len -= 1;
            const b = work[work_len];
            const term = c.f.insts.get(blocks[b].inst_end - 1);
            for (term.edges()) |succ| {
                if (succ == ssa.NONE or dirty_in[succ]) continue;
                dirty_in[succ] = true;
                if (through[succ] and !dirty_out[succ]) {
                    dirty_out[succ] = true;
                    work[work_len] = succ;
                    work_len += 1;
                }
            }
        }
        c.block_ymm_dirty = dirty_in;
    }

    fn emitVzeroupperIfDirty(c: *Lower) !void {
        if (!c.ymm_dirty) return;
        try floats.vzeroupper(c.b, c.a);
        c.ymm_dirty = false;
    }

    fn emitPrologue(lowering: *Lower) CodegenError!void {
        const machine_code = lowering.b;
        const a = lowering.a;
        if (lowering.has_fp) {
            try enc.pushReg(machine_code, a, .rbp);
            try enc.movReg64(machine_code, a, .rbp, .rsp);
        }
        if (lowering.push_saves) {
            for (lowering.saves) |r| try enc.pushReg(machine_code, a, @fromBackingInt(@intCast(r)));
        }
        // Grow the Win64 stack one guard page at a time without __chkstk.
        var remaining = if (lowering.push_saves) lowering.sub_frame else lowering.frame;
        if (lowering.mode == .native_windows) {
            while (remaining >= 4096) : (remaining -= 4096) {
                try enc.subImm64(machine_code, a, .rsp, 4096);
                try enc.loadRsp64(machine_code, a, .r11, 0);
            }
        }
        if (remaining != 0) try enc.subImm64(machine_code, a, .rsp, remaining);
        if (lowering.alignment > 16) {
            if (lowering.mode == .native_windows and remaining != 0) try enc.loadRsp64(machine_code, a, .r11, 0);
            try enc.andImm64(machine_code, a, .rsp, -@as(i32, @intCast(lowering.alignment)));
        }
        if (!lowering.push_saves) {
            for (lowering.saves, 0..) |r, j| {
                try enc.storeBase64(machine_code, a, @fromBackingInt(@intCast(r)), .rbp, lowering.saved(j));
            }
        }
        try lowering.vectors(floats.storeRspXmm16);
        // Parameter moves can overwrite unnamed arguments before va_start.
        if (lowering.register_save) |inst_index| {
            const slot = lowering.loc[inst_index];
            if (slot.tag != .stack_obj or
                slot.val % 16 != 0 or
                slot.val + lowering.f.insts.items(.lhs)[inst_index] > lowering.frame)
            {
                return error.UnsupportedOp;
            }
            for (lowering.row().gp, 0..) |r, j| {
                try enc.storeRsp64(machine_code, a, @fromBackingInt(@intCast(r)), @intCast(slot.val + j * 8));
            }
            if (!lowering.row().positional) {
                for (lowering.row().fp, 0..) |r, j| {
                    try floats.storeRspXmm16(
                        lowering,
                        @intCast(r),
                        @intCast(slot.val + lowering.row().savedGp() + j * 16),
                    );
                }
            }
        }
        try scalar.parameters(lowering, lowering.row());
    }

    const SwitchStep = struct {
        scrutinee: u32,
        key: u64,
        hit: u32,
        next: u32,
    };

    fn matchSwitchBlock(c: *const Lower, b: u32, want_scrut: ?u32) ?SwitchStep {
        const blk = c.f.blocks.items[b];
        if (blk.inst_end < blk.inst_start + 3) return null;
        const br_idx = blk.inst_end - 1;
        const cmp_idx = blk.inst_end - 2;
        const inst_ops = c.f.insts.items(.op);
        const br = c.f.insts.get(br_idx);
        if (br.op != .branch or br.lhs != cmp_idx or c.use_count[cmp_idx] != 1) return null;
        const cmp = c.f.insts.get(cmp_idx);
        if (cmp.op != .cmp_eq and cmp.op != .cmp_ne) return null;
        var scrut: u32 = undefined;
        var key_id: u32 = undefined;
        if (inst_ops[cmp.rhs] == .const_u64 and inst_ops[cmp.lhs] != .const_u64) {
            scrut = cmp.lhs;
            key_id = cmp.rhs;
        } else if (inst_ops[cmp.lhs] == .const_u64 and inst_ops[cmp.rhs] != .const_u64) {
            scrut = cmp.rhs;
            key_id = cmp.lhs;
        } else return null;
        if (want_scrut) |w| if (scrut != w) return null;
        const ty = c.f.insts.items(.ty)[scrut];
        if (ty.isFloat() or ty == .u16 or ty.isPair() or ty.isVector()) return null;
        if (c.counts.len != 0 and (c.counts[cmp_idx] != .ordinary or c.counts[br_idx] != .ordinary)) return null;
        const hit = if (cmp.op == .cmp_eq) br.rhs else br.aux;
        const next = if (cmp.op == .cmp_eq) br.aux else br.rhs;
        if (hit == next) return null;
        return .{
            .scrutinee = scrut,
            .key = c.f.constValueAt(key_id),
            .hit = hit,
            .next = next,
        };
    }

    fn blockHasPhi(f: *const ssa.Function, b: u32) bool {
        const blk = f.blocks.items[b];
        return blk.inst_start + 1 < blk.inst_end and f.insts.items(.op)[blk.inst_start + 1] == .phi;
    }

    fn detectJumpTables(c: *Lower, machine: *const Selected) !void {
        const blocks = c.f.blocks.items;
        const jt_by_head = try c.tmp.alloc(u32, blocks.len);
        const jt_absorbed = try c.tmp.alloc(bool, blocks.len);
        @memset(jt_by_head, ssa.NONE);
        @memset(jt_absorbed, false);
        c.jt_by_head = jt_by_head;
        c.jt_absorbed = jt_absorbed;
        if (c.strict or blocks.len < 8) return;

        const min_cases: usize = 6;
        const min_targets: usize = 3;
        const max_span: u64 = 255;
        const max_chain: usize = 256;

        const inst_ops = c.f.insts.items(.op);
        var plans: ArrayListUnmanaged(JumpTablePlan) = .empty;
        const Case = struct { key: u64, target: u32 };
        var cases: [max_chain]Case = undefined;
        var absorbed_buf: [max_chain]u32 = undefined;
        var seen_blk = try c.tmp.alloc(u32, blocks.len);
        @memset(seen_blk, 0);
        var epoch: u32 = 0;

        for (0..blocks.len) |b_usize| {
            const head: u32 = @intCast(b_usize);
            if (jt_absorbed[head] or jt_by_head[head] != ssa.NONE) continue;
            const first = c.matchSwitchBlock(head, null) orelse continue;
            if (machine.m.get(first.scrutinee).op == .folded) continue;
            const head_cmp = blocks[head].inst_end - 2;
            if (machine.testAndAt(head_cmp) != null or machine.m.op(head_cmp) == .folded) continue;
            if (regalloc.Save.atInst(c.call_saves, head_cmp).len != 0 or
                regalloc.Save.atInst(c.call_saves, head_cmp + 1).len != 0) continue;

            epoch += 1;
            seen_blk[head] = epoch;
            var case_len: usize = 1;
            cases[0] = .{ .key = first.key, .target = first.hit };
            var ab_len: usize = 0;
            var prev = head;
            var cur = first.next;

            while (case_len < max_chain and cur < blocks.len and seen_blk[cur] != epoch) {
                if (jt_absorbed[cur] or jt_by_head[cur] != ssa.NONE) break;
                const preds = c.f.predsOf(cur);
                if (preds.len != 1 or preds[0] != prev) break;
                const blk = blocks[cur];
                if (blk.inst_end < blk.inst_start + 3) break;
                const pure = for (blk.inst_start..blk.inst_end - 2) |k| {
                    if (regalloc.Save.atInst(c.call_saves, @intCast(k)).len != 0) break false;
                    switch (inst_ops[k]) {
                        .block, .nop => {},
                        .const_u64 => {
                            if (c.loc[k].tag != .remat and c.loc[k].tag != .none) break false;
                        },
                        else => break false,
                    }
                } else true;
                if (!pure) break;
                const step = c.matchSwitchBlock(cur, first.scrutinee) orelse break;
                if (regalloc.Save.atInst(c.call_saves, blk.inst_end - 2).len != 0 or
                    regalloc.Save.atInst(c.call_saves, blk.inst_end - 1).len != 0) break;
                seen_blk[cur] = epoch;
                absorbed_buf[ab_len] = cur;
                ab_len += 1;
                cases[case_len] = .{ .key = step.key, .target = step.hit };
                case_len += 1;
                prev = cur;
                cur = step.next;
            }
            if (case_len < min_cases or ab_len < min_cases - 1) continue;
            const default_target = cur;
            if (default_target >= blocks.len or seen_blk[default_target] == epoch or
                jt_absorbed[default_target] or blockHasPhi(c.f, default_target)) continue;

            // Deduplicate keys (first match wins) and validate targets are phi-free and outside the chain.
            var unique: [max_chain]Case = undefined;
            var unique_len: usize = 0;
            var distinct_targets: [max_chain]u32 = undefined;
            var distinct_len: usize = 0;
            var targets_ok = true;
            for (cases[0..case_len]) |cs| {
                if (cs.target >= blocks.len or seen_blk[cs.target] == epoch or
                    jt_absorbed[cs.target] or blockHasPhi(c.f, cs.target))
                {
                    targets_ok = false;
                    break;
                }
                const dup = for (unique[0..unique_len]) |u| {
                    if (u.key == cs.key) break true;
                } else false;
                if (dup) continue;
                unique[unique_len] = cs;
                unique_len += 1;
                if (mem.findScalar(u32, distinct_targets[0..distinct_len], cs.target) == null) {
                    distinct_targets[distinct_len] = cs.target;
                    distinct_len += 1;
                }
            }
            if (!targets_ok or unique_len < min_cases or distinct_len < min_targets) continue;

            // Pick the tighter of unsigned and signed key spans (wrapping subtraction handles both).
            var u_min: u64 = unique[0].key;
            var u_max: u64 = unique[0].key;
            var s_min: i64 = @bitCast(unique[0].key);
            var s_max: i64 = @bitCast(unique[0].key);
            for (unique[1..unique_len]) |cs| {
                u_min = @min(u_min, cs.key);
                u_max = @max(u_max, cs.key);
                const sv: i64 = @bitCast(cs.key);
                s_min = @min(s_min, sv);
                s_max = @max(s_max, sv);
            }
            var min_val: u64 = undefined;
            var span: u32 = undefined;
            var exhaustive = false;
            if (c.counts.len == 0 or c.counts[first.scrutinee] == .ordinary) {
                if (regalloc_check.Input.scrutineeMax(c.f, first.scrutinee)) |max_bound| {
                    const exh_span = @max(u_max, max_bound);
                    if (exh_span <= max_span and unique_len * 2 >= @as(usize, @intCast(exh_span)) + 1) {
                        min_val = 0;
                        span = @intCast(exh_span);
                        exhaustive = true;
                    }
                }
            }
            if (!exhaustive) {
                const u_span: u128 = @as(u128, u_max) - @as(u128, u_min);
                const s_span: u128 = @intCast(@as(i128, s_max) - @as(i128, s_min));
                const use_signed = s_span < u_span;
                const span128 = if (use_signed) s_span else u_span;
                if (span128 > max_span) continue;
                span = @intCast(span128);
                if (unique_len * 2 < @as(usize, span) + 1) continue;
                min_val = if (use_signed) @bitCast(s_min) else u_min;
            }
            const table_len: usize = @as(usize, span) + 1;

            const targets = try c.tmp.alloc(u32, table_len);
            @memset(targets, default_target);
            for (unique[0..unique_len]) |cs| {
                const idx: usize = @intCast(cs.key -% min_val);
                assert(idx < table_len);
                targets[idx] = cs.target;
            }
            // Verify every chain hit appears in the table (in case duplicate keys shadowed a target).
            const all_hits_present = for (cases[0..case_len]) |cs| {
                if (mem.findScalar(u32, targets, cs.target) == null) break false;
            } else true;
            if (!all_hits_present) continue;

            const absorbed = try c.tmp.dupe(u32, absorbed_buf[0..ab_len]);
            for (absorbed) |ab| jt_absorbed[ab] = true;
            jt_by_head[head] = @intCast(plans.items.len);
            try plans.append(c.tmp, .{
                .head = head,
                .scrutinee = first.scrutinee,
                .min_val = min_val,
                .span = span,
                .default_target = default_target,
                .exhaustive = exhaustive,
                .absorbed = absorbed,
                .targets = targets,
            });
        }
        c.jump_tables = plans.items;
    }

    const ParamAbiInfo = struct {
        regs: [ssa.MAX_PARAMS]?u8,
        live_mask: u64,
        moved_mask: u64,
    };

    fn mapParamAbiRegs(c: *const Lower) ?ParamAbiInfo {
        const r = c.row();
        const inst_ops = c.f.insts.items(.op);
        const aux = c.f.insts.items(.aux);
        var info = ParamAbiInfo{ .regs = @splat(null), .live_mask = 0, .moved_mask = 0 };
        var gp_i: usize = 0;
        var fp_i: u8 = 0;
        for (c.f.param_types[0..c.f.param_count], 0..) |ty, k| {
            if (ty == .u16 or ty == .quad_lo or ty == .quad_hi or ty == .pair_quad or ty.isVector()) return null;
            if (r.positional) {
                if (gp_i < r.gp.len) {
                    info.regs[k] = if (ty.isFloat()) regalloc_check.FP + @as(u8, @intCast(gp_i)) else r.gp[gp_i];
                } else if (ty == .f32) {
                    return null;
                }
                gp_i += 1;
            } else if (ty.isFloat()) {
                if (fp_i < r.fp.len) {
                    info.regs[k] = regalloc_check.FP + fp_i;
                    fp_i += 1;
                } else if (ty == .f32) {
                    return null;
                }
            } else if (gp_i < r.gp.len) {
                info.regs[k] = r.gp[gp_i];
                gp_i += 1;
            }
        }
        var seen_param: [ssa.MAX_PARAMS]bool = @splat(false);
        for (inst_ops, 0..) |op, i| {
            if (op != .param) continue;
            const k = aux[i];
            if (k >= c.f.param_count or seen_param[k]) return null;
            seen_param[k] = true;
            if (c.loc[i].tag == .none) continue;
            if (info.regs[k]) |abi_r| {
                const bit = @as(u64, 1) << @intCast(abi_r);
                info.live_mask |= bit;
                if (c.loc[i].tag != .reg or c.loc[i].val != abi_r) info.moved_mask |= bit;
            }
        }
        return info;
    }

    const ShrinkWrapScan = struct {
        used_regs: u64 = 0,
        uses_cl: bool = false,
        need_remap: [16]u32 = undefined,
        remap_len: usize = 0,
    };

    fn isShrinkWrapBlockSafe(
        c: *const Lower,
        machine: *const Selected,
        bid: u32,
        fast_blk: u32,
        b0_term: ssa.Inst,
        param_reg: *const [ssa.MAX_PARAMS]?u8,
        preserved_mask: u64,
        abi_forbidden: u64,
        scan: *ShrinkWrapScan,
    ) bool {
        const blk = c.f.blocks.items[bid];
        const inst_ops = c.f.insts.items(.op);
        const tys = c.f.insts.items(.ty);
        const rhs = c.f.insts.items(.rhs);
        const aux = c.f.insts.items(.aux);
        for (blk.inst_start..blk.inst_end) |i| {
            const op = inst_ops[i];
            if (regalloc.Save.atInst(c.call_saves, @intCast(i)).len != 0) return false;
            if (c.counts.len != 0 and c.counts[i] != .ordinary) return false;
            if (i < c.vec_regs.len and c.vec_regs[i] != 0) return false;
            switch (op) {
                .block, .param, .nop => continue,
                .stack_alloc => if (bid != 0) return false else continue,
                .const_u64 => {
                    if (c.loc[i].tag == .remat or c.loc[i].tag == .none) continue;
                    if (bid == 0 or c.loc[i].tag != .reg) return false;
                    const bit = @as(u64, 1) << @intCast(c.loc[i].val);
                    if ((bit & (preserved_mask | abi_forbidden)) != 0) {
                        if (scan.remap_len >= scan.need_remap.len) return false;
                        scan.need_remap[scan.remap_len] = @intCast(i);
                        scan.remap_len += 1;
                    } else {
                        scan.used_regs |= bit;
                    }
                    continue;
                },
                .copy,
                .reinterpret,
                .add,
                .sub,
                .mul,
                .gep,
                .load8,
                .load16,
                .load32,
                .load64,
                .store8,
                .store16,
                .store32,
                .store64,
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
                .select,
                => {
                    if (tys[i] == .u16 or tys[i].isFloat() or tys[i].isVector() or tys[i].isPair()) return false;
                    // Variable shifts (including narrow32-folded `shl`) clobber `rcx` (`cl`) without BMI2.
                    if ((op == .shl or op == .lsr or op == .asr or op == .ror or op == .ror32) and
                        inst_ops[rhs[i]] != .const_u64 and
                        (!c.cpu.bmi2 or
                            op == .ror or
                            op == .ror32 or
                            (op == .asr and tys[c.f.insts.items(.lhs)[i]] == .u16)))
                    {
                        if ((abi_forbidden & (1 << 1)) != 0) return false;
                        scan.uses_cl = true;
                    }
                    const sel_op = machine.m.get(@intCast(i)).op;
                    switch (sel_op) {
                        .adds_adc,
                        .subs_sbc,
                        .adds_flags,
                        .subs_flags,
                        .signed_value,
                        .flag_branch,
                        .flag_select,
                        => return false,
                        else => {},
                    }
                    const fused_cmp = bid == 0 and
                        i + 2 == blk.inst_end and
                        condition(op) != null and
                        b0_term.lhs == i and
                        c.use_count[i] == 1;
                    const folded = sel_op == .folded;
                    if (!fused_cmp and !folded and c.loc[i].tag != .none) {
                        if (c.loc[i].tag == .stack_obj or c.loc[i].tag == .remat) return false;
                        const needs_remap = c.loc[i].tag == .spill or blk_bit: {
                            assert(c.loc[i].tag == .reg);
                            const bit = @as(u64, 1) << @intCast(c.loc[i].val);
                            if ((bit & (preserved_mask | abi_forbidden)) != 0) break :blk_bit true;
                            scan.used_regs |= bit;
                            break :blk_bit false;
                        };
                        if (needs_remap) {
                            if (scan.remap_len >= scan.need_remap.len) return false;
                            scan.need_remap[scan.remap_len] = @intCast(i);
                            scan.remap_len += 1;
                        }
                    }
                },
                .branch => if (bid != 0 or i + 1 != blk.inst_end) return false,
                .ret => if (bid != fast_blk or i + 1 != blk.inst_end) return false,
                else => return false,
            }
            var it = c.f.operands(i);
            while (it.next()) |op_ref| {
                const v = op_ref.value;
                if (v == ssa.NONE) continue;
                if (inst_ops[v] == .stack_alloc or (c.loc[v].tag == .remat and inst_ops[v] != .const_u64)) return false;
                if (tys[v] == .u16 or tys[v].isVector() or tys[v].isPair()) return false;
                if (op != .ret and tys[v].isFloat()) return false;
                if (inst_ops[v] == .param and param_reg[aux[v]] == null) return false;
            }
        }
        return true;
    }

    fn planShrinkWrap(c: *Lower, machine: *const Selected) !?ShrinkWrapPlan {
        if (c.strict or
            !c.push_saves or
            c.alignment > 16 or
            c.register_save != null or
            c.has_arg_area or
            c.vector_saves != 0 or
            c.f.ret_type.isPair() or
            c.sub_frame >= 4096)
        {
            return null;
        }
        if (!c.has_fp and c.saves.len == 0 and c.frame == 0) return null;
        const blocks = c.f.blocks.items;
        if (blocks.len < 3 or c.f.predsOf(0).len != 0 or c.jt_by_head[0] != ssa.NONE) return null;
        const inst_ops = c.f.insts.items(.op);
        const aux = c.f.insts.items(.aux);
        const b0 = blocks[0];
        const b0_term = c.f.insts.get(b0.inst_end - 1);
        if (b0_term.op != .branch or b0_term.rhs == b0_term.aux or b0_term.rhs == 0 or b0_term.aux == 0) return null;
        switch (inst_ops[b0_term.lhs]) {
            .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => return null,
            else => {},
        }

        const param_info = c.mapParamAbiRegs() orelse return null;
        const r = c.row();
        const preserved_mask: u64 = (@as(u64, ~r.clobbers.gp & 0xffff)) |
            ((@as(u64, ~r.clobbers.fp & 0xffff)) << regalloc_check.FP);
        const candidates = [2][2]u32{
            .{ b0_term.rhs, b0_term.aux },
            .{ b0_term.aux, b0_term.rhs },
        };
        var chosen_remap_insts: [32]u32 = undefined;
        var chosen_remap_regs: [32]u8 = undefined;
        var chosen_remap_len: usize = 0;
        const chosen: [2]u32 = for (candidates) |pair| {
            const fast_blk = pair[0];
            if (fast_blk >= blocks.len or c.jt_absorbed[fast_blk] or c.jt_by_head[fast_blk] != ssa.NONE) continue;
            const preds = c.f.predsOf(fast_blk);
            if (preds.len != 1 or preds[0] != 0 or blockHasPhi(c.f, fast_blk)) continue;
            const fb = blocks[fast_blk];
            const fb_term = c.f.insts.get(fb.inst_end - 1);
            if (fb_term.op != .ret or fb_term.rhs == ssa.TAIL) continue;

            var fast_used_abi_mask: u64 = 0;
            var fast_used_moved_abi_mask: u64 = 0;
            for (fb.inst_start..fb.inst_end) |fi| {
                var fit = c.f.operands(fi);
                while (fit.next()) |op_ref| {
                    const v = op_ref.value;
                    if (v != ssa.NONE and inst_ops[v] == .param) {
                        if (param_info.regs[aux[v]]) |abi_r| {
                            const bit = @as(u64, 1) << @intCast(abi_r);
                            fast_used_abi_mask |= bit;
                            if ((param_info.moved_mask & bit) != 0) fast_used_moved_abi_mask |= bit;
                        }
                    }
                }
            }
            var b0_scan: ShrinkWrapScan = .{};
            if (!c.isShrinkWrapBlockSafe(
                machine,
                0,
                fast_blk,
                b0_term,
                &param_info.regs,
                preserved_mask,
                param_info.live_mask,
                &b0_scan,
            )) {
                continue;
            }
            var fast_scan: ShrinkWrapScan = .{};
            if (!c.isShrinkWrapBlockSafe(
                machine,
                fast_blk,
                fast_blk,
                b0_term,
                &param_info.regs,
                preserved_mask,
                fast_used_moved_abi_mask,
                &fast_scan,
            )) {
                continue;
            }
            // Values computed in block 0 (other than params/stack_allocs/remat consts) must not escape to slow blocks.
            const escapes = blk_esc: for (blocks, 0..) |blk, bid| {
                if (bid == 0 or bid == fast_blk) continue;
                for (blk.inst_start..blk.inst_end) |i| {
                    var it = c.f.operands(i);
                    while (it.next()) |op_ref| {
                        const v = op_ref.value;
                        if (v >= b0.inst_start and v < b0.inst_end and
                            inst_ops[v] != .param and inst_ops[v] != .stack_alloc and inst_ops[v] != .const_u64)
                        {
                            break :blk_esc true;
                        }
                    }
                }
            } else false;
            if (escapes) continue;
            // Assign each colliding/spilled pre-prologue temp a unique free volatile GP register per block.
            const scratch_gp: u64 = (1 << 0) | (1 << 10) | (1 << 11);
            const volatile_gp: u64 = (@as(u64, r.clobbers.gp) & ~scratch_gp) & ~preserved_mask;
            var b0_pool: u64 = volatile_gp & ~(param_info.live_mask | b0_scan.used_regs);
            if (b0_scan.uses_cl) b0_pool &= ~@as(u64, 1 << 1);
            if (b0_scan.remap_len > @popCount(b0_pool)) continue;
            chosen_remap_len = 0;
            for (b0_scan.need_remap[0..b0_scan.remap_len]) |inst_id| {
                const free_r: u8 = @intCast(@ctz(b0_pool));
                b0_pool &= b0_pool - 1;
                chosen_remap_insts[chosen_remap_len] = inst_id;
                chosen_remap_regs[chosen_remap_len] = free_r;
                chosen_remap_len += 1;
            }
            // Block-0 non-param values read in `fast_block` must remain intact across `fast_block`.
            var b0_live_into_fast: u64 = 0;
            for (fb.inst_start..fb.inst_end) |fi| {
                var fit = c.f.operands(fi);
                while (fit.next()) |op_ref| {
                    const v = op_ref.value;
                    if (v != ssa.NONE and v >= b0.inst_start and v < b0.inst_end and inst_ops[v] != .param) {
                        const remapped: ?u8 = for (
                            chosen_remap_insts[0..chosen_remap_len],
                            chosen_remap_regs[0..chosen_remap_len],
                        ) |ri, rr| {
                            if (ri == v) break rr;
                        } else null;
                        if (remapped) |rr| {
                            b0_live_into_fast |= @as(u64, 1) << @intCast(rr);
                        } else if (c.loc[v].tag == .reg) {
                            b0_live_into_fast |= @as(u64, 1) << @intCast(c.loc[v].val);
                        }
                    }
                }
            }
            // Ensure no non-remapped instruction in `fast_block` overwrites a live block-0 value.
            if ((fast_scan.used_regs & b0_live_into_fast) != 0) continue;
            var fast_pool: u64 = volatile_gp & ~(fast_used_abi_mask | b0_live_into_fast | fast_scan.used_regs);
            if (fast_scan.uses_cl) fast_pool &= ~@as(u64, 1 << 1);
            if (fast_scan.remap_len > @popCount(fast_pool)) continue;
            for (fast_scan.need_remap[0..fast_scan.remap_len]) |inst_id| {
                const free_r: u8 = @intCast(@ctz(fast_pool));
                fast_pool &= fast_pool - 1;
                chosen_remap_insts[chosen_remap_len] = inst_id;
                chosen_remap_regs[chosen_remap_len] = free_r;
                chosen_remap_len += 1;
            }
            break pair;
        } else return null;

        if (chosen_remap_len != 0) {
            const updated_real = try c.tmp.dupe(Loc, c.real_loc);
            for (chosen_remap_insts[0..chosen_remap_len], chosen_remap_regs[0..chosen_remap_len]) |inst_id, free_r| {
                updated_real[inst_id] = .{ .tag = .reg, .val = free_r };
            }
            c.real_loc = updated_real;
        }
        const fast_locs = try c.tmp.dupe(Loc, c.real_loc);
        for (inst_ops, 0..) |op, i| {
            if (op == .param and c.real_loc[i].tag != .none) {
                if (param_info.regs[aux[i]]) |abi_r| {
                    fast_locs[i] = .{ .tag = .reg, .val = abi_r };
                }
            }
        }
        return .{
            .fast_block = chosen[0],
            .slow_block = chosen[1],
            .fast_locs = fast_locs,
        };
    }

    fn collectColdBlocks(c: *const Lower, starts: []const usize, exit: usize) ![]peephole.ColdBlock {
        const blocks = c.f.blocks.items;
        if (blocks.len < 2) return &.{};
        const cold = try c.tmp.alloc(bool, blocks.len);
        const have_plan_cold = c.cold_blocks.len == blocks.len;
        if (have_plan_cold) {
            @memcpy(cold, c.cold_blocks);
            for (0..blocks.len) |b| {
                if (c.jt_absorbed.len != 0 and c.jt_absorbed[b]) cold[b] = false;
            }
        } else {
            @memset(cold, false);
        }
        const inst_ops = c.f.insts.items(.op);
        const auxs = c.f.insts.items(.aux);
        var need_propagate = !have_plan_cold;
        var any_cold = false;
        for (blocks, 0..) |blk, b_idx| {
            const b: u32 = @intCast(b_idx);
            if (c.jt_absorbed.len != 0 and c.jt_absorbed[b]) continue;
            if (cold[b]) {
                any_cold = true;
                continue;
            }
            if (blk.inst_end <= blk.inst_start) continue;
            const term = c.f.terminator(b);
            if (!have_plan_cold and term.op == .unwind and term.rhs != 0 and term.rhs < blocks.len) {
                cold[term.rhs] = true;
                any_cold = true;
            }
            if (b == 0) continue;
            var is_cold = !have_plan_cold and (term.op == .trap or c.f.isRare(b));
            if (!is_cold) {
                const check_rare_masks = !have_plan_cold or c.target() != c.system();
                for (blk.inst_start..blk.inst_end) |i| {
                    if (inst_ops[i] == .syscall and auxs[i] == 1) {
                        is_cold = true;
                        break;
                    }
                    if (check_rare_masks and inst_ops[i] == .call) {
                        if (c.callee_clobbers) |masks| {
                            if (auxs[i] < masks.len and ssa.frequency.marked(masks[auxs[i]])) {
                                is_cold = true;
                                break;
                            }
                        }
                    }
                }
            }
            if (is_cold) {
                cold[b] = true;
                any_cold = true;
                need_propagate = true;
            }
        }
        if (!any_cold) return &.{};

        if (need_propagate) {
            // Mark blocks unreachable from entry without crossing a cold seed.
            const visited = try c.tmp.alloc(bool, blocks.len);
            @memset(visited, false);
            const queue = try c.tmp.alloc(u32, blocks.len);
            queue[0] = 0;
            visited[0] = true;
            var q_len: usize = 1;
            var q_i: usize = 0;
            while (q_i < q_len) : (q_i += 1) {
                const b = queue[q_i];
                if (blocks[b].inst_end <= blocks[b].inst_start) continue;
                for (c.f.terminator(b).edges()) |next| {
                    if (next >= blocks.len or visited[next] or cold[next]) continue;
                    visited[next] = true;
                    queue[q_len] = next;
                    q_len += 1;
                }
            }
            for (1..blocks.len) |b| {
                if (!visited[b]) cold[b] = true;
            }
            // Pull in blocks whose every successor is cold.
            q_len = 0;
            for (1..blocks.len) |b| {
                if (!cold[b]) continue;
                queue[q_len] = @intCast(b);
                q_len += 1;
            }
            q_i = 0;
            while (q_i < q_len) : (q_i += 1) {
                for (c.f.predsOf(queue[q_i])) |p| {
                    if (p == 0 or cold[p]) continue;
                    for (c.f.terminator(p).edges()) |next| {
                        if (next != ssa.NONE and (next >= blocks.len or !cold[next])) break;
                    } else {
                        cold[p] = true;
                        queue[q_len] = p;
                        q_len += 1;
                    }
                }
            }
        }

        var list: ArrayListUnmanaged(peephole.ColdBlock) = .empty;
        for (1..blocks.len) |b| {
            if (!cold[b]) continue;
            if (c.jt_absorbed.len != 0 and c.jt_absorbed[b]) continue;
            if (c.jt_by_head.len != 0 and c.jt_by_head[b] != ssa.NONE) continue;
            if (c.shrink_wrap) |sw| if (b == sw.fast_block) continue;
            const start_off = starts[b];
            const end_off = if (b + 1 < starts.len) starts[b + 1] else exit;
            if (end_off <= start_off) continue;
            try list.append(c.tmp, .{
                .start_off = @intCast(start_off),
                .end_off = @intCast(end_off),
            });
        }
        return list.items;
    }

    fn run(lowering: *Lower, trace: ?*@import("../ir/explain.zig").Trace) !void {
        const whole = lowering.f;
        try lowering.plan();
        try lowering.computeYmmDirty();
        if (trace) |t| if (t.enabled and lowering.f != whole) try t.lower(lowering.f);
        try BitCount.prune(lowering.tmp, lowering.f, lowering.counts, lowering.use_count);
        const machine: Selected = if (lowering.strict) .{} else try selectScalar(lowering);
        try lowering.detectJumpTables(&machine);
        lowering.real_loc = lowering.loc;
        lowering.shrink_wrap = try lowering.planShrinkWrap(&machine);
        const machine_code = lowering.b;
        if (lowering.shrink_wrap == null) try lowering.emitPrologue();
        if (lowering.f.ret_type.isVector() or (lowering.strict and lowering.f.ret_type.isFloat())) {
            return error.UnsupportedOp;
        }
        const starts = try lowering.tmp.alloc(usize, lowering.f.blocks.items.len);
        var marks: ArrayListUnmanaged(check.Mark) = .empty;
        for (lowering.f.blocks.items, 0..) |blk, block_id| {
            starts[block_id] = machine_code.items.len;
            if (lowering.jt_absorbed.len != 0 and lowering.jt_absorbed[block_id]) continue;
            const pre_prologue = if (lowering.shrink_wrap) |sw|
                block_id == 0 or block_id == sw.fast_block
            else
                false;
            lowering.loc = if (pre_prologue) lowering.shrink_wrap.?.fast_locs else lowering.real_loc;
            lowering.ymm_dirty = if (lowering.block_ymm_dirty.len != 0) lowering.block_ymm_dirty[block_id] else false;
            var fused: ?Cond = null;
            var flag_cond: ?FlagCond = null;
            var held: mir.VReg = .zero;
            var skip: u8 = 0;
            for (blk.inst_start..blk.inst_end) |inst_index| {
                if (skip != 0) {
                    assert(regalloc.Save.atInst(lowering.call_saves, @intCast(inst_index)).len == 0);
                    skip -= 1;
                    continue;
                }
                const ssa_inst = lowering.f.insts.get(inst_index);
                const sel_op = if (lowering.strict) mir.Op.expand else machine.m.op(@intCast(inst_index));
                // The `ret` of a tail call is the jump of its call, and the check reads both as one.
                if (check.on and
                    fused == null and
                    held == .zero and
                    ssa_inst.op != .block and
                    !(ssa_inst.op == .ret and ssa_inst.rhs == ssa.TAIL))
                {
                    try marks.append(lowering.tmp, .{
                        .inst = @intCast(inst_index),
                        .pos = @intCast(machine_code.items.len),
                        .own = lowering.ownConstant(&machine, inst_index),
                        .flags = sel_op == .flag_branch or sel_op == .flag_select,
                    });
                }
                const call_saves = regalloc.Save.atInst(lowering.call_saves, @intCast(inst_index));
                for (call_saves) |save| {
                    if (save.store and save.place.tag == .spill) {
                        assert(save.place.val + 8 <= @as(u32, @intCast(lowering.frame)));
                        if (save.register >= regalloc_check.FP) {
                            try floats.storeXmmMem(
                                lowering,
                                @intCast(save.register - regalloc_check.FP),
                                .rsp,
                                @intCast(save.place.val),
                                false,
                            );
                        } else {
                            try enc.storeRsp64(
                                machine_code,
                                lowering.a,
                                @fromBackingInt(@intCast(save.register)),
                                @intCast(save.place.val),
                            );
                        }
                    }
                }
                try lowering.emitInst(
                    &machine,
                    block_id,
                    blk.inst_end,
                    inst_index,
                    ssa_inst,
                    &fused,
                    &flag_cond,
                    &held,
                    &skip,
                );
                for (call_saves) |save| {
                    if (save.load) {
                        if (save.place.tag == .spill) {
                            assert(save.place.val + 8 <= @as(u32, @intCast(lowering.frame)));
                        } else {
                            assert(save.place.tag == .remat);
                        }
                        try lowering.emitMove(.{ .tag = .reg, .val = save.register }, save.place);
                    }
                }
            }
            assert(flag_cond == null);
            assert(held == .zero);
            assert(skip == 0);
        }
        lowering.loc = lowering.real_loc;
        const exit = machine_code.items.len;
        if (lowering.fuel) try lowering.finish();
        for (lowering.edges.items) |e| {
            try patch(machine_code, e.end, if (e.block) |block_id| starts[block_id] else exit);
        }
        for (lowering.jump_tables) |*jt| {
            while (machine_code.items.len % 4 != 0) try machine_code.append(lowering.a, 0xcc);
            jt.table_pos = math.cast(u32, machine_code.items.len) orelse return error.RipOutOfRange;
            try patch(machine_code, jt.lea_pos + 7, jt.table_pos);
            for (jt.targets) |target_blk| {
                const delta = @as(i64, @intCast(starts[target_blk])) - @as(i64, jt.table_pos);
                const rel32 = math.cast(i32, delta) orelse return error.BranchOutOfRange;
                var raw: [4]u8 = undefined;
                mem.writeInt(i32, &raw, rel32, .little);
                try machine_code.appendSlice(lowering.a, &raw);
            }
        }
        common.Landing.place(lowering.landings.items, starts);
        if (check.on) {
            const check_tables = try lowering.tmp.alloc(regalloc_check.Input.JumpTable, lowering.jump_tables.len);
            for (lowering.jump_tables, check_tables) |jt, *dst| {
                dst.* = .{
                    .head = jt.head,
                    .scrutinee = jt.scrutinee,
                    .min_val = jt.min_val,
                    .norm_pos = jt.norm_pos,
                    .cmp_pos = jt.cmp_pos,
                    .lea_pos = jt.lea_pos,
                    .jmp_pos = jt.jmp_pos,
                    .table_pos = jt.table_pos,
                    .exhaustive = jt.exhaustive,
                    .absorbed = jt.absorbed,
                    .targets = jt.targets,
                    .default_target = jt.default_target,
                };
            }
            try check.verify(
                lowering.a,
                lowering.f,
                if (lowering.strict) .strict else if (lowering.mode == .native_windows) .win64 else .sysv,
                lowering.real_loc,
                lowering.ipraMasks(),
                lowering.ipraFpMasks(),
                lowering.refs.items,
                .{
                    .code = machine_code.items,
                    .marks = marks.items,
                    .starts = starts,
                    .edges = lowering.edges.items,
                    .exit = exit,
                    .frame = @intCast(lowering.frame),
                    .alignment = lowering.alignment,
                    .framed = lowering.has_fp,
                    .allow_nonleaf_r15 = lowering.allow_nonleaf_r15,
                    .landings = lowering.landings.items,
                    .vectors = lowering.vec_regs,
                    .shrink_wrap = if (lowering.shrink_wrap) |sw| .{
                        .fast_block = sw.fast_block,
                        .slow_block = sw.slow_block,
                        .prologue_pos = sw.prologue_pos,
                    } else null,
                    .jump_tables = check_tables,
                },
                trace,
            );
        }
        if (!lowering.strict) {
            const cold_blocks = try lowering.collectColdBlocks(starts, exit);
            const peep_tables = try lowering.tmp.alloc(peephole.JumpTable, lowering.jump_tables.len);
            for (lowering.jump_tables, peep_tables) |jt, *dst| {
                const target_offs = try lowering.tmp.alloc(u32, jt.targets.len);
                for (jt.targets, target_offs) |t_blk, *off| off.* = @intCast(starts[t_blk]);
                dst.* = .{
                    .lea_off = jt.lea_pos,
                    .jmp_off = jt.jmp_pos,
                    .table_off = jt.table_pos,
                    .targets = target_offs,
                };
            }
            const fast_swap: ?peephole.FastReturnSwap = if (lowering.shrink_wrap) |sw|
                if (sw.fast_block == 1 and sw.prologue_pos < starts[1]) .{
                    .pro_off = sw.prologue_pos,
                    .fast_off = @intCast(starts[1]),
                    .fast_end = @intCast(if (2 < starts.len) starts[2] else exit),
                } else null
            else
                null;
            var cold_split: peephole.ColdSplit = if (lowering.split_branches) |branches|
                .{ .branches = branches }
            else
                undefined;
            const split_arg: ?*peephole.ColdSplit = if (lowering.split_cold and
                lowering.shrink_wrap == null and
                lowering.split_branches != null)
                &cold_split
            else
                null;
            try peephole.optimize(
                lowering.tmp,
                lowering.a,
                machine_code,
                lowering.cpu,
                .strict,
                .{
                    .refs = lowering.refs.items,
                    .landings = lowering.landings.items,
                    .cold_blocks = cold_blocks,
                    .jump_tables = peep_tables,
                    .fast_return_swap = fast_swap,
                    .code_end = @intCast(exit),
                    .split_cold = split_arg,
                    .align_loops = !lowering.f.attrs.cold,
                    .win = lowering.target() == .win64,
                    .spill_start = lowering.spill_start,
                    .spill_end = lowering.spill_end,
                },
            );
            lowering.cold_split_offset = if (split_arg != null) cold_split.offset else 0;
        }
    }

    fn emitInst(
        lowering: *Lower,
        machine: *const Selected,
        block_id: usize,
        inst_end: u32,
        inst_index: usize,
        ssa_inst: ssa.Inst,
        fused: *?Cond,
        flag_cond: *?FlagCond,
        held: *mir.VReg,
        skip: *u8,
    ) CodegenError!void {
        const machine_code = lowering.b;
        const a = lowering.a;
        if (lowering.counts.len != 0) switch (lowering.counts[inst_index]) {
            .ordinary => {},
            .dead => return,
            .count => |scan| {
                const dst = lowering.loc[inst_index];
                const result = try emitCount(lowering, scan, dst);
                try lowering.emitMove(dst, register(result));
                return;
            },
            .swap => |word| {
                const dst = lowering.loc[inst_index];
                const dst_reg: Reg = if (!lowering.strict and isGpReg(dst)) reg(dst) else .rax;
                switch (word.width) {
                    .w64 => {
                        try lowering.read(word.src, dst_reg);
                        try enc.bswapReg64(machine_code, a, dst_reg);
                    },
                    .w32 => {
                        try lowering.read(word.src, dst_reg);
                        try enc.bswapReg32(machine_code, a, dst_reg);
                    },
                    .w16 => {
                        const zero_hi = BitCount.init(lowering.f).knownZeroUpper16(word.src);
                        if (!zero_hi and isGpReg(lowering.loc[word.src])) {
                            try enc.movzx16(machine_code, a, dst_reg, reg(lowering.loc[word.src]));
                        } else {
                            try lowering.read(word.src, dst_reg);
                            if (!zero_hi) try enc.movzx16(machine_code, a, dst_reg, dst_reg);
                        }
                        try enc.rorImm16(machine_code, a, dst_reg, 8);
                    },
                }
                try lowering.emitMove(dst, register(dst_reg));
                return;
            },
        };
        if (ssa_inst.ty.isVector() or (lowering.strict and (ssa_inst.ty == .u16 or ssa_inst.ty.isFloat()))) {
            return error.UnsupportedOp;
        }
        if (lowering.pair_kind.len != 0 and lowering.pair_kind[inst_index] == .ret) {
            try lowering.emitFusedPairRet(inst_index);
            skip.* = 2;
            return;
        }
        const selected = if (lowering.strict)
            arithmetic(lowering.f, @intCast(inst_index)) orelse mir.Inst{ .op = .expand }
        else
            machine.m.get(@intCast(inst_index));
        if (selected.op == .folded) return;
        if (!lowering.strict and
            lowering.jt_by_head.len != 0 and
            lowering.jt_by_head[block_id] != ssa.NONE and
            inst_index + 2 == inst_end)
        {
            fused.* = .e;
            return;
        }
        if (!lowering.strict and
            lowering.use_count[inst_index] == 1 and
            inst_index + 1 < inst_end and
            lowering.f.insts.items(.op)[inst_index + 1] == .branch and
            lowering.f.insts.items(.lhs)[inst_index + 1] == inst_index)
        {
            if (condition(ssa_inst.op) != null) {
                fused.* = try emitCompare(lowering, machine, inst_index, ssa_inst);
                return;
            }
            fused.* = try floats.compare(lowering, ssa_inst);
            if (fused.* != null) return;
        }
        // Fuse a single-use load (plain or SIB-indexed) directly into an adjacent scalar FP op
        // (`load + reinterpret + fp`), float XMM load (`load + reinterpret`), or 64-bit integer ALU op.
        if (!lowering.strict and
            (ssa_inst.op == .load64 or ssa_inst.op == .load32) and
            lowering.use_count[inst_index] == 1 and
            inst_index + 1 < inst_end and
            (lowering.counts.len == 0 or
                (lowering.counts[inst_index] == .ordinary and lowering.counts[inst_index + 1] == .ordinary)))
        {
            const next_inst = lowering.f.insts.get(inst_index + 1);
            const want_ty: ssa.IrType = if (ssa_inst.op == .load32) .f32 else .f64;
            if (ssa_inst.ty != .u16 and
                next_inst.op == .reinterpret and
                next_inst.lhs == inst_index and
                next_inst.ty == want_ty)
            {
                if (try tryFoldMemFp(lowering, machine, inst_end, inst_index, ssa_inst, selected, want_ty, held)) {
                    skip.* = 2;
                    return;
                }
                if (floats.xmmHome(lowering.loc[inst_index + 1])) |dst_xmm| {
                    if (selected.op == .ldr_index) {
                        const disp = machine.memDisp(inst_index, ssa_inst.rhs);
                        const resolved = try resolveIndexedBase(
                            lowering,
                            selected.lhs.id(),
                            disp,
                            selected.rhs != .zero,
                            ssa_inst.op.accessWidth(),
                        );
                        if (selected.rhs == .zero) {
                            try floats.loadXmmMem(lowering, dst_xmm, resolved.base, resolved.disp, want_ty == .f32);
                        } else {
                            const index = try lowering.regOr(selected.rhs.id(), .r11);
                            const scale: enc.Scale = @fromBackingInt(@intCast(selected.shift.amount));
                            try floats.loadXmmIndexed(
                                lowering,
                                dst_xmm,
                                resolved.base,
                                index,
                                scale,
                                resolved.disp,
                                want_ty == .f32,
                            );
                        }
                    } else {
                        try loadFloatMem(lowering, ssa_inst, dst_xmm, want_ty == .f32);
                    }
                    skip.* = 1;
                    return;
                }
            } else if (try tryFoldMemAlu(lowering, machine, inst_end, inst_index, ssa_inst, selected, held.*, skip)) {
                return;
            } else if ((lowering.jt_by_head.len == 0 or lowering.jt_by_head[block_id] == ssa.NONE) and
                try tryFoldMemCmp(
                    lowering,
                    machine,
                    inst_end,
                    inst_index,
                    ssa_inst,
                    selected,
                    held.*,
                    fused,
                    skip,
                ))
            {
                return;
            }
        }
        if (!lowering.strict and ssa_inst.op == .const_u64) {
            const dst = lowering.loc[inst_index];
            if (floats.xmmHome(dst)) |dst_xmm| {
                const val = lowering.f.constValueAt(inst_index);
                if (val == 0) {
                    try floats.pxorZero(lowering, dst_xmm);
                } else {
                    try enc.movImmAuto(machine_code, a, .rax, val);
                    try floats.movGprToXmm(lowering, dst_xmm, .rax, ssa_inst.ty == .f32);
                }
                return;
            }
            if (dst.tag != .none and dst.tag != .remat) {
                try lowering.emitMove(dst, .{ .tag = .remat, .val = @intCast(inst_index) });
            }
            return;
        }
        if (!lowering.strict and ssa_inst.op == .add and
            selected.op == .add and
            selected.shift.amount == 0 and
            machine.dispAt(inst_index) == null and
            machine.narrow32At(inst_index) == null and
            machine.flagCarryAt(inst_index).op == .none and
            machine.threeWayAt(inst_index).kind == .none and
            stackAddOffset(lowering.f, @intCast(inst_index)) != null)
        {
            const dst = lowering.loc[inst_index];
            if (dst.tag != .none and dst.tag != .remat) {
                try lowering.emitMove(dst, .{ .tag = .remat, .val = @intCast(inst_index) });
            }
            return;
        }
        // From a slot into its register, and not by way of rax. A copy of 16 bits may have to cut.
        if (ssa_inst.op == .copy and ssa_inst.ty != .u16) {
            if (lowering.loc[inst_index].tag != .none) {
                try lowering.emitMoveKind(
                    lowering.loc[inst_index],
                    lowering.loc[ssa_inst.lhs],
                    ssa_inst.ty == .f32,
                );
            }
            return;
        }
        var result: Reg = .rax;
        if (selected.op == .fp) {
            if (lowering.strict) return error.UnsupportedOp;
            try floats.arithmetic(lowering, inst_index, selected, held.*);
            held.* = if (selected.fp.forward) mir.VReg.of(@intCast(inst_index)) else .zero;
            return;
        } else if (selected.op == .cmp_select) {
            const cmp_idx = selected.lhs.id();
            const cc = try emitCompare(lowering, machine, cmp_idx, lowering.f.insts.get(cmp_idx));
            result = try emitCmov(
                lowering,
                cc,
                lowering.loc[inst_index],
                ssa_inst.ty,
                ssa_inst.rhs,
                ssa_inst.aux,
            );
        } else if (selected.op == .sbfx) {
            result = try emitSbfx(lowering, machine, inst_index, selected, lowering.loc[inst_index]);
        } else if (selected.op == .ldr_index or selected.op == .str_index) {
            const off = if (selected.op == .str_index) ssa_inst.aux else ssa_inst.rhs;
            result = try emitIndexedMem(lowering, inst_index, ssa_inst, selected, machine.memDisp(inst_index, off));
        } else if (selected.op == .adds_adc or selected.op == .subs_sbc) {
            try emitCarryChain(lowering, inst_index, selected);
            skip.* = @intCast(selected.result.id() - inst_index);
            return;
        } else if (selected.op == .cmp_flags) {
            try emitFlagCompare(lowering, ssa_inst, machine.flagCarryAt(inst_index).cmp_kind);
            if (condition(ssa_inst.op)) |cc| {
                const uses = machine.flagSelectUses(inst_index);
                if (uses != 0) flag_cond.* = .{ .cc = cc, .uses = uses };
            }
            return;
        } else if (machine.threeWayAt(inst_index).kind != .none) {
            result = try emitThreeWay(lowering, selected, machine.threeWayAt(inst_index), lowering.loc[inst_index]);
        } else if (machine.flagCarryAt(inst_index).op != .none) {
            try emitFlagCarry(lowering, inst_index, selected.lhs.id(), machine.flagCarryAt(inst_index).op);
            return;
        } else if (selected.op == .adds_flags or selected.op == .subs_flags or selected.op == .signed_value) {
            const ovf = machine.overflowAt(inst_index).?;
            try emitOverflow(lowering, ovf);
            if (!ovf.materialize) flag_cond.* = .{ .cc = ovf.cc, .uses = 1 };
            skip.* = @intCast(ovf.last - inst_index);
            return;
        } else if (selected.op == .flag_branch) {
            assert(flag_cond.* != null);
            const fc = &flag_cond.*.?;
            assert(fc.uses == 1);
            fused.* = fc.cc;
            flag_cond.* = null;
            return lowering.emitControl(block_id, inst_index, ssa_inst, fused);
        } else if (selected.op == .flag_select) {
            assert(flag_cond.* != null);
            const fc = &flag_cond.*.?;
            assert(fc.uses > 0);
            const cc = fc.cc;
            fc.uses -= 1;
            if (fc.uses == 0) flag_cond.* = null;
            result = try emitCmov(
                lowering,
                cc,
                lowering.loc[inst_index],
                ssa_inst.ty,
                ssa_inst.rhs,
                ssa_inst.aux,
            );
        } else if (selected.op == .neon) {
            const mem_addr: floats.VecMemAddr = .{
                .base = selected.lhs.id(),
                .index = if (selected.rhs == .zero) ssa.NONE else selected.rhs.id(),
                .scale = @fromBackingInt(@intCast(selected.shift.amount)),
                .disp = machine.dispAt(inst_index) orelse 0,
            };
            if (!try lowering.emitCall(inst_index, ssa_inst, mem_addr, null, skip)) return;
        } else if (selected.op != .expand) {
            result = try emitAlu(
                lowering,
                selected,
                machine.dispAt(inst_index),
                machine.bmiAt(inst_index),
                lowering.loc[inst_index],
                ssa_inst.ty,
                machine.narrow32At(inst_index) != null,
            );
        } else if (machine.narrow32At(inst_index)) |src_id| {
            const src_inst = lowering.f.insts.get(src_id);
            result = switch (ssa_inst.op) {
                .bit_and => switch (src_inst.op) {
                    .mul => try emitMul(lowering, lowering.loc[inst_index], src_inst, true),
                    .shl => try emitShift(lowering, inst_index, ssa_inst, src_id),
                    else => unreachable,
                },
                .lsr => try emitShift(lowering, inst_index, ssa_inst, src_id),
                else => unreachable,
            };
        } else switch (ssa_inst.op) {
            .block, .param, .nop, .argument_area, .stack_alloc, .phi => return,
            .jump, .unwind, .branch, .trap, .ret => return lowering.emitControl(block_id, inst_index, ssa_inst, fused),
            // The unwinder put it in rax, where a result is stored from below.
            .caught => {},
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
            => result = try memoryOp(lowering, inst_index, ssa_inst),
            .fcmp_eq,
            .fcmp_ne,
            .fcmp_lt,
            .fcmp_le,
            .reinterpret,
            .float_resize,
            .u64_to_f64,
            .i64_to_f64,
            .f64_to_u64,
            .f64_to_i64,
            => {
                if (lowering.strict) return error.UnsupportedOp;
                try floats.emit(lowering, inst_index, ssa_inst);
                return;
            },
            .adds_c, .subs_b, .atomic_fence => if (lowering.strict)
                return error.UnsupportedOp
            else
                try ops.emit(lowering, ssa_inst),
            .atomic_load,
            .atomic_store,
            .atomic_rmw_add,
            .atomic_rmw_sub,
            .atomic_rmw_xchg,
            .atomic_rmw_and,
            .atomic_rmw_or,
            .atomic_rmw_xor,
            .atomic_cas,
            => if (lowering.strict)
                return error.UnconfinedMemForbiddenInSfi
            else
                try ops.emit(lowering, ssa_inst),
            .memchr => {
                if (lowering.strict) return error.UnconfinedMemForbiddenInSfi;
                try ops.emit(lowering, ssa_inst);
                if (lowering.dirtiesUpper(inst_index)) lowering.ymm_dirty = true;
            },
            .fn_ptr, .str_ptr, .global_addr, .extern_addr => {
                if (lowering.strict) return error.UnsupportedOp;
                const dst = lowering.loc[inst_index];
                if (dst.tag != .none and dst.tag != .remat) {
                    try lowering.emitMove(dst, .{ .tag = .remat, .val = @intCast(inst_index) });
                }
                return;
            },
            .thread_addr => {
                if (lowering.strict) return error.UnsupportedOp;
                try lowering.emitVzeroupperIfDirty();
                const code_offset = math.cast(u32, machine_code.items.len) orelse return error.RipOutOfRange;
                try machine_code.appendNTimes(a, 0x90, image.thread_site); // NOP
                try lowering.refs.append(a, .{ .global = .{
                    .word_idx = code_offset,
                    .target = .{ .thread = ssa_inst.lhs },
                    .rd = 0,
                    .site = lowering.refSite(inst_index),
                } });
            },
            .v128, .vfma, .encoded, .load128, .peek128, .store128 => return error.UnsupportedOp,
            .call, .call_indirect, .syscall, .vector => {
                const mem_fold: ?floats.VecMemFold = if (ssa_inst.op == .vector)
                    if (machine.vecMemAt(inst_index)) |vm| .{ .arg_idx = vm.arg_idx, .addr = vm.addr } else null
                else
                    null;
                if (!try lowering.emitCall(inst_index, ssa_inst, null, mem_fold, skip)) return;
            },
            .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => if (!lowering.strict) {
                const cc = try emitCompare(lowering, machine, inst_index, ssa_inst);
                const dst = lowering.loc[inst_index];
                const cmp_dst_reg: Reg = if (dst.tag == .reg and ssa_inst.ty != .u16) reg(dst) else .rax;
                // Zero `cmp_dst_reg` without touching RFLAGS so `setcc` produces 0/1 and preserves flags.
                try enc.movImm32(machine_code, a, cmp_dst_reg, 0);
                try enc.setccReg(machine_code, a, cc, cmp_dst_reg);
                const uses = machine.flagSelectUses(inst_index);
                if (uses != 0) flag_cond.* = .{ .cc = cc, .uses = uses };
                result = cmp_dst_reg;
            } else {
                result = try instruction(lowering, inst_index, ssa_inst);
            },
            else => result = try instruction(lowering, inst_index, ssa_inst),
        }
        if (ssa_inst.op.producesValue()) {
            if (ssa_inst.ty == .u16 and result == .rax) try scalar.narrow(lowering);
            try lowering.emitMoveKind(lowering.loc[inst_index], register(result), ssa_inst.ty == .f32);
        }
    }

    fn emitControl(
        lowering: *Lower,
        block_id: usize,
        inst_index: usize,
        ssa_inst: ssa.Inst,
        fused: *?Cond,
    ) CodegenError!void {
        const machine_code = lowering.b;
        const a = lowering.a;
        switch (ssa_inst.op) {
            .jump => {
                if (!lowering.cpu.avx) try lowering.emitVzeroupperIfDirty();
                try lowering.edge(block_id, ssa_inst.aux);
            },
            .unwind => {
                if (lowering.strict) return error.UnsupportedOp;
                if (!lowering.cpu.avx) try lowering.emitVzeroupperIfDirty();
                try lowering.carry(block_id, ssa_inst.aux);
                // A landing pad costs a returning call nothing.
                if (ssa_inst.aux != block_id + 1) try lowering.hop(ssa_inst.aux);
            },
            .branch => {
                if (!lowering.cpu.avx) try lowering.emitVzeroupperIfDirty();
                if (lowering.jt_by_head.len != 0 and lowering.jt_by_head[block_id] != ssa.NONE) {
                    const jt = &lowering.jump_tables[lowering.jt_by_head[block_id]];
                    const idx_reg: Reg = if (jt.min_val == 0) try lowering.regOr(jt.scrutinee, .rax) else blk: {
                        try lowering.read(jt.scrutinee, .rax);
                        break :blk .rax;
                    };
                    assert(idx_reg != .rsp);
                    assert(idx_reg != .r10);
                    jt.norm_pos = math.cast(u32, machine_code.items.len) orelse return error.BranchOutOfRange;
                    if (jt.min_val != 0) {
                        assert(!jt.exhaustive);
                        if (math.cast(i32, @as(i64, @bitCast(jt.min_val)))) |imm_min| {
                            try enc.subImm64(machine_code, a, .rax, imm_min);
                        } else {
                            try enc.movImm64(machine_code, a, .r10, jt.min_val);
                            try enc.subReg64(machine_code, a, .rax, .r10);
                        }
                    }
                    jt.cmp_pos = math.cast(u32, machine_code.items.len) orelse return error.BranchOutOfRange;
                    var out_of_range: usize = 0;
                    if (!jt.exhaustive) {
                        try enc.cmpImm64(machine_code, a, idx_reg, @intCast(jt.span));
                        try enc.jccRel32(machine_code, a, .a, 0);
                        out_of_range = machine_code.items.len;
                    }
                    jt.lea_pos = math.cast(u32, machine_code.items.len) orelse return error.RipOutOfRange;
                    try enc.leaRipRel32(machine_code, a, .r10, 0);
                    try enc.loadSextIndexed32(machine_code, a, .rax, .r10, idx_reg, .x4, 0);
                    try enc.addReg64(machine_code, a, .r10, .rax);
                    jt.jmp_pos = math.cast(u32, machine_code.items.len) orelse return error.BranchOutOfRange;
                    try enc.jmpReg64(machine_code, a, .r10);
                    if (!jt.exhaustive) {
                        try patch(machine_code, out_of_range, machine_code.items.len);
                        try lowering.hop(jt.default_target);
                    }
                    fused.* = null;
                    return;
                }
                if (block_id == 0) {
                    if (lowering.shrink_wrap) |*sw| {
                        const fast_is_true = ssa_inst.rhs == sw.fast_block;
                        if (fused.*) |cc| {
                            const slow_cc: Cond = if (fast_is_true) @fromBackingInt(@backingInt(cc) ^ 1) else cc;
                            try enc.jccRel32(machine_code, a, slow_cc, 0);
                            fused.* = null;
                        } else {
                            const r = try lowering.regOr(ssa_inst.lhs, .rax);
                            try enc.testReg64(machine_code, a, r, r);
                            try enc.jccRel32(machine_code, a, if (fast_is_true) .e else .ne, 0);
                        }
                        const to_slow = machine_code.items.len;
                        try lowering.hop(sw.fast_block);
                        try patch(machine_code, to_slow, machine_code.items.len);
                        sw.prologue_pos = math.cast(u32, machine_code.items.len) orelse return error.BranchOutOfRange;
                        lowering.loc = lowering.real_loc;
                        try lowering.emitPrologue();
                        try lowering.edge(0, sw.slow_block);
                        return;
                    }
                }
                var unordered_false: ?usize = null;
                if (fused.*) |cc| {
                    // UCOMISD sets parity on unordered. NaN != x
                    // skips JE, while NaN == x takes the false edge.
                    switch (lowering.f.insts.items(.op)[ssa_inst.lhs]) {
                        .fcmp_eq => {
                            try enc.jccRel32(machine_code, a, .p, 0);
                            unordered_false = machine_code.items.len;
                        },
                        .fcmp_ne => try enc.jccRel8(machine_code, a, .p, 6),
                        else => {},
                    }
                    try enc.jccRel32(machine_code, a, @fromBackingInt(@backingInt(cc) ^ 1), 0);
                    fused.* = null;
                } else {
                    const r = try lowering.regOr(ssa_inst.lhs, .rax);
                    try enc.testReg64(machine_code, a, r, r);
                    try enc.jccRel32(machine_code, a, .e, 0);
                }
                const end = machine_code.items.len;
                try lowering.edge(block_id, ssa_inst.rhs);
                try patch(machine_code, end, machine_code.items.len);
                if (unordered_false) |site| try patch(machine_code, site, machine_code.items.len);
                try lowering.edge(block_id, ssa_inst.aux);
            },
            .trap => try machine_code.appendSlice(a, "\x0f\x0b"),
            .ret => {
                // Its call jumped already. Without the call right before it, the frame would grow.
                if (ssa_inst.rhs == ssa.TAIL) {
                    if (inst_index == 0 or !lowering.f.tailCall(inst_index - 1)) return error.TailCallLost;
                    return;
                }
                try lowering.emitVzeroupperIfDirty();
                if (lowering.f.ret_type.isPair()) {
                    if (lowering.strict or
                        lowering.f.ret_type.parts() != 2 or
                        !lowering.f.pairSlot(ssa_inst.lhs, lowering.f.ret_type))
                    {
                        return error.UnsupportedOp;
                    }
                    const slot = lowering.loc[ssa_inst.lhs];
                    if (slot.tag != .stack_obj) return error.UnsupportedOp;
                    if (lowering.f.ret_type != .pair64) {
                        if (lowering.row().records == .integer) return error.UnsupportedOp;
                        try scalar.returnPair(lowering, lowering.f.ret_type, slot.val);
                    } else {
                        try enc.loadRsp64(machine_code, a, .rax, @intCast(slot.val));
                        try enc.loadRsp64(machine_code, a, .rdx, @intCast(slot.val + 8));
                        if (lowering.row().wide_result == .vector) {
                            try scalar.toXmm(lowering, 0, .f64);
                            try floats.movGprToXmm(lowering, 1, .rdx, false);
                            try floats.punpcklqdq(lowering, 0, 1);
                        }
                    }
                } else if (ssa_inst.lhs != ssa.NONE) {
                    if (lowering.f.ret_type.isFloat()) {
                        try lowering.readXmm(ssa_inst.lhs, 0, lowering.f.ret_type == .f32);
                    } else {
                        try lowering.read(ssa_inst.lhs, .rax);
                    }
                }
                if (lowering.shrink_wrap) |sw| {
                    if (block_id == sw.fast_block) {
                        try enc.ret(machine_code, a);
                        return;
                    }
                }
                try lowering.finish();
            },
            else => unreachable,
        }
    }

    fn planPairFastpath(c: *Lower, allocation: anytype) !void {
        assert(!c.strict);
        const f = c.f;
        const n = f.insts.len;
        const inst_ops = f.insts.items(.op);
        const lhs = f.insts.items(.lhs);
        const rhs = f.insts.items(.rhs);
        const aux = f.insts.items(.aux);
        const tys = f.insts.items(.ty);

        var has_pair = f.ret_type.isPair() and f.ret_type.parts() == 2;
        var has_slot = false;
        for (inst_ops, tys) |op, ty| {
            if (op == .stack_alloc) has_slot = true;
            if ((op == .call or op == .call_indirect) and ty.isPair() and ty.parts() == 2) has_pair = true;
        }
        if (!has_pair or !has_slot) return;

        const eligible = try c.tmp.alloc(bool, n);
        const used_by_pair = try c.tmp.alloc(bool, n);
        const kind = try c.tmp.alloc(PairKind, n);
        const skip_cnt = try c.tmp.alloc(u8, n);
        @memset(eligible, false);
        @memset(used_by_pair, false);
        @memset(kind, .none);
        @memset(skip_cnt, 0);

        for (inst_ops, 0..) |op, i| {
            if (op == .stack_alloc and allocation.locs[i].tag == .stack_obj and
                (c.register_save == null or c.register_save.? != i) and
                (c.vec_regs.len == 0 or c.vec_regs[i] == 0))
            {
                eligible[i] = true;
            }
        }

        const ret_ok = f.ret_type.isPair() and f.ret_type.parts() == 2 and
            (f.ret_type == .pair64 or c.row().records != .integer);
        for (f.blocks.items) |blk| {
            var i: usize = blk.inst_start + 1;
            while (i < blk.inst_end) : (i += 1) {
                const op = inst_ops[i];
                if ((op == .call or op == .call_indirect) and tys[i].isPair() and tys[i].parts() == 2 and
                    !f.tailCall(i) and !f.unwinds(i))
                {
                    const called = c.callRow(i);
                    if (tys[i] != .pair64 and called.records == .integer) continue;
                    const all = f.callArgsOf(i);
                    if (all.len == 0) continue;
                    const slot = all[0];
                    if (!f.pairSlot(slot, tys[i]) or !eligible[slot]) continue;
                    const loads = c.matchPairCallLoads(allocation, i, blk.inst_end, slot);
                    kind[i] = .call;
                    skip_cnt[i] = loads;
                    for (i + 1..i + 1 + loads) |j| kind[j] = .member;
                    used_by_pair[slot] = true;
                    i += loads;
                } else if (ret_ok and op == .store64 and i + 2 == blk.inst_end - 1 and
                    inst_ops[i + 1] == .store64 and inst_ops[i + 2] == .ret and rhs[i + 2] != ssa.TAIL)
                {
                    const slot = lhs[i + 2];
                    if (!f.pairSlot(slot, f.ret_type) or !eligible[slot]) continue;
                    if (lhs[i] != slot or lhs[i + 1] != slot) continue;
                    if (!((aux[i] == 0 and aux[i + 1] == 8) or (aux[i] == 8 and aux[i + 1] == 0))) continue;
                    if (rhs[i] == slot or rhs[i + 1] == slot) continue;
                    if (tys[rhs[i]] == .f32 or tys[rhs[i + 1]] == .f32) continue;
                    if (regalloc.Save.atInst(allocation.saves, @intCast(i)).len != 0 or
                        regalloc.Save.atInst(allocation.saves, @intCast(i + 1)).len != 0 or
                        regalloc.Save.atInst(allocation.saves, @intCast(i + 2)).len != 0) continue;
                    kind[i] = .ret;
                    skip_cnt[i] = 2;
                    kind[i + 1] = .member;
                    kind[i + 2] = .member;
                    used_by_pair[slot] = true;
                    i += 2;
                }
            }
        }

        // Disqualify any stack_alloc referenced anywhere outside its fused pair-call / pair-return groups.
        for (inst_ops, 0..) |op, i| switch (kind[i]) {
            .call => {
                for (f.callArgsOf(i)[1..]) |v| {
                    if (v < n) {
                        eligible[v] = false;
                    }
                }
                if (op == .call_indirect and aux[i] < n) eligible[aux[i]] = false;
            },
            .ret => {
                if (rhs[i] < n) eligible[rhs[i]] = false;
            },
            .member => {
                if (op == .store64 and rhs[i] < n) eligible[rhs[i]] = false;
            },
            .none => {
                var it = f.operands(i);
                while (it.next()) |ref| {
                    if (ref.value < n) {
                        eligible[ref.value] = false;
                    }
                }
            },
        };

        var elided: u32 = 0;
        for (inst_ops, 0..) |op, i| {
            if (kind[i] == .call) {
                const slot = f.callArgsOf(i)[0];
                if (!eligible[slot]) {
                    const cnt = skip_cnt[i];
                    kind[i] = .none;
                    skip_cnt[i] = 0;
                    for (i + 1..i + 1 + cnt) |j| kind[j] = .none;
                }
            } else if (kind[i] == .ret) {
                const slot = lhs[i + 2];
                if (!eligible[slot]) {
                    kind[i] = .none;
                    skip_cnt[i] = 0;
                    kind[i + 1] = .none;
                    kind[i + 2] = .none;
                }
            } else if (op == .stack_alloc and eligible[i] and used_by_pair[i]) {
                allocation.locs[i] = .{};
                elided += 1;
            }
        }
        if (elided == 0) return;
        try allocation.compactStackObjects(f);
        c.pair_kind = kind;
        c.pair_skip = skip_cnt;
    }

    fn matchPairCallLoads(c: *const Lower, allocation: anytype, call_idx: usize, blk_end: u32, slot: u32) u8 {
        const inst_ops = c.f.insts.items(.op);
        const lhs = c.f.insts.items(.lhs);
        const rhs = c.f.insts.items(.rhs);
        const tys = c.f.insts.items(.ty);
        const call_saves = regalloc.Save.atInst(allocation.saves, @intCast(call_idx));
        var seen_locs: [4]Loc = undefined;
        var seen_len: usize = 0;
        var count: u8 = 0;
        var j = call_idx + 1;
        while (j < blk_end and count < 4) : (j += 1) {
            if (regalloc.Save.atInst(allocation.saves, @intCast(j)).len != 0) break;
            const jop = inst_ops[j];
            switch (jop) {
                .load8, .load16, .load32, .load64 => {},
                else => break,
            }
            if (lhs[j] != slot or (rhs[j] != 0 and rhs[j] != 8)) break;
            if ((jop == .load32 or jop == .load64) and tys[j] == .u16) break;
            const loc = allocation.locs[j];
            if (loc.tag == .remat or loc.tag == .stack_obj) break;
            if (jop != .load64 and floats.xmmHome(loc) != null) break;
            if (loc.tag == .reg and (loc.val == @backingInt(Reg.rax) or
                loc.val == @backingInt(Reg.r10) or loc.val == @backingInt(Reg.r11))) break;
            var collides = false;
            if (loc.tag == .reg) {
                for (call_saves) |save| {
                    if (save.load and save.register == loc.val) {
                        collides = true;
                        break;
                    }
                }
            }
            if (loc.tag != .none) {
                for (seen_locs[0..seen_len]) |prev| {
                    if (prev.tag == loc.tag and prev.val == loc.val) {
                        collides = true;
                        break;
                    }
                }
            }
            if (collides) break;
            if (loc.tag != .none) {
                seen_locs[seen_len] = loc;
                seen_len += 1;
            }
            count += 1;
        }
        return count;
    }

    fn refSite(c: *const Lower, i: usize) u32 {
        return c.ref_sites.at(c.f, i);
    }

    /// Emits a call, syscall, or vector intrinsic. Returns true when `rax` should be stored into `loc[inst_index]`.
    fn emitCall(
        lowering: *Lower,
        inst_index: usize,
        ssa_inst: ssa.Inst,
        mem_addr: ?floats.VecMemAddr,
        mem_fold: ?floats.VecMemFold,
        skip: *u8,
    ) CodegenError!bool {
        const machine_code = lowering.b;
        const a = lowering.a;
        const all = lowering.f.callArgsOf(inst_index);
        const pair = ssa_inst.ty.isPair();
        if (pair and
            (ssa_inst.op == .syscall or
                ssa_inst.ty.parts() != 2 or
                all.len == 0 or
                !lowering.f.pairSlot(all[0], ssa_inst.ty)))
        {
            return error.UnsupportedOp;
        }
        const args = all[@intFromBool(pair)..];
        if (ssa_inst.op == .syscall or ssa_inst.op == .vector) {
            if (ssa_inst.op == .syscall and ssa_inst.aux == ssa.SMULH) {
                if (args.len != 2) return error.UnsupportedOp;
                try lowering.read(args[0], .rax);
                try lowering.read(args[1], .r10);
                try enc.imulWideReg64(machine_code, a, .r10);
                try lowering.emitMove(lowering.loc[inst_index], register(.rdx));
                return false;
            }
            if (ssa.Neon.decode(ssa_inst.aux)) |op| {
                if (ssa_inst.op == .syscall and
                    (ssa.VectorOp.isWideAny(ssa_inst.aux) or op == .vpair256 or op == .vlo128 or op == .vhi128 or
                        op == .vpair512 or op == .vlo256 or op == .vhi256))
                {
                    return error.UnsupportedOp;
                }
                assert(ssa_inst.ty != .u16);
                try floats.vector(lowering, op, ssa_inst.aux, args, mem_addr, mem_fold, lowering.loc[inst_index]);
                if (lowering.dirtiesUpper(inst_index)) lowering.ymm_dirty = true;
                return false;
            }
            if (ssa_inst.op == .vector) return error.UnsupportedOp;
        }
        try lowering.emitVzeroupperIfDirty();
        const direct_extern = ssa_inst.op == .call_indirect and
            !lowering.strict and
            lowering.f.insts.items(.op)[ssa_inst.aux] == .extern_addr;
        if (ssa_inst.op == .call_indirect and !direct_extern) try lowering.read(ssa_inst.aux, .r11);
        const called = lowering.callRow(inst_index);
        // A callee type names the convention or that there are unnamed arguments, not both.
        const variadic = ssa_inst.op == .call_indirect and
            (lowering.f.insts.items(.ty)[ssa_inst.aux] == .variadic_ptr or
                lowering.f.callConvention(inst_index) != .system);
        try scalar.arguments(
            lowering,
            args,
            if (ssa_inst.op == .syscall) ssa.convention.of(.sysv) else called,
            ssa_inst.op == .syscall,
            variadic,
        );
        if (ssa_inst.op != .syscall and lowering.f.tailCall(inst_index)) {
            // `become`: the frame is undone, and the callee returns to this function's caller. An
            // argument on the stack would lie in the frame.
            if (pair or variadic or lowering.strict or try scalar.stacked(lowering, args, called)) {
                return error.TailCallLost;
            }
            assert(regalloc.Save.atInst(lowering.call_saves, @intCast(inst_index)).len == 0);
            try lowering.undo();
            if (direct_extern) {
                try enc.jmpRipRel32(machine_code, a, 0);
                const code_offset = math.cast(u32, machine_code.items.len) orelse return error.RipOutOfRange;
                const ext_id = ssa_inst.aux;
                try lowering.refs.append(a, .{ .external = .{
                    .word_idx = code_offset - 4,
                    .sym_id = lowering.f.insts.items(.lhs)[ext_id],
                    .rd = 0,
                    .site = lowering.refSite(ext_id),
                } });
            } else if (ssa_inst.op == .call_indirect) {
                try enc.jmpReg64(machine_code, a, .r11);
            } else {
                try enc.jmpRel32(machine_code, a, 0);
                const code_offset = math.cast(u32, machine_code.items.len) orelse return error.BranchOutOfRange;
                try lowering.refs.append(a, .{ .call = .{
                    .word_idx = code_offset - 4,
                    .callee = ssa_inst.aux,
                    .site = lowering.refSite(inst_index),
                } });
            }
            return false;
        }
        if (ssa_inst.op == .syscall) {
            try enc.movImm32(machine_code, a, .rax, ssa_inst.aux);
            try enc.syscall(machine_code, a);
        } else if (direct_extern) {
            try enc.callRipRel32(machine_code, a, 0);
            const code_offset = math.cast(u32, machine_code.items.len) orelse return error.RipOutOfRange;
            const ext_id = ssa_inst.aux;
            try lowering.refs.append(a, .{ .external = .{
                .word_idx = code_offset - 4,
                .sym_id = lowering.f.insts.items(.lhs)[ext_id],
                .rd = 0,
                .site = lowering.refSite(ext_id),
            } });
        } else if (ssa_inst.op == .call_indirect) {
            try enc.callReg64(machine_code, a, .r11);
        } else {
            try enc.callRel32(machine_code, a, 0);
            const code_offset = math.cast(u32, machine_code.items.len) orelse return error.BranchOutOfRange;
            try lowering.refs.append(a, .{ .call = .{
                .word_idx = code_offset - 4,
                .callee = ssa_inst.aux,
                .site = lowering.refSite(inst_index),
            } });
        }
        if (lowering.f.unwinds(inst_index)) {
            try lowering.landings.append(
                a,
                .of(
                    lowering.f,
                    inst_index,
                    math.cast(u32, machine_code.items.len) orelse return error.BranchOutOfRange,
                ),
            );
        }
        if (pair) {
            if (lowering.pair_kind.len != 0 and lowering.pair_kind[inst_index] == .call) {
                try lowering.emitFusedPairCall(inst_index, ssa_inst, called, skip);
                return false;
            }
            const slot = lowering.loc[all[0]];
            if (slot.tag != .stack_obj) return error.UnsupportedOp;
            if (ssa_inst.ty != .pair64) {
                if (called.records == .integer) return error.UnsupportedOp;
                try scalar.receivePair(lowering, ssa_inst.ty, slot.val);
                return false;
            }
            if (called.wide_result == .vector) {
                try scalar.fromXmm(lowering, 0, .f64);
                try floats.psrldq(lowering, 0, 8);
                try floats.movXmmToGpr(lowering, .rdx, 0, false);
            }
            try enc.storeRsp64(machine_code, a, .rax, @intCast(slot.val));
            try enc.storeRsp64(machine_code, a, .rdx, @intCast(slot.val + 8));
            return false;
        }
        if (ssa_inst.ty.isFloat()) {
            const dst = lowering.loc[inst_index];
            if (dst.tag == .none) return false;
            if (floats.xmmHome(dst) != null or (dst.tag == .spill and ssa_inst.ty == .f64)) {
                try lowering.emitMove(dst, .{ .tag = .reg, .val = regalloc_check.FP });
                return false;
            }
            try scalar.fromXmm(lowering, 0, ssa_inst.ty);
        }
        return true;
    }

    fn emitPairLoad(lowering: *Lower, op: ssa.Op, dst: Loc, src: Reg) CodegenError!void {
        if (dst.tag == .none) return;
        const b = lowering.b;
        const a = lowering.a;
        if (op == .load64) return lowering.emitMove(dst, register(src));
        const target_reg: Reg = if (isGpReg(dst)) reg(dst) else .r11;
        switch (op) {
            .load32 => try enc.movReg32(b, a, target_reg, src),
            .load16 => try enc.movzx16(b, a, target_reg, src),
            .load8 => try enc.movzx8(b, a, target_reg, src),
            else => unreachable,
        }
        if (dst.tag == .spill) try enc.storeRsp64(b, a, target_reg, @intCast(dst.val));
    }

    fn emitFusedPairCall(
        lowering: *Lower,
        call_idx: usize,
        ssa_inst: ssa.Inst,
        called: *const ssa.convention.Convention,
        skip: *u8,
    ) CodegenError!void {
        assert(!lowering.strict);
        assert(lowering.loc[lowering.f.callArgsOf(call_idx)[0]].tag == .none);
        const n_loads = lowering.pair_skip[call_idx];
        skip.* = n_loads;
        if (n_loads == 0) return;

        const inst_ops = lowering.f.insts.items(.op);
        const rhs = lowering.f.insts.items(.rhs);
        var need0 = false;
        var need1 = false;
        for (call_idx + 1..call_idx + 1 + n_loads) |j| {
            if (lowering.loc[j].tag == .none) continue;
            if (rhs[j] == 0) need0 = true else need1 = true;
        }
        if (!need0 and !need1) return;

        var src0: Reg = .rax;
        var src1: Reg = .rdx;
        if (ssa_inst.ty == .pair64) {
            if (called.wide_result == .vector) {
                if (need0) try scalar.fromXmm(lowering, 0, .f64);
                if (need1) {
                    try floats.psrldq(lowering, 0, 8);
                    try floats.movXmmToGpr(lowering, .r10, 0, false);
                }
                src1 = .r10;
            }
        } else {
            assert(called.records != .integer);
            switch (ssa_inst.ty) {
                .pair_ff => {
                    if (need0) try scalar.fromXmm(lowering, 0, .f64);
                    if (need1) try floats.movXmmToGpr(lowering, .r10, 1, false);
                    src1 = .r10;
                },
                .pair_if => {
                    if (need1) try floats.movXmmToGpr(lowering, .r10, 0, false);
                    src1 = .r10;
                },
                .pair_fi => {
                    if (need1) try enc.movReg64(lowering.b, lowering.a, .r10, .rax);
                    if (need0) try scalar.fromXmm(lowering, 0, .f64);
                    src1 = .r10;
                },
                .pair_quad => {
                    if (need0) try floats.movXmmToGpr(lowering, .r10, 0, false);
                    if (need1) try scalar.fromHigh(lowering, 0);
                    src0 = .r10;
                    src1 = .rax;
                },
                else => unreachable,
            }
        }

        // Emit loads whose destination cannot overwrite `src0`/`src1` first, then any load targeting `src1` (`rdx`).
        for (0..2) |pass| {
            for (call_idx + 1..call_idx + 1 + n_loads) |j| {
                const dst = lowering.loc[j];
                if (dst.tag == .none) continue;
                const writes_src = dst.tag == .reg and (dst.val == @backingInt(src0) or dst.val == @backingInt(src1));
                if (writes_src != (pass == 1)) continue;
                try lowering.emitPairLoad(inst_ops[j], dst, if (rhs[j] == 0) src0 else src1);
            }
        }
    }

    fn emitFusedPairRet(lowering: *Lower, s0: usize) CodegenError!void {
        assert(!lowering.strict);
        assert(lowering.shrink_wrap == null);
        const aux = lowering.f.insts.items(.aux);
        const rhs = lowering.f.insts.items(.rhs);
        const s1 = s0 + 1;
        assert(lowering.f.insts.items(.op)[s0] == .store64);
        assert(lowering.f.insts.items(.op)[s1] == .store64);
        assert(lowering.f.insts.items(.op)[s0 + 2] == .ret);
        const v0 = if (aux[s0] == 0) rhs[s0] else rhs[s1];
        const v1 = if (aux[s0] == 0) rhs[s1] else rhs[s0];

        try lowering.emitVzeroupperIfDirty();
        const ty = lowering.f.ret_type;
        if (ty == .pair64) {
            // `rax` is never an allocated home, so reading `v0 -> rax` first preserves `rdx` if `v0` lived in `rdx`.
            try lowering.read(v0, .rax);
            try lowering.read(v1, .rdx);
            if (lowering.row().wide_result == .vector) {
                try scalar.toXmm(lowering, 0, .f64);
                try floats.movGprToXmm(lowering, 1, .rdx, false);
                try floats.punpcklqdq(lowering, 0, 1);
            }
        } else {
            assert(lowering.row().records != .integer);
            switch (ty) {
                .pair_quad => {
                    try lowering.read(v0, .rax);
                    try scalar.toXmm(lowering, 0, .f64);
                    try lowering.read(v1, .rax);
                    try scalar.toHigh(lowering, 0);
                },
                .pair_ff => {
                    try lowering.read(v0, .rax);
                    try scalar.toXmm(lowering, 0, .f64);
                    try lowering.read(v1, .rax);
                    try scalar.toXmm(lowering, 1, .f64);
                },
                .pair_if => {
                    try lowering.read(v1, .rax);
                    try scalar.toXmm(lowering, 0, .f64);
                    try lowering.read(v0, .rax);
                },
                .pair_fi => {
                    try lowering.read(v0, .rax);
                    try scalar.toXmm(lowering, 0, .f64);
                    try lowering.read(v1, .rax);
                },
                else => unreachable,
            }
        }
        try lowering.finish();
    }
};

test "x86 vector slots lower inline on both native ABIs" {
    const a = testing.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "vectors", &.{ .u64, .ptr }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const n = try b.param(0);
    const ptr = try b.param(1);
    const x = try b.vector(.viota64, n, ssa.NONE, try b.stackAlloc(16, 16));
    const y = try b.vector(.vload128, ptr, ssa.NONE, try b.stackAlloc(16, 16));
    const z = try b.vector(.vsplat64, n, ssa.NONE, try b.stackAlloc(16, 16));
    for ([_]ssa.VectorOp{
        .vmul_u64x2,
        .vadd_u64x2,
        .vadd_u32x4,
        .vmul_u32x4,
        .vmla_u32x4,
        .vadd_f64x2,
        .vmla_f64x2,
    }) |op| {
        _ = try b.vector(op, x, y, z);
    }
    _ = try b.vector(.vstore128, z, ptr, ssa.NONE);
    const sum = try b.vector(.vsum_f64x2, z, ssa.NONE, ssa.NONE);
    _ = try b.vector(.vsplat64, sum, ssa.NONE, z);
    try b.ret(try b.vector(.vsum_u64x2, z, ssa.NONE, ssa.NONE));
    const id = try m.addFunction(a, try b.finish());
    for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var c = try compileModule(a, &m, mode);
        defer c.deinit(a);
        const code = c.functionBytes(id);
        for ([_][]const u8{
            "\x0f\x7f",     "\x66\x0f\xf4",         "\x66\x0f\xd4",     "\x66\x0f\xfe",
            "\x66\x0f\x58", "\xc4\xe2\xf1\xa8\xc3", "\xf2\x0f\x58\xc1",
        }) |opcode| {
            try testing.expect(mem.count(u8, code, opcode) > 0);
        }
    }
}

test "x86 MFunc keeps scalar banks across blocks and sign extends only representable immediates" {
    const t = testing;
    const a = t.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "immediate", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.add(x, try b.constU64(127));
    const z = try b.sub(y, try b.constU64(128));
    try b.ret(try b.bitXor(z, try b.constU64(0x80000000)));
    const integer = try m.addFunction(a, try b.finish());

    var fp = try ssa.SsaBuilder.init(a, "root", &.{.f64}, .f64);
    defer fp.deinit();
    fp.switchToBlock(try fp.createBlock());
    const exit = try fp.createBlock();
    const root = try fp.fsqrt(try fp.param(0));
    try fp.jump(exit);
    fp.switchToBlock(exit);
    try fp.ret(try fp.fneg(try fp.fadd(root, root)));
    const double = try m.addFunction(a, try fp.finish());
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        const bytes = code.functionBytes(integer);
        const add_imm: []const u8 = if (mode == .native) "\x48\x83\xc7\x7f" else "\x48\x83\xc1\x7f";
        const sub_imm: []const u8 = if (mode == .native)
            "\x48\x81\xef\x80\x00\x00\x00"
        else
            "\x48\x81\xe9\x80\x00\x00\x00";
        const bad_xor: []const u8 = if (mode == .native)
            "\x48\x81\xf7\x00\x00\x00\x80"
        else
            "\x48\x81\xf1\x00\x00\x00\x80";
        try t.expect(mem.find(u8, bytes, add_imm) != null);
        try t.expect(mem.find(u8, bytes, sub_imm) != null);
        try t.expect(mem.find(u8, bytes, bad_xor) == null);
        const fp_bytes = code.functionBytes(double);
        try t.expect(mem.find(u8, fp_bytes, "\xf2\x0f\x51") != null);
        try t.expect(mem.find(u8, fp_bytes, "\x66\x48\x0f\x7e") == null);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const run = try arena.getFn(*const fn (u64) callconv(abi) u64, integer);
            const neg = try arena.getFn(*const fn (f64) callconv(abi) f64, double);
            for ([_]u64{ 0, 1, math.maxInt(u64) }) |v| try t.expectEqual((v -% 1) ^ 0x80000000, run(v));
            try t.expectEqual(@as(f64, -6), neg(9));
        }
    }
}

test "x86 turns the bytes of a word round with one BSWAP, and not the halves alone" {
    const t = testing;
    const a = t.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    const Case = struct { wide: bool, whole: bool };
    const cases = [_]Case{
        .{ .wide = true, .whole = true },
        .{ .wide = false, .whole = true },
        .{ .wide = true, .whole = false },
    };
    for (cases) |case| {
        const ones: u64 = if (case.wide) math.maxInt(u64) else math.maxInt(u32);
        var b = try ssa.SsaBuilder.init(a, "swap", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        var v = try b.param(0);
        var by: u64 = if (case.whole) 8 else 16;
        while (by < @as(u64, if (case.wide) 64 else 32)) : (by *= 2) {
            const mask = try b.constU64(ones & @as(u64, switch (by) {
                8 => 0x00ff_00ff_00ff_00ff,
                16 => 0x0000_ffff_0000_ffff,
                else => 0xffff_ffff,
            }));
            const k = try b.constU64(by);
            v = try b.bitOr(try b.bitAnd(try b.lsr(v, k), mask), try b.shl(try b.bitAnd(v, mask), k));
        }
        try b.ret(v);
        _ = try m.addFunction(a, try b.finish());
    }
    var code = try compileModule(a, &m, .native);
    defer code.deinit(a);
    // Also verify Win64 compilation and `regalloc_check` pass across all positive/negative shapes.
    var win_code = try compileModule(a, &m, .native_windows);
    defer win_code.deinit(a);
    for (cases, 0..) |case, i| {
        const bytes = code.functionBytes(@intCast(i));
        var bswaps: usize = 0;
        const dec = check.Decoder{ .code = bytes };
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const s = dec.decode(pos).?;
            var at: usize = pos;
            if (bytes[at] & 0xf0 == 0x40) at += 1;
            if (at + 1 < s.next and bytes[at] == 0x0f and bytes[at + 1] >= 0xc8 and bytes[at + 1] <= 0xcf) {
                bswaps += 1;
            }
            pos = s.next;
        }
        try t.expectEqual(@intFromBool(case.whole), bswaps);
        if (comptime @import("builtin").cpu.arch == .x86_64 and @import("builtin").os.tag != .windows) {
            if (case.whole) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const run = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, @intCast(i));
                for ([_]u64{ 0, 1, 1 << 31, 0x12345678_9abcdef0, math.maxInt(u64) }) |v| {
                    try t.expectEqual(if (case.wide) @byteSwap(v) else @byteSwap(@as(u32, @truncate(v))), run(v));
                }
            }
        }
    }
}

test "x86 compiles u16/u32/u64 from_be_bytes and u16 swap_bytes to single wide load plus ror16/bswap" {
    const t = testing;
    const a = t.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);

    // 0..2: u16, u32, u64 from_be_bytes (byte loads + SWAR swap_bytes -> optimizeModule -> wide load + ror16/bswap).
    inline for (.{ u16, u32, u64 }) |Word| {
        var b = try ssa.SsaBuilder.init(a, "from_be", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        var w = try b.load8(p, 0);
        for (1..@sizeOf(Word)) |k| {
            w = try b.bitOr(w, try b.shl(try b.load8(p, @intCast(k)), try b.constU64(k * 8)));
        }
        var v = w;
        var by: u64 = 8;
        while (by < @bitSizeOf(Word)) : (by *= 2) {
            const mask = try b.constU64(math.maxInt(Word) & @as(u64, switch (by) {
                8 => 0x00ff_00ff_00ff_00ff,
                16 => 0x0000_ffff_0000_ffff,
                else => 0xffff_ffff,
            }));
            const k = try b.constU64(by);
            v = try b.bitOr(try b.bitAnd(try b.lsr(v, k), mask), try b.shl(try b.bitAnd(v, mask), k));
        }
        try b.ret(v);
        _ = try m.addFunction(a, try b.finish());
    }
    // 3: u16 swap_bytes on arbitrary u64 parameter (upper 48 bits must be cleared).
    {
        var b = try ssa.SsaBuilder.init(a, "swap16", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const down = try b.lsr(try b.bitAnd(p, try b.constU64(0xffff)), try b.constU64(8));
        const up = try b.shl(try b.bitAnd(p, try b.constU64(0xff)), try b.constU64(8));
        try b.ret(try b.bitOr(down, up));
        _ = try m.addFunction(a, try b.finish());
    }
    // 4: (x & 0x00ff_ffff).swap_bytes() on u32.
    {
        var b = try ssa.SsaBuilder.init(a, "swap32_m24", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.bitAnd(try b.param(0), try b.constU64(0x00ff_ffff));
        const s1 = try b.bitOr(
            try b.bitAnd(try b.lsr(p, try b.constU64(8)), try b.constU64(0x00ff_00ff)),
            try b.shl(try b.bitAnd(p, try b.constU64(0x00ff_00ff)), try b.constU64(8)),
        );
        const s2 = try b.bitOr(
            try b.bitAnd(try b.lsr(s1, try b.constU64(16)), try b.constU64(0xffff)),
            try b.shl(try b.bitAnd(s1, try b.constU64(0xffff)), try b.constU64(16)),
        );
        try b.ret(s2);
        _ = try m.addFunction(a, try b.finish());
    }

    _ = try @import("../ir/opt.zig").optimizeModule(a, &m);
    var code = try compileModule(a, &m, .native);
    defer code.deinit(a);
    // Also verify Win64 compilation and `regalloc_check` pass across all positive/negative shapes.
    var win_code = try compileModule(a, &m, .native_windows);
    defer win_code.deinit(a);

    const hasRor16 = struct {
        fn checkFn(bytes: []const u8) usize {
            var count: usize = 0;
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (bytes[pos] == 0x66) {
                    var at: usize = pos + 1;
                    if (at < s.next and bytes[at] & 0xf0 == 0x40) at += 1;
                    if (at + 2 < s.next and
                        bytes[at] == 0xc1 and
                        (bytes[at + 1] & 0xf8) == 0xc8 and
                        bytes[at + 2] == 8)
                    {
                        count += 1;
                    }
                }
                pos = s.next;
            }
            return count;
        }
    }.checkFn;
    const hasBswap = struct {
        fn checkFn(bytes: []const u8) usize {
            var count: usize = 0;
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                var at: usize = pos;
                if (bytes[at] & 0xf0 == 0x40) at += 1;
                if (at + 1 < s.next and bytes[at] == 0x0f and bytes[at + 1] >= 0xc8 and bytes[at + 1] <= 0xcf) {
                    count += 1;
                }
                pos = s.next;
            }
            return count;
        }
    }.checkFn;

    try t.expectEqual(@as(usize, 1), hasRor16(code.functionBytes(0)));
    try t.expectEqual(@as(usize, 1), hasBswap(code.functionBytes(1)));
    try t.expectEqual(@as(usize, 1), hasBswap(code.functionBytes(2)));
    try t.expectEqual(@as(usize, 1), hasRor16(code.functionBytes(3)));
    try t.expectEqual(@as(usize, 1), hasBswap(code.functionBytes(4)));

    if (comptime @import("builtin").cpu.arch == .x86_64 and @import("builtin").os.tag != .windows) {
        var arena = try @import("jit.zig").JitArena.load(a, &code);
        defer arena.deinit();
        const data = [_]u8{ 0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef };
        const fn_ptr = *const fn ([*]const u8) callconv(.{ .x86_64_sysv = .{} }) u64;
        const fn_u64 = *const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64;
        try t.expectEqual(@as(u64, 0x0123), (try arena.getFn(fn_ptr, 0))(&data));
        try t.expectEqual(@as(u64, 0x0123_4567), (try arena.getFn(fn_ptr, 1))(&data));
        try t.expectEqual(@as(u64, 0x0123_4567_89ab_cdef), (try arena.getFn(fn_ptr, 2))(&data));
        const run_swap16 = try arena.getFn(fn_u64, 3);
        for ([_]u64{ 0, 0x1234, 0xdead_beef_0000_1234, math.maxInt(u64) }) |v| {
            try t.expectEqual(@as(u64, @byteSwap(@as(u16, @truncate(v)))), run_swap16(v));
        }
        const run_m24 = try arena.getFn(fn_u64, 4);
        for ([_]u64{ 0, 0x1234_5678, 0xffff_ffff_fedc_ba98 }) |v| {
            try t.expectEqual(@as(u64, @byteSwap(@as(u32, @truncate(v & 0x00ff_ffff)))), run_m24(v));
        }
    }
}

/// Checks each count again with another constant announced than the code holds.
const OtherConstant = struct {
    witness: check.Witness = .{ .see = see },
    refused: u32 = 0,
    passed: u32 = 0,

    fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
        const self: *OtherConstant = @fieldParentPtr("witness", w);
        const marks = testing.allocator.dupe(@TypeOf(in.marks[0]), in.marks) catch unreachable;
        defer testing.allocator.free(marks);
        for (marks) |*m| {
            if (m.own) |*own| {
                own.* += 1;
            }
        }
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        var other = in;
        other.marks = marks;
        var fault: regalloc_check.Fault = .{};
        const answer = regalloc_check.For(check.Decoder).run(arena.allocator(), other, isa, &fault);
        if (answer) |_| self.passed += 1 else |_| self.refused += 1;
    }
};

test "x86 counts zeros with one scan and gives the width for zero" {
    const t = testing;
    const a = t.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    const Case = struct { last: bool, wide: bool };
    const cases = [_]Case{
        .{ .last = true, .wide = true },   .{ .last = true, .wide = false }, .{ .last = false, .wide = true },
        .{ .last = false, .wide = false },
    };
    for (cases) |case| {
        const ones: u64 = if (case.wide) math.maxInt(u64) else math.maxInt(u32);
        const width: u64 = if (case.wide) 64 else 32;
        var b = try ssa.SsaBuilder.init(a, "count", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const mask = try b.constU64(ones);
        const cut = struct {
            fn cut(s: *ssa.SsaBuilder, wide: bool, v: u32, k: u32) !u32 {
                return if (wide) v else s.bitAnd(v, k);
            }
        }.cut;
        var v = try cut(&b, case.wide, try b.param(0), mask);
        if (case.last) {
            v = try b.bitAnd(try b.bitXor(v, mask), try cut(&b, case.wide, try b.sub(v, try b.constU64(1)), mask));
        } else {
            var by: u64 = 1;
            while (by < width) : (by *= 2) v = try b.bitOr(v, try b.lsr(v, try b.constU64(by)));
            v = try b.bitXor(v, mask);
        }
        const pairs = try b.constU64(0x3333333333333333 & ones);
        v = try cut(
            &b,
            case.wide,
            try b.sub(v, try b.bitAnd(try b.lsr(v, try b.constU64(1)), try b.constU64(0x5555555555555555 & ones))),
            mask,
        );
        v = try cut(
            &b,
            case.wide,
            try b.add(try b.bitAnd(v, pairs), try b.bitAnd(try b.lsr(v, try b.constU64(2)), pairs)),
            mask,
        );
        v = try b.bitAnd(
            try cut(&b, case.wide, try b.add(v, try b.lsr(v, try b.constU64(4))), mask),
            try b.constU64(0x0f0f0f0f0f0f0f0f & ones),
        );
        v = try cut(&b, case.wide, try b.mul(v, try b.constU64(0x0101010101010101 & ones)), mask);
        try b.ret(try b.lsr(v, try b.constU64(width - 8)));
        _ = try m.addFunction(a, try b.finish());
    }
    var other = OtherConstant{};
    var code = blk: {
        check.witness = &other.witness;
        defer check.witness = null;
        break :blk try compileModule(a, &m, .native);
    };
    defer code.deinit(a);
    if (check.on) try t.expectEqual([2]u32{ cases.len, 0 }, .{ other.refused, other.passed });
    for (cases, 0..) |case, i| {
        const bytes = code.functionBytes(@intCast(i));
        const scan_op: u8 = if (case.last) 0xbc else 0xbd;
        var scans: usize = 0;
        const dec = check.Decoder{ .code = bytes };
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const s = dec.decode(pos).?;
            var at: usize = pos;
            if (bytes[at] & 0xf0 == 0x40) at += 1;
            if (at + 2 < s.next and bytes[at] == 0x0f and bytes[at + 1] == scan_op and bytes[at + 2] >= 0xc0) {
                scans += 1;
            }
            pos = s.next;
        }
        try t.expectEqual(1, scans);
        // No multiplication is left of the sum of bits.
        try t.expectEqual(0, mem.count(u8, bytes, "\x0f\xaf"));
        if (comptime @import("builtin").cpu.arch == .x86_64 and @import("builtin").os.tag != .windows) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const run = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, @intCast(i));
            for ([_]u64{ 0, 1, 2, 40, 1 << 31, 1 << 32, 0x12345678_00000000, 1 << 63, math.maxInt(u64) }) |v| {
                const low: u32 = @truncate(v);
                const expected: u64 = if (case.wide)
                    (if (case.last) @ctz(v) else @clz(v))
                else if (case.last)
                    @ctz(low)
                else
                    @clz(low);
                try t.expectEqual(expected, run(v));
            }
        }
    }
}

test "x86 lowers elided-narrow u16/u32 trailing and leading zero SWAR patterns to 32-bit scans" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const buildSwar32 = struct {
        fn build(b: *ssa.SsaBuilder, x: u32) !u32 {
            const sub = try b.sub(x, try b.bitAnd(try b.lsr(x, try b.constU64(1)), try b.constU64(0x5555_5555)));
            const pairs = try b.add(
                try b.bitAnd(sub, try b.constU64(0x3333_3333)),
                try b.bitAnd(try b.lsr(sub, try b.constU64(2)), try b.constU64(0x3333_3333)),
            );
            const sum = try b.bitAnd(
                try b.add(pairs, try b.lsr(pairs, try b.constU64(4))),
                try b.constU64(0x0f0f_0f0f),
            );
            const prod = try b.bitAnd(try b.mul(sum, try b.constU64(0x0101_0101)), try b.constU64(0xffff_ffff));
            return b.lsr(prod, try b.constU64(24));
        }
    }.build;
    // Fn 0: u32 trailing zeros without intermediate u32 masks (including upper-32 garbage in param).
    {
        var b = try ssa.SsaBuilder.init(a, "ctz32_elided", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const low_ones = try b.bitAnd(
            try b.bitXor(p, try b.constU64(math.maxInt(u64))),
            try b.sub(p, try b.constU64(1)),
        );
        try b.ret(try buildSwar32(&b, low_ones));
        _ = try m.addFunction(a, try b.finish());
    }
    // Fn 1: u16 leading zeros with `p & 0xffff` (elided `& 0xffffffff`).
    {
        var b = try ssa.SsaBuilder.init(a, "clz16_elided", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.bitAnd(try b.param(0), try b.constU64(0xffff));
        var v = src;
        for ([_]u64{ 1, 2, 4, 8, 16 }) |by| v = try b.bitOr(v, try b.lsr(v, try b.constU64(by)));
        try b.ret(try buildSwar32(&b, try b.bitXor(v, try b.constU64(math.maxInt(u64)))));
        _ = try m.addFunction(a, try b.finish());
    }
    var code = try compileModule(a, &m, .native);
    defer code.deinit(a);
    // Also verify Win64 compilation and `regalloc_check` pass across all positive/negative shapes.
    var win_code = try compileModule(a, &m, .native_windows);
    defer win_code.deinit(a);
    for ([_]u8{ 0xbc, 0xbd }, 0..) |scan_op, i| {
        const bytes = code.functionBytes(@intCast(i));
        try t.expectEqual(@as(usize, 0), mem.count(u8, bytes, "\x0f\xaf"));
        try t.expect(mem.find(u8, bytes, &.{ 0x0f, scan_op }) != null);
    }
    if (comptime @import("builtin").cpu.arch == .x86_64 and @import("builtin").os.tag != .windows) {
        var arena = try @import("jit.zig").JitArena.load(a, &code);
        defer arena.deinit();
        const ctz32 = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
        const clz16 = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 1);
        for ([_]u64{
            0,                     1,                2,       0x8000,
            0x10000,               1 << 31,          1 << 32, 0xdead_beef_0000_0000,
            0xdead_beef_0000_8000, math.maxInt(u64),
        }) |v| {
            const low32: u32 = @truncate(v);
            try t.expectEqual(@as(u64, @ctz(low32)), ctz32(v));
            try t.expectEqual(@as(u64, @clz(@as(u32, @intCast(v & 0xffff)))), clz16(v));
        }
    }
}

test "x86 vmask_u8x16 bitmask loop elides movzwl and u16 ctz sentinel while preserving tzcnt and blsr" {
    const t = testing;
    const a = t.allocator;
    const opt = @import("../ir/opt.zig");
    var b = try ssa.SsaBuilder.init(a, "vmask_ctz_blsr", &.{.ptr}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const vec = try b.load128(.u8x16, try b.param(0), 0);
    const m0 = try b.v128(.vmask_u8x16, vec, ssa.NONE);
    try b.writeVar(0, entry, m0);
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const mask = try b.readVar(0, head);
    const acc = try b.readVar(1, head);
    const low16 = try b.bitAnd(mask, try b.constU64(0xffff));
    try b.branch(try b.cmp(.cmp_ne, low16, try b.constU64(0)), body, exit);
    b.switchToBlock(body);
    const stopped = try b.bitOr(low16, try b.constU64(0x10000));
    const low_ones = try b.bitAnd(
        try b.bitXor(stopped, try b.constU64(math.maxInt(u64))),
        try b.sub(stopped, try b.constU64(1)),
    );
    const sub = try b.sub(
        low_ones,
        try b.bitAnd(try b.lsr(low_ones, try b.constU64(1)), try b.constU64(0x5555_5555)),
    );
    const pairs = try b.add(
        try b.bitAnd(sub, try b.constU64(0x3333_3333)),
        try b.bitAnd(try b.lsr(sub, try b.constU64(2)), try b.constU64(0x3333_3333)),
    );
    const sum = try b.bitAnd(try b.add(pairs, try b.lsr(pairs, try b.constU64(4))), try b.constU64(0x0f0f_0f0f));
    const tz = try b.lsr(
        try b.bitAnd(try b.mul(sum, try b.constU64(0x0101_0101)), try b.constU64(0xffff_ffff)),
        try b.constU64(24),
    );
    try b.writeVar(1, body, try b.add(acc, try b.add(tz, try b.constU64(1))));
    try b.writeVar(0, body, try b.bitAnd(mask, try b.sub(mask, try b.constU64(1))));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    try b.ret(acc);

    var m: ssa.Module = .{};
    defer m.deinit(a);
    const fid = try m.addFunction(a, try b.finish());
    _ = try opt.optimizeFunc(a, &m.functions.items[fid]);
    try ssa.validateFunc(a, &m.functions.items[fid], null);

    const cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .bmi1 = true, .bmi2 = true, .popcnt = true };
    var code = try compileModuleFor(a, &m, .native, cpu);
    defer code.deinit(a);
    const bytes = code.functionBytes(0);
    // No `movzwl` (`0f b7`), no `0x10000` immediate, yes `tzcnt` (`F3 [REX] 0F BC`), yes `blsr` (`VEX.0F38 F3 /1`).
    try t.expectEqual(@as(usize, 0), mem.count(u8, bytes, "\x0f\xb7"));
    try t.expectEqual(@as(usize, 0), mem.count(u8, bytes, "\x00\x00\x01\x00"));
    var saw_tzcnt = false;
    var saw_blsr = false;
    var k: usize = 0;
    while (k < bytes.len) : (k += 1) {
        if (bytes[k] == 0xf3) {
            if (k + 2 < bytes.len and bytes[k + 1] == 0x0f and bytes[k + 2] == 0xbc) {
                saw_tzcnt = true;
            } else if (k + 3 < bytes.len and (bytes[k + 1] & 0xf0) == 0x40 and bytes[k + 2] == 0x0f and
                bytes[k + 3] == 0xbc)
            {
                saw_tzcnt = true;
            }
        }
        if (k + 4 < bytes.len and bytes[k] == 0xc4 and (bytes[k + 1] & 0x1f) == 2 and bytes[k + 3] == 0xf3 and
            (bytes[k + 4] & 0xf8) == 0xc8)
        {
            saw_blsr = true;
        }
    }
    try t.expect(saw_tzcnt);
    try t.expect(saw_blsr);

    if (comptime @import("builtin").cpu.arch == .x86_64 and @import("builtin").os.tag != .windows) {
        const host = CpuFeatures.native();
        if (host.avx and host.avx2 and host.bmi1 and host.bmi2) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const run = try arena.getFn(*const fn (*const [16]u8) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            const cases = [_]struct { data: [16]u8, want: u64 }{
                .{ .data = .{ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, .want = 0 },
                .{ .data = .{ 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 }, .want = 1 },
                .{ .data = .{ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff }, .want = 16 },
                .{ .data = .{ 0x80, 0, 0x80, 0, 0, 0x80, 0, 0, 0, 0, 0, 0, 0x80, 0, 0, 0x80 }, .want = 39 },
                .{
                    .data = .{
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                        0xff,
                    },
                    .want = 136,
                },
            };
            for (cases) |c| try t.expectEqual(c.want, run(&c.data));
        }
    }
}

test "Win64 promoted vectors save and restore xmm6..xmm15 with over-aligned locals and saved GPRs" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    // 8 simultaneously live promoted vector accumulators in a loop + 64-byte aligned local + 3 live scalar values
    // (forces saved GPRs alongside Win64 xmm6..xmm11 saves).
    var b = try ssa.SsaBuilder.init(a, "win_vec", &.{ .ptr, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const n = try b.param(1);
    const k1 = try b.param(2);
    const k2 = try b.param(3);
    const aligned = try b.stackAlloc(64, 64);
    try b.store64(aligned, try b.add(k1, k2), 0);
    for (0..8) |i| try b.writeVar(@intCast(i), entry, try b.load128(.u32x4, p, @intCast(i * 16)));
    try b.writeVar(8, entry, n);
    try b.writeVar(9, entry, k1);
    try b.jump(head);
    b.switchToBlock(head);
    var vs: [8]u32 = undefined;
    for (0..8) |i| vs[i] = try b.readVar(@intCast(i), head);
    for (0..8) |i| try b.writeVar(@intCast(i), head, try b.v128(.vadd_u32x4, vs[i], vs[(i + 1) % 8]));
    const acc = try b.add(try b.readVar(9, head), k2);
    try b.writeVar(9, head, acc);
    const left = try b.sub(try b.readVar(8, head), try b.constU64(1));
    try b.writeVar(8, head, left);
    try b.branch(left, head, exit);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    for (0..8) |i| try b.store128(p, try b.readVar(@intCast(i), exit), @intCast(i * 16));
    try b.ret(try b.add(try b.readVar(9, exit), try b.load64(aligned, 0)));
    const id = try m.addFunction(a, try b.finish());

    var code = try compileModule(a, &m, .native_windows);
    defer code.deinit(a);
    const bytes = code.functionBytes(id);
    // Win64 prologue/epilogue must emit MOVUPS saves (`0f 11`) and restores (`0f 10`) for callee-saved xmm6..xmm11.
    try t.expect(mem.count(u8, bytes, "\x0f\x11") >= 6);
    try t.expect(mem.count(u8, bytes, "\x0f\x10") >= 6);
    if (comptime @import("builtin").cpu.arch == .x86_64) {
        var arena = try @import("jit.zig").JitArena.load(a, &code);
        defer arena.deinit();
        const run = try arena.getFn(
            *const fn (usize, u64, u64, u64) callconv(.{ .x86_64_win = .{} }) u64,
            id,
        );
        var buf: [8][2]u64 align(16) = undefined;
        for (0..8) |i| buf[i] = .{ i + 1, (i + 1) * 3 };
        var ref = buf;
        for (0..5) |_| {
            const prev = ref;
            for (0..8) |i| ref[i] = ssa.meaning.packet(ssa.VectorOp.vadd_u32x4.encode(), prev[i], prev[(i + 1) % 8]).?;
        }
        const res = run(@intFromPtr(&buf), 5, 11, 7);
        try t.expectEqual(@as(u64, 11 + 5 * 7 + (11 + 7)), res);
        try t.expectEqualSlices([2]u64, &ref, &buf);
    }
}

test "x86 direct scalar ALU, rematerialized constants, aliasing, and direct memory ops" {
    const t = testing;
    const a = t.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);

    // 1. Register aliasing: dst == lhs, dst == rhs (commutative & non-commutative sub), dst == lhs == rhs (incl. xor), 3-address
    //    lea add/sub (incl. minInt(i32) boundary), LHS imm folding, variable shift dst == rhs, and direct
    //    load8/stack_alloc.
    var b = try ssa.SsaBuilder.init(a, "aliasing", &.{ .u64, .u64, .ptr }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.param(1);
    const ptr = try b.param(2);
    const slot = try b.stackAlloc(16, 8);
    try b.store64(slot, x, 0);
    try b.store64(slot, y, 8);
    const lx = try b.load64(slot, 0);
    const ly = try b.load64(slot, 8);
    const min_i32: u64 = @bitCast(@as(i64, math.minInt(i32)));
    const a1 = try b.add(try b.constU64(19), lx); // LHS imm32 + commutative
    const a2 = try b.sub(a1, try b.constU64(min_i32)); // sub minInt(i32) boundary (cannot negate for lea)
    const a3 = try b.sub(ly, a2); // non-commutative sub where dst can alias rhs
    const self_xor = try b.bitXor(a3, a3); // xor r, r must stay valid under regalloc_check
    const self_add = try b.add(a3, a3);
    const self_mul = try b.mul(a3, a3);
    const shifted = try b.shl(lx, try b.bitAnd(ly, try b.constU64(7)));
    const byte = try b.load8(ptr, 0);
    const cmp_lhs = try b.cmp(.cmp_lt, try b.constU64(5), lx); // LHS imm compare (swaps condition)
    const cmp_rhs = try b.cmp(.cmp_ule, ly, try b.constU64(10)); // RHS imm compare
    const mix = try b.add(
        try b.add(try b.add(self_xor, self_add), try b.add(self_mul, shifted)),
        try b.add(byte, try b.add(cmp_lhs, cmp_rhs)),
    );
    try b.ret(mix);
    const alias_id = try m.addFunction(a, try b.finish());

    // 2. Tight loop with multiple constants: REMAT_CONSTANTS frees GPRs and eliminates rax/r10 bounces.
    var lp = try ssa.SsaBuilder.init(a, "loop", &.{ .u64, .u64 }, .u64);
    defer lp.deinit();
    const entry = try lp.createBlock();
    const head = try lp.createBlock();
    const body = try lp.createBlock();
    const done = try lp.createBlock();
    lp.switchToBlock(entry);
    try lp.sealBlock(entry);
    const zero = try lp.constU64(0);
    const one = try lp.constU64(1);
    const sh1 = try lp.constU64(3);
    const mask = try lp.constU64(0x7fff);
    try lp.writeVar(0, entry, try lp.param(0));
    try lp.writeVar(1, entry, try lp.param(1));
    try lp.jump(head);
    lp.switchToBlock(head);
    const n = try lp.readVar(0, head);
    const acc = try lp.readVar(1, head);
    try lp.branch(try lp.cmp(.cmp_ne, n, zero), body, done);
    try lp.sealBlock(body);
    lp.switchToBlock(body);
    const next_acc = try lp.add(acc, try lp.bitAnd(try lp.shl(n, sh1), mask));
    try lp.writeVar(0, body, try lp.sub(n, one));
    try lp.writeVar(1, body, next_acc);
    try lp.jump(head);
    try lp.sealBlock(head);
    try lp.sealBlock(done);
    lp.switchToBlock(done);
    try lp.ret(acc);
    const loop_id = try m.addFunction(a, try lp.finish());

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        // Loop uses direct ALU/cmp/remat constants without bouncing through r10.
        const loop_bytes = code.functionBytes(loop_id);
        const decoder = check.Decoder{ .code = loop_bytes };
        var pos: u32 = 0;
        var saw_r10 = false;
        while (pos < loop_bytes.len) {
            const step = decoder.decode(pos).?;
            if (step.rd == 10 or step.a == 10 or step.b == 10) saw_r10 = true;
            pos = step.next;
        }
        try t.expect(!saw_r10);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const runAlias = try arena.getFn(*const fn (u64, u64, *const u8) callconv(abi) u64, alias_id);
            const runLoop = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, loop_id);
            const sample: u8 = 0xab;
            for ([_][2]u64{ .{ 0, 0 }, .{ 5, 10 }, .{ 6, 11 }, .{ math.maxInt(u64), 3 } }) |pair| {
                const vx = pair[0];
                const vy = pair[1];
                const exp_a1 = 19 +% vx;
                const exp_a2 = exp_a1 -% min_i32;
                const exp_a3 = vy -% exp_a2;
                const exp_shift = vx << @intCast(vy & 7);
                const exp_lt: u64 = @intFromBool(@as(i64, 5) < @as(i64, @bitCast(vx)));
                const exp_ule: u64 = @intFromBool(vy <= 10);
                const expected = (exp_a3 +% exp_a3) +% (exp_a3 *% exp_a3) +% exp_shift +% sample +% exp_lt +% exp_ule;
                try t.expectEqual(expected, runAlias(vx, vy, &sample));
            }
            var expected_loop: u64 = 7;
            var k: u64 = 25;
            while (k != 0) : (k -= 1) expected_loop +%= (k << 3) & 0x7fff;
            try t.expectEqual(expected_loop, runLoop(25, 7));
        }
    }
}

fn countCrossBankMoves(bytes: []const u8) !usize {
    const dec = check.Decoder{ .code = bytes };
    var pos: u32 = 0;
    var count: usize = 0;
    while (pos < bytes.len) {
        const s = dec.decode(pos) orelse return error.Undecodable;
        if (s.kind == .move and s.rd < 64 and s.a < 64 and
            (s.rd >= regalloc_check.FP) != (s.a >= regalloc_check.FP))
        {
            count += 1;
        }
        pos = s.next;
    }
    return count;
}

test "x86 keeps scalar f64 and f32 loops and chains in XMM registers on both ABIs" {
    const t = testing;
    const a = t.allocator;
    inline for (.{ f64, f32 }) |F| {
        const ty: ssa.IrType = if (F == f64) .f64 else .f32;
        var m = ssa.Module{};
        defer m.deinit(a);

        // Dot product loop: sum += a[i] * b[i]
        var dot_b = try ssa.SsaBuilder.init(a, "dot", &.{ .ptr, .ptr, .u64 }, ty);
        defer dot_b.deinit();
        const entry = try dot_b.createBlock();
        const head = try dot_b.createBlock();
        const body = try dot_b.createBlock();
        const exit = try dot_b.createBlock();
        dot_b.switchToBlock(entry);
        const pa = try dot_b.param(0);
        const pb = try dot_b.param(1);
        const n = try dot_b.param(2);
        try dot_b.declareVar(0, .u64);
        try dot_b.declareVar(1, ty);
        try dot_b.writeVar(0, entry, try dot_b.constU64(0));
        try dot_b.writeVar(1, entry, try dot_b.constTyped(ty, 0));
        try dot_b.jump(head);
        dot_b.switchToBlock(head);
        const i = try dot_b.readVar(0, head);
        const sum = try dot_b.readVar(1, head);
        try dot_b.branch(try dot_b.cmp(.cmp_ult, i, n), body, exit);
        dot_b.switchToBlock(body);
        const off = try dot_b.shl(i, try dot_b.constU64(if (F == f64) 3 else 2));
        const raw_a = if (F == f64)
            try dot_b.load64(try dot_b.add(pa, off), 0)
        else
            try dot_b.load32(try dot_b.add(pa, off), 0);
        const fa = try dot_b.reinterpret(raw_a, ty);
        const raw_b = if (F == f64)
            try dot_b.load64(try dot_b.add(pb, off), 0)
        else
            try dot_b.load32(try dot_b.add(pb, off), 0);
        const fb = try dot_b.reinterpret(raw_b, ty);
        const next_sum = try dot_b.fadd(sum, try dot_b.fmul(fa, fb));
        try dot_b.writeVar(0, body, try dot_b.add(i, try dot_b.constU64(1)));
        try dot_b.writeVar(1, body, next_sum);
        try dot_b.jump(head);
        try dot_b.sealBlock(head);
        dot_b.switchToBlock(exit);
        try dot_b.sealBlock(exit);
        try dot_b.ret(sum);
        const dot_id = try m.addFunction(a, try dot_b.finish());

        // Horner polynomial chain: (((x * c3 + c2) * x + c1) * x + c0)
        var poly_b = try ssa.SsaBuilder.init(a, "poly", &.{ ty, ty, ty, ty, ty }, ty);
        defer poly_b.deinit();
        poly_b.switchToBlock(try poly_b.createBlock());
        const x = try poly_b.param(0);
        const c3 = try poly_b.param(1);
        const c2 = try poly_b.param(2);
        const c1 = try poly_b.param(3);
        const c0 = try poly_b.param(4);
        const r1 = try poly_b.fmul(x, c3);
        const r2 = try poly_b.fadd(r1, c2);
        const r3 = try poly_b.fmul(r2, x);
        const r4 = try poly_b.fadd(r3, c1);
        const r5 = try poly_b.fmul(r4, x);
        try poly_b.ret(try poly_b.fadd(r5, c0));
        const poly_id = try m.addFunction(a, try poly_b.finish());

        inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
            var code = try compileModule(a, &m, mode);
            defer code.deinit(a);
            for ([_]u32{ dot_id, poly_id }) |fn_id| {
                // Zero GPR<->XMM movq/movd transfers across all 16 GPRs and 16 XMMs.
                try t.expectEqual(@as(usize, 0), try countCrossBankMoves(code.functionBytes(fn_id)));
            }
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run_dot = try arena.getFn(*const fn ([*]const F, [*]const F, u64) callconv(abi) F, dot_id);
                const run_poly = try arena.getFn(*const fn (F, F, F, F, F) callconv(abi) F, poly_id);
                const xs = [_]F{ 1.5, -2.0, 3.25, 4.0 };
                const ys = [_]F{ 2.0, 0.5, -4.0, 1.25 };
                try t.expectEqual(@as(F, -6.0), run_dot(&xs, &ys, xs.len));
                try t.expectEqual(@as(F, 2.0 * 8.0 + 3.0 * 4.0 + 4.0 * 2.0 + 5.0), run_poly(2.0, 2.0, 3.0, 4.0, 5.0));
            }
        }
    }
}

test "x86 keeps loop-invariant f64 and f32 values in XMM registers across calls via FP call-saves" {
    const t = testing;
    const a = t.allocator;
    inline for (.{ f64, f32 }) |F| {
        const ty: ssa.IrType = if (F == f64) .f64 else .f32;
        var m = ssa.Module{};
        defer m.deinit(a);

        // Callee: adds 1.0 to its float parameter.
        const callee_id = blk: {
            var cb = try ssa.SsaBuilder.init(a, "bump", &.{ty}, ty);
            defer cb.deinit();
            cb.switchToBlock(try cb.createBlock());
            const one_bits: u64 = if (F == f64) @bitCast(@as(f64, 1.0)) else @as(u32, @bitCast(@as(f32, 1.0)));
            const one = try cb.constTyped(ty, one_bits);
            try cb.ret(try cb.fadd(try cb.param(0), one));
            break :blk try m.addFunction(a, try cb.finish());
        };

        // Loop with invariant `scale`, `offset`, and float constant `142.0` live across a post-loop call.
        const fn_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "fp_loop_call", &.{ .ptr, .u64, ty, ty }, ty);
            defer b.deinit();
            const entry = try b.createBlock();
            const header = try b.createBlock();
            const body = try b.createBlock();
            const exit = try b.createBlock();
            b.switchToBlock(entry);
            const ptr = try b.param(0);
            const n = try b.param(1);
            const scale = try b.param(2);
            const offset = try b.param(3);
            const zero = try b.constTyped(ty, 0);
            const c142_bits: u64 = if (F == f64) @bitCast(@as(f64, 142.0)) else @as(u32, @bitCast(@as(f32, 142.0)));
            const c142 = try b.constTyped(ty, c142_bits);
            const c0 = try b.constU64(0);
            const c1 = try b.constU64(1);
            try b.declareVar(0, .u64);
            try b.declareVar(1, ty);
            try b.writeVar(0, entry, c0);
            try b.writeVar(1, entry, zero);
            try b.jump(header);
            b.switchToBlock(header);
            const idx = try b.readVar(0, header);
            const acc = try b.readVar(1, header);
            try b.branch(try b.cmp(.cmp_ult, idx, n), body, exit);
            b.switchToBlock(body);
            const elem_addr = try b.add(ptr, try b.shl(idx, try b.constU64(if (F == f64) 3 else 2)));
            const raw = if (F == f64) try b.load64(elem_addr, 0) else try b.load32(elem_addr, 0);
            const fv = try b.reinterpret(raw, ty);
            const prod = try b.fmul(fv, scale);
            const sum1 = try b.fadd(prod, offset);
            const sum2 = try b.fadd(sum1, c142);
            try b.writeVar(1, body, try b.fadd(acc, sum2));
            try b.writeVar(0, body, try b.add(idx, c1));
            try b.jump(header);
            b.switchToBlock(exit);
            const bumped = try b.call(callee_id, ty, &.{acc});
            try b.ret(try b.fadd(try b.fadd(try b.fadd(bumped, scale), offset), c142));
            for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
            break :blk try m.addFunction(a, try b.finish());
        };

        inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
            var code = try compileModule(a, &m, mode);
            defer code.deinit(a);
            // Only the one-time materialization of `c142` (plus at most one remat after call on SysV) may use
            // movq/movd.
            try t.expect((try countCrossBankMoves(code.functionBytes(fn_id))) <= 2);
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try arena.getFn(*const fn ([*]const F, u64, F, F) callconv(abi) F, fn_id);
                const xs = [_]F{ 2.0, 4.0, 6.0, 8.0 };
                // Loop: sum((x * 0.5 + 1.25 + 142.0) for x in [2,4,6,8]) = 10 + 5 + 568 = 583.0
                // Post-call: (583.0 + 1.0) + 0.5 + 1.25 + 142.0 = 727.75
                try t.expectEqual(@as(F, 727.75), run(&xs, xs.len, 0.5, 1.25));
            }
        }
    }
}

test "x86 direct lowering handles destructive self-xor, sub aliasing, mixed-width u16 ops, over-aligned stack, and remat phis" {
    const t = testing;
    const a = t.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);

    // Destructive self-XOR: x dies at xor(x, x), forcing dst == lhs == rhs.
    const self_xor_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "self_xor", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        try b.ret(try b.bitXor(x, x));
        break :blk try m.addFunction(a, try b.finish());
    };
    // Non-commutative sub aliasing: x dies at sub(y, x) while y stays live, forcing dst == rhs != lhs.
    const sub_alias_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "sub_alias", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const d = try b.sub(y, x);
        try b.ret(try b.add(d, try b.shl(y, try b.constU64(1))));
        break :blk try m.addFunction(a, try b.finish());
    };
    // Mixed-width ASR (u16 operand, u64 result) for both immediate and variable shifts, plus load64 typed u16.
    const narrow_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "narrow", &.{ .u16, .u64, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const w = try b.param(0);
        const s = try b.param(1);
        const p = try b.param(2);
        const asr_imm = try b.binop(.asr, .u64, w, try b.constU64(1));
        const asr_var = try b.binop(.asr, .u64, w, s);
        const wide_u16 = try b.load64(p, 0);
        b.insts.items(.ty)[wide_u16] = .u16;
        try b.ret(try b.add(try b.add(asr_imm, asr_var), wide_u16));
        break :blk try m.addFunction(a, try b.finish());
    };
    // Over-aligned stack object (alignment > 16) + phi carrying rematerialized constants.
    const aligned_phi_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "aligned_phi", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const t_blk = try b.createBlock();
        const f_blk = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const cond = try b.param(0);
        const val = try b.param(1);
        const slot = try b.stackAlloc(32, 64);
        try b.store64(slot, val, 16);
        const zero = try b.constU64(0);
        const forty_two = try b.constU64(42);
        try b.branch(try b.cmp(.cmp_ne, cond, zero), t_blk, f_blk);
        try b.sealBlock(t_blk);
        b.switchToBlock(t_blk);
        try b.writeVar(0, t_blk, forty_two);
        try b.jump(join);
        try b.sealBlock(f_blk);
        b.switchToBlock(f_blk);
        try b.writeVar(0, f_blk, zero);
        try b.jump(join);
        try b.sealBlock(join);
        b.switchToBlock(join);
        const chosen = try b.readVar(0, join);
        try b.ret(try b.add(chosen, try b.load64(slot, 16)));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const runXor = try arena.getFn(*const fn (u64) callconv(abi) u64, self_xor_id);
            const runSub = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, sub_alias_id);
            const runNarrow = try arena.getFn(*const fn (u16, u64, *const u64) callconv(abi) u64, narrow_id);
            const runPhi = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, aligned_phi_id);

            try t.expectEqual(@as(u64, 0), runXor(0xdeadbeef_cafebabe));
            try t.expectEqual(@as(u64, (10 -% 3) +% (10 << 1)), runSub(3, 10));
            const cell: u64 = 0x1234_5678_9abc_def0;
            const sext_imm: u64 = @bitCast(@as(i64, @as(i16, @bitCast(@as(u16, 0x8000)))) >> 1);
            const sext_var: u64 = @bitCast(@as(i64, @as(i16, @bitCast(@as(u16, 0x8000)))) >> 3);
            try t.expectEqual(sext_imm +% sext_var +% 0xdef0, runNarrow(0x8000, 3, &cell));
            try t.expectEqual(@as(u64, 142), runPhi(1, 100));
            try t.expectEqual(@as(u64, 100), runPhi(0, 100));
        }
    }
    // Out-of-range `.u16` constants are refused consistently rather than splitting remat vs folded values.
    var bad_u16 = ssa.Module{};
    defer bad_u16.deinit(a);
    var bad_b = try ssa.SsaBuilder.init(a, "bad_u16", &.{.u64}, .u64);
    defer bad_b.deinit();
    bad_b.switchToBlock(try bad_b.createBlock());
    try bad_b.ret(try bad_b.add(try bad_b.param(0), try bad_b.constTyped(.u16, 0x10001)));
    _ = try bad_u16.addFunction(a, try bad_b.finish());
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        try t.expectError(error.UnsupportedOp, compileModule(a, &bad_u16, mode));
    }
}

test "x86 branchless cmov select and fused cmp+select cover aliasing and all comparisons" {
    const t = testing;
    const a = t.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);

    // 1. Fused cmp+select across all 6 integer comparisons, including zero-remat false/true values.
    const cmps = [_]ssa.Op{ .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule };
    var cmp_ids: [cmps.len]u32 = undefined;
    for (cmps, 0..) |op, idx| {
        var b = try ssa.SsaBuilder.init(a, "cmp_sel", &.{ .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const tv = try b.param(2);
        const fv = try b.param(3);
        const c = try b.cmp(op, x, y);
        try b.ret(try b.select(.u64, c, tv, fv));
        cmp_ids[idx] = try m.addFunction(a, try b.finish());
    }

    // 2. Aliasing matrix: dst == true_val, dst == false_val, true_val == false_val, cond == dst,
    //    distinct dst, remat 0 in true_val & false_val, and non-adjacent cmp+select.
    const alias_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "sel_alias", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const c = try b.param(0);
        const x = try b.param(1);
        const y = try b.param(2);
        const zero = try b.constU64(0);
        // Standalone select where cond dies and dst can reuse cond's register.
        const s_cond_dst = try b.select(.u64, c, x, y);
        // Fused cmp+select with rematerialized 0 (must not clobber flags via xor).
        const s_zero_t = try b.select(.u64, try b.cmp(.cmp_lt, x, y), zero, x);
        const s_zero_f = try b.select(.u64, try b.cmp(.cmp_ult, x, y), y, zero);
        // True == false value.
        const s_same = try b.select(.u64, try b.cmp(.cmp_eq, x, y), x, x);
        // Non-adjacent cmp+select with independent ALU op in between.
        const deferred_cmp = try b.cmp(.cmp_le, x, y);
        const mid = try b.add(s_zero_t, s_zero_f);
        const s_non_adj = try b.select(.u64, deferred_cmp, y, x);
        // Select where dst aliases true_val (y dies) and another where dst aliases false_val (x dies).
        const s_alias_t = try b.select(.u64, try b.cmp(.cmp_ne, s_cond_dst, zero), y, s_same);
        const s_alias_f = try b.select(.u64, try b.cmp(.cmp_ne, mid, zero), s_non_adj, x);
        try b.ret(try b.add(try b.add(s_cond_dst, mid), try b.add(s_alias_t, s_alias_f)));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        // Fused cmp+select must be branchless: cmov present, zero conditional jumps, zero test instructions.
        for (cmp_ids) |id| {
            const bytes = code.functionBytes(id);
            const decoder = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var saw_cmov = false;
            var saw_cond = false;
            var saw_cmp = false;
            while (pos < bytes.len) {
                const step = decoder.decode(pos).?;
                if (step.kind == .cond) saw_cond = true;
                if (step.kind == .op and step.flags_in and step.rd != regalloc_check.NO) saw_cmov = true;
                if (step.kind == .op and step.flags_out and step.order == .compare) saw_cmp = true;
                pos = step.next;
            }
            try t.expect(saw_cmov and saw_cmp and !saw_cond);
        }
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const CmpFn = *const fn (u64, u64, u64, u64) callconv(abi) u64;
            const pairs = [_][2]u64{
                .{ 0, 0 },
                .{ 5, 10 },
                .{ 10, 5 },
                .{ @bitCast(@as(i64, -5)), 3 },
                .{ @bitCast(@as(i64, math.minInt(i64))), @bitCast(@as(i64, math.maxInt(i64))) },
            };
            for (cmps, cmp_ids) |op, id| {
                const run = try arena.getFn(CmpFn, id);
                for (pairs) |p| {
                    const sx: i64 = @bitCast(p[0]);
                    const sy: i64 = @bitCast(p[1]);
                    const take = switch (op) {
                        .cmp_eq => p[0] == p[1],
                        .cmp_ne => p[0] != p[1],
                        .cmp_lt => sx < sy,
                        .cmp_le => sx <= sy,
                        .cmp_ult => p[0] < p[1],
                        .cmp_ule => p[0] <= p[1],
                        else => unreachable,
                    };
                    try t.expectEqual(if (take) @as(u64, 0x1111) else 0x2222, run(p[0], p[1], 0x1111, 0x2222));
                }
            }
            const runAlias = try arena.getFn(*const fn (u64, u64, u64) callconv(abi) u64, alias_id);
            for ([_]u64{ 0, 1, 9 }) |vc| {
                for (pairs) |p| {
                    const vx = p[0];
                    const vy = p[1];
                    const sx: i64 = @bitCast(vx);
                    const sy: i64 = @bitCast(vy);
                    const s_cond_dst = if (vc != 0) vx else vy;
                    const s_zero_t = if (sx < sy) @as(u64, 0) else vx;
                    const s_zero_f = if (vx < vy) vy else @as(u64, 0);
                    const mid = s_zero_t +% s_zero_f;
                    const s_non_adj = if (sx <= sy) vy else vx;
                    const s_alias_t = if (s_cond_dst != 0) vy else vx;
                    const s_alias_f = if (mid != 0) s_non_adj else vx;
                    try t.expectEqual((s_cond_dst +% mid) +% (s_alias_t +% s_alias_f), runAlias(vc, vx, vy));
                }
            }
        }
    }
}

test "x86 scaled SIB loads/stores, imul imm8/imm32, and frameless leaf functions" {
    const t = testing;
    const a = t.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);

    // 1. Scaled loads & stores across widths 8/16/32/64 and scales 1/2/4/8 with non-zero displacement.
    const sib_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "sib_rw", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const base = try b.param(0);
        const idx = try b.param(1);
        const val = try b.param(2);
        // Scale 1 via add(base, idx), scales 2/4/8 via add(base, shl(idx, 1|2|3)) and gep.
        const a1 = try b.add(base, idx);
        try b.store8(a1, val, 0);
        const a2 = try b.add(base, try b.shl(idx, try b.constU64(1)));
        try b.store16(a2, val, 16);
        const a4 = try b.add(try b.shl(idx, try b.constU64(2)), base);
        try b.store32(a4, val, 32);
        const a8 = try b.gep(base, idx, 8);
        try b.store64(a8, val, 64);
        const r8 = try b.load8(try b.add(base, idx), 0);
        const r16 = try b.load16(try b.add(base, try b.shl(idx, try b.constU64(1))), 16);
        const r32 = try b.load32(try b.add(base, try b.shl(idx, try b.constU64(2))), 32);
        const r64 = try b.load64(try b.add(base, try b.shl(idx, try b.constU64(3))), 64);
        try b.ret(try b.add(try b.add(r8, r16), try b.add(r32, r64)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. High register pressure scaled SIB load forcing callee-saved regs (rbx/r12/r13) into base/index.
    const pressure_sib_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "sib_pressure", &.{ .ptr, .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const i = try b.param(1);
        const k2 = try b.param(2);
        const k3 = try b.param(3);
        const k4 = try b.param(4);
        const k5 = try b.param(5);
        // Keep many values live across the indexed load so callee-saved r12/r13 are allocated.
        const v1 = try b.add(k2, k3);
        const v2 = try b.add(k3, k4);
        const v3 = try b.add(k4, k5);
        const v4 = try b.add(k2, k5);
        const loaded = try b.load64(try b.add(p, try b.shl(i, try b.constU64(3))), 0);
        const sum = try b.add(try b.add(try b.add(v1, v2), try b.add(v3, v4)), loaded);
        try b.ret(try b.add(try b.add(sum, k2), try b.add(k3, try b.add(k4, k5))));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. imul imm8/imm32 boundaries (0, 1, -1, -128, -129, 127, 128, minInt(i32), maxInt(i32), +2^31).
    const imul_consts = [_]u64{
        0,
        1,
        @bitCast(@as(i64, -1)),
        @bitCast(@as(i64, -128)),
        @bitCast(@as(i64, -129)),
        127,
        128,
        @bitCast(@as(i64, math.minInt(i32))),
        @bitCast(@as(i64, math.maxInt(i32))),
        0x8000_0000,
    };
    const imul_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "imul_imms", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        var acc = try b.constU64(0);
        for (imul_consts, 0..) |k, idx| {
            const c = try b.constU64(k);
            // Use binop directly so 0 and 1 reach x86-64 lowering without builder simplification.
            const prod = if (idx % 2 == 0) try b.binop(.mul, .u64, x, c) else try b.binop(.mul, .u64, c, x);
            acc = try b.add(acc, prod);
        }
        try b.ret(acc);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 4. Zero-frame leaf (including 8-arg stack-arg leaf) vs non-leaf caller (must keep rbp frame).
    const leaf_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "leaf8", &@as([8]ssa.IrType, @splat(.u64)), .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.param(7)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const caller_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        try b.ret(try b.call(leaf_id, .u64, &.{ x, x, x, x, x, x, x, x }));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        errdefer std.debug.print("mode={t}\n", .{mode});
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        // Verify scaled SIB loads/stores emitted directly (no shl).
        const sib_bytes = code.functionBytes(sib_id);
        const sib_dec = check.Decoder{ .code = sib_bytes };
        var pos: u32 = 0;
        var scaled_loads: usize = 0;
        var scaled_stores: usize = 0;
        while (pos < sib_bytes.len) {
            const step = sib_dec.decode(pos).?;
            if (step.kind == .load and step.index != regalloc_check.NO) scaled_loads += 1;
            if (step.kind == .store and step.index != regalloc_check.NO) scaled_stores += 1;
            pos = step.next;
        }
        try t.expectEqual(@as(usize, 4), scaled_loads);
        try t.expectEqual(@as(usize, 4), scaled_stores);
        // Verify imul imm8 (0x6b: 0, 1, -128, 127; -1 lowers to neg) and imm32 (0x69); only +0x8000_0000 needs 0x0f 0xaf.
        const imul_bytes = code.functionBytes(imul_id);
        try t.expectEqual(@as(usize, 4), mem.count(u8, imul_bytes, "\x6b"));
        try t.expectEqual(@as(usize, 4), mem.count(u8, imul_bytes, "\x69"));
        try t.expectEqual(@as(usize, 1), mem.count(u8, imul_bytes, "\x0f\xaf"));
        // Verify frameless leaf has no push/pop, while caller and high-pressure leaf keep standard frames.
        const leaf_bytes = code.functionBytes(leaf_id);
        const leaf_dec = check.Decoder{ .code = leaf_bytes };
        var leaf_pos: u32 = 0;
        while (leaf_pos < leaf_bytes.len) {
            const step = leaf_dec.decode(leaf_pos).?;
            try t.expect(step.kind != .push and step.kind != .pop);
            leaf_pos = step.next;
        }
        try t.expectEqualSlices(u8, "\x55\x48\x89\xe5", code.functionBytes(caller_id)[0..4]);
        // High-pressure leaf uses frameless push/pop for callee-saved GPRs instead of `push rbp; mov rbp, rsp`.
        const pressure_bytes = code.functionBytes(pressure_sib_id);
        try t.expect(!mem.startsWith(u8, pressure_bytes, "\x55\x48\x89\xe5"));
        const pdec = check.Decoder{ .code = pressure_bytes };
        var ppos: u32 = 0;
        var p_pushes: usize = 0;
        var p_pops: usize = 0;
        while (ppos < pressure_bytes.len) {
            const pstep = pdec.decode(ppos).?;
            if (pstep.kind == .push) p_pushes += 1;
            if (pstep.kind == .pop) p_pops += 1;
            ppos = pstep.next;
        }
        try t.expect(p_pushes > 0 and p_pushes == p_pops);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const runSib = try arena.getFn(*const fn ([*]u8, u64, u64) callconv(abi) u64, sib_id);
            const runPressure = try arena.getFn(
                *const fn ([*]const u64, u64, u64, u64, u64, u64) callconv(abi) u64,
                pressure_sib_id,
            );
            const runImul = try arena.getFn(*const fn (u64) callconv(abi) u64, imul_id);
            const runLeaf = try arena.getFn(
                *const fn (u64, u64, u64, u64, u64, u64, u64, u64) callconv(abi) u64,
                leaf_id,
            );
            const runCaller = try arena.getFn(*const fn (u64) callconv(abi) u64, caller_id);

            var buf: [128]u8 align(8) = @splat(0);
            const v: u64 = 0x1234_5678_9abc_def5;
            const got_sib = runSib(&buf, 3, v);
            const exp_sib: u64 = (v & 0xff) +% (v & 0xffff) +% (v & 0xffff_ffff) +% v;
            try t.expectEqual(exp_sib, got_sib);
            try t.expectEqual(@as(u8, @truncate(v)), buf[3]);
            try t.expectEqual(@as(u16, @truncate(v)), mem.readInt(u16, buf[16 + 6 ..][0..2], .little));
            try t.expectEqual(@as(u32, @truncate(v)), mem.readInt(u32, buf[32 + 12 ..][0..4], .little));
            try t.expectEqual(v, mem.readInt(u64, buf[64 + 24 ..][0..8], .little));

            const arr = [_]u64{ 10, 20, 30, 40, 50 };
            const exp_p: u64 = (1 + 2) + (2 + 3) + (3 + 4) + (1 + 4) + arr[3] + 1 + 2 + 3 + 4;
            try t.expectEqual(exp_p, runPressure(&arr, 3, 1, 2, 3, 4));

            for ([_]u64{ 0, 1, 7, 0x1234_5678_9abc_def0, math.maxInt(u64) }) |vx| {
                var exp_m: u64 = 0;
                for (imul_consts) |k| exp_m +%= vx *% k;
                try t.expectEqual(exp_m, runImul(vx));
            }
            try t.expectEqual(@as(u64, 1 + 800), runLeaf(1, 2, 3, 4, 5, 6, 70, 800));
            try t.expectEqual(@as(u64, 82), runCaller(41));
        }
    }
}

test "x86 validator rejects swapped cmov/gep operands and rsp destinations" {
    const t = testing;
    const a = t.allocator;

    // 1. Decoder refuses RSP as destination of indexed LEA, immediate/reg IMUL, CMOV, and loads.
    var bad_enc: ArrayListUnmanaged(u8) = .empty;
    defer bad_enc.deinit(a);
    try enc.leaIndexed64(&bad_enc, a, .rsp, .rdi, .rsi, .x8, 0);
    try t.expectEqual(@as(?regalloc_check.Step, null), (check.Decoder{ .code = bad_enc.items }).decode(0));
    bad_enc.clearRetainingCapacity();
    try enc.imulImm64(&bad_enc, a, .rsp, .rdi, 3);
    try t.expectEqual(@as(?regalloc_check.Step, null), (check.Decoder{ .code = bad_enc.items }).decode(0));
    bad_enc.clearRetainingCapacity();
    try enc.imulReg64(&bad_enc, a, .rsp, .rdi);
    try t.expectEqual(@as(?regalloc_check.Step, null), (check.Decoder{ .code = bad_enc.items }).decode(0));
    bad_enc.clearRetainingCapacity();
    try enc.cmovReg64(&bad_enc, a, .ne, .rsp, .rdi);
    try t.expectEqual(@as(?regalloc_check.Step, null), (check.Decoder{ .code = bad_enc.items }).decode(0));
    bad_enc.clearRetainingCapacity();
    try enc.loadIndexed64(&bad_enc, a, .rsp, .rdi, .rsi, .x8, 0);
    try t.expectEqual(@as(?regalloc_check.Step, null), (check.Decoder{ .code = bad_enc.items }).decode(0));
    bad_enc.clearRetainingCapacity();
    try enc.loadRipRel32(&bad_enc, a, .rsp, 0);
    try t.expectEqual(@as(?regalloc_check.Step, null), (check.Decoder{ .code = bad_enc.items }).decode(0));

    // 2. Swapping cmov inputs, non-power-of-two/large GEP scale input, or corrupting select's test must fail.
    const Swapper = struct {
        const Kind = enum { swap_cmov, swap_gep_imul, bad_select_test };
        const Isa = struct {
            isa: check.Decoder,
            kind: Kind,
            other_reg: u8 = regalloc_check.NO,

            pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                var s = self.isa.decode(pos) orelse return null;
                switch (self.kind) {
                    .swap_cmov => if (s.kind == .op and s.order == .choose) mem.swap(u8, &s.a, &s.b),
                    .swap_gep_imul => if (s.kind == .op and
                        s.order == .arith and
                        (s.a == regalloc_check.NO or s.a == s.b))
                    {
                        if (s.a == s.b) s.a = self.other_reg;
                        s.b = self.other_reg;
                    },
                    .bad_select_test => if (s.kind == .op and s.flags_out and s.rd == regalloc_check.NO) {
                        s.b = self.other_reg;
                    },
                }
                return s;
            }
        };
        witness: check.Witness = .{ .see = see },
        kind: Kind,
        refused: u32 = 0,
        passed: u32 = 0,

        fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            var fault: regalloc_check.Fault = .{};
            const other_idx: usize = if (self.kind == .bad_select_test) 2 else 1;
            const other_reg: u8 = if (in.locs[other_idx].tag == .reg)
                @intCast(in.locs[other_idx].val)
            else
                regalloc_check.NO;
            const bad = Isa{ .isa = isa, .kind = self.kind, .other_reg = other_reg };
            if (regalloc_check.For(Isa).run(arena.allocator(), in, bad, &fault)) |_| {
                self.passed += 1;
            } else |_| {
                const want_kind = if (self.kind == .bad_select_test)
                    @FieldType(regalloc_check.Fault, "kind").wrong_value
                else
                    .operands_swapped;
                if (fault.kind == want_kind) self.refused += 1;
            }
        }
    };

    // Swapped cmov and corrupted test(cond, true_val) in standalone select.
    for ([_]Swapper.Kind{ .swap_cmov, .bad_select_test }) |kind| {
        var m = ssa.Module{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "sel", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.select(.u64, try b.param(0), try b.param(1), try b.param(2)));
        _ = try m.addFunction(a, try b.finish());
        var w = Swapper{ .kind = kind };
        check.witness = &w.witness;
        defer check.witness = null;
        var out = try compileModule(a, &m, .native);
        out.deinit(a);
        if (check.on) try t.expectEqual([2]u32{ 1, 0 }, .{ w.refused, w.passed });
    }
    // Swapped base/index in two-LEA GEP (stride 12), imul GEP (stride 14), and large strides (> maxInt(i32), even &
    // odd), plus forced-spill live execution so `idx` lives in scratch r11.
    for ([_]u32{ 12, 14, 0x8000_0000, 0x8000_0001 }) |stride| {
        var m = ssa.Module{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "gep", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.gep(try b.param(0), try b.param(1), stride));
        _ = try m.addFunction(a, try b.finish());
        var w = Swapper{ .kind = .swap_gep_imul };
        check.witness = &w.witness;
        defer check.witness = null;
        var out = try compileModule(a, &m, .native);
        defer out.deinit(a);
        if (check.on) try t.expectEqual([2]u32{ 1, 0 }, .{ w.refused, w.passed });
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &out);
            defer arena.deinit();
            const run = try arena.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try t.expectEqual(@as(u64, 100 +% 7 *% @as(u64, stride)), run(100, 7));
        }
        // Forced spill: withhold all allocatable GPRs so base/idx reload into r10/r11.
        check.witness = null;
        const prev = regalloc.withheld;
        regalloc.withheld = ~@as(u32, 0);
        defer regalloc.withheld = prev;
        var spilled = try compileModule(a, &m, .native);
        defer spilled.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &spilled);
            defer arena.deinit();
            const run = try arena.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try t.expectEqual(@as(u64, 100 +% 7 *% @as(u64, stride)), run(100, 7));
        }
    }
}

test "x86 handles FP pressure, Win64 callee-saved XMMs, f32/u16 reinterpret masking, sqrt chains and spilled quads" {
    const t = testing;
    const a = t.allocator;
    inline for (.{ f64, f32 }) |F| {
        const ty: ssa.IrType = if (F == f64) .f64 else .f32;
        var m = ssa.Module{};
        defer m.deinit(a);

        var id_b = try ssa.SsaBuilder.init(a, "id", &.{ty}, ty);
        defer id_b.deinit();
        id_b.switchToBlock(try id_b.createBlock());
        const one_bits: u64 = if (F == f64) @bitCast(@as(f64, 1.0)) else @as(u32, @bitCast(@as(f32, 1.0)));
        try id_b.ret(try id_b.fadd(try id_b.param(0), try id_b.constTyped(ty, one_bits)));
        const callee = try m.addFunction(a, try id_b.finish());

        // 16 simultaneously live values force spilling on both SysV (13 XMM) and Win64 (14 XMM),
        // exercising both f64 and f32 8-byte spill reloads and Win64 callee-saved xmm6..xmm15.
        var b = try ssa.SsaBuilder.init(a, "pressure", &.{ ty, ty }, ty);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        var vals: [16]u32 = undefined;
        vals[0] = try b.fadd(x, y);
        for (1..vals.len) |k| vals[k] = try b.fadd(vals[k - 1], y);
        const mid = try b.call(callee, ty, &.{x});
        var acc = mid;
        for (vals) |v| acc = try b.fadd(acc, v);
        try b.ret(acc);
        const caller = try m.addFunction(a, try b.finish());

        // 3 consecutive unary fsqrts where the third reuses the first's home, verifying chain home distinctness.
        var sq_b = try ssa.SsaBuilder.init(a, "roots", &.{ty}, ty);
        defer sq_b.deinit();
        sq_b.switchToBlock(try sq_b.createBlock());
        const s1 = try sq_b.fsqrt(try sq_b.param(0));
        const s2 = try sq_b.fsqrt(s1);
        const s3 = try sq_b.fsqrt(s2);
        try sq_b.ret(s3);
        const sq_id = try m.addFunction(a, try sq_b.finish());

        inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
            var code = try compileModule(a, &m, mode);
            defer code.deinit(a);
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try arena.getFn(*const fn (F, F) callconv(abi) F, caller);
                try t.expectEqual(@as(F, 3.0 + 1.0 + 16.0 * 3.0 + 136.0 * 0.5), run(3.0, 0.5));
                const run_sq = try arena.getFn(*const fn (F) callconv(abi) F, sq_id);
                try t.expectEqual(@as(F, 2.0), run_sq(256.0));
            }
        }
    }

    // f64 -> f32 -> f64 reinterpret must zero bits 32..63, and reinterpret -> u16 must zero bits 16..63.
    var edge_m = ssa.Module{};
    defer edge_m.deinit(a);
    var mask_b = try ssa.SsaBuilder.init(a, "mask", &.{.f64}, .u64);
    defer mask_b.deinit();
    mask_b.switchToBlock(try mask_b.createBlock());
    const f32_v = try mask_b.reinterpret(try mask_b.param(0), .f32);
    const f64_v = try mask_b.reinterpret(f32_v, .f64);
    try mask_b.ret(try mask_b.reinterpret(f64_v, .u64));
    const mask_id = try edge_m.addFunction(a, try mask_b.finish());

    var u16_b = try ssa.SsaBuilder.init(a, "narrow16", &.{.u64}, .u64);
    defer u16_b.deinit();
    u16_b.switchToBlock(try u16_b.createBlock());
    const w16 = try u16_b.reinterpret(try u16_b.param(0), .u16);
    try u16_b.ret(try u16_b.reinterpret(w16, .u64));
    const u16_id = try edge_m.addFunction(a, try u16_b.finish());

    // Spilled SysV quad_lo parameter must extract word 0 cleanly under full register withholding.
    var quad_b = try ssa.SsaBuilder.init(a, "quad", &.{ .quad_lo, .quad_hi }, .u64);
    defer quad_b.deinit();
    quad_b.switchToBlock(try quad_b.createBlock());
    try quad_b.ret(try quad_b.add(try quad_b.param(0), try quad_b.param(1)));
    const quad_id = try edge_m.addFunction(a, try quad_b.finish());

    const saved_withheld = regalloc.withheld;
    defer regalloc.withheld = saved_withheld;
    var code = try compileModule(a, &edge_m, .native);
    defer code.deinit(a);
    regalloc.withheld = math.maxInt(u32);
    var spilled_code = try compileModule(a, &edge_m, .native);
    defer spilled_code.deinit(a);
    regalloc.withheld = saved_withheld;
    if (comptime @import("builtin").cpu.arch == .x86_64) {
        for ([_]*const CompiledModule{ &code, &spilled_code }) |cm| {
            var arena = try @import("jit.zig").JitArena.load(a, cm);
            defer arena.deinit();
            const run_mask = try arena.getFn(*const fn (f64) callconv(.{ .x86_64_sysv = .{} }) u64, mask_id);
            const sample: u64 = 0xdeadbeef_12345678;
            try t.expectEqual(@as(u64, 0x12345678), run_mask(@bitCast(sample)));
            const run_u16 = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, u16_id);
            try t.expectEqual(@as(u64, 0x5678), run_u16(sample));
            const run_quad = try arena.getFn(*const fn (f128) callconv(.{ .x86_64_sysv = .{} }) u64, quad_id);
            const q: f128 = @bitCast([2]u64{ 10, 27 });
            try t.expectEqual(@as(u64, 37), run_quad(q));
        }
    }

    // Negative verifier test: replacing a Win64 16-byte MOVUPS restore of xmm6 with an 8-byte MOVSD
    // across a block boundary (even via scratch xmm0 + MOVAPS) must be rejected by regalloc_check.
    if (check.on) {
        var win_m = ssa.Module{};
        defer win_m.deinit(a);
        var wb = try ssa.SsaBuilder.init(a, "win_restore", &.{ .f64, .f64, .f64, .f64, .f64 }, .f64);
        defer wb.deinit();
        const b0 = try wb.createBlock();
        const b1 = try wb.createBlock();
        wb.switchToBlock(b0);
        var sum = try wb.param(0);
        const p1 = try wb.param(1);
        const p2 = try wb.param(2);
        const p3 = try wb.param(3);
        const p4 = try wb.param(4);
        try wb.jump(b1);
        wb.switchToBlock(b1);
        sum = try wb.fadd(try wb.fadd(try wb.fadd(try wb.fadd(sum, p1), p2), p3), p4);
        try wb.ret(sum);
        _ = try win_m.addFunction(a, try wb.finish());

        // Second Win64 3-block function that never uses xmm6: inserting `movq rax, xmm6; movq xmm6, rax`
        // in middle block r1 destroys bits 64..127 (producing `.low(xmm6)`) and must be caught in r2.
        var rt_b = try ssa.SsaBuilder.init(a, "win_roundtrip", &.{.f64}, .f64);
        defer rt_b.deinit();
        const r0 = try rt_b.createBlock();
        const r1 = try rt_b.createBlock();
        const r2 = try rt_b.createBlock();
        rt_b.switchToBlock(r0);
        const rp0 = try rt_b.param(0);
        try rt_b.jump(r1);
        rt_b.switchToBlock(r1);
        try rt_b.jump(r2);
        rt_b.switchToBlock(r2);
        try rt_b.ret(rp0);
        _ = try win_m.addFunction(a, try rt_b.finish());

        const CorruptRestore = struct {
            witness: check.Witness = .{ .see = see },
            checked_restore: u32 = 0,
            refused_restore: u32 = 0,
            checked_half: u32 = 0,
            refused_half: u32 = 0,
            checked_rt: u32 = 0,
            refused_rt: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                const aa = arena.allocator();
                var fault: regalloc_check.Fault = .{};
                if (mem.find(u8, isa.code, "\x0f\x10\xb4\x24\x00\x00\x00\x00")) |at| {
                    // Rewrite `movups xmm6, [rsp + 0]` to `movsd xmm1, [rsp]; movaps xmm6, xmm1`.
                    const patched = aa.dupe(u8, isa.code) catch unreachable;
                    @memcpy(patched[at..][0..8], "\xf2\x0f\x10\x0c\x24\x0f\x28\xf1");
                    self.checked_restore += 1;
                    if (regalloc_check.For(check.Decoder).run(
                        aa,
                        in,
                        .{ .code = patched },
                        &fault,
                    )) |_| {} else |_| if (fault.kind == .callee_register_lost) {
                        self.refused_restore += 1;
                    }
                    // Also corrupt the saved upper half `[rsp + 8]` after prologue `movups [rsp + 0], xmm6`: (a)
                    // overwrite with `movsd [rsp + 8], xmm6` (duplicates low half), and (b) truncate via `movsd xmm5,
                    // [rsp + 8]; movd eax, xmm5; mov [rsp + 8], rax` (clears bits 96..127).
                    if (mem.find(u8, isa.code, "\x0f\x11\xb4\x24\x00\x00\x00\x00")) |save_at| {
                        const split = save_at + 8;
                        for ([_][]const u8{
                            "\xf2\x0f\x11\x74\x24\x08",
                            "\xf2\x0f\x10\x6c\x24\x08\x66\x0f\x7e\xe8\x48\x89\x44\x24\x08",
                        }) |clobber| {
                            const patched_half = aa.alloc(u8, isa.code.len + clobber.len) catch unreachable;
                            @memcpy(patched_half[0..split], isa.code[0..split]);
                            @memcpy(patched_half[split..][0..clobber.len], clobber);
                            @memcpy(patched_half[split + clobber.len ..], isa.code[split..]);
                            const starts = aa.dupe(u32, in.starts) catch unreachable;
                            for (starts) |*s| s.* += @intCast(clobber.len);
                            const jumps = aa.dupe(regalloc_check.Jump, in.jumps) catch unreachable;
                            for (jumps) |*j| j.pos += @intCast(clobber.len);
                            const marks = aa.dupe(regalloc_check.Mark, in.marks) catch unreachable;
                            for (marks) |*mk| mk.pos += @intCast(clobber.len);
                            var pin = in;
                            pin.starts = starts;
                            pin.jumps = jumps;
                            pin.marks = marks;
                            pin.body_end += @intCast(clobber.len);
                            pin.end += @intCast(clobber.len);
                            var f2: regalloc_check.Fault = .{};
                            self.checked_half += 1;
                            if (regalloc_check.For(check.Decoder).run(
                                aa,
                                pin,
                                .{ .code = patched_half },
                                &f2,
                            )) |_| {} else |_| if (f2.kind == .value_lost_on_path or f2.kind == .callee_register_lost) {
                                self.refused_half += 1;
                            }
                        }
                    }
                } else if (in.starts.len == 3 and in.jumps.len == 2) {
                    // Insert `movq rax, xmm6; movq xmm6, rax` at start of middle block r1 before its jump to r2.
                    const ins = "\x66\x48\x0f\x7e\xf0\x66\x48\x0f\x6e\xf0";
                    const split = in.jumps[1].pos;
                    const patched = aa.alloc(u8, isa.code.len + ins.len) catch unreachable;
                    @memcpy(patched[0..split], isa.code[0..split]);
                    @memcpy(patched[split..][0..ins.len], ins);
                    @memcpy(patched[split + ins.len ..], isa.code[split..]);
                    const starts = aa.dupe(u32, in.starts) catch unreachable;
                    starts[2] += ins.len;
                    const jumps = aa.dupe(regalloc_check.Jump, in.jumps) catch unreachable;
                    jumps[1].pos += ins.len;
                    const marks = aa.dupe(regalloc_check.Mark, in.marks) catch unreachable;
                    for (marks) |*mk| {
                        if (mk.pos > split) {
                            mk.pos += ins.len;
                        }
                    }
                    var pin = in;
                    pin.starts = starts;
                    pin.jumps = jumps;
                    pin.marks = marks;
                    pin.body_end += ins.len;
                    pin.end += ins.len;
                    self.checked_rt += 1;
                    if (regalloc_check.For(check.Decoder).run(
                        aa,
                        pin,
                        .{ .code = patched },
                        &fault,
                    )) |_| {} else |_| if (fault.kind == .value_lost_on_path and fault.loc == regalloc_check.FP + 6) {
                        self.refused_rt += 1;
                    }
                }
            }
        };
        var corrupt = CorruptRestore{};
        var win_code = blk: {
            check.witness = &corrupt.witness;
            defer check.witness = null;
            break :blk try compileModule(a, &win_m, .native_windows);
        };
        defer win_code.deinit(a);
        try t.expectEqual(@as(u32, 1), corrupt.checked_restore);
        try t.expectEqual(@as(u32, 1), corrupt.refused_restore);
        try t.expectEqual(@as(u32, 2), corrupt.checked_half);
        try t.expectEqual(@as(u32, 2), corrupt.refused_half);
        try t.expectEqual(@as(u32, 1), corrupt.checked_rt);
        try t.expectEqual(@as(u32, 1), corrupt.refused_rt);
    }
}

test "x86 keeps scalar f64 homes disjoint from promoted 128-bit vector homes in the same loop" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    // Loop carrying 4 live scalar f64 values alongside 4 live promoted 128-bit u32x4 vectors.
    var b = try ssa.SsaBuilder.init(a, "mixed_fp_vec", &.{ .ptr, .u64, .f64, .f64 }, .f64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const n = try b.param(1);
    const f0 = try b.param(2);
    const f1 = try b.param(3);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .f64);
    try b.declareVar(2, .f64);
    try b.writeVar(0, entry, n);
    try b.writeVar(1, entry, f0);
    try b.writeVar(2, entry, f1);
    for (0..4) |k| try b.writeVar(@intCast(3 + k), entry, try b.load128(.u32x4, p, @intCast(k * 16)));
    try b.jump(head);
    b.switchToBlock(head);
    const rem = try b.readVar(0, head);
    const s0 = try b.readVar(1, head);
    const s1 = try b.readVar(2, head);
    var vs: [4]u32 = undefined;
    for (0..4) |k| vs[k] = try b.readVar(@intCast(3 + k), head);
    const ns0 = try b.fadd(s0, f1);
    const ns1 = try b.fadd(s1, s0);
    for (0..4) |k| try b.writeVar(@intCast(3 + k), head, try b.v128(.vadd_u32x4, vs[k], vs[(k + 1) % 4]));
    try b.writeVar(1, head, ns0);
    try b.writeVar(2, head, ns1);
    const left = try b.sub(rem, try b.constU64(1));
    try b.writeVar(0, head, left);
    try b.branch(left, head, exit);
    try b.sealBlock(head);
    b.switchToBlock(exit);
    for (0..4) |k| try b.store128(p, try b.readVar(@intCast(3 + k), exit), @intCast(k * 16));
    try b.ret(try b.fadd(try b.readVar(1, exit), try b.readVar(2, exit)));
    const id = try m.addFunction(a, try b.finish());

    const host = CpuFeatures.native();
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]CpuFeatures{ .{}, host }) |cpu| {
            var code = try compileModuleFor(a, &m, mode, cpu);
            defer code.deinit(a);
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try arena.getFn(*const fn (usize, u64, f64, f64) callconv(abi) f64, id);
                var buf: [4][2]u64 align(16) = .{ .{ 1, 2 }, .{ 3, 4 }, .{ 5, 6 }, .{ 7, 8 } };
                var ref = buf;
                var es0: f64 = 1.5;
                var es1: f64 = 0.25;
                for (0..6) |_| {
                    const prev = ref;
                    for (0..4) |k| {
                        ref[k] = ssa.meaning.packet(ssa.VectorOp.vadd_u32x4.encode(), prev[k], prev[(k + 1) % 4]).?;
                    }
                    const next0 = es0 + 0.25;
                    const next1 = es1 + es0;
                    es0 = next0;
                    es1 = next1;
                }
                try t.expectEqual(es0 + es1, run(@intFromPtr(&buf), 6, 1.5, 0.25));
                try t.expectEqualSlices([2]u64, &ref, &buf);
            }
        }
    }
}

test "x86 BMI1/BMI2 encoding, decoding, shifts, rotates, andn and regalloc_check" {
    const t = testing;
    const a = t.allocator;

    // 1. Direct encoding and decoder verification across low and extended GPRs.
    var raw: ArrayListUnmanaged(u8) = .empty;
    defer raw.deinit(a);
    try enc.shlxReg64(&raw, a, .r8, .r9, .r10);
    try t.expectEqualSlices(u8, "\xc4\x42\xa9\xf7\xc1", raw.items);
    const s_shlx = (check.Decoder{ .code = raw.items }).decode(0).?;
    try t.expectEqual(regalloc_check.Step{
        .kind = .op,
        .next = 5,
        .rd = 8,
        .a = 9,
        .b = 10,
        .order = .arith,
        .flags_out = false,
    }, s_shlx);

    raw.clearRetainingCapacity();
    try enc.sarxReg64(&raw, a, .rax, .rdi, .rsi);
    try t.expectEqualSlices(u8, "\xc4\xe2\xca\xf7\xc7", raw.items);
    const s_sarx = (check.Decoder{ .code = raw.items }).decode(0).?;
    try t.expectEqual(regalloc_check.Step{
        .kind = .op,
        .next = 5,
        .rd = 0,
        .a = 7,
        .b = 6,
        .order = .arith,
        .flags_out = false,
    }, s_sarx);

    raw.clearRetainingCapacity();
    try enc.shrxReg64(&raw, a, .rax, .rdi, .rsi);
    try t.expectEqualSlices(u8, "\xc4\xe2\xcb\xf7\xc7", raw.items);
    const s_shrx = (check.Decoder{ .code = raw.items }).decode(0).?;
    try t.expectEqual(regalloc_check.Step{
        .kind = .op,
        .next = 5,
        .rd = 0,
        .a = 7,
        .b = 6,
        .order = .arith,
        .flags_out = false,
    }, s_shrx);

    raw.clearRetainingCapacity();
    try enc.rorxImm64(&raw, a, .r12, .r13, 19);
    try t.expectEqualSlices(u8, "\xc4\x43\xfb\xf0\xe5\x13", raw.items);
    const s_rorx64 = (check.Decoder{ .code = raw.items }).decode(0).?;
    try t.expectEqual(regalloc_check.Step{
        .kind = .op,
        .next = 6,
        .rd = 12,
        .a = 13,
        .flags_out = false,
    }, s_rorx64);

    raw.clearRetainingCapacity();
    try enc.rorxImm32(&raw, a, .rax, .rdi, 7);
    try t.expectEqualSlices(u8, "\xc4\xe3\x7b\xf0\xc7\x07", raw.items);
    const s_rorx32 = (check.Decoder{ .code = raw.items }).decode(0).?;
    try t.expectEqual(regalloc_check.Step{
        .kind = .op,
        .next = 6,
        .rd = 0,
        .a = 7,
        .flags_out = false,
    }, s_rorx32);

    raw.clearRetainingCapacity();
    try enc.andnReg64(&raw, a, .r11, .r14, .r15);
    try t.expectEqualSlices(u8, "\xc4\x42\x88\xf2\xdf", raw.items);
    const s_andn = (check.Decoder{ .code = raw.items }).decode(0).?;
    try t.expectEqual(regalloc_check.Step{
        .kind = .op,
        .next = 5,
        .rd = 11,
        .a = 15,
        .b = 14,
        .order = .arith,
        .flags_out = true,
    }, s_andn);

    // 2. End-to-end module exercising variable shifts (non-destructive, dst==lhs, dst==rhs, lhs==rhs),
    //    immediate 64/32-bit rotates (including ror32 by 0 high-half zeroing), and BMI1 andn forms.
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // f0: variable shl, lsr, asr keeping both inputs live (non-destructive) plus aliasing cases.
    var shift_b = try ssa.SsaBuilder.init(a, "bmi2_shifts", &.{ .u64, .u64 }, .u64);
    defer shift_b.deinit();
    shift_b.switchToBlock(try shift_b.createBlock());
    const sx = try shift_b.param(0);
    const sy = try shift_b.param(1);
    const s1 = try shift_b.shl(sx, sy);
    const s2 = try shift_b.lsr(sx, sy);
    const s3 = try shift_b.asr(sx, sy);
    const s4 = try shift_b.shl(sy, sy);
    // Keep sx and sy live past all shifts, and produce a value overwriting dst==rhs.
    const s_sum = try shift_b.add(
        try shift_b.add(try shift_b.bitXor(s1, s2), try shift_b.bitXor(s3, s4)),
        try shift_b.add(sx, sy),
    );
    try shift_b.ret(s_sum);
    const shift_id = try m.addFunction(a, try shift_b.finish());

    // f1: dedicated dst==lhs (x dies while y stays live) and dst==rhs (y dies while x stays live) aliasing checks.
    var alias_lhs_b = try ssa.SsaBuilder.init(a, "bmi2_alias_lhs", &.{ .u64, .u64 }, .u64);
    defer alias_lhs_b.deinit();
    alias_lhs_b.switchToBlock(try alias_lhs_b.createBlock());
    const alx = try alias_lhs_b.param(0);
    const aly = try alias_lhs_b.param(1);
    try alias_lhs_b.ret(try alias_lhs_b.add(try alias_lhs_b.shl(alx, aly), aly));
    const alias_lhs_id = try m.addFunction(a, try alias_lhs_b.finish());

    var alias_rhs_b = try ssa.SsaBuilder.init(a, "bmi2_alias_rhs", &.{ .u64, .u64 }, .u64);
    defer alias_rhs_b.deinit();
    alias_rhs_b.switchToBlock(try alias_rhs_b.createBlock());
    const arx = try alias_rhs_b.param(0);
    const ary = try alias_rhs_b.param(1);
    try alias_rhs_b.ret(try alias_rhs_b.add(try alias_rhs_b.lsr(arx, ary), arx));
    const alias_rhs_id = try m.addFunction(a, try alias_rhs_b.finish());

    // f2: immediate ror (64-bit) and ror32 (32-bit, including k=0 and k=33) keeping x live.
    var rot_b = try ssa.SsaBuilder.init(a, "bmi2_rorx", &.{.u64}, .u64);
    defer rot_b.deinit();
    rot_b.switchToBlock(try rot_b.createBlock());
    const rx = try rot_b.param(0);
    const r1 = try rot_b.binop(.ror, .u64, rx, try rot_b.constU64(13));
    const r2 = try rot_b.binop(.ror, .u64, rx, try rot_b.constU64(65));
    const r3 = try rot_b.binop(.ror32, .u64, rx, try rot_b.constU64(0));
    const r4 = try rot_b.binop(.ror32, .u64, rx, try rot_b.constU64(7));
    const r5 = try rot_b.binop(.ror32, .u64, rx, try rot_b.constU64(37));
    const r_sum = try rot_b.add(
        try rot_b.add(try rot_b.bitXor(r1, r2), try rot_b.bitXor(r3, r4)),
        try rot_b.add(r5, rx),
    );
    try rot_b.ret(r_sum);
    const rot_id = try m.addFunction(a, try rot_b.finish());

    // f3: BMI1 andn in both operand orders (`(~x) & y`, `y & (~x)`, `(~x) & x`) keeping inputs live.
    var andn_b = try ssa.SsaBuilder.init(a, "bmi1_andn", &.{ .u64, .u64 }, .u64);
    defer andn_b.deinit();
    andn_b.switchToBlock(try andn_b.createBlock());
    const nx = try andn_b.param(0);
    const ny = try andn_b.param(1);
    const neg1 = try andn_b.constU64(math.maxInt(u64));
    const n1 = try andn_b.bitAnd(try andn_b.bitXor(nx, neg1), ny);
    const n2 = try andn_b.bitAnd(nx, try andn_b.bitXor(neg1, ny));
    const n3 = try andn_b.bitAnd(try andn_b.bitXor(nx, neg1), nx);
    try andn_b.ret(try andn_b.add(try andn_b.add(n1, n2), try andn_b.add(n3, try andn_b.bitXor(nx, ny))));
    const andn_id = try m.addFunction(a, try andn_b.finish());

    const host = CpuFeatures.native();
    const bmi_cpu: CpuFeatures = .{ .bmi1 = true, .bmi2 = true };
    const saved_withheld = regalloc.withheld;
    defer regalloc.withheld = saved_withheld;

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]struct { cpu: CpuFeatures, spill: bool }{
            .{ .cpu = .{}, .spill = false },
            .{ .cpu = bmi_cpu, .spill = false },
            .{ .cpu = bmi_cpu, .spill = true },
            .{ .cpu = host, .spill = false },
        }) |cfg| {
            regalloc.withheld = if (cfg.spill) math.maxInt(u32) else saved_withheld;
            var code = try compileModuleFor(a, &m, mode, cfg.cpu);
            defer code.deinit(a);

            const shift_bytes = code.functionBytes(shift_id);
            const rot_bytes = code.functionBytes(rot_id);
            const andn_bytes = code.functionBytes(andn_id);
            // Count VEX (`0xc4`) and legacy shift/rotate (`0xc1`/`0xd3`) instructions at instruction boundaries.
            const countInst = struct {
                fn vex(bytes: []const u8, map_want: u5, op_want: u8) usize {
                    var n: usize = 0;
                    const dec = check.Decoder{ .code = bytes };
                    var pos: u32 = 0;
                    while (pos < bytes.len) {
                        const step = dec.decode(pos).?;
                        if (bytes[pos] == 0xc4 and (bytes[pos + 1] & 0x1f) == map_want and bytes[pos + 3] == op_want) {
                            n += 1;
                        }
                        pos = step.next;
                    }
                    return n;
                }

                fn legacyOp(bytes: []const u8, op_want: u8) usize {
                    var n: usize = 0;
                    const dec = check.Decoder{ .code = bytes };
                    var pos: u32 = 0;
                    while (pos < bytes.len) {
                        const step = dec.decode(pos).?;
                        var at = pos;
                        while (at < step.next and
                            (bytes[at] == 0x66 or bytes[at] == 0xf2 or bytes[at] == 0xf3)) : (at += 1)
                        {}
                        if (at < step.next and (bytes[at] & 0xf0) == 0x40) at += 1;
                        if (at < step.next and bytes[at] == op_want) n += 1;
                        pos = step.next;
                    }
                    return n;
                }
            };

            if (cfg.cpu.bmi2) {
                try t.expectEqual(@as(usize, 4), countInst.vex(shift_bytes, 2, 0xf7));
                try t.expectEqual(@as(usize, 0), countInst.legacyOp(shift_bytes, 0xd3));
                try t.expectEqual(@as(usize, 5), countInst.vex(rot_bytes, 3, 0xf0));
                try t.expectEqual(@as(usize, 0), countInst.legacyOp(rot_bytes, 0xc1));
            } else {
                try t.expectEqual(@as(usize, 0), countInst.vex(shift_bytes, 2, 0xf7));
                try t.expectEqual(@as(usize, 0), countInst.vex(rot_bytes, 3, 0xf0));
            }
            if (cfg.cpu.bmi1) {
                try t.expectEqual(@as(usize, 3), countInst.vex(andn_bytes, 2, 0xf2));
            } else {
                try t.expectEqual(@as(usize, 0), countInst.vex(andn_bytes, 2, 0xf2));
            }

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                const can_run = (!cfg.cpu.bmi1 or host.bmi1) and (!cfg.cpu.bmi2 or host.bmi2);
                if (can_run) {
                    var arena = try @import("jit.zig").JitArena.load(a, &code);
                    defer arena.deinit();
                    const abi: lang.CallingConvention = if (mode == .native)
                        .{ .x86_64_sysv = .{} }
                    else
                        .{ .x86_64_win = .{} };
                    const runShift = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, shift_id);
                    const runAliasLhs = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, alias_lhs_id);
                    const runAliasRhs = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, alias_rhs_id);
                    const runRot = try arena.getFn(*const fn (u64) callconv(abi) u64, rot_id);
                    const runAndn = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, andn_id);

                    const vals = [_]u64{ 0, 1, 0x8000_0000_0000_0001, 0xdead_beef_cafe_babe, math.maxInt(u64) };
                    const counts = [_]u64{ 0, 1, 7, 31, 63, 64, 65, 127, math.maxInt(u64) };
                    for (vals) |vx| {
                        for (counts) |vy| {
                            const c6: u6 = @truncate(vy);
                            const e1 = vx << c6;
                            const e2 = vx >> c6;
                            const e3: u64 = @bitCast(@as(i64, @bitCast(vx)) >> c6);
                            const e4 = vy << c6;
                            const exp = ((e1 ^ e2) +% (e3 ^ e4)) +% (vx +% vy);
                            try t.expectEqual(exp, runShift(vx, vy));
                            try t.expectEqual((vx << c6) +% vy, runAliasLhs(vx, vy));
                            try t.expectEqual((vx >> c6) +% vx, runAliasRhs(vx, vy));
                            const en1 = (~vx) & vy;
                            const en2 = vx & (~vy);
                            try t.expectEqual((en1 +% en2) +% (vx ^ vy), runAndn(vx, vy));
                        }
                        const er1 = math.rotr(u64, vx, 13);
                        const er2 = math.rotr(u64, vx, 1);
                        const lo: u32 = @truncate(vx);
                        const er3: u64 = lo;
                        const er4: u64 = math.rotr(u32, lo, 7);
                        const er5: u64 = math.rotr(u32, lo, 5);
                        const exp_r = ((er1 ^ er2) +% (er3 ^ er4)) +% (er5 +% vx);
                        try t.expectEqual(exp_r, runRot(vx));
                    }
                }
            }
        }
    }
    regalloc.withheld = saved_withheld;

    // Test BMI1-only and BMI2-only feature gating, narrow u16 shifts, and decoded register aliasing.
    var narrow_m: ssa.Module = .{};
    defer narrow_m.deinit(a);
    var u16_b = try ssa.SsaBuilder.init(a, "u16_shifts", &.{ .u16, .u64 }, .u64);
    defer u16_b.deinit();
    u16_b.switchToBlock(try u16_b.createBlock());
    const ux = try u16_b.param(0);
    const uc = try u16_b.param(1);
    const u_shl = try u16_b.binop(.shl, .u16, ux, uc);
    const u_lsr = try u16_b.binop(.lsr, .u16, ux, uc);
    const u_asr16 = try u16_b.binop(.asr, .u16, ux, uc);
    const u_asr_wide = try u16_b.binop(.asr, .u64, ux, uc);
    try u16_b.ret(try u16_b.add(try u16_b.add(u_shl, u_lsr), try u16_b.add(u_asr16, u_asr_wide)));
    const u16_id = try narrow_m.addFunction(a, try u16_b.finish());

    {
        var only_bmi1 = try compileModuleFor(a, &m, .native, .{ .bmi1 = true });
        defer only_bmi1.deinit(a);
        try t.expectEqual(@as(usize, 0), countVexInst(only_bmi1.functionBytes(shift_id), 2, 0xf7));
        try t.expectEqual(@as(usize, 0), countVexInst(only_bmi1.functionBytes(rot_id), 3, 0xf0));
        try t.expectEqual(@as(usize, 3), countVexInst(only_bmi1.functionBytes(andn_id), 2, 0xf2));

        var only_bmi2 = try compileModuleFor(a, &m, .native, .{ .bmi2 = true });
        defer only_bmi2.deinit(a);
        try t.expectEqual(@as(usize, 4), countVexInst(only_bmi2.functionBytes(shift_id), 2, 0xf7));
        try t.expectEqual(@as(usize, 5), countVexInst(only_bmi2.functionBytes(rot_id), 3, 0xf0));
        try t.expectEqual(@as(usize, 0), countVexInst(only_bmi2.functionBytes(andn_id), 2, 0xf2));

        // Verify all three register-aliasing shapes on emitted BMI2 shifts independently:
        // self-shift (`a == b`), `dst == lhs` (`rd == a`), and `dst == rhs` (`rd == b`).
        var saw_self_shift = false;
        var saw_dst_eq_lhs = false;
        var saw_dst_eq_rhs = false;
        for ([_][]const u8{
            only_bmi2.functionBytes(shift_id),
            only_bmi2.functionBytes(alias_lhs_id),
            only_bmi2.functionBytes(alias_rhs_id),
        }) |bytes| {
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (bytes[pos] == 0xc4 and (bytes[pos + 1] & 0x1f) == 2 and bytes[pos + 3] == 0xf7) {
                    if (s.a == s.b) saw_self_shift = true;
                    if (s.rd == s.a and s.a != s.b) saw_dst_eq_lhs = true;
                    if (s.rd == s.b and s.a != s.b) saw_dst_eq_rhs = true;
                }
                pos = s.next;
            }
        }
        try t.expect(saw_self_shift);
        try t.expect(saw_dst_eq_lhs);
        try t.expect(saw_dst_eq_rhs);

        // u16 shifts and u16-lhs wide asr must stay on legacy shifts (zero BMI2 f7) and match exact semantics.
        var u16_code = try compileModuleFor(a, &narrow_m, .native, bmi_cpu);
        defer u16_code.deinit(a);
        try t.expectEqual(@as(usize, 0), countVexInst(u16_code.functionBytes(u16_id), 2, 0xf7));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &u16_code);
            defer arena.deinit();
            const runU16 = try arena.getFn(*const fn (u16, u64) callconv(.{ .x86_64_sysv = .{} }) u64, u16_id);
            for ([_]u16{ 0, 1, 0x7fff, 0x8000, 0xf055, 0xffff }) |uv| {
                for ([_]u64{ 0, 1, 7, 15, 16, 17, 63, 64 }) |ucv| {
                    const c4: u4 = @truncate(ucv);
                    const c6: u6 = @truncate(ucv);
                    const e_shl: u64 = uv << c4;
                    const e_lsr: u64 = uv >> c4;
                    const e_asr16: u64 = @as(u16, @bitCast(@as(i16, @bitCast(uv)) >> c4));
                    const sext: i64 = @as(i16, @bitCast(uv));
                    const e_wide: u64 = @bitCast(sext >> c6);
                    try t.expectEqual((e_shl +% e_lsr) +% (e_asr16 +% e_wide), runU16(uv, ucv));
                }
            }
        }
    }

    // 3. Adversarial regalloc_check test: swapping operands of decoded shlx or andn must fail with .operands_swapped.
    if (check.on) {
        const SwapVex = struct {
            const Isa = struct {
                isa: check.Decoder,

                pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                    var s = self.isa.decode(pos) orelse return null;
                    if (s.kind == .op and s.order == .arith and s.a != regalloc_check.NO and s.b != regalloc_check.NO) {
                        mem.swap(u8, &s.a, &s.b);
                    }
                    return s;
                }
            };
            witness: check.Witness = .{ .see = see },
            refused: u32 = 0,
            passed: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                var fault: regalloc_check.Fault = .{};
                if (regalloc_check.For(Isa).run(arena.allocator(), in, .{ .isa = isa }, &fault)) |_| {
                    self.passed += 1;
                } else |_| if (fault.kind == .operands_swapped) {
                    self.refused += 1;
                }
            }
        };
        var adv_m: ssa.Module = .{};
        defer adv_m.deinit(a);
        var sb = try ssa.SsaBuilder.init(a, "adv_shlx", &.{ .u64, .u64 }, .u64);
        defer sb.deinit();
        sb.switchToBlock(try sb.createBlock());
        try sb.ret(try sb.shl(try sb.param(0), try sb.param(1)));
        _ = try adv_m.addFunction(a, try sb.finish());

        var ab = try ssa.SsaBuilder.init(a, "adv_andn", &.{ .u64, .u64 }, .u64);
        defer ab.deinit();
        ab.switchToBlock(try ab.createBlock());
        try ab.ret(try ab.bitAnd(try ab.bitXor(try ab.param(0), try ab.constU64(math.maxInt(u64))), try ab.param(1)));
        _ = try adv_m.addFunction(a, try ab.finish());

        // Scaled address with equal constant in base and displacement must still reject swapped base/index.
        var gb = try ssa.SsaBuilder.init(a, "adv_lea_const", &.{.u64}, .u64);
        defer gb.deinit();
        gb.switchToBlock(try gb.createBlock());
        const k16 = try gb.constU64(16);
        try gb.ret(try gb.add(try gb.gep(k16, try gb.param(0), 8), k16));
        _ = try adv_m.addFunction(a, try gb.finish());

        var w = SwapVex{};
        check.witness = &w.witness;
        defer check.witness = null;
        var adv_out = try compileModuleFor(a, &adv_m, .native, bmi_cpu);
        adv_out.deinit(a);
        try t.expectEqual([2]u32{ 3, 0 }, .{ w.refused, w.passed });
    }
}

fn countVexInst(bytes: []const u8, map_want: u5, op_want: u8) usize {
    var n: usize = 0;
    const dec = check.Decoder{ .code = bytes };
    var pos: u32 = 0;
    while (pos < bytes.len) {
        const step = dec.decode(pos).?;
        if (bytes[pos] == 0xc4 and (bytes[pos + 1] & 0x1f) == map_want and bytes[pos + 3] == op_want) {
            n += 1;
        } else if (map_want == 1 and bytes[pos] == 0xc5 and bytes[pos + 2] == op_want) {
            n += 1;
        }
        pos = step.next;
    }
    return n;
}

test "x86 folds 3-operand LEA [base + idx*scale + disp] and chained indexed loads" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // f0: (add (add base (shl idx k)) imm32), (add (gep base idx s) imm32),
    //     (add (add base idx) imm32), (add (add base imm32) (shl idx 3)), and (add (shl idx 3) (add base imm32)).
    var lea_b = try ssa.SsaBuilder.init(a, "lea3", &.{ .u64, .u64 }, .u64);
    defer lea_b.deinit();
    lea_b.switchToBlock(try lea_b.createBlock());
    const base = try lea_b.param(0);
    const idx = try lea_b.param(1);
    const c1 = try lea_b.add(try lea_b.add(base, try lea_b.shl(idx, try lea_b.constU64(1))), try lea_b.constU64(40));
    const c2 = try lea_b.add(try lea_b.add(base, try lea_b.shl(idx, try lea_b.constU64(2))), try lea_b.constU64(1000));
    const c3 = try lea_b.add(
        try lea_b.add(base, try lea_b.shl(idx, try lea_b.constU64(3))),
        try lea_b.constU64(@bitCast(@as(i64, -24))),
    );
    const c4 = try lea_b.add(try lea_b.gep(base, idx, 8), try lea_b.constU64(64));
    const c5 = try lea_b.add(try lea_b.gep(base, idx, 4), try lea_b.constU64(@bitCast(@as(i64, -16))));
    const c6 = try lea_b.add(try lea_b.add(base, idx), try lea_b.constU64(7));
    const c7 = try lea_b.add(try lea_b.add(base, try lea_b.constU64(12)), try lea_b.shl(idx, try lea_b.constU64(3)));
    const c8 = try lea_b.add(try lea_b.shl(idx, try lea_b.constU64(2)), try lea_b.add(base, try lea_b.constU64(28)));
    // Keep base and idx live at the end to verify non-destructive 3-op LEA.
    var acc = try lea_b.add(c1, c2);
    acc = try lea_b.add(acc, c3);
    acc = try lea_b.add(acc, c4);
    acc = try lea_b.add(acc, c5);
    acc = try lea_b.add(acc, c6);
    acc = try lea_b.add(acc, c7);
    acc = try lea_b.add(acc, c8);
    acc = try lea_b.add(acc, try lea_b.bitXor(base, idx));
    try lea_b.ret(acc);
    const lea_id = try m.addFunction(a, try lea_b.finish());

    // f1: chained load64(add(gep(ptr, idx, 8), 16), 8) -> single `mov reg, [ptr + idx*8 + 24]`.
    var mem_b = try ssa.SsaBuilder.init(a, "lea3_mem", &.{ .ptr, .u64 }, .u64);
    defer mem_b.deinit();
    mem_b.switchToBlock(try mem_b.createBlock());
    const mp = try mem_b.param(0);
    const mi = try mem_b.param(1);
    const addr = try mem_b.add(try mem_b.gep(mp, mi, 8), try mem_b.constU64(16));
    try mem_b.ret(try mem_b.load64(addr, 8));
    const mem_id = try m.addFunction(a, try mem_b.finish());

    // f1b: displacement overflow in chained memory fold (`maxInt(i32) + 8` exceeds i32, must fall back cleanly).
    var ovf_b = try ssa.SsaBuilder.init(a, "lea3_mem_ovf", &.{ .ptr, .u64 }, .u64);
    defer ovf_b.deinit();
    ovf_b.switchToBlock(try ovf_b.createBlock());
    const op_ptr = try ovf_b.param(0);
    const op_idx = try ovf_b.param(1);
    const max_i32_k = try ovf_b.constU64(@intCast(math.maxInt(i32)));
    const shifted_ptr = try ovf_b.sub(op_ptr, max_i32_k);
    const ovf_addr = try ovf_b.add(try ovf_b.gep(shifted_ptr, op_idx, 8), max_i32_k);
    try ovf_b.ret(try ovf_b.load64(ovf_addr, 8));
    const ovf_id = try m.addFunction(a, try ovf_b.finish());

    // f2: stack_alloc base + idx*8 + disp via 3-op LEA.
    var stk_b = try ssa.SsaBuilder.init(a, "lea3_stk", &.{.u64}, .u64);
    defer stk_b.deinit();
    stk_b.switchToBlock(try stk_b.createBlock());
    const si = try stk_b.param(0);
    const slot = try stk_b.stackAlloc(64, 8);
    try stk_b.store64(slot, try stk_b.constU64(0x1122_3344_5566_7788), 24);
    const slot_addr = try stk_b.add(try stk_b.gep(slot, si, 8), try stk_b.constU64(8));
    try stk_b.ret(try stk_b.load64(slot_addr, 0));
    const stk_id = try m.addFunction(a, try stk_b.finish());

    // f3: chained indexed stores across all four widths + f64 store + negative folded displacement.
    var st_b = try ssa.SsaBuilder.init(a, "lea3_stores", &.{ .ptr, .u64, .u64, .f64 }, .void);
    defer st_b.deinit();
    st_b.switchToBlock(try st_b.createBlock());
    const sp = try st_b.param(0);
    const si2 = try st_b.param(1);
    const sv = try st_b.param(2);
    const sf = try st_b.param(3);
    try st_b.store8(try st_b.add(try st_b.gep(sp, si2, 1), try st_b.constU64(4)), sv, 2);
    try st_b.store16(try st_b.add(try st_b.gep(sp, si2, 2), try st_b.constU64(8)), sv, 4);
    try st_b.store32(try st_b.add(try st_b.gep(sp, si2, 4), try st_b.constU64(16)), sv, 8);
    try st_b.store64(
        try st_b.add(try st_b.gep(sp, si2, 8), try st_b.constU64(@bitCast(@as(i64, -8)))),
        sv,
        40,
    );
    try st_b.store64(try st_b.add(try st_b.gep(sp, si2, 8), try st_b.constU64(48)), sf, 8);
    try st_b.ret(ssa.NONE);
    const st_id = try m.addFunction(a, try st_b.finish());

    // f4: deep chains (12x sub + 35x distinct add) and i32 displacement boundaries/overflow + call interference.
    var id_b = try ssa.SsaBuilder.init(a, "id_call", &.{.u64}, .u64);
    defer id_b.deinit();
    id_b.switchToBlock(try id_b.createBlock());
    try id_b.ret(try id_b.param(0));
    const id_fn = try m.addFunction(a, try id_b.finish());

    var chain_b = try ssa.SsaBuilder.init(a, "lea3_bounds", &.{ .u64, .u64 }, .u64);
    defer chain_b.deinit();
    chain_b.switchToBlock(try chain_b.createBlock());
    const cb = try chain_b.param(0);
    const ci = try chain_b.param(1);
    var p_sub = try chain_b.gep(cb, ci, 8);
    for (0..12) |_| p_sub = try chain_b.sub(p_sub, try chain_b.constU64(1));
    var p_add = try chain_b.gep(cb, ci, 8);
    for (1..36) |k| p_add = try chain_b.add(p_add, try chain_b.constU64(k));
    const max_i32_u: u64 = @intCast(math.maxInt(i32));
    const min_i32_u: u64 = @bitCast(@as(i64, math.minInt(i32)));
    const b_hi = try chain_b.add(
        try chain_b.add(try chain_b.gep(cb, ci, 4), try chain_b.constU64(max_i32_u)),
        try chain_b.constU64(8),
    );
    const b_lo = try chain_b.sub(try chain_b.gep(cb, ci, 4), try chain_b.constU64(min_i32_u));
    // Live-range interference: call between folded producer (gep) and consumer (add).
    const pre_call = try chain_b.gep(cb, ci, 2);
    const side = try chain_b.call(id_fn, .u64, &.{ci});
    const post_call = try chain_b.add(pre_call, try chain_b.constU64(16));
    try chain_b.ret(try chain_b.add(
        try chain_b.add(p_sub, p_add),
        try chain_b.add(try chain_b.add(b_hi, b_lo), try chain_b.add(post_call, side)),
    ));
    const chain_id = try m.addFunction(a, try chain_b.finish());

    const saved_withheld = regalloc.withheld;
    defer regalloc.withheld = saved_withheld;
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]bool{ false, true }) |spill| {
            regalloc.withheld = if (spill) math.maxInt(u32) else saved_withheld;
            var code = try compileModule(a, &m, mode);
            defer code.deinit(a);

            if (!spill) {
                const lea_bytes = code.functionBytes(lea_id);
                // All 8 expressions fold into indexed LEAs (`0x8d` with SIB); zero standalone `shl imm` (`0xc1`).
                var lea_count: usize = 0;
                var shl_imm_count: usize = 0;
                const dec = check.Decoder{ .code = lea_bytes };
                var pos: u32 = 0;
                while (pos < lea_bytes.len) {
                    const s = dec.decode(pos).?;
                    var at = pos;
                    if (at < s.next and (lea_bytes[at] & 0xf0) == 0x40) at += 1;
                    if (at < s.next and lea_bytes[at] == 0xc1) shl_imm_count += 1;
                    if (s.kind == .op and s.a != regalloc_check.NO and s.b != regalloc_check.NO and !s.flags_out) {
                        lea_count += 1;
                    }
                    pos = s.next;
                }
                try t.expectEqual(@as(usize, 0), shl_imm_count);
                try t.expect(lea_count >= 8);

                // f1 folds gep + add 16 + load64(..., 8) into one indexed load with disp=24.
                const mem_bytes = code.functionBytes(mem_id);
                const mdec = check.Decoder{ .code = mem_bytes };
                var saw_disp24 = false;
                var mpos: u32 = 0;
                while (mpos < mem_bytes.len) {
                    const s = mdec.decode(mpos).?;
                    if (s.kind == .load and s.index != regalloc_check.NO and s.disp == 24) saw_disp24 = true;
                    mpos = s.next;
                }
                try t.expect(saw_disp24);
            }

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runLea = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, lea_id);
                const runMem = try arena.getFn(*const fn ([*]const u64, u64) callconv(abi) u64, mem_id);
                const runOvf = try arena.getFn(*const fn ([*]const u64, u64) callconv(abi) u64, ovf_id);
                const runStk = try arena.getFn(*const fn (u64) callconv(abi) u64, stk_id);
                const runSt = try arena.getFn(*const fn ([*]u8, u64, u64, f64) callconv(abi) void, st_id);
                const runChain = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, chain_id);

                for ([_]struct { b: u64, i: u64 }{
                    .{ .b = 0, .i = 0 },
                    .{ .b = 100, .i = 7 },
                    .{ .b = 0x1234_5678_9abc_def0, .i = 0x0000_0001_0000_0005 },
                    .{ .b = math.maxInt(u64), .i = math.maxInt(u64) },
                }) |p| {
                    const exp: u64 = (p.b +% p.i *% 2 +% 40) +%
                        (p.b +% p.i *% 4 +% 1000) +%
                        (p.b +% p.i *% 8 -% 24) +%
                        (p.b +% p.i *% 8 +% 64) +%
                        (p.b +% p.i *% 4 -% 16) +%
                        (p.b +% p.i +% 7) +%
                        (p.b +% p.i *% 8 +% 12) +%
                        (p.b +% p.i *% 4 +% 28) +%
                        (p.b ^ p.i);
                    try t.expectEqual(exp, runLea(p.b, p.i));

                    const exp_sub = (p.b +% p.i *% 8) -% 12;
                    const exp_add = (p.b +% p.i *% 8) +% 630;
                    const exp_hi = (p.b +% p.i *% 4) +% @as(u64, math.maxInt(i32)) +% 8;
                    const exp_lo = (p.b +% p.i *% 4) -% @as(u64, @bitCast(@as(i64, math.minInt(i32))));
                    const exp_post = (p.b +% p.i *% 2 +% 16) +% p.i;
                    try t.expectEqual((exp_sub +% exp_add) +% ((exp_hi +% exp_lo) +% exp_post), runChain(p.b, p.i));
                }
                const arr = [_]u64{ 10, 20, 30, 40, 50, 60, 70 };
                try t.expectEqual(@as(u64, 60), runMem(&arr, 2)); // arr[2 + 3] = arr[5] = 60
                try t.expectEqual(@as(u64, 40), runOvf(&arr, 2)); // (ptr - maxI32) + 2*8 + maxI32 + 8 = arr[3] = 40
                try t.expectEqual(@as(u64, 0x1122_3344_5566_7788), runStk(2)); // 2*8 + 8 = 24

                var sbuf: [128]u8 align(8) = @splat(0);
                const sv_in: u64 = 0x1122_3344_5566_7788;
                const sf_in: f64 = -3.75;
                runSt(&sbuf, 2, sv_in, sf_in);
                try t.expectEqual(@as(u8, 0x88), sbuf[2 + 6]);
                try t.expectEqual(@as(u16, 0x7788), mem.readInt(u16, sbuf[4 + 12 ..][0..2], .little));
                try t.expectEqual(@as(u32, 0x5566_7788), mem.readInt(u32, sbuf[8 + 24 ..][0..4], .little));
                try t.expectEqual(sv_in, mem.readInt(u64, sbuf[16 + 32 ..][0..8], .little));
                try t.expectEqual(@as(u64, @bitCast(sf_in)), mem.readInt(u64, sbuf[16 + 56 ..][0..8], .little));
            }
        }
    }
}

test "x86 direct zero-count shift across block boundary passes regalloc_check" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    for ([_]ssa.Op{ .shl, .lsr, .asr }) |op| {
        var b = try ssa.SsaBuilder.init(a, "zero_shift", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const b0 = try b.createBlock();
        const b1 = try b.createBlock();
        b.switchToBlock(b0);
        const diff = try b.sub(try b.param(0), try b.param(1));
        const shifted = try b.binop(op, .u64, diff, try b.constU64(0));
        try b.jump(b1);
        b.switchToBlock(b1);
        try b.ret(shifted);
        _ = try m.addFunction(a, try b.finish());
    }
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            for (0..3) |fn_id| {
                const run = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, @intCast(fn_id));
                try t.expectEqual(@as(u64, 30), run(42, 12));
            }
        }
    }
}

test "x86 call save rematerializes constant across call under callee-saved pressure" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const helper_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "helper", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.mul(x, try b.constU64(3));
        try b.ret(try b.add(y, try b.constU64(1)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const caller_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "caller", &.{ .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        var ps: [6]u32 = undefined;
        for (0..6) |k| ps[k] = try b.param(@intCast(k));
        const big = try b.constU64(0x1234_5678_9abc_def1);
        const fn_ptr = try b.fnPtr(helper_id);
        const pre = try b.binop(.bit_xor, .u64, ps[0], big);
        const r1 = try b.callIndirect(fn_ptr, .u64, &.{pre});
        var acc = try b.add(r1, big);
        for (0..6) |k| {
            acc = try b.add(acc, ps[k]);
            acc = try b.binop(.bit_xor, .u64, acc, big);
        }
        try b.ret(acc);
        break :blk try m.addFunction(a, try b.finish());
    };
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const run = try arena.getFn(*const fn (u64, u64, u64, u64, u64, u64) callconv(abi) u64, caller_id);
            const big: u64 = 0x1234_5678_9abc_def1;
            const args = [6]u64{ 10, 20, 30, 40, 50, 60 };
            var expected: u64 = ((args[0] ^ big) *% 3 +% 1) +% big;
            for (args) |v| {
                expected = (expected +% v) ^ big;
            }
            try t.expectEqual(expected, run(args[0], args[1], args[2], args[3], args[4], args[5]));
        }
    }
}

fn skipRex(bytes: []const u8, pos: u32) usize {
    return if (pos < bytes.len and bytes[pos] >= 0x40 and bytes[pos] <= 0x4f) pos + 1 else pos;
}

test "x86 rotates top-tested loops to bottom-tested and lowers bitset and range guards on SysV and Win64" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Top-tested array sum loop: opt.lowerLoops rotates to entry guard + bottom-tested latch with zero loop `jmp`.
    const sum_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "sum_arr", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const xs = try b.param(0);
        const n = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const v = try b.load64(try b.gep(xs, i, 8), 0);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.writeVar(1, body, try b.add(acc, v));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Bitset membership chain (`x == 1 || x == 3 || x == 5 || x == 9`) lowered by sets.run.
    const set_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "in_set", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hit = try b.createBlock();
        const miss = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        var cur = entry;
        for ([_]u64{ 1, 3, 5, 9 }) |member| {
            const next = try b.createBlock();
            b.switchToBlock(cur);
            try b.branch(try b.cmp(.cmp_eq, x, try b.constU64(member)), hit, next);
            cur = next;
        }
        b.switchToBlock(cur);
        try b.jump(miss);
        b.switchToBlock(hit);
        try b.ret(try b.constU64(1));
        b.switchToBlock(miss);
        try b.ret(try b.constU64(0));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Two-sided range test (`10 <= x && x <= 25`) collapsed to one unsigned compare by sets.ranges.
    const range_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "in_range", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const second = try b.createBlock();
        const hit = try b.createBlock();
        const miss = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(try b.cmp(.cmp_ule, try b.constU64(10), x), second, miss);
        b.switchToBlock(second);
        try b.branch(try b.cmp(.cmp_ule, x, try b.constU64(25)), hit, miss);
        b.switchToBlock(hit);
        try b.ret(try b.constU64(1));
        b.switchToBlock(miss);
        try b.ret(try b.constU64(0));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        const bytes = code.functionBytes(sum_id);
        const dec = check.Decoder{ .code = bytes };
        var pos: u32 = 0;
        var back_conds: usize = 0;
        var back_jmps: usize = 0;
        var loop_start: u32 = 0;
        var loop_latch: u32 = 0;
        while (pos < bytes.len) {
            const step = dec.decode(pos).?;
            if (step.kind == .jump and step.target <= pos) back_jmps += 1;
            if (step.kind == .cond and step.target >= 0 and step.target < pos) {
                back_conds += 1;
                loop_start = @intCast(step.target);
                loop_latch = pos;
                try t.expectEqual(@as(i64, 0), @mod(step.target, 16));
            }
            pos = step.next;
        }
        try t.expectEqual(@as(usize, 1), back_conds);
        try t.expectEqual(@as(usize, 0), back_jmps);
        pos = loop_start;
        while (pos <= loop_latch) {
            const step = dec.decode(pos).?;
            try t.expect(step.kind != .jump);
            pos = step.next;
        }

        // Bitset membership must drop from 4 branches to 2 and emit variable right-shift `shr r, cl` (`d3 /5`).
        const set_bytes = code.functionBytes(set_id);
        const set_dec = check.Decoder{ .code = set_bytes };
        var spos: u32 = 0;
        var set_conds: usize = 0;
        var saw_shr_cl = false;
        while (spos < set_bytes.len) {
            const step = set_dec.decode(spos).?;
            if (step.kind == .cond) set_conds += 1;
            const op_at = skipRex(set_bytes, spos);
            if (op_at + 1 < step.next and set_bytes[op_at] == 0xd3 and (set_bytes[op_at + 1] & 0x38) == 0x28) {
                saw_shr_cl = true;
            }
            spos = step.next;
        }
        try t.expectEqual(@as(usize, 2), set_conds);
        try t.expect(saw_shr_cl);

        // Range test must collapse from 2 conditional jumps down to 1.
        const range_bytes = code.functionBytes(range_id);
        const range_dec = check.Decoder{ .code = range_bytes };
        var rpos: u32 = 0;
        var range_conds: usize = 0;
        while (rpos < range_bytes.len) {
            const step = range_dec.decode(rpos).?;
            if (step.kind == .cond) range_conds += 1;
            rpos = step.next;
        }
        try t.expectEqual(@as(usize, 1), range_conds);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const runSum = try arena.getFn(*const fn ([*]const u64, u64) callconv(abi) u64, sum_id);
            const runSet = try arena.getFn(*const fn (u64) callconv(abi) u64, set_id);
            const runRange = try arena.getFn(*const fn (u64) callconv(abi) u64, range_id);
            const data = [_]u64{ 3, 7, 11, 19, 23, 29, 31 };
            try t.expectEqual(@as(u64, 0), runSum(&data, 0));
            try t.expectEqual(@as(u64, 3), runSum(&data, 1));
            try t.expectEqual(@as(u64, 123), runSum(&data, data.len));
            for ([_]u64{ 0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 64, math.maxInt(u64) }) |v| {
                const want: u64 = @intFromBool(v == 1 or v == 3 or v == 5 or v == 9);
                try t.expectEqual(want, runSet(v));
            }
            for ([_]u64{ 0, 9, 10, 17, 25, 26, math.maxInt(u64) }) |v| {
                try t.expectEqual(@as(u64, @intFromBool(v >= 10 and v <= 25)), runRange(v));
            }
        }
    }
}

test "x86 lowers carry chains, adds_c/subs_b, and branchless bitwise comparisons on SysV and Win64" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Checked-sum loops triggering carries.zig (`sum < total` and `total <= sum` rewritten against `y`).
    var carry_ids: [2]u32 = undefined;
    for ([_]bool{ false, true }, 0..) |use_ule, idx| {
        var b = try ssa.SsaBuilder.init(a, "checked_sum", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const wrapped = try b.createBlock();
        const out = try b.createBlock();
        b.switchToBlock(entry);
        const step = try b.param(0);
        const turns = try b.param(1);
        const zero = try b.constU64(0);
        try b.writeVar(0, entry, zero);
        try b.writeVar(1, entry, zero);
        try b.jump(head);
        b.switchToBlock(head);
        const total = try b.readVar(0, head);
        const k = try b.readVar(1, head);
        const y = try b.bitXor(step, k);
        const sum = try b.add(total, y);
        if (use_ule) {
            try b.branch(try b.cmp(.cmp_ule, total, sum), body, wrapped);
        } else {
            try b.branch(try b.cmp(.cmp_ult, sum, total), wrapped, body);
        }
        b.switchToBlock(body);
        try b.writeVar(0, body, sum);
        const more = try b.add(k, try b.constU64(1));
        try b.writeVar(1, body, more);
        try b.branch(try b.cmp(.cmp_ult, more, turns), head, out);
        try b.sealBlock(head);
        b.switchToBlock(wrapped);
        try b.ret(try b.constU64(7));
        b.switchToBlock(out);
        try b.ret(sum);
        carry_ids[idx] = try m.addFunction(a, try b.finish());
    }

    // 2. Explicit 128-bit add-with-carry (`adds_c`) and sub-with-borrow (`subs_b`) chains.
    const wide_carry_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "wide_carry", &.{ .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const a_lo = try b.param(0);
        const a_hi = try b.param(1);
        const b_lo = try b.param(2);
        const b_hi = try b.param(3);
        const add_c = try b.addsC(a_lo, b_lo);
        const sum_hi = try b.add(try b.add(a_hi, b_hi), add_c);
        const sub_b = try b.subsB(a_lo, b_lo);
        const diff_hi = try b.sub(try b.sub(a_hi, b_hi), sub_b);
        try b.ret(try b.bitXor(sum_hi, try b.shl(diff_hi, try b.constU64(1))));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Explicit bitwise comparison joins (`(a < b) & (c < d)` and `(a == b) | (c < d)`): 2 `setcc` + `and`/`or`.
    var join_ids: [2]u32 = undefined;
    for ([_]bool{ true, false }, 0..) |is_and, idx| {
        var b = try ssa.SsaBuilder.init(a, "joined_br", &.{ .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        b.switchToBlock(entry);
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const p2 = try b.param(2);
        const p3 = try b.param(3);
        const c1 = try b.cmp(if (is_and) .cmp_lt else .cmp_eq, p0, p1);
        const c2 = try b.cmp(.cmp_ult, p2, p3);
        const combined = if (is_and) try b.bitAnd(c1, c2) else try b.bitOr(c1, c2);
        try b.branch(combined, yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.constU64(111));
        b.switchToBlock(no);
        try b.ret(try b.constU64(222));
        join_ids[idx] = try m.addFunction(a, try b.finish());
    }

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        // Verify `adds_c` and `subs_b` emit decoded `setc` (`0f 92`) + `movzx` (`0f b6`) pairs.
        const wbytes = code.functionBytes(wide_carry_id);
        const wdec = check.Decoder{ .code = wbytes };
        var wpos: u32 = 0;
        var setc_pairs: usize = 0;
        while (wpos < wbytes.len) {
            const s1 = wdec.decode(wpos).?;
            const op1 = skipRex(wbytes, wpos);
            if (s1.kind == .op and s1.flags_in and op1 + 1 < s1.next and
                wbytes[op1] == 0x0f and wbytes[op1 + 1] == 0x92 and s1.next < wbytes.len)
            {
                const s2 = wdec.decode(s1.next).?;
                const op2 = skipRex(wbytes, s1.next);
                if (s2.kind == .mask and s2.keep == 0xff and op2 + 1 < s2.next and
                    wbytes[op2] == 0x0f and wbytes[op2 + 1] == 0xb6)
                {
                    setc_pairs += 1;
                }
            }
            wpos = s1.next;
        }
        try t.expectEqual(@as(usize, 2), setc_pairs);

        // `carries.zig` + `selectOverflow` update `total` in-place: decoded `add` (`01`/`03`) followed
        // directly by conditional branch (`jcc`) consuming `add`'s CF flag without any redundant `cmp`.
        for (carry_ids) |id| {
            const cbytes = code.functionBytes(id);
            const cdec = check.Decoder{ .code = cbytes };
            var cpos: u32 = 0;
            var saw_add_jcc = false;
            while (cpos < cbytes.len) {
                const s1 = cdec.decode(cpos).?;
                const op1 = skipRex(cbytes, cpos);
                if (s1.kind == .op and s1.rd < 16 and s1.a == s1.rd and s1.b < 16 and
                    (cbytes[op1] == 0x01 or cbytes[op1] == 0x03) and s1.next < cbytes.len)
                {
                    const s2 = cdec.decode(s1.next).?;
                    if (s2.kind == .cond and s2.flags_in) saw_add_jcc = true;
                }
                cpos = s1.next;
            }
            try t.expect(saw_add_jcc);
        }

        // Joined branches emit 2 branchless `setcc`s, actual `and`/`or` (`21`/`09`), and 1 `jcc` directly
        // consuming the flags (redundant `test` eliminated by `peephole.redundantTestPass`).
        for (join_ids, [_]u8{ 0x21, 0x09 }) |id, want_join_op| {
            const jbytes = code.functionBytes(id);
            const jdec = check.Decoder{ .code = jbytes };
            var jpos: u32 = 0;
            var cond_jumps: usize = 0;
            var setccs: usize = 0;
            var saw_combine = false;
            while (jpos < jbytes.len) {
                const s1 = jdec.decode(jpos).?;
                const op1 = skipRex(jbytes, jpos);
                if (s1.kind == .cond) cond_jumps += 1;
                if (s1.kind == .op and s1.flags_in and op1 + 1 < s1.next and
                    jbytes[op1] == 0x0f and (jbytes[op1 + 1] & 0xf0) == 0x90)
                {
                    setccs += 1;
                }
                if (s1.kind == .op and s1.flags_out and s1.rd < 16 and
                    jbytes[op1] == want_join_op and s1.next < jbytes.len)
                {
                    const s2 = jdec.decode(s1.next).?;
                    if (s2.kind == .cond and s2.flags_in) saw_combine = true;
                }
                jpos = s1.next;
            }
            try t.expectEqual(@as(usize, 1), cond_jumps);
            try t.expectEqual(@as(usize, 2), setccs);
            try t.expect(saw_combine);
        }

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const runWide = try arena.getFn(*const fn (u64, u64, u64, u64) callconv(abi) u64, wide_carry_id);
            for ([_][4]u64{
                .{ 0, 0, 0, 0 },
                .{ math.maxInt(u64), 10, 1, 5 },
                .{ 3, 20, 7, 5 },
                .{ math.maxInt(u64), math.maxInt(u64), math.maxInt(u64), 0 },
            }) |args| {
                const add_c: u64 = @intFromBool(@addWithOverflow(args[0], args[2])[1] != 0);
                const sub_b: u64 = @intFromBool(@subWithOverflow(args[0], args[2])[1] != 0);
                const sum_hi = args[1] +% args[3] +% add_c;
                const diff_hi = args[1] -% args[3] -% sub_b;
                try t.expectEqual(sum_hi ^ (diff_hi << 1), runWide(args[0], args[1], args[2], args[3]));
            }
            for (carry_ids) |id| {
                const runCarry = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, id);
                for ([_]u64{ 0, 1, 1 << 63, math.maxInt(u64) }) |step| {
                    for ([_]u64{ 1, 2, 9 }) |turns| {
                        var total: u64 = 0;
                        const want: u64 = blk: {
                            for (0..turns) |k| {
                                const y = step ^ @as(u64, k);
                                const ov = @addWithOverflow(total, y);
                                if (ov[1] != 0) break :blk 7;
                                total = ov[0];
                            }
                            break :blk total;
                        };
                        try t.expectEqual(want, runCarry(step, turns));
                    }
                }
            }
            const samples = [_]u64{ 0, 5, 10, @bitCast(@as(i64, -1)), @bitCast(@as(i64, math.minInt(i64))) };
            for (join_ids, [_]bool{ true, false }) |id, is_and| {
                const runJoin = try arena.getFn(*const fn (u64, u64, u64, u64) callconv(abi) u64, id);
                for (samples) |p0| {
                    for (samples) |p1| {
                        for ([_]u64{ 0, 4, math.maxInt(u64) }) |p2| {
                            const p3: u64 = 4;
                            const cond = if (is_and)
                                (@as(i64, @bitCast(p0)) < @as(i64, @bitCast(p1))) and (p2 < p3)
                            else
                                (p0 == p1) or (p2 < p3);
                            try t.expectEqual(if (cond) @as(u64, 111) else 222, runJoin(p0, p1, p2, p3));
                        }
                    }
                }
            }
        }
    }
}

test "x86 lowers three-way comparisons and flag-consuming carry increments on SysV and Win64" {
    const t = testing;
    const a = t.allocator;

    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Materialized three-way comparisons: unsigned raw/masked/const and signed raw/masked.
    const ord_u64_raw = blk: {
        var b = try ssa.SsaBuilder.init(a, "ord_u64_raw", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        try b.ret(try b.sub(try b.cmp(.cmp_ult, y, x), try b.cmp(.cmp_ult, x, y)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const ord_u64_mask8 = blk: {
        var b = try ssa.SsaBuilder.init(a, "ord_u64_mask8", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const diff = try b.sub(try b.cmp(.cmp_ult, y, x), try b.cmp(.cmp_ult, x, y));
        try b.ret(try b.bitAnd(diff, try b.constU64(0xff)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const ord_u32_mask8 = blk: {
        var b = try ssa.SsaBuilder.init(a, "ord_u32_mask8", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const mask = try b.constU64(0xffff_ffff);
        const x = try b.bitAnd(try b.param(0), mask);
        const y = try b.bitAnd(try b.param(1), mask);
        const diff = try b.sub(try b.cmp(.cmp_ult, y, x), try b.cmp(.cmp_ult, x, y));
        try b.ret(try b.bitAnd(diff, try b.constU64(0xff)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const ord_u64_imm = blk: {
        var b = try ssa.SsaBuilder.init(a, "ord_u64_imm", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const five = try b.constU64(5);
        const diff = try b.sub(try b.cmp(.cmp_ult, five, x), try b.cmp(.cmp_ult, x, five));
        try b.ret(try b.bitAnd(diff, try b.constU64(0xff)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const ord_i64_raw = blk: {
        var b = try ssa.SsaBuilder.init(a, "ord_i64_raw", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        try b.ret(try b.sub(try b.cmp(.cmp_lt, y, x), try b.cmp(.cmp_lt, x, y)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const ord_i64_mask8 = blk: {
        var b = try ssa.SsaBuilder.init(a, "ord_i64_mask8", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const diff = try b.sub(try b.cmp(.cmp_lt, y, x), try b.cmp(.cmp_lt, x, y));
        try b.ret(try b.bitAnd(diff, try b.constU64(0xff)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Flag-consuming conditional increments/decrements:
    //    add(acc, cmp_ult(a, b)), sub(acc, cmp_ult(a, b)), add(acc, cmp_ule(C, x)), sub(acc, cmp_ule(C, x)),
    //    add(acc, cmp_eq(x, 0)), add(acc, cmp_ne(x, 0)), memory-folded Lomuto loop, and non-adjacent swap Lomuto.
    const carry_add_ult = blk: {
        var b = try ssa.SsaBuilder.init(a, "carry_add_ult", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const acc = try b.param(0);
        const x = try b.param(1);
        const y = try b.param(2);
        try b.ret(try b.add(acc, try b.cmp(.cmp_ult, x, y)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const carry_sub_ult = blk: {
        var b = try ssa.SsaBuilder.init(a, "carry_sub_ult", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const acc = try b.param(0);
        const x = try b.param(1);
        const y = try b.param(2);
        try b.ret(try b.sub(acc, try b.cmp(.cmp_ult, x, y)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const carry_add_ule_c = blk: {
        var b = try ssa.SsaBuilder.init(a, "carry_add_ule_c", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const acc = try b.param(0);
        const x = try b.param(1);
        try b.ret(try b.add(acc, try b.cmp(.cmp_ule, try b.constU64(10), x)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const carry_sub_ule_c = blk: {
        var b = try ssa.SsaBuilder.init(a, "carry_sub_ule_c", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const acc = try b.param(0);
        const x = try b.param(1);
        try b.ret(try b.sub(acc, try b.cmp(.cmp_ule, try b.constU64(10), x)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const carry_add_eq0 = blk: {
        var b = try ssa.SsaBuilder.init(a, "carry_add_eq0", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const acc = try b.param(0);
        const x = try b.param(1);
        try b.ret(try b.add(acc, try b.cmp(.cmp_eq, x, try b.constU64(0))));
        break :blk try m.addFunction(a, try b.finish());
    };
    const carry_add_ne0 = blk: {
        var b = try ssa.SsaBuilder.init(a, "carry_add_ne0", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const acc = try b.param(0);
        const x = try b.param(1);
        try b.ret(try b.add(acc, try b.cmp(.cmp_ne, x, try b.constU64(0))));
        break :blk try m.addFunction(a, try b.finish());
    };
    const mem_lomuto = blk: {
        var b = try ssa.SsaBuilder.init(a, "mem_lomuto", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ptr = try b.param(0);
        const piv = try b.param(1);
        const acc = try b.param(2);
        const v = try b.load64(ptr, 8);
        try b.ret(try b.add(acc, try b.cmp(.cmp_ult, v, piv)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const swap_lomuto = blk: {
        var b = try ssa.SsaBuilder.init(a, "swap_lomuto", &.{ .ptr, .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const base = try b.param(0);
        const right = try b.param(1);
        const piv = try b.param(2);
        const count = try b.param(3);
        const elem = try b.load64(right, 0);
        const less = try b.cmp(.cmp_ult, elem, piv);
        const dst_ptr = try b.add(base, try b.shl(count, try b.constU64(3)));
        const old = try b.load64(dst_ptr, 0);
        try b.store64(right, old, 0);
        try b.store64(dst_ptr, elem, 0);
        try b.ret(try b.add(count, less));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);

        // Unsigned 3-way emits 1 cmp + seta + sbb $0 (64-bit `83 /3` raw, 8-bit `80 /3` masked).
        for ([_]struct { id: u32, want_sbb_op: u8 }{
            .{ .id = ord_u64_raw, .want_sbb_op = 0x83 },
            .{ .id = ord_u64_mask8, .want_sbb_op = 0x80 },
            .{ .id = ord_u32_mask8, .want_sbb_op = 0x80 },
            .{ .id = ord_u64_imm, .want_sbb_op = 0x80 },
        }) |case| {
            const bytes = code.functionBytes(case.id);
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var cmps: usize = 0;
            var saw_sbb = false;
            var saw_movzbl = false;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                const op_pos = skipRex(bytes, pos);
                if (bytes[op_pos] == 0x39 or bytes[op_pos] == 0x3b or
                    ((bytes[op_pos] == 0x81 or bytes[op_pos] == 0x83) and ((bytes[op_pos + 1] >> 3) & 7) == 7))
                {
                    cmps += 1;
                }
                if (bytes[op_pos] == case.want_sbb_op and ((bytes[op_pos + 1] >> 3) & 7) == 3) saw_sbb = true;
                if (op_pos + 1 < s.next and bytes[op_pos] == 0x0f and bytes[op_pos + 1] == 0xb6) saw_movzbl = true;
                pos = s.next;
            }
            try t.expectEqual(@as(usize, 1), cmps);
            try t.expect(saw_sbb);
            if (case.want_sbb_op == 0x80) try t.expect(!saw_movzbl);
        }

        // Signed 3-way emits 1 cmp + setl + setg + sub (64-bit `29` raw, 8-bit `28` masked).
        for ([_]struct { id: u32, want_sub_op: u8 }{
            .{ .id = ord_i64_raw, .want_sub_op = 0x29 },
            .{ .id = ord_i64_mask8, .want_sub_op = 0x28 },
        }) |case| {
            const bytes = code.functionBytes(case.id);
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var cmps: usize = 0;
            var setccs: usize = 0;
            var saw_sub = false;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                const op_pos = skipRex(bytes, pos);
                if (bytes[op_pos] == 0x39 or bytes[op_pos] == 0x3b) cmps += 1;
                if (op_pos + 1 < s.next and bytes[op_pos] == 0x0f and (bytes[op_pos + 1] & 0xf0) == 0x90) setccs += 1;
                if (bytes[op_pos] == case.want_sub_op) saw_sub = true;
                pos = s.next;
            }
            try t.expectEqual(@as(usize, 1), cmps);
            try t.expectEqual(@as(usize, 2), setccs);
            try t.expect(saw_sub);
        }

        // Carry-consuming increments/decrements emit `adc`/`sbb` (`83 /2` or `83 /3`) with zero `setcc`.
        for ([_]struct { id: u32, ext: u8 }{
            .{ .id = carry_add_ult, .ext = 2 },
            .{ .id = carry_sub_ult, .ext = 3 },
            .{ .id = carry_add_ule_c, .ext = 3 },
            .{ .id = carry_sub_ule_c, .ext = 2 },
            .{ .id = carry_add_eq0, .ext = 2 },
            .{ .id = carry_add_ne0, .ext = 3 },
            .{ .id = mem_lomuto, .ext = 2 },
            .{ .id = swap_lomuto, .ext = 2 },
        }) |case| {
            const bytes = code.functionBytes(case.id);
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var saw_carry = false;
            var setccs: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                const op_pos = skipRex(bytes, pos);
                if (bytes[op_pos] == 0x83 and ((bytes[op_pos + 1] >> 3) & 7) == case.ext) saw_carry = true;
                if (op_pos + 1 < s.next and bytes[op_pos] == 0x0f and (bytes[op_pos + 1] & 0xf0) == 0x90) setccs += 1;
                pos = s.next;
            }
            try t.expect(saw_carry);
            try t.expectEqual(@as(usize, 0), setccs);
        }

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };

            const vals = [_]u64{
                0,
                1,
                2,
                5,
                9,
                10,
                11,
                0x7fff_ffff,
                0x8000_0000,
                0xffff_ffff,
                0x7fff_ffff_ffff_ffff,
                0x8000_0000_0000_0000,
                math.maxInt(u64) - 1,
                math.maxInt(u64),
            };
            const fnU64Raw = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, ord_u64_raw);
            const fnU64Mask = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, ord_u64_mask8);
            const fnU32Mask = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, ord_u32_mask8);
            const fnU64Imm = try arena.getFn(*const fn (u64) callconv(abi) u64, ord_u64_imm);
            const fnI64Raw = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, ord_i64_raw);
            const fnI64Mask = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, ord_i64_mask8);
            for (vals) |x| {
                const want_imm: u64 = (@as(u64, @intFromBool(5 < x)) -% @as(u64, @intFromBool(x < 5))) & 0xff;
                try t.expectEqual(want_imm, fnU64Imm(x));
                for (vals) |y| {
                    const wu: u64 = @as(u64, @intFromBool(y < x)) -% @as(u64, @intFromBool(x < y));
                    try t.expectEqual(wu, fnU64Raw(x, y));
                    try t.expectEqual(wu & 0xff, fnU64Mask(x, y));
                    const x32: u32 = @truncate(x);
                    const y32: u32 = @truncate(y);
                    const wu32: u64 = (@as(u64, @intFromBool(y32 < x32)) -% @as(u64, @intFromBool(x32 < y32))) & 0xff;
                    try t.expectEqual(wu32, fnU32Mask(x, y));
                    const sx: i64 = @bitCast(x);
                    const sy: i64 = @bitCast(y);
                    const ws: u64 = @as(u64, @intFromBool(sy < sx)) -% @as(u64, @intFromBool(sx < sy));
                    try t.expectEqual(ws, fnI64Raw(x, y));
                    try t.expectEqual(ws & 0xff, fnI64Mask(x, y));
                }
            }

            const fnAddUlt = try arena.getFn(*const fn (u64, u64, u64) callconv(abi) u64, carry_add_ult);
            const fnSubUlt = try arena.getFn(*const fn (u64, u64, u64) callconv(abi) u64, carry_sub_ult);
            const fnAddUleC = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, carry_add_ule_c);
            const fnSubUleC = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, carry_sub_ule_c);
            const fnAddEq0 = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, carry_add_eq0);
            const fnAddNe0 = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, carry_add_ne0);
            const fnMemLomuto = try arena.getFn(*const fn (*const u64, u64, u64) callconv(abi) u64, mem_lomuto);
            const fnSwapLomuto = try arena.getFn(*const fn (*u64, *u64, u64, u64) callconv(abi) u64, swap_lomuto);
            for ([_]u64{ 0, 1, math.maxInt(u64) }) |acc| {
                for ([_]u64{ 0, 1, 9, 10, 11, math.maxInt(u64) }) |x| {
                    try t.expectEqual(acc +% @intFromBool(10 <= x), fnAddUleC(acc, x));
                    try t.expectEqual(acc -% @intFromBool(10 <= x), fnSubUleC(acc, x));
                    try t.expectEqual(acc +% @intFromBool(x == 0), fnAddEq0(acc, x));
                    try t.expectEqual(acc +% @intFromBool(x != 0), fnAddNe0(acc, x));
                    const buf = [2]u64{ 99, x };
                    for ([_]u64{ 0, 10, math.maxInt(u64) }) |y| {
                        try t.expectEqual(acc +% @intFromBool(x < y), fnAddUlt(acc, x, y));
                        try t.expectEqual(acc -% @intFromBool(x < y), fnSubUlt(acc, x, y));
                        try t.expectEqual(acc +% @intFromBool(x < y), fnMemLomuto(&buf[0], y, acc));
                    }
                }
            }
            var arr = [_]u64{ 50, 10, 80, 20 };
            var right_val: u64 = 15;
            try t.expectEqual(@as(u64, 2), fnSwapLomuto(&arr[0], &right_val, 30, 1));
            try t.expectEqual(@as(u64, 15), arr[1]);
            try t.expectEqual(@as(u64, 10), right_val);
            right_val = 45;
            try t.expectEqual(@as(u64, 2), fnSwapLomuto(&arr[0], &right_val, 30, 2));
            try t.expectEqual(@as(u64, 45), arr[2]);
            try t.expectEqual(@as(u64, 80), right_val);
        }
    }
}

test "x86 forwards cold-callee masks to vector_homes and preserves call-site identity in native_store" {
    const t = testing;
    const a = t.allocator;

    // 1. Cold callee on rare branch inside a vector loop: forwarding `callee_clobbers` marks the branch cold so
    //    `vector_homes.splitFor` keeps the vector accumulator in an XMM register on the hot path and reloads after
    //    the cold call; test both hot (n=4) and cold (n=1001) execution paths on SysV and Win64.
    var vm: ssa.Module = .{};
    defer vm.deinit(a);
    const cold_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "cold_err", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(99)));
        var f = try b.finish();
        f.attrs.cold = true;
        break :blk try vm.addFunction(a, f);
    };
    const vec_cold_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "vec_cold", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const cold_blk = try b.createBlock();
        const cont = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const cvec = try b.v128(.vsplat64, try b.constU64(0x0101_0101_0101_0101), ssa.NONE);
        try b.writeVar(0, entry, try b.load128(.u64x2, p, 0));
        try b.writeVar(1, entry, n);
        try b.writeVar(2, entry, zero);
        try b.jump(head);
        b.switchToBlock(head);
        const acc = try b.readVar(0, head);
        const rem = try b.readVar(1, head);
        const tag = try b.readVar(2, head);
        const next_acc = try b.v128(.vadd_u64x2, acc, cvec);
        try b.branch(try b.cmp(.cmp_eq, rem, try b.constU64(1000)), cold_blk, cont);
        b.switchToBlock(cold_blk);
        const cold_val = try b.call(cold_id, .u64, &.{rem});
        try b.writeVar(2, cold_blk, try b.add(tag, cold_val));
        try b.jump(cont);
        b.switchToBlock(cont);
        const next_tag = try b.readVar(2, cont);
        const left = try b.sub(rem, one);
        try b.writeVar(0, cont, next_acc);
        try b.writeVar(1, cont, left);
        try b.writeVar(2, cont, next_tag);
        try b.branch(left, head, exit);
        try b.sealBlock(head);
        try b.sealBlock(cont);
        b.switchToBlock(exit);
        try b.store128(p, next_acc, 0);
        try b.ret(next_tag);
        break :blk try vm.addFunction(a, try b.finish());
    };
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &vm, mode);
        defer code.deinit(a);
        // Verify `cvec` stays in a promoted XMM register across the hot loop (`movdqa xmm0, xmm4+; paddq xmm0, xmm4+`).
        const vbytes = code.functionBytes(vec_cold_id);
        const vdec = check.Decoder{ .code = vbytes };
        var vpos: u32 = 0;
        var saw_promoted_paddq = false;
        while (vpos < vbytes.len) {
            const s1 = vdec.decode(vpos).?;
            if (s1.kind == .move and s1.rd == regalloc_check.FP and s1.a >= regalloc_check.FP + 4 and
                s1.next < vbytes.len)
            {
                const s2 = vdec.decode(s1.next).?;
                if (s2.kind == .op and s2.rd == regalloc_check.FP and s2.a == regalloc_check.FP and
                    s2.b >= regalloc_check.FP + 4 and vbytes[s1.next] == 0x66)
                {
                    const op_at = skipRex(vbytes, s1.next + 1);
                    if (op_at + 1 < s2.next and vbytes[op_at] == 0x0f and vbytes[op_at + 1] == 0xd4) {
                        saw_promoted_paddq = true;
                    }
                }
            }
            vpos = s1.next;
        }
        try t.expect(saw_promoted_paddq);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const runVec = try arena.getFn(*const fn (usize, u64) callconv(abi) u64, vec_cold_id);
            const delta: u64 = 0x0101_0101_0101_0101;
            var hot_buf: [2]u64 align(16) = .{ 10, 20 };
            try t.expectEqual(@as(u64, 0), runVec(@intFromPtr(&hot_buf), 4));
            try t.expectEqual([2]u64{ 10 +% 4 *% delta, 20 +% 4 *% delta }, hot_buf);
            var cold_buf: [2]u64 align(16) = .{ 10, 20 };
            try t.expectEqual(@as(u64, 1099), runVec(@intFromPtr(&cold_buf), 1001));
            try t.expectEqual([2]u64{ 10 +% 1001 *% delta, 20 +% 1001 *% delta }, cold_buf);
        }
    }

    // 2. Native-store call-site rebinding after CFG rewrites (loop rotation + joined branches) and callee renumbering.
    // Disable `.sets` so `joined_branches.lower(..., .collapsed_only)` (not `sets.ranges`) performs the range collapse
    // and exercises its tagged `ref_sites` rerun.
    const saved = native_store;
    const passes = @import("../ir/passes.zig");
    const prev_left_out = passes.left_out;
    defer passes.left_out = prev_left_out;
    passes.left_out.insert(.sets);
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const root = try dir.dir.realPathFileAlloc(t.io, ".", a);
    defer a.free(root);

    const buildCallerMod = struct {
        fn build(alloc: Allocator, swap: bool) !struct { m: ssa.Module, caller: u32 } {
            var m: ssa.Module = .{};
            errdefer m.deinit(alloc);
            const adds = if (swap) [_]u64{ 20, 10, 30 } else [_]u64{ 10, 20, 30 };
            var ids: [3]u32 = undefined;
            for (adds, 0..) |k, idx| {
                var lb = try ssa.SsaBuilder.init(alloc, "leaf", &.{.u64}, .u64);
                defer lb.deinit();
                lb.switchToBlock(try lb.createBlock());
                try lb.ret(try lb.add(try lb.param(0), try lb.constU64(k)));
                ids[idx] = try m.addFunction(alloc, try lb.finish());
            }
            const f_a = if (swap) ids[1] else ids[0];
            const f_b = if (swap) ids[0] else ids[1];
            const f_c = ids[2];

            var b = try ssa.SsaBuilder.init(alloc, "rewritten_caller", &.{ .u64, .u64 }, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const head = try b.createBlock();
            const body = try b.createBlock();
            const after_loop = try b.createBlock();
            const check2 = try b.createBlock();
            const yes = try b.createBlock();
            const no = try b.createBlock();
            b.switchToBlock(entry);
            const n = try b.param(0);
            const x = try b.param(1);
            try b.writeVar(0, entry, try b.constU64(0));
            try b.writeVar(1, entry, try b.constU64(0));
            try b.jump(head);
            // Top-tested loop rotated by opt.lowerLoops.
            b.switchToBlock(head);
            const i = try b.readVar(0, head);
            const acc = try b.readVar(1, head);
            try b.branch(try b.cmp(.cmp_ult, i, n), body, after_loop);
            b.switchToBlock(body);
            try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
            try b.writeVar(1, body, try b.add(acc, i));
            try b.jump(head);
            try b.sealBlock(head);
            // Range check collapsed by opt.joined_branches, followed by multiple distinct callees.
            b.switchToBlock(after_loop);
            try b.branch(try b.cmp(.cmp_ule, try b.constU64(1), x), check2, no);
            b.switchToBlock(check2);
            try b.branch(try b.cmp(.cmp_ule, x, try b.constU64(10)), yes, no);
            b.switchToBlock(yes);
            const r1 = try b.call(f_a, .u64, &.{acc});
            const r2 = try b.call(f_b, .u64, &.{r1});
            try b.ret(try b.add(r2, try b.call(f_c, .u64, &.{x})));
            b.switchToBlock(no);
            const r3 = try b.call(f_b, .u64, &.{acc});
            try b.ret(try b.call(f_a, .u64, &.{r3}));
            const caller = try m.addFunction(alloc, try b.finish());
            return .{ .m = m, .caller = caller };
        }
    }.build;

    var store_arena = heap.ArenaAllocator.init(a);
    defer store_arena.deinit();
    const sa = store_arena.allocator();

    var first = try buildCallerMod(a, false);
    defer first.m.deinit(a);
    {
        var store = try saved.Store.open(
            sa,
            t.io,
            root,
            .{ .name = "x86-call-site-rebind" },
            .x86_64_linux,
            .{},
            &first.m,
        );
        _ = try compileStored(sa, &first.m, .native, .{}, &store);
        try t.expectEqual(@as(usize, 0), store.pack.hits);
    }

    var second = try buildCallerMod(a, true);
    defer second.m.deinit(a);
    var store2 = try saved.Store.open(
        sa,
        t.io,
        root,
        .{ .name = "x86-call-site-rebind" },
        .x86_64_linux,
        .{},
        &second.m,
    );
    const fresh = try compileModule(sa, &second.m, .native);
    const cached2 = try compileStored(sa, &second.m, .native, .{}, &store2);
    // All 4 functions (3 leaves + rewritten caller with renumbered callees) must hit and rebind cleanly.
    try t.expectEqual(@as(usize, 4), store2.pack.hits);
    try t.expectEqualSlices(u8, fresh.bytes.items, cached2.bytes.items);
    const caller_f = &second.m.functions.items[second.caller];
    const row = store2.pack.rows.get(store2.pack.keys[second.caller].?).?;
    var reader: @import("../fast/squeeze.zig").Reader = .{ .by = {}, .bytes = row.bytes };
    const restored = try image.FunctionCode.Saved.decodeRow(&reader, sa);
    try t.expect(restored.rebind(caller_f));
    const seen_sites = try sa.alloc(u32, caller_f.insts.len);
    @memset(seen_sites, 0);
    var call_refs: usize = 0;
    for (restored.refs) |ref| {
        if (ref != .call) continue;
        call_refs += 1;
        try t.expect(ref.call.site < caller_f.insts.len);
        try t.expectEqual(ssa.Op.call, caller_f.insts.items(.op)[ref.call.site]);
        try t.expectEqual(caller_f.insts.items(.aux)[ref.call.site], ref.call.callee);
        seen_sites[ref.call.site] += 1;
    }
    try t.expectEqual(@as(usize, 5), call_refs);
    for (caller_f.insts.items(.op), seen_sites) |op, count| {
        try t.expectEqual(@as(u32, if (op == .call) 1 else 0), count);
    }
    if (comptime @import("builtin").cpu.arch == .x86_64) {
        var arena = try @import("jit.zig").JitArena.load(a, &cached2);
        defer arena.deinit();
        const run = try arena.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, second.caller);
        // n=4 -> acc=0+1+2+3=6; yes path (1<=x<=10, x=3): f_b(f_a(6)) + f_c(3) = (6+10+20) + (3+30) = 69.
        try t.expectEqual(@as(u64, 69), run(4, 3));
        // no paths (x=0 and x=12): f_a(f_b(6)) = 6+20+10 = 36.
        try t.expectEqual(@as(u64, 36), run(4, 0));
        try t.expectEqual(@as(u64, 36), run(4, 12));
    }
}

test "x86 joined_branches collapses range checks without materializing unrelated comparisons" {
    const t = testing;
    const a = t.allocator;
    const passes = @import("../ir/passes.zig");
    const prev_left_out = passes.left_out;
    defer passes.left_out = prev_left_out;
    // Disable `.sets` so `joined_branches.lower(..., .collapsed_only)` is what collapses `range_check`.
    passes.left_out.insert(.sets);
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const range_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "range_check", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const check_hi = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(try b.cmp(.cmp_ule, try b.constU64(48), x), check_hi, no);
        b.switchToBlock(check_hi);
        try b.branch(try b.cmp(.cmp_ule, x, try b.constU64(57)), yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.constU64(1));
        b.switchToBlock(no);
        try b.ret(try b.constU64(0));
        break :blk try m.addFunction(a, try b.finish());
    };

    const short_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "short_circuit", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const check_len = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        b.switchToBlock(entry);
        const byte = try b.param(0);
        const idx = try b.param(1);
        const len = try b.param(2);
        try b.branch(try b.cmp(.cmp_eq, byte, try b.constU64(92)), check_len, no);
        b.switchToBlock(check_len);
        try b.branch(try b.cmp(.cmp_ult, idx, len), yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.constU64(1));
        b.switchToBlock(no);
        try b.ret(try b.constU64(0));
        break :blk try m.addFunction(a, try b.finish());
    };

    const countStats = struct {
        fn run(bytes: []const u8) !struct { conds: usize, setccs: usize } {
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var conds: usize = 0;
            var setccs: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos) orelse return error.Undecodable;
                if (s.kind == .cond) conds += 1;
                if (s.kind == .op and
                    s.flags_in and
                    !s.flags_out and
                    s.b == regalloc_check.NO and
                    s.rd != regalloc_check.NO)
                {
                    setccs += 1;
                }
                pos = s.next;
            }
            return .{ .conds = conds, .setccs = setccs };
        }
    }.run;

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);

        const range_stats = try countStats(code.functionBytes(range_id));
        try t.expectEqual(@as(usize, 1), range_stats.conds);
        try t.expectEqual(@as(usize, 0), range_stats.setccs);

        const short_stats = try countStats(code.functionBytes(short_id));
        try t.expectEqual(@as(usize, 2), short_stats.conds);
        try t.expectEqual(@as(usize, 0), short_stats.setccs);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const runRange = try arena.getFn(*const fn (u64) callconv(abi) u64, range_id);
            for ([_]u64{ 0, 47, 48, 49, 56, 57, 58, math.maxInt(u64) }) |x| {
                try t.expectEqual(@as(u64, @intFromBool(x >= 48 and x <= 57)), runRange(x));
            }
            const runShort = try arena.getFn(*const fn (u64, u64, u64) callconv(abi) u64, short_id);
            try t.expectEqual(@as(u64, 1), runShort(92, 3, 5));
            try t.expectEqual(@as(u64, 0), runShort(92, 5, 5));
            try t.expectEqual(@as(u64, 0), runShort(91, 3, 5));
            try t.expectEqual(@as(u64, 0), runShort(91, 5, 5));
        }
    }
}

fn countFpRegMoves(bytes: []const u8) !usize {
    const dec = check.Decoder{ .code = bytes };
    var pos: u32 = 0;
    var count: usize = 0;
    while (pos < bytes.len) {
        const s = dec.decode(pos) orelse return error.Undecodable;
        if (s.kind == .move and s.rd >= regalloc_check.FP and s.a >= regalloc_check.FP) count += 1;
        pos = s.next;
    }
    return count;
}

fn countLegacySse(bytes: []const u8) !usize {
    const dec = check.Decoder{ .code = bytes };
    var pos: u32 = 0;
    var count: usize = 0;
    while (pos < bytes.len) {
        const s = dec.decode(pos) orelse return error.Undecodable;
        const touches_fp = (s.rd >= regalloc_check.FP and s.rd < 64) or
            (s.a >= regalloc_check.FP and s.a < 64) or
            (s.b >= regalloc_check.FP and s.b < 64) or
            (s.c >= regalloc_check.FP and s.c < 64);
        if (touches_fp and bytes[pos] != 0xc4 and bytes[pos] != 0xc5) count += 1;
        pos = s.next;
    }
    return count;
}

test "x86 VEX-128 scalar FP eliminates movaps copies, avoids legacy SSE mixing, and folds memory operands" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Non-destructive scalar f64 chain where operands stay live (tests 3-op vaddsd/vmulsd/vsubsd/vdivsd/vxorpd
    //    and right == target aliasing with zero internal movaps copies under AVX).
    const chain_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "fp_chain", &.{ .f64, .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const z = try b.param(2);
        const s1 = try b.fadd(x, y);
        const s2 = try b.fsub(y, z);
        const s3 = try b.fmul(x, z);
        const s4 = try b.fsub(z, x);
        const s5 = try b.fdiv(s1, s2);
        const s6 = try b.fneg(s3);
        const s7 = try b.fadd(s5, s6);
        try b.ret(try b.fadd(s7, try b.fsub(y, s4)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Mixed AVX 128-bit vector ops + every scalar FP op (f64/f32 arithmetic, sqrt, neg, fcmp, resize,
    //    signed/unsigned int<->float conversions, SIB float load/store): zero legacy SSE instructions when avx=true.
    const mixed_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "mixed_vex", &.{ .ptr, .u64, .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const idx = try b.param(1);
        const x = try b.param(2);
        const y = try b.param(3);
        const v0 = try b.load128(.f64x2, p, 0);
        const v1 = try b.load128(.f64x2, p, 16);
        try b.store128(p, try b.v128(.vadd_f64x2, v0, v1), 0);
        const off = try b.shl(idx, try b.constU64(3));
        const loaded = try b.reinterpret(try b.load64(try b.add(p, off), 0), .f64);
        const prod = try b.fmul(x, loaded);
        const rt = try b.fsqrt(try b.fadd(try b.fneg(y), prod));
        const narrow = try b.convertFloat(rt, .f32, false);
        const widened = try b.convertFloat(narrow, .f64, false);
        const si = try b.convertFloat(widened, .u64, true);
        const ui = try b.convertFloat(widened, .u64, false);
        const back_s = try b.convertFloat(si, .f64, true);
        const back_u = try b.convertFloat(ui, .f64, false);
        const lt = try b.cmp(.fcmp_lt, back_s, back_u);
        const bonus = try b.convertFloat(lt, .f64, true);
        const out = try b.fadd(try b.fadd(back_s, back_u), bonus);
        try b.store64(try b.add(p, off), try b.reinterpret(out, .u64), 0);
        try b.ret(out);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Memory-operand folding for scalar FP (plain + SIB-indexed + stack_alloc, f64 & f32,
    //    commutative + non-commutative fsub/fdiv + negative x*x guard) and 64-bit integer ALU
    //    (add/sub/and/or/xor including dst == base aliasing and stack_alloc).
    const fp_fold_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "fp_fold", &.{ .ptr, .ptr, .u64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const idx = try b.param(2);
        const acc0 = try b.param(3);
        const slot = try b.stackAlloc(8, 8);
        try b.store64(slot, try b.reinterpret(acc0, .u64), 0);
        const a0 = try b.reinterpret(try b.load64(pa, 0), .f64);
        // Folded plain load into fadd, SIB load into fmul, SIB load into non-commutative fsub, stack_alloc load into
        // fdiv.
        const t1 = try b.fadd(a0, try b.reinterpret(try b.load64(pb, 0), .f64));
        const off = try b.shl(idx, try b.constU64(3));
        const t2 = try b.fmul(t1, try b.reinterpret(try b.load64(try b.add(pa, off), 0), .f64));
        const t3 = try b.fsub(t2, try b.reinterpret(try b.load64(try b.add(pb, off), 0), .f64));
        const t4 = try b.fdiv(t3, try b.reinterpret(try b.load64(slot, 0), .f64));
        // Non-foldable self-product (x * x) must load into a register first.
        const self_v = try b.reinterpret(try b.load64(pa, 8), .f64);
        try b.ret(try b.fadd(t4, try b.fmul(self_v, self_v)));
        break :blk try m.addFunction(a, try b.finish());
    };

    const fp32_fold_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "fp32_fold", &.{ .ptr, .ptr, .u64, .f32 }, .f32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const idx = try b.param(2);
        const scale0 = try b.param(3);
        const a0 = try b.reinterpret(try b.load32(pa, 0), .f32);
        const off = try b.shl(idx, try b.constU64(2));
        const t1 = try b.fadd(a0, try b.reinterpret(try b.load32(pb, 0), .f32));
        const t2 = try b.fmul(t1, try b.reinterpret(try b.load32(try b.add(pa, off), 0), .f32));
        const t3 = try b.fsub(t2, try b.reinterpret(try b.load32(try b.add(pb, off), 0), .f32));
        try b.ret(try b.fdiv(t3, scale0));
        break :blk try m.addFunction(a, try b.finish());
    };

    const alu_fold_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "alu_fold", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const idx = try b.param(1);
        const init_v = try b.param(2);
        const slot = try b.stackAlloc(8, 8);
        try b.store64(slot, init_v, 0);
        const off = try b.shl(idx, try b.constU64(3));
        const v1 = try b.add(init_v, try b.load64(p, 0));
        const v2 = try b.sub(v1, try b.load64(try b.add(p, off), 0));
        const v3 = try b.bitXor(try b.load64(p, 8), v2);
        const v4 = try b.bitOr(v3, try b.load64(p, 16));
        const v5 = try b.bitAnd(v4, try b.load64(slot, 0));
        // Non-commutative sub(mem, reg) must NOT fold; still must compute correctly.
        const v6 = try b.sub(try b.load64(p, 24), v5);
        try b.ret(v6);
        break :blk try m.addFunction(a, try b.finish());
    };

    const avx_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true, .ssse3 = true, .sse4_1 = true };
    const host = CpuFeatures.native();
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var base_code = try compileModuleFor(a, &m, mode, .{});
        defer base_code.deinit(a);
        var avx_code = try compileModuleFor(a, &m, mode, avx_cpu);
        defer avx_code.deinit(a);

        // Under AVX, the non-destructive FP chain eliminates all internal movaps copies
        // (leaving only the parameter/return boundary moves) and emits zero legacy SSE ops.
        try t.expect(try countFpRegMoves(avx_code.functionBytes(chain_id)) <
            try countFpRegMoves(base_code.functionBytes(chain_id)));
        for ([_]u32{ chain_id, mixed_id, fp_fold_id, fp32_fold_id }) |fid| {
            try t.expectEqual(@as(usize, 0), try countLegacySse(avx_code.functionBytes(fid)));
        }

        // Verify folded FP memory-operand instructions (f64 width=8 and f32 width=4, load with s.c >= FP)
        // and folded ALU memory ops (load with s.c < FP).
        for ([_]*const CompiledModule{ &base_code, &avx_code }) |cm| {
            var fp_mem_ops: usize = 0;
            const fp_bytes = cm.functionBytes(fp_fold_id);
            const fp_dec = check.Decoder{ .code = fp_bytes };
            var pos: u32 = 0;
            while (pos < fp_bytes.len) {
                const s = fp_dec.decode(pos).?;
                if (s.kind == .load and s.width == 8 and s.rd >= regalloc_check.FP and
                    s.c >= regalloc_check.FP and s.c < 64)
                {
                    fp_mem_ops += 1;
                }
                pos = s.next;
            }
            try t.expect(fp_mem_ops >= 4);

            var fp32_mem_ops: usize = 0;
            const fp32_bytes = cm.functionBytes(fp32_fold_id);
            const fp32_dec = check.Decoder{ .code = fp32_bytes };
            pos = 0;
            while (pos < fp32_bytes.len) {
                const s = fp32_dec.decode(pos).?;
                if (s.kind == .load and s.width == 4 and s.rd >= regalloc_check.FP and
                    s.c >= regalloc_check.FP and s.c < 64)
                {
                    fp32_mem_ops += 1;
                }
                pos = s.next;
            }
            try t.expect(fp32_mem_ops >= 3);

            var alu_mem_ops: usize = 0;
            const alu_bytes = cm.functionBytes(alu_fold_id);
            const alu_dec = check.Decoder{ .code = alu_bytes };
            pos = 0;
            while (pos < alu_bytes.len) {
                const s = alu_dec.decode(pos).?;
                if (s.kind == .load and s.rd < regalloc_check.FP and s.c < regalloc_check.FP and s.flags_out) {
                    alu_mem_ops += 1;
                }
                pos = s.next;
            }
            try t.expect(alu_mem_ops >= 5);
        }

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            for ([_]CpuFeatures{ .{}, host }) |cpu| {
                var live_code = try compileModuleFor(a, &m, mode, cpu);
                defer live_code.deinit(a);
                var arena = try @import("jit.zig").JitArena.load(a, &live_code);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };

                const runChain = try arena.getFn(*const fn (f64, f64, f64) callconv(abi) f64, chain_id);
                const x: f64 = 5.5;
                const y: f64 = 3.0;
                const z: f64 = 1.0;
                const exp_chain = ((x + y) / (y - z) + -(x * z)) + (y - (z - x));
                try t.expectEqual(exp_chain, runChain(x, y, z));

                const runMixed = try arena.getFn(*const fn ([*]f64, u64, f64, f64) callconv(abi) f64, mixed_id);
                var vec_buf: [4]f64 align(16) = .{ 2.0, 5.0, 3.0, 7.0 };
                // v0 + v1 => .{ 5.0, 12.0 }; vec_buf[1] = 12.0; prod = 2.0 * 12.0 = 24.0;
                // rt = sqrt(-(-1.0) + 24.0) = 5.0; back_s = 5.0, back_u = 5.0, lt = 0 => out = 10.0.
                try t.expectEqual(@as(f64, 10.0), runMixed(&vec_buf, 1, 2.0, -1.0));
                try t.expectEqual(@as(f64, 5.0), vec_buf[0]);
                try t.expectEqual(@as(f64, 10.0), vec_buf[1]);

                const runFpFold = try arena.getFn(
                    *const fn ([*]const f64, [*]const f64, u64, f64) callconv(abi) f64,
                    fp_fold_id,
                );
                const fa_arr = [_]f64{ 3.0, 2.5, 4.0 };
                const fb_arr = [_]f64{ 5.0, 1.0, 6.0 };
                const exp_fp = ((fa_arr[0] + fb_arr[0]) * fa_arr[2] - fb_arr[2]) / 2.0 + fa_arr[1] * fa_arr[1];
                try t.expectEqual(exp_fp, runFpFold(&fa_arr, &fb_arr, 2, 2.0));

                const runFp32Fold = try arena.getFn(
                    *const fn ([*]const f32, [*]const f32, u64, f32) callconv(abi) f32,
                    fp32_fold_id,
                );
                const fa32 = [_]f32{ 3.0, 2.5, 4.0 };
                const fb32 = [_]f32{ 5.0, 1.0, 6.0 };
                const exp_fp32 = ((fa32[0] + fb32[0]) * fa32[2] - fb32[2]) / 2.0;
                try t.expectEqual(exp_fp32, runFp32Fold(&fa32, &fb32, 2, 2.0));

                const runAluFold = try arena.getFn(*const fn ([*]const u64, u64, u64) callconv(abi) u64, alu_fold_id);
                const words = [_]u64{ 0x100, 0x55, 0x0f0f, 0x9999, 0x33 };
                const init_v: u64 = 0xffff_00ff;
                const w1 = init_v +% words[0];
                const w2 = w1 -% words[4];
                const w3 = words[1] ^ w2;
                const w4 = w3 | words[2];
                const w5 = w4 & init_v;
                const w6 = words[3] -% w5;
                try t.expectEqual(w6, runAluFold(&words, 4, init_v));
            }
        }
    }

    // Negative verifier tests:
    // (a) swapping register and memory operands on folded commutative (`add`, `fadd`) and non-commutative
    //     (`sub`, plain `fsub64`, plain `fdiv32`, indexed `fsub64`) ops across baseline SSE and VEX must fail
    //     `regalloc_check` with `.operands_swapped`.
    // (b) rewriting a spill-slot reload into `sub r, [rsp + disp]` must fail `regalloc_check` with `.unsupported`.
    if (check.on) {
        const SwapMemArith = struct {
            const Isa = struct {
                isa: check.Decoder,

                pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                    var s = self.isa.decode(pos) orelse return null;
                    if (s.kind == .load and s.mem_arith != .none) mem.swap(u8, &s.base, &s.c);
                    return s;
                }
            };
            witness: check.Witness = .{ .see = see },
            refused: u32 = 0,
            passed: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                var fault: regalloc_check.Fault = .{};
                if (regalloc_check.For(Isa).run(arena.allocator(), in, .{ .isa = isa }, &fault)) |_| {
                    self.passed += 1;
                } else |_| if (fault.kind == .operands_swapped) {
                    self.refused += 1;
                }
            }
        };

        var neg_m: ssa.Module = .{};
        defer neg_m.deinit(a);
        // 1. Commutative `add(v, load64(p, 0))` (swapping `p` and `v` must fail address check!)
        {
            var nb = try ssa.SsaBuilder.init(a, "add_mem", &.{ .ptr, .u64 }, .u64);
            defer nb.deinit();
            nb.switchToBlock(try nb.createBlock());
            try nb.ret(try nb.add(try nb.param(1), try nb.load64(try nb.param(0), 0)));
            _ = try neg_m.addFunction(a, try nb.finish());
        }
        // 2. Non-commutative plain `sub(v, load64(p, 0))`
        {
            var nb = try ssa.SsaBuilder.init(a, "sub_mem", &.{ .ptr, .u64 }, .u64);
            defer nb.deinit();
            nb.switchToBlock(try nb.createBlock());
            try nb.ret(try nb.sub(try nb.param(1), try nb.load64(try nb.param(0), 0)));
            _ = try neg_m.addFunction(a, try nb.finish());
        }
        // 3. Commutative plain `fadd(v, load64(p, 0))`
        {
            var nb = try ssa.SsaBuilder.init(a, "fadd64_mem", &.{ .ptr, .f64 }, .f64);
            defer nb.deinit();
            nb.switchToBlock(try nb.createBlock());
            try nb.ret(try nb.fadd(try nb.param(1), try nb.reinterpret(try nb.load64(try nb.param(0), 0), .f64)));
            _ = try neg_m.addFunction(a, try nb.finish());
        }
        // 4. Non-commutative plain `fsub(v, load64(p, 0))` (isolates mem_arith check without scaled index)
        {
            var nb = try ssa.SsaBuilder.init(a, "fsub64_mem", &.{ .ptr, .f64 }, .f64);
            defer nb.deinit();
            nb.switchToBlock(try nb.createBlock());
            try nb.ret(try nb.fsub(try nb.param(1), try nb.reinterpret(try nb.load64(try nb.param(0), 0), .f64)));
            _ = try neg_m.addFunction(a, try nb.finish());
        }
        // 5. Non-commutative plain `fdiv(v, load32(p, 0))` (f32, isolates mem_arith check without scaled index)
        {
            var nb = try ssa.SsaBuilder.init(a, "fdiv32_mem", &.{ .ptr, .f32 }, .f32);
            defer nb.deinit();
            nb.switchToBlock(try nb.createBlock());
            try nb.ret(try nb.fdiv(try nb.param(1), try nb.reinterpret(try nb.load32(try nb.param(0), 0), .f32)));
            _ = try neg_m.addFunction(a, try nb.finish());
        }
        // 6. Non-commutative indexed `fsub(v, load64(p + i*8))`
        {
            var nb = try ssa.SsaBuilder.init(a, "fsub64_idx", &.{ .ptr, .u64, .f64 }, .f64);
            defer nb.deinit();
            nb.switchToBlock(try nb.createBlock());
            const p = try nb.param(0);
            const i = try nb.param(1);
            const v = try nb.param(2);
            const off = try nb.shl(i, try nb.constU64(3));
            try nb.ret(try nb.fsub(v, try nb.reinterpret(try nb.load64(try nb.add(p, off), 0), .f64)));
            _ = try neg_m.addFunction(a, try nb.finish());
        }
        for ([_]CpuFeatures{ .{}, avx_cpu }) |cpu| {
            var w = SwapMemArith{};
            check.witness = &w.witness;
            defer check.witness = null;
            var out = try compileModuleFor(a, &neg_m, .native, cpu);
            out.deinit(a);
            try t.expectEqual([2]u32{ 6, 0 }, .{ w.refused, w.passed });
        }

        // Overlapping-dependency commutative case: `add(i, load64(p + i*8))` where substituting `p`
        // for the arithmetic register operand `c` preserves both `where` and `where | old`, yet must
        // fail `regalloc_check` with `.operands_swapped`.
        var overlap_m: ssa.Module = .{};
        defer overlap_m.deinit(a);
        {
            var ob = try ssa.SsaBuilder.init(a, "add_overlap", &.{ .ptr, .u64, .ptr }, .u64);
            defer ob.deinit();
            ob.switchToBlock(try ob.createBlock());
            const p = try ob.param(0);
            const i = try ob.param(1);
            const cb = try ob.param(2);
            const off = try ob.shl(i, try ob.constU64(3));
            const loaded = try ob.load64(try ob.add(p, off), 0);
            // `sum` crosses an indirect call (callee-saved home) while `loaded` does not (caller-saved),
            // keeping `loc[loaded] != loc[sum]` so `tryFoldMemAlu` folds the indexed load into `add`.
            const sum = try ob.add(i, loaded);
            const r = try ob.callIndirect(cb, .u64, &.{});
            try ob.ret(try ob.add(sum, r));
            _ = try overlap_m.addFunction(a, try ob.finish());
        }
        const CorruptOverlapReg = struct {
            const Isa = struct {
                isa: check.Decoder,
                mutated: *u32,

                pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                    var s = self.isa.decode(pos) orelse return null;
                    if (s.kind == .load and s.mem_arith == .any and
                        s.index != regalloc_check.NO and s.c != s.base)
                    {
                        s.c = s.base;
                        self.mutated.* += 1;
                    }
                    return s;
                }
            };
            witness: check.Witness = .{ .see = see },
            mutated: u32 = 0,
            refused: u32 = 0,
            passed: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                var fault: regalloc_check.Fault = .{};
                if (regalloc_check.For(Isa).run(
                    arena.allocator(),
                    in,
                    .{ .isa = isa, .mutated = &self.mutated },
                    &fault,
                )) |_| {
                    self.passed += 1;
                } else |_| if (fault.kind == .operands_swapped) {
                    self.refused += 1;
                }
            }
        };
        var ow = CorruptOverlapReg{};
        check.witness = &ow.witness;
        defer check.witness = null;
        var overlap_out = try compileModule(a, &overlap_m, .native);
        overlap_out.deinit(a);
        try t.expect(ow.mutated > 0);
        try t.expectEqual([2]u32{ 1, 0 }, .{ ow.refused, ow.passed });

        // Spill-slot arithmetic rejection: turning a spill reload `mov r, [rsp+disp]` on a non-folded op
        // (`mul`) into `sub r, [rsp+disp]` must be refused by `regalloc_check`.
        var spill_m: ssa.Module = .{};
        defer spill_m.deinit(a);
        {
            var sb = try ssa.SsaBuilder.init(a, "spill_mul", &.{ .u64, .u64 }, .u64);
            defer sb.deinit();
            sb.switchToBlock(try sb.createBlock());
            try sb.ret(try sb.mul(try sb.param(0), try sb.param(1)));
            _ = try spill_m.addFunction(a, try sb.finish());
        }
        const CorruptSpillLoad = struct {
            const Isa = struct {
                isa: check.Decoder,

                pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                    var s = self.isa.decode(pos) orelse return null;
                    // On the second spill reload (`mov r10, [rsp+disp]` while `rax` already holds param 0),
                    // mutate it into `sub rax, [rsp+disp]` so `c.read(s.c)` succeeds and reaches the slot check.
                    if (s.kind == .load and s.base == regalloc_check.SP and s.index == regalloc_check.NO and
                        s.rd == 10)
                    {
                        s.rd = 0;
                        s.c = 0;
                        s.mem_arith = .ordered;
                        s.flags_out = true;
                    }
                    return s;
                }
            };
            witness: check.Witness = .{ .see = see },
            refused: u32 = 0,
            passed: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                var fault: regalloc_check.Fault = .{};
                if (regalloc_check.For(Isa).run(arena.allocator(), in, .{ .isa = isa }, &fault)) |_| {
                    self.passed += 1;
                } else |_| if (fault.kind == .unsupported) {
                    self.refused += 1;
                }
            }
        };
        {
            const prev_withheld = regalloc.withheld;
            regalloc.withheld = ~@as(u32, 0);
            defer regalloc.withheld = prev_withheld;
            var sw = CorruptSpillLoad{};
            check.witness = &sw.witness;
            defer check.witness = null;
            var spill_out = try compileModule(a, &spill_m, .native);
            spill_out.deinit(a);
            try t.expectEqual([2]u32{ 1, 0 }, .{ sw.refused, sw.passed });
        }

        // Constant-operand substitution in a forwarded memory-FP group: `fmul(fadd(2.0, load64(p)), 3.0)`
        // under Win64 where `fmul` crosses an indirect call (callee-saved XMM home) while `fadd` does not
        // (caller-saved XMM home), so `fadd` forwards into `fmul` inside one group containing both constant
        // leaves. Replacing `2.0` with `3.0` must fail `regalloc_check` with `.operands_swapped`.
        var const_sub_m: ssa.Module = .{};
        defer const_sub_m.deinit(a);
        const c1_bits: u64 = @bitCast(@as(f64, 2.0));
        const c2_bits: u64 = @bitCast(@as(f64, 3.0));
        {
            var cb = try ssa.SsaBuilder.init(a, "const_sub_fold", &.{ .ptr, .ptr }, .f64);
            defer cb.deinit();
            cb.switchToBlock(try cb.createBlock());
            const p = try cb.param(0);
            const fn_cb = try cb.param(1);
            const c1 = try cb.constTyped(.f64, c1_bits);
            const c2 = try cb.constTyped(.f64, c2_bits);
            const rf = try cb.reinterpret(try cb.load64(p, 0), .f64);
            const sum = try cb.fadd(c1, rf);
            const prod = try cb.fmul(sum, c2);
            const extra = try cb.callIndirect(fn_cb, .f64, &.{});
            try cb.ret(try cb.fadd(prod, extra));
            _ = try const_sub_m.addFunction(a, try cb.finish());
        }
        const CorruptConstReg = struct {
            const Isa = struct {
                isa: check.Decoder,
                mutated: *u32,
                saw_mem_arith: *u32,

                pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                    var s = self.isa.decode(pos) orelse return null;
                    if (s.kind == .imm and s.imm == c1_bits) {
                        s.imm = c2_bits;
                        self.mutated.* += 1;
                    } else if (s.kind == .load and s.mem_arith == .any) {
                        self.saw_mem_arith.* += 1;
                    }
                    return s;
                }
            };
            witness: check.Witness = .{ .see = see },
            mutated: u32 = 0,
            saw_mem_arith: u32 = 0,
            forwarded_group: bool = false,
            refused: u32 = 0,
            passed: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                // Confirm `load64 + reinterpret + fadd + fmul` share a single forwarded group (4 SSA insts).
                for (in.marks, 0..) |mk, idx| {
                    if (in.f.insts.items(.op)[mk.inst] == .load64) {
                        const next_inst = if (idx + 1 < in.marks.len)
                            in.marks[idx + 1].inst
                        else
                            in.f.blocks.items[0].inst_end;
                        if (next_inst - mk.inst >= 4) self.forwarded_group = true;
                    }
                }
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                var fault: regalloc_check.Fault = .{};
                if (regalloc_check.For(Isa).run(
                    arena.allocator(),
                    in,
                    .{ .isa = isa, .mutated = &self.mutated, .saw_mem_arith = &self.saw_mem_arith },
                    &fault,
                )) |_| {
                    self.passed += 1;
                } else |_| if (fault.kind == .operands_swapped) {
                    self.refused += 1;
                }
            }
        };
        for ([_]CpuFeatures{ .{}, avx_cpu }) |cpu| {
            var cw = CorruptConstReg{};
            check.witness = &cw.witness;
            defer check.witness = null;
            var const_out = try compileModuleFor(a, &const_sub_m, .native_windows, cpu);
            const_out.deinit(a);
            try t.expect(cw.forwarded_group);
            try t.expect(cw.mutated > 0);
            try t.expect(cw.saw_mem_arith > 0);
            try t.expectEqual([2]u32{ 1, 0 }, .{ cw.refused, cw.passed });
        }
    }
}

test "x86 integer load folding preserves folded LEA constant displacement on add" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const id = blk: {
        var b = try ssa.SsaBuilder.init(a, "lea_plus_load", &.{ .u64, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const p = try b.param(1);
        const x_plus_12 = try b.add(x, try b.constU64(12));
        const loaded = try b.load64(p, 0);
        try b.ret(try b.add(x_plus_12, loaded));
        break :blk try m.addFunction(a, try b.finish());
    };
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const run = try arena.getFn(*const fn (u64, [*]const u64) callconv(abi) u64, id);
            const val: u64 = 100;
            try t.expectEqual(@as(u64, 152), run(40, @ptrCast(&val)));
        }
    }
}

test "x86 2-byte VEX compaction emits 0xC5 for compactable ops and 0xC4 only when required" {
    const t = testing;
    const a = t.allocator;
    const host = CpuFeatures.native();
    const avx2_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .fma = true, .ssse3 = true, .sse4_1 = true };

    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Scalar FP loop (Horner polynomial) + high-pressure FP values + 64-bit int<->float conversions:
    //    exercises 2-byte C5 for scalar FP/loads, 3-byte C4 for W=1 (vmovq/vcvtsi2sd) and high rm (xmm8..15).
    const horner_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "horner_vex2", &.{ .f64, .f64, .f64, .f64, .f64, .u64 }, .f64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x0 = try b.param(0);
        const c3 = try b.param(1);
        const c2 = try b.param(2);
        const c1 = try b.param(3);
        const c0 = try b.param(4);
        const n = try b.param(5);
        const q = try b.constTyped(.f64, @bitCast(@as(f64, 0.25)));
        try b.declareVar(0, .u64);
        try b.declareVar(1, .f64);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, x0);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const x = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
        b.switchToBlock(body);
        const t1 = try b.fadd(try b.fmul(x, c3), c2);
        const t2 = try b.fadd(try b.fmul(t1, x), c1);
        const t3 = try b.fadd(try b.fmul(t2, x), c0);
        try b.writeVar(1, body, try b.fmul(t3, q));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.ret(x);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. High-register FP & GPR pressure + SIB indexed loads + 256-bit YMM vector pairing + W=1 / map 2 ops:
    //    forces both 0xC5 (low rm/base/index, including high dst/vvvv and L=1 YMM) and 0xC4 (high rm/base/index,
    //    W=1 conversions/vmovq, map 2 vpmulld).
    const pressure_id = blk: {
        var b = try ssa.SsaBuilder.init(
            a,
            "vex2_pressure",
            &.{ .ptr, .ptr, .u64, .u64, .f64, .f64, .f64, .f64, .f64, .f64 },
            .f64,
        );
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const idx1 = try b.param(2);
        const idx2 = try b.param(3);
        const f0 = try b.param(4);
        const f1 = try b.param(5);
        const f2 = try b.param(6);
        const f3 = try b.param(7);
        const f4 = try b.param(8);
        const f5 = try b.param(9);
        // Paired 256-bit YMM loads, vpaddd (C5 L=1), vpmulld (C4 map=2 L=1), and stores.
        const a_lo = try b.load128(.u32x4, pa, 0);
        const a_hi = try b.load128(.u32x4, pa, 16);
        const b_lo = try b.load128(.u32x4, pb, 0);
        const b_hi = try b.load128(.u32x4, pb, 16);
        const sum_lo = try b.v128(.vadd_u32x4, a_lo, b_lo);
        const sum_hi = try b.v128(.vadd_u32x4, a_hi, b_hi);
        const mul_lo = try b.v128(.vmul_u32x4, sum_lo, b_lo);
        const mul_hi = try b.v128(.vmul_u32x4, sum_hi, b_hi);
        const out_lo = try b.v128(.vadd_u32x4, mul_lo, sum_lo);
        const out_hi = try b.v128(.vadd_u32x4, mul_hi, sum_hi);
        try b.store128(pa, out_lo, 0);
        try b.store128(pa, out_hi, 16);
        // SIB scalar FP loads using high GPR args (r8/r9 on SysV/Win64) + 10 live scalar floats across ops.
        const off1 = try b.shl(idx1, try b.constU64(3));
        const off2 = try b.shl(idx2, try b.constU64(3));
        const m1 = try b.reinterpret(try b.load64(try b.add(pa, off1), 0), .f64);
        const m2 = try b.reinterpret(try b.load64(try b.add(pb, off2), 0), .f64);
        const s0 = try b.fadd(f0, f1);
        const s1 = try b.fadd(f2, f3);
        const s2 = try b.fadd(f4, f5);
        const s3 = try b.fmul(s0, f5);
        const s4 = try b.fmul(s1, f4);
        const s5 = try b.fmul(s2, f3);
        const s6 = try b.fadd(s3, f2);
        const s7 = try b.fadd(s4, f1);
        const s8 = try b.fadd(s5, f0);
        const conv = try b.convertFloat(idx1, .f64, true);
        const acc = try b.fadd(try b.fadd(try b.fadd(s6, s7), try b.fadd(s8, conv)), try b.fadd(m1, m2));
        try b.ret(acc);
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModuleFor(a, &m, mode, avx2_cpu);
        defer code.deinit(a);

        for ([_]u32{ horner_id, pressure_id }) |fid| {
            const bytes = code.functionBytes(fid);
            try t.expectEqual(@as(usize, 0), try countLegacySse(bytes));
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var c5_non_vzero: usize = 0;
            var c5_l1: usize = 0;
            var c4_count: usize = 0;
            var c4_map2: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (bytes[pos] == 0xc5 and s.kind != .vzeroupper) {
                    c5_non_vzero += 1;
                    if ((bytes[pos + 1] & 4) != 0) c5_l1 += 1;
                } else if (bytes[pos] == 0xc4) {
                    c4_count += 1;
                    // Every emitted 3-byte VEX MUST need map != 1, W == 1, X' == 0, or B' == 0.
                    const b1 = bytes[pos + 1];
                    const b2 = bytes[pos + 2];
                    if ((b1 & 0x1f) == 2) c4_map2 += 1;
                    const needs_vex3 = (b1 & 0x1f) != 1 or (b2 & 0x80) != 0 or (b1 & 0x60) != 0x60;
                    try t.expect(needs_vex3);
                }
                pos = s.next;
            }
            try t.expect(c5_non_vzero > 0);
            if (fid == pressure_id) {
                try t.expect(c5_l1 > 0);
                try t.expect(c4_count > 0);
                try t.expect(c4_map2 > 0);
            }
        }

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            if (host.avx and host.avx2 and host.fma) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runHorner = try arena.getFn(
                    *const fn (f64, f64, f64, f64, f64, u64) callconv(abi) f64,
                    horner_id,
                );
                var exp_x: f64 = 0.5;
                for (0..32) |_| {
                    const t1 = exp_x * 0.1 + (-0.2);
                    const t2 = t1 * exp_x + 0.3;
                    const t3 = t2 * exp_x + 0.4;
                    exp_x = t3 * 0.25;
                }
                try t.expectEqual(
                    @as(u64, @bitCast(exp_x)),
                    @as(u64, @bitCast(runHorner(0.5, 0.1, -0.2, 0.3, 0.4, 32))),
                );

                const runPressure = try arena.getFn(
                    *const fn ([*]u32, [*]const u32, u64, u64, f64, f64, f64, f64, f64, f64) callconv(abi) f64,
                    pressure_id,
                );
                var va = [8]u32{ 1, 2, 3, 4, 5, 6, 7, 8 } ++
                    [4]u32{ 0, 0x3ff0_0000, 0, 0x4008_0000 }; // f64 1.0 at qword 4, 3.0 at qword 5
                const vb = [8]u32{ 10, 20, 30, 40, 50, 60, 70, 80 } ++
                    [4]u32{ 0, 0x4000_0000, 0, 0x4014_0000 }; // f64 2.0 at qword 4, 5.0 at qword 5
                const got = runPressure(&va, &vb, 4, 5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0);
                for (0..8) |k| {
                    const ea: u32 = @intCast(k + 1);
                    const eb: u32 = @intCast((k + 1) * 10);
                    try t.expectEqual((ea +% eb) *% eb +% (ea +% eb), va[k]);
                }
                const es0: f64 = 1.0 + 2.0;
                const es1: f64 = 3.0 + 4.0;
                const es2: f64 = 5.0 + 6.0;
                const exp_p = (((es0 * 6.0 + 3.0) + (es1 * 5.0 + 2.0)) + ((es2 * 4.0 + 1.0) + 4.0)) + (1.0 + 5.0);
                try t.expectEqual(exp_p, got);
            }
        }
    }
}

test "x86 flag-fused test covers reg, imm32, sign-extension traps, intervening calls, and spills" {
    const t = testing;
    const a = t.allocator;
    const host = CpuFeatures.native();

    var m: ssa.Module = .{};
    defer m.deinit(a);

    const callee_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "id_u64", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(1)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const test_reg_br_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "test_reg_br", &.{ .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const yes = try b.createBlock();
        const no = try b.createBlock();
        b.switchToBlock(entry);
        const p4 = try b.param(4); // r8 on SysV
        const p5 = try b.param(5); // r9 on SysV
        const masked = try b.bitAnd(p4, p5);
        const cond = try b.cmp(.cmp_ne, masked, try b.constU64(0));
        try b.branch(cond, yes, no);
        b.switchToBlock(yes);
        try b.ret(try b.add(p4, p5));
        b.switchToBlock(no);
        try b.ret(try b.bitXor(p4, p5));
        break :blk try m.addFunction(a, try b.finish());
    };
    const test_imm_traps_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "test_imm_traps", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const tval = try b.param(1);
        const fval = try b.param(2);
        // u32 high-bit trap: 0x8000_0000 must NOT sign-extend and match bit 32.
        const c_u32 = try b.cmp(.cmp_ne, try b.bitAnd(x, try b.constU64(0x8000_0000)), try b.constU64(0));
        const s1 = try b.select(.u64, c_u32, tval, fval);
        // negative i32 mask: 0xffff_ffff_8000_0000 uses REX.W F7 /0 and matches bits 31..63.
        const c_i32 = try b.cmp(.cmp_eq, try b.constU64(0), try b.bitAnd(x, try b.constU64(0xffff_ffff_8000_0000)));
        const s2 = try b.select(.u64, c_i32, try b.constU64(100), try b.constU64(200));
        // non-u32/non-i32 64-bit mask: 1 << 32 falls back to testReg64.
        const c_hi = try b.cmp(.cmp_ne, try b.bitAnd(x, try b.constU64(@as(u64, 1) << 32)), try b.constU64(0));
        // self-and aliasing: (x & x) == 0 -> standalone boolean.
        const c_self = try b.cmp(.cmp_eq, try b.bitAnd(x, x), try b.constU64(0));
        try b.ret(try b.add(try b.add(s1, s2), try b.add(try b.shl(c_hi, try b.constU64(1)), c_self)));
        break :blk try m.addFunction(a, try b.finish());
    };
    // Intervening call between `bit_and` and `cmp` tests `survive()` across caller-saved clobbers.
    const test_call_gap_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "test_call_gap", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const masked = try b.bitAnd(x, y);
        const extra = try b.call(callee_id, .u64, &.{x});
        const cond = try b.cmp(.cmp_ne, masked, try b.constU64(0));
        try b.ret(try b.select(.u64, cond, extra, try b.constU64(99)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const test_u16_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "test_u16", &.{ .u16, .u16 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const m16 = try b.binop(.bit_and, .u16, try b.param(0), try b.param(1));
        try b.ret(try b.cmp(.cmp_eq, m16, try b.constTyped(.u16, 0)));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]u32{ 0, ~@as(u32, 0) }) |withheld| {
            const prev_withheld = regalloc.withheld;
            regalloc.withheld = withheld;
            defer regalloc.withheld = prev_withheld;

            var cm = try compileModuleFor(a, &m, mode, host);
            defer cm.deinit(a);
            if (withheld == 0) {
                const br_bytes = cm.functionBytes(test_reg_br_id);
                const br_dec = check.Decoder{ .code = br_bytes };
                var tests_rr: usize = 0;
                var ands: usize = 0;
                var pos: u32 = 0;
                while (pos < br_bytes.len) {
                    const s = br_dec.decode(pos).?;
                    const op = br_bytes[skipRex(br_bytes, pos)];
                    if (op == 0x85) tests_rr += 1;
                    if (op == 0x21) ands += 1;
                    pos = s.next;
                }
                try t.expectEqual(@as(usize, 0), ands);
                try t.expect(tests_rr >= 1);

                const imm_bytes = cm.functionBytes(test_imm_traps_id);
                const imm_dec = check.Decoder{ .code = imm_bytes };
                var test32: usize = 0;
                var test64: usize = 0;
                pos = 0;
                while (pos < imm_bytes.len) {
                    const s = imm_dec.decode(pos).?;
                    const at = skipRex(imm_bytes, pos);
                    if (imm_bytes[at] == 0xf7 and s.order == .compare) {
                        if (at > pos and (imm_bytes[pos] & 8) != 0) test64 += 1 else test32 += 1;
                    }
                    pos = s.next;
                }
                try t.expect(test32 >= 1);
                try t.expect(test64 >= 1);
            }
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &cm);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runBr = try arena.getFn(
                    *const fn (u64, u64, u64, u64, u64, u64) callconv(abi) u64,
                    test_reg_br_id,
                );
                try t.expectEqual(@as(u64, 0x30), runBr(0, 0, 0, 0, 0x10, 0x20));
                try t.expectEqual(@as(u64, 0x48), runBr(0, 0, 0, 0, 0x18, 0x30));

                const runImm = try arena.getFn(*const fn (u64, u64, u64) callconv(abi) u64, test_imm_traps_id);
                for ([_]u64{
                    0,
                    1,
                    0x7fff_ffff,
                    0x8000_0000,
                    @as(u64, 1) << 32,
                    (@as(u64, 1) << 32) | 0x8000_0000,
                    @as(u64, 1) << 63,
                    math.maxInt(u64),
                }) |xv| {
                    const s1: u64 = if ((xv & 0x8000_0000) != 0) 10 else 20;
                    const s2: u64 = if ((xv & 0xffff_ffff_8000_0000) == 0) 100 else 200;
                    const hi_b: u64 = if ((xv & (@as(u64, 1) << 32)) != 0) 2 else 0;
                    const self_b: u64 = if (xv == 0) 1 else 0;
                    try t.expectEqual(s1 + s2 + hi_b + self_b, runImm(xv, 10, 20));
                }

                const runGap = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, test_call_gap_id);
                try t.expectEqual(@as(u64, 99), runGap(0x10, 0x20));
                try t.expectEqual(@as(u64, 0x19), runGap(0x18, 0x10));

                const runU16 = try arena.getFn(*const fn (u16, u16) callconv(abi) u64, test_u16_id);
                try t.expectEqual(@as(u64, 1), runU16(0x00f0, 0x0f0f));
                try t.expectEqual(@as(u64, 0), runU16(0x8000, 0x8001));
            }
        }
    }
}

test "x86 direct bit counts and in-place bswap avoid rax bounce across r8..r15 and spills" {
    const t = testing;
    const a = t.allocator;
    const host = CpuFeatures.native();
    const full_cpu = CpuFeatures{ .popcnt = true, .bmi1 = true, .bmi2 = true, .lzcnt = true };

    var m: ssa.Module = .{};
    defer m.deinit(a);
    const direct_bits_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "direct_bits", &.{ .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const p4 = try b.param(4); // r8 on SysV
        const p5 = try b.param(5); // r9 on SysV
        const buildCount = struct {
            fn f(sb: *ssa.SsaBuilder, src: u32, kind: u2, wide: bool) !u32 {
                const ones: u64 = if (wide) math.maxInt(u64) else math.maxInt(u32);
                const width: u64 = if (wide) 64 else 32;
                const mask = try sb.constU64(ones);
                var v = if (wide) src else try sb.bitAnd(src, mask);
                if (kind == 1) {
                    var dec = try sb.sub(v, try sb.constU64(1));
                    if (!wide) dec = try sb.bitAnd(dec, mask);
                    v = try sb.bitAnd(try sb.bitXor(v, mask), dec);
                } else if (kind == 2) {
                    var by: u64 = 1;
                    while (by < width) : (by *= 2) v = try sb.bitOr(v, try sb.lsr(v, try sb.constU64(by)));
                    v = try sb.bitXor(v, mask);
                }
                const pairs = try sb.constU64(0x3333_3333_3333_3333 & ones);
                v = try sb.sub(
                    v,
                    try sb.bitAnd(try sb.lsr(v, try sb.constU64(1)), try sb.constU64(0x5555_5555_5555_5555 & ones)),
                );
                if (!wide) v = try sb.bitAnd(v, mask);
                v = try sb.add(try sb.bitAnd(v, pairs), try sb.bitAnd(try sb.lsr(v, try sb.constU64(2)), pairs));
                if (!wide) v = try sb.bitAnd(v, mask);
                v = try sb.add(v, try sb.lsr(v, try sb.constU64(4)));
                if (!wide) v = try sb.bitAnd(v, mask);
                v = try sb.bitAnd(v, try sb.constU64(0x0f0f_0f0f_0f0f_0f0f & ones));
                v = try sb.mul(v, try sb.constU64(0x0101_0101_0101_0101 & ones));
                if (!wide) v = try sb.bitAnd(v, mask);
                return sb.lsr(v, try sb.constU64(width - 8));
            }
        }.f;
        const buildSwap = struct {
            fn f(sb: *ssa.SsaBuilder, src: u32, wide: bool) !u32 {
                const ones: u64 = if (wide) math.maxInt(u64) else math.maxInt(u32);
                var v = src;
                var by: u64 = 8;
                while (by < @as(u64, if (wide) 64 else 32)) : (by *= 2) {
                    const mask = try sb.constU64(ones & @as(u64, switch (by) {
                        8 => 0x00ff_00ff_00ff_00ff,
                        16 => 0x0000_ffff_0000_ffff,
                        else => 0xffff_ffff,
                    }));
                    const k = try sb.constU64(by);
                    v = try sb.bitOr(try sb.bitAnd(try sb.lsr(v, k), mask), try sb.shl(try sb.bitAnd(v, mask), k));
                }
                return v;
            }
        }.f;
        var acc = try buildCount(&b, p4, 0, true);
        acc = try b.add(acc, try buildCount(&b, p5, 0, false));
        acc = try b.add(acc, try buildCount(&b, p4, 1, true));
        acc = try b.add(acc, try buildCount(&b, p5, 2, true));
        acc = try b.add(acc, try buildCount(&b, p0, 1, false));
        acc = try b.add(acc, try buildCount(&b, p1, 2, false));
        acc = try b.bitXor(acc, try buildSwap(&b, p4, true));
        acc = try b.bitXor(acc, try buildSwap(&b, p5, false));
        acc = try b.add(acc, try b.bitXor(p4, p5));
        try b.ret(acc);
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        {
            var cm = try compileModuleFor(a, &m, mode, full_cpu);
            defer cm.deinit(a);
            const bytes = cm.functionBytes(direct_bits_id);
            const dec = check.Decoder{ .code = bytes };
            var total_cnt: usize = 0;
            var direct_cnt: usize = 0;
            var direct_bswap: usize = 0;
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (bytes[pos] == 0xf3 and s.kind == .op and s.flags_out) {
                    total_cnt += 1;
                    if (s.rd != 0) direct_cnt += 1;
                } else {
                    const at = skipRex(bytes, pos);
                    if (at + 1 < s.next and bytes[at] == 0x0f and bytes[at + 1] >= 0xc8 and bytes[at + 1] <= 0xcf) {
                        if (s.rd != 0) direct_bswap += 1;
                    }
                }
                pos = s.next;
            }
            try t.expectEqual(@as(usize, 6), total_cnt);
            try t.expect(direct_cnt >= if (mode == .native) @as(usize, 6) else 4);
            try t.expectEqual(@as(usize, 2), direct_bswap);
        }
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            for ([_]struct { cpu: CpuFeatures, withheld: u32 }{
                .{ .cpu = .{}, .withheld = 0 },
                .{ .cpu = host, .withheld = 0 },
                .{ .cpu = host, .withheld = ~@as(u32, 0) },
            }) |cfg| {
                const prev = regalloc.withheld;
                regalloc.withheld = cfg.withheld;
                defer regalloc.withheld = prev;
                var live = try compileModuleFor(a, &m, mode, cfg.cpu);
                defer live.deinit(a);
                var arena = try @import("jit.zig").JitArena.load(a, &live);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runBits = try arena.getFn(
                    *const fn (u64, u64, u64, u64, u64, u64) callconv(abi) u64,
                    direct_bits_id,
                );
                for ([_][4]u64{
                    .{ 0, 0, 0, 0 },
                    .{ 1, 0x8000_0000, 0x1234_5678_9abc_def0, 0xfedc_ba98_7654_3210 },
                    .{ 0x0001_0000_0000_0000, math.maxInt(u64), 1 << 63, 0x0000_0001_0000_0000 },
                }) |row| {
                    const p0, const p1, const p4, const p5 = row;
                    var exp: u64 = @as(u64, @popCount(p4)) + @as(u64, @popCount(@as(u32, @truncate(p5))));
                    exp +%= @as(u64, @ctz(p4)) +% @as(u64, @clz(p5));
                    exp +%= @as(u64, @ctz(@as(u32, @truncate(p0)))) +% @as(u64, @clz(@as(u32, @truncate(p1))));
                    exp ^= @byteSwap(p4);
                    exp ^= @as(u64, @byteSwap(@as(u32, @truncate(p5))));
                    exp +%= (p4 ^ p5);
                    try t.expectEqual(exp, runBits(p0, p1, 0, 0, p4, p5));
                }
            }
        }
    }
}

test "x86 LEA multiply strength-reduces 3, 5, and 9 while keeping imul for other factors" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const lea_mul_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "lea_mul", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const z = try b.param(2);
        const m3 = try b.mul(x, try b.constU64(3));
        const m5 = try b.mul(try b.constU64(5), y);
        const m9 = try b.mul(z, try b.constU64(9));
        const sum = try b.add(try b.add(m3, m5), m9);
        try b.ret(try b.bitXor(sum, try b.add(try b.add(x, y), z)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const imul7_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "imul7", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.mul(try b.param(0), try b.constU64(7)));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]u32{ 0, ~@as(u32, 0) }) |withheld| {
            const prev = regalloc.withheld;
            regalloc.withheld = withheld;
            defer regalloc.withheld = prev;

            var cm = try compileModule(a, &m, mode);
            defer cm.deinit(a);
            const bytes = cm.functionBytes(lea_mul_id);
            const dec = check.Decoder{ .code = bytes };
            var leas: usize = 0;
            var imuls: usize = 0;
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                const op = bytes[skipRex(bytes, pos)];
                if (op == 0x8d and s.kind == .op and s.a == s.b and s.order == .arith) leas += 1;
                if (op == 0x69 or op == 0x6b) imuls += 1;
                pos = s.next;
            }
            try t.expectEqual(@as(usize, 3), leas);
            try t.expectEqual(@as(usize, 0), imuls);
            try t.expect(mem.indexOfScalar(u8, cm.functionBytes(imul7_id), 0x6b) != null);

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &cm);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runLeaMul = try arena.getFn(*const fn (u64, u64, u64) callconv(abi) u64, lea_mul_id);
                for ([_][3]u64{
                    .{ 0, 0, 0 },
                    .{ 7, 11, 13 },
                    .{ math.maxInt(u64), @as(u64, 1) << 62, 0xdead_beef_cafe_babe },
                }) |row| {
                    const xv, const yv, const zv = row;
                    const exp = (xv *% 3 +% yv *% 5 +% zv *% 9) ^ (xv +% yv +% zv);
                    try t.expectEqual(exp, runLeaMul(xv, yv, zv));
                }
            }
        }
    }
}

test "x86 constant mul strength-reduces shifted 3/5/9, two-LEA products, and -1 across 64/32-bit" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const mul64_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "mul64_sr", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const z = try b.param(2);
        const a24 = try b.mul(x, try b.constU64(24));
        const a48 = try b.mul(y, try b.constU64(48));
        const a40 = try b.mul(z, try b.constU64(40));
        const a10 = try b.mul(x, try b.constU64(10));
        const a15 = try b.mul(y, try b.constU64(15));
        const a81 = try b.mul(z, try b.constU64(81));
        const neg_x = try b.mul(x, try b.constU64(@bitCast(@as(i64, -1))));
        const s1 = try b.add(try b.add(a24, a48), try b.add(a40, a10));
        const s2 = try b.add(try b.add(a15, a81), neg_x);
        try b.ret(try b.bitXor(try b.add(s1, s2), try b.add(x, y)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const mul32_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "mul32_sr", &.{ .u32, .u32 }, .u32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const a24 = try b.mul(x, try b.constTyped(.u32, 24));
        const a45 = try b.mul(y, try b.constTyped(.u32, 45));
        const neg_y = try b.mul(y, try b.constTyped(.u32, 0xffff_ffff));
        try b.ret(try b.add(try b.add(a24, a45), try b.bitXor(neg_y, x)));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]u32{ 0, ~@as(u32, 0) }) |withheld| {
            const prev = regalloc.withheld;
            regalloc.withheld = withheld;
            defer regalloc.withheld = prev;

            var cm = try compileModule(a, &m, mode);
            defer cm.deinit(a);
            for ([_]ssa.FnId{ mul64_id, mul32_id }) |fid| {
                const bytes = cm.functionBytes(fid);
                const dec = check.Decoder{ .code = bytes };
                var imuls: usize = 0;
                var pos: u32 = 0;
                while (pos < bytes.len) {
                    const s = dec.decode(pos).?;
                    const op = bytes[skipRex(bytes, pos)];
                    if (op == 0x69 or op == 0x6b) imuls += 1;
                    pos = s.next;
                }
                try t.expectEqual(@as(usize, 0), imuls);
            }

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &cm);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run64 = try arena.getFn(*const fn (u64, u64, u64) callconv(abi) u64, mul64_id);
                const run32 = try arena.getFn(*const fn (u32, u32) callconv(abi) u32, mul32_id);
                for ([_][3]u64{
                    .{ 0, 0, 0 },
                    .{ 1, 2, 3 },
                    .{ 0x1234_5678_9abc_def0, math.maxInt(u64), @as(u64, 1) << 63 },
                }) |row| {
                    const xv, const yv, const zv = row;
                    const s1 = (xv *% 24) +% (yv *% 48) +% (zv *% 40) +% (xv *% 10);
                    const s2 = (yv *% 15) +% (zv *% 81) +% (0 -% xv);
                    try t.expectEqual((s1 +% s2) ^ (xv +% yv), run64(xv, yv, zv));
                }
                for ([_][2]u32{
                    .{ 0, 0 },
                    .{ 7, 19 },
                    .{ math.maxInt(u32), 0x8000_0001 },
                }) |row| {
                    const xv, const yv = row;
                    const exp = (xv *% 24) +% (yv *% 45) +% ((0 -% yv) ^ xv);
                    try t.expectEqual(exp, run32(xv, yv));
                }
            }
        }
    }
}

test "x86 direct immediate stores cover widths, sign-extension traps, spills, and verifier rejections" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const store_imm_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "store_imm", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const idx = try b.param(1);
        try b.store8(p, try b.constU64(0xab), 0);
        try b.store16(p, try b.constU64(0x1234), 2);
        try b.store32(p, try b.constU64(0xdead_beef), 4);
        try b.store64(p, try b.constU64(0), 8);
        try b.store64(p, try b.constU64(math.maxInt(u64)), 16); // -1 fits i32
        // Sign-extension trap: +0x8000_0000 must NOT use sign-extended REX.W C7 /0.
        try b.store64(p, try b.constU64(0x8000_0000), 24);
        const scaled = try b.shl(idx, try b.constU64(3));
        try b.store64(try b.add(p, scaled), try b.constU64(@bitCast(@as(i64, -42))), 32);
        const slot = try b.stackAlloc(16, 8);
        try b.store64(slot, try b.constU64(0x1234_5678), 0);
        try b.store32(slot, try b.constU64(0x8000_0001), 8);
        try b.ret(try b.add(try b.load64(slot, 0), try b.load32(slot, 8)));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]u32{ 0, ~@as(u32, 0) }) |withheld| {
            const prev = regalloc.withheld;
            regalloc.withheld = withheld;
            defer regalloc.withheld = prev;

            var cm = try compileModule(a, &m, mode);
            defer cm.deinit(a);
            const bytes = cm.functionBytes(store_imm_id);
            const dec = check.Decoder{ .code = bytes };
            var imm_stores: usize = 0;
            var bad_sext: usize = 0;
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (s.kind == .store and s.store_imm) {
                    imm_stores += 1;
                    if (s.width == 8 and s.imm == 0xffff_ffff_8000_0000) bad_sext += 1;
                }
                pos = s.next;
            }
            try t.expect(imm_stores >= 8);
            try t.expectEqual(@as(usize, 0), bad_sext);

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &cm);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runStoreImm = try arena.getFn(*const fn ([*]u8, u64) callconv(abi) u64, store_imm_id);
                var buf: [64]u8 align(8) = @splat(0x55);
                try t.expectEqual(@as(u64, 0x1234_5678 + 0x8000_0001), runStoreImm(&buf, 2));
                try t.expectEqual(@as(u8, 0xab), buf[0]);
                try t.expectEqual(@as(u16, 0x1234), mem.readInt(u16, buf[2..4], .little));
                try t.expectEqual(@as(u32, 0xdead_beef), mem.readInt(u32, buf[4..8], .little));
                try t.expectEqual(@as(u64, 0), mem.readInt(u64, buf[8..16], .little));
                try t.expectEqual(math.maxInt(u64), mem.readInt(u64, buf[16..24], .little));
                try t.expectEqual(@as(u64, 0x0000_0000_8000_0000), mem.readInt(u64, buf[24..32], .little));
                try t.expectEqual(@as(u64, @bitCast(@as(i64, -42))), mem.readInt(u64, buf[48..56], .little));
            }
        }
    }

    if (check.on) {
        // Negative verifier tests: wrong constant, non-constant disguised as store_imm,
        // width narrowing (store64 -> byte on pointer and stack_alloc), and width widening (store8 -> qword).
        const Mutate = enum { wrong_const, fake_imm, narrow_to_1, widen_to_8 };
        const WitnessMut = struct {
            const Isa = struct {
                isa: check.Decoder,
                kind: Mutate,
                mutated: *u32,

                pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                    var s = self.isa.decode(pos) orelse return null;
                    switch (self.kind) {
                        .wrong_const => if (s.kind == .store and s.store_imm) {
                            s.imm += 1;
                            self.mutated.* += 1;
                        },
                        .fake_imm => if (s.kind == .store and !s.store_imm and s.base != regalloc_check.SP) {
                            s.a = regalloc_check.NO;
                            s.store_imm = true;
                            s.imm = 0;
                            self.mutated.* += 1;
                        },
                        .narrow_to_1 => if (s.kind == .store and s.store_imm and s.width == 8) {
                            s.width = 1;
                            self.mutated.* += 1;
                        },
                        .widen_to_8 => if (s.kind == .store and s.store_imm and s.width == 1) {
                            s.width = 8;
                            self.mutated.* += 1;
                        },
                    }
                    return s;
                }
            };
            witness: check.Witness = .{ .see = see },
            kind: Mutate,
            mutated: u32 = 0,
            refused: u32 = 0,
            passed: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                var fault: regalloc_check.Fault = .{};
                if (regalloc_check.For(Isa).run(
                    arena.allocator(),
                    in,
                    .{ .isa = isa, .kind = self.kind, .mutated = &self.mutated },
                    &fault,
                )) |_| {
                    self.passed += 1;
                } else |_| {
                    const expected = switch (self.kind) {
                        .wrong_const => fault.kind == .wrong_constant,
                        .fake_imm => fault.kind == .wrong_constant or fault.kind == .operands_swapped,
                        .narrow_to_1, .widen_to_8 => fault.kind == .unsupported,
                    };
                    if (expected) self.refused += 1;
                }
            }
        };

        var ptr64_m: ssa.Module = .{};
        defer ptr64_m.deinit(a);
        {
            var sb = try ssa.SsaBuilder.init(a, "imm64", &.{.ptr}, .void);
            defer sb.deinit();
            sb.switchToBlock(try sb.createBlock());
            try sb.store64(try sb.param(0), try sb.constU64(1), 0);
            try sb.ret(ssa.NONE);
            _ = try ptr64_m.addFunction(a, try sb.finish());
        }
        var stack64_m: ssa.Module = .{};
        defer stack64_m.deinit(a);
        {
            var sb = try ssa.SsaBuilder.init(a, "stack_imm64", &.{}, .u64);
            defer sb.deinit();
            sb.switchToBlock(try sb.createBlock());
            const slot = try sb.stackAlloc(8, 8);
            try sb.store64(slot, try sb.constU64(1), 0);
            try sb.ret(try sb.load64(slot, 0));
            _ = try stack64_m.addFunction(a, try sb.finish());
        }
        var ptr8_m: ssa.Module = .{};
        defer ptr8_m.deinit(a);
        {
            var sb = try ssa.SsaBuilder.init(a, "imm8", &.{.ptr}, .void);
            defer sb.deinit();
            sb.switchToBlock(try sb.createBlock());
            try sb.store8(try sb.param(0), try sb.constU64(1), 0);
            try sb.ret(ssa.NONE);
            _ = try ptr8_m.addFunction(a, try sb.finish());
        }
        var reg_m: ssa.Module = .{};
        defer reg_m.deinit(a);
        {
            var sb = try ssa.SsaBuilder.init(a, "reg_store", &.{ .ptr, .u64 }, .void);
            defer sb.deinit();
            sb.switchToBlock(try sb.createBlock());
            try sb.store64(try sb.param(0), try sb.param(1), 0);
            try sb.ret(ssa.NONE);
            _ = try reg_m.addFunction(a, try sb.finish());
        }

        for ([_]struct { mod: *const ssa.Module, kind: Mutate }{
            .{ .mod = &ptr64_m, .kind = .wrong_const },
            .{ .mod = &reg_m, .kind = .fake_imm },
            .{ .mod = &ptr64_m, .kind = .narrow_to_1 },
            .{ .mod = &stack64_m, .kind = .narrow_to_1 },
            .{ .mod = &ptr8_m, .kind = .widen_to_8 },
        }) |row| {
            var w = WitnessMut{ .kind = row.kind };
            check.witness = &w.witness;
            defer check.witness = null;
            var out = try compileModule(a, row.mod, .native);
            out.deinit(a);
            try t.expect(w.mutated > 0);
            try t.expectEqual([2]u32{ 1, 0 }, .{ w.refused, w.passed });
        }
    }
}

test "x86 compare-with-memory covers both operand orders, SIB, spills, and verifier rejections" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const cmp_mem_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "cmp_mem", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hi = try b.createBlock();
        const lo = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const idx = try b.param(1);
        const x = try b.param(2);
        const tv = try b.param(3);
        const fv = try b.param(4);
        const w0 = try b.load64(p, 0);
        const c0 = try b.cmp(.cmp_lt, x, w0);
        try b.branch(c0, hi, lo);
        b.switchToBlock(hi);
        const off = try b.shl(idx, try b.constU64(3));
        const wi = try b.load64(try b.add(p, off), 0);
        const ci = try b.cmp(.cmp_ult, wi, x);
        const sel = try b.select(.u64, ci, tv, fv);
        const w1 = try b.load64(p, 8);
        const c1 = try b.cmp(.cmp_le, w1, x);
        try b.ret(try b.add(sel, c1));
        b.switchToBlock(lo);
        const w2 = try b.load64(p, 8);
        const c2 = try b.cmp(.cmp_eq, x, w2);
        try b.ret(try b.select(.u64, c2, tv, fv));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]u32{ 0, ~@as(u32, 0) }) |withheld| {
            const prev = regalloc.withheld;
            regalloc.withheld = withheld;
            defer regalloc.withheld = prev;

            var cm = try compileModule(a, &m, mode);
            defer cm.deinit(a);
            if (withheld == 0) {
                const bytes = cm.functionBytes(cmp_mem_id);
                const dec = check.Decoder{ .code = bytes };
                var reg_mem: usize = 0;
                var mem_reg: usize = 0;
                var pos: u32 = 0;
                while (pos < bytes.len) {
                    const s = dec.decode(pos).?;
                    if (s.kind == .load and s.mem_arith == .cmp_reg_mem) reg_mem += 1;
                    if (s.kind == .load and s.mem_arith == .cmp_mem_reg) mem_reg += 1;
                    pos = s.next;
                }
                try t.expect(reg_mem >= 2);
                try t.expect(mem_reg >= 2);
            }
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &cm);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runCmpMem = try arena.getFn(
                    *const fn ([*]const u64, u64, u64, u64, u64) callconv(abi) u64,
                    cmp_mem_id,
                );
                const arr = [_]u64{ 100, 50, 200 };
                try t.expectEqual(@as(u64, 12), runCmpMem(&arr, 1, 60, 11, 22));
                try t.expectEqual(@as(u64, 11), runCmpMem(&arr, 2, @bitCast(@as(i64, -5)), 11, 22));
                try t.expectEqual(@as(u64, 44), runCmpMem(&arr, 0, 100, 33, 44));
                const arr2 = [_]u64{ 10, 100, 200 };
                try t.expectEqual(@as(u64, 33), runCmpMem(&arr2, 0, 100, 33, 44));
            }
        }
    }

    if (check.on) {
        // Flipping `.cmp_reg_mem` -> `.cmp_mem_reg` must fail `.operands_swapped` even when the
        // other comparison operand is the same SSA register as the load's address (`cmp_lt(p, *p)`).
        const FlipCmpMem = struct {
            const Isa = struct {
                isa: check.Decoder,
                mutated: *u32,

                pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                    var s = self.isa.decode(pos) orelse return null;
                    if (s.kind == .load and s.mem_arith == .cmp_reg_mem) {
                        s.mem_arith = .cmp_mem_reg;
                        self.mutated.* += 1;
                    }
                    return s;
                }
            };
            witness: check.Witness = .{ .see = see },
            mutated: u32 = 0,
            refused: u32 = 0,
            passed: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                var fault: regalloc_check.Fault = .{};
                if (regalloc_check.For(Isa).run(
                    arena.allocator(),
                    in,
                    .{ .isa = isa, .mutated = &self.mutated },
                    &fault,
                )) |_| {
                    self.passed += 1;
                } else |_| if (fault.kind == .operands_swapped) {
                    self.refused += 1;
                }
            }
        };

        var cmp_order_m: ssa.Module = .{};
        defer cmp_order_m.deinit(a);
        // 1. Distinct address and register: `cmp_lt(x, load64(p, 0))`.
        {
            var sb = try ssa.SsaBuilder.init(a, "cmp_mem_order", &.{ .ptr, .u64 }, .u64);
            defer sb.deinit();
            const entry = try sb.createBlock();
            const tb = try sb.createBlock();
            const fb = try sb.createBlock();
            sb.switchToBlock(entry);
            try sb.branch(try sb.cmp(.cmp_lt, try sb.param(1), try sb.load64(try sb.param(0), 0)), tb, fb);
            sb.switchToBlock(tb);
            try sb.ret(try sb.constU64(1));
            sb.switchToBlock(fb);
            try sb.ret(try sb.constU64(0));
            _ = try cmp_order_m.addFunction(a, try sb.finish());
        }
        // 2. Identical address and register: `cmp_lt(p, load64(p, 0))` (same dependency set `{p}`).
        {
            var sb = try ssa.SsaBuilder.init(a, "cmp_mem_self", &.{.ptr}, .u64);
            defer sb.deinit();
            const entry = try sb.createBlock();
            const tb = try sb.createBlock();
            const fb = try sb.createBlock();
            sb.switchToBlock(entry);
            const p = try sb.param(0);
            try sb.branch(try sb.cmp(.cmp_lt, p, try sb.load64(p, 0)), tb, fb);
            sb.switchToBlock(tb);
            try sb.ret(try sb.constU64(1));
            sb.switchToBlock(fb);
            try sb.ret(try sb.constU64(0));
            _ = try cmp_order_m.addFunction(a, try sb.finish());
        }
        var flip = FlipCmpMem{};
        check.witness = &flip.witness;
        defer check.witness = null;
        var out = try compileModule(a, &cmp_order_m, .native);
        out.deinit(a);
        try t.expect(flip.mutated >= 2);
        try t.expectEqual([2]u32{ 2, 0 }, .{ flip.refused, flip.passed });

        // Narrowing a fused `cmp [mem], reg` (`0x39`) to byte compare (`0x38`, `.mem_arith == .none`)
        // must be rejected as `.unsupported` outside `memchr`.
        var cmp_byte_m: ssa.Module = .{};
        defer cmp_byte_m.deinit(a);
        {
            var sb = try ssa.SsaBuilder.init(a, "cmp_mem_byte_narrow", &.{ .ptr, .u64 }, .u64);
            defer sb.deinit();
            const entry = try sb.createBlock();
            const tb = try sb.createBlock();
            const fb = try sb.createBlock();
            sb.switchToBlock(entry);
            const p = try sb.param(0);
            const x = try sb.param(1);
            try sb.branch(try sb.cmp(.cmp_lt, try sb.load64(p, 0), x), tb, fb);
            sb.switchToBlock(tb);
            try sb.ret(try sb.constU64(1));
            sb.switchToBlock(fb);
            try sb.ret(try sb.constU64(0));
            _ = try cmp_byte_m.addFunction(a, try sb.finish());
        }
        const NarrowCmpMem = struct {
            const Isa = struct {
                isa: check.Decoder,
                mutated: *u32,

                pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                    var s = self.isa.decode(pos) orelse return null;
                    if (s.kind == .load and s.mem_arith == .cmp_mem_reg) {
                        s.mem_arith = .none;
                        s.width = 1;
                        self.mutated.* += 1;
                    }
                    return s;
                }
            };
            witness: check.Witness = .{ .see = see },
            mutated: u32 = 0,
            refused: u32 = 0,
            passed: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                var fault: regalloc_check.Fault = .{};
                if (regalloc_check.For(Isa).run(
                    arena.allocator(),
                    in,
                    .{ .isa = isa, .mutated = &self.mutated },
                    &fault,
                )) |_| {
                    self.passed += 1;
                } else |_| if (fault.kind == .unsupported) {
                    self.refused += 1;
                }
            }
        };
        var nw = NarrowCmpMem{};
        check.witness = &nw.witness;
        defer check.witness = null;
        var out_n = try compileModule(a, &cmp_byte_m, .native);
        out_n.deinit(a);
        try t.expect(nw.mutated > 0);
        try t.expectEqual([2]u32{ 1, 0 }, .{ nw.refused, nw.passed });
    }
}

test "x86 register sign-extension fusion emits movsx/movsxd across SysV and Win64" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // f0: reg-to-reg movsx8 (including modulo-64 shift count 120), movsx16, movsxd (non-adjacent),
    //     keeping source registers live (including high regs r8..r15).
    const reg_sext_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "reg_sext", &.{ .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const p2 = try b.param(2);
        const p3 = try b.param(3);
        const p4 = try b.param(4);
        const p5 = try b.param(5);
        const s8 = try b.asr(try b.shl(p0, try b.constU64(120)), try b.constU64(56));
        const s16 = try b.asr(try b.shl(p1, try b.constU64(48)), try b.constU64(48));
        const sh32 = try b.shl(p2, try b.constU64(32));
        const mid = try b.add(p3, p4);
        const s32 = try b.asr(sh32, try b.constU64(32));
        const s8_hi = try b.asr(try b.shl(p5, try b.constU64(56)), try b.constU64(56));
        const keep = try b.bitXor(try b.bitXor(p0, p1), try b.bitXor(p2, p5));
        const sum1 = try b.add(try b.add(s8, s16), try b.add(s32, s8_hi));
        try b.ret(try b.add(try b.add(sum1, mid), keep));
        break :blk try m.addFunction(a, try b.finish());
    };

    // f1: negative controls (multi-use shl and mismatched shift counts).
    const reg_sext_neg_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "reg_sext_neg", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const sh = try b.shl(x, try b.constU64(56));
        const a1 = try b.asr(sh, try b.constU64(56));
        const mism = try b.asr(try b.shl(y, try b.constU64(56)), try b.constU64(48));
        try b.ret(try b.add(try b.add(a1, sh), mism));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]u32{ 0, ~@as(u32, 0) }) |withheld| {
            const prev = regalloc.withheld;
            regalloc.withheld = withheld;
            defer regalloc.withheld = prev;

            var cm = try compileModule(a, &m, mode);
            defer cm.deinit(a);
            if (withheld == 0) {
                const b0 = cm.functionBytes(reg_sext_id);
                const d0 = check.Decoder{ .code = b0 };
                var movsx8_c: usize = 0;
                var movsx16_c: usize = 0;
                var movsxd_c: usize = 0;
                var shl_sar_c: usize = 0;
                var pos: u32 = 0;
                while (pos < b0.len) {
                    const s = d0.decode(pos).?;
                    const ins = b0[pos..s.next];
                    const off: usize = if (ins[0] & 0xf0 == 0x40) 1 else 0;
                    if (ins.len > off + 1 and ins[off] == 0x0f and ins[off + 1] == 0xbe) movsx8_c += 1;
                    if (ins.len > off + 1 and ins[off] == 0x0f and ins[off + 1] == 0xbf) movsx16_c += 1;
                    if (ins.len > off and ins[off] == 0x63) movsxd_c += 1;
                    if (ins.len > off and ins[off] == 0xc1) shl_sar_c += 1;
                    pos = s.next;
                }
                try t.expectEqual(@as(usize, 2), movsx8_c);
                try t.expectEqual(@as(usize, 1), movsx16_c);
                try t.expectEqual(@as(usize, 1), movsxd_c);
                try t.expectEqual(@as(usize, 0), shl_sar_c);
            }
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &cm);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runReg = try arena.getFn(
                    *const fn (u64, u64, u64, u64, u64, u64) callconv(abi) u64,
                    reg_sext_id,
                );
                const runNeg = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, reg_sext_neg_id);
                for ([_][6]u64{
                    .{
                        0xdead_beef_0000_0080, 0x1234_5678_0000_8000, 0xaaaa_bbbb_8000_0000, 10,
                        20,                    0xffff_ffff_ffff_ff7f,
                    },
                    .{
                        0x0000_0000_0000_00ff, 0x9999_8888_ffff_ffff, 0x1111_2222_ffff_ffff, 5,
                        7,                     0x0000_0000_0000_0000,
                    },
                    .{
                        0x1234_5678_9abc_de7f, 0x1234_5678_9abc_7fff, 0x1234_5678_7fff_ffff, 1,
                        2,                     0x0000_0000_0000_0080,
                    },
                    .{ 0, 0, 0, 0, 0, 0xff },
                }) |v| {
                    const e8: u64 = @bitCast(@as(i64, @as(i8, @bitCast(@as(u8, @truncate(v[0]))))));
                    const e16: u64 = @bitCast(@as(i64, @as(i16, @bitCast(@as(u16, @truncate(v[1]))))));
                    const e32: u64 = @bitCast(@as(i64, @as(i32, @bitCast(@as(u32, @truncate(v[2]))))));
                    const e8_hi: u64 = @bitCast(@as(i64, @as(i8, @bitCast(@as(u8, @truncate(v[5]))))));
                    const expected = (((e8 +% e16) +% (e32 +% e8_hi)) +% (v[3] +% v[4])) +%
                        ((v[0] ^ v[1]) ^ (v[2] ^ v[5]));
                    try t.expectEqual(expected, runReg(v[0], v[1], v[2], v[3], v[4], v[5]));
                }
                const nx: u64 = 0x81;
                const ny: u64 = 0xff;
                const exp_neg = (@as(u64, @bitCast(@as(i64, @bitCast(nx << 56)) >> 56)) +% (nx << 56)) +%
                    @as(u64, @bitCast(@as(i64, @bitCast(ny << 56)) >> 48));
                try t.expectEqual(exp_neg, runNeg(nx, ny));
            }
        }
    }
}

test "x86 fused sign-extending loads cover base+disp, SIB (positive/negative disp), stack_alloc, and ordering" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // f0: plain base+disp (8/16/32), SIB-indexed (8/16/32 with positive & negative disp8/disp32), and stack_alloc.
    const load_sext_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "load_sext", &.{ .ptr, .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p8 = try b.param(0);
        const p16 = try b.param(1);
        const p32 = try b.param(2);
        const idx = try b.param(3);
        const b0 = try b.asr(try b.shl(try b.load8(p8, 1), try b.constU64(56)), try b.constU64(56));
        const h0 = try b.asr(try b.shl(try b.load16(p16, 2), try b.constU64(48)), try b.constU64(48));
        const w0 = try b.asr(try b.shl(try b.load32(p32, 4), try b.constU64(32)), try b.constU64(32));
        // Final encoded SIB displacements -128 (disp8), -129 (disp32), and -4 (disp8) via offset base pointers.
        const bi = try b.asr(
            try b.shl(
                try b.load8(try b.add(try b.add(p8, try b.constU64(@bitCast(@as(i64, -128)))), idx), 0),
                try b.constU64(56),
            ),
            try b.constU64(56),
        );
        const bi_d32 = try b.asr(
            try b.shl(
                try b.load8(try b.add(try b.add(p8, try b.constU64(@bitCast(@as(i64, -129)))), idx), 0),
                try b.constU64(56),
            ),
            try b.constU64(56),
        );
        const hi = try b.asr(
            try b.shl(try b.load16(try b.add(p16, try b.shl(idx, try b.constU64(1))), 0), try b.constU64(48)),
            try b.constU64(48),
        );
        const wi = try b.asr(
            try b.shl(
                try b.load32(
                    try b.add(
                        try b.add(p32, try b.constU64(@bitCast(@as(i64, -4)))),
                        try b.shl(idx, try b.constU64(2)),
                    ),
                    0,
                ),
                try b.constU64(32),
            ),
            try b.constU64(32),
        );
        const slot = try b.stackAlloc(8, 8);
        try b.store8(slot, try b.constU64(0x80), 3);
        const sb = try b.asr(try b.shl(try b.load8(slot, 3), try b.constU64(56)), try b.constU64(56));
        const s0 = try b.add(try b.add(b0, h0), w0);
        const s1 = try b.add(try b.add(bi, bi_d32), try b.add(hi, wi));
        try b.ret(try b.add(try b.add(s0, s1), sb));
        break :blk try m.addFunction(a, try b.finish());
    };

    // f1: memory-ordering negative control (intervening store) and width mismatch (`load8 + shl 48 + asr 48`).
    const load_sext_order_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "load_sext_order", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const new_v = try b.param(1);
        const old_b = try b.load8(p, 0);
        try b.store8(p, new_v, 0);
        const old_sext = try b.asr(try b.shl(old_b, try b.constU64(56)), try b.constU64(56));
        const mismatch = try b.asr(try b.shl(try b.load8(p, 1), try b.constU64(48)), try b.constU64(48));
        try b.ret(try b.add(old_sext, mismatch));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]u32{ 0, ~@as(u32, 0) }) |withheld| {
            const prev = regalloc.withheld;
            regalloc.withheld = withheld;
            defer regalloc.withheld = prev;

            var cm = try compileModule(a, &m, mode);
            defer cm.deinit(a);
            if (withheld == 0) {
                const b0 = cm.functionBytes(load_sext_id);
                const d0 = check.Decoder{ .code = b0 };
                var signed_loads: usize = 0;
                var signed_sib: usize = 0;
                var seen_neg128 = false;
                var seen_neg129 = false;
                var seen_neg4 = false;
                var shifts: usize = 0;
                var pos: u32 = 0;
                while (pos < b0.len) {
                    const s = d0.decode(pos).?;
                    if (s.kind == .load and s.signed) {
                        signed_loads += 1;
                        if (s.index != regalloc_check.NO) {
                            signed_sib += 1;
                            if (s.disp == -128) seen_neg128 = true;
                            if (s.disp == -129) seen_neg129 = true;
                            if (s.disp == -4) seen_neg4 = true;
                        }
                    }
                    const ins = b0[pos..s.next];
                    const off: usize = if (ins[0] & 0xf0 == 0x40) 1 else 0;
                    if (ins.len > off and ins[off] == 0xc1) shifts += 1;
                    pos = s.next;
                }
                try t.expectEqual(@as(usize, 8), signed_loads);
                try t.expectEqual(@as(usize, 4), signed_sib);
                try t.expect(seen_neg128);
                try t.expect(seen_neg129);
                try t.expect(seen_neg4);
                try t.expectEqual(@as(usize, 0), shifts);

                const b1 = cm.functionBytes(load_sext_order_id);
                const d1 = check.Decoder{ .code = b1 };
                var f1_signed: usize = 0;
                pos = 0;
                while (pos < b1.len) {
                    const s = d1.decode(pos).?;
                    if (s.kind == .load and s.signed) f1_signed += 1;
                    pos = s.next;
                }
                try t.expectEqual(@as(usize, 0), f1_signed);
            }
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &cm);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runLoad = try arena.getFn(
                    *const fn ([*]const i8, [*]const i16, [*]const i32, u64) callconv(abi) u64,
                    load_sext_id,
                );
                const runOrder = try arena.getFn(*const fn ([*]u8, u64) callconv(abi) u64, load_sext_order_id);

                var a8: [256]i8 = @splat(0);
                a8[131] = -128; // p8[1] when p8 = &a8[130]
                a8[1] = -127; // p8[0 - 129]
                a8[2] = 127; // p8[0 - 128], p8[1 - 129]
                a8[3] = -1; // p8[1 - 128], p8[2 - 129]
                a8[4] = -42; // p8[2 - 128], p8[3 - 129]
                a8[5] = 42; // p8[3 - 128]
                const a16 = [_]i16{ 32767, -32768, -1, 0, -1234 };
                const a32 = [_]i32{ math.maxInt(i32), math.minInt(i32), -1, 0, -100_000, 12345 };
                const p8_mid: [*]const i8 = a8[130..].ptr;
                const p32_mid: [*]const i32 = a32[1..].ptr;
                for ([_]usize{ 0, 1, 2, 3 }) |idx| {
                    const sum: i64 = @as(i64, a8[131]) + @as(i64, a16[1]) + @as(i64, a32[2]) +
                        @as(i64, a8[idx + 2]) + @as(i64, a8[idx + 1]) + @as(i64, a16[idx]) +
                        @as(i64, a32[idx]) + (-128);
                    try t.expectEqual(@as(u64, @bitCast(sum)), runLoad(p8_mid, &a16, p32_mid, idx));
                }

                var mem_buf = [_]u8{ 0xfe, 0xff };
                const exp_ord: u64 = @bitCast(@as(i64, -2) + 255);
                try t.expectEqual(exp_ord, runOrder(&mem_buf, 0x7f));
                try t.expectEqual(@as(u8, 0x7f), mem_buf[0]);
            }
        }
    }
}

test "x86 verifier rejects corrupted sign extensions, wrong stack field offsets, and unrelated memchr vectors" {
    if (!check.on) return;
    const t = testing;
    const a = t.allocator;

    const MutKind = enum {
        force_signed_load,
        shrink_signed_width,
        shift_stack_disp,
        sign_prologue_arg,
        wrong_memchr_vec,
    };
    const WitnessRunner = struct {
        const Isa = struct {
            isa: check.Decoder,
            kind: MutKind,
            mutated: *u32,

            pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                var s = self.isa.decode(pos) orelse return null;
                switch (self.kind) {
                    .force_signed_load => if (s.kind == .load and s.width == 1 and !s.signed) {
                        s.signed = true;
                        self.mutated.* += 1;
                    },
                    .shrink_signed_width => if (s.kind == .load and s.signed and s.width == 2) {
                        s.width = 1;
                        self.mutated.* += 1;
                    },
                    .shift_stack_disp => if (s.kind == .load and s.signed and s.base == regalloc_check.SP) {
                        s.disp += 1;
                        self.mutated.* += 1;
                    },
                    .sign_prologue_arg => if (s.kind == .mask and s.rd == 0 and s.a == 0) {
                        s = .{ .kind = .op, .next = s.next, .rd = 0, .a = 0, .signed = true };
                        self.mutated.* += 1;
                    },
                    .wrong_memchr_vec => if (s.kind == .op and s.width == 32 and
                        s.rd == regalloc_check.FP + 1 and s.a == regalloc_check.FP + 1 and s.b == regalloc_check.FP)
                    {
                        s.b = regalloc_check.FP + 2;
                        self.mutated.* += 1;
                    },
                }
                return s;
            }
        };
        witness: check.Witness = .{ .see = see },
        kind: MutKind,
        want: @FieldType(regalloc_check.Fault, "kind"),
        mutated: u32 = 0,
        refused: u32 = 0,
        passed: u32 = 0,

        fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            var fault: regalloc_check.Fault = .{};
            if (regalloc_check.For(Isa).run(
                arena.allocator(),
                in,
                .{ .isa = isa, .kind = self.kind, .mutated = &self.mutated },
                &fault,
            )) |_| {
                self.passed += 1;
            } else |_| if (fault.kind == self.want) {
                self.refused += 1;
            }
        }
    };

    // 1. Plain unsigned load8 mutated to `.signed = true` -> `.unsupported`.
    {
        var nm: ssa.Module = .{};
        defer nm.deinit(a);
        var sb = try ssa.SsaBuilder.init(a, "plain_load8", &.{.ptr}, .u64);
        defer sb.deinit();
        sb.switchToBlock(try sb.createBlock());
        try sb.ret(try sb.load8(try sb.param(0), 0));
        _ = try nm.addFunction(a, try sb.finish());
        var w = WitnessRunner{ .kind = .force_signed_load, .want = .unsupported };
        check.witness = &w.witness;
        defer check.witness = null;
        var out = try compileModule(a, &nm, .native);
        out.deinit(a);
        try t.expect(w.mutated > 0);
        try t.expectEqual([2]u32{ 1, 0 }, .{ w.refused, w.passed });
    }
    // 2. Folded load16+sext mutated to width 1 -> `.unsupported`.
    {
        var nm: ssa.Module = .{};
        defer nm.deinit(a);
        var sb = try ssa.SsaBuilder.init(a, "sext_load16", &.{.ptr}, .u64);
        defer sb.deinit();
        sb.switchToBlock(try sb.createBlock());
        try sb.ret(try sb.asr(
            try sb.shl(try sb.load16(try sb.param(0), 0), try sb.constU64(48)),
            try sb.constU64(48),
        ));
        _ = try nm.addFunction(a, try sb.finish());
        var w = WitnessRunner{ .kind = .shrink_signed_width, .want = .unsupported };
        check.witness = &w.witness;
        defer check.witness = null;
        var out = try compileModule(a, &nm, .native);
        out.deinit(a);
        try t.expect(w.mutated > 0);
        try t.expectEqual([2]u32{ 1, 0 }, .{ w.refused, w.passed });
    }
    // 3. Direct stack_alloc signed load displacement shifted by +1 byte inside the same object -> `.wrong_value`.
    {
        var nm: ssa.Module = .{};
        defer nm.deinit(a);
        var sb = try ssa.SsaBuilder.init(a, "sext_stack_disp", &.{}, .u64);
        defer sb.deinit();
        sb.switchToBlock(try sb.createBlock());
        const slot = try sb.stackAlloc(8, 8);
        try sb.store8(slot, try sb.constU64(0x80), 3);
        try sb.ret(try sb.asr(try sb.shl(try sb.load8(slot, 3), try sb.constU64(56)), try sb.constU64(56)));
        _ = try nm.addFunction(a, try sb.finish());
        var w = WitnessRunner{ .kind = .shift_stack_disp, .want = .wrong_value };
        check.witness = &w.witness;
        defer check.witness = null;
        var out = try compileModule(a, &nm, .native);
        out.deinit(a);
        try t.expect(w.mutated > 0);
        try t.expectEqual([2]u32{ 1, 0 }, .{ w.refused, w.passed });
    }
    // 4. Prologue sign-extension (`movsxd`) on an incoming argument -> `.wrong_value`.
    {
        var nm: ssa.Module = .{};
        defer nm.deinit(a);
        var sb = try ssa.SsaBuilder.init(a, "arg_sign_prologue", &.{.u16}, .u64);
        defer sb.deinit();
        sb.switchToBlock(try sb.createBlock());
        try sb.ret(try sb.param(0));
        _ = try nm.addFunction(a, try sb.finish());
        var w = WitnessRunner{ .kind = .sign_prologue_arg, .want = .wrong_value };
        check.witness = &w.witness;
        defer check.witness = null;
        var out = try compileModule(a, &nm, .native);
        out.deinit(a);
        try t.expect(w.mutated > 0);
        try t.expectEqual([2]u32{ 1, 0 }, .{ w.refused, w.passed });
    }
    // 5. AVX2 `memchr` reading unrelated vector register `ymm2` -> `.wrong_value`.
    {
        var nm: ssa.Module = .{};
        defer nm.deinit(a);
        var sb = try ssa.SsaBuilder.init(a, "memchr_bad_vec", &.{ .ptr, .u64, .u64 }, .u64);
        defer sb.deinit();
        sb.switchToBlock(try sb.createBlock());
        try sb.ret(try sb.memchr(try sb.param(0), try sb.param(1), try sb.param(2)));
        _ = try nm.addFunction(a, try sb.finish());
        var w = WitnessRunner{ .kind = .wrong_memchr_vec, .want = .wrong_value };
        check.witness = &w.witness;
        defer check.witness = null;
        var out = try compileModuleFor(a, &nm, .native, .{ .avx = true, .avx2 = true, .bmi1 = true });
        out.deinit(a);
        try t.expect(w.mutated > 0);
        try t.expectEqual([2]u32{ 1, 0 }, .{ w.refused, w.passed });
    }
}

test "x86 high-bit bt fusion covers bits 32/47/62/63 in branches, cmov selects, and booleans across SysV and Win64" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const bits = [_]u6{ 32, 47, 62, 63 };
    const bt_fn_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "bt_all", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hi = try b.createBlock();
        const lo = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const tv = try b.param(1);
        const fv = try b.param(2);
        // Branch on bit 63 (sign bit) != 0, with swapped operands (const on lhs of bit_and).
        const m63 = try b.constU64(@as(u64, 1) << 63);
        const c63 = try b.cmp(.cmp_ne, try b.bitAnd(m63, x), try b.constU64(0));
        try b.branch(c63, hi, lo);

        b.switchToBlock(hi);
        // Select on bit 47 == 0 (cmp_eq -> cmovae / JNC), plus boolean on bit 32 != 0.
        const c47 = try b.cmp(.cmp_eq, try b.bitAnd(x, try b.constU64(@as(u64, 1) << 47)), try b.constU64(0));
        const s47 = try b.select(.u64, c47, tv, fv);
        const c32 = try b.cmp(.cmp_ne, try b.bitAnd(x, try b.constU64(@as(u64, 1) << 32)), try b.constU64(0));
        try b.ret(try b.add(s47, c32));

        b.switchToBlock(lo);
        // Select on bit 62 != 0 (cmp_ne -> cmovb / JC), plus boolean on bit 32 == 0.
        const c62 = try b.cmp(.cmp_ne, try b.bitAnd(x, try b.constU64(@as(u64, 1) << 62)), try b.constU64(0));
        const s62 = try b.select(.u64, c62, tv, fv);
        const c32_eq = try b.cmp(.cmp_eq, try b.constU64(0), try b.bitAnd(x, try b.constU64(@as(u64, 1) << 32)));
        try b.ret(try b.add(s62, c32_eq));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]u32{ 0, ~@as(u32, 0) }) |withheld| {
            const prev = regalloc.withheld;
            regalloc.withheld = withheld;
            defer regalloc.withheld = prev;

            var cm = try compileModule(a, &m, mode);
            defer cm.deinit(a);
            if (withheld == 0) {
                const bytes = cm.functionBytes(bt_fn_id);
                const dec = check.Decoder{ .code = bytes };
                var bt_count: usize = 0;
                var movabs_count: usize = 0;
                var seen_bits: u64 = 0;
                var pos: u32 = 0;
                while (pos < bytes.len) {
                    const s = dec.decode(pos).?;
                    const ins = bytes[pos..s.next];
                    if (ins.len == 5 and (ins[0] & 0xf8) == 0x48 and ins[1] == 0x0f and ins[2] == 0xba and
                        (ins[3] & 0xf8) == 0xe0)
                    {
                        bt_count += 1;
                        seen_bits |= @as(u64, 1) << @intCast(ins[4]);
                    }
                    if (ins.len == 10 and (ins[0] & 0xf8) == 0x48 and (ins[1] & 0xf8) == 0xb8) {
                        movabs_count += 1;
                    }
                    pos = s.next;
                }
                try t.expectEqual(@as(usize, 5), bt_count);
                try t.expectEqual(@as(usize, 0), movabs_count);
                for (bits) |k| try t.expect((seen_bits & (@as(u64, 1) << k)) != 0);
            }

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &cm);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runBt = try arena.getFn(*const fn (u64, u64, u64) callconv(abi) u64, bt_fn_id);
                const cases = [_]u64{
                    0,
                    @as(u64, 1) << 31,
                    @as(u64, 1) << 32,
                    @as(u64, 1) << 47,
                    @as(u64, 1) << 62,
                    @as(u64, 1) << 63,
                    (@as(u64, 1) << 63) | (@as(u64, 1) << 32),
                    (@as(u64, 1) << 63) | (@as(u64, 1) << 47),
                    (@as(u64, 1) << 62) | (@as(u64, 1) << 32),
                    ~(@as(u64, 1) << 63),
                    ~(@as(u64, 1) << 47),
                    math.maxInt(u64),
                };
                for (cases) |xv| {
                    const expected: u64 = if ((xv & (@as(u64, 1) << 63)) != 0)
                        (if ((xv & (@as(u64, 1) << 47)) == 0) @as(u64, 100) else 200) +
                            @intFromBool((xv & (@as(u64, 1) << 32)) != 0)
                    else
                        (if ((xv & (@as(u64, 1) << 62)) != 0) @as(u64, 100) else 200) +
                            @intFromBool((xv & (@as(u64, 1) << 32)) == 0);
                    try t.expectEqual(expected, runBt(xv, 100, 200));
                }
            }
        }
    }
}

test "x86 AVX2 256-bit memchr vs SSE2 covers boundaries, vzeroupper CFG, live YMM, and SysV+Win64 JIT" {
    const t = testing;
    const a = t.allocator;
    const avx2_pair = @import("x86_64/avx2_pair.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const helper_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "memchr_helper", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(1)));
        break :blk try m.addFunction(a, try b.finish());
    };

    const scan_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "memchr_scan", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.memchr(try b.param(0), try b.param(1), try b.param(2)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // Multi-block function with early return + call after memchr: CFG-aware vzeroupper must guard every exit/call.
    const cfg_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "memchr_cfg", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const early = try b.createBlock();
        const body = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const c = try b.param(1);
        const n = try b.param(2);
        try b.branch(try b.cmp(.cmp_eq, n, try b.constU64(0)), early, body);
        b.switchToBlock(early);
        try b.ret(try b.constU64(math.maxInt(u64)));
        b.switchToBlock(body);
        const pos = try b.memchr(p, c, n);
        const bumped = try b.call(helper_id, .u64, &.{pos});
        try b.ret(try b.sub(bumped, try b.constU64(1)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // Function keeping a paired 256-bit YMM vector live across `memchr` and storing it afterward.
    const live_ymm_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "memchr_live_ymm", &.{ .ptr, .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        const hay = try b.param(2);
        const len = try b.param(3);
        const v0 = try b.load128(.u64x2, src, 0);
        const v1 = try b.load128(.u64x2, src, 16);
        const found = try b.memchr(hay, try b.constU64(0xfe), len);
        try b.store128(dst, v0, 0);
        try b.store128(dst, v1, 16);
        try b.ret(found);
        break :blk try m.addFunction(a, try b.finish());
    };

    const sse2_cpu: CpuFeatures = .{};
    const avx2_nobmi_cpu: CpuFeatures = .{ .avx = true, .avx2 = true };
    const avx2_bmi_cpu: CpuFeatures = .{ .avx = true, .avx2 = true, .bmi1 = true };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var cm_sse2 = try compileModuleFor(a, &m, mode, sse2_cpu);
        defer cm_sse2.deinit(a);
        var cm_avx2_nobmi = try compileModuleFor(a, &m, mode, avx2_nobmi_cpu);
        defer cm_avx2_nobmi.deinit(a);
        var cm_avx2 = try compileModuleFor(a, &m, mode, avx2_bmi_cpu);
        defer cm_avx2.deinit(a);

        // SSE2 path must remain 128-bit with zero vzeroupper.
        const sse_stats = avx2_pair.inspectAvx2(cm_sse2.functionBytes(scan_id));
        try t.expectEqual(@as(usize, 0), sse_stats.vex_l1_total);
        try t.expectEqual(@as(usize, 0), sse_stats.vzeroupper);
        try t.expect(mem.indexOf(u8, cm_sse2.functionBytes(scan_id), "\x66\x0f\x74\xc8") != null);

        // AVX2 path must emit 256-bit vpbroadcastb + vmovdqu + vpcmpeqb + vpmovmskb + tzcnt + CFG-clean vzeroupper.
        const avx_bytes = cm_avx2.functionBytes(scan_id);
        const avx_stats = avx2_pair.inspectAvx2(avx_bytes);
        try t.expect(avx_stats.vpbroadcast >= 1);
        try t.expect(avx_stats.loads_256 >= 1);
        try t.expect(avx_stats.vzeroupper >= 1);
        try t.expect(avx_stats.vzeroupper_before_all_exits);
        try t.expect(mem.indexOf(u8, avx_bytes, "\xc4\xe2\x7d\x78\xc0") != null);
        try t.expect(mem.indexOf(u8, avx_bytes, "\xc5\xfe\x6f\x0c\x01") != null);
        try t.expect(mem.indexOf(u8, avx_bytes, "\xc5\xf5\x74\xc8") != null);
        try t.expect(mem.indexOf(u8, avx_bytes, "\xc5\xfd\xd7\xd1") != null);
        try t.expect(mem.indexOf(u8, avx_bytes, "\xf3\x0f\xbc\xd2") != null);

        // AVX2 without BMI1 must emit bsf edx, edx (not tzcnt).
        const nobmi_bytes = cm_avx2_nobmi.functionBytes(scan_id);
        try t.expect(mem.indexOf(u8, nobmi_bytes, "\xf3\x0f\xbc\xd2") == null);
        try t.expect(mem.indexOf(u8, nobmi_bytes, "\x0f\xbc\xd2") != null);

        // CFG-aware inspector proves only the dirty call site emits vzeroupper (early scalar exit and post-call ret
        // emit 0), while every exit/call remains vzeroupper-clean.
        const cfg_stats = avx2_pair.inspectAvx2(cm_avx2.functionBytes(cfg_id));
        try t.expectEqual(@as(usize, 1), cfg_stats.vzeroupper);
        try t.expect(cfg_stats.vzeroupper_before_all_exits);
        const ymm_stats = avx2_pair.inspectAvx2(cm_avx2.functionBytes(live_ymm_id));
        try t.expect(ymm_stats.loads_256 >= 2);
        try t.expect(ymm_stats.stores_256 >= 1);
        try t.expect(ymm_stats.vzeroupper_before_all_exits);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            const host_cpu = CpuFeatures.native();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const targets = [_]struct { cm: *const CompiledModule, runnable: bool }{
                .{ .cm = &cm_sse2, .runnable = true },
                .{ .cm = &cm_avx2_nobmi, .runnable = host_cpu.avx and host_cpu.avx2 },
                .{ .cm = &cm_avx2, .runnable = host_cpu.avx and host_cpu.avx2 and host_cpu.bmi1 },
            };
            var buf: [1024]u8 = @splat(0x2a);
            const lens = [_]usize{ 0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 256, 1024 };
            for (targets) |tgt| {
                if (!tgt.runnable) continue;
                var arena = try @import("jit.zig").JitArena.load(a, tgt.cm);
                defer arena.deinit();
                const runScan = try arena.getFn(*const fn ([*]const u8, u64, u64) callconv(abi) u64, scan_id);
                const runCfg = try arena.getFn(*const fn ([*]const u8, u64, u64) callconv(abi) u64, cfg_id);
                const runLiveYmm = try arena.getFn(
                    *const fn ([*]const u64, [*]u64, [*]const u8, u64) callconv(abi) u64,
                    live_ymm_id,
                );
                const needle: u64 = 0xdead_beef_0000_00fe;
                for (lens) |len| {
                    try t.expectEqual(math.maxInt(u64), runScan(&buf, needle, len));
                    try t.expectEqual(math.maxInt(u64), runCfg(&buf, needle, len));
                    if (len == 0) continue;
                    const spots = [_]usize{ 0, 15, 16, 31, 32, len - 1 };
                    for (spots) |spot| {
                        if (spot >= len) continue;
                        buf[spot] = 0xfe;
                        try t.expectEqual(@as(u64, spot), runScan(&buf, needle, len));
                        try t.expectEqual(@as(u64, spot), runCfg(&buf, needle, len));
                        buf[spot] = 0x2a;
                    }
                }
                // Earliest match with multiple hits in one 32-byte vector and across consecutive vectors.
                buf[3] = 0xfe;
                buf[27] = 0xfe;
                buf[70] = 0xfe;
                try t.expectEqual(@as(u64, 3), runScan(&buf, needle, 128));
                buf[3] = 0x2a;
                try t.expectEqual(@as(u64, 27), runScan(&buf, needle, 128));
                buf[27] = 0x2a;
                try t.expectEqual(@as(u64, 70), runScan(&buf, needle, 128));
                // Live 256-bit YMM survives across 128-byte AVX2 memchr intact.
                const src_v = [_]u64{
                    0x1111_2222_3333_4444,
                    0x5555_6666_7777_8888,
                    0x9999_aaaa_bbbb_cccc,
                    0xdddd_eeee_ffff_0123,
                };
                var dst_v: [4]u64 = @splat(0);
                try t.expectEqual(@as(u64, 70), runLiveYmm(&src_v, &dst_v, &buf, 128));
                try t.expectEqualSlices(u64, &src_v, &dst_v);
                buf[70] = 0x2a;
            }
        }
    }
}

test "x86 tiny constant-length memchr emits compact scalar code without SIMD or vzeroupper" {
    const t = testing;
    const a = t.allocator;
    const avx2_pair = @import("x86_64/avx2_pair.zig");
    const lens = [_]u64{ 0, 1, 5, 15, 16, 32, 64 };
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var ids: [lens.len]u32 = undefined;
    for (lens, 0..) |len, i| {
        var b = try ssa.SsaBuilder.init(a, "const_memchr", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.memchr(try b.param(0), try b.param(1), try b.constU64(len)));
        ids[i] = try m.addFunction(a, try b.finish());
    }

    const cpus = [_]CpuFeatures{
        .{},
        .{ .avx = true, .avx2 = true, .bmi1 = true },
        .{ .avx = true, .avx2 = true, .bmi1 = true, .avx512f = true, .avx512bw = true },
    };
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for (cpus) |cpu| {
            var img = try compileModuleFor(a, &m, mode, cpu);
            defer img.deinit(a);

            // `len = 0, 1, 5, 15` must emit zero 256/512-bit ops, zero vzeroupper, and stay compact.
            for (0..4) |i| {
                const bytes = img.functionBytes(ids[i]);
                const st = avx2_pair.inspectAvx2(bytes);
                try t.expectEqual(@as(usize, 0), st.vpbroadcast);
                try t.expectEqual(@as(usize, 0), st.vpbroadcast_512);
                try t.expectEqual(@as(usize, 0), st.vzeroupper);
                try t.expect(bytes.len <= 64);
            }
            // `len = 16` must stay 128-bit (zero YMM/ZMM, zero vzeroupper).
            {
                const st = avx2_pair.inspectAvx2(img.functionBytes(ids[4]));
                try t.expectEqual(@as(usize, 0), st.vpbroadcast);
                try t.expectEqual(@as(usize, 0), st.vpbroadcast_512);
                try t.expectEqual(@as(usize, 0), st.vzeroupper);
            }
            // `len = 32` must skip the 64-byte ZMM loop even on AVX-512.
            if (cpu.avx512f and cpu.avx512bw) {
                const st32 = avx2_pair.inspectAvx2(img.functionBytes(ids[5]));
                try t.expectEqual(@as(usize, 0), st32.vpbroadcast_512);
                const st64 = avx2_pair.inspectAvx2(img.functionBytes(ids[6]));
                try t.expect(st64.vpbroadcast_512 >= 1);
            }

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                const host_cpu = CpuFeatures.native();
                const runnable = (!cpu.avx2 or (host_cpu.avx and host_cpu.avx2)) and
                    (!cpu.bmi1 or host_cpu.bmi1) and
                    (!cpu.avx512f or (host_cpu.avx512f and host_cpu.avx512bw));
                if (!runnable) continue;
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var arena = try @import("jit.zig").JitArena.load(a, &img);
                defer arena.deinit();
                var buf: [64]u8 = @splat(0x33);
                for (lens, 0..) |len, i| {
                    const f = try arena.getFn(*const fn ([*]const u8, u64) callconv(abi) u64, ids[i]);
                    try t.expectEqual(math.maxInt(u64), f(&buf, 0x55));
                    for (0..@intCast(len)) |pos| {
                        buf[pos] = 0x55;
                        try t.expectEqual(@as(u64, pos), f(&buf, 0x55));
                        buf[pos] = 0x33;
                    }
                }
            }
        }
    }
}

test "x86 CFG-scoped vzeroupper emits zero on hot scalar path and guards cold vector path and loop back-edges" {
    const t = testing;
    const a = t.allocator;
    const avx2_pair = @import("x86_64/avx2_pair.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const helper_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "vzero_helper", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(3)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // Hot scalar path with 3 calls across 2 blocks, cold 256/512-bit memchr path with 2 consecutive calls + ret.
    // Only the first call on the cold vector path needs vzeroupper (total == 1 across the entire function).
    const hot_cold_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "hot_scalar_cold_memchr", &.{ .u64, .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const scalar_a = try b.createBlock();
        const scalar_b = try b.createBlock();
        const cold_vec = try b.createBlock();
        b.switchToBlock(entry);
        const flag = try b.param(0);
        const p = try b.param(1);
        const c = try b.param(2);
        const n = try b.param(3);
        try b.branch(try b.cmp(.cmp_eq, flag, try b.constU64(0)), scalar_a, cold_vec);
        b.switchToBlock(scalar_a);
        const s1 = try b.call(helper_id, .u64, &.{n});
        const s2 = try b.call(helper_id, .u64, &.{s1});
        try b.jump(scalar_b);
        b.switchToBlock(scalar_b);
        const s3 = try b.call(helper_id, .u64, &.{s2});
        try b.ret(s3);
        b.switchToBlock(cold_vec);
        const pos = try b.memchr(p, c, n);
        const c1 = try b.call(helper_id, .u64, &.{pos});
        const c2 = try b.call(helper_id, .u64, &.{c1});
        try b.ret(c2);
        break :blk try m.addFunction(a, try b.finish());
    };

    // Loop back-edge test: cold memchr in loop body jumps back to header, which exits to a scalar block that calls
    // helper and returns. Forward CFG dataflow must propagate dirty across the back-edge into the exit block.
    const loop_dirty_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "loop_backedge_dirty", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const c = try b.param(1);
        const n = try b.param(2);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.writeVar(1, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(2)), body, exit);
        b.switchToBlock(body);
        const found = try b.memchr(p, c, n);
        try b.writeVar(1, body, try b.add(acc, found));
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        const out = try b.call(helper_id, .u64, &.{acc});
        try b.ret(out);
        break :blk try m.addFunction(a, try b.finish());
    };

    const cpus = [_]CpuFeatures{
        .{ .avx = true, .avx2 = true, .bmi1 = true },
        .{
            .avx = true,
            .avx2 = true,
            .bmi1 = true,
            .avx512f = true,
            .avx512bw = true,
            .avx512dq = true,
            .avx512vl = true,
        },
    };
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for (cpus) |cpu| {
            var cm = try compileModuleFor(a, &m, mode, cpu);
            defer cm.deinit(a);

            // Exactly 1 vzeroupper in the entire function (before the first cold call), 0 on the 3-call hot scalar
            // path, 0 before the second consecutive cold call, 0 before either ret.
            const hc_bytes = cm.functionBytes(hot_cold_id);
            const hc_stats = avx2_pair.inspectAvx2(hc_bytes);
            try t.expectEqual(@as(usize, 1), hc_stats.vzeroupper);
            try t.expect(hc_stats.vzeroupper_before_all_exits);
            // Verify that the single vzeroupper lies strictly AFTER the first wide vector instruction (cold block),
            // confirming the hot scalar blocks contain zero vzeroupper instructions.
            const vzero_pos = mem.indexOf(u8, hc_bytes, "\xc5\xf8\x77").?;
            const first_call = mem.indexOfScalar(u8, hc_bytes, 0xe8).?;
            try t.expect(first_call < vzero_pos);

            // Loop back-edge dirty propagation: exactly 1 vzeroupper before exit's call, 0 before ret, CFG-clean.
            const loop_stats = avx2_pair.inspectAvx2(cm.functionBytes(loop_dirty_id));
            try t.expectEqual(@as(usize, 1), loop_stats.vzeroupper);
            try t.expect(loop_stats.vzeroupper_before_all_exits);

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                const h = CpuFeatures.native();
                const runnable = (!cpu.avx2 or (h.avx and h.avx2 and h.bmi1)) and
                    (!cpu.avx512f or (h.avx512f and h.avx512bw and h.avx512dq and h.avx512vl));
                if (runnable) {
                    const abi: lang.CallingConvention = if (mode == .native)
                        .{ .x86_64_sysv = .{} }
                    else
                        .{ .x86_64_win = .{} };
                    var arena = try @import("jit.zig").JitArena.load(a, &cm);
                    defer arena.deinit();
                    const runHc = try arena.getFn(
                        *const fn (u64, [*]const u8, u64, u64) callconv(abi) u64,
                        hot_cold_id,
                    );
                    const runLoop = try arena.getFn(*const fn ([*]const u8, u64, u64) callconv(abi) u64, loop_dirty_id);
                    var buf: [128]u8 = @splat(0x11);
                    buf[73] = 0x7a;
                    try t.expectEqual(@as(u64, 128 + 9), runHc(0, &buf, 0x7a, 128));
                    try t.expectEqual(@as(u64, 73 + 6), runHc(1, &buf, 0x7a, 128));
                    try t.expectEqual(@as(u64, 73 * 2 + 3), runLoop(&buf, 0x7a, 128));
                }
            }
        }
    }
}

test "x86 AVX-512 64-byte memchr covers boundaries, fallbacks, opmask verifier, live ZMM, and SysV+Win64 JIT" {
    const t = testing;
    const a = t.allocator;
    const avx2_pair = @import("x86_64/avx2_pair.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const scan_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "memchr512_scan", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.memchr(try b.param(0), try b.param(1), try b.param(2)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // Live 512-bit ZMM (4x v128) across 64-byte AVX-512 memchr.
    const live_zmm_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "memchr512_live_zmm", &.{ .ptr, .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        const hay = try b.param(2);
        const len = try b.param(3);
        var v: [4]ssa.ValueId = undefined;
        for (0..4) |k| v[k] = try b.load128(.u64x2, src, @intCast(k * 16));
        const found = try b.memchr(hay, try b.constU64(0xfe), len);
        for (0..4) |k| try b.store128(dst, v[k], @intCast(k * 16));
        try b.ret(found);
        break :blk try m.addFunction(a, try b.finish());
    };

    const avx512_bmi: CpuFeatures = .{
        .avx = true,
        .avx2 = true,
        .bmi1 = true,
        .avx512f = true,
        .avx512bw = true,
        .avx512dq = true,
        .avx512vl = true,
    };
    const avx512_nobmi: CpuFeatures = .{
        .avx = true,
        .avx2 = true,
        .avx512f = true,
        .avx512bw = true,
        .avx512dq = true,
        .avx512vl = true,
    };
    const avx512_no_avx2: CpuFeatures = .{
        .avx = true,
        .bmi1 = true,
        .avx512f = true,
        .avx512bw = true,
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var cm_bmi = try compileModuleFor(a, &m, mode, avx512_bmi);
        defer cm_bmi.deinit(a);
        var cm_nobmi = try compileModuleFor(a, &m, mode, avx512_nobmi);
        defer cm_nobmi.deinit(a);
        var cm_noavx2 = try compileModuleFor(a, &m, mode, avx512_no_avx2);
        defer cm_noavx2.deinit(a);

        // Verify exact EVEX.512 + opmask encodings:
        // vpbroadcastb zmm0, r10d; vmovdqu8 zmm1, [rcx+rax]; vpcmpeqb k1, zmm1, zmm0; kmovq rdx, k1; tzcnt rdx, rdx
        const bytes = cm_bmi.functionBytes(scan_id);
        const stats = avx2_pair.inspectAvx2(bytes);
        try t.expect(stats.loads_512 >= 1);
        try t.expect(stats.vpbroadcast_512 >= 1);
        try t.expect(stats.vpcmpeqb_k_512 >= 1);
        try t.expect(stats.kmovq >= 1);
        try t.expect(stats.loads_256 >= 1); // 32B AVX2 fallback present
        try t.expect(stats.vzeroupper >= 1);
        try t.expect(stats.vzeroupper_before_all_exits);
        try t.expect(mem.indexOf(u8, bytes, "\x62\xd2\x7d\x48\x7a\xc2") != null);
        try t.expect(mem.indexOf(u8, bytes, "\x62\xf1\x7f\x48\x6f\x0c\x01") != null);
        try t.expect(mem.indexOf(u8, bytes, "\x62\xf1\x75\x48\x74\xc8") != null);
        try t.expect(mem.indexOf(u8, bytes, "\xc4\xe1\xfb\x93\xd1") != null);
        try t.expect(mem.indexOf(u8, bytes, "\xf3\x48\x0f\xbc\xd2") != null);

        // Without BMI1: 64-bit bsf rdx, rdx instead of tzcnt rdx, rdx.
        const nobmi_bytes = cm_nobmi.functionBytes(scan_id);
        try t.expect(mem.indexOf(u8, nobmi_bytes, "\xf3\x48\x0f\xbc\xd2") == null);
        try t.expect(mem.indexOf(u8, nobmi_bytes, "\x48\x0f\xbc\xd2") != null);

        // Without AVX2: still emits 64B AVX-512 loop, skips 32B AVX2 loop, falls back to 16B SSE2/VEX.128.
        const noavx2_stats = avx2_pair.inspectAvx2(cm_noavx2.functionBytes(scan_id));
        try t.expect(noavx2_stats.loads_512 >= 1);
        try t.expectEqual(@as(usize, 0), noavx2_stats.loads_256);
        try t.expect(noavx2_stats.vzeroupper_before_all_exits);

        // Live 512-bit ZMM survives across 64-byte memchr.
        const zmm_stats = avx2_pair.inspectAvx2(cm_bmi.functionBytes(live_zmm_id));
        try t.expect(zmm_stats.loads_512 >= 2);
        try t.expect(zmm_stats.stores_512 >= 1);
        try t.expect(zmm_stats.vzeroupper_before_all_exits);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            const h = CpuFeatures.native();
            if (h.avx and h.avx512f and h.avx512bw) {
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const targets = [_]struct { cm: *const CompiledModule, runnable: bool }{
                    .{ .cm = &cm_nobmi, .runnable = h.avx2 and h.avx512dq and h.avx512vl },
                    .{ .cm = &cm_bmi, .runnable = h.avx2 and h.bmi1 and h.avx512dq and h.avx512vl },
                    .{ .cm = &cm_noavx2, .runnable = h.bmi1 },
                };
                var buf: [1024]u8 = @splat(0x2a);
                const lens = [_]usize{ 0, 1, 15, 16, 17, 31, 32, 33, 47, 48, 49, 63, 64, 65, 127, 128, 129, 256, 1024 };
                for (targets) |tgt| {
                    if (!tgt.runnable) continue;
                    var arena = try @import("jit.zig").JitArena.load(a, tgt.cm);
                    defer arena.deinit();
                    const runScan = try arena.getFn(*const fn ([*]const u8, u64, u64) callconv(abi) u64, scan_id);
                    const runLive = try arena.getFn(
                        *const fn ([*]const u64, [*]u64, [*]const u8, u64) callconv(abi) u64,
                        live_zmm_id,
                    );
                    const needle: u64 = 0xfeed_face_0000_00fe;
                    for (lens) |len| {
                        try t.expectEqual(math.maxInt(u64), runScan(&buf, needle, len));
                        if (len == 0) continue;
                        const spots = [_]usize{ 0, 15, 16, 31, 32, 47, 48, 49, 63, 64, 65, 127, len - 1 };
                        for (spots) |spot| {
                            if (spot >= len) continue;
                            buf[spot] = 0xfe;
                            try t.expectEqual(@as(u64, spot), runScan(&buf, needle, len));
                            buf[spot] = 0x2a;
                        }
                    }
                    // Multi-hit earliest match across 64-byte lane boundaries (bytes 3, 61, 64, 130).
                    buf[3] = 0xfe;
                    buf[61] = 0xfe;
                    buf[64] = 0xfe;
                    buf[130] = 0xfe;
                    try t.expectEqual(@as(u64, 3), runScan(&buf, needle, 256));
                    buf[3] = 0x2a;
                    try t.expectEqual(@as(u64, 61), runScan(&buf, needle, 256));
                    buf[61] = 0x2a;
                    try t.expectEqual(@as(u64, 64), runScan(&buf, needle, 256));
                    buf[64] = 0x2a;
                    try t.expectEqual(@as(u64, 130), runScan(&buf, needle, 256));
                    const src_z = [_]u64{
                        0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0x9999_aaaa_bbbb_cccc, 0xdddd_eeee_ffff_0123,
                        0x0102_0304_0506_0708, 0xfedc_ba98_7654_3210, 0xaaaa_5555_aaaa_5555, 0x7777_8888_9999_0000,
                    };
                    var dst_z: [8]u64 = @splat(0);
                    try t.expectEqual(@as(u64, 130), runLive(&src_z, &dst_z, &buf, 256));
                    try t.expectEqualSlices(u64, &src_z, &dst_z);
                    buf[130] = 0x2a;
                }
            }
        }
    }

    // Negative verifier witness tests: (a) mutating `kmovq rdx, k1` to read unwritten `k2`, and
    // (b) downgrading `vpcmpeqb k1, zmm1, zmm0` (L'L=2) to YMM (L'L=1) before `kmovq rdx, k1` must fail.
    {
        const checker = regalloc_check;
        const decode = check;
        const MutateKmask = struct {
            witness: decode.Witness = .{ .see = run },
            a: Allocator,
            checked_unwritten: bool = false,
            checked_narrow_mask: bool = false,

            fn run(w: *decode.Witness, in: checker.Input, isa: decode.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(self.a);
                defer arena.deinit();
                const tmp = arena.allocator();
                if (mem.indexOf(u8, isa.code, "\xc4\xe1\xfb\x93\xd1")) |at| {
                    const mutated = tmp.dupe(u8, isa.code) catch unreachable;
                    mutated[at + 4] = 0xd2; // kmovq rdx, k2 (unwritten opmask)
                    const err = checker.For(decode.Decoder).prove(tmp, in, .{ .code = mutated });
                    if (err) |_| unreachable else |e| assert(e == error.WrongAllocation);
                    self.checked_unwritten = true;
                }
                if (mem.indexOf(u8, isa.code, "\x62\xf1\x75\x48\x74\xc8")) |at| {
                    const mutated = tmp.dupe(u8, isa.code) catch unreachable;
                    mutated[at + 3] = 0x28; // vpcmpeqb k1, ymm1, ymm0 (32B mask feeding 64-bit kmovq)
                    const err = checker.For(decode.Decoder).prove(tmp, in, .{ .code = mutated });
                    if (err) |_| unreachable else |e| assert(e == error.WrongAllocation);
                    self.checked_narrow_mask = true;
                }
            }
        };
        var mw = MutateKmask{ .a = a };
        decode.witness = &mw.witness;
        defer decode.witness = null;
        var cm = try compileModuleFor(a, &m, .native, avx512_bmi);
        defer cm.deinit(a);
        try t.expect(mw.checked_unwritten);
        try t.expect(mw.checked_narrow_mask);
    }
}

test "x86 zero-extend bit_and lowers 0xff, 0xffff, and 0xffffffff to single movzx/mov32 across registers" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Live inputs across low + extended registers (rdi, rsi, rdx, rcx, r8, r9, rbx, r12..r15):
    //    both operand orders, dst != src and dst == src, and non-matching masks (0x100, 0x1_0000_0000).
    const zext_multi_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "zext_multi", &.{ .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        var p: [6]u32 = undefined;
        for (0..6) |k| p[k] = try b.param(@intCast(k));
        const m8 = try b.constU64(0xff);
        const m16 = try b.constU64(0xffff);
        const m32 = try b.constU64(0xffff_ffff);
        // Both operand orders, keeping p[0..5] live afterward so dst != src for most operations.
        const a0 = try b.bitAnd(p[0], m8);
        const a1 = try b.bitAnd(m8, p[1]); // rsi -> REX 0x40/0x44 required!
        const a2 = try b.bitAnd(p[2], m16);
        const a3 = try b.bitAnd(m16, p[3]);
        const a4 = try b.bitAnd(p[4], m32); // r8
        const a5 = try b.bitAnd(m32, p[5]); // r9
        // Extra masks after preserving original p[0..5] to force callee-saved regs (rbx, r12..r15).
        const s0 = try b.add(a0, a1);
        const s1 = try b.add(a2, a3);
        const s2 = try b.add(a4, a5);
        const keep = try b.add(try b.add(p[0], p[1]), try b.add(try b.add(p[2], p[3]), try b.add(p[4], p[5])));
        // In-place (single-use) masks where dst can equal src.
        const k8 = try b.bitAnd(keep, m8);
        const k16 = try b.bitAnd(try b.add(s0, s1), m16);
        const k32 = try b.bitAnd(try b.add(s2, keep), m32);
        try b.ret(try b.add(try b.add(k8, k16), try b.add(k32, try b.add(s0, try b.add(s1, s2)))));
        break :blk try m.addFunction(a, try b.finish());
    };
    // 2. Negative control: masks that are NOT 0xff / 0xffff / 0xffff_ffff must still emit ordinary `and`.
    const zext_neg_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "zext_neg", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const n1 = try b.bitAnd(x, try b.constU64(0x100));
        const n2 = try b.bitAnd(y, try b.constU64(0x1_0000_0000));
        const n3 = try b.bitAnd(x, try b.constU64(0xfe));
        const n4 = try b.bitAnd(try b.constU64(0x1234_5678_9abc), try b.constU64(0xff));
        try b.ret(try b.add(try b.add(n1, n2), try b.add(n3, n4)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // Direct encoding spot-checks for enc.movzx8 / enc.movzx16 across sil/dil/bpl/r8..r15.
    {
        var raw: ArrayListUnmanaged(u8) = .empty;
        defer raw.deinit(a);
        try enc.movzx8(&raw, a, .rax, .rsi); // must emit REX 0x40 -> 40 0f b6 c6
        try t.expectEqualSlices(u8, &.{ 0x40, 0x0f, 0xb6, 0xc6 }, raw.items);
        raw.clearRetainingCapacity();
        try enc.movzx8(&raw, a, .rax, .rdi); // 40 0f b6 c7
        try t.expectEqualSlices(u8, &.{ 0x40, 0x0f, 0xb6, 0xc7 }, raw.items);
        raw.clearRetainingCapacity();
        try enc.movzx8(&raw, a, .rax, .rbp); // 40 0f b6 c5
        try t.expectEqualSlices(u8, &.{ 0x40, 0x0f, 0xb6, 0xc5 }, raw.items);
        raw.clearRetainingCapacity();
        try enc.movzx8(&raw, a, .rax, .rsp); // 40 0f b6 c4 (spl, not ah)
        try t.expectEqualSlices(u8, &.{ 0x40, 0x0f, 0xb6, 0xc4 }, raw.items);
        raw.clearRetainingCapacity();
        try enc.movzx8(&raw, a, .rdi, .rax); // low src rax needs no REX -> 0f b6 f8
        try t.expectEqualSlices(u8, &.{ 0x0f, 0xb6, 0xf8 }, raw.items);
        raw.clearRetainingCapacity();
        try enc.movzx8(&raw, a, .r8, .rsi); // REX.R suffices for sil -> 44 0f b6 c6
        try t.expectEqualSlices(u8, &.{ 0x44, 0x0f, 0xb6, 0xc6 }, raw.items);
        raw.clearRetainingCapacity();
        try enc.movzx8(&raw, a, .r12, .r15); // 45 0f b6 e7
        try t.expectEqualSlices(u8, &.{ 0x45, 0x0f, 0xb6, 0xe7 }, raw.items);
        raw.clearRetainingCapacity();
        try enc.movzx16(&raw, a, .rax, .rsi); // 0f b7 c6
        try t.expectEqualSlices(u8, &.{ 0x0f, 0xb7, 0xc6 }, raw.items);
        raw.clearRetainingCapacity();
        try enc.movzx16(&raw, a, .r8, .r15); // 45 0f b7 c7
        try t.expectEqualSlices(u8, &.{ 0x45, 0x0f, 0xb7, 0xc7 }, raw.items);
    }

    // 3. Dedicated single-use in-place `mov r32, r32` (`dst == src`) clearing nonzero upper 32 bits.
    const zext32_inplace_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "zext32_inplace", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const z = try b.bitAnd(x, try b.constU64(0xffff_ffff));
        try b.ret(z);
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]u32{ 0, ~@as(u32, 0) }) |withheld| {
            const prev = regalloc.withheld;
            regalloc.withheld = withheld;
            defer regalloc.withheld = prev;

            var cm = try compileModule(a, &m, mode);
            defer cm.deinit(a);
            if (withheld == 0) {
                const bytes = cm.functionBytes(zext_multi_id);
                const dec = check.Decoder{ .code = bytes };
                var k8: usize = 0;
                var k16: usize = 0;
                var k32: usize = 0;
                var pos: u32 = 0;
                while (pos < bytes.len) {
                    const s = dec.decode(pos).?;
                    if (s.kind == .mask) {
                        if (s.keep == 0xff) k8 += 1;
                        if (s.keep == 0xffff) k16 += 1;
                        if (s.keep == 0xffff_ffff) k32 += 1;
                    }
                    pos = s.next;
                }
                try t.expectEqual(@as(usize, 3), k8);
                try t.expectEqual(@as(usize, 3), k16);
                // `k32 = (s2 + keep) & 0xffff_ffff` now folds into a single 32-bit `add`, leaving 2 standalone `mov32`s.
                try t.expectEqual(@as(usize, 2), k32);
                // Never materialize 0xffffffff into r10d.
                try t.expectEqual(@as(usize, 0), mem.count(u8, bytes, "\x41\xba\xff\xff\xff\xff"));

                // Dedicated in-place 32-bit zero-extension (`mov r32, r32`, `rd == a`) must survive peephole.
                const inp_bytes = cm.functionBytes(zext32_inplace_id);
                const inp_dec = check.Decoder{ .code = inp_bytes };
                var saw_inplace_32 = false;
                pos = 0;
                while (pos < inp_bytes.len) {
                    const s = inp_dec.decode(pos).?;
                    if (s.kind == .mask and s.keep == 0xffff_ffff and s.rd == s.a) saw_inplace_32 = true;
                    pos = s.next;
                }
                try t.expect(saw_inplace_32);

                // Negative control must emit zero `.mask` instructions.
                const neg_bytes = cm.functionBytes(zext_neg_id);
                const neg_dec = check.Decoder{ .code = neg_bytes };
                var neg_masks: usize = 0;
                pos = 0;
                while (pos < neg_bytes.len) {
                    const s = neg_dec.decode(pos).?;
                    if (s.kind == .mask) neg_masks += 1;
                    pos = s.next;
                }
                try t.expectEqual(@as(usize, 0), neg_masks);
            }
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &cm);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const runMulti = try arena.getFn(
                    *const fn (u64, u64, u64, u64, u64, u64) callconv(abi) u64,
                    zext_multi_id,
                );
                const runNeg = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, zext_neg_id);
                const runInplace32 = try arena.getFn(*const fn (u64) callconv(abi) u64, zext32_inplace_id);
                try t.expectEqual(@as(u64, 0x1234_5678), runInplace32(0xdead_beef_1234_5678));
                try t.expectEqual(@as(u64, 0xffff_ffff), runInplace32(0xffff_ffff_ffff_ffff));
                try t.expectEqual(@as(u64, 0), runInplace32(0x8000_0000_0000_0000));
                // Distinct high bytes (e.g. 0xde vs 0x42) catch any missing REX on sil/dil/bpl.
                const cases = [_][6]u64{
                    .{
                        0x1122_3344_5566_7788, 0x99aa_bbcc_ddee_ff42,
                        0xdead_beef_cafe_babe, 0x0123_4567_89ab_cdef,
                        0xfedc_ba98_7654_3210, 0x8000_0000_ffff_ffff,
                    },
                    .{
                        0xffff_ffff_ffff_ffff, 0x0000_0000_0000_ab01,
                        0x8000_0000_0001_0002, 0x7fff_ffff_ffff_8000,
                        0x1000_0000_0000_0001, 0xffff_ffff_0000_0000,
                    },
                    .{ 0, 0, 0, 0, 0, 0 },
                };
                for (cases) |c_in| {
                    const a0 = c_in[0] & 0xff;
                    const a1 = c_in[1] & 0xff;
                    const a2 = c_in[2] & 0xffff;
                    const a3 = c_in[3] & 0xffff;
                    const a4 = c_in[4] & 0xffff_ffff;
                    const a5 = c_in[5] & 0xffff_ffff;
                    const s0 = a0 +% a1;
                    const s1 = a2 +% a3;
                    const s2 = a4 +% a5;
                    const keep = c_in[0] +% c_in[1] +% c_in[2] +% c_in[3] +% c_in[4] +% c_in[5];
                    const want = (keep & 0xff) +% ((s0 +% s1) & 0xffff) +% ((s2 +% keep) & 0xffff_ffff) +%
                        s0 +% s1 +% s2;
                    try t.expectEqual(want, runMulti(c_in[0], c_in[1], c_in[2], c_in[3], c_in[4], c_in[5]));
                }
                const x_v: u64 = 0x1234_5678_9abc_d1ff;
                const y_v: u64 = 0x0000_0003_ffff_ffff;
                try t.expectEqual((x_v & 0x100) +% (y_v & 0x1_0000_0000) +% (x_v & 0xfe) +% 0xbc, runNeg(x_v, y_v));
            }
        }
    }
}

test "x86 direct RIP-relative LEA/load writes straight into low and extended GPRs without rax bounce" {
    const t = testing;
    const a = t.allocator;

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        try m.globals.appendSlice(a, &.{
            0x11, 0, 0, 0, 0, 0, 0, 0,
            0x22, 0, 0, 0, 0, 0, 0, 0,
            0x33, 0, 0, 0, 0, 0, 0, 0,
            0x44, 0, 0, 0, 0, 0, 0, 0,
        });
        const str0 = try m.addRodata(a, "alpha!");
        const str1 = try m.addRodata(a, "omega!");
        const helper_addr: usize = if (comptime @import("builtin").cpu.arch == .x86_64) blk: {
            const Helper = struct {
                fn targetSysv(x: u64) callconv(.{ .x86_64_sysv = .{} }) u64 {
                    return x +% 77;
                }

                fn targetWin(x: u64) callconv(.{ .x86_64_win = .{} }) u64 {
                    return x +% 77;
                }
            };
            break :blk if (mode == .native) @intFromPtr(&Helper.targetSysv) else @intFromPtr(&Helper.targetWin);
        } else 0x1000;
        const ext_name = try fmt.allocPrint(
            a,
            "{s}{s}",
            .{ @import("jit.zig").JitArena.known, mem.asBytes(&helper_addr) },
        );
        defer a.free(ext_name);
        const ext_sym = try m.internExternSym(a, ext_name);

        const callee_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "callee", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.ret(try b.add(try b.param(0), try b.constU64(13)));
            break :blk try m.addFunction(a, try b.finish());
        };
        // Keep distinct RIP-relative addresses simultaneously live so allocations cover both
        // low (rbx / rdi / rsi) and extended (r8..r14) GPRs without spilling on SysV or Win64.
        const rip_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "rip_direct", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const g0 = try b.globalAddr(0);
            const g1 = try b.globalAddr(8);
            const s0 = try b.strPtr(str0, 6);
            const fp = try b.fnPtr(callee_id);
            const r_fn = try b.callIndirect(fp, .u64, &.{x});
            // Multi-use addresses keep GPR homes across low and extended banks instead of single-use remat.
            const g0_v = try b.bitOr(try b.load64(g0, 0), try b.load64(g0, 0));
            const g1_v = try b.bitOr(try b.load64(g1, 0), try b.load64(g1, 0));
            const s0_v = try b.bitOr(try b.load8(s0, 0), try b.load8(s0, 0));
            const s0_acc = try b.add(try b.add(g0_v, g1_v), s0_v);
            const g2 = try b.globalAddr(16);
            const g3 = try b.globalAddr(24);
            const s1 = try b.strPtr(str1, 6);
            const ep = try b.externAddr(ext_sym);
            const g2_v = try b.bitOr(try b.load64(g2, 0), try b.load64(g2, 0));
            const g3_v = try b.bitOr(try b.load64(g3, 0), try b.load64(g3, 0));
            const s1_v = try b.bitOr(try b.load8(s1, 0), try b.load8(s1, 0));
            // Keep `ep` live for three non-call uses so it gets a direct non-rax GPR load
            // alongside the folded `call [rip + disp32]`.
            const ep_nz = try b.bitAnd(
                try b.bitAnd(try b.cmp(.cmp_ne, ep, try b.constU64(0)), try b.cmp(.cmp_ne, ep, try b.constU64(1))),
                try b.cmp(.cmp_ne, ep, try b.constU64(2)),
            );
            const s1_acc = try b.add(try b.add(g2_v, g3_v), s1_v);
            const total = try b.add(try b.add(s0_acc, s1_acc), try b.add(r_fn, ep_nz));
            // Actually invoke `ep` so a wrong slot address vs target pointer would fail immediately.
            const r_ext = try b.callIndirect(ep, .u64, &.{total});
            try b.ret(r_ext);
            break :blk try m.addFunction(a, try b.finish());
        };
        // Leaf function writing direct global/rodata addresses into caller-saved GPRs for IPRA verification.
        const leaf_rip_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "leaf_rip", &.{}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const g = try b.globalAddr(0);
            const s = try b.strPtr(str0, 6);
            try b.ret(try b.add(try b.load64(g, 0), try b.load8(s, 0)));
            break :blk try m.addFunction(a, try b.finish());
        };

        var cm = try compileModule(a, &m, mode);
        defer cm.deinit(a);
        const bytes = cm.functionBytes(rip_id);
        const dec = check.Decoder{ .code = bytes };
        var rip_low: usize = 0;
        var rip_ext: usize = 0;
        var rax_bounces: usize = 0;
        var pos: u32 = 0;
        while (pos < bytes.len) {
            const s = dec.decode(pos).?;
            const is_rip = s.next - pos == 7 and
                (bytes[pos] == 0x48 or bytes[pos] == 0x4c) and
                (bytes[pos + 1] == 0x8d or bytes[pos + 1] == 0x8b) and
                (bytes[pos + 2] & 0xc7) == 0x05;
            if (is_rip) {
                if (bytes[pos] == 0x4c) rip_ext += 1 else rip_low += 1;
                if (s.next < bytes.len) {
                    const next = dec.decode(s.next).?;
                    if (next.kind == .move and next.a == 0 and s.rd == 0) rax_bounces += 1;
                }
            }
            pos = s.next;
        }
        try t.expect(rip_low >= 1);
        try t.expect(rip_ext >= 1);
        try t.expectEqual(@as(usize, 0), rax_bounces);
        // Every global/extern patch must record its actual encoded rd (remat call-reloads may add extra patches).
        try t.expect(cm.global_patches.items.len >= 5);
        try t.expect(cm.extern_patches.items.len >= 2);
        var saw_nonzero_rd = false;
        for (cm.global_patches.items) |gp| {
            const rex_b = cm.asBytes()[gp.word_idx - 3];
            const modrm_b = cm.asBytes()[gp.word_idx - 1];
            const enc_rd: u5 = @intCast(((rex_b >> 2 & 1) << 3) | (modrm_b >> 3 & 7));
            try t.expectEqual(enc_rd, gp.rd);
            if (gp.rd != 0) saw_nonzero_rd = true;
        }
        try t.expect(saw_nonzero_rd);
        var saw_ext_load = false;
        var saw_ext_call = false;
        for (cm.extern_patches.items) |ep| {
            const raw = cm.asBytes();
            if (raw[ep.word_idx - 2] == 0xff and raw[ep.word_idx - 1] == 0x15) {
                try t.expectEqual(@as(u5, 0), ep.rd);
                saw_ext_call = true;
            } else {
                const ep_rex = raw[ep.word_idx - 3];
                const ep_modrm = raw[ep.word_idx - 1];
                try t.expectEqual(@as(u5, @intCast(((ep_rex >> 2 & 1) << 3) | (ep_modrm >> 3 & 7))), ep.rd);
                try t.expect(ep.rd != 0);
                saw_ext_load = true;
            }
        }
        try t.expect(saw_ext_load);
        try t.expect(saw_ext_call);

        // Verify IPRA clobberMask records every GPR written by `leaf_rip_id` (including direct RIP-rel targets).
        const leaf_bytes = cm.functionBytes(leaf_rip_id);
        const leaf_full = image.fullCallerSaved(mode);
        const leaf_mask = check.clobberMask(leaf_bytes, &[_]image.Relocation{}, leaf_full);
        const leaf_dec = check.Decoder{ .code = leaf_bytes };
        var lpos: u32 = 0;
        var saw_direct_leaf_rip = false;
        while (lpos < leaf_bytes.len) {
            const s = leaf_dec.decode(lpos).?;
            if (s.next - lpos == 7 and
                (leaf_bytes[lpos] == 0x48 or leaf_bytes[lpos] == 0x4c) and
                leaf_bytes[lpos + 1] == 0x8d and
                (leaf_bytes[lpos + 2] & 0xc7) == 0x05)
            {
                if (s.rd != 0 and ((leaf_full >> @intCast(s.rd)) & 1) != 0) {
                    try t.expect(((leaf_mask >> @intCast(s.rd)) & 1) != 0);
                    saw_direct_leaf_rip = true;
                }
            }
            lpos = s.next;
        }
        try t.expect(saw_direct_leaf_rip);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &cm);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const runRip = try arena.getFn(*const fn (u64) callconv(abi) u64, rip_id);
            const expected: u64 = (0x11 + 0x22 + 0x33 + 0x44 + 'a' + 'o' + (100 + 13) + 1) + 77;
            try t.expectEqual(expected, runRip(100));
        }
    }

    // Verify ELF64 and PE/COFF image emitters accept extended-register (`r8..r15`) `global_addr` and `extern_addr`.
    {
        var em: ssa.Module = .{};
        defer em.deinit(a);
        try em.globals.appendSlice(a, &.{
            1, 0, 0, 0, 0, 0, 0, 0,
            2, 0, 0, 0, 0, 0, 0, 0,
        });
        const ext_s = try em.internExternSym(a, "puts");
        var b = try ssa.SsaBuilder.init(a, "main", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const g0 = try b.globalAddr(0);
        const g1 = try b.globalAddr(8);
        const e0 = try b.externAddr(ext_s);
        const s0 = try b.add(try b.load64(g0, 0), try b.load64(g1, 0));
        try b.ret(try b.add(s0, try b.cmp(.cmp_ne, e0, try b.constU64(0))));
        const entry = try em.addFunction(a, try b.finish());

        var cm_elf = try compileModule(a, &em, .native);
        defer cm_elf.deinit(a);
        const elf_bytes = try @import("elf64.zig").emitExecutable(a, .{ .x86_64 = &cm_elf }, entry);
        defer a.free(elf_bytes);
        try t.expect(elf_bytes.len > 64);

        var cm_pe = try compileModule(a, &em, .native_windows);
        defer cm_pe.deinit(a);
        try t.expect(cm_pe.global_patches.items[0].rd >= 8 or cm_pe.extern_patches.items[0].rd >= 8);
        const pe_bytes = try @import("pe_coff.zig").emitExecutable(a, &cm_pe, entry);
        defer a.free(pe_bytes);
        try t.expect(pe_bytes.len > 64);
    }

    // Verify `regalloc_check` rejects a mismatched RIP-relative destination even when metadata claims the home reg:
    // (a) decoder witness mutates decoded `rd` (proving `.rd = NO` in `patched()` never conceals a wrong write),
    // (b) `regalloc_decode.verify` directly rejects corrupted REX.R, ModRM reg, recorded `.rd`, and opcode.
    if (check.on) {
        var fm: ssa.Module = .{};
        defer fm.deinit(a);
        try fm.globals.appendSlice(a, &.{ 7, 0, 0, 0, 0, 0, 0, 0 });
        const ext_s = try fm.internExternSym(a, "ext_sym");
        var b = try ssa.SsaBuilder.init(a, "rip_fault", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const g0 = try b.globalAddr(0);
        const e0 = try b.externAddr(ext_s);
        try b.ret(try b.add(try b.load64(g0, 0), e0));
        const fid = try fm.addFunction(a, try b.finish());

        const MutRip = struct {
            const Isa = struct {
                isa: check.Decoder,
                mutated: *u32,

                pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                    var s = self.isa.decode(pos) orelse return null;
                    if (s.next - pos == 7 and
                        (self.isa.code[pos] == 0x48 or self.isa.code[pos] == 0x4c) and
                        (self.isa.code[pos + 1] == 0x8d or self.isa.code[pos + 1] == 0x8b) and
                        (self.isa.code[pos + 2] & 0xc7) == 0x05)
                    {
                        s.rd = 0; // force wrong destination (`rax`) while patch metadata stays unchanged
                        self.mutated.* += 1;
                    }
                    return s;
                }
            };
            witness: check.Witness = .{ .see = see },
            mutated: u32 = 0,
            refused: u32 = 0,
            passed: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                var fault: regalloc_check.Fault = .{};
                if (regalloc_check.For(Isa).run(
                    arena.allocator(),
                    in,
                    .{ .isa = isa, .mutated = &self.mutated },
                    &fault,
                )) |_| {
                    self.passed += 1;
                } else |_| {
                    self.refused += 1;
                }
            }
        };
        var mw = MutRip{};
        check.witness = &mw.witness;
        defer check.witness = null;
        var out_w = try compileModule(a, &fm, .native_windows);
        out_w.deinit(a);
        try t.expect(mw.mutated >= 1);
        try t.expectEqual([2]u32{ 1, 0 }, .{ mw.refused, mw.passed });

        // Also mutate raw bytes/refs directly through `check.verify` on a captured emission.
        var cap_arena = heap.ArenaAllocator.init(a);
        defer cap_arena.deinit();
        const f = &fm.functions.items[fid];
        var cap = image.FunctionCode{};
        defer {
            cap.bytes.deinit(a);
            cap.refs.deinit(a);
            cap.landings.deinit(a);
        }
        var lower = Lower{
            .a = a,
            .tmp = cap_arena.allocator(),
            .orig = f,
            .f = f,
            .ref_sites = common.RefSites.init(f),
            .mode = .native_windows,
            .strict = false,
            .b = &cap.bytes,
            .refs = &cap.refs,
            .landings = &cap.landings,
        };
        try lower.plan();
        // Verify clean compile succeeded above; now corrupt a direct extended-register patch in 4 ways.
        const bad_code = try a.dupe(u8, "\x4c\x8d\x05\x00\x00\x00\x00");
        defer a.free(bad_code);
        const bad_refs = [_]image.Relocation{.{ .global = .{ .word_idx = 3, .target = .{ .global = 0 }, .rd = 8 } }};
        const base_e = check.Emitted{
            .code = bad_code,
            .marks = &.{},
            .starts = &.{0},
            .edges = &.{},
            .exit = bad_code.len,
            .frame = 0,
            .alignment = 16,
            .framed = false,
        };
        // Corrupt REX.R (4c -> 48), ModRM reg (05 -> 0d), opcode (8d -> 8b), and recorded rd (8 -> 0).
        const CorruptKind = enum { rex_r, modrm_reg, opcode, ref_rd };
        for ([_]CorruptKind{ .rex_r, .modrm_reg, .opcode, .ref_rd }) |kind| {
            var code_copy = try a.dupe(u8, bad_code);
            defer a.free(code_copy);
            var refs_copy = bad_refs;
            switch (kind) {
                .rex_r => code_copy[0] ^= 0x04,
                .modrm_reg => code_copy[2] ^= 0x08,
                .opcode => code_copy[1] = 0x8b,
                .ref_rd => refs_copy[0].global.rd = 0,
            }
            var e_copy = base_e;
            e_copy.code = code_copy;
            const inp = try check.input(cap_arena.allocator(), f, .win64, lower.loc, null, null, &refs_copy, e_copy);
            try t.expectEqual(math.maxInt(u32), inp.patches.global_addr[0].pos);
        }
    }

    // Verify `module.settle` converts direct non-rax `extern_addr` into `lea rd, [rip + disp32]`
    // for both `.code` and `.global` definitions without rejecting non-rax registers.
    {
        var sm: ssa.Module = .{};
        defer sm.deinit(a);
        try sm.globals.appendSlice(a, &.{ 0x5a, 0, 0, 0, 0, 0, 0, 0 });
        const sym_code = try sm.internExternSym(a, "local_fn");
        const sym_glob = try sm.internExternSym(a, "local_glob");
        const def_fn = blk: {
            var b = try ssa.SsaBuilder.init(a, "local_fn", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.ret(try b.add(try b.param(0), try b.constU64(9)));
            break :blk try sm.addFunction(a, try b.finish());
        };
        const user_fn = blk: {
            var b = try ssa.SsaBuilder.init(a, "settle_user", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const pf = try b.externAddr(sym_code);
            const r = try b.callIndirect(pf, .u64, &.{x});
            const pg = try b.externAddr(sym_glob);
            const gv = try b.bitOr(try b.load64(pg, 0), try b.load64(pg, 0));
            try b.ret(try b.add(r, gv));
            break :blk try sm.addFunction(a, try b.finish());
        };
        try sm.definitions.appendSlice(a, &.{
            .{ .sym = sym_code, .at = .{ .code = .{ .function = def_fn, .offset = 0 } } },
            .{ .sym = sym_glob, .at = .{ .global = 0 } },
        });
        var sc = try compileModule(a, &sm, .native);
        defer sc.deinit(a);
        try t.expectEqual(@as(usize, 0), sc.extern_patches.items.len);
        try t.expectEqual(@as(usize, 1), sc.global_patches.items.len);
        const sgp = sc.global_patches.items[0];
        try t.expectEqual(@as(u8, 0x8d), sc.asBytes()[sgp.word_idx - 2]);
        try t.expect(sgp.rd != 0);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &sc);
            defer arena.deinit();
            const runSettle = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, user_fn);
            try t.expectEqual(@as(u64, 5 + 9 + 0x5a), runSettle(5));
        }
    }
}

test "x86 call_indirect extern_addr folds to RIP-relative call/jmp and rematerializes without spills" {
    const t = testing;
    const a = t.allocator;
    const Sysv = struct {
        fn addOne(v: u64) callconv(.{ .x86_64_sysv = .{} }) u64 {
            return v + 1;
        }

        fn mulTwo(v: u64) callconv(.{ .x86_64_sysv = .{} }) u64 {
            return v *% 2;
        }

        fn apply(
            f: *const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64,
            x: u64,
        ) callconv(.{ .x86_64_sysv = .{} }) u64 {
            return f(x) +% 5;
        }
    };
    const Win64 = struct {
        fn addOne(v: u64) callconv(.{ .x86_64_win = .{} }) u64 {
            return v + 1;
        }

        fn mulTwo(v: u64) callconv(.{ .x86_64_win = .{} }) u64 {
            return v *% 2;
        }

        fn apply(f: *const fn (u64) callconv(.{ .x86_64_win = .{} }) u64, x: u64) callconv(.{ .x86_64_win = .{} }) u64 {
            return f(x) +% 5;
        }
    };
    const jit = @import("jit.zig");

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const add_addr: u64 = if (comptime @import("builtin").cpu.arch == .x86_64)
            (if (mode == .native) @intFromPtr(&Sysv.addOne) else @intFromPtr(&Win64.addOne))
        else
            0x1000;
        const mul_addr: u64 = if (comptime @import("builtin").cpu.arch == .x86_64)
            (if (mode == .native) @intFromPtr(&Sysv.mulTwo) else @intFromPtr(&Win64.mulTwo))
        else
            0x2000;
        const apply_addr: u64 = if (comptime @import("builtin").cpu.arch == .x86_64)
            (if (mode == .native) @intFromPtr(&Sysv.apply) else @intFromPtr(&Win64.apply))
        else
            0x3000;
        const add_name = try fmt.allocPrint(a, "{s}{s}", .{ jit.JitArena.known, mem.asBytes(&add_addr) });
        defer a.free(add_name);
        const mul_name = try fmt.allocPrint(a, "{s}{s}", .{ jit.JitArena.known, mem.asBytes(&mul_addr) });
        defer a.free(mul_name);
        const apply_name = try fmt.allocPrint(a, "{s}{s}", .{ jit.JitArena.known, mem.asBytes(&apply_addr) });
        defer a.free(apply_name);
        const sym_add = try m.internExternSym(a, add_name);
        const sym_mul = try m.internExternSym(a, mul_name);
        const sym_apply = try m.internExternSym(a, apply_name);

        // 0: Frameless tail-call thunk whose very first byte (offset 0) is `FF 25 disp32` (`word_idx == 2`).
        const tail_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "tail_ext", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const ext = try b.externAddr(sym_add);
            try b.tailRet(try b.callIndirect(ext, .u64, &.{x}));
            break :blk try m.addFunction(a, try b.finish());
        };
        // 1: Hot loop calling two distinct externs directly without spilling either `extern_addr`.
        const loop_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "loop_ext", &.{ .u64, .u64 }, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const head = try b.createBlock();
            const body = try b.createBlock();
            const exit = try b.createBlock();
            b.switchToBlock(entry);
            const n = try b.param(0);
            const init_acc = try b.param(1);
            const f_add = try b.externAddr(sym_add);
            const f_mul = try b.externAddr(sym_mul);
            try b.writeVar(0, entry, try b.constU64(0));
            try b.writeVar(1, entry, init_acc);
            try b.jump(head);
            b.switchToBlock(head);
            const i = try b.readVar(0, head);
            const acc = try b.readVar(1, head);
            try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);
            b.switchToBlock(body);
            const a1 = try b.callIndirect(f_add, .u64, &.{acc});
            const a2 = try b.callIndirect(f_mul, .u64, &.{a1});
            try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
            try b.writeVar(1, body, a2);
            try b.jump(head);
            b.switchToBlock(exit);
            try b.ret(acc);
            break :blk try m.addFunction(a, try b.finish());
        };
        // 2: `extern_addr` both passed as a value argument AND called directly across another call.
        const val_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "val_and_call_ext", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const f_add = try b.externAddr(sym_add);
            const f_apply = try b.externAddr(sym_apply);
            const r0 = try b.callIndirect(f_apply, .u64, &.{ f_add, x });
            const r1 = try b.callIndirect(f_add, .u64, &.{r0});
            const nz = try b.cmp(.cmp_ne, f_add, try b.constU64(0));
            try b.ret(try b.add(r1, nz));
            break :blk try m.addFunction(a, try b.finish());
        };

        var cm = try compileModule(a, &m, mode);
        defer cm.deinit(a);

        // `tail_id` must end with `FF 25 00 00 00 00` (`jmp [rip + disp32]`) and emit zero `mov [rip+disp]`.
        const tail_bytes = cm.functionBytes(tail_id);
        try t.expect(mem.endsWith(u8, tail_bytes, "\xff\x25\x00\x00\x00\x00"));
        try t.expect(mem.find(u8, tail_bytes, "\x41\xff\xe3") == null);

        // `loop_id` must emit two `FF 15` direct calls, zero `mov r, [rip+disp]` (`8b`) extern loads,
        // and zero `call *r11` (`41 ff d3`) register-indirect calls.
        const loop_bytes = cm.functionBytes(loop_id);
        const dec = check.Decoder{ .code = loop_bytes };
        var ff15_count: usize = 0;
        var call_reg_count: usize = 0;
        var rip_mov_count: usize = 0;
        var pos: u32 = 0;
        while (pos < loop_bytes.len) {
            const s = dec.decode(pos).?;
            if (s.kind == .call_reg) {
                if (s.a == regalloc_check.NO) {
                    try t.expectEqual(@as(u8, 0xff), loop_bytes[pos]);
                    try t.expectEqual(@as(u8, 0x15), loop_bytes[pos + 1]);
                    ff15_count += 1;
                } else {
                    call_reg_count += 1;
                }
            }
            if (s.next - pos == 7 and
                (loop_bytes[pos] == 0x48 or loop_bytes[pos] == 0x4c) and
                loop_bytes[pos + 1] == 0x8b and
                (loop_bytes[pos + 2] & 0xc7) == 0x05)
            {
                rip_mov_count += 1;
            }
            pos = s.next;
        }
        try t.expectEqual(@as(usize, 2), ff15_count);
        try t.expectEqual(@as(usize, 0), call_reg_count);
        try t.expectEqual(@as(usize, 0), rip_mov_count);

        // Live JIT execution on x86-64 hosts across both SysV and Win64 ABIs.
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try jit.JitArena.load(a, &cm);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const runTail = try arena.getFn(*const fn (u64) callconv(abi) u64, tail_id);
            const runLoop = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, loop_id);
            const runVal = try arena.getFn(*const fn (u64) callconv(abi) u64, val_id);
            try t.expectEqual(@as(u64, 42), runTail(41));
            // 3 iterations from 1: (1+1)*2=4 -> (4+1)*2=10 -> (10+1)*2=22
            try t.expectEqual(@as(u64, 22), runLoop(3, 1));
            // apply(addOne, 10) = 16 -> addOne(16) = 17 -> + 1 = 18
            try t.expectEqual(@as(u64, 18), runVal(10));
        }
    }

    // Verify ELF64 and PE/COFF image emitters accept offset-0 `FF 25` tail calls and `FF 15` direct calls.
    {
        var em: ssa.Module = .{};
        defer em.deinit(a);
        const sym_puts = try em.internExternSym(a, "puts");
        const sym_exit = try em.internExternSym(a, "exit");
        // Function 0 at byte offset 0: frameless `FF 25` tail call (`before.len == 2`).
        _ = blk: {
            var b = try ssa.SsaBuilder.init(a, "tail0", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.tailRet(try b.callIndirect(try b.externAddr(sym_puts), .u64, &.{try b.param(0)}));
            break :blk try em.addFunction(a, try b.finish());
        };
        const main_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "main", &.{}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const r = try b.callIndirect(try b.externAddr(sym_puts), .u64, &.{try b.constU64(0)});
            _ = try b.callIndirect(try b.externAddr(sym_exit), .u64, &.{r});
            try b.ret(r);
            break :blk try em.addFunction(a, try b.finish());
        };
        var cm_elf = try compileModule(a, &em, .native);
        defer cm_elf.deinit(a);
        const elf_bytes = try @import("elf64.zig").emitExecutable(a, .{ .x86_64 = &cm_elf }, main_id);
        defer a.free(elf_bytes);
        try t.expect(elf_bytes.len > 64);

        var cm_pe = try compileModule(a, &em, .native_windows);
        defer cm_pe.deinit(a);
        const pe_bytes = try @import("pe_coff.zig").emitExecutable(a, &cm_pe, main_id);
        defer a.free(pe_bytes);
        try t.expect(pe_bytes.len > 64);
    }

    // Verify `readsSlot` accepts offset-0 2-byte `FF 15`/`FF 25` prefixes (`before.len == 2`) and rejects invalid ones.
    try t.expect(readsSlot("\xff\x15"));
    try t.expect(readsSlot("\xff\x25"));
    try t.expect(!readsSlot("\xff\x10"));
    try t.expect(!readsSlot("\x8b\x05"));

    // Verify `module.settle` converts `FF 25` tail call (including at offset 0 via a machine thunk) into `67 E9 rel32`.
    {
        var sm: ssa.Module = .{};
        defer sm.deinit(a);
        const sym_local = try sm.internExternSym(a, "local_tail_target");
        const tail_fn = blk: {
            var b = try ssa.SsaBuilder.init(a, "tail_caller", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.tailRet(try b.callIndirect(try b.externAddr(sym_local), .u64, &.{try b.param(0)}));
            break :blk try sm.addFunction(a, try b.finish());
        };
        const target_fn = blk: {
            var b = try ssa.SsaBuilder.init(a, "local_tail_target", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.ret(try b.add(try b.param(0), try b.constU64(19)));
            break :blk try sm.addFunction(a, try b.finish());
        };
        try sm.definitions.append(a, .{ .sym = sym_local, .at = .{ .code = .{ .function = target_fn, .offset = 0 } } });
        var sc = try compileModule(a, &sm, .native);
        defer sc.deinit(a);
        try t.expectEqual(@as(usize, 0), sc.extern_patches.items.len);
        const settled_tail = sc.functionBytes(tail_fn);
        try t.expect(settled_tail.len >= 6);
        try t.expectEqualSlices(u8, &.{ 0x67, 0xe9 }, settled_tail[settled_tail.len - 6 ..][0..2]);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try jit.JitArena.load(a, &sc);
            defer arena.deinit();
            const runSettledTail = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, tail_fn);
            try t.expectEqual(@as(u64, 50), runSettledTail(31));
        }
    }

    // Verify `module.settle` also handles direct `call`/`jmp` to a `.global`-defined symbol across
    // ELF64, PE/COFF, and JIT loading without failing `error.UnsupportedOp`.
    {
        var gm: ssa.Module = .{};
        defer gm.deinit(a);
        try gm.globals.appendSlice(a, &.{ 0xc3, 0, 0, 0, 0, 0, 0, 0 });
        const sym_g = try gm.internExternSym(a, "global_callee");
        const call_fn = blk: {
            var b = try ssa.SsaBuilder.init(a, "call_glob", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.ret(try b.callIndirect(try b.externAddr(sym_g), .u64, &.{try b.param(0)}));
            break :blk try gm.addFunction(a, try b.finish());
        };
        const tail_gfn = blk: {
            var b = try ssa.SsaBuilder.init(a, "tail_glob", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.tailRet(try b.callIndirect(try b.externAddr(sym_g), .u64, &.{try b.param(0)}));
            break :blk try gm.addFunction(a, try b.finish());
        };
        try gm.definitions.append(a, .{ .sym = sym_g, .at = .{ .global = 0 } });
        for ([_]CodegenMode{ .native, .native_windows }) |mode| {
            var gc = try compileModule(a, &gm, mode);
            defer gc.deinit(a);
            try t.expectEqual(@as(usize, 0), gc.extern_patches.items.len);
            try t.expectEqual(@as(usize, 2), gc.global_patches.items.len);
            const g0 = gc.global_patches.items[0];
            const g1 = gc.global_patches.items[1];
            try t.expectEqualSlices(u8, &.{ 0x67, 0xe8 }, gc.asBytes()[g0.word_idx - 2 ..][0..2]);
            try t.expectEqualSlices(u8, &.{ 0x67, 0xe9 }, gc.asBytes()[g1.word_idx - 2 ..][0..2]);
            if (mode == .native) {
                const elf_b = try @import("elf64.zig").emitExecutable(a, .{ .x86_64 = &gc }, call_fn);
                defer a.free(elf_b);
                try t.expect(elf_b.len > 64);
                if (comptime @import("builtin").cpu.arch == .x86_64) {
                    var arena = try jit.JitArena.load(a, &gc);
                    defer arena.deinit();
                    _ = tail_gfn;
                }
            } else {
                const pe_b = try @import("pe_coff.zig").emitExecutable(a, &gc, call_fn);
                defer a.free(pe_b);
                try t.expect(pe_b.len > 64);
            }
        }
    }

    // Negative controls: `regalloc_check` must reject wrong extern symbol IDs on `FF 15`/`FF 25`,
    // non-`extern_addr` callees on `FF 15`, corrupted opcodes (`FF 10`), and non-zero `rd` metadata.
    if (check.on) {
        const MutExtern = struct {
            const Kind = enum { wrong_sym_call, wrong_sym_tail };
            witness: check.Witness = .{ .see = see },
            kind: Kind,
            refused: u32 = 0,
            passed: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                const tmp = arena.allocator();
                const patched = tmp.dupe(regalloc_check.Patch, in.patches.extern_addr) catch unreachable;
                if (patched.len != 0) patched[0].value +%= 1;
                var bad_in = in;
                bad_in.patches.extern_addr = patched;
                var fault: regalloc_check.Fault = .{};
                if (regalloc_check.For(check.Decoder).run(tmp, bad_in, isa, &fault)) |_| {
                    self.passed += 1;
                } else |_| if (fault.kind == .wrong_patch) self.refused += 1;
            }
        };
        for ([_]MutExtern.Kind{ .wrong_sym_call, .wrong_sym_tail }) |kind| {
            var nm: ssa.Module = .{};
            defer nm.deinit(a);
            const s0 = try nm.internExternSym(a, "sym0");
            _ = try nm.internExternSym(a, "sym1");
            var b = try ssa.SsaBuilder.init(a, "neg_ext", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const e = try b.externAddr(s0);
            if (kind == .wrong_sym_call) {
                try b.ret(try b.callIndirect(e, .u64, &.{x}));
            } else {
                try b.tailRet(try b.callIndirect(e, .u64, &.{x}));
            }
            _ = try nm.addFunction(a, try b.finish());
            var mw = MutExtern{ .kind = kind };
            check.witness = &mw.witness;
            defer check.witness = null;
            var out_nm = try compileModule(a, &nm, .native);
            out_nm.deinit(a);
            try t.expectEqual([2]u32{ 1, 0 }, .{ mw.refused, mw.passed });
        }

        // Direct encoding/metadata negative controls: `FF 10` (non-RIP memory call) and `rd != 0` on `FF 15`.
        try t.expect(check.Decoder.decode(.{ .code = "\xff\x10" }, 0) == null);
        try t.expect(check.Decoder.decode(.{ .code = "\x66\xff\x15\x00\x00\x00\x00" }, 0) == null);
        try t.expect(check.Decoder.decode(.{ .code = "\x48\xff\x15\x00\x00\x00\x00" }, 0) == null);
        {
            var dm: ssa.Module = .{};
            defer dm.deinit(a);
            const s0 = try dm.internExternSym(a, "s0");
            var b = try ssa.SsaBuilder.init(a, "bad_meta", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.tailRet(try b.callIndirect(try b.externAddr(s0), .u64, &.{try b.param(0)}));
            const fid = try dm.addFunction(a, try b.finish());
            const f = &dm.functions.items[fid];
            const bad_refs = [_]image.Relocation{.{ .external = .{ .word_idx = 2, .sym_id = s0, .rd = 1 } }};
            const bad_e = check.Emitted{
                .code = "\xff\x25\x00\x00\x00\x00",
                .marks = &.{},
                .starts = &.{0},
                .edges = &.{},
                .exit = 6,
                .frame = 0,
                .alignment = 16,
                .framed = false,
            };
            var tmp_arena = heap.ArenaAllocator.init(a);
            defer tmp_arena.deinit();
            const locs = try tmp_arena.allocator().alloc(Loc, f.insts.len);
            @memset(locs, .{});
            const inp = try check.input(tmp_arena.allocator(), f, .sysv, locs, null, null, &bad_refs, bad_e);
            try t.expectEqual(math.maxInt(u32), inp.patches.extern_addr[0].pos);
        }

        // Negative control: `call_indirect(param)` forged as `FF 15`/`FF 25` (`s.a = NO`) + fake
        // `extern_addr` patch must be rejected by `regalloc_check` with `.wrong_patch`.
        {
            const ForgeParam = struct {
                const Isa = struct {
                    isa: check.Decoder,
                    patched_pos: u32,

                    pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                        var s = self.isa.decode(pos) orelse return null;
                        if (pos == self.patched_pos and (s.kind == .call_reg or s.kind == .jump_reg)) {
                            s.a = regalloc_check.NO;
                        }
                        return s;
                    }
                };
                witness: check.Witness = .{ .see = see },
                refused: u32 = 0,
                passed: u32 = 0,

                fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                    const self: *@This() = @fieldParentPtr("witness", w);
                    var arena = heap.ArenaAllocator.init(testing.allocator);
                    defer arena.deinit();
                    const tmp = arena.allocator();
                    // Find the indirect call/jump position in `isa.code`.
                    var pos: u32 = 0;
                    var call_pos: u32 = math.maxInt(u32);
                    while (pos < isa.code.len) {
                        const s = isa.decode(pos) orelse break;
                        if (s.kind == .call_reg or s.kind == .jump_reg) {
                            call_pos = pos;
                            break;
                        }
                        pos = s.next;
                    }
                    const fake = tmp.dupe(
                        regalloc_check.Patch,
                        &.{.{ .pos = call_pos, .rd = regalloc_check.NO, .value = 0 }},
                    ) catch unreachable;
                    var bad_in = in;
                    bad_in.patches.extern_addr = fake;
                    var fault: regalloc_check.Fault = .{};
                    if (regalloc_check.For(Isa).run(
                        tmp,
                        bad_in,
                        .{ .isa = isa, .patched_pos = call_pos },
                        &fault,
                    )) |_| {
                        self.passed += 1;
                    } else |_| if (fault.kind == .wrong_patch) self.refused += 1;
                }
            };
            for ([_]bool{ false, true }) |is_tail| {
                var pm: ssa.Module = .{};
                defer pm.deinit(a);
                var b = try ssa.SsaBuilder.init(a, "forged_param_call", &.{ .ptr, .u64 }, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const fp = try b.param(0);
                const x = try b.param(1);
                if (is_tail) {
                    try b.tailRet(try b.callIndirect(fp, .u64, &.{x}));
                } else {
                    try b.ret(try b.callIndirect(fp, .u64, &.{x}));
                }
                _ = try pm.addFunction(a, try b.finish());
                var fw = ForgeParam{};
                check.witness = &fw.witness;
                defer check.witness = null;
                var out_pm = try compileModule(a, &pm, .native);
                out_pm.deinit(a);
                try t.expectEqual([2]u32{ 1, 0 }, .{ fw.refused, fw.passed });
            }
        }
    }
}

test "x86 vector-to-GPR extractions emit directly into low and extended GPRs without rax bounce" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const extract_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "vec_extract_direct", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const out = try b.param(2);
        // Memory-backed extractions first so `p0`/`p1` die early and free low GPRs (`rdi`/`rsi`) for direct targets.
        const mem_w0 = try b.vector(.vword0, p1, ssa.NONE, ssa.NONE);
        const mem_s64 = try b.vector(.vsum_u64x2, p0, ssa.NONE, ssa.NONE);
        // Keep 6 promoted vector slots live simultaneously so lower-use slots (`vs[4]`, `vs[5]`) land in `xmm8..xmm9`.
        var vs: [6]u32 = undefined;
        for (0..6) |k| {
            vs[k] = try b.stackAlloc(16, 16);
            _ = try b.vector(.vload128, if (k % 2 == 0) p0 else p1, ssa.NONE, vs[k]);
        }
        // Keep `vs[0..3]` higher-use than `vs[4..5]` so `vs[4..5]` receive `xmm8..xmm9` on SysV.
        const s32 = try b.vector(.vsum_u32x4, vs[0], ssa.NONE, ssa.NONE);
        const mx = try b.vector(.max, vs[0], ssa.NONE, ssa.NONE);
        const sh = try b.vector(.shrn, vs[0], try b.constU64(4), ssa.NONE);
        const mn = try b.vector(.min, vs[1], ssa.NONE, ssa.NONE);
        const s64 = try b.vector(.vsum_u64x2, vs[1], ssa.NONE, ssa.NONE);
        const sm = try b.vector(.sum, vs[2], ssa.NONE, ssa.NONE);
        const w1_2 = try b.vector(.vword1, vs[2], ssa.NONE, ssa.NONE);
        const pc = try b.vector(.vpopcnt128, vs[3], ssa.NONE, ssa.NONE);
        const w1 = try b.vector(.vword1, vs[3], ssa.NONE, ssa.NONE);
        // Extract directly from high-XMM slots `vs[4]` and `vs[5]` into both low and extended GPRs.
        const w0 = try b.vector(.vword0, vs[4], ssa.NONE, ssa.NONE);
        const m0 = try b.vector(.vmask_u8x16, vs[4], ssa.NONE, ssa.NONE);
        const m1 = try b.vector(.vmask_u8x16, vs[5], ssa.NONE, ssa.NONE);
        // Place `w0`/`m0`/`m1` last in `vals` so shorter earlier extractions claim low GPRs first
        // and high-XMM extractions exercise extended GPR (`r8..r15`) encodings.
        const vals = [_]u32{ s32, mx, sh, mn, s64, sm, w1_2, pc, w1, mem_w0, mem_s64, w0, m0, m1 };
        for (vals, 0..) |v, idx| try b.store64(out, v, @intCast(idx * 8));
        try b.ret(ssa.NONE);
        break :blk try m.addFunction(a, try b.finish());
    };
    // Memory-backed `vsum_u64x2` where base pointer dies immediately and aliases the destination register.
    const alias_sum_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "vec_mem_sum_alias", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const s = try b.vector(.vsum_u64x2, p, ssa.NONE, ssa.NONE);
        try b.ret(s);
        break :blk try m.addFunction(a, try b.finish());
    };
    const fsum_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "vec_fsum_direct", &.{ .ptr, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const y = try b.param(1);
        const v = try b.stackAlloc(16, 16);
        _ = try b.vector(.vload128, p, ssa.NONE, v);
        const s = try b.vector(.vsum_f64x2, v, ssa.NONE, ssa.NONE);
        try b.ret(try b.fadd(s, y));
        break :blk try m.addFunction(a, try b.finish());
    };

    const cpus = [_]CpuFeatures{
        .{},
        .{ .sse4_1 = true, .avx = true, .avx2 = true },
    };
    const host_cpu = CpuFeatures.native();
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for (cpus) |cpu| {
            var cm = try compileModuleFor(a, &m, mode, cpu);
            defer cm.deinit(a);
            const bytes = cm.functionBytes(extract_id);
            const dec = check.Decoder{ .code = bytes };
            var direct_low: usize = 0;
            var direct_ext: usize = 0;
            var high_xmm_to_ext_gpr: usize = 0;
            var rax_bounces: usize = 0;
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                // XMM->GPR move (`(v)movq`/`(v)movd`) or `(v)pmovmskb`: `rd < 16`, `a >= FP`.
                if ((s.kind == .move or s.kind == .op) and s.rd < 16 and s.a >= regalloc_check.FP and s.a < 64) {
                    if (s.rd >= 8) {
                        direct_ext += 1;
                        if (s.a >= regalloc_check.FP + 8) high_xmm_to_ext_gpr += 1;
                    } else if (s.rd != 0) direct_low += 1;
                    if (s.rd == 0 and s.next < bytes.len) {
                        const next = dec.decode(s.next).?;
                        if (next.kind == .move and next.a == 0 and next.rd < 16 and next.rd != 0) rax_bounces += 1;
                    }
                }
                pos = s.next;
            }
            try t.expect(direct_low >= 1);
            try t.expect(direct_ext >= 1);
            if (mode == .native) try t.expect(high_xmm_to_ext_gpr >= 1);
            try t.expectEqual(@as(usize, 0), rax_bounces);
            // `vsum_f64x2` fed into `fadd` stays in XMM with zero XMM<->GPR movq roundtrips.
            {
                const fbytes = cm.functionBytes(fsum_id);
                const fdec = check.Decoder{ .code = fbytes };
                var xmm_gpr_moves: usize = 0;
                var fpos: u32 = 0;
                while (fpos < fbytes.len) {
                    const fs = fdec.decode(fpos).?;
                    if (fs.kind == .move and ((fs.rd < 16 and fs.a >= regalloc_check.FP) or
                        (fs.rd >= regalloc_check.FP and fs.a < 16)))
                    {
                        xmm_gpr_moves += 1;
                    }
                    fpos = fs.next;
                }
                try t.expectEqual(@as(usize, 0), xmm_gpr_moves);
            }

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                if (!cpu.avx or (host_cpu.sse4_1 and host_cpu.avx and host_cpu.avx2)) {
                    var arena = try @import("jit.zig").JitArena.load(a, &cm);
                    defer arena.deinit();
                    const abi: lang.CallingConvention = if (mode == .native)
                        .{ .x86_64_sysv = .{} }
                    else
                        .{ .x86_64_win = .{} };
                    const runVec = try arena.getFn(
                        *const fn ([*]const u8, [*]const u8, *[14]u64) callconv(abi) void,
                        extract_id,
                    );
                    const runAlias = try arena.getFn(*const fn ([*]const u8) callconv(abi) u64, alias_sum_id);
                    const runFsum = try arena.getFn(*const fn ([*]const f64, f64) callconv(abi) f64, fsum_id);
                    const b0 = [16]u8{ 1, 2, 0x80, 4, 5, 6, 7, 0xff, 9, 10, 11, 12, 0x90, 14, 15, 16 };
                    const b1 = [16]u8{ 20, 0x81, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 0xfe };
                    const w0 = mem.readInt(u64, b0[0..8], .little);
                    const w1 = mem.readInt(u64, b0[8..16], .little);
                    const y0 = mem.readInt(u64, b1[0..8], .little);
                    const y1 = mem.readInt(u64, b1[8..16], .little);
                    const m0: u64 = (1 << 2) | (1 << 7) | (1 << 12);
                    const m1: u64 = (1 << 1) | (1 << 15);
                    const s32: u64 = @as(u64, mem.readInt(u32, b0[0..4], .little)) +
                        mem.readInt(u32, b0[4..8], .little) +
                        mem.readInt(u32, b0[8..12], .little) +
                        mem.readInt(u32, b0[12..16], .little);
                    var sm: u8 = 0;
                    for (b0) |byte| sm +%= byte;
                    var pc: u64 = 0;
                    for (b1) |byte| pc += @popCount(byte);
                    var sh_bytes: [8]u8 = undefined;
                    for (0..8) |k| {
                        const lane = mem.readInt(u16, b0[2 * k ..][0..2], .little) >> 4;
                        sh_bytes[k] = @truncate(lane);
                    }
                    const sh = mem.readInt(u64, &sh_bytes, .little);
                    var got: [14]u64 = @splat(0);
                    runVec(&b0, &b1, &got);
                    const want = [14]u64{
                        s32, 0xff, sh, 20, y0 +% y1, sm, w1, pc, y1, y0, w0 +% w1, w0, m0, m1,
                    };
                    try t.expectEqualSlices(u64, &want, &got);
                    try t.expectEqual(w0 +% w1, runAlias(&b0));
                    try t.expectEqual(y0 +% y1, runAlias(&b1));
                    const fpair = [2]f64{ 1.5, 2.25 };
                    try t.expectEqual(@as(f64, 4.75), runFsum(&fpair, 1.0));
                }
            }
        }
        // Also exercise spilled `vsum_f64x2` and spilled extractions via register withholding.
        const prev = regalloc.withheld;
        regalloc.withheld = ~@as(u32, 0);
        defer regalloc.withheld = prev;
        var cm_spill = try compileModuleFor(a, &m, mode, .{});
        defer cm_spill.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &cm_spill);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const runFsum = try arena.getFn(*const fn ([*]const f64, f64) callconv(abi) f64, fsum_id);
            const runAlias = try arena.getFn(*const fn ([*]const u8) callconv(abi) u64, alias_sum_id);
            const fpair = [2]f64{ -3.5, 10.25 };
            try t.expectEqual(@as(f64, 8.75), runFsum(&fpair, 2.0));
            const b0 = [16]u8{ 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 };
            try t.expectEqual(
                mem.readInt(u64, b0[0..8], .little) +% mem.readInt(u64, b0[8..16], .little),
                runAlias(&b0),
            );
        }
    }
}

test "x86 narrow32 ALU/mul/shifts/compares eliminate 32-bit mask instructions and REX.W" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. 32-bit narrow ALU + mul + neg + shifts (mimicking Rust u32 arithmetic lowering `op(a,b) & 0xffffffff`).
    const narrow_alu_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "narrow_alu", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const k = try b.param(2);
        const mask32 = try b.constU64(0xffff_ffff);
        const r0 = try b.bitAnd(try b.add(x, y), mask32);
        const r1 = try b.bitAnd(try b.add(r0, try b.constU64(0x9e37_79b9)), mask32);
        const r2 = try b.bitAnd(try b.sub(r1, y), mask32);
        const r3 = try b.bitAnd(try b.sub(try b.constU64(0), r2), mask32);
        const r4 = try b.bitAnd(try b.mul(r3, try b.constU64(0x85eb_ca6b)), mask32);
        const r5 = try b.bitAnd(try b.mul(r4, x), mask32);
        const r6 = try b.bitAnd(try b.bitXor(r5, y), mask32);
        const r7 = try b.bitAnd(try b.bitOr(r6, try b.constU64(0x8000_0001)), mask32);
        const r8 = try b.bitAnd(try b.bitAnd(r7, try b.bitXor(x, try b.constU64(math.maxInt(u64)))), mask32);
        const r9 = try b.bitAnd(try b.shl(r8, try b.constU64(5)), mask32);
        const k31 = try b.bitAnd(k, try b.constU64(31));
        const r10 = try b.bitAnd(try b.shl(r9, k31), mask32);
        const r11 = try b.lsr(try b.bitAnd(r10, mask32), try b.constU64(3));
        const r12 = try b.lsr(try b.bitAnd(r11, mask32), k31);
        const r13 = try b.bitAnd(r12, try b.constU64(0xffff_ff80));
        const r14 = try b.bitAnd(try b.add(try b.shl(r13, try b.constU64(2)), x), mask32);
        try b.ret(r14);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Shift >= 32 negative controls: must NOT fold into 32-bit shift (which wraps count mod 32).
    const shift_over_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "shift_over", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const k = try b.param(1);
        const mask32 = try b.constU64(0xffff_ffff);
        const s_const = try b.bitAnd(try b.shl(x, try b.constU64(32)), mask32);
        const s_var = try b.bitAnd(try b.shl(x, k), mask32);
        const r_var = try b.lsr(try b.bitAnd(x, mask32), k);
        try b.ret(try b.add(try b.add(s_const, s_var), r_var));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Narrow 32-bit unsigned/eq compares (including Option::None niche `0xffffffff`) + signed negative control.
    const cmp32_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "cmp32", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const v0 = try b.load32(p, 0);
        const v1 = try b.load32(p, 4);
        const eq_none = try b.cmp(.cmp_eq, v0, try b.constU64(0xffff_ffff));
        const ult_hi = try b.cmp(.cmp_ult, v0, try b.constU64(0x8000_0000));
        const ule_v = try b.cmp(.cmp_ule, v0, v1);
        const ne_zero = try b.cmp(.cmp_ne, v1, try b.constU64(0));
        // Signed 64-bit compare against 0x8000_0000: must stay 64-bit (`0xffff_ffff > 0x8000_0000` in signed i64).
        const slt_hi = try b.cmp(.cmp_lt, v0, try b.constU64(0x8000_0000));
        const packed0 = try b.add(eq_none, try b.shl(ult_hi, try b.constU64(1)));
        const packed1 = try b.add(packed0, try b.shl(ule_v, try b.constU64(2)));
        const packed2 = try b.add(packed1, try b.shl(ne_zero, try b.constU64(3)));
        try b.ret(try b.add(packed2, try b.shl(slt_hi, try b.constU64(4))));
        break :blk try m.addFunction(a, try b.finish());
    };

    const host_cpu = CpuFeatures.native();
    const cpus = [_]CpuFeatures{ .{}, .{ .bmi1 = true, .bmi2 = true } };
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for (cpus) |cpu| {
            var cm = try compileModuleFor(a, &m, mode, cpu);
            defer cm.deinit(a);
            // Every `op & 0xffffffff` in `narrow_alu` folded into a 32-bit op -> zero standalone `.mask` instructions.
            const alu_bytes = cm.functionBytes(narrow_alu_id);
            const dec = check.Decoder{ .code = alu_bytes };
            var masks: usize = 0;
            var pos: u32 = 0;
            while (pos < alu_bytes.len) {
                const s = dec.decode(pos).?;
                if (s.kind == .mask and s.keep == 0xffff_ffff) masks += 1;
                pos = s.next;
            }
            try t.expectEqual(@as(usize, 0), masks);
            // `v0 == 0xffffffff` emits compact 3-byte `cmp r32, -1` (`83 f8+r ff`), no `mov r10d, 0xffffffff`.
            const cmp_bytes = cm.functionBytes(cmp32_id);
            try t.expectEqual(@as(usize, 0), mem.count(u8, cmp_bytes, "\xff\xff\xff\xff"));

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                if (!cpu.bmi1 or (host_cpu.bmi1 and host_cpu.bmi2)) {
                    var arena = try @import("jit.zig").JitArena.load(a, &cm);
                    defer arena.deinit();
                    const abi: lang.CallingConvention = if (mode == .native)
                        .{ .x86_64_sysv = .{} }
                    else
                        .{ .x86_64_win = .{} };
                    const runAlu = try arena.getFn(*const fn (u64, u64, u64) callconv(abi) u64, narrow_alu_id);
                    const runOver = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, shift_over_id);
                    const runCmp = try arena.getFn(*const fn (*const [2]u32) callconv(abi) u64, cmp32_id);

                    const inputs = [_][3]u64{
                        .{ 0, 0, 0 },
                        .{ 0xdead_beef_8000_0001, 0xcafe_babe_ffff_ffff, 37 },
                        .{ 0xffff_ffff_ffff_ffff, 0x1234_5678_9abc_def0, 31 },
                        .{ 0x1111_2222_0000_0007, 0x3333_4444_7fff_ffff, 13 },
                    };
                    for (inputs) |inp| {
                        const x = inp[0];
                        const y = inp[1];
                        const k = inp[2];
                        const r0: u32 = @truncate(x +% y);
                        const r1: u32 = r0 +% 0x9e37_79b9;
                        const r2: u32 = r1 -% @as(u32, @truncate(y));
                        const r3: u32 = 0 -% r2;
                        const r4: u32 = r3 *% 0x85eb_ca6b;
                        const r5: u32 = r4 *% @as(u32, @truncate(x));
                        const r6: u32 = r5 ^ @as(u32, @truncate(y));
                        const r7: u32 = r6 | 0x8000_0001;
                        const r8: u32 = r7 & ~@as(u32, @truncate(x));
                        const r9: u32 = r8 << 5;
                        const k31: u5 = @truncate(k & 31);
                        const r10: u32 = r9 << k31;
                        const r11: u32 = r10 >> 3;
                        const r12: u32 = r11 >> k31;
                        const r13: u32 = r12 & 0xffff_ff80;
                        const r14: u32 = (r13 << 2) +% @as(u32, @truncate(x));
                        try t.expectEqual(@as(u64, r14), runAlu(x, y, k));
                    }
                    // Shift >= 32 must produce 0, never wrap count mod 32.
                    try t.expectEqual(@as(u64, 0), runOver(0xdead_beef_ffff_ffff, 32));
                    try t.expectEqual(@as(u64, 0), runOver(0xdead_beef_ffff_ffff, 33));
                    try t.expectEqual(
                        @as(u64, ((0x1234_5678 << 4) & 0xffff_ffff) + (0x1234_5678 >> 4)),
                        runOver(0xaaaa_bbbb_1234_5678, 4),
                    );
                    const cmp_cases = [_][2]u32{
                        .{ 0xffff_ffff, 0 },
                        .{ 0x7fff_ffff, 0x8000_0000 },
                        .{ 0x8000_0000, 0x8000_0000 },
                        .{ 0, 1 },
                    };
                    for (cmp_cases) |pair| {
                        const v0: u64 = pair[0];
                        const v1: u64 = pair[1];
                        const want: u64 = @as(u64, @intFromBool(v0 == 0xffff_ffff)) |
                            (@as(u64, @intFromBool(v0 < 0x8000_0000)) << 1) |
                            (@as(u64, @intFromBool(v0 <= v1)) << 2) |
                            (@as(u64, @intFromBool(v1 != 0)) << 3) |
                            (@as(u64, @intFromBool(@as(i64, @bitCast(v0)) < 0x8000_0000)) << 4);
                        try t.expectEqual(want, runCmp(&pair));
                    }
                }
            }
        }
    }
}

test "x86 constant udiv/urem/sdiv strength reduction matches hardware division across extremes" {
    const t = testing;
    const a = t.allocator;
    const u_divs = [_]u64{
        1,                       2,                3,                 5,                 7,
        8,                       10,               100,               256,               1000,
        65536,                   1_000_000_007,    @as(u64, 1) << 32, @as(u64, 1) << 33, @as(u64, 1) << 63,
        (@as(u64, 1) << 63) + 1, math.maxInt(u64),
    };
    const s_divs = [_]i64{
        1,                 -1,               2,    -2,    3,
        -3,                7,                -7,   8,     -8,
        10,                -10,              1000, -1000, math.maxInt(i64),
        -math.maxInt(i64), math.minInt(i64),
    };
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var udiv_ids: [u_divs.len]u32 = undefined;
    var urem_ids: [u_divs.len]u32 = undefined;
    var sdiv_ids: [s_divs.len]u32 = undefined;
    for (u_divs, 0..) |d, k| {
        var bq = try ssa.SsaBuilder.init(a, "udiv_c", &.{.u64}, .u64);
        defer bq.deinit();
        bq.switchToBlock(try bq.createBlock());
        try bq.ret(try bq.udiv(try bq.param(0), try bq.constU64(d)));
        udiv_ids[k] = try m.addFunction(a, try bq.finish());

        var br = try ssa.SsaBuilder.init(a, "urem_c", &.{.u64}, .u64);
        defer br.deinit();
        br.switchToBlock(try br.createBlock());
        try br.ret(try br.urem(try br.param(0), try br.constU64(d)));
        urem_ids[k] = try m.addFunction(a, try br.finish());
    }
    for (s_divs, 0..) |d, k| {
        var bs = try ssa.SsaBuilder.init(a, "sdiv_c", &.{.u64}, .u64);
        defer bs.deinit();
        bs.switchToBlock(try bs.createBlock());
        try bs.ret(try bs.sdiv(try bs.param(0), try bs.constU64(@bitCast(d))));
        sdiv_ids[k] = try m.addFunction(a, try bs.finish());
    }

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var cm = try compileModule(a, &m, mode);
        defer cm.deinit(a);
        // Zero hardware `div`/`idiv` instructions across all constant-divisor functions.
        for (0..m.functions.items.len) |fn_id| {
            const code = cm.functionBytes(@intCast(fn_id));
            const dec = check.Decoder{ .code = code };
            var pos: u32 = 0;
            while (pos < code.len) {
                const s = dec.decode(pos).?;
                // `div`/`idiv` are the only decoded ops reading `rdx` (`c == 2`) and writing `rax`/`rdx`.
                try t.expect(!(s.kind == .op and s.rd == 0 and s.rd2 == 2 and s.c == 2));
                pos = s.next;
            }
        }
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &cm);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const u_vals = [_]u64{
                0,                     1,                     2,                     6,
                7,                     8,                     9,                     10,
                14,                    15,                    255,                   256,
                999,                   1000,                  1001,                  0xffff_ffff,
                0x1_0000_0000,         0x7fff_ffff_ffff_fffe, 0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000,
                0x8000_0000_0000_0001, 0xffff_ffff_ffff_fffe, 0xffff_ffff_ffff_ffff,
            };
            for (u_divs, 0..) |d, k| {
                const runQ = try arena.getFn(*const fn (u64) callconv(abi) u64, udiv_ids[k]);
                const runR = try arena.getFn(*const fn (u64) callconv(abi) u64, urem_ids[k]);
                for (u_vals) |x| {
                    try t.expectEqual(x / d, runQ(x));
                    try t.expectEqual(x % d, runR(x));
                }
            }
            const s_vals = [_]i64{
                0,     1,                    -1,               2,                    -2,
                6,     -6,                   7,                -7,                   8,
                -8,    10,                   -10,              14,                   -14,
                999,   -999,                 1000,             -1000,                1001,
                -1001, math.maxInt(i64) - 1, math.maxInt(i64), math.minInt(i64) + 1, math.minInt(i64),
            };
            for (s_divs, 0..) |d, k| {
                const runS = try arena.getFn(*const fn (i64) callconv(abi) i64, sdiv_ids[k]);
                for (s_vals) |x| {
                    const want: i64 = if (x == math.minInt(i64) and d == -1) math.minInt(i64) else @divTrunc(x, d);
                    try t.expectEqual(want, runS(x));
                }
            }
        }
    }
}

test "x86 frameless push/pop leaf preserves 16-byte stack alignment and framed push/pop saves bytes" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Leaf with 16-byte aligned stack_alloc + high register pressure (callee-saved GPRs + body frame, no rbp).
    const leaf_align_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "leaf_align", &.{ .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        var p: [6]u32 = undefined;
        for (0..6) |k| p[k] = try b.param(@intCast(k));
        const slot = try b.stackAlloc(16, 16);
        const v0 = try b.add(p[0], p[1]);
        const v1 = try b.add(p[2], p[3]);
        const v2 = try b.add(p[4], p[5]);
        const v3 = try b.add(p[0], p[5]);
        try b.store64(slot, try b.add(v0, v1), 0);
        try b.store64(slot, try b.add(v2, v3), 8);
        const addr = try b.reinterpret(slot, .u64);
        const misalign = try b.bitAnd(addr, try b.constU64(15));
        const sum = try b.add(try b.load64(slot, 0), try b.load64(slot, 8));
        try b.ret(try b.add(sum, try b.shl(misalign, try b.constU64(48))));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Non-leaf with 2 live values across an indirect call (framed push/pop for callee-saved GPRs).
    const helper_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "helper", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(1)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const framed_push_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "framed_push", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const z = try b.param(2);
        const got = try b.callIndirect(try b.fnPtr(helper_id), .u64, &.{z});
        try b.ret(try b.add(got, try b.add(x, y)));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var cm = try compileModule(a, &m, mode);
        defer cm.deinit(a);
        const leaf_bytes = cm.functionBytes(leaf_align_id);
        try t.expect(!mem.startsWith(u8, leaf_bytes, "\x55\x48\x89\xe5"));
        const framed_bytes = cm.functionBytes(framed_push_id);
        try t.expect(mem.startsWith(u8, framed_bytes, "\x55\x48\x89\xe5"));
        const fdec = check.Decoder{ .code = framed_bytes };
        var pushes: usize = 0;
        var pops: usize = 0;
        var pos: u32 = 0;
        while (pos < framed_bytes.len) {
            const s = fdec.decode(pos).?;
            if (s.kind == .push) pushes += 1;
            if (s.kind == .pop) pops += 1;
            pos = s.next;
        }
        // push rbp + at least 2 callee-saved GPR pushes, matched by equal pops.
        try t.expect(pushes >= 3 and pushes == pops);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &cm);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const runLeaf = try arena.getFn(*const fn (u64, u64, u64, u64, u64, u64) callconv(abi) u64, leaf_align_id);
            const runFramed = try arena.getFn(*const fn (u64, u64, u64) callconv(abi) u64, framed_push_id);
            // High 16 bits hold `(addr & 15)` -> must be 0 (16-byte aligned stack_alloc in frameless leaf!).
            const got_leaf = runLeaf(10, 20, 30, 40, 50, 60);
            try t.expectEqual(@as(u64, (10 + 20) + (30 + 40) + (50 + 60) + (10 + 60)), got_leaf);
            try t.expectEqual(@as(u64, 100 + 200 + 301), runFramed(100, 200, 300));
        }
    }
}

test "x86 AVX-512 emits native rotates, 64-bit mul/sar, popcount, and ternary select across 128/256-bit" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. 256-bit paired vector rotates (`vprold`, `vprolq`), 64-bit multiply (`vpmullq`),
    //    and 64-bit arithmetic right shift (`vpsraq`).
    const wide_ops_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "avx512_wide_ops", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const pout = try b.param(2);
        const a0 = try b.load128(.u64x2, pa, 0);
        const a1 = try b.load128(.u64x2, pa, 16);
        const b0 = try b.load128(.u64x2, pb, 0);
        const b1 = try b.load128(.u64x2, pb, 16);
        // 32-bit rotate -> 64-bit rotate -> 64-bit multiply -> 64-bit arithmetic right shift.
        const r32_0 = try b.turned(.vroli, a0, .{ .width = 32, .by = 7 });
        const r32_1 = try b.turned(.vroli, a1, .{ .width = 32, .by = 7 });
        const r64_0 = try b.turned(.vroli, r32_0, .{ .width = 64, .by = 19 });
        const r64_1 = try b.turned(.vroli, r32_1, .{ .width = 64, .by = 19 });
        const mul_0 = try b.v128(.vmul_u64x2, r64_0, b0);
        const mul_1 = try b.v128(.vmul_u64x2, r64_1, b1);
        const sar_0 = try b.turned(.vsari, mul_0, .{ .width = 64, .by = 11 });
        const sar_1 = try b.turned(.vsari, mul_1, .{ .width = 64, .by = 11 });
        try b.store128(pout, sar_0, 0);
        try b.store128(pout, sar_1, 16);
        try b.ret(null);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. 128-bit `vshr_i64x2` (`vpsravq`), `vpopcnt128` (`vpopcntq`), `vcnt128` (`vpopcntb`), and `vpick128`
    //    (`vpternlogq`).
    const scalar_bits_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "avx512_bits", &.{ .ptr, .ptr, .ptr, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const pm = try b.param(2);
        const pout = try b.param(3);
        const va = try b.load128(.u64x2, pa, 0);
        const vb = try b.load128(.u64x2, pb, 0);
        const vm = try b.load128(.u64x2, pm, 0);
        const vs = try b.v128(.vshr_i64x2, va, vb);
        const sel = try b.v128(.vxor128, va, try b.v128(.vand128, vm, try b.v128(.vxor128, vs, va)));
        const vc = try b.v128(.vcnt128, sel, ssa.NONE);
        try b.store128(pout, sel, 0);
        try b.store128(pout, vc, 16);
        const pop = try b.v128(.vpopcnt128, sel, ssa.NONE);
        try b.ret(pop);
        break :blk try m.addFunction(a, try b.finish());
    };

    const avx2_cpu: CpuFeatures = .{ .sse4_1 = true, .avx = true, .avx2 = true, .fma = true };
    const avx512_vl_only: CpuFeatures = .{
        .sse4_1 = true,
        .avx = true,
        .avx2 = true,
        .fma = true,
        .avx512f = true,
        .avx512vl = true,
    };
    const avx512_full: CpuFeatures = .{
        .sse4_1 = true,
        .avx = true,
        .avx2 = true,
        .fma = true,
        .avx512f = true,
        .avx512bw = true,
        .avx512dq = true,
        .avx512vl = true,
        .avx512vpopcntdq = true,
        .avx512bitalg = true,
    };

    const EvexCounts = struct {
        vprold: usize = 0,
        vprolq: usize = 0,
        vpmullq: usize = 0,
        vpsraq: usize = 0,
        vpsravq: usize = 0,
        vpopcntq: usize = 0,
        vpopcntb: usize = 0,
        vpternlogq: usize = 0,
        any_evex: usize = 0,
    };
    const inspect = struct {
        fn scan(bytes: []const u8) EvexCounts {
            var counts: EvexCounts = .{};
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (bytes[pos] == 0x62) {
                    counts.any_evex += 1;
                    const map = bytes[pos + 1] & 3;
                    const w = (bytes[pos + 2] >> 7) & 1;
                    const op = bytes[pos + 4];
                    const ext = (bytes[pos + 5] >> 3) & 7;
                    if (map == 1 and op == 0x72 and ext == 1 and w == 0) counts.vprold += 1;
                    if (map == 1 and op == 0x72 and ext == 1 and w == 1) counts.vprolq += 1;
                    if (map == 1 and op == 0x72 and ext == 4 and w == 1) counts.vpsraq += 1;
                    if (map == 2 and op == 0x40 and w == 1) counts.vpmullq += 1;
                    if (map == 2 and op == 0x46 and w == 1) counts.vpsravq += 1;
                    if (map == 2 and op == 0x54 and w == 0) counts.vpopcntb += 1;
                    if (map == 2 and op == 0x55 and w == 1) counts.vpopcntq += 1;
                    if (map == 3 and op == 0x25 and w == 1) counts.vpternlogq += 1;
                }
                pos = s.next;
            }
            return counts;
        }
    }.scan;

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var cm_avx2 = try compileModuleFor(a, &m, mode, avx2_cpu);
        defer cm_avx2.deinit(a);
        var cm_vl = try compileModuleFor(a, &m, mode, avx512_vl_only);
        defer cm_vl.deinit(a);
        var cm_full = try compileModuleFor(a, &m, mode, avx512_full);
        defer cm_full.deinit(a);

        // AVX2 baseline emits zero EVEX bytes.
        try t.expectEqual(@as(usize, 0), inspect(cm_avx2.functionBytes(wide_ops_id)).any_evex);
        try t.expectEqual(@as(usize, 0), inspect(cm_avx2.functionBytes(scalar_bits_id)).any_evex);

        // AVX-512F+VL without DQ/VPOPCNTDQ/BITALG emits rotates/sar/ternlog, never vpmullq/vpopcnt*.
        const vl_wide = inspect(cm_vl.functionBytes(wide_ops_id));
        try t.expect(vl_wide.vprold >= 1 and vl_wide.vprolq >= 1 and vl_wide.vpsraq >= 1);
        try t.expectEqual(@as(usize, 0), vl_wide.vpmullq);
        const vl_bits = inspect(cm_vl.functionBytes(scalar_bits_id));
        try t.expect(vl_bits.vpsravq >= 1 and vl_bits.vpternlogq >= 1);
        try t.expectEqual(@as(usize, 0), vl_bits.vpopcntq);
        try t.expectEqual(@as(usize, 0), vl_bits.vpopcntb);

        // Full AVX-512 emits all native instructions and shrinks code size vs AVX2.
        const full_wide = inspect(cm_full.functionBytes(wide_ops_id));
        try t.expect(full_wide.vprold >= 1 and
            full_wide.vprolq >= 1 and
            full_wide.vpmullq >= 1 and
            full_wide.vpsraq >= 1);
        try t.expect(cm_full.functionBytes(wide_ops_id).len < cm_avx2.functionBytes(wide_ops_id).len);

        const full_bits = inspect(cm_full.functionBytes(scalar_bits_id));
        try t.expect(full_bits.vpsravq >= 1 and
            full_bits.vpternlogq >= 1 and
            full_bits.vpopcntq >= 1 and
            full_bits.vpopcntb >= 1);
        try t.expect(cm_full.functionBytes(scalar_bits_id).len < cm_avx2.functionBytes(scalar_bits_id).len);

        // Negative control: regalloc_check must reject swapping (mask, yes) OR (yes, no) on vpternlogq 0xca.
        if (mode == .native) {
            const SwapKind = enum { swap_mask_yes, swap_yes_no };
            const SwapCtx = struct {
                w: check.Witness,
                kind: SwapKind,
                saw_pick: bool = false,
                rejected: bool = false,

                fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                    const self: *@This() = @fieldParentPtr("w", w);
                    const Wrap = struct {
                        inner: check.Decoder,
                        kind: SwapKind,
                        saw: *bool,

                        pub fn decode(d: @This(), pos: u32) ?regalloc_check.Step {
                            var s = d.inner.decode(pos) orelse return null;
                            if (s.order == .pick3) {
                                d.saw.* = true;
                                switch (d.kind) {
                                    .swap_mask_yes => mem.swap(u8, &s.a, &s.c),
                                    .swap_yes_no => mem.swap(u8, &s.b, &s.c),
                                }
                            }
                            return s;
                        }
                    };
                    var seen = false;
                    var arena = heap.ArenaAllocator.init(testing.allocator);
                    defer arena.deinit();
                    const err = regalloc_check.For(Wrap).prove(
                        arena.allocator(),
                        in,
                        .{ .inner = isa, .kind = self.kind, .saw = &seen },
                    );
                    if (seen) {
                        self.saw_pick = true;
                        self.rejected = err == error.WrongAllocation;
                    }
                }
            };
            for ([_]SwapKind{ .swap_mask_yes, .swap_yes_no }) |kind| {
                var ctx: SwapCtx = .{ .w = .{ .see = SwapCtx.see }, .kind = kind };
                check.witness = &ctx.w;
                defer check.witness = null;
                var cm_check = try compileModuleFor(a, &m, .native, avx512_full);
                defer cm_check.deinit(a);
                try t.expect(ctx.saw_pick and ctx.rejected);
            }
        }

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            const host = CpuFeatures.native();
            if (host.sse4_1 and host.avx and host.avx2 and host.fma and host.avx512f and host.avx512bw and
                host.avx512dq and host.avx512vl and host.avx512vpopcntdq and host.avx512bitalg)
            {
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var a_avx2 = try @import("jit.zig").JitArena.load(a, &cm_avx2);
                defer a_avx2.deinit();
                var a_512 = try @import("jit.zig").JitArena.load(a, &cm_full);
                defer a_512.deinit();
                const WideFn = *const fn ([*]const u64, [*]const u64, [*]u64) callconv(abi) void;
                const BitsFn = *const fn ([*]const u64, [*]const u64, [*]const u64, [*]u64) callconv(abi) u64;
                const in_a = [4]u64{
                    0x8123_4567_89ab_cdef,
                    0xfedc_ba98_7654_3210,
                    0x0102_0304_8080_90a0,
                    0xffff_0000_5555_aaaa,
                };
                const in_b = [4]u64{
                    0x0000_0001_0000_0003,
                    0x9e37_79b9_7f4a_7c15,
                    0x0000_0000_0000_0007,
                    0x8000_0000_0000_0045,
                };
                const in_m = [2]u64{ 0xffff_0000_ffff_0000, 0x0f0f_0f0f_f0f0_f0f0 };
                var out2 = [4]u64{ 0, 0, 0, 0 };
                var out5 = [4]u64{ 0, 0, 0, 0 };
                (try a_avx2.getFn(WideFn, wide_ops_id))(&in_a, &in_b, &out2);
                (try a_512.getFn(WideFn, wide_ops_id))(&in_a, &in_b, &out5);
                try t.expectEqualSlices(u64, &out2, &out5);

                var bits2 = [4]u64{ 0, 0, 0, 0 };
                var bits5 = [4]u64{ 0, 0, 0, 0 };
                const shifts = [2]u64{ 67, 13 }; // tests modulo-64 shift wrapping + sign extension
                const p2 = (try a_avx2.getFn(BitsFn, scalar_bits_id))(&in_a, &shifts, &in_m, &bits2);
                const p5 = (try a_512.getFn(BitsFn, scalar_bits_id))(&in_a, &shifts, &in_m, &bits5);
                try t.expectEqual(p2, p5);
                try t.expectEqualSlices(u64, &bits2, &bits5);
            }
        }
    }
}

test "x86 AVX-512 32-register vector bank allocates xmm16..31, avoids Win64 saves, and handles VEX-only ops" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. 20 simultaneously live 128-bit vectors in a loop, mixing EVEX-native ops with VEX-only compares/pmovmskb.
    const pressure_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "vec20_pressure", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        for (0..20) |k| try b.writeVar(@intCast(k), entry, try b.load128(.u32x4, p, @intCast(k * 16)));
        try b.writeVar(20, entry, n);
        try b.jump(head);
        b.switchToBlock(head);
        var vs: [20]u32 = undefined;
        for (0..20) |k| vs[k] = try b.readVar(@intCast(k), head);
        for (0..20) |k| {
            const next = vs[(k + 1) % 20];
            const updated = if (k == 18)
                try b.v128(.veq_u32x4, vs[k], next)
            else if (k == 19)
                try b.v128(.vgt_i32x4, vs[k], next)
            else if (k % 3 == 0)
                try b.turned(.vroli, try b.v128(.vadd_u32x4, vs[k], next), .{ .width = 32, .by = 5 })
            else
                try b.v128(.vadd_u32x4, vs[k], next);
            try b.writeVar(@intCast(k), head, updated);
        }
        const left = try b.sub(try b.readVar(20, head), try b.constU64(1));
        try b.writeVar(20, head, left);
        try b.branch(left, head, exit);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        var acc = try b.constU64(0);
        for (0..20) |k| {
            const v = try b.readVar(@intCast(k), exit);
            try b.store128(p, v, @intCast(k * 16));
            acc = try b.add(acc, try b.v128(.vmask_u8x16, v, ssa.NONE));
        }
        try b.ret(acc);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. 12 simultaneously live vectors: on Win64 AVX-512 all 12 fit in caller-saved xmm4/5/16..25 (0 saves!).
    const win_nosave_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "vec12_win_nosave", &.{ .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        for (0..12) |k| try b.writeVar(@intCast(k), entry, try b.load128(.u32x4, p, @intCast(k * 16)));
        try b.writeVar(12, entry, n);
        try b.jump(head);
        b.switchToBlock(head);
        var vs: [12]u32 = undefined;
        for (0..12) |k| vs[k] = try b.readVar(@intCast(k), head);
        for (0..12) |k| try b.writeVar(@intCast(k), head, try b.v128(.vadd_u32x4, vs[k], vs[(k + 1) % 12]));
        const left = try b.sub(try b.readVar(12, head), try b.constU64(1));
        try b.writeVar(12, head, left);
        try b.branch(left, head, exit);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        for (0..12) |k| try b.store128(p, try b.readVar(@intCast(k), exit), @intCast(k * 16));
        try b.ret(null);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Cross-call live vectors where callee overwrites xmm16..31.
    const callee_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "clobber_hi_callee", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const scratch_p = try b.param(0);
        const x = try b.param(1);
        var vs: [20]u32 = undefined;
        for (0..20) |k| vs[k] = try b.load128(.u32x4, scratch_p, @intCast(k * 16));
        for (0..20) |k| vs[k] = try b.v128(.vadd_u32x4, vs[k], vs[(k + 1) % 20]);
        var acc = try b.add(x, try b.constU64(1));
        for (0..20) |k| acc = try b.add(acc, try b.v128(.vsum_u32x4, vs[k], ssa.NONE));
        try b.ret(acc);
        break :blk try m.addFunction(a, try b.finish());
    };
    const cross_call_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "vec_cross_call", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const scratch_p = try b.param(1);
        const x = try b.param(2);
        var vs: [18]u32 = undefined;
        for (0..18) |k| vs[k] = try b.load128(.u32x4, p, @intCast(k * 16));
        const r = try b.call(callee_id, .u64, &.{ scratch_p, x });
        var sum = vs[0];
        for (1..18) |k| sum = try b.v128(.vadd_u32x4, sum, vs[k]);
        try b.store128(p, sum, 0);
        try b.ret(r);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 4. High-register 256-bit `vmla_f64x2` (`vfmadd231pd acc, lhs, rhs` = `acc + lhs * rhs`) across ymm16..31.
    const fma_hi_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "fma_hi_ymm", &.{ .ptr, .ptr, .ptr }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const pa = try b.param(0);
        const pb = try b.param(1);
        const pacc = try b.param(2);
        const lhs = try b.stackAlloc(32, 32);
        const rhs = try b.stackAlloc(32, 32);
        _ = try b.vector(.vload128, pa, ssa.NONE, lhs);
        b.insts.items(.aux)[b.insts.len - 1] |= ssa.VectorOp.wide_flag;
        _ = try b.vector(.vload128, pb, ssa.NONE, rhs);
        b.insts.items(.aux)[b.insts.len - 1] |= ssa.VectorOp.wide_flag;
        var accs: [16]u32 = undefined;
        for (0..16) |k| {
            accs[k] = try b.stackAlloc(32, 32);
            const off = try b.add(pacc, try b.constU64(@intCast(k * 32)));
            _ = try b.vector(.vload128, off, ssa.NONE, accs[k]);
            b.insts.items(.aux)[b.insts.len - 1] |= ssa.VectorOp.wide_flag;
        }
        for (0..16) |k| {
            _ = try b.vector(.vmla_f64x2, lhs, rhs, accs[k]);
            b.insts.items(.aux)[b.insts.len - 1] |= ssa.VectorOp.wide_flag;
        }
        for (0..16) |k| {
            const off = try b.add(pacc, try b.constU64(@intCast(k * 32)));
            _ = try b.vector(.vstore128, accs[k], off, ssa.NONE);
            b.insts.items(.aux)[b.insts.len - 1] |= ssa.VectorOp.wide_flag;
        }
        try b.ret(null);
        break :blk try m.addFunction(a, try b.finish());
    };

    const countHiRegs = struct {
        fn scan(bytes: []const u8) struct { hi_refs: usize, win_saves: usize, evex_fma231: usize, evex_fma213: usize } {
            const dec = check.Decoder{ .code = bytes };
            var hi_refs: usize = 0;
            var win_saves: usize = 0;
            var evex_fma231: usize = 0;
            var evex_fma213: usize = 0;
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (bytes[pos] == 0x62 and (bytes[pos + 1] & 3) == 2 and (bytes[pos + 2] & 0x80) != 0) {
                    if (bytes[pos + 4] == 0xb8) evex_fma231 += 1;
                    if (bytes[pos + 4] == 0xa8) evex_fma213 += 1;
                }
                for ([_]u8{ s.rd, s.a, s.b, s.c }) |r| {
                    if (r >= regalloc_check.FP + 16 and r < regalloc_check.FP + 32) hi_refs += 1;
                }
                if (s.kind == .store and s.base == regalloc_check.SP and s.width == 16 and
                    s.a >= regalloc_check.FP + 6 and s.a < regalloc_check.FP + 16)
                {
                    win_saves += 1;
                }
                pos = s.next;
            }
            return .{
                .hi_refs = hi_refs,
                .win_saves = win_saves,
                .evex_fma231 = evex_fma231,
                .evex_fma213 = evex_fma213,
            };
        }
    }.scan;

    const avx2_cpu: CpuFeatures = .{ .sse4_1 = true, .avx = true, .avx2 = true, .fma = true };
    const avx512_no_bw: CpuFeatures = .{
        .sse4_1 = true,
        .avx = true,
        .avx2 = true,
        .fma = true,
        .avx512f = true,
        .avx512vl = true,
    };
    const avx512_bw: CpuFeatures = .{
        .sse4_1 = true,
        .avx = true,
        .avx2 = true,
        .fma = true,
        .avx512f = true,
        .avx512bw = true,
        .avx512dq = true,
        .avx512vl = true,
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var cm2 = try compileModuleFor(a, &m, mode, avx2_cpu);
        defer cm2.deinit(a);
        try t.expectEqual(@as(usize, 0), countHiRegs(cm2.functionBytes(pressure_id)).hi_refs);

        for ([_]CpuFeatures{ avx512_no_bw, avx512_bw }) |cpu| {
            var cm5 = try compileModuleFor(a, &m, mode, cpu);
            defer cm5.deinit(a);
            const st = countHiRegs(cm5.functionBytes(pressure_id));
            try t.expect(st.hi_refs >= 8);
            const nosave = countHiRegs(cm5.functionBytes(win_nosave_id));
            if (mode == .native_windows) {
                // All 12 live vectors fit in caller-saved xmm4, xmm5, xmm16..25 with zero Win64 prologue saves.
                try t.expectEqual(@as(usize, 0), nosave.win_saves);
                try t.expect(nosave.hi_refs >= 4);
            }
            // Callee clobbers high registers; high-register FMA uses vfmadd231pd (never vfmadd213pd).
            try t.expect(countHiRegs(cm5.functionBytes(callee_id)).hi_refs >= 4);
            const fma_st = countHiRegs(cm5.functionBytes(fma_hi_id));
            try t.expect(fma_st.evex_fma231 >= 4);
            try t.expectEqual(@as(usize, 0), fma_st.evex_fma213);
            _ = cm5.functionBytes(cross_call_id);
        }

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            const host = CpuFeatures.native();
            if (host.avx and host.avx2 and host.fma and host.avx512f and host.avx512vl) {
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                var cm5 = try compileModuleFor(a, &m, mode, avx512_no_bw);
                defer cm5.deinit(a);
                var a2 = try @import("jit.zig").JitArena.load(a, &cm2);
                defer a2.deinit();
                var a5 = try @import("jit.zig").JitArena.load(a, &cm5);
                defer a5.deinit();
                const RunFn = *const fn ([*]u32, u64) callconv(abi) u64;
                const CallFn = *const fn ([*]u32, [*]const u32, u64) callconv(abi) u64;
                const FmaFn = *const fn ([*]const f64, [*]const f64, [*]f64) callconv(abi) void;
                var buf2: [20 * 4]u32 = undefined;
                var buf5: [20 * 4]u32 = undefined;
                for (&buf2, 0..) |*slot, idx| slot.* = @intCast(idx * 0x0101_0001 + 7);
                @memcpy(&buf5, &buf2);
                const r2 = (try a2.getFn(RunFn, pressure_id))(&buf2, 4);
                const r5 = (try a5.getFn(RunFn, pressure_id))(&buf5, 4);
                try t.expectEqual(r2, r5);
                try t.expectEqualSlices(u32, &buf2, &buf5);

                // Cross-call parity when callee actively overwrites xmm16..31.
                var call_buf2: [20 * 4]u32 = undefined;
                var call_buf5: [20 * 4]u32 = undefined;
                var scratch_buf: [20 * 4]u32 = undefined;
                for (&call_buf2, 0..) |*slot, idx| slot.* = @intCast(idx * 17 + 3);
                for (&scratch_buf, 0..) |*slot, idx| slot.* = @intCast(idx * 31 + 11);
                @memcpy(&call_buf5, &call_buf2);
                const cr2 = (try a2.getFn(CallFn, cross_call_id))(&call_buf2, &scratch_buf, 42);
                const cr5 = (try a5.getFn(CallFn, cross_call_id))(&call_buf5, &scratch_buf, 42);
                try t.expectEqual(cr2, cr5);
                try t.expectEqualSlices(u32, &call_buf2, &call_buf5);

                // High-register 256-bit FMA: distinct acc=5, lhs=2, rhs=3 => 5 + 2*3 = 11 (not 5*2 + 3 = 13).
                const flhs = [4]f64{ 2.0, -3.5, 4.0, 1.25 };
                const frhs = [4]f64{ 3.0, 5.0, -2.5, 8.0 };
                var facc2: [16 * 4]f64 = undefined;
                var facc5: [16 * 4]f64 = undefined;
                for (&facc2, 0..) |*slot, idx| slot.* = 5.0 + @as(f64, @floatFromInt(idx));
                @memcpy(&facc5, &facc2);
                (try a2.getFn(FmaFn, fma_hi_id))(&flhs, &frhs, &facc2);
                (try a5.getFn(FmaFn, fma_hi_id))(&flhs, &frhs, &facc5);
                for (facc2, facc5) |w, g| try t.expectEqual(@as(u64, @bitCast(w)), @as(u64, @bitCast(g)));
                try t.expectEqual(@as(f64, 11.0), facc5[0]);
            }
        }
    }
}

test "x86 two-address coalescing eliminates reg-reg moves on ALU, shift, and FP loop chains" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. GP loop with two-address chain (`sub`, `bit_xor`, `shl`, `bit_or`, `mul`).
    const gp_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "gp_coalesce", &.{ .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const seed = try b.param(1);
        const k1 = try b.param(2);
        const k2 = try b.param(3);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        try b.writeVar(0, entry, n);
        try b.writeVar(1, entry, seed);
        try b.jump(loop);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const acc = try b.readVar(1, loop);
        const s1 = try b.sub(acc, k1);
        const s2 = try b.bitXor(s1, k2);
        const s3 = try b.shl(s2, try b.constU64(1));
        const s4 = try b.bitOr(s3, k1);
        const next_acc = try b.mul(s4, k2);
        const next_i = try b.sub(i, try b.constU64(1));
        try b.writeVar(0, loop, next_i);
        try b.writeVar(1, loop, next_acc);
        try b.branch(next_i, loop, exit);
        try b.sealBlock(loop);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(next_acc);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Scalar FP loop with `fadd`, `fmul`, `fsub`, `fdiv` phi accumulator.
    const fp_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "fp_coalesce", &.{ .u64, .f64, .f64, .f64 }, .f64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const init_v = try b.param(1);
        const c1 = try b.param(2);
        const c2 = try b.param(3);
        try b.declareVar(0, .u64);
        try b.declareVar(1, .f64);
        try b.writeVar(0, entry, n);
        try b.writeVar(1, entry, init_v);
        try b.jump(loop);
        b.switchToBlock(loop);
        const i = try b.readVar(0, loop);
        const acc = try b.readVar(1, loop);
        const t1 = try b.fadd(acc, c1);
        const t2 = try b.fmul(t1, c2);
        const t3 = try b.fsub(t2, c1);
        const next_acc = try b.fdiv(t3, c2);
        const next_i = try b.sub(i, try b.constU64(1));
        try b.writeVar(0, loop, next_i);
        try b.writeVar(1, loop, next_acc);
        try b.branch(next_i, loop, exit);
        try b.sealBlock(loop);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(next_acc);
        break :blk try m.addFunction(a, try b.finish());
    };

    const host_cpu = CpuFeatures.native();
    const avx_cpu = CpuFeatures{ .avx = true };
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]CpuFeatures{ .{}, avx_cpu }) |cpu| {
            var cm = try compileModuleFor(a, &m, mode, cpu);
            defer cm.deinit(a);
            // Count GPR reg-reg `mov` instructions inside the GP loop body (between backward jump target and jcc).
            {
                const bytes = cm.functionBytes(gp_id);
                const dec = check.Decoder{ .code = bytes };
                var loop_start: u32 = 0;
                var loop_end: u32 = 0;
                var pos: u32 = 0;
                while (pos < bytes.len) {
                    const s = dec.decode(pos).?;
                    if ((s.kind == .cond or s.kind == .jump) and s.target >= 0 and s.target < pos) {
                        loop_start = @intCast(s.target);
                        loop_end = pos;
                        break;
                    }
                    pos = s.next;
                }
                try t.expect(loop_end > loop_start);
                var loop_movs: usize = 0;
                pos = loop_start;
                while (pos < loop_end) {
                    const s = dec.decode(pos).?;
                    if (s.kind == .move and s.rd < 16 and s.a < 16) loop_movs += 1;
                    pos = s.next;
                }
                try t.expectEqual(@as(usize, 0), loop_movs);
            }
            // Count XMM `movaps` copies inside the FP loop body (zero even on baseline SSE2!).
            {
                const bytes = cm.functionBytes(fp_id);
                const dec = check.Decoder{ .code = bytes };
                var loop_start: u32 = 0;
                var loop_end: u32 = 0;
                var pos: u32 = 0;
                while (pos < bytes.len) {
                    const s = dec.decode(pos).?;
                    if ((s.kind == .cond or s.kind == .jump) and s.target >= 0 and s.target < pos) {
                        loop_start = @intCast(s.target);
                        loop_end = pos;
                        break;
                    }
                    pos = s.next;
                }
                try t.expect(loop_end > loop_start);
                var loop_xmm_movs: usize = 0;
                pos = loop_start;
                while (pos < loop_end) {
                    const s = dec.decode(pos).?;
                    if (s.kind == .move and s.rd >= regalloc_check.FP and s.a >= regalloc_check.FP) {
                        loop_xmm_movs += 1;
                    }
                    pos = s.next;
                }
                try t.expectEqual(@as(usize, 0), loop_xmm_movs);
            }
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                if (!cpu.avx or host_cpu.avx) {
                    var jit = try @import("jit.zig").JitArena.load(a, &cm);
                    defer jit.deinit();
                    const abi: lang.CallingConvention = if (mode == .native)
                        .{ .x86_64_sysv = .{} }
                    else
                        .{ .x86_64_win = .{} };
                    const runGp = try jit.getFn(*const fn (u64, u64, u64, u64) callconv(abi) u64, gp_id);
                    const runFp = try jit.getFn(*const fn (u64, f64, f64, f64) callconv(abi) f64, fp_id);
                    var want_gp: u64 = 12345;
                    for (0..7) |_| want_gp = ((((want_gp -% 19) ^ 0x55aa) << 1) | 19) *% 0x55aa;
                    try t.expectEqual(want_gp, runGp(7, 12345, 19, 0x55aa));
                    var want_fp: f64 = 3.5;
                    for (0..5) |_| want_fp = (((want_fp + 1.25) * 2.0) - 1.25) / 2.0;
                    try t.expectEqual(want_fp, runFp(5, 3.5, 1.25, 2.0));
                }
            }
        }
    }
}

test "x86 direct spill-operand folding handles GP ALU, both CMP orders, scalar f64/f32, and over-aligned frames" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. High-pressure GP function (12 live values + over-aligned 64-byte stack object -> rbp/rsp spills)
    //    exercising add, sub, and, or, xor, and cmp in both operand orders (standalone, branch, select).
    const gp_spill_id = blk: {
        const pts = [_]ssa.IrType{ .ptr, .u64 };
        var b = try ssa.SsaBuilder.init(a, "gp_spill_fold", &pts, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hi = try b.createBlock();
        const lo = try b.createBlock();
        b.switchToBlock(entry);
        const arr = try b.param(0);
        const base_v = try b.param(1);
        const aligned = try b.stackAlloc(64, 64);
        try b.store64(aligned, base_v, 0);
        var vs: [14]ssa.ValueId = undefined;
        for (&vs, 0..) |*v, idx| v.* = try b.load64(arr, @intCast(idx * 8));
        // Asymmetric 64-bit mixing across every op (add, sub, xor, or, and) so no wave cancels or masks another.
        var acc = base_v;
        for (vs, 0..) |v, idx| {
            acc = try b.add(acc, v);
            acc = try b.bitXor(v, try b.shl(acc, try b.constU64(1)));
            acc = try b.sub(acc, vs[(idx + 5) % 14]);
            acc = try b.add(acc, try b.bitOr(acc, vs[(idx + 7) % 14]));
            acc = try b.add(acc, try b.bitAnd(vs[(idx + 3) % 14], acc));
        }
        // Standalone cmp (reg vs spill and spill vs reg) + fused cmp_select + fused cmp_branch.
        const c1 = try b.cmp(.cmp_lt, acc, vs[10]);
        const c2 = try b.cmp(.cmp_ult, vs[11], acc);
        const picked = try b.select(.u64, try b.cmp(.cmp_le, vs[10], acc), vs[0], vs[1]);
        var sum = try b.add(try b.add(acc, picked), try b.add(c1, c2));
        // Exercise both cmp orders and ordered `sub` across every live value so spilled slots hit
        // `sub_reg_mem`, `cmp_reg_mem`, and `cmp_mem_reg` beyond the RSP forwarding window.
        for (vs) |v| {
            sum = try b.add(sum, try b.cmp(.cmp_lt, sum, v));
            sum = try b.add(sum, try b.cmp(.cmp_ult, v, sum));
            sum = try b.sub(sum, v);
        }
        // Second use of all 12 values keeps them live across the entire ALU/CMP sequence above.
        var keep = try b.load64(aligned, 0);
        for (vs) |v| keep = try b.bitXor(keep, v);
        try b.branch(try b.cmp(.cmp_lt, vs[11], sum), hi, lo);
        b.switchToBlock(hi);
        try b.ret(try b.add(sum, keep));
        b.switchToBlock(lo);
        try b.ret(try b.sub(sum, keep));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. High-pressure scalar f64 function (24 live floats > XMM + GP banks -> forced `.spill` slots)
    //    using asymmetric non-cancelling operations plus forwarded `fneg` into a spilled `fadd`/`fsub`.
    const f64_spill_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "f64_spill_fold", &.{ .ptr, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const arr = try b.param(0);
        const init_v = try b.param(1);
        var vs: [24]ssa.ValueId = undefined;
        for (&vs, 0..) |*v, idx| v.* = try b.reinterpret(try b.load64(arr, @intCast(idx * 8)), .f64);
        var acc = init_v;
        for (vs, 0..) |v, idx| {
            acc = switch (idx % 4) {
                0 => try b.fadd(acc, v),
                1 => try b.fsub(acc, v),
                2 => try b.fmul(v, acc), // commutative spill on LHS
                else => try b.fdiv(acc, v),
            };
        }
        // Forwarded `fneg` into spill-folded `fadd` and `fsub` across all live floats.
        for (vs, 0..) |v, idx| {
            const neg_acc = try b.fneg(acc);
            acc = if (idx % 2 == 0) try b.fadd(neg_acc, v) else try b.fsub(neg_acc, v);
        }
        try b.ret(acc);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. High-pressure scalar f32 function (24 live f32s + over-aligned stack -> forced `.spill` slots, 4-byte loads).
    const f32_spill_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "f32_spill_fold", &.{ .ptr, .f32 }, .f32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const arr = try b.param(0);
        const init_v = try b.param(1);
        _ = try b.stackAlloc(64, 64);
        var vs: [24]ssa.ValueId = undefined;
        for (&vs, 0..) |*v, idx| v.* = try b.reinterpret(try b.load32(arr, @intCast(idx * 4)), .f32);
        var acc = init_v;
        for (vs, 0..) |v, idx| {
            acc = switch (idx % 4) {
                0 => try b.fadd(v, acc),
                1 => try b.fsub(acc, v),
                2 => try b.fmul(acc, v),
                else => try b.fdiv(acc, v),
            };
        }
        for (vs, 0..) |v, idx| {
            const neg_acc = try b.fneg(acc);
            acc = if (idx % 2 == 0) try b.fadd(neg_acc, v) else try b.fsub(neg_acc, v);
        }
        try b.ret(acc);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 4. Over-aligned frame (`alignment = 64`) with 8 GP params (incoming stack args on both SysV and Win64)
    //    plus forced spills so both `rbp`-relative incoming args and `rsp`-relative spills are exercised together.
    const aligned_args_id = blk: {
        const pts: [8]ssa.IrType = @splat(.u64);
        var b = try ssa.SsaBuilder.init(a, "aligned_stack_args_spill", &pts, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const aligned = try b.stackAlloc(64, 64);
        var ps: [8]ssa.ValueId = undefined;
        for (&ps, 0..) |*p, idx| p.* = try b.param(@intCast(idx));
        try b.store64(aligned, ps[7], 0);
        var extras: [6]ssa.ValueId = undefined;
        for (&extras, 0..) |*e, idx| e.* = try b.add(ps[idx], ps[idx + 2]);
        var acc = try b.load64(aligned, 0);
        for (ps) |p| acc = try b.sub(acc, p);
        for (extras) |e| acc = try b.bitXor(e, acc);
        for (ps) |p| acc = try b.add(acc, p);
        for (extras) |e| acc = try b.sub(acc, e);
        try b.ret(acc);
        break :blk try m.addFunction(a, try b.finish());
    };

    const host_cpu = CpuFeatures.native();
    const avx_cpu = CpuFeatures{ .avx = true };
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]CpuFeatures{ .{}, avx_cpu }) |cpu| {
            var cm = try compileModuleFor(a, &m, mode, cpu);
            defer cm.deinit(a);
            // Verify spill-folded GP ALU and CMP instructions (both orders) appear on `[rsp+disp]`.
            {
                const bytes = cm.functionBytes(gp_spill_id);
                const dec = check.Decoder{ .code = bytes };
                var gp_any: usize = 0;
                var gp_ord: usize = 0;
                var cmp_rm: usize = 0;
                var cmp_mr: usize = 0;
                var pos: u32 = 0;
                while (pos < bytes.len) {
                    const s = dec.decode(pos).?;
                    if (s.kind == .load and s.base == regalloc_check.SP and s.index == regalloc_check.NO) {
                        switch (s.mem_arith) {
                            .any => if (s.rd < 16) {
                                gp_any += 1;
                            },
                            .ordered => if (s.rd < 16) {
                                gp_ord += 1;
                            },
                            .cmp_reg_mem => cmp_rm += 1,
                            .cmp_mem_reg => cmp_mr += 1,
                            .none, .cmp_mem_imm, .bmi_mem, .fma3_f32, .fma3_f64, .widen_f32_f64 => {},
                        }
                    }
                    pos = s.next;
                }
                try t.expect(gp_any >= 1);
                try t.expect(gp_ord >= 1);
                try t.expect(cmp_rm >= 1);
                try t.expect(cmp_mr >= 1);
            }
            // Verify spill-folded f64 (width 8) and f32 (width 4) ops appear on `[rsp+disp]`.
            for ([_]struct { id: u32, width: u8 }{
                .{ .id = f64_spill_id, .width = 8 },
                .{ .id = f32_spill_id, .width = 4 },
            }) |tc| {
                const bytes = cm.functionBytes(tc.id);
                const dec = check.Decoder{ .code = bytes };
                var fp_any: usize = 0;
                var fp_ord: usize = 0;
                var pos: u32 = 0;
                while (pos < bytes.len) {
                    const s = dec.decode(pos).?;
                    if (s.kind == .load and s.base == regalloc_check.SP and s.index == regalloc_check.NO and
                        s.rd >= regalloc_check.FP and s.width == tc.width)
                    {
                        if (s.mem_arith == .any) fp_any += 1;
                        if (s.mem_arith == .ordered) fp_ord += 1;
                    }
                    pos = s.next;
                }
                try t.expect(fp_any >= 1);
                try t.expect(fp_ord >= 1);
            }

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                if (!cpu.avx or host_cpu.avx) {
                    var jit = try @import("jit.zig").JitArena.load(a, &cm);
                    defer jit.deinit();
                    const abi: lang.CallingConvention = if (mode == .native)
                        .{ .x86_64_sysv = .{} }
                    else
                        .{ .x86_64_win = .{} };
                    const runGp = try jit.getFn(*const fn (*const [14]u64, u64) callconv(abi) u64, gp_spill_id);
                    const runF64 = try jit.getFn(*const fn (*const [24]f64, f64) callconv(abi) f64, f64_spill_id);
                    const runF32 = try jit.getFn(*const fn (*const [24]f32, f32) callconv(abi) f32, f32_spill_id);
                    const runAligned = try jit.getFn(
                        *const fn (u64, u64, u64, u64, u64, u64, u64, u64) callconv(abi) u64,
                        aligned_args_id,
                    );
                    const g_in = [14]u64{
                        0x1020_3040_0000_0011, 0x0506_0708_0000_0025, 0x0f0e_0d0c_1234_5678,
                        0x8001_0002_0000_1010, 0x2468_ace0_0000_aa55, 0x1357_9bdf_0000_002a,
                        0x0123_4567_0000_33cc, 0x7654_3210_0000_8001, 0x00ff_00ff_7000_0007,
                        0x0a0b_0c0d_0000_0003, 0x4000_0000_0000_03e7, 0x0001_0002_0000_000a,
                        0x3344_5566_7788_0019, 0x99aa_bbcc_ddee_0031,
                    };
                    const base_v: u64 = 0x0102_0304_0506_0708;
                    var want_acc = base_v;
                    for (g_in, 0..) |v, idx| {
                        want_acc +%= v;
                        want_acc = v ^ (want_acc << 1);
                        want_acc -%= g_in[(idx + 5) % 14];
                        want_acc +%= want_acc | g_in[(idx + 7) % 14];
                        want_acc +%= g_in[(idx + 3) % 14] & want_acc;
                    }
                    try t.expect(want_acc != 0);
                    const c1: u64 = @intFromBool(@as(i64, @bitCast(want_acc)) < @as(i64, @bitCast(g_in[10])));
                    const c2: u64 = @intFromBool(g_in[11] < want_acc);
                    const picked: u64 = if (@as(i64, @bitCast(g_in[10])) <= @as(i64, @bitCast(want_acc)))
                        g_in[0]
                    else
                        g_in[1];
                    var want_sum = want_acc +% picked +% c1 +% c2;
                    for (g_in) |v| {
                        want_sum +%= @intFromBool(@as(i64, @bitCast(want_sum)) < @as(i64, @bitCast(v)));
                        want_sum +%= @intFromBool(v < want_sum);
                        want_sum -%= v;
                    }
                    var keep: u64 = base_v;
                    for (g_in) |v| keep ^= v;
                    const want_gp = if (@as(i64, @bitCast(g_in[11])) < @as(i64, @bitCast(want_sum)))
                        want_sum +% keep
                    else
                        want_sum -% keep;
                    try t.expectEqual(want_gp, runGp(&g_in, base_v));

                    const d_in = [24]f64{
                        1.25, 0.5,  1.5,  2.0, 3.25, 1.75, 1.25, 0.5, 2.5, 0.75,  1.125, 2.0,
                        4.5,  1.25, 0.75, 1.5, 2.25, 0.5,  1.25, 2.0, 3.5, 1.125, 0.5,   1.25,
                    };
                    var want_d: f64 = 10.0;
                    for (d_in, 0..) |v, idx| {
                        want_d = switch (idx % 4) {
                            0 => want_d + v,
                            1 => want_d - v,
                            2 => v * want_d,
                            else => want_d / v,
                        };
                    }
                    for (d_in, 0..) |v, idx| {
                        const neg = -want_d;
                        want_d = if (idx % 2 == 0) neg + v else neg - v;
                    }
                    try t.expectEqual(want_d, runF64(&d_in, 10.0));

                    const s_in = [24]f32{
                        1.25, 0.5,  1.5,  2.0, 3.25, 1.75, 1.25, 0.5, 2.5, 0.75,  1.125, 2.0,
                        4.5,  1.25, 0.75, 1.5, 2.25, 0.5,  1.25, 2.0, 3.5, 1.125, 0.5,   1.25,
                    };
                    var want_s: f32 = 10.0;
                    for (s_in, 0..) |v, idx| {
                        want_s = switch (idx % 4) {
                            0 => v + want_s,
                            1 => want_s - v,
                            2 => want_s * v,
                            else => want_s / v,
                        };
                    }
                    for (s_in, 0..) |v, idx| {
                        const neg = -want_s;
                        want_s = if (idx % 2 == 0) neg + v else neg - v;
                    }
                    try t.expectEqual(want_s, runF32(&s_in, 10.0));

                    const ps = [8]u64{ 11, 29, 47, 73, 101, 137, 191, 251 };
                    var extras: [6]u64 = undefined;
                    for (&extras, 0..) |*e, idx| e.* = ps[idx] +% ps[idx + 2];
                    var want_al: u64 = ps[7];
                    for (ps) |p| want_al -%= p;
                    for (extras) |e| want_al = e ^ want_al;
                    for (ps) |p| want_al +%= p;
                    for (extras) |e| want_al -%= e;
                    try t.expectEqual(want_al, runAligned(ps[0], ps[1], ps[2], ps[3], ps[4], ps[5], ps[6], ps[7]));
                }
            }
        }
    }
    // Forced-spill forwarded `fneg(x); fsub(neg, -0.0)` for f64 and f32 on both SSE2 and AVX:
    // the sign-bit mask shares bits with `-0.0` and must not taint `fneg`'s dependency set.
    var neg_zero_m: ssa.Module = .{};
    defer neg_zero_m.deinit(a);
    const fneg_nz64_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "fneg_sub_negzero_f64", &.{.f64}, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const nz = try b.constTyped(.f64, @as(u64, 1) << 63);
        const neg = try b.fneg(x);
        try b.ret(try b.fsub(neg, nz));
        break :blk try neg_zero_m.addFunction(a, try b.finish());
    };
    const fneg_nz32_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "fneg_sub_negzero_f32", &.{.f32}, .f32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const nz = try b.constTyped(.f32, @as(u64, 1) << 31);
        const neg = try b.fneg(x);
        try b.ret(try b.fsub(neg, nz));
        break :blk try neg_zero_m.addFunction(a, try b.finish());
    };
    // Mixed-width integer ALU and compare with spilled u16 operands must stay aligned with regalloc_check.
    const mixed_alu_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "mixed_u64_u16_alu", &.{ .u64, .u16 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const diff = try b.sub(x, y);
        try b.ret(try b.add(diff, y));
        break :blk try neg_zero_m.addFunction(a, try b.finish());
    };
    const mixed_cmp_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "mixed_u64_u16_cmp", &.{ .u64, .u16 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const c1 = try b.cmp(.cmp_ult, x, y);
        const c2 = try b.cmp(.cmp_ult, y, x);
        try b.ret(try b.add(c1, c2));
        break :blk try neg_zero_m.addFunction(a, try b.finish());
    };
    for ([_]CpuFeatures{ .{}, avx_cpu }) |cpu| {
        const prev = regalloc.withheld;
        regalloc.withheld = ~@as(u32, 0);
        defer regalloc.withheld = prev;
        var out = try compileModuleFor(a, &neg_zero_m, .native, cpu);
        defer out.deinit(a);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            if (!cpu.avx or host_cpu.avx) {
                var jit = try @import("jit.zig").JitArena.load(a, &out);
                defer jit.deinit();
                const run64 = try jit.getFn(*const fn (f64) callconv(.{ .x86_64_sysv = .{} }) f64, fneg_nz64_id);
                const run32 = try jit.getFn(*const fn (f32) callconv(.{ .x86_64_sysv = .{} }) f32, fneg_nz32_id);
                const runMixedAlu = try jit.getFn(
                    *const fn (u64, u16) callconv(.{ .x86_64_sysv = .{} }) u64,
                    mixed_alu_id,
                );
                const runMixedCmp = try jit.getFn(
                    *const fn (u64, u16) callconv(.{ .x86_64_sysv = .{} }) u64,
                    mixed_cmp_id,
                );
                try t.expectEqual(@as(u64, @bitCast(@as(f64, -3.5) - (-0.0))), @as(u64, @bitCast(run64(3.5))));
                try t.expectEqual(@as(u32, @bitCast(@as(f32, -3.5) - (-0.0))), @as(u32, @bitCast(run32(3.5))));
                try t.expectEqual(@as(u64, 100), runMixedAlu(100, 37));
                try t.expectEqual(@as(u64, 1), runMixedCmp(100, 37));
            }
        }
    }
}

test "x86 regalloc_check rejects corrupted spill offsets, swapped operands, and wrong op kinds on spill-folded ops" {
    if (!check.on) return;
    const t = testing;
    const a = t.allocator;
    const Kind = enum {
        corrupt_disp,
        swap_sub_order,
        swap_cmp_order,
        wrong_op_any_to_ord,
        load64_to_spill,
        corrupt_fp_chain_src,
        corrupt_fp_chain_mid_dst,
        corrupt_fp_chain_dup_reg,
        corrupt_fp_chain_sqrt_src,
        corrupt_fp_chain_first_dup,
        corrupt_fp_chain_first_sqrt,
        corrupt_fp_chain_reg_width,
        corrupt_fp_chain_unrelated_merge,
        corrupt_fp_chain_live_interm,
        corrupt_fneg_mask,
        corrupt_spill_old_temp,
        corrupt_folded_mem_old_temp,
        corrupt_f64_chain_narrow_move,
        drop_fp_chain_mid,
        corrupt_spill_fp_width,
        corrupt_folded_fp_width,
    };
    const Mutation = struct {
        const Isa = struct {
            isa: check.Decoder,
            kind: Kind,
            mutated: *u32,
            first_c: *u8,
            seen_fp: *u32,

            pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                var s = self.isa.decode(pos) orelse return null;
                switch (self.kind) {
                    .corrupt_disp => if (s.kind == .load and s.mem_arith != .none and
                        s.base == regalloc_check.SP and s.index == regalloc_check.NO)
                    {
                        s.disp += 8;
                        self.mutated.* += 1;
                    },
                    .swap_sub_order => if (s.kind == .load and s.base == regalloc_check.SP and
                        s.index == regalloc_check.NO and
                        (s.mem_arith == .ordered or
                            (s.mem_arith == .none and (s.rd == 0 or s.rd == regalloc_check.FP))))
                    {
                        // Genuinely exchange both spilled operand slots (`0 <-> 8`) on the reload and ordered op.
                        s.disp ^= 8;
                        self.mutated.* += 1;
                    },
                    .swap_cmp_order => if (s.kind == .load and
                        (s.mem_arith == .cmp_reg_mem or s.mem_arith == .cmp_mem_reg) and
                        s.base == regalloc_check.SP and s.index == regalloc_check.NO)
                    {
                        s.mem_arith = if (s.mem_arith == .cmp_reg_mem) .cmp_mem_reg else .cmp_reg_mem;
                        self.mutated.* += 1;
                    },
                    .wrong_op_any_to_ord => if (s.kind == .load and s.mem_arith == .any and
                        s.base == regalloc_check.SP and s.index == regalloc_check.NO)
                    {
                        s.mem_arith = .ordered;
                        self.mutated.* += 1;
                    },
                    .load64_to_spill => if (s.kind == .load and s.mem_arith == .any and s.base != regalloc_check.SP) {
                        s.base = regalloc_check.SP;
                        s.index = regalloc_check.NO;
                        s.disp = 0;
                        self.mutated.* += 1;
                    },
                    .corrupt_fp_chain_src => if (s.kind == .load and s.mem_arith == .any and
                        s.base == regalloc_check.SP and s.index == regalloc_check.NO and s.rd == regalloc_check.FP)
                    {
                        if (self.first_c.* == regalloc_check.NO) {
                            self.first_c.* = s.c;
                        } else {
                            // On the 2nd forwarded `fadd(t, y)`, read `x`'s XMM reg instead of forwarded `xmm0`.
                            s.c = self.first_c.*;
                            self.mutated.* += 1;
                        }
                    },
                    .corrupt_fp_chain_mid_dst => if (s.kind == .load and s.mem_arith == .any and
                        s.base == regalloc_check.SP and s.index == regalloc_check.NO and s.rd == regalloc_check.FP)
                    {
                        self.seen_fp.* += 1;
                        if (self.seen_fp.* == 2) {
                            // Redirect the 2nd forwarded `fadd(t1, y)` to xmm1 so the 3rd reads stale `t1` in xmm0.
                            s.rd = regalloc_check.FP + 1;
                            self.mutated.* += 1;
                        }
                    },
                    .corrupt_fp_chain_dup_reg => {
                        if (s.kind == .load and s.mem_arith == .any and s.base == regalloc_check.SP and
                            s.index == regalloc_check.NO and s.rd == regalloc_check.FP)
                        {
                            self.seen_fp.* += 1;
                        } else if (self.seen_fp.* == 2 and s.kind == .op and s.rd == regalloc_check.FP and
                            s.a == regalloc_check.FP and s.b >= regalloc_check.FP and s.b != regalloc_check.FP)
                        {
                            // Change final `fadd(t2, x)` into `fadd(t2, t2)` (same dependency union, wrong rhs).
                            s.b = regalloc_check.FP;
                            self.mutated.* += 1;
                        }
                    },
                    .corrupt_fp_chain_sqrt_src => {
                        if (s.kind == .load and s.mem_arith == .any and s.base == regalloc_check.SP and
                            s.index == regalloc_check.NO and s.rd == regalloc_check.FP)
                        {
                            if (self.first_c.* == regalloc_check.NO) self.first_c.* = s.c;
                        } else if (self.first_c.* != regalloc_check.NO and s.kind == .op and
                            s.rd == regalloc_check.FP and s.a == regalloc_check.FP and s.b == regalloc_check.NO)
                        {
                            // Swap AVX `vsqrtsd dst, xmm0, xmm0` into `vsqrtsd dst, xmm0, x` (wrong scalar src).
                            s.a = self.first_c.*;
                            s.b = regalloc_check.FP;
                            self.mutated.* += 1;
                        }
                    },
                    .corrupt_fp_chain_first_dup => if (s.kind == .op and s.rd == regalloc_check.FP and
                        s.a >= regalloc_check.FP and s.b >= regalloc_check.FP and s.a != s.b)
                    {
                        if (self.seen_fp.* == 0) {
                            // Corrupt initial `fadd(x, y)` to `fadd(x, x)` while later `fadd(t1, y)` still supplies `y`.
                            s.b = s.a;
                            self.mutated.* += 1;
                        }
                        self.seen_fp.* += 1;
                    },
                    .corrupt_fp_chain_first_sqrt => if (s.kind == .op and s.rd == regalloc_check.FP and
                        s.a >= regalloc_check.FP and s.b == regalloc_check.NO and self.seen_fp.* == 0)
                    {
                        // Corrupt initial `fsqrt(x)` to `fsqrt(y)` while a later step still adds `x`.
                        s.a = if (s.a == regalloc_check.FP + 2) regalloc_check.FP + 3 else regalloc_check.FP + 2;
                        self.seen_fp.* += 1;
                        self.mutated.* += 1;
                    },
                    .corrupt_fp_chain_reg_width => if (s.kind == .op and s.rd >= regalloc_check.FP and
                        s.a >= regalloc_check.FP and s.b >= regalloc_check.FP)
                    {
                        // Flip scalar FP width (`vaddsd/addsd` <-> `vaddss/addss`) on a register-only FP chain step.
                        s.width = if (s.width == 8) 4 else 8;
                        self.mutated.* += 1;
                    },
                    .corrupt_fp_chain_unrelated_merge, .corrupt_fp_chain_live_interm => {},
                    .corrupt_fneg_mask => if (s.kind == .op and s.rd >= regalloc_check.FP and
                        s.a >= regalloc_check.FP and s.b >= regalloc_check.FP and s.a != s.b)
                    {
                        // Replace `xorpd/vxorpd dst, x, mask` with `xorpd/vxorpd dst, x, x` (zeroes result, keeps dep).
                        s.b = s.a;
                        self.mutated.* += 1;
                    },
                    .corrupt_spill_old_temp => if (self.seen_fp.* == 0 and
                        s.kind == .move and s.rd == 0 and s.a < regalloc_check.FP and
                        s.a != 0 and s.a != 5 and s.a != regalloc_check.SP)
                    {
                        // Replace `mov rax, x` before spill-folded ALU with a computed temp `add rax, x, x`.
                        s = .{ .kind = .op, .rd = 0, .a = s.a, .b = s.a, .next = s.next };
                        self.seen_fp.* += 1;
                        self.mutated.* += 1;
                    },
                    .corrupt_folded_mem_old_temp => if (self.seen_fp.* == 0 and
                        s.kind == .move and s.a == 6 and s.rd != 0 and s.rd < regalloc_check.FP)
                    {
                        // Replace `mov dst, rsi` before folded `add dst, [rdi]` with computed temp `add dst, rsi, rsi`.
                        s = .{ .kind = .op, .rd = s.rd, .a = s.a, .b = s.a, .next = s.next };
                        self.seen_fp.* += 1;
                        self.mutated.* += 1;
                    },
                    .corrupt_f64_chain_narrow_move => {
                        if (s.kind == .load and s.mem_arith == .ordered and s.rd >= regalloc_check.FP) {
                            self.seen_fp.* += 1;
                        } else if (self.seen_fp.* > 0 and s.kind == .move and s.a == regalloc_check.FP and
                            s.rd < regalloc_check.FP and s.width == 8)
                        {
                            // Narrow `movq gp, xmm0` storing an f64 FP-chain result to 32-bit `movd`.
                            s.width = 4;
                            self.mutated.* += 1;
                        }
                    },
                    .drop_fp_chain_mid => if (s.kind == .load and s.mem_arith == .any and
                        s.base == regalloc_check.SP and s.index == regalloc_check.NO and s.rd == regalloc_check.FP)
                    {
                        self.seen_fp.* += 1;
                        if (self.seen_fp.* == 2) {
                            // Omit the middle `fadd(t1, y)` while leaving `t1`, `t3`, and the final spill store intact.
                            s = .{ .kind = .nop, .next = s.next };
                            self.mutated.* += 1;
                        }
                    },
                    .corrupt_spill_fp_width => if (s.kind == .load and s.mem_arith != .none and
                        s.base == regalloc_check.SP and s.index == regalloc_check.NO and s.rd >= regalloc_check.FP)
                    {
                        s.width = if (s.width == 8) 4 else 8;
                        self.mutated.* += 1;
                    },
                    .corrupt_folded_fp_width => if (s.kind == .load and s.mem_arith == .any and
                        s.base != regalloc_check.SP and s.rd >= regalloc_check.FP)
                    {
                        s.width = if (s.width == 8) 4 else 8;
                        self.mutated.* += 1;
                    },
                }
                return s;
            }
        };
        witness: check.Witness = .{ .see = see },
        kind: Kind,
        mutated: u32 = 0,
        first_c: u8 = regalloc_check.NO,
        seen_fp: u32 = 0,
        refused: u32 = 0,
        passed: u32 = 0,
        last_fault: @FieldType(regalloc_check.Fault, "kind") = .unsupported,

        fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            self.first_c = regalloc_check.NO;
            self.seen_fp = 0;
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            var checked_in = in;
            if (self.kind == .corrupt_fp_chain_unrelated_merge or self.kind == .corrupt_fp_chain_live_interm) {
                // Drop the mark of `fmul` to merge it into `fadd`'s group (invalid forwarding).
                var marks: ArrayListUnmanaged(regalloc_check.Mark) = .empty;
                for (in.marks) |mk| {
                    if (in.f.insts.items(.op)[mk.inst] == .fmul) {
                        self.mutated += 1;
                        continue;
                    }
                    marks.append(arena.allocator(), mk) catch unreachable;
                }
                checked_in.marks = marks.items;
            }
            var fault: regalloc_check.Fault = .{};
            if (regalloc_check.For(Isa).run(
                arena.allocator(),
                checked_in,
                .{
                    .isa = isa,
                    .kind = self.kind,
                    .mutated = &self.mutated,
                    .first_c = &self.first_c,
                    .seen_fp = &self.seen_fp,
                },
                &fault,
            )) |_| {
                self.passed += 1;
            } else |_| {
                self.refused += 1;
                self.last_fault = fault.kind;
            }
        }
    };

    // Build small functions with all registers withheld so every operand is spilled and spill-folding fires.
    var sub_m: ssa.Module = .{};
    defer sub_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "spill_sub_neg", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.sub(try b.param(0), try b.param(1)));
        _ = try sub_m.addFunction(a, try b.finish());
    }
    var add_m: ssa.Module = .{};
    defer add_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "spill_add_neg", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.param(1)));
        _ = try add_m.addFunction(a, try b.finish());
    }
    var cmp_m: ssa.Module = .{};
    defer cmp_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "spill_cmp_neg", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.cmp(.cmp_lt, try b.param(0), try b.param(1)));
        _ = try cmp_m.addFunction(a, try b.finish());
    }
    var fsub64_m: ssa.Module = .{};
    defer fsub64_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "spill_fsub64_neg", &.{ .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.fsub(try b.param(0), try b.param(1)));
        _ = try fsub64_m.addFunction(a, try b.finish());
    }
    var fdiv32_m: ssa.Module = .{};
    defer fdiv32_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "spill_fdiv32_neg", &.{ .f32, .f32 }, .f32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.fdiv(try b.param(0), try b.param(1)));
        _ = try fdiv32_m.addFunction(a, try b.finish());
    }
    var load_m: ssa.Module = .{};
    defer load_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "folded_load_to_spill_neg", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(1), try b.load64(try b.param(0), 0)));
        _ = try load_m.addFunction(a, try b.finish());
    }
    // Forwarded 3-step FP chain `t1 = fadd(x, y); t2 = fadd(t1, y); t3 = fadd(t2, y)` with `x` dying
    // in a multi-arg call so `x` wins xmm2 (highest worth/room) while `y`/`t1`/`t2`/`t3` spill and forward in xmm0.
    var chain_m: ssa.Module = .{};
    defer chain_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "fp_chain_dup_neg", &.{ .ptr, .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const f = try b.param(0);
        const y = try b.param(1);
        const x = try b.param(2);
        const t1 = try b.fadd(x, y);
        const t2 = try b.fadd(t1, y);
        const t3 = try b.fadd(t2, y);
        const args: [16]ssa.ValueId = @splat(x);
        _ = try b.callIndirect(f, .f64, &args);
        try b.ret(t3);
        _ = try chain_m.addFunction(a, try b.finish());
    }
    // Forwarded 2-spill + 1-reg FP chain `t1 = fadd(x, y); t2 = fadd(t1, y); t3 = fadd(t2, x)`
    // where `x` wins xmm2 and `y`/`t1`/`t2`/`t3` spill so `t1 -> t2 -> t3` forward via xmm0.
    var chain_reg_m: ssa.Module = .{};
    defer chain_reg_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "fp_chain_reg_end_neg", &.{ .ptr, .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const f = try b.param(0);
        const y = try b.param(1);
        const x = try b.param(2);
        const t1 = try b.fadd(x, y);
        const t2 = try b.fadd(t1, y);
        const t3 = try b.fadd(t2, x);
        const args: [16]ssa.ValueId = @splat(x);
        _ = try b.callIndirect(f, .f64, &args);
        try b.ret(t3);
        _ = try chain_reg_m.addFunction(a, try b.finish());
    }
    // Forwarded spill + unary `fsqrt` chain `t1 = fadd(x, y); sq = fsqrt(t1); t2 = fadd(sq, x)`
    // where `x` stays in xmm2 and `t1 -> sq -> t2` forward via xmm0.
    var chain_sqrt_m: ssa.Module = .{};
    defer chain_sqrt_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "fp_chain_sqrt_neg", &.{ .ptr, .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const f = try b.param(0);
        const y = try b.param(1);
        const x = try b.param(2);
        const t1 = try b.fadd(x, y);
        const sq = try b.fsqrt(t1);
        const t2 = try b.fadd(sq, x);
        const args: [16]ssa.ValueId = @splat(x);
        _ = try b.callIndirect(f, .f64, &args);
        try b.ret(t2);
        _ = try chain_sqrt_m.addFunction(a, try b.finish());
    }
    // Forwarded register-only FP chain `t1 = fadd(x, y); t2 = fadd(t1, y)` where `x` and `y` win xmm2/xmm3
    // via multi-arg calls while `t1`/`t2` spill and forward in xmm0.
    var chain_first_dup_m: ssa.Module = .{};
    defer chain_first_dup_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "fp_chain_first_dup_neg", &.{ .ptr, .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const f = try b.param(0);
        const x = try b.param(1);
        const y = try b.param(2);
        const t1 = try b.fadd(x, y);
        const t2 = try b.fadd(t1, y);
        var args: [32]ssa.ValueId = undefined;
        for (0..16) |k| {
            args[2 * k] = x;
            args[2 * k + 1] = y;
        }
        _ = try b.callIndirect(f, .f64, &args);
        try b.ret(t2);
        _ = try chain_first_dup_m.addFunction(a, try b.finish());
    }
    // Forwarded initial `fsqrt` chain `sq = fsqrt(x); t1 = fadd(sq, y); t2 = fadd(t1, x)` where `x`/`y` stay in
    // xmm2/xmm3 while `sq`/`t1`/`t2` spill and forward via xmm0, so mutating `fsqrt(x) -> fsqrt(y)` preserves `{x, y}`.
    var chain_first_sqrt_m: ssa.Module = .{};
    defer chain_first_sqrt_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "fp_chain_first_sqrt_neg", &.{ .ptr, .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const f = try b.param(0);
        const x = try b.param(1);
        const y = try b.param(2);
        const sq = try b.fsqrt(x);
        const t1 = try b.fadd(sq, y);
        const t2 = try b.fadd(t1, x);
        var args: [32]ssa.ValueId = undefined;
        for (0..16) |k| {
            args[2 * k] = x;
            args[2 * k + 1] = y;
        }
        _ = try b.callIndirect(f, .f64, &args);
        try b.ret(t2);
        _ = try chain_first_sqrt_m.addFunction(a, try b.finish());
    }
    var unrelated_fp_m: ssa.Module = .{};
    defer unrelated_fp_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "fp_unrelated_merge_neg", &.{ .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const t1 = try b.fadd(x, y);
        const t2 = try b.fmul(x, y);
        try b.ret(try b.fadd(t1, t2));
        _ = try unrelated_fp_m.addFunction(a, try b.finish());
    }
    var live_interm_fp_m: ssa.Module = .{};
    defer live_interm_fp_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "fp_live_interm_neg", &.{ .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const t1 = try b.fadd(x, y);
        const t2 = try b.fmul(t1, y);
        // `t1` is still consumed after `t2`, so merging `t1` and `t2` must not certify `t1` from dependency sets.
        try b.ret(try b.fadd(t2, t1));
        _ = try live_interm_fp_m.addFunction(a, try b.finish());
    }
    var fneg64_m: ssa.Module = .{};
    defer fneg64_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "fneg64_mask_neg", &.{.f64}, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.fneg(try b.param(0)));
        _ = try fneg64_m.addFunction(a, try b.finish());
    }
    var xor_temp_m: ssa.Module = .{};
    defer xor_temp_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "spill_xor_old_temp_neg", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const f = try b.param(0);
        const y = try b.param(1);
        const x = try b.param(2);
        // `x` wins rdi via the multi-arg call while `y`/`t1` spill, so `bitXor(x, y)` emits `mov rax, rdi; xor rax,
        // [rsp]`.
        const t1 = try b.bitXor(x, y);
        const args: [16]ssa.ValueId = @splat(x);
        _ = try b.callIndirect(f, .u64, &args);
        try b.ret(t1);
        _ = try xor_temp_m.addFunction(a, try b.finish());
    }
    var load_temp_m: ssa.Module = .{};
    defer load_temp_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "folded_load_old_temp_neg", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const y = try b.param(1);
        // Keep `y` alive in rsi past `add` so folded `add(y, load64(p, 0))` copies `rsi` into `dst` first.
        const t1 = try b.add(y, try b.load64(p, 0));
        try b.ret(try b.add(t1, y));
        _ = try load_temp_m.addFunction(a, try b.finish());
    }
    var fload64_m: ssa.Module = .{};
    defer fload64_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "fload64_width_neg", &.{ .ptr, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.fadd(try b.param(1), try b.reinterpret(try b.load64(try b.param(0), 0), .f64)));
        _ = try fload64_m.addFunction(a, try b.finish());
    }
    var fload32_m: ssa.Module = .{};
    defer fload32_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "fload32_width_neg", &.{ .ptr, .f32 }, .f32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.fadd(try b.param(1), try b.reinterpret(try b.load32(try b.param(0), 0), .f32)));
        _ = try fload32_m.addFunction(a, try b.finish());
    }

    const FaultKind = @FieldType(regalloc_check.Fault, "kind");
    const Cases = [_]struct {
        m: *const ssa.Module,
        kind: Kind,
        withhold_mask: u32,
        want_fault: FaultKind,
        avx_only: bool = false,
    }{
        .{ .m = &sub_m, .kind = .corrupt_disp, .withhold_mask = ~@as(u32, 0), .want_fault = .wrong_value },
        .{ .m = &sub_m, .kind = .swap_sub_order, .withhold_mask = ~@as(u32, 0), .want_fault = .operands_swapped },
        .{ .m = &add_m, .kind = .wrong_op_any_to_ord, .withhold_mask = ~@as(u32, 0), .want_fault = .unsupported },
        .{ .m = &cmp_m, .kind = .corrupt_disp, .withhold_mask = ~@as(u32, 0), .want_fault = .wrong_value },
        .{ .m = &cmp_m, .kind = .swap_cmp_order, .withhold_mask = ~@as(u32, 0), .want_fault = .operands_swapped },
        .{ .m = &fsub64_m, .kind = .corrupt_disp, .withhold_mask = ~@as(u32, 0), .want_fault = .wrong_value },
        .{ .m = &fsub64_m, .kind = .swap_sub_order, .withhold_mask = ~@as(u32, 0), .want_fault = .operands_swapped },
        .{ .m = &fsub64_m, .kind = .corrupt_spill_fp_width, .withhold_mask = ~@as(u32, 0), .want_fault = .wrong_value },
        .{ .m = &fdiv32_m, .kind = .corrupt_disp, .withhold_mask = ~@as(u32, 0), .want_fault = .wrong_value },
        .{ .m = &fdiv32_m, .kind = .swap_sub_order, .withhold_mask = ~@as(u32, 0), .want_fault = .operands_swapped },
        .{ .m = &fdiv32_m, .kind = .corrupt_spill_fp_width, .withhold_mask = ~@as(u32, 0), .want_fault = .wrong_value },
        .{ .m = &load_m, .kind = .load64_to_spill, .withhold_mask = 0, .want_fault = .wrong_value },
        // Leave only xmm2 un-withheld (bit 18) so `x` stays in xmm2 while `y`/`t1`/`t2`/`t3` spill and forward via
        // xmm0.
        .{
            .m = &chain_m,
            .kind = .corrupt_fp_chain_src,
            .withhold_mask = ~(@as(u32, 1) << 18),
            .want_fault = .operands_swapped,
            .avx_only = true,
        },
        .{
            .m = &chain_m,
            .kind = .corrupt_fp_chain_mid_dst,
            .withhold_mask = ~(@as(u32, 1) << 18),
            .want_fault = .operands_swapped,
            .avx_only = true,
        },
        .{
            .m = &chain_m,
            .kind = .drop_fp_chain_mid,
            .withhold_mask = ~(@as(u32, 1) << 18),
            .want_fault = .result_not_in_home,
            .avx_only = true,
        },
        .{
            .m = &chain_reg_m,
            .kind = .corrupt_fp_chain_mid_dst,
            .withhold_mask = ~(@as(u32, 1) << 18),
            .want_fault = .wrong_value,
            .avx_only = true,
        },
        .{
            .m = &chain_reg_m,
            .kind = .corrupt_fp_chain_dup_reg,
            .withhold_mask = ~(@as(u32, 1) << 18),
            .want_fault = .wrong_value,
            .avx_only = true,
        },
        .{
            .m = &chain_sqrt_m,
            .kind = .corrupt_fp_chain_sqrt_src,
            .withhold_mask = ~(@as(u32, 1) << 18),
            .want_fault = .wrong_value,
            .avx_only = true,
        },
        // Leave xmm2 and xmm3 un-withheld (bits 18..19) so `x`/`y` stay in XMM regs while the chain forwards via xmm0.
        .{
            .m = &chain_first_dup_m,
            .kind = .corrupt_fp_chain_first_dup,
            .withhold_mask = ~((@as(u32, 1) << 18) | (@as(u32, 1) << 19)),
            .want_fault = .wrong_value,
            .avx_only = true,
        },
        .{
            .m = &chain_first_sqrt_m,
            .kind = .corrupt_fp_chain_first_sqrt,
            .withhold_mask = ~((@as(u32, 1) << 18) | (@as(u32, 1) << 19)),
            .want_fault = .wrong_value,
            .avx_only = true,
        },
        .{
            .m = &chain_first_dup_m,
            .kind = .corrupt_fp_chain_reg_width,
            .withhold_mask = ~((@as(u32, 1) << 18) | (@as(u32, 1) << 19)),
            .want_fault = .wrong_value,
        },
        .{
            .m = &unrelated_fp_m,
            .kind = .corrupt_fp_chain_unrelated_merge,
            .withhold_mask = 0,
            .want_fault = .wrong_value,
        },
        .{
            .m = &unrelated_fp_m,
            .kind = .corrupt_fp_chain_unrelated_merge,
            .withhold_mask = ~@as(u32, 0),
            .want_fault = .wrong_value,
        },
        .{
            .m = &live_interm_fp_m,
            .kind = .corrupt_fp_chain_live_interm,
            .withhold_mask = 0,
            .want_fault = .stale_scratch,
        },
        .{ .m = &fneg64_m, .kind = .corrupt_fneg_mask, .withhold_mask = 0, .want_fault = .wrong_value },
        // Leave only rdi un-withheld (bit 7) so `x` stays in rdi while `y` spills into `[rsp+disp]`.
        .{
            .m = &xor_temp_m,
            .kind = .corrupt_spill_old_temp,
            .withhold_mask = ~(@as(u32, 1) << 7),
            .want_fault = .operands_swapped,
        },
        .{
            .m = &load_temp_m,
            .kind = .corrupt_folded_mem_old_temp,
            .withhold_mask = 0,
            .want_fault = .operands_swapped,
        },
        // Leave only GP rdi un-withheld (bit 7) so `fsub64_m` stores its f64 result into GP rdi via `movq/vmovq`.
        .{
            .m = &fsub64_m,
            .kind = .corrupt_f64_chain_narrow_move,
            .withhold_mask = ~(@as(u32, 1) << 7),
            .want_fault = .result_not_in_home,
        },
        .{ .m = &fload64_m, .kind = .corrupt_folded_fp_width, .withhold_mask = 0, .want_fault = .unsupported },
        .{ .m = &fload32_m, .kind = .corrupt_folded_fp_width, .withhold_mask = 0, .want_fault = .unsupported },
    };
    const avx_cpu = CpuFeatures{ .avx = true };
    for ([_]CpuFeatures{ .{}, avx_cpu }) |cpu| {
        for (Cases) |tc| {
            if (tc.avx_only and !cpu.avx) continue;
            const prev = regalloc.withheld;
            regalloc.withheld = tc.withhold_mask;
            defer regalloc.withheld = prev;
            var w = Mutation{ .kind = tc.kind };
            check.witness = &w.witness;
            defer check.witness = null;
            var out = try compileModuleFor(a, tc.m, .native, cpu);
            out.deinit(a);
            try t.expect(w.mutated > 0);
            try t.expectEqual([2]u32{ 1, 0 }, .{ w.refused, w.passed });
            try t.expectEqual(tc.want_fault, w.last_fault);
        }
    }
}

test "x86 hot/cold layout outlines cold noreturn panic blocks out of hot loops" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    var panic_b = try ssa.SsaBuilder.init(a, "panic_overflow", &.{.u64}, .u64);
    defer panic_b.deinit();
    panic_b.switchToBlock(try panic_b.createBlock());
    try panic_b.trap();
    var panic_fn = try panic_b.finish();
    panic_fn.attrs.noreturn_ = true;
    const panic_id = try m.addFunction(a, panic_fn);

    var b = try ssa.SsaBuilder.init(a, "hot_checked_loop", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const check_blk = try b.createBlock();
    const cold_blk = try b.createBlock();
    const step = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const n = try b.param(0);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const sum = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), check_blk, exit);
    b.switchToBlock(check_blk);
    const next_sum = try b.add(sum, i);
    try b.branch(try b.cmp(.cmp_ult, next_sum, sum), cold_blk, step);
    b.switchToBlock(cold_blk);
    _ = try b.call(panic_id, .u64, &.{i});
    try b.ret(try b.constU64(0));
    b.switchToBlock(step);
    try b.writeVar(0, step, try b.add(i, try b.constU64(1)));
    try b.writeVar(1, step, next_sum);
    try b.jump(head);
    b.switchToBlock(exit);
    try b.ret(sum);
    const fn_id = try m.addFunction(a, try b.finish());

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var c = try compileModule(a, &m, mode);
        defer c.deinit(a);
        const bytes = c.functionBytes(fn_id);
        // The normal `ret` (`0xc3`) of `exit` must precede the cold `call` (`0xe8`) outlined to the tail.
        const first_ret = mem.findScalar(u8, bytes, 0xc3).?;
        const call_pos = mem.findScalar(u8, bytes, 0xe8).?;
        try t.expect(first_ret < call_pos);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &c);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const run = try arena.getFn(*const fn (u64) callconv(abi) u64, fn_id);
            try t.expectEqual(@as(u64, 0), run(0));
            try t.expectEqual(@as(u64, 4950), run(100));
        }
    }
}

test "x86 fast-path shrink-wrapping skips prologue on early return and respects negative controls" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 0: Recursive `fib(n)`: `if n <= 1 { return n; } else { fib(n-1) + fib(n-2) }` -> MUST shrink-wrap!
    const fib_id: ssa.FnId = 0;
    {
        var b = try ssa.SsaBuilder.init(a, "fib", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        try b.branch(try b.cmp(.cmp_ule, n, try b.constU64(1)), fast, slow);
        b.switchToBlock(fast);
        try b.ret(n);
        b.switchToBlock(slow);
        const a1 = try b.call(fib_id, .u64, &.{try b.sub(n, try b.constU64(1))});
        const a2 = try b.call(fib_id, .u64, &.{try b.sub(n, try b.constU64(2))});
        try b.ret(try b.add(a1, a2));
        try t.expectEqual(fib_id, try m.addFunction(a, try b.finish()));
    }

    // 1: Helper leaf callee for slow paths.
    const helper_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "helper", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.mul(try b.param(0), try b.constU64(3)), try b.param(1)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2: Multi-param guard with slow-path callee-saved regs + stack frame -> MUST shrink-wrap!
    const guarded_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "guarded", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const slot = try b.stackAlloc(16, 8);
        try b.branch(try b.cmp(.cmp_eq, x, try b.constU64(0)), fast, slow);
        b.switchToBlock(fast);
        try b.ret(try b.add(y, try b.constU64(7)));
        b.switchToBlock(slow);
        try b.store64(slot, x, 0);
        const r1 = try b.call(helper_id, .u64, &.{ x, y });
        const saved_x = try b.load64(slot, 0);
        try b.ret(try b.add(try b.add(r1, saved_x), y));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3: Negative control — block 0 uses `stack_alloc` address -> MUST NOT shrink-wrap!
    const neg_stack_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_stack", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const slot = try b.stackAlloc(16, 8);
        const addr = try b.reinterpret(slot, .u64);
        try b.branch(try b.cmp(.cmp_eq, addr, try b.constU64(0)), fast, slow);
        b.switchToBlock(fast);
        try b.ret(x);
        b.switchToBlock(slow);
        try b.ret(try b.call(helper_id, .u64, &.{ x, x }));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 4: Negative control — fast block has 2 predecessors -> MUST NOT shrink-wrap!
    const neg_preds_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_preds", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(try b.cmp(.cmp_eq, x, try b.constU64(0)), fast, slow);
        b.switchToBlock(fast);
        try b.ret(try b.constU64(5));
        b.switchToBlock(slow);
        _ = try b.call(helper_id, .u64, &.{ x, x });
        try b.jump(fast);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 5: Negative control — fast block contains a call -> MUST NOT shrink-wrap!
    const neg_call_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_call", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(try b.cmp(.cmp_eq, x, try b.constU64(0)), fast, slow);
        b.switchToBlock(fast);
        try b.ret(try b.call(helper_id, .u64, &.{ x, try b.constU64(1) }));
        b.switchToBlock(slow);
        try b.ret(try b.call(helper_id, .u64, &.{ x, try b.constU64(2) }));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 6: Negative control — slow path has a backedge into block 0 -> MUST NOT shrink-wrap!
    const neg_backedge_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_backedge", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.branch(try b.cmp(.cmp_eq, x, try b.constU64(0)), fast, slow);
        b.switchToBlock(fast);
        try b.ret(try b.constU64(77));
        b.switchToBlock(slow);
        _ = try b.call(helper_id, .u64, &.{ x, x });
        try b.jump(entry);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 7: Negative control — narrow32-folded variable shift in block 0 with live RCX param -> MUST NOT shrink-wrap!
    const neg_folded_rcx_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_folded_rcx", &.{ .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const p2 = try b.param(2);
        const p3 = try b.param(3);
        const cnt = try b.bitAnd(p1, try b.constU64(31));
        const shifted = try b.shl(p2, cnt);
        const masked = try b.bitAnd(shifted, try b.constU64(0xffff_ffff));
        try b.branch(try b.cmp(.cmp_eq, masked, try b.constU64(0)), fast, slow);
        b.switchToBlock(fast);
        try b.ret(try b.add(p0, p3));
        b.switchToBlock(slow);
        const r1 = try b.call(helper_id, .u64, &.{ p0, p3 });
        try b.ret(try b.add(r1, try b.add(p0, p3)));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var c = try compileModuleFor(a, &m, mode, .{});
        defer c.deinit(a);
        // Shrink-wrapped functions must NOT begin with `push rbp` (`0x55`); negative controls MUST.
        try t.expect(c.functionBytes(fib_id)[0] != 0x55);
        try t.expect(c.functionBytes(guarded_id)[0] != 0x55);
        try t.expectEqual(@as(u8, 0x55), c.functionBytes(neg_stack_id)[0]);
        try t.expectEqual(@as(u8, 0x55), c.functionBytes(neg_preds_id)[0]);
        try t.expectEqual(@as(u8, 0x55), c.functionBytes(neg_call_id)[0]);
        try t.expectEqual(@as(u8, 0x55), c.functionBytes(neg_backedge_id)[0]);
        try t.expectEqual(@as(u8, 0x55), c.functionBytes(neg_folded_rcx_id)[0]);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &c);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const fib = try arena.getFn(*const fn (u64) callconv(abi) u64, fib_id);
            const expected_fib = [_]u64{ 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144 };
            for (expected_fib, 0..) |want, n_in| try t.expectEqual(want, fib(n_in));
            const guarded = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, guarded_id);
            try t.expectEqual(@as(u64, 17), guarded(0, 10));
            try t.expectEqual(@as(u64, 3 * 5 + 10 + 5 + 10), guarded(5, 10));
            const neg_preds = try arena.getFn(*const fn (u64) callconv(abi) u64, neg_preds_id);
            try t.expectEqual(@as(u64, 5), neg_preds(0));
            try t.expectEqual(@as(u64, 5), neg_preds(9));
            const neg_backedge = try arena.getFn(*const fn (u64) callconv(abi) u64, neg_backedge_id);
            try t.expectEqual(@as(u64, 77), neg_backedge(0));
            const neg_folded = try arena.getFn(*const fn (u64, u64, u64, u64) callconv(abi) u64, neg_folded_rcx_id);
            try t.expectEqual(@as(u64, 10 + 40), neg_folded(10, 3, 0, 40));
            try t.expectEqual(@as(u64, (3 * 10 + 40) + 10 + 40), neg_folded(10, 3, 5, 40));
        }
    }
}

test "x86 dense switch chains lower to PC-relative jump tables with bounds checks and negative controls" {
    const t = testing;
    const a = t.allocator;
    const buildSwitch = struct {
        fn build(
            alloc: Allocator,
            name: []const u8,
            keys: []const u64,
            vals: []const u64,
            default_val: u64,
            in_loop: bool,
        ) !ssa.Function {
            var b = try ssa.SsaBuilder.init(alloc, name, &.{.u64}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const head = if (in_loop) try b.createBlock() else entry;
            const exit = if (in_loop) try b.createBlock() else ssa.NONE;
            var chain: [32]ssa.BlockId = undefined;
            var arms: [32]ssa.BlockId = undefined;
            for (0..keys.len) |k| {
                chain[k] = if (k == 0 and !in_loop) entry else try b.createBlock();
                arms[k] = try b.createBlock();
            }
            const def_blk = try b.createBlock();
            const join = if (in_loop) try b.createBlock() else ssa.NONE;
            b.switchToBlock(entry);
            const x = try b.param(0);
            if (in_loop) {
                try b.writeVar(0, entry, try b.constU64(0));
                try b.writeVar(1, entry, try b.constU64(0));
                try b.jump(head);
                b.switchToBlock(head);
                const i = try b.readVar(0, head);
                try b.branch(try b.cmp(.cmp_ult, i, x), chain[0], exit);
                b.switchToBlock(chain[0]);
            }
            const scrut = if (in_loop) try b.bitAnd(try b.readVar(0, chain[0]), try b.constU64(15)) else x;
            for (keys, 0..) |key, k| {
                b.switchToBlock(chain[k]);
                const next = if (k + 1 < keys.len) chain[k + 1] else def_blk;
                const cmp = try b.cmp(.cmp_eq, scrut, try b.constU64(key));
                try b.branch(cmp, arms[k], next);
            }
            for (vals, 0..) |v, k| {
                b.switchToBlock(arms[k]);
                if (in_loop) {
                    const acc = try b.readVar(1, arms[k]);
                    try b.writeVar(1, arms[k], try b.add(acc, try b.constU64(v)));
                    try b.jump(join);
                } else {
                    try b.ret(try b.add(x, try b.constU64(v)));
                }
            }
            b.switchToBlock(def_blk);
            if (in_loop) {
                const acc = try b.readVar(1, def_blk);
                try b.writeVar(1, def_blk, try b.add(acc, try b.constU64(default_val)));
                try b.jump(join);
                b.switchToBlock(join);
                const i_now = try b.readVar(0, join);
                try b.writeVar(0, join, try b.add(i_now, try b.constU64(1)));
                try b.jump(head);
                b.switchToBlock(exit);
                try b.ret(try b.readVar(1, exit));
            } else {
                try b.ret(try b.constU64(default_val));
            }
            return b.finish();
        }
    }.build;

    var m: ssa.Module = .{};
    defer m.deinit(a);
    const dense_keys = [_]u64{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
    const dense_vals = [_]u64{ 11, 23, 37, 41, 53, 67, 71, 83, 97, 101, 109, 113, 127, 131, 137, 149 };
    const dense_id = try m.addFunction(a, try buildSwitch(a, "dense16", &dense_keys, &dense_vals, 999, false));

    const neg_keys = [_]u64{
        @bitCast(@as(i64, -4)),
        @bitCast(@as(i64, -3)),
        @bitCast(@as(i64, -2)),
        @bitCast(@as(i64, -1)),
        1,
        2,
        3,
    };
    const neg_vals = [_]u64{ 10, 20, 30, 40, 50, 60, 70 };
    const signed_id = try m.addFunction(a, try buildSwitch(a, "signed_neg", &neg_keys, &neg_vals, 777, false));
    const wide_base: u64 = 0x1_0000_0000;
    const wide_keys = [_]u64{ wide_base, wide_base + 1, wide_base + 2, wide_base + 3, wide_base + 4, wide_base + 5 };
    const wide_vals = [_]u64{ 3, 6, 9, 12, 15, 18 };
    const wide_id = try m.addFunction(a, try buildSwitch(a, "wide_base64", &wide_keys, &wide_vals, 555, false));
    const loop_id = try m.addFunction(a, try buildSwitch(a, "loop_jt", &dense_keys, &dense_vals, 5, true));

    // Negative controls: sparse keys (>50% empty) and small switch (<6 cases) must NOT emit jump tables.
    const sparse_keys = [_]u64{ 0, 100, 200, 300, 400, 500, 600, 700 };
    const sparse_vals = [_]u64{ 1, 2, 3, 4, 5, 6, 7, 8 };
    const sparse_id = try m.addFunction(a, try buildSwitch(a, "sparse8", &sparse_keys, &sparse_vals, 888, false));
    const small_keys = [_]u64{ 0, 1, 2, 3 };
    const small_vals = [_]u64{ 10, 20, 30, 40 };
    const small_id = try m.addFunction(a, try buildSwitch(a, "small4", &small_keys, &small_vals, 666, false));

    // `jmp r10` encodes as `41 ff e2`; `lea r10, [rip + disp32]` encodes as `4c 8d 15`.
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var c = try compileModule(a, &m, mode);
        defer c.deinit(a);
        try t.expect(mem.find(u8, c.functionBytes(dense_id), "\x41\xff\xe2") != null);
        try t.expect(mem.find(u8, c.functionBytes(dense_id), "\x4c\x8d\x15") != null);
        try t.expect(mem.find(u8, c.functionBytes(signed_id), "\x41\xff\xe2") != null);
        try t.expect(mem.find(u8, c.functionBytes(wide_id), "\x41\xff\xe2") != null);
        try t.expect(mem.find(u8, c.functionBytes(loop_id), "\x41\xff\xe2") != null);
        try t.expect(mem.find(u8, c.functionBytes(sparse_id), "\x41\xff\xe2") == null);
        try t.expect(mem.find(u8, c.functionBytes(small_id), "\x41\xff\xe2") == null);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &c);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const dense_fn = try arena.getFn(*const fn (u64) callconv(abi) u64, dense_id);
            for (dense_keys, dense_vals) |k, v| try t.expectEqual(k +% v, dense_fn(k));
            for ([_]u64{ 16, 17, 255, 1000, math.maxInt(i64), math.maxInt(u64), @bitCast(@as(i64, -1)) }) |k| {
                try t.expectEqual(@as(u64, 999), dense_fn(k));
            }
            const signed_fn = try arena.getFn(*const fn (u64) callconv(abi) u64, signed_id);
            for (neg_keys, neg_vals) |k, v| try t.expectEqual(k +% v, signed_fn(k));
            for ([_]u64{
                0,
                4,
                100,
                @bitCast(@as(i64, -5)),
                @bitCast(@as(i64, math.minInt(i64))),
                @bitCast(@as(i64, math.maxInt(i64))),
            }) |k| {
                try t.expectEqual(@as(u64, 777), signed_fn(k));
            }
            const wide_fn = try arena.getFn(*const fn (u64) callconv(abi) u64, wide_id);
            for (wide_keys, wide_vals) |k, v| try t.expectEqual(k +% v, wide_fn(k));
            for ([_]u64{ 0, wide_base - 1, wide_base + 6, math.maxInt(u64) }) |k| {
                try t.expectEqual(@as(u64, 555), wide_fn(k));
            }
            const loop_fn = try arena.getFn(*const fn (u64) callconv(abi) u64, loop_id);
            var want_sum: u64 = 0;
            for (0..64) |idx| want_sum += dense_vals[idx & 15];
            try t.expectEqual(want_sum, loop_fn(64));
            const sparse_fn = try arena.getFn(*const fn (u64) callconv(abi) u64, sparse_id);
            for (sparse_keys, sparse_vals) |k, v| try t.expectEqual(k +% v, sparse_fn(k));
            try t.expectEqual(@as(u64, 888), sparse_fn(50));
            const small_fn = try arena.getFn(*const fn (u64) callconv(abi) u64, small_id);
            for (small_keys, small_vals) |k, v| try t.expectEqual(k +% v, small_fn(k));
            try t.expectEqual(@as(u64, 666), small_fn(9));
        }
    }

    // Witness negative test: mutating jump-table bytes or key-to-target mapping with unchanged metadata
    // must be rejected by `check.input()` + `regalloc_check`.
    const CorruptJt = struct {
        witness: check.Witness = .{ .see = see },
        checked_fns: u32 = 0,
        refused_cases: u32 = 0,

        fn runCase(
            tmp: Allocator,
            in: regalloc_check.Input,
            starts_usize: []const usize,
            edges: []const check.Emitted.Edge,
            code_bytes: []const u8,
            jts: []const regalloc_check.Input.JumpTable,
        ) ?@FieldType(regalloc_check.Fault, "kind") {
            const empty_refs = [_]Relocation{};
            const built = check.input(tmp, in.f, .sysv, in.locs, in.masks, in.fp_masks, empty_refs, .{
                .code = code_bytes,
                .marks = in.marks,
                .starts = starts_usize,
                .edges = edges,
                .exit = in.body_end,
                .frame = @intCast(in.frame - in.gap),
                .alignment = if (in.gap != 0) 32 else 16,
                .framed = in.abi.frame != regalloc_check.NO,
                .landings = in.landings,
                .vectors = in.vectors,
                .shrink_wrap = in.shrink_wrap,
                .jump_tables = jts,
            }) catch unreachable;
            var fault: regalloc_check.Fault = .{};
            regalloc_check.For(check.Decoder).run(tmp, built, .{ .code = code_bytes }, &fault) catch {
                return fault.kind;
            };
            return null;
        }

        fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            if (in.jump_tables.len == 0) return;
            self.checked_fns += 1;
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const tmp = arena.allocator();
            const starts_usize = tmp.alloc(usize, in.starts.len) catch unreachable;
            for (in.starts, starts_usize) |s, *d| d.* = s;
            const edges = tmp.alloc(check.Emitted.Edge, in.jumps.len) catch unreachable;
            for (in.jumps, edges) |j, *d| d.* = .{ .end = j.pos + 5, .block = j.target };
            // Sanity check: unmutated bytes + metadata must pass `check.input()` + `regalloc_check`.
            assert(runCase(tmp, in, starts_usize, edges, isa.code, in.jump_tables) == null);

            const jt = in.jump_tables[0];
            assert(jt.jmp_pos == jt.lea_pos + 14);

            // 1. Corrupted table entry byte (metadata unchanged).
            {
                const bad = tmp.dupe(u8, isa.code) catch unreachable;
                bad[jt.table_pos] ^= 1;
                assert(runCase(tmp, in, starts_usize, edges, bad, in.jump_tables) == .wrong_patch);
                self.refused_cases += 1;
            }
            // 2. Corrupted `lea r10, [rip+disp]` displacement.
            {
                const bad = tmp.dupe(u8, isa.code) catch unreachable;
                bad[jt.lea_pos + 3] ^= 1;
                assert(runCase(tmp, in, starts_usize, edges, bad, in.jump_tables) == .wrong_patch);
                self.refused_cases += 1;
            }
            // 3. Corrupted `movsxd` SIB scale (x4 -> x8).
            {
                const bad = tmp.dupe(u8, isa.code) catch unreachable;
                bad[jt.lea_pos + 10] ^= 0x40;
                assert(runCase(tmp, in, starts_usize, edges, bad, in.jump_tables) == .wrong_patch);
                self.refused_cases += 1;
            }
            // 4. Corrupted `movsxd` SIB base (r10 -> r11).
            {
                const bad = tmp.dupe(u8, isa.code) catch unreachable;
                bad[jt.lea_pos + 10] ^= 1;
                assert(runCase(tmp, in, starts_usize, edges, bad, in.jump_tables) == .wrong_patch);
                self.refused_cases += 1;
            }
            // 5. Corrupted `add r10, rax` opcode (`add` -> `sub`).
            {
                const bad = tmp.dupe(u8, isa.code) catch unreachable;
                bad[jt.lea_pos + 12] = 0x29;
                assert(runCase(tmp, in, starts_usize, edges, bad, in.jump_tables) == .wrong_patch);
                self.refused_cases += 1;
            }
            // 5b. Corrupted `movsxd` destination (`rax` -> `rcx`) while `add` still reads `rax`.
            {
                const bad = tmp.dupe(u8, isa.code) catch unreachable;
                bad[jt.lea_pos + 9] ^= 0x08;
                assert(runCase(tmp, in, starts_usize, edges, bad, in.jump_tables) == .wrong_patch);
                self.refused_cases += 1;
            }
            // 5c. Corrupted `add r10, rax` source (`rax` -> `rcx`) while `movsxd` writes `rax`.
            {
                const bad = tmp.dupe(u8, isa.code) catch unreachable;
                bad[jt.lea_pos + 13] ^= 0x08;
                assert(runCase(tmp, in, starts_usize, edges, bad, in.jump_tables) == .wrong_patch);
                self.refused_cases += 1;
            }
            // 6. Corrupted `jmp r10` (`jmp r10` -> `jmp rax`).
            {
                const bad = tmp.dupe(u8, isa.code) catch unreachable;
                bad[jt.jmp_pos] = 0x40;
                bad[jt.jmp_pos + 2] = 0xe0;
                assert(runCase(tmp, in, starts_usize, edges, bad, in.jump_tables) == .wrong_patch);
                self.refused_cases += 1;
            }
            // 7. Swapped key-to-target mapping (with matching table bytes so `validateJumpTables` catches it).
            {
                const bad = tmp.dupe(u8, isa.code) catch unreachable;
                const bad_jts = tmp.dupe(regalloc_check.Input.JumpTable, in.jump_tables) catch unreachable;
                const bad_targets = tmp.dupe(u32, jt.targets) catch unreachable;
                mem.swap(u32, &bad_targets[0], &bad_targets[1]);
                for (0..2) |k| {
                    const delta: i32 = @intCast(@as(i64, in.starts[bad_targets[k]]) - @as(i64, jt.table_pos));
                    mem.writeInt(i32, bad[jt.table_pos + k * 4 ..][0..4], delta, .little);
                }
                bad_jts[0].targets = bad_targets;
                assert(runCase(tmp, in, starts_usize, edges, bad, bad_jts) == .wrong_edge);
                self.refused_cases += 1;
            }
            if (!jt.exhaustive) {
                // 8. Bounds check compares wrong register while load indexes `jt.idx_reg`.
                {
                    const bad = tmp.dupe(u8, isa.code) catch unreachable;
                    assert((bad[jt.cmp_pos + 2] & 0xf8) == 0xf8);
                    bad[jt.cmp_pos + 2] ^= 1;
                    assert(runCase(tmp, in, starts_usize, edges, bad, in.jump_tables) == .wrong_patch);
                    self.refused_cases += 1;
                }
                // 9. Signed branch (`jg`) instead of unsigned (`ja`) for the bounds guard.
                {
                    const bad = tmp.dupe(u8, isa.code) catch unreachable;
                    assert(bad[jt.lea_pos - 5] == 0x87);
                    bad[jt.lea_pos - 5] = 0x8f;
                    assert(runCase(tmp, in, starts_usize, edges, bad, in.jump_tables) == .wrong_patch);
                    self.refused_cases += 1;
                }
                // 10. Normalization immediate mismatch (when `min_val != 0`, corrupt the subtracted constant).
                if (jt.min_val != 0) {
                    const bad = tmp.dupe(u8, isa.code) catch unreachable;
                    bad[jt.norm_pos + 3] ^= 1;
                    assert(runCase(tmp, in, starts_usize, edges, bad, in.jump_tables) == .wrong_patch);
                    self.refused_cases += 1;
                }
                // 12. Setting `exhaustive = true` while `cmp + ja` is present (`cmp_pos != lea_pos`).
                {
                    const bad_jts = tmp.dupe(regalloc_check.Input.JumpTable, in.jump_tables) catch unreachable;
                    bad_jts[0].exhaustive = true;
                    assert(runCase(tmp, in, starts_usize, edges, isa.code, bad_jts) == .wrong_patch);
                    self.refused_cases += 1;
                }
            } else {
                assert(jt.min_val == 0);
                assert(jt.norm_pos == jt.lea_pos);
                assert(jt.cmp_pos == jt.lea_pos);
                // 8b. Clearing `exhaustive` on an exhaustive table (no `cmp + ja`) must be rejected.
                {
                    const bad_jts = tmp.dupe(regalloc_check.Input.JumpTable, in.jump_tables) catch unreachable;
                    bad_jts[0].exhaustive = false;
                    assert(runCase(tmp, in, starts_usize, edges, isa.code, bad_jts) == .wrong_patch);
                    self.refused_cases += 1;
                }
                // 9b. Non-zero `min_val` on an exhaustive table must be rejected.
                {
                    const bad_jts = tmp.dupe(regalloc_check.Input.JumpTable, in.jump_tables) catch unreachable;
                    bad_jts[0].min_val = 1;
                    assert(runCase(tmp, in, starts_usize, edges, isa.code, bad_jts) == .wrong_patch);
                    self.refused_cases += 1;
                }
            }
            // 11. Internal branch jumping into the dispatch sequence must be rejected.
            if (jt.head == 0) {
                const ins_len: u32 = 8;
                const cut = jt.norm_pos;
                const bad = tmp.alloc(u8, isa.code.len + ins_len) catch unreachable;
                @memcpy(bad[0..cut], isa.code[0..cut]);
                // 3x `nop; test idx_reg, idx_reg; jz rel8 -> (target + ins_len)` (8 bytes preserves table alignment).
                assert(jt.idx_reg < 8);
                const test_modrm: u8 = 0xc0 | (jt.idx_reg << 3) | jt.idx_reg;
                const jump_dest = if (jt.exhaustive) jt.lea_pos + 7 else jt.lea_pos;
                const disp: i8 = @intCast(@as(i64, jump_dest) - @as(i64, cut));
                bad[cut..][0..8].* = .{ 0x90, 0x90, 0x90, 0x48, 0x85, test_modrm, 0x74, @bitCast(disp) };
                @memcpy(bad[cut + ins_len ..], isa.code[cut..]);
                const sh_starts = tmp.dupe(usize, starts_usize) catch unreachable;
                for (sh_starts[1..]) |*s| s.* += ins_len;
                const sh_marks = tmp.dupe(check.Mark, in.marks) catch unreachable;
                for (sh_marks) |*mk| {
                    if (mk.pos > cut) {
                        mk.pos += ins_len;
                    }
                }
                const sh_edges = tmp.dupe(check.Emitted.Edge, edges) catch unreachable;
                for (sh_edges) |*e| {
                    if (e.end > cut) {
                        e.end += ins_len;
                    }
                }
                const sh_jts = tmp.dupe(regalloc_check.Input.JumpTable, in.jump_tables) catch unreachable;
                sh_jts[0].norm_pos += ins_len;
                sh_jts[0].cmp_pos += ins_len;
                sh_jts[0].lea_pos += ins_len;
                sh_jts[0].jmp_pos += ins_len;
                sh_jts[0].table_pos += ins_len;
                var sh_in = in;
                sh_in.marks = sh_marks;
                sh_in.body_end += ins_len;
                assert(runCase(tmp, sh_in, sh_starts, sh_edges, bad, sh_jts) == .wrong_edge);
                self.refused_cases += 1;
            }
        }
    };
    var witness = CorruptJt{};
    check.witness = &witness.witness;
    defer check.witness = null;
    var checked = try compileModule(a, &m, .native);
    defer checked.deinit(a);
    try t.expectEqual(@as(u32, 4), witness.checked_fns);
    try t.expectEqual(@as(u32, 3 * 12 + 11 + 2 + 3), witness.refused_cases);
}

test "x86 exhaustive jump tables omit bounds checks for provably bounded scrutinees and reject spoofing" {
    const t = testing;
    const a = t.allocator;

    const ScrutKind = enum {
        and15,
        lsr60,
        load8_shr5,
        urem12,
        load8_udiv16,
        select_masked,
        noncontig_mask,
        unbounded,
        and31,
        lsr64,
        copy_and15,
    };

    const buildBoundedSwitch = struct {
        fn build(
            alloc: Allocator,
            name: []const u8,
            kind: ScrutKind,
            keys: []const u64,
            vals: []const u64,
            default_val: u64,
        ) !ssa.Function {
            const is_ptr = kind == .load8_shr5 or kind == .load8_udiv16;
            const p_ty: ssa.IrType = if (is_ptr) .ptr else .u64;
            var b = try ssa.SsaBuilder.init(alloc, name, &.{p_ty}, .u64);
            defer b.deinit();
            var chain: [32]ssa.BlockId = undefined;
            var arms: [32]ssa.BlockId = undefined;
            for (0..keys.len) |k| {
                chain[k] = try b.createBlock();
                arms[k] = try b.createBlock();
            }
            const def_blk = try b.createBlock();
            b.switchToBlock(chain[0]);
            const x = try b.param(0);
            const scrut: ssa.ValueId = switch (kind) {
                .and15 => try b.bitAnd(x, try b.constU64(0xf)),
                .lsr60 => try b.lsr(x, try b.constU64(60)),
                .load8_shr5 => try b.lsr(try b.load8(x, 0), try b.constU64(5)),
                .urem12 => try b.urem(x, try b.constU64(12)),
                .load8_udiv16 => try b.udiv(try b.load8(x, 0), try b.constU64(16)),
                .select_masked => blk: {
                    const cond = try b.bitAnd(x, try b.constU64(16));
                    const lo = try b.bitAnd(x, try b.constU64(7));
                    const hi = try b.bitAnd(x, try b.constU64(15));
                    break :blk try b.select(.u64, cond, hi, lo);
                },
                .noncontig_mask => try b.bitAnd(x, try b.constU64(0x17)),
                .unbounded => x,
                .and31 => try b.bitAnd(x, try b.constU64(0x1f)),
                .lsr64 => try b.lsr(x, try b.constU64(64)),
                .copy_and15 => try b.know(try b.bitAnd(x, try b.constU64(0xf)), .{ .below = 16 }),
            };
            for (keys, 0..) |key, k| {
                b.switchToBlock(chain[k]);
                const next = if (k + 1 < keys.len) chain[k + 1] else def_blk;
                const cmp = try b.cmp(.cmp_eq, scrut, try b.constU64(key));
                try b.branch(cmp, arms[k], next);
            }
            for (vals, 0..) |v, k| {
                b.switchToBlock(arms[k]);
                try b.ret(try b.constU64(v));
            }
            b.switchToBlock(def_blk);
            try b.ret(try b.constU64(default_val));
            return b.finish();
        }
    }.build;

    // Direct unit checks of `regalloc_check.Input.scrutineeMax` boundaries and rejections.
    {
        const BoundCase = enum {
            param,
            and15,
            copy_and15,
            load8,
            load16,
            load32,
            sh0,
            sh64,
            sh60,
            load8_sh5,
            rem0,
            rem12,
            div0,
            div1,
            load8_div16,
            sel_ok,
            sel_bad,
            both_and,
            u16_and,
        };
        const cases = [_]struct { kind: BoundCase, want: ?u64 }{
            .{ .kind = .param, .want = null },
            .{ .kind = .and15, .want = 15 },
            .{ .kind = .copy_and15, .want = null },
            .{ .kind = .load8, .want = 255 },
            .{ .kind = .load16, .want = 0xffff },
            .{ .kind = .load32, .want = 0xffff_ffff },
            .{ .kind = .sh0, .want = null },
            .{ .kind = .sh64, .want = null },
            .{ .kind = .sh60, .want = 15 },
            .{ .kind = .load8_sh5, .want = 7 },
            .{ .kind = .rem0, .want = null },
            .{ .kind = .rem12, .want = 11 },
            .{ .kind = .div0, .want = null },
            .{ .kind = .div1, .want = null },
            .{ .kind = .load8_div16, .want = 15 },
            .{ .kind = .sel_ok, .want = 15 },
            .{ .kind = .sel_bad, .want = null },
            .{ .kind = .both_and, .want = 31 },
            .{ .kind = .u16_and, .want = null },
        };
        for (cases) |tc| {
            var b = try ssa.SsaBuilder.init(a, "bounds_unit", &.{ .u64, .ptr }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const p = try b.param(1);
            const val: ssa.ValueId = switch (tc.kind) {
                .param => x,
                .and15 => try b.bitAnd(x, try b.constU64(15)),
                .copy_and15 => try b.know(try b.bitAnd(x, try b.constU64(15)), .{ .below = 16 }),
                .load8 => try b.load8(p, 0),
                .load16 => try b.load16(p, 0),
                .load32 => try b.load32(p, 0),
                .sh0 => try b.lsr(x, try b.constU64(0)),
                .sh64 => try b.lsr(x, try b.constU64(64)),
                .sh60 => try b.lsr(x, try b.constU64(60)),
                .load8_sh5 => try b.lsr(try b.load8(p, 0), try b.constU64(5)),
                .rem0 => try b.urem(x, try b.constU64(0)),
                .rem12 => try b.urem(x, try b.constU64(12)),
                .div0 => try b.udiv(x, try b.constU64(0)),
                .div1 => try b.udiv(x, try b.constU64(1)),
                .load8_div16 => try b.udiv(try b.load8(p, 0), try b.constU64(16)),
                .sel_ok => try b.select(
                    .u64,
                    x,
                    try b.bitAnd(x, try b.constU64(15)),
                    try b.lsr(try b.load8(p, 0), try b.constU64(5)),
                ),
                .sel_bad => try b.select(.u64, x, try b.bitAnd(x, try b.constU64(15)), x),
                .both_and => try b.bitAnd(try b.load8(p, 0), try b.constU64(31)),
                .u16_and => try b.bitAnd(x, try b.constU64(15)),
            };
            try b.ret(val);
            var f = try b.finish();
            defer f.deinit(a);
            const ret_val = f.insts.items(.lhs)[f.blocks.items[0].inst_end - 1];
            if (tc.kind == .u16_and) f.insts.items(.ty)[ret_val] = .u16;
            try t.expectEqual(tc.want, regalloc_check.Input.scrutineeMax(&f, ret_val));
        }
    }

    var m: ssa.Module = .{};
    defer m.deinit(a);
    const k0_14 = [_]u64{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14 };
    const v0_14 = [_]u64{ 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150 };
    const k1_15 = [_]u64{ 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
    const k0_15 = [_]u64{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
    const v0_15 = [_]u64{ 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160 };
    const k0_6 = [_]u64{ 0, 1, 2, 3, 4, 5, 6 };
    const v0_6 = [_]u64{ 11, 22, 33, 44, 55, 66, 77 };
    const k0_10 = [_]u64{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10 };
    const v0_10 = [_]u64{ 5, 15, 25, 35, 45, 55, 65, 75, 85, 95, 105 };
    const k0_7 = [_]u64{ 0, 1, 2, 3, 4, 5, 6, 7 };
    const v0_7 = [_]u64{ 3, 6, 9, 12, 15, 18, 21, 24 };
    const k_noncontig = [_]u64{ 0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19 };
    const v_noncontig = [_]u64{ 100, 101, 102, 103, 104, 105, 106, 107, 116, 117, 118, 119 };

    // Positive exhaustive cases (0..8).
    const and15_hi_id = try m.addFunction(a, try buildBoundedSwitch(a, "and15_hi", .and15, &k0_14, &v0_14, 999));
    const and15_lo_id = try m.addFunction(a, try buildBoundedSwitch(a, "and15_lo", .and15, &k1_15, &v0_14, 998));
    const and15_full_id = try m.addFunction(a, try buildBoundedSwitch(a, "and15_full", .and15, &k0_15, &v0_15, 997));
    const lsr60_id = try m.addFunction(a, try buildBoundedSwitch(a, "lsr60", .lsr60, &k0_14, &v0_14, 996));
    const load8_shr5_id = try m.addFunction(a, try buildBoundedSwitch(a, "load8_shr5", .load8_shr5, &k0_6, &v0_6, 995));
    const urem12_id = try m.addFunction(a, try buildBoundedSwitch(a, "urem12", .urem12, &k0_10, &v0_10, 994));
    const load8_udiv16_id = try m.addFunction(
        a,
        try buildBoundedSwitch(a, "load8_udiv16", .load8_udiv16, &k0_14, &v0_14, 993),
    );
    const select_id = try m.addFunction(
        a,
        try buildBoundedSwitch(a, "select_masked", .select_masked, &k0_14, &v0_14, 992),
    );
    const noncontig_id = try m.addFunction(
        a,
        try buildBoundedSwitch(a, "noncontig_mask", .noncontig_mask, &k_noncontig, &v_noncontig, 991),
    );

    // Negative controls (9..12): MUST NOT be exhaustive (must emit `cmp + ja`).
    const unbounded_id = try m.addFunction(a, try buildBoundedSwitch(a, "unbounded", .unbounded, &k0_14, &v0_14, 888));
    const and31_id = try m.addFunction(a, try buildBoundedSwitch(a, "and31_sparse8", .and31, &k0_7, &v0_7, 887));
    const lsr64_id = try m.addFunction(a, try buildBoundedSwitch(a, "lsr64_wraps", .lsr64, &k0_14, &v0_14, 886));
    const copy_id = try m.addFunction(a, try buildBoundedSwitch(a, "copy_and15", .copy_and15, &k0_14, &v0_14, 885));

    // Witness verifies exact `exhaustive` classification and proves `regalloc_check` rejects
    // stripping `cmp + ja` + spoofing `exhaustive = true` on every non-exhaustive control.
    const ExhWitness = struct {
        witness: check.Witness = .{ .see = see },
        exhaustive_seen: u32 = 0,
        guarded_seen: u32 = 0,
        spoof_rejected: u32 = 0,

        fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            assert(in.jump_tables.len == 1);
            const jt = in.jump_tables[0];
            const name = in.f.name;
            const want_exh = !mem.eql(u8, name, "unbounded") and
                !mem.eql(u8, name, "and31_sparse8") and
                !mem.eql(u8, name, "lsr64_wraps") and
                !mem.eql(u8, name, "copy_and15");
            assert(jt.exhaustive == want_exh);
            if (jt.exhaustive) {
                assert(jt.min_val == 0);
                assert(jt.norm_pos == jt.lea_pos);
                assert(jt.cmp_pos == jt.lea_pos);
                self.exhaustive_seen += 1;
                return;
            }
            self.guarded_seen += 1;
            // Strip `cmp + ja` (between `cmp_pos` and `lea_pos`) and trailing `hop(default)` after `jmp_pos`,
            // then spoof `exhaustive = true` with consistent table offsets and marks: `regalloc_check`
            // MUST reject every unbounded / under-spanned scrutinee with `.wrong_edge`.
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const tmp = arena.allocator();
            const guard_len = jt.lea_pos - jt.cmp_pos;
            const disp_end = jt.jmp_pos + 3;
            const blk0_end = in.starts[1];
            const tail_len = blk0_end - disp_end;
            const cut_total = guard_len + tail_len;
            const new_body_end = in.body_end - cut_total;
            const new_table_pos = (new_body_end + 3) & ~@as(u32, 3);
            const pad_len = new_table_pos - new_body_end;
            const tbl_bytes = jt.targets.len * 4;
            const bad = tmp.alloc(u8, new_table_pos + tbl_bytes) catch unreachable;
            @memcpy(bad[0..jt.cmp_pos], isa.code[0..jt.cmp_pos]);
            const new_lea_pos = jt.cmp_pos;
            const new_jmp_pos = jt.jmp_pos - guard_len;
            @memcpy(bad[new_lea_pos .. new_jmp_pos + 3], isa.code[jt.lea_pos..disp_end]);
            @memcpy(bad[new_jmp_pos + 3 .. new_body_end], isa.code[blk0_end..in.body_end]);
            @memset(bad[new_body_end..new_table_pos], 0xcc);
            const lea_disp: i32 = @intCast(@as(i64, new_table_pos) - @as(i64, new_lea_pos + 7));
            mem.writeInt(i32, bad[new_lea_pos + 3 ..][0..4], lea_disp, .little);

            const sh_starts = tmp.alloc(usize, in.starts.len) catch unreachable;
            sh_starts[0] = in.starts[0];
            for (in.starts[1..], sh_starts[1..]) |s, *d| d.* = s - cut_total;
            for (jt.targets, 0..) |target, k| {
                const delta: i32 = @intCast(@as(i64, @intCast(sh_starts[target])) - @as(i64, new_table_pos));
                mem.writeInt(i32, bad[new_table_pos + k * 4 ..][0..4], delta, .little);
            }
            const sh_marks = tmp.dupe(check.Mark, in.marks) catch unreachable;
            for (sh_marks) |*mk| {
                if (mk.pos >= blk0_end) mk.pos -= cut_total;
            }
            var sh_edges: ArrayListUnmanaged(check.Emitted.Edge) = .empty;
            for (in.jumps) |j| {
                if (j.pos >= disp_end and j.pos < blk0_end) continue;
                const pos = if (j.pos >= blk0_end) j.pos - cut_total else j.pos;
                sh_edges.append(tmp, .{ .end = pos + 5, .block = j.target }) catch unreachable;
            }
            _ = pad_len;
            const bad_jts = tmp.dupe(regalloc_check.Input.JumpTable, in.jump_tables) catch unreachable;
            bad_jts[0].exhaustive = true;
            bad_jts[0].norm_pos = new_lea_pos;
            bad_jts[0].cmp_pos = new_lea_pos;
            bad_jts[0].lea_pos = new_lea_pos;
            bad_jts[0].jmp_pos = new_jmp_pos;
            bad_jts[0].table_pos = new_table_pos;

            const empty_refs = [_]Relocation{};
            const built = check.input(tmp, in.f, .sysv, in.locs, in.masks, in.fp_masks, empty_refs, .{
                .code = bad,
                .marks = sh_marks,
                .starts = sh_starts,
                .edges = sh_edges.items,
                .exit = new_body_end,
                .frame = @intCast(in.frame - in.gap),
                .alignment = if (in.gap != 0) 32 else 16,
                .framed = in.abi.frame != regalloc_check.NO,
                .landings = in.landings,
                .vectors = in.vectors,
                .shrink_wrap = in.shrink_wrap,
                .jump_tables = bad_jts,
            }) catch unreachable;
            var fault: regalloc_check.Fault = .{};
            const res = regalloc_check.For(check.Decoder).run(tmp, built, .{ .code = bad }, &fault);
            assert(res == error.WrongAllocation);
            assert(fault.kind == .wrong_edge);
            self.spoof_rejected += 1;
        }
    };

    var w = ExhWitness{};
    check.witness = &w.witness;
    defer check.witness = null;
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        if (mode == .native_windows) check.witness = null;
        var c = try compileModule(a, &m, mode);
        defer c.deinit(a);
        // Every function emits a jump table (`jmp r10` = `41 ff e2`).
        for ([_]ssa.FnId{
            and15_hi_id,
            and15_lo_id,
            and15_full_id,
            lsr60_id,
            load8_shr5_id,
            urem12_id,
            load8_udiv16_id,
            select_id,
            noncontig_id,
            unbounded_id,
            and31_id,
            lsr64_id,
            copy_id,
        }) |id| {
            try t.expect(mem.find(u8, c.functionBytes(id), "\x41\xff\xe2") != null);
        }
        // Exhaustive tables have no `ja rel32` (`0f 87`) or `ja rel8` (`77`) bounds branch.
        for ([_]ssa.FnId{ and15_hi_id, and15_lo_id, and15_full_id, lsr60_id, load8_shr5_id, urem12_id }) |id| {
            try t.expect(mem.find(u8, c.functionBytes(id), "\x0f\x87") == null);
            try t.expect(mem.findScalar(u8, c.functionBytes(id), 0x77) == null);
        }

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &c);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const f_hi = try arena.getFn(*const fn (u64) callconv(abi) u64, and15_hi_id);
            const f_lo = try arena.getFn(*const fn (u64) callconv(abi) u64, and15_lo_id);
            const f_full = try arena.getFn(*const fn (u64) callconv(abi) u64, and15_full_id);
            const f_lsr = try arena.getFn(*const fn (u64) callconv(abi) u64, lsr60_id);
            const f_b8sh5 = try arena.getFn(*const fn (*const u8) callconv(abi) u64, load8_shr5_id);
            const f_rem = try arena.getFn(*const fn (u64) callconv(abi) u64, urem12_id);
            const f_div = try arena.getFn(*const fn (*const u8) callconv(abi) u64, load8_udiv16_id);
            const f_sel = try arena.getFn(*const fn (u64) callconv(abi) u64, select_id);
            const f_nc = try arena.getFn(*const fn (u64) callconv(abi) u64, noncontig_id);
            const f_unb = try arena.getFn(*const fn (u64) callconv(abi) u64, unbounded_id);
            const f_a31 = try arena.getFn(*const fn (u64) callconv(abi) u64, and31_id);
            const f_sh64 = try arena.getFn(*const fn (u64) callconv(abi) u64, lsr64_id);
            const f_cp = try arena.getFn(*const fn (u64) callconv(abi) u64, copy_id);

            for (0..32) |i| {
                const u: u64 = @intCast(i);
                const nib = u & 15;
                try t.expectEqual(if (nib < 15) v0_14[nib] else 999, f_hi(u));
                try t.expectEqual(if (nib >= 1) v0_14[nib - 1] else 998, f_lo(u));
                try t.expectEqual(v0_15[nib], f_full(u));
                try t.expectEqual(if (nib < 15) v0_14[nib] else 996, f_lsr((nib << 60) | 0x1234));
                const r12 = u % 12;
                try t.expectEqual(if (r12 < 11) v0_10[r12] else 994, f_rem(u));
                const sel_k = if ((u & 16) != 0) (u & 15) else (u & 7);
                try t.expectEqual(if (sel_k < 15) v0_14[sel_k] else 992, f_sel(u));
                const nc_k = u & 0x17;
                const want_nc: u64 = if (nc_k <= 7)
                    v_noncontig[nc_k]
                else if (nc_k >= 16 and nc_k <= 19)
                    v_noncontig[nc_k - 8]
                else
                    991;
                try t.expectEqual(want_nc, f_nc(u));
                try t.expectEqual(if (u < 15) v0_14[u] else 888, f_unb(u));
                try t.expectEqual(if ((u & 31) < 8) v0_7[u & 31] else 887, f_a31(u));
                try t.expectEqual(if (u < 15) v0_14[u] else 886, f_sh64(u));
                try t.expectEqual(if (nib < 15) v0_14[nib] else 885, f_cp(u));
            }
            for (0..256) |b_i| {
                const byte: u8 = @intCast(b_i);
                const major = byte >> 5;
                try t.expectEqual(if (major < 7) v0_6[major] else 995, f_b8sh5(&byte));
                const q = byte / 16;
                try t.expectEqual(if (q < 15) v0_14[q] else 993, f_div(&byte));
            }
            try t.expectEqual(@as(u64, 888), f_unb(math.maxInt(u64)));
            try t.expectEqual(@as(u64, 886), f_sh64(math.maxInt(u64)));
        }
    }
    try t.expectEqual(@as(u32, 9), w.exhaustive_seen);
    try t.expectEqual(@as(u32, 4), w.guarded_seen);
    try t.expectEqual(@as(u32, 4), w.spoof_rejected);

    // High-register (`r8`, `r12`) SIB index coverage (REX.X=1, including SIB index field 4 = `r12`)
    // for both exhaustive (`and15_hi`) and guarded `min_val == 0` (`unbounded`) jump tables.
    const HighRegWitness = struct {
        witness: check.Witness = .{ .see = see },
        want_reg: u8,
        seen: u32 = 0,

        fn see(wt: *check.Witness, in: regalloc_check.Input, _: check.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", wt);
            assert(in.jump_tables.len == 1);
            assert(in.jump_tables[0].idx_reg == self.want_reg);
            self.seen += 1;
        }
    };
    for ([_]u8{ 8, 12 }) |hi_reg| {
        var hm: ssa.Module = .{};
        defer hm.deinit(a);
        const h_exh = try hm.addFunction(a, try buildBoundedSwitch(a, "hi_exh", .and15, &k0_14, &v0_14, 999));
        const h_grd = try hm.addFunction(a, try buildBoundedSwitch(a, "hi_grd", .unbounded, &k0_14, &v0_14, 888));
        const prev = regalloc.withheld;
        regalloc.withheld = ~(@as(u32, 1) << @intCast(hi_reg));
        defer regalloc.withheld = prev;
        var hw = HighRegWitness{ .want_reg = hi_reg };
        check.witness = &hw.witness;
        defer check.witness = null;
        var hc = try compileModule(a, &hm, .native);
        defer hc.deinit(a);
        try t.expectEqual(@as(u32, 2), hw.seen);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &hc);
            defer arena.deinit();
            const f_exh = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, h_exh);
            const f_grd = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, h_grd);
            for (0..20) |i| {
                const u: u64 = @intCast(i);
                try t.expectEqual(if ((u & 15) < 15) v0_14[u & 15] else 999, f_exh(u));
                try t.expectEqual(if (u < 15) v0_14[u] else 888, f_grd(u));
            }
        }
    }
}

test "x86 BMI1 blsr/blsi/blsmsk, BMI2 bzhi, and adc/sbb carry chains with JIT and regalloc_check" {
    const t = testing;
    const a = t.allocator;

    // 1. Direct encoding + decoder checks across low and extended GPRs (32-bit and 64-bit).
    var raw: ArrayListUnmanaged(u8) = .empty;
    defer raw.deinit(a);
    try enc.blsrReg64(&raw, a, .r8, .r15);
    try t.expectEqualSlices(u8, "\xc4\xc2\xb8\xf3\xcf", raw.items);
    raw.clearRetainingCapacity();
    try enc.blsmskReg32(&raw, a, .rax, .r8);
    try t.expectEqualSlices(u8, "\xc4\xc2\x78\xf3\xd0", raw.items);
    raw.clearRetainingCapacity();
    try enc.blsiReg64(&raw, a, .r15, .r10);
    try t.expectEqualSlices(u8, "\xc4\xc2\x80\xf3\xda", raw.items);
    raw.clearRetainingCapacity();
    try enc.bzhiReg64(&raw, a, .r8, .r9, .r10);
    try t.expectEqualSlices(u8, "\xc4\x42\xa8\xf5\xc1", raw.items);
    raw.clearRetainingCapacity();
    try enc.bzhiReg32(&raw, a, .r11, .r12, .r13);
    try t.expectEqualSlices(u8, "\xc4\x42\x10\xf5\xdc", raw.items);
    raw.clearRetainingCapacity();
    try enc.adcReg64(&raw, a, .r8, .r9);
    try t.expectEqualSlices(u8, "\x4d\x11\xc8", raw.items);
    raw.clearRetainingCapacity();
    try enc.sbbImm64(&raw, a, .r12, 0);
    try t.expectEqualSlices(u8, "\x49\x83\xdc\x00", raw.items);

    var m: ssa.Module = .{};
    defer m.deinit(a);

    // f0: BMI1 64-bit blsr (`x & (x - 1)`), blsi (`x & -x`), blsmsk (`x ^ (x - 1)`) + 32-bit masked forms.
    const bmi1_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "bmi1_bitops", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const one = try b.constU64(1);
        const zero = try b.constU64(0);
        const m32 = try b.constU64(0xffff_ffff);
        const r64 = try b.bitAnd(x, try b.sub(x, one));
        const i64_v = try b.bitAnd(try b.sub(zero, x), x);
        const s64 = try b.bitXor(x, try b.sub(x, one));
        // 32-bit `u32` wrapped forms: `x & ((x - 1) & 0xffffffff)`, `x & ((0 - x) & 0xffffffff)`, `x32 ^ ((x32 - 1) & 0xffffffff)`.
        const x32 = try b.bitAnd(x, m32);
        const r32 = try b.bitAnd(x, try b.bitAnd(try b.sub(x, one), m32));
        const i32_v = try b.bitAnd(x, try b.bitAnd(try b.sub(zero, x), m32));
        const s32 = try b.bitXor(x32, try b.bitAnd(try b.sub(x32, one), m32));
        const sum = try b.add(
            try b.add(try b.bitXor(r64, i64_v), try b.bitXor(s64, r32)),
            try b.add(i32_v, try b.add(s32, x)),
        );
        try b.ret(sum);
        break :blk try m.addFunction(a, try b.finish());
    };

    // f1: BMI2 `bzhi` 64-bit (`x & ((1 << (n & 63)) - 1)`) and 32-bit (`x & (((1 << (n & 31)) & 0xffffffff) - 1) & 0xffffffff`).
    const bzhi_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "bmi2_bzhi", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const n = try b.param(1);
        const one = try b.constU64(1);
        const n63 = try b.bitAnd(n, try b.constU64(63));
        const z64 = try b.bitAnd(x, try b.sub(try b.shl(one, n63), one));
        const n31 = try b.bitAnd(n, try b.constU64(31));
        const m32 = try b.constU64(0xffff_ffff);
        const z32 = try b.bitAnd(
            try b.bitAnd(try b.sub(try b.bitAnd(try b.shl(one, n31), m32), one), m32),
            x,
        );
        try b.ret(try b.add(try b.bitXor(z64, z32), try b.add(x, n)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // f2: Negative control — unbounded `n` in `x & ((1 << n) - 1)` MUST NOT emit `bzhi` (n == 64 must give 0, not x!).
    const bzhi_neg_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "bzhi_unbounded", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const n = try b.param(1);
        const one = try b.constU64(1);
        try b.ret(try b.bitAnd(x, try b.sub(try b.shl(one, n), one)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // f3: 128-bit add-with-carry (`wide.plus` pattern) and sub-with-borrow (`wide.minus` + 1-op high limb).
    const carry_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "adc_sbb_chains", &.{ .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const a_lo = try b.param(0);
        const a_hi = try b.param(1);
        const b_lo = try b.param(2);
        const b_hi = try b.param(3);
        const add_lo = try b.add(a_lo, b_lo);
        const add_c = try b.cmp(.cmp_ult, add_lo, a_lo);
        const add_hi = try b.add(try b.add(a_hi, b_hi), add_c);
        const sub_bw = try b.cmp(.cmp_ult, a_lo, b_lo);
        const sub_lo = try b.sub(a_lo, b_lo);
        const sub_hi = try b.sub(try b.sub(a_hi, b_hi), sub_bw);
        const add_lo2 = try b.add(add_lo, try b.constU64(1));
        const add_c2 = try b.cmp(.cmp_ult, add_lo2, add_lo);
        const add_hi2 = try b.add(add_hi, add_c2);
        const one = try b.constU64(1);
        const sub_lo3 = try b.sub(sub_lo, one);
        const sub_bw3 = try b.cmp(.cmp_ult, sub_lo, one);
        const sub_hi3 = try b.sub(sub_hi, sub_bw3);
        // Constant-LHS 1-op borrow (`cmp_ult` coalescing home with `sub(const, borrow)`): must stay sound.
        const zero = try b.constU64(0);
        const const_bw = try b.cmp(.cmp_ult, add_lo2, sub_lo3);
        const const_lo = try b.sub(add_lo2, sub_lo3);
        const const_hi = try b.sub(zero, const_bw);
        const const_eq = try b.cmp(.cmp_eq, const_hi, zero);
        try b.ret(try b.bitXor(
            try b.add(add_lo2, try b.shl(add_hi2, try b.constU64(3))),
            try b.add(
                try b.add(sub_lo3, try b.shl(sub_hi3, try b.constU64(5))),
                try b.add(const_lo, const_eq),
            ),
        ));
        break :blk try m.addFunction(a, try b.finish());
    };

    const countVex = struct {
        fn run(bytes: []const u8, op_want: u8) usize {
            var n: usize = 0;
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (bytes[pos] == 0xc4 and (bytes[pos + 1] & 0x1f) == 2 and bytes[pos + 3] == op_want) n += 1;
                pos = s.next;
            }
            return n;
        }

        fn adcSbb(bytes: []const u8) usize {
            var n: usize = 0;
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (s.kind == .op and s.flags_in and s.flags_out) n += 1;
                pos = s.next;
            }
            return n;
        }
    };

    const host = CpuFeatures.native();
    const bmi_cpu: CpuFeatures = .{ .bmi1 = true, .bmi2 = true };
    const saved_withheld = regalloc.withheld;
    defer regalloc.withheld = saved_withheld;

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        for ([_]struct { cpu: CpuFeatures, spill: bool }{
            .{ .cpu = .{}, .spill = false },
            .{ .cpu = bmi_cpu, .spill = false },
            .{ .cpu = bmi_cpu, .spill = true },
        }) |cfg| {
            regalloc.withheld = if (cfg.spill) math.maxInt(u32) else saved_withheld;
            var code = try compileModuleFor(a, &m, mode, cfg.cpu);
            defer code.deinit(a);

            const b1_bytes = code.functionBytes(bmi1_id);
            const bz_bytes = code.functionBytes(bzhi_id);
            const neg_bytes = code.functionBytes(bzhi_neg_id);
            const cy_bytes = code.functionBytes(carry_id);

            try t.expectEqual(@as(usize, if (cfg.cpu.bmi1) 6 else 0), countVex.run(b1_bytes, 0xf3));
            try t.expectEqual(@as(usize, if (cfg.cpu.bmi2) 2 else 0), countVex.run(bz_bytes, 0xf5));
            try t.expectEqual(@as(usize, 0), countVex.run(neg_bytes, 0xf5));
            try t.expectEqual(@as(usize, 4), countVex.adcSbb(cy_bytes));

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                const can_run = (!cfg.cpu.bmi1 or host.bmi1) and (!cfg.cpu.bmi2 or host.bmi2);
                if (can_run) {
                    var arena = try @import("jit.zig").JitArena.load(a, &code);
                    defer arena.deinit();
                    const abi: lang.CallingConvention = if (mode == .native)
                        .{ .x86_64_sysv = .{} }
                    else
                        .{ .x86_64_win = .{} };
                    const runBmi1 = try arena.getFn(*const fn (u64) callconv(abi) u64, bmi1_id);
                    const runBzhi = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, bzhi_id);
                    const runNeg = try arena.getFn(*const fn (u64, u64) callconv(abi) u64, bzhi_neg_id);
                    const runCarry = try arena.getFn(*const fn (u64, u64, u64, u64) callconv(abi) u64, carry_id);

                    for ([_]u64{
                        0,           1,       2,                     0x8000_0000,
                        0xffff_ffff, 1 << 63, 0xdead_beef_cafe_0000, math.maxInt(u64),
                    }) |x| {
                        const r64 = x & (x -% 1);
                        const i64_v = (0 -% x) & x;
                        const s64 = x ^ (x -% 1);
                        const x32: u64 = x & 0xffff_ffff;
                        const r32 = x & ((x -% 1) & 0xffff_ffff);
                        const i32_v = x & ((0 -% x) & 0xffff_ffff);
                        const s32 = x32 ^ ((x32 -% 1) & 0xffff_ffff);
                        const want = ((r64 ^ i64_v) +% (s64 ^ r32)) +% (i32_v +% (s32 +% x));
                        try t.expectEqual(want, runBmi1(x));
                    }
                    for ([_]u64{ 0, 1, 0xdead_beef_cafe_babe, math.maxInt(u64) }) |x| {
                        for ([_]u64{ 0, 1, 7, 31, 32, 63, 64, 65, 255 }) |n| {
                            const z64 = x & ((@as(u64, 1) << @intCast(n & 63)) -% 1);
                            const z32 = x & (((@as(u64, 1) << @intCast(n & 31)) & 0xffff_ffff) -% 1) & 0xffff_ffff;
                            try t.expectEqual((z64 ^ z32) +% (x +% n), runBzhi(x, n));
                            const want_neg = x & ((@as(u64, 1) << @intCast(n & 63)) -% 1);
                            try t.expectEqual(want_neg, runNeg(x, n));
                        }
                    }
                    const edge = [_]u64{ 0, 1, 0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, math.maxInt(u64) };
                    for (edge) |alo| {
                        for (edge) |blo| {
                            const ahi: u64 = 0x1234_5678_9abc_def0;
                            const bhi: u64 = 0xfedc_ba98_7654_3210;
                            const add_lo = alo +% blo;
                            const add_hi = ahi +% bhi +% @intFromBool(add_lo < alo);
                            const sub_lo = alo -% blo;
                            const sub_hi = ahi -% bhi -% @intFromBool(alo < blo);
                            const add_lo2 = add_lo +% 1;
                            const add_hi2 = add_hi +% @intFromBool(add_lo2 < add_lo);
                            const sub_lo3 = sub_lo -% 1;
                            const sub_hi3 = sub_hi -% @intFromBool(sub_lo < 1);
                            const const_bw: u64 = @intFromBool(add_lo2 < sub_lo3);
                            const const_lo = add_lo2 -% sub_lo3;
                            const const_eq: u64 = @intFromBool((0 -% const_bw) == 0);
                            const want = (add_lo2 +% (add_hi2 << 3)) ^
                                ((sub_lo3 +% (sub_hi3 << 5)) +% (const_lo +% const_eq));
                            try t.expectEqual(want, runCarry(alo, ahi, blo, bhi));
                        }
                    }
                }
            }
        }
    }
    regalloc.withheld = saved_withheld;

    // 3. Adversarial regalloc_check test: swapping operands of decoded `bzhi` must fail with `.operands_swapped`.
    const SwapBzhi = struct {
        witness: check.Witness = .{ .see = see },
        checked: u32 = 0,

        fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const aa = arena.allocator();
            const patched = aa.dupe(u8, isa.code) catch unreachable;
            var found = false;
            var pos: u32 = 0;
            while (pos < patched.len) {
                const s = isa.decode(pos).?;
                if (patched[pos] == 0xc4 and (patched[pos + 1] & 0x1f) == 2 and patched[pos + 3] == 0xf5) {
                    const rm_reg: u4 = @intCast((patched[pos + 4] & 7) | ((~patched[pos + 1] >> 5 & 1) << 3));
                    const vvvv_reg: u4 = @intCast((~patched[pos + 2] >> 3) & 0xf);
                    patched[pos + 1] = (patched[pos + 1] & ~@as(u8, 0x20)) | (@as(u8, ~(vvvv_reg >> 3) & 1) << 5);
                    patched[pos + 2] = (patched[pos + 2] & ~@as(u8, 0x78)) | ((~@as(u8, rm_reg) & 0xf) << 3);
                    patched[pos + 4] = (patched[pos + 4] & 0xf8) | (vvvv_reg & 7);
                    found = true;
                    break;
                }
                pos = s.next;
            }
            assert(found);
            var fault: regalloc_check.Fault = .{};
            const res = regalloc_check.For(check.Decoder).run(aa, in, .{ .code = patched }, &fault);
            assert(std.meta.isError(res));
            assert(fault.kind == .operands_swapped);
            self.checked += 1;
        }
    };
    var adv: SwapBzhi = .{};
    check.witness = &adv.witness;
    defer check.witness = null;
    var adv_m: ssa.Module = .{};
    defer adv_m.deinit(a);
    var ab = try ssa.SsaBuilder.init(a, "adv_bzhi", &.{ .u64, .u64 }, .u64);
    defer ab.deinit();
    ab.switchToBlock(try ab.createBlock());
    const ax = try ab.param(0);
    const an = try ab.bitAnd(try ab.param(1), try ab.constU64(63));
    const aone = try ab.constU64(1);
    try ab.ret(try ab.bitAnd(ax, try ab.sub(try ab.shl(aone, an), aone)));
    _ = try adv_m.addFunction(a, try ab.finish());
    var adv_code = try compileModuleFor(a, &adv_m, .native, .{ .bmi2 = true });
    defer adv_code.deinit(a);
    try t.expectEqual(@as(u32, 1), adv.checked);
}

test "x86 hardware-flag overflow codegen (signed i64/i32, unsigned u64/u32, u64/i64 mul) on SysV and Win64" {
    const t = testing;
    const a = t.allocator;
    const sentinel: u64 = 0xdead_beef_cafe_babe;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 0: i64 checked add + branch -> `add` + `jo`
    const f_i64_add = blk: {
        var b = try ssa.SsaBuilder.init(a, "i64_add", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const ovf = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const sign = try b.constU64(@as(u64, 1) << 63);
        const v = try b.add(x, y);
        const both = try b.bitAnd(try b.bitXor(x, v), try b.bitXor(y, v));
        try b.branch(try b.cmp(.cmp_ule, sign, both), ovf, ok);
        b.switchToBlock(ovf);
        try b.ret(try b.constU64(sentinel));
        b.switchToBlock(ok);
        try b.ret(v);
        break :blk try m.addFunction(a, try b.finish());
    };
    // 1: i64 checked sub + branch -> `sub` + `jo`
    const f_i64_sub = blk: {
        var b = try ssa.SsaBuilder.init(a, "i64_sub", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const ovf = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const sign = try b.constU64(@as(u64, 1) << 63);
        const v = try b.sub(x, y);
        const both = try b.bitAnd(try b.bitXor(x, v), try b.bitXor(y, x));
        try b.branch(try b.cmp(.cmp_ule, sign, both), ovf, ok);
        b.switchToBlock(ovf);
        try b.ret(try b.constU64(sentinel));
        b.switchToBlock(ok);
        try b.ret(v);
        break :blk try m.addFunction(a, try b.finish());
    };
    // 2: i32 checked add + branch -> 32-bit `add` + `jo`
    const f_i32_add = blk: {
        var b = try ssa.SsaBuilder.init(a, "i32_add", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const ovf = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        const mask32 = try b.constU64(0xffff_ffff);
        const sign32 = try b.constU64(0x8000_0000);
        const x = try b.bitAnd(try b.param(0), mask32);
        const y = try b.bitAnd(try b.param(1), mask32);
        const v = try b.bitAnd(try b.add(x, y), mask32);
        const both = try b.bitAnd(try b.bitXor(x, v), try b.bitXor(y, v));
        try b.branch(try b.cmp(.cmp_ule, sign32, both), ovf, ok);
        b.switchToBlock(ovf);
        try b.ret(try b.constU64(sentinel));
        b.switchToBlock(ok);
        try b.ret(v);
        break :blk try m.addFunction(a, try b.finish());
    };
    // 3: u64 checked sub + branch -> `sub` + `jb` (no redundant `cmp`)
    const f_u64_sub = blk: {
        var b = try ssa.SsaBuilder.init(a, "u64_sub", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const ovf = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const v = try b.sub(x, y);
        try b.branch(try b.cmp(.cmp_ult, x, y), ovf, ok);
        b.switchToBlock(ovf);
        try b.ret(try b.constU64(sentinel));
        b.switchToBlock(ok);
        try b.ret(v);
        break :blk try m.addFunction(a, try b.finish());
    };
    // 4: u64 checked mul (`mul` + `umulh != 0` + branch) -> single `mul` + `jo`
    const f_u64_mul = blk: {
        var b = try ssa.SsaBuilder.init(a, "u64_mul", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const ovf = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const zero = try b.constU64(0);
        const v = try b.mul(x, y);
        const hi = try b.umulh(x, y);
        try b.branch(try b.cmp(.cmp_ne, hi, zero), ovf, ok);
        b.switchToBlock(ovf);
        try b.ret(try b.constU64(sentinel));
        b.switchToBlock(ok);
        try b.ret(v);
        break :blk try m.addFunction(a, try b.finish());
    };
    // 5: i64 checked mul (`mul` + `smulh != (v >> 63)` + branch) -> single `imul` + `jo`
    const f_i64_mul = blk: {
        var b = try ssa.SsaBuilder.init(a, "i64_mul", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const ovf = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const sh63 = try b.constU64(63);
        const v = try b.mul(x, y);
        const hi = try b.smulh(x, y);
        const sign = try b.asr(v, sh63);
        try b.branch(try b.cmp(.cmp_ne, hi, sign), ovf, ok);
        b.switchToBlock(ovf);
        try b.ret(try b.constU64(sentinel));
        b.switchToBlock(ok);
        try b.ret(v);
        break :blk try m.addFunction(a, try b.finish());
    };
    // 6: Materialized signed overflow boolean (`signed_value` -> `seto`) + flag-fused `select` (`cmovo`)
    const f_sel_ovf = blk: {
        var b = try ssa.SsaBuilder.init(a, "sel_ovf", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const sign = try b.constU64(@as(u64, 1) << 63);
        const sent = try b.constU64(sentinel);
        const v = try b.add(x, y);
        const both = try b.bitAnd(try b.bitXor(x, v), try b.bitXor(y, v));
        const flag = try b.cmp(.cmp_ule, sign, both);
        try b.ret(try b.select(.u64, flag, sent, v));
        break :blk try m.addFunction(a, try b.finish());
    };
    const f_mat_ovf = blk: {
        var b = try ssa.SsaBuilder.init(a, "mat_ovf", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const sign = try b.constU64(@as(u64, 1) << 63);
        const v = try b.add(x, y);
        const both = try b.bitAnd(try b.bitXor(x, v), try b.bitXor(y, v));
        const flag = try b.cmp(.cmp_ule, sign, both);
        try b.ret(try b.add(try b.shl(v, try b.constU64(1)), flag));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);

        // Verify zero `cmp` (`39`/`3b`/`81 /7`/`83 /7`) in `i64_add`, `i64_sub`, `i32_add`, `u64_sub`, `u64_mul`,
        // `i64_mul`, and single multiply in `u64_mul` (`f7 /4`) and `i64_mul` (`0f af`).
        for ([_]u32{ f_i64_add, f_i64_sub, f_i32_add, f_u64_sub, f_u64_mul, f_i64_mul }) |fid| {
            const bytes = code.functionBytes(fid);
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var cmps: usize = 0;
            var muls: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                const op_pos = skipRex(bytes, pos);
                if (s.kind == .op and s.flags_out and s.rd == regalloc_check.NO) cmps += 1;
                if (bytes[op_pos] == 0xf7 and op_pos + 1 < s.next and ((bytes[op_pos + 1] >> 3) & 7) == 4) muls += 1;
                if (bytes[op_pos] == 0x0f and op_pos + 1 < s.next and bytes[op_pos + 1] == 0xaf) muls += 1;
                pos = s.next;
            }
            try t.expectEqual(@as(usize, 0), cmps);
            if (fid == f_u64_mul or fid == f_i64_mul) try t.expectEqual(@as(usize, 1), muls);
        }

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const Fn2 = *const fn (u64, u64) callconv(abi) u64;
            const run_i64_add = try arena.getFn(Fn2, f_i64_add);
            const run_i64_sub = try arena.getFn(Fn2, f_i64_sub);
            const run_i32_add = try arena.getFn(Fn2, f_i32_add);
            const run_u64_sub = try arena.getFn(Fn2, f_u64_sub);
            const run_u64_mul = try arena.getFn(Fn2, f_u64_mul);
            const run_i64_mul = try arena.getFn(Fn2, f_i64_mul);
            const run_sel_ovf = try arena.getFn(Fn2, f_sel_ovf);
            const run_mat_ovf = try arena.getFn(Fn2, f_mat_ovf);

            const i64_max: u64 = @bitCast(@as(i64, math.maxInt(i64)));
            const i64_min: u64 = @bitCast(@as(i64, math.minInt(i64)));
            const neg1: u64 = @bitCast(@as(i64, -1));

            try t.expectEqual(@as(u64, 42), run_i64_add(40, 2));
            try t.expectEqual(sentinel, run_i64_add(i64_max, 1));
            try t.expectEqual(sentinel, run_i64_add(i64_min, neg1));
            try t.expectEqual(i64_min +% 1, run_i64_add(i64_min, 1));

            try t.expectEqual(@as(u64, 38), run_i64_sub(40, 2));
            try t.expectEqual(sentinel, run_i64_sub(i64_min, 1));
            try t.expectEqual(sentinel, run_i64_sub(i64_max, neg1));
            try t.expectEqual(i64_max - 1, run_i64_sub(i64_max, 1));

            try t.expectEqual(@as(u64, 0x7fff_ffff), run_i32_add(0x7fff_fffe, 1));
            try t.expectEqual(sentinel, run_i32_add(0x7fff_ffff, 1));
            try t.expectEqual(sentinel, run_i32_add(0x8000_0000, 0xffff_ffff));
            try t.expectEqual(@as(u64, 0), run_i32_add(0xffff_ffff, 1));

            try t.expectEqual(@as(u64, 5), run_u64_sub(12, 7));
            try t.expectEqual(@as(u64, 0), run_u64_sub(7, 7));
            try t.expectEqual(sentinel, run_u64_sub(6, 7));
            try t.expectEqual(sentinel, run_u64_sub(0, 1));

            try t.expectEqual(@as(u64, 42), run_u64_mul(6, 7));
            try t.expectEqual(@as(u64, 0), run_u64_mul(math.maxInt(u64), 0));
            try t.expectEqual(math.maxInt(u64), run_u64_mul(math.maxInt(u64), 1));
            try t.expectEqual(sentinel, run_u64_mul(math.maxInt(u64), 2));
            try t.expectEqual(sentinel, run_u64_mul(@as(u64, 1) << 32, @as(u64, 1) << 32));

            try t.expectEqual(@as(u64, @bitCast(@as(i64, -42))), run_i64_mul(6, @bitCast(@as(i64, -7))));
            try t.expectEqual(sentinel, run_i64_mul(i64_max, 2));
            try t.expectEqual(sentinel, run_i64_mul(i64_min, neg1));
            try t.expectEqual(i64_min, run_i64_mul(i64_min, 1));

            try t.expectEqual(@as(u64, 42), run_sel_ovf(40, 2));
            try t.expectEqual(sentinel, run_sel_ovf(i64_max, 1));
            try t.expectEqual(@as(u64, 84), run_mat_ovf(40, 2));
            try t.expectEqual((i64_min << 1) | 1, run_mat_ovf(i64_max, 1));
        }
    }

    // Negative regalloc_check test: mutating `jno`/`jo` after `mul`/`imul` into `je` (reads undefined ZF) must fail.
    const MutateMulJcc = struct {
        witness: check.Witness = .{ .see = see },
        checked: u32 = 0,

        fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const aa = arena.allocator();
            const patched = aa.dupe(u8, isa.code) catch unreachable;
            var found = false;
            var pos: u32 = 0;
            while (pos < patched.len) {
                const s = isa.decode(pos).?;
                if (s.kind == .cond and s.flags_in and !s.flags_need_all) {
                    if (patched[pos] == 0x0f and (patched[pos + 1] & 0xf0) == 0x80) {
                        patched[pos + 1] = 0x84; // jz rel32 (reads undefined ZF after mul/imul)
                        found = true;
                        break;
                    }
                    if ((patched[pos] & 0xf0) == 0x70) {
                        patched[pos] = 0x74; // jz rel8
                        found = true;
                        break;
                    }
                }
                pos = s.next;
            }
            assert(found);
            var fault: regalloc_check.Fault = .{};
            const res = regalloc_check.For(check.Decoder).run(aa, in, .{ .code = patched }, &fault);
            assert(std.meta.isError(res));
            assert(fault.kind == .wrong_value);
            self.checked += 1;
        }
    };
    var neg_m: ssa.Module = .{};
    defer neg_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "neg_mul_zf", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const ovf = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const zero = try b.constU64(0);
        const v = try b.mul(x, y);
        const hi = try b.umulh(x, y);
        try b.branch(try b.cmp(.cmp_ne, hi, zero), ovf, ok);
        b.switchToBlock(ovf);
        try b.ret(try b.constU64(sentinel));
        b.switchToBlock(ok);
        try b.ret(v);
        _ = try neg_m.addFunction(a, try b.finish());
    }
    {
        var neg: MutateMulJcc = .{};
        check.witness = &neg.witness;
        defer check.witness = null;
        var neg_code = try compileModule(a, &neg_m, .native);
        defer neg_code.deinit(a);
        try t.expectEqual(@as(u32, 1), neg.checked);
    }

    // A 32-bit signed overflow group whose XOR reads a separately masked copy of an operand
    // must not match `group32` (a single `sub` cannot read all three non-constant operands).
    var twin_m: ssa.Module = .{};
    defer twin_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "masked_twin_sub32", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const ovf = try b.createBlock();
        const ok = try b.createBlock();
        b.switchToBlock(entry);
        const raw_a = try b.param(0);
        const raw_b = try b.param(1);
        const m32 = try b.constU64(0xffff_ffff);
        const s32 = try b.constU64(0x8000_0000);
        const a32 = try b.bitAnd(raw_a, m32);
        const b32 = try b.bitAnd(raw_b, m32);
        const diff = try b.sub(a32, raw_b);
        const val = try b.bitAnd(diff, m32);
        const x1 = try b.bitXor(a32, val);
        const x2 = try b.bitXor(a32, b32);
        const both = try b.bitAnd(x1, x2);
        const cond = try b.cmp(.cmp_ule, s32, both);
        try b.branch(cond, ovf, ok);
        b.switchToBlock(ovf);
        try b.ret(try b.constU64(sentinel));
        b.switchToBlock(ok);
        try b.ret(val);
        const f = try b.finish();
        try t.expect(ssa.overflow.group32(&f, diff, cond) == null);
        _ = try twin_m.addFunction(a, f);
    }
    var twin_code = try compileModule(a, &twin_m, .native);
    defer twin_code.deinit(a);
}

test "x86 whole-program XMM IPRA keeps live f64/f32 values in registers across pure-integer and partial-XMM calls" {
    const t = testing;
    const a = t.allocator;
    const countXmmSpillsAndBounces = struct {
        fn isXmm(r: u8) bool {
            return r >= regalloc_check.FP and r < regalloc_check.FP + 32;
        }

        fn count(code: []const u8) struct { spills: usize, bounces: usize } {
            const dec = check.Decoder{ .code = code };
            var spills: usize = 0;
            var bounces: usize = 0;
            var pos: u32 = 0;
            while (pos < code.len) {
                const s = dec.decode(pos).?;
                if (s.kind == .load and isXmm(s.rd) and s.base == regalloc_check.SP) spills += 1;
                if (s.kind == .store and isXmm(s.a) and s.base == regalloc_check.SP) spills += 1;
                if (s.kind == .move and (isXmm(s.rd) != isXmm(s.a))) bounces += 1;
                pos = s.next;
            }
            return .{ .spills = spills, .bounces = bounces };
        }
    }.count;

    // 1. Hot FP loop with 6 live f64 values calling a pure-integer internal callee (transitively via `mid -> leaf`).
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const leaf_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "int_leaf", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        try b.ret(try b.bitXor(try b.mul(x, try b.constU64(0x9e3779b9)), try b.lsr(x, try b.constU64(3))));
        break :blk try m.addFunction(a, try b.finish());
    };
    const mid_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "int_mid", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const h = try b.call(leaf_id, .u64, &.{x});
        try b.ret(try b.add(h, try b.constU64(1)));
        break :blk try m.addFunction(a, try b.finish());
    };
    const loop_f64_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "fp_loop6", &.{ .u64, .f64, .f64, .f64, .f64, .f64, .f64 }, .f64);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const n = try b.param(0);
        try b.declareVar(0, .u64);
        try b.writeVar(0, entry, try b.constU64(0));
        for (0..6) |k| {
            try b.declareVar(@intCast(k + 1), .f64);
            try b.writeVar(@intCast(k + 1), entry, try b.param(@intCast(k + 1)));
        }
        try b.jump(loop);
        b.switchToBlock(loop);
        const iv = try b.readVar(0, loop);
        const s0 = try b.readVar(1, loop);
        const s1 = try b.readVar(2, loop);
        const s2 = try b.readVar(3, loop);
        const s3 = try b.readVar(4, loop);
        const s4 = try b.readVar(5, loop);
        const s5 = try b.readVar(6, loop);
        const h = try b.call(mid_id, .u64, &.{iv});
        const step = try b.convertFloat(try b.bitAnd(h, try b.constU64(15)), .f64, false);
        const n0 = try b.fadd(s0, step);
        const n1 = try b.fadd(s1, n0);
        const n2 = try b.fadd(s2, n1);
        const n3 = try b.fadd(s3, n2);
        const n4 = try b.fadd(s4, n3);
        const n5 = try b.fadd(s5, n4);
        const next_iv = try b.add(iv, try b.constU64(1));
        try b.writeVar(0, loop, next_iv);
        try b.writeVar(1, loop, n0);
        try b.writeVar(2, loop, n1);
        try b.writeVar(3, loop, n2);
        try b.writeVar(4, loop, n3);
        try b.writeVar(5, loop, n4);
        try b.writeVar(6, loop, n5);
        try b.branch(try b.cmp(.cmp_ult, next_iv, n), loop, done);
        try b.sealBlock(loop);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try b.ret(try b.fadd(try b.fadd(try b.fadd(n0, n1), try b.fadd(n2, n3)), try b.fadd(n4, n5)));
        break :blk try m.addFunction(a, try b.finish());
    };
    // 1b. Hot f32 loop with 6 live f32 accumulators calling pure-integer `leaf_id`.
    const loop_f32_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "fp32_loop6", &.{ .u64, .f32, .f32, .f32, .f32, .f32, .f32 }, .f32);
        defer b.deinit();
        const entry = try b.createBlock();
        const loop = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const n = try b.param(0);
        try b.declareVar(0, .u64);
        try b.writeVar(0, entry, try b.constU64(0));
        for (0..6) |k| {
            try b.declareVar(@intCast(k + 1), .f32);
            try b.writeVar(@intCast(k + 1), entry, try b.param(@intCast(k + 1)));
        }
        try b.jump(loop);
        b.switchToBlock(loop);
        const iv = try b.readVar(0, loop);
        const s0 = try b.readVar(1, loop);
        const s1 = try b.readVar(2, loop);
        const s2 = try b.readVar(3, loop);
        const s3 = try b.readVar(4, loop);
        const s4 = try b.readVar(5, loop);
        const s5 = try b.readVar(6, loop);
        const h = try b.call(leaf_id, .u64, &.{iv});
        const step = try b.convertFloat(try b.bitAnd(h, try b.constU64(7)), .f32, false);
        const n0 = try b.fadd(s0, step);
        const n1 = try b.fadd(s1, n0);
        const n2 = try b.fadd(s2, n1);
        const n3 = try b.fadd(s3, n2);
        const n4 = try b.fadd(s4, n3);
        const n5 = try b.fadd(s5, n4);
        const next_iv = try b.add(iv, try b.constU64(1));
        try b.writeVar(0, loop, next_iv);
        try b.writeVar(1, loop, n0);
        try b.writeVar(2, loop, n1);
        try b.writeVar(3, loop, n2);
        try b.writeVar(4, loop, n3);
        try b.writeVar(5, loop, n4);
        try b.writeVar(6, loop, n5);
        try b.branch(try b.cmp(.cmp_ult, next_iv, n), loop, done);
        try b.sealBlock(loop);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try b.ret(try b.fadd(try b.fadd(try b.fadd(n0, n1), try b.fadd(n2, n3)), try b.fadd(n4, n5)));
        break :blk try m.addFunction(a, try b.finish());
    };
    // 2. Partial XMM clobber: callee touches a few XMM regs (`xmm2`/`xmm3`), caller still keeps 6 live f64s with 0
    //    spills!
    const partial_fp_callee = blk: {
        var b = try ssa.SsaBuilder.init(a, "partial_fp", &.{ .f64, .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const z = try b.param(2);
        const p = try b.fmul(x, y);
        const q = try b.fadd(y, z);
        try b.ret(try b.fsub(p, q));
        break :blk try m.addFunction(a, try b.finish());
    };
    const partial_caller_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "partial_caller", &.{ .f64, .f64, .f64, .f64, .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const p2 = try b.param(2);
        const p3 = try b.param(3);
        const p4 = try b.param(4);
        const p5 = try b.param(5);
        const r = try b.call(partial_fp_callee, .f64, &.{ p0, p1, p2 });
        try b.ret(try b.fadd(try b.fadd(try b.fadd(r, p0), try b.fadd(p1, p2)), try b.fadd(try b.fadd(p3, p4), p5)));
        break :blk try m.addFunction(a, try b.finish());
    };
    // 3. Pure-integer-body callee taking 4 f64 args (ignoring them): `fpArgMask` must protect xmm2/xmm3!
    const ignore_fp_args_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "ignore_fp_args", &.{ .f64, .f64, .f64, .f64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.constU64(7));
        break :blk try m.addFunction(a, try b.finish());
    };
    const arg_clobber_caller_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "arg_clobber_caller", &.{ .f64, .f64, .f64, .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x0 = try b.param(0);
        const x1 = try b.param(1);
        const x2 = try b.param(2);
        const x3 = try b.param(3);
        const x4 = try b.param(4);
        const k = try b.call(ignore_fp_args_id, .u64, &.{ x0, x1, x2, x3 });
        const fk = try b.convertFloat(k, .f64, false);
        try b.ret(try b.fadd(try b.fadd(try b.fadd(x0, x1), try b.fadd(x2, x3)), try b.fadd(x4, fk)));
        break :blk try m.addFunction(a, try b.finish());
    };
    // 4. Negative control: indirect call must use full ABI FP clobbers!
    const indirect_caller_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "indirect_fp_caller", &.{ .ptr, .u64, .f64, .f64, .f64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const fp_fn = try b.param(0);
        const n = try b.param(1);
        const x0 = try b.param(2);
        const x1 = try b.param(3);
        const x2 = try b.param(4);
        const x3 = try b.param(5);
        const r = try b.callIndirect(fp_fn, .u64, &.{n});
        const fr = try b.convertFloat(r, .f64, false);
        try b.ret(try b.fadd(try b.fadd(try b.fadd(x0, x1), try b.fadd(x2, x3)), fr));
        break :blk try m.addFunction(a, try b.finish());
    };

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var ipra = try compileModule(a, &m, mode);
        defer ipra.deinit(a);
        var full = try compileFullAbi(a, &m, mode);
        defer full.deinit(a);

        const ipra_loop = countXmmSpillsAndBounces(ipra.functionBytes(loop_f64_id));
        const full_loop = countXmmSpillsAndBounces(full.functionBytes(loop_f64_id));
        const ipra_f32 = countXmmSpillsAndBounces(ipra.functionBytes(loop_f32_id));
        const full_f32 = countXmmSpillsAndBounces(full.functionBytes(loop_f32_id));
        // On SysV, XMM IPRA keeps all 6 live f64/f32 accumulators in xmm2..xmm15 with 0 XMM spills and 0 GPR bounces;
        // full-ABI must spill or bounce them across the call!
        if (mode == .native) {
            try t.expectEqual(@as(usize, 0), ipra_loop.spills);
            try t.expectEqual(@as(usize, 0), ipra_loop.bounces);
            try t.expect(full_loop.spills + full_loop.bounces > 0);
            try t.expectEqual(@as(usize, 0), ipra_f32.spills);
            try t.expectEqual(@as(usize, 0), ipra_f32.bounces);
            try t.expect(full_f32.spills + full_f32.bounces > 0);
            const partial_stats = countXmmSpillsAndBounces(ipra.functionBytes(partial_caller_id));
            try t.expectEqual(@as(usize, 0), partial_stats.spills);
            try t.expectEqual(@as(usize, 0), partial_stats.bounces);
            // Indirect call still conservatively saves/bounces live f64 values.
            const ind_stats = countXmmSpillsAndBounces(ipra.functionBytes(indirect_caller_id));
            try t.expect(ind_stats.spills + ind_stats.bounces > 0);
        }

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &ipra);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const LoopFn = *const fn (u64, f64, f64, f64, f64, f64, f64) callconv(abi) f64;
            const run_loop = try arena.getFn(LoopFn, loop_f64_id);
            var e0: f64 = 1.25;
            var e1: f64 = -2.5;
            var e2: f64 = 3.75;
            var e3: f64 = 0.5;
            var e4: f64 = -4.0;
            var e5: f64 = 6.125;
            for (0..10) |iv| {
                const h = (((iv *% 0x9e3779b9) ^ (iv >> 3)) +% 1) & 15;
                e0 += @floatFromInt(h);
                e1 += e0;
                e2 += e1;
                e3 += e2;
                e4 += e3;
                e5 += e4;
            }
            const want_loop = ((e0 + e1) + (e2 + e3)) + (e4 + e5);
            try t.expectEqual(want_loop, run_loop(10, 1.25, -2.5, 3.75, 0.5, -4.0, 6.125));

            const Loop32Fn = *const fn (u64, f32, f32, f32, f32, f32, f32) callconv(abi) f32;
            const run_loop32 = try arena.getFn(Loop32Fn, loop_f32_id);
            var f0: f32 = 1.0;
            var f1: f32 = 2.0;
            var f2: f32 = 3.0;
            var f3: f32 = 4.0;
            var f4: f32 = 5.0;
            var f5: f32 = 6.0;
            for (0..8) |iv| {
                const h = ((iv *% 0x9e3779b9) ^ (iv >> 3)) & 7;
                f0 += @floatFromInt(h);
                f1 += f0;
                f2 += f1;
                f3 += f2;
                f4 += f3;
                f5 += f4;
            }
            const want_f32 = ((f0 + f1) + (f2 + f3)) + (f4 + f5);
            try t.expectEqual(want_f32, run_loop32(8, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0));

            const PartialFn = *const fn (f64, f64, f64, f64, f64, f64) callconv(abi) f64;
            const run_partial = try arena.getFn(PartialFn, partial_caller_id);
            const r_want = (2.0 * 3.0) - (3.0 + 5.0);
            try t.expectEqual(
                ((r_want + 2.0) + (3.0 + 5.0)) + ((7.0 + 11.0) + 13.0),
                run_partial(2.0, 3.0, 5.0, 7.0, 11.0, 13.0),
            );

            const ArgFn = *const fn (f64, f64, f64, f64, f64) callconv(abi) f64;
            const run_arg = try arena.getFn(ArgFn, arg_clobber_caller_id);
            try t.expectEqual(
                ((1.5 + 2.5) + (3.5 + 4.5)) + (5.5 + 7.0),
                run_arg(1.5, 2.5, 3.5, 4.5, 5.5),
            );

            const IndFn = *const fn (*const anyopaque, u64, f64, f64, f64, f64) callconv(abi) f64;
            const run_ind = try arena.getFn(IndFn, indirect_caller_id);
            const leaf_ptr = try arena.getFn(*const anyopaque, leaf_id);
            const leaf_val = (@as(u64, 5) *% 0x9e3779b9) ^ (@as(u64, 5) >> 3);
            try t.expectEqual(
                ((1.0 + 2.0) + (3.0 + 4.0)) + @as(f64, @floatFromInt(leaf_val)),
                run_ind(leaf_ptr, 5, 1.0, 2.0, 3.0, 4.0),
            );
        }
    }

    // 5. Witness negative control: if `regalloc_check` sees a callee `fp_masks` claiming a live XMM register
    // was clobbered without a caller save, `regalloc_check` MUST reject the function!
    const W = struct {
        witness: check.Witness = .{ .see = see },
        checked: bool = false,
        rejected: bool = false,

        fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            if (!mem.eql(u8, in.f.name, "fp_loop6")) return;
            self.checked = true;
            var tmp_arena = heap.ArenaAllocator.init(testing.allocator);
            defer tmp_arena.deinit();
            const tmp = tmp_arena.allocator();
            const bad_fp = tmp.dupe(u16, in.fp_masks.?) catch unreachable;
            bad_fp[1] = 0xffff; // Lie that `int_mid` clobbers all XMM registers.
            var bad_in = in;
            bad_in.fp_masks = bad_fp;
            var fault: regalloc_check.Fault = .{};
            regalloc_check.For(check.Decoder).run(tmp, bad_in, isa, &fault) catch {
                self.rejected = true;
            };
        }
    };
    var w: W = .{};
    check.witness = &w.witness;
    defer check.witness = null;
    var checked_mod = try compileModule(a, &m, .native);
    defer checked_mod.deinit(a);
    try t.expect(w.checked and w.rejected);

    // 6. Negative controls: unwinding call (landing pad) and cross-ABI Win64 -> SysV call must use full ABI FP
    //    clobbers!
    {
        var um: ssa.Module = .{ .personality = 0 };
        defer um.deinit(a);
        const u_leaf = blk: {
            var b = try ssa.SsaBuilder.init(a, "u_leaf", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.ret(try b.add(try b.param(0), try b.constU64(1)));
            break :blk try um.addFunction(a, try b.finish());
        };
        const u_caller = blk: {
            var b = try ssa.SsaBuilder.init(a, "u_caller", &.{ .u64, .f64, .f64, .f64, .f64 }, .f64);
            defer b.deinit();
            const entry = try b.createBlock();
            const normal = try b.createBlock();
            const pad = try b.createBlock();
            b.switchToBlock(entry);
            const n = try b.param(0);
            const x0 = try b.param(1);
            const x1 = try b.param(2);
            const x2 = try b.param(3);
            const x3 = try b.param(4);
            const r = try b.call(u_leaf, .u64, &.{n});
            try b.unwind(normal, pad);
            b.switchToBlock(normal);
            const fr = try b.convertFloat(r, .f64, false);
            try b.ret(try b.fadd(try b.fadd(try b.fadd(x0, x1), try b.fadd(x2, x3)), fr));
            b.switchToBlock(pad);
            _ = try b.caught(.cleanup);
            try b.ret(try b.fadd(x0, x1));
            break :blk try um.addFunction(a, try b.finish());
        };
        var u_out = try compileModule(a, &um, .native);
        defer u_out.deinit(a);
        const u_stats = countXmmSpillsAndBounces(u_out.functionBytes(u_caller));
        try t.expect(u_stats.spills + u_stats.bounces > 0);
    }
    {
        var xm: ssa.Module = .{};
        defer xm.deinit(a);
        const sysv_leaf = blk: {
            var b = try ssa.SsaBuilder.init(a, "sysv_leaf", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.ret(try b.add(try b.param(0), try b.constU64(3)));
            var f = try b.finish();
            f.convention = .sysv;
            break :blk try xm.addFunction(a, f);
        };
        const win_caller = blk: {
            var b = try ssa.SsaBuilder.init(a, "win_caller", &.{ .u64, .f64, .f64, .f64 }, .f64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const n = try b.param(0);
            const x0 = try b.param(1);
            const x1 = try b.param(2);
            const x2 = try b.param(3);
            const sig = ssa.Signature{ .params = &.{.u64}, .result = .u64, .convention = .sysv };
            const r = try b.invoke(.{ .direct = sysv_leaf }, sig, &.{n});
            const fr = try b.convertFloat(r, .f64, false);
            try b.ret(try b.fadd(try b.fadd(x0, x1), try b.fadd(x2, fr)));
            break :blk try xm.addFunction(a, try b.finish());
        };
        var x_out = try compileModule(a, &xm, .native_windows);
        defer x_out.deinit(a);
        try t.expect(x_out.functionBytes(win_caller).len > 0);
        // Win64 caller invoking a SysV callee must conservatively save xmm6..xmm15 (`vector_saves != 0`).
        const x_stats = countXmmSpillsAndBounces(x_out.functionBytes(win_caller));
        try t.expect(x_stats.spills > 0);
    }
}

test "x86 shrink-wrapping handles load/store fast paths (Option::context, varint) with eh_frame and negative controls" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const cold_err_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "cold_err", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.load64(try b.param(0), 8), try b.param(1)));
        break :blk try m.addFunction(a, try b.finish());
    };
    // 1. Option::context-style: check tag via `load8`, fast path loads payload via `load64` + writes `sret` via
    // `store64` and returns 0; cold `None` path allocates a frame and calls `cold_err`.
    const option_ctx_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "option_ctx", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const opt_ptr = try b.param(0);
        const out_ptr = try b.param(1);
        const ctx_id = try b.param(2);
        const scratch = try b.stackAlloc(64, 8);
        const tag = try b.load8(opt_ptr, 0);
        try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(1)), fast, slow);
        b.switchToBlock(fast);
        const payload = try b.load64(opt_ptr, 8);
        try b.store64(out_ptr, try b.constU64(0), 0);
        try b.store64(out_ptr, payload, 8);
        try b.ret(payload);
        b.switchToBlock(slow);
        try b.store64(scratch, ctx_id, 0);
        const err_code = try b.call(cold_err_id, .u64, &.{ opt_ptr, ctx_id });
        const saved_ctx = try b.load64(scratch, 0);
        try b.store64(out_ptr, try b.constU64(1), 0);
        try b.store64(out_ptr, try b.add(err_code, saved_ctx), 8);
        try b.ret(err_code);
        break :blk try m.addFunction(a, try b.finish());
    };
    // 2. 1-byte varint fast-path parser: `b = *ptr; if b < 128 { *out_len = 1; return b; } else { slow }`
    const varint_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "decode_varint", &.{ .ptr, .ptr }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const out_len = try b.param(1);
        const byte = try b.load8(ptr, 0);
        try b.branch(try b.cmp(.cmp_ult, byte, try b.constU64(128)), fast, slow);
        b.switchToBlock(fast);
        try b.store64(out_len, try b.constU64(1), 0);
        try b.ret(byte);
        b.switchToBlock(slow);
        const v = try b.call(cold_err_id, .u64, &.{ ptr, try b.constU64(2) });
        try b.store64(out_len, try b.constU64(2), 0);
        try b.ret(v);
        break :blk try m.addFunction(a, try b.finish());
    };
    // 3. Negative control: fast block loads from a `stack_alloc` -> MUST NOT shrink-wrap!
    const neg_load_stack_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_load_stack", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const k = try b.param(1);
        const slot = try b.stackAlloc(16, 8);
        try b.branch(try b.cmp(.cmp_eq, k, try b.constU64(0)), fast, slow);
        b.switchToBlock(fast);
        try b.store64(slot, k, 0);
        try b.ret(try b.load64(slot, 0));
        b.switchToBlock(slow);
        try b.ret(try b.call(cold_err_id, .u64, &.{ ptr, k }));
        break :blk try m.addFunction(a, try b.finish());
    };
    // 4. Negative control: block-0 `load8` escapes into slow block -> MUST NOT shrink-wrap!
    const neg_load_escape_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_load_escape", &.{.ptr}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const fast = try b.createBlock();
        const slow = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const byte = try b.load8(ptr, 0);
        try b.branch(try b.cmp(.cmp_ult, byte, try b.constU64(128)), fast, slow);
        b.switchToBlock(fast);
        try b.ret(byte);
        b.switchToBlock(slow);
        const r = try b.call(cold_err_id, .u64, &.{ ptr, byte });
        try b.ret(try b.add(r, byte));
        break :blk try m.addFunction(a, try b.finish());
    };

    m.personality = cold_err_id;
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var c = try compileModuleFor(a, &m, mode, .{});
        defer c.deinit(a);
        try t.expect(c.functionBytes(option_ctx_id)[0] != 0x55);
        try t.expect(c.functionBytes(varint_id)[0] != 0x55);
        try t.expectEqual(@as(u8, 0x55), c.functionBytes(neg_load_stack_id)[0]);
        try t.expectEqual(@as(u8, 0x55), c.functionBytes(neg_load_escape_id)[0]);
        if (mode == .native) {
            // `.eh_frame` entries exist for every function that makes calls, including shrink-wrapped ones.
            try t.expect(c.unwind.len > 0);
            try t.expect(c.unwind.entries[option_ctx_id].at != null);
            try t.expect(c.unwind.entries[varint_id].at != null);
        }

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &c);
            defer arena.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const OptFn = *const fn (*const [2]u64, *[2]u64, u64) callconv(abi) u64;
            const run_opt = try arena.getFn(OptFn, option_ctx_id);
            const some = [2]u64{ 1, 0x1234_5678_9abc };
            var out = [2]u64{ 99, 99 };
            try t.expectEqual(@as(u64, 0x1234_5678_9abc), run_opt(&some, &out, 42));
            try t.expectEqualSlices(u64, &.{ 0, 0x1234_5678_9abc }, &out);
            const none = [2]u64{ 0, 100 };
            try t.expectEqual(@as(u64, 142), run_opt(&none, &out, 42));
            try t.expectEqualSlices(u64, &.{ 1, 184 }, &out);

            const VarFn = *const fn (*const [2]u64, *u64) callconv(abi) u64;
            const run_var = try arena.getFn(VarFn, varint_id);
            var len: u64 = 0;
            const one_byte = [2]u64{ 73, 999 };
            try t.expectEqual(@as(u64, 73), run_var(&one_byte, &len));
            try t.expectEqual(@as(u64, 1), len);
            const multi_byte = [2]u64{ 0x85, 500 };
            try t.expectEqual(@as(u64, 502), run_var(&multi_byte, &len));
            try t.expectEqual(@as(u64, 2), len);
        }
    }
}

test "x86 rematerializes global_addr, str_ptr, fn_ptr, and stack-field adds across calls without spills" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var m: ssa.Module = .{};
    defer m.deinit(a);
    try m.globals.appendSlice(a, &.{
        0x11, 0, 0, 0, 0, 0, 0, 0,
        0x22, 0, 0, 0, 0, 0, 0, 0,
    });
    const str_off = try m.addRodata(a, "hello!");

    const callee_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "remat_callee", &.{ .u64, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const p = try b.param(1);
        const cur = try b.load64(p, 0);
        try b.store64(p, try b.add(cur, x), 0);
        try b.ret(try b.add(cur, try b.constU64(5)));
        break :blk try m.addFunction(a, try b.finish());
    };

    // Exercises:
    // 1. Single-use `global_addr`, `str_ptr`, `fn_ptr`, and interior `add(stack_alloc, 8)` -> `.remat` (`loose`).
    // 2. Adjacent `stack_alloc` objects where `add(s0, 16)` equals `s1`'s base offset stored into `[s1 + 0]`.
    // 3. Multi-use `global_addr` + `add(s0, 8)` live across calls under constrained registers -> zero spill slots
    //    and zero pre-call stores, with multiple relocations sharing one SSA `.site` verified by `Saved.rebind`.
    const test_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "remat_driver", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const s0 = try b.stackAlloc(16, 8);
        const s1 = try b.stackAlloc(16, 8);
        try b.store64(s0, x, 0);
        try b.store64(s0, try b.add(x, try b.constU64(3)), 8);

        const field_ptr = try b.add(s0, try b.constU64(8));
        const end_ptr = try b.add(s0, try b.constU64(16));
        try b.store64(s1, end_ptr, 0);
        try b.store64(s1, try b.constU64(9), 8);

        const g_multi = try b.globalAddr(0);
        const g_single = try b.globalAddr(8);
        const g_tbl = try b.globalAddr(0);
        const sp = try b.strPtr(str_off, 6);
        const fp = try b.fnPtr(callee_id);

        const r1 = try b.callIndirect(fp, .u64, &.{ try b.load64(g_multi, 0), field_ptr });
        const r2 = try b.call(callee_id, .u64, &.{ try b.load64(g_single, 0), field_ptr });
        const after_g = try b.load64(g_multi, 0);
        const after_f = try b.load64(field_ptr, 0);
        const idx = try b.lsr(x, try b.constU64(3));
        const tbl_val = try b.load64(try b.add(g_tbl, try b.shl(idx, try b.constU64(3))), 0);
        const ch = try b.load8(sp, 1); // 'e' == 0x65
        const stored_end = try b.load64(s1, 0);
        const end_eq = try b.cmp(.cmp_eq, stored_end, s1);
        const sum = try b.add(try b.add(try b.add(r1, r2), try b.add(after_g, tbl_val)), try b.add(after_f, ch));
        try b.ret(try b.add(sum, end_eq));
        break :blk try m.addFunction(a, try b.finish());
    };

    const prev_withheld = regalloc.withheld;
    defer regalloc.withheld = prev_withheld;
    // Restrict to 3 caller-saved GPRs so multi-use addresses must spill/remat across calls.
    regalloc.withheld = ~((@as(u32, 1) << 7) | (@as(u32, 1) << 6) | (@as(u32, 1) << 8));

    const f = &m.functions.items[test_id];
    const plan = try regalloc.For(ArchConfig(false, false)).Plan.init(a, f, .native, null, &.{});
    const inst_ops = f.insts.items(.op);
    var remat_addr_count: usize = 0;
    for (inst_ops, 0..) |op, i| {
        const loc = plan.at(@intCast(i));
        if (op == .global_addr or op == .str_ptr or op == .fn_ptr or stackAddOffset(f, @intCast(i)) != null) {
            try t.expect(loc.tag != .spill);
            if (loc.tag == .remat) remat_addr_count += 1;
        }
    }
    try t.expect(remat_addr_count >= 4);
    for (plan.saves) |save| {
        const op = inst_ops[save.place.val];
        if (save.place.tag == .remat and (op == .global_addr or op == .str_ptr or op == .fn_ptr or op == .add)) {
            // Rematerialized call-saves never allocate stack slots.
            try t.expectEqual(.remat, save.place.tag);
        }
    }

    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var cm = try compileModule(a, &m, mode);
        defer cm.deinit(a);
        // Verify multi-use global_addr remat produces >1 global patch and `Saved.rebind` accepts shared `.site`.
        try t.expect(cm.global_patches.items.len >= 3);
        var cap = image.FunctionCode{};
        defer {
            cap.bytes.deinit(a);
            cap.refs.deinit(a);
            cap.landings.deinit(a);
            cap.split_branches.deinit(a);
        }
        const frame_sz = try compileFunction(a, f, mode, .{}, null, null, .{}, &cap, null);
        const saved_fn = cap.save(frame_sz);
        try t.expect(saved_fn.rebind(f));

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var jit = try @import("jit.zig").JitArena.load(a, &cm);
            defer jit.deinit();
            const abi: lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const run = try jit.getFn(*const fn (u64) callconv(abi) u64, test_id);
            // x = 10 -> field starts at 13, idx = 1 -> tbl_val = 0x22(34).
            // r1: cur=13 -> field=13+0x11=30, returns 18.
            // r2: cur=30 -> field=30+0x22=64, returns 35.
            // after_g=0x11(17), after_f=64, ch='e'(101), end_eq=0 or 1 depending on stack layout.
            const got = run(10);
            const base_sum: u64 = 18 + 35 + 17 + 34 + 64 + 'e';
            try t.expect(got == base_sum or got == base_sum + 1);
        }
    }

    // Negative verifier tests:
    // 1. Lowering `load64(add(s0, 8), 0)` to read `[s0 + 0]` (inside `s0` but before the interior pointer's
    //    lower bound) must be rejected by `regalloc_check`.
    // 2. A RIP-relative symbol patch whose recorded `rd` disagrees with the decoded instruction must fail
    //    with `.wrong_patch`.
    if (check.on) {
        var neg_m: ssa.Module = .{};
        defer neg_m.deinit(a);
        try neg_m.globals.appendSlice(a, &.{ 0x33, 0, 0, 0, 0, 0, 0, 0 });
        var nb = try ssa.SsaBuilder.init(a, "remat_neg", &.{.u64}, .u64);
        defer nb.deinit();
        nb.switchToBlock(try nb.createBlock());
        const nx = try nb.param(0);
        const ns = try nb.stackAlloc(16, 8);
        try nb.store64(ns, nx, 0);
        try nb.store64(ns, try nb.add(nx, try nb.constU64(3)), 8);
        const nfield = try nb.add(ns, try nb.constU64(8));
        const ng = try nb.globalAddr(0);
        try nb.ret(try nb.add(try nb.load64(nfield, 0), try nb.load64(ng, 0)));
        _ = try neg_m.addFunction(a, try nb.finish());

        const NegWitness = struct {
            const ShiftIsa = struct {
                isa: check.Decoder,
                want_disp: i64,
                mutated: *u32,

                pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                    var s = self.isa.decode(pos) orelse return null;
                    if ((s.kind == .add and s.a == regalloc_check.SP and s.disp == self.want_disp) or
                        (s.kind == .load and s.base == regalloc_check.SP and s.disp == self.want_disp))
                    {
                        s.disp -= 8;
                        self.mutated.* += 1;
                    }
                    return s;
                }
            };
            witness: check.Witness = .{ .see = see },
            shifted: u32 = 0,
            refused_shift: u32 = 0,
            checked_rd: u32 = 0,
            refused_rd: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var wa = heap.ArenaAllocator.init(testing.allocator);
                defer wa.deinit();
                const aa = wa.allocator();

                var s0_off: ?i64 = null;
                for (in.f.insts.items(.op), in.locs) |op, loc| {
                    if (op == .stack_alloc and loc.tag == .stack_obj) {
                        s0_off = loc.val;
                        break;
                    }
                }
                if (s0_off) |base| {
                    var fault: regalloc_check.Fault = .{};
                    if (regalloc_check.For(ShiftIsa).run(
                        aa,
                        in,
                        .{ .isa = isa, .want_disp = base + 8, .mutated = &self.shifted },
                        &fault,
                    )) |_| {} else |_| {
                        self.refused_shift += 1;
                    }
                }

                if (in.patches.global_addr.len > 0) {
                    const bad_patches = aa.dupe(regalloc_check.Patch, in.patches.global_addr) catch unreachable;
                    bad_patches[0].rd = if (bad_patches[0].rd == 0) 1 else 0;
                    var bad_in = in;
                    bad_in.patches.global_addr = bad_patches;
                    var fault: regalloc_check.Fault = .{};
                    self.checked_rd += 1;
                    if (regalloc_check.For(check.Decoder).run(
                        aa,
                        bad_in,
                        isa,
                        &fault,
                    )) |_| {} else |_| if (fault.kind == .wrong_patch) {
                        self.refused_rd += 1;
                    }
                }
            }
        };
        var nw = NegWitness{};
        check.witness = &nw.witness;
        defer check.witness = null;
        var neg_cm = try compileModule(a, &neg_m, .native);
        neg_cm.deinit(a);
        try t.expect(nw.shifted >= 1);
        try t.expectEqual(@as(u32, 1), nw.refused_shift);
        try t.expectEqual(@as(u32, 1), nw.checked_rd);
        try t.expectEqual(@as(u32, 1), nw.refused_rd);
    }
}

test "x86 pair-return fastpath eliminates stack round-trips across SysV, Win64, narrow loads, float pairs, and keeps escaping slots" {
    const t = testing;
    const a = t.allocator;
    const countRspMem = struct {
        fn count(bytes: []const u8) struct { stores: usize, loads: usize } {
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var stores: usize = 0;
            var loads: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (s.kind == .store and s.base == regalloc_check.SP) stores += 1;
                if (s.kind == .load and s.base == regalloc_check.SP) loads += 1;
                pos = s.next;
            }
            return .{ .stores = stores, .loads = loads };
        }
    }.count;

    // 1. Pair64 callee + callers: both halves (normal + reversed + rdx-clobbering), single half, narrow tag+payload,
    //    unused pair result, indirect pair call, and negative controls (escaping slot, cross-block load, intervening
    //    store).
    {
        var m = ssa.Module{};
        defer m.deinit(a);

        // Callee 0: returns (x ^ 0x11223344_55667788, x * 3 + 7) via pair64.
        const callee_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "make_pair", &.{.u64}, .pair64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const x = try b.param(0);
            const slot = try b.stackAlloc(16, 16);
            const lo = try b.bitXor(x, try b.constU64(0x11223344_55667788));
            const hi = try b.add(try b.mul(x, try b.constU64(3)), try b.constU64(7));
            try b.store64(slot, lo, 0);
            try b.store64(slot, hi, 8);
            try b.ret(slot);
            break :blk try m.addFunction(a, try b.finish());
        };

        // Helper 1: takes 3 args (rdi, rsi, rdx on SysV) so caller wants load(0) in rdx while load(8) lives in rsi.
        const sink3_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "sink3", &.{ .u64, .u64, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const p0 = try b.param(0);
            const p1 = try b.param(1);
            const p2 = try b.param(2);
            try b.ret(try b.add(try b.sub(p0, p1), try b.shl(p2, try b.constU64(1))));
            break :blk try m.addFunction(a, try b.finish());
        };

        // Caller 2: pair call where load(0) flows into arg2 (rdx) and load(8) flows into arg1 (rsi) + reversed second
        // call.
        const caller_clobber_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "call_clobber", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const x = try b.param(0);
            const s1 = try b.stackAlloc(16, 16);
            _ = try b.call(callee_id, .pair64, &.{ s1, x });
            const a0 = try b.load64(s1, 0);
            const a1 = try b.load64(s1, 8);
            const r1 = try b.call(sink3_id, .u64, &.{ x, a1, a0 });
            const s2 = try b.stackAlloc(16, 16);
            _ = try b.call(callee_id, .pair64, &.{ s2, r1 });
            const b1 = try b.load64(s2, 8);
            const b0 = try b.load64(s2, 0);
            try b.ret(try b.sub(b1, b0));
            break :blk try m.addFunction(a, try b.finish());
        };

        // Caller 3: narrow loads (load8 @ 0, load16 @ 0, load32 @ 8) + single-half (load64 @ 8 only) + 0-load unused
        // call.
        const caller_narrow_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "call_narrow", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const x = try b.param(0);
            const s1 = try b.stackAlloc(16, 16);
            _ = try b.call(callee_id, .pair64, &.{ s1, x });
            const lo8 = try b.load8(s1, 0);
            const lo16 = try b.load16(s1, 0);
            const hi32 = try b.load32(s1, 8);
            const s2 = try b.stackAlloc(16, 16);
            _ = try b.call(callee_id, .pair64, &.{ s2, x });
            const only_hi = try b.load64(s2, 8);
            const s3 = try b.stackAlloc(16, 16);
            _ = try b.call(callee_id, .pair64, &.{ s3, x }); // 0 loads (discarded)
            const s4 = try b.stackAlloc(16, 16);
            const fp = try b.fnPtr(callee_id);
            _ = try b.callIndirect(fp, .pair64, &.{ s4, lo8 });
            const ind_lo = try b.load64(s4, 0);
            try b.ret(try b.add(try b.add(try b.add(lo8, lo16), try b.add(hi32, only_hi)), ind_lo));
            break :blk try m.addFunction(a, try b.finish());
        };

        // Negative controls:
        // 4: cross-block load from pair slot -> MUST keep stack stores!
        const neg_cross_blk_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "neg_cross_blk", &.{.u64}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const then_b = try b.createBlock();
            const else_b = try b.createBlock();
            b.switchToBlock(entry);
            try b.sealBlock(entry);
            const x = try b.param(0);
            const slot = try b.stackAlloc(16, 16);
            _ = try b.call(callee_id, .pair64, &.{ slot, x });
            const lo = try b.load64(slot, 0);
            try b.branch(try b.cmp(.cmp_ne, lo, try b.constU64(0)), then_b, else_b);
            b.switchToBlock(then_b);
            try b.sealBlock(then_b);
            try b.ret(try b.load64(slot, 8));
            b.switchToBlock(else_b);
            try b.sealBlock(else_b);
            try b.ret(lo);
            break :blk try m.addFunction(a, try b.finish());
        };

        // 5: escaping pair slot (address passed to helper) -> MUST keep stack stores!
        const read_slot_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "read_slot", &.{.ptr}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const p = try b.param(0);
            try b.ret(try b.add(try b.load64(p, 0), try b.load64(p, 8)));
            break :blk try m.addFunction(a, try b.finish());
        };
        const neg_escape_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "neg_escape", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const x = try b.param(0);
            const slot = try b.stackAlloc(16, 16);
            _ = try b.call(callee_id, .pair64, &.{ slot, x });
            try b.ret(try b.call(read_slot_id, .u64, &.{slot}));
            break :blk try m.addFunction(a, try b.finish());
        };

        // 6: intervening store between pair call and load -> MUST keep stack stores!
        const neg_intervene_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "neg_intervene", &.{ .u64, .ptr }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const x = try b.param(0);
            const p = try b.param(1);
            const slot = try b.stackAlloc(16, 16);
            _ = try b.call(callee_id, .pair64, &.{ slot, x });
            try b.store64(p, x, 0);
            const lo = try b.load64(slot, 0);
            const hi = try b.load64(slot, 8);
            try b.ret(try b.add(lo, hi));
            break :blk try m.addFunction(a, try b.finish());
        };

        // 7: high register pressure across fused pair call (forces call_saves + spilled pair loads including narrow
        // load8).
        const caller_pressure_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "call_pressure", &.{ .u64, .u64, .u64, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const p0 = try b.param(0);
            const p1 = try b.param(1);
            const p2 = try b.param(2);
            const p3 = try b.param(3);
            var live: [14]u32 = undefined;
            live[0] = try b.add(p0, p1);
            live[1] = try b.sub(p2, p3);
            for (2..live.len) |k| {
                live[k] = try b.bitXor(live[k - 1], try b.add(live[k - 2], try b.constU64(k)));
            }
            const s1 = try b.stackAlloc(16, 16);
            _ = try b.call(callee_id, .pair64, &.{ s1, live[0] });
            const lo8 = try b.load8(s1, 0);
            const hi64 = try b.load64(s1, 8);
            const s2 = try b.stackAlloc(16, 16);
            _ = try b.call(callee_id, .pair64, &.{ s2, live[1] });
            const lo64 = try b.load64(s2, 0);
            const hi32 = try b.load32(s2, 8);
            var acc = try b.add(try b.add(lo8, hi64), try b.add(lo64, hi32));
            for (live) |v| acc = try b.add(acc, v);
            try b.ret(acc);
            break :blk try m.addFunction(a, try b.finish());
        };

        // 8: reversed pair-return stores (`store64(8)` before `store64(0)`) + single reused slot across two calls and
        //    return + realigned 32-byte frame with fused pair call!
        const caller_reuse_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "call_reuse_realign", &.{.u64}, .pair64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const x = try b.param(0);
            const aligned32 = try b.stackAlloc(32, 32);
            try b.store64(aligned32, x, 0);
            const reused = try b.stackAlloc(16, 16);
            _ = try b.call(callee_id, .pair64, &.{ reused, x });
            const a0 = try b.load64(reused, 0);
            const a1 = try b.load64(reused, 8);
            _ = try b.call(callee_id, .pair64, &.{ reused, a0 });
            const b0 = try b.load64(reused, 0);
            const b1 = try b.load64(reused, 8);
            const keep = try b.load64(aligned32, 0);
            const r_lo = try b.add(b0, keep);
            const r_hi = try b.sub(b1, a1);
            try b.store64(reused, r_hi, 8);
            try b.store64(reused, r_lo, 0);
            try b.ret(reused);
            break :blk try m.addFunction(a, try b.finish());
        };
        const caller_reuse_wrap_id = blk: {
            var b = try ssa.SsaBuilder.init(a, "call_reuse_wrap", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const x = try b.param(0);
            const slot = try b.stackAlloc(16, 16);
            _ = try b.call(caller_reuse_id, .pair64, &.{ slot, x });
            const lo = try b.load64(slot, 0);
            const hi = try b.load64(slot, 8);
            try b.ret(try b.bitXor(lo, hi));
            break :blk try m.addFunction(a, try b.finish());
        };

        inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
            var code = try compileModule(a, &m, mode);
            defer code.deinit(a);
            // Frameless leaf callee: 0 frame bytes, 0 RSP stores, 0 RSP loads!
            try t.expectEqual(@as(u32, 0), code.fn_frame_sizes.items[callee_id]);
            const callee_mem = countRspMem(code.functionBytes(callee_id));
            try t.expectEqual(@as(usize, 0), callee_mem.stores);
            try t.expectEqual(@as(usize, 0), callee_mem.loads);
            // Fused callers: zero RSP stores/loads from pair slots!
            const clobber_mem = countRspMem(code.functionBytes(caller_clobber_id));
            try t.expectEqual(@as(usize, 0), clobber_mem.stores);
            try t.expectEqual(@as(usize, 0), clobber_mem.loads);
            const narrow_mem = countRspMem(code.functionBytes(caller_narrow_id));
            try t.expectEqual(@as(usize, 0), narrow_mem.stores);
            try t.expectEqual(@as(usize, 0), narrow_mem.loads);
            const wrap_mem = countRspMem(code.functionBytes(caller_reuse_wrap_id));
            try t.expectEqual(@as(usize, 0), wrap_mem.stores);
            try t.expectEqual(@as(usize, 0), wrap_mem.loads);
            // Negative controls MUST still store both halves to the stack slot.
            try t.expect(countRspMem(code.functionBytes(neg_cross_blk_id)).stores >= 2);
            try t.expect(countRspMem(code.functionBytes(neg_escape_id)).stores >= 2);
            try t.expect(countRspMem(code.functionBytes(neg_intervene_id)).stores >= 2);

            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const abi: lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run_clobber = try arena.getFn(*const fn (u64) callconv(abi) u64, caller_clobber_id);
                const run_narrow = try arena.getFn(*const fn (u64) callconv(abi) u64, caller_narrow_id);
                const run_cross = try arena.getFn(*const fn (u64) callconv(abi) u64, neg_cross_blk_id);
                const run_esc = try arena.getFn(*const fn (u64) callconv(abi) u64, neg_escape_id);
                const run_int = try arena.getFn(*const fn (u64, *u64) callconv(abi) u64, neg_intervene_id);
                const run_pres = try arena.getFn(*const fn (u64, u64, u64, u64) callconv(abi) u64, caller_pressure_id);
                const run_reuse = try arena.getFn(*const fn (u64) callconv(abi) u64, caller_reuse_wrap_id);
                for ([_]u64{ 0, 1, 0x11223344_55667788, 0xdeadbeef_cafebabe, math.maxInt(u64) }) |x| {
                    const lo0 = x ^ 0x11223344_55667788;
                    const hi0 = x *% 3 +% 7;
                    const r1 = (x -% hi0) +% (lo0 << 1);
                    const b0 = r1 ^ 0x11223344_55667788;
                    const b1 = r1 *% 3 +% 7;
                    try t.expectEqual(b1 -% b0, run_clobber(x));
                    const lo8 = lo0 & 0xff;
                    const lo16 = lo0 & 0xffff;
                    const hi32 = hi0 & 0xffff_ffff;
                    const ind_lo = lo8 ^ 0x11223344_55667788;
                    try t.expectEqual(lo8 +% lo16 +% hi32 +% hi0 +% ind_lo, run_narrow(x));
                    try t.expectEqual(if (lo0 != 0) hi0 else lo0, run_cross(x));
                    try t.expectEqual(lo0 +% hi0, run_esc(x));
                    var sink: u64 = 0;
                    try t.expectEqual(lo0 +% hi0, run_int(x, &sink));
                    try t.expectEqual(x, sink);
                    var lv: [14]u64 = undefined;
                    lv[0] = x +% 17;
                    lv[1] = 99 -% 23;
                    for (2..lv.len) |k| lv[k] = lv[k - 1] ^ (lv[k - 2] +% k);
                    const p_lo8 = (lv[0] ^ 0x11223344_55667788) & 0xff;
                    const p_hi64 = lv[0] *% 3 +% 7;
                    const p_lo64 = lv[1] ^ 0x11223344_55667788;
                    const p_hi32 = (lv[1] *% 3 +% 7) & 0xffff_ffff;
                    var p_acc = p_lo8 +% p_hi64 +% p_lo64 +% p_hi32;
                    for (lv) |v| p_acc +%= v;
                    try t.expectEqual(p_acc, run_pres(x, 17, 99, 23));
                    const rb0 = lo0 ^ 0x11223344_55667788;
                    const rb1 = lo0 *% 3 +% 7;
                    try t.expectEqual((rb0 +% x) ^ (rb1 -% hi0), run_reuse(x));
                }
            }
        }
    }

    // 2. Negative control: unwinding pair call MUST still store both halves to stack.
    {
        var um = ssa.Module{ .personality = 0 };
        defer um.deinit(a);
        var pers = try ssa.SsaBuilder.init(a, "pers", &.{}, .u64);
        defer pers.deinit();
        pers.switchToBlock(try pers.createBlock());
        try pers.sealBlock(0);
        try pers.ret(try pers.constU64(0));
        _ = try um.addFunction(a, try pers.finish());
        const u_callee = blk: {
            var b = try ssa.SsaBuilder.init(a, "u_callee", &.{.u64}, .pair64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const x = try b.param(0);
            const slot = try b.stackAlloc(16, 16);
            try b.store64(slot, x, 0);
            try b.store64(slot, x, 8);
            try b.ret(slot);
            break :blk try um.addFunction(a, try b.finish());
        };
        const u_caller = blk: {
            var b = try ssa.SsaBuilder.init(a, "neg_unwind", &.{.u64}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const normal = try b.createBlock();
            const pad = try b.createBlock();
            b.switchToBlock(entry);
            try b.sealBlock(entry);
            const x = try b.param(0);
            const slot = try b.stackAlloc(16, 16);
            _ = try b.call(u_callee, .pair64, &.{ slot, x });
            try b.unwind(normal, pad);
            b.switchToBlock(normal);
            try b.sealBlock(normal);
            // Call `pers` before reading `slot` so peephole cannot forward across the call.
            const extra = try b.call(0, .u64, &.{});
            try b.ret(try b.add(extra, try b.add(try b.load64(slot, 0), try b.load64(slot, 8))));
            b.switchToBlock(pad);
            try b.sealBlock(pad);
            try b.ret(try b.caught(.cleanup));
            break :blk try um.addFunction(a, try b.finish());
        };
        var ucode = try compileModule(a, &um, .native);
        defer ucode.deinit(a);
        try t.expect(ucode.fn_frame_sizes.items[u_caller] >= 16);
        try t.expect(countRspMem(ucode.functionBytes(u_caller)).stores >= 2);
    }

    // 3. SysV float/mixed pair types (`.pair_ff`, `.pair_if`, `.pair_fi`, `.pair_quad`): zero RSP ops + exact JIT!
    {
        const pair_types = [_]ssa.IrType{ .pair_ff, .pair_if, .pair_fi, .pair_quad };
        var m = ssa.Module{};
        defer m.deinit(a);
        var caller_ids: [pair_types.len]u32 = undefined;
        var callee_ids: [pair_types.len]u32 = undefined;
        for (pair_types, 0..) |pty, idx| {
            var cb = try ssa.SsaBuilder.init(a, "make_fp_pair", &.{ .u64, .u64 }, pty);
            defer cb.deinit();
            cb.switchToBlock(try cb.createBlock());
            try cb.sealBlock(0);
            const p0 = try cb.param(0);
            const p1 = try cb.param(1);
            const cslot = try cb.stackAlloc(16, 16);
            const lo_v = try cb.add(p0, try cb.constU64(11));
            const hi_v = try cb.bitXor(p1, try cb.constU64(0x55aa));
            try cb.store64(cslot, lo_v, 0);
            try cb.store64(cslot, hi_v, 8);
            try cb.ret(cslot);
            callee_ids[idx] = try m.addFunction(a, try cb.finish());

            var b = try ssa.SsaBuilder.init(a, "call_fp_pair", &.{ .u64, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const x = try b.param(0);
            const y = try b.param(1);
            const slot = try b.stackAlloc(16, 16);
            _ = try b.call(callee_ids[idx], pty, &.{ slot, x, y });
            const lo = try b.load64(slot, 0);
            const hi = try b.load64(slot, 8);
            try b.ret(try b.sub(try b.shl(lo, try b.constU64(3)), hi));
            caller_ids[idx] = try m.addFunction(a, try b.finish());
        }
        var code = try compileModule(a, &m, .native);
        defer code.deinit(a);
        for (0..pair_types.len) |idx| {
            try t.expectEqual(@as(u32, 0), code.fn_frame_sizes.items[callee_ids[idx]]);
            const cm = countRspMem(code.functionBytes(callee_ids[idx]));
            try t.expectEqual(@as(usize, 0), cm.stores);
            try t.expectEqual(@as(usize, 0), cm.loads);
            const km = countRspMem(code.functionBytes(caller_ids[idx]));
            try t.expectEqual(@as(usize, 0), km.stores);
            try t.expectEqual(@as(usize, 0), km.loads);
        }
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            for (0..pair_types.len) |idx| {
                const run = try arena.getFn(
                    *const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
                    caller_ids[idx],
                );
                for ([_][2]u64{ .{ 0, 0 }, .{ 7, 13 }, .{ 0x1234_5678, 0x9abc_def0 } }) |xy| {
                    const want = ((xy[0] +% 11) << 3) -% (xy[1] ^ 0x55aa);
                    try t.expectEqual(want, run(xy[0], xy[1]));
                }
            }
        }
    }
}

test "x86 direct RSP SIB addressing and gep/shl index displacement folding" {
    const t = testing;
    const a = t.allocator;

    const scanStackSib = struct {
        fn run(bytes: []const u8) struct { rsp_sib: usize, lea_rsp: usize } {
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var rsp_sib: usize = 0;
            var lea_rsp: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos) orelse break;
                if ((s.kind == .load or s.kind == .store) and
                    s.base == regalloc_check.SP and s.index != regalloc_check.NO)
                {
                    rsp_sib += 1;
                }
                if (s.kind == .add and s.a == regalloc_check.SP and s.rd != regalloc_check.SP) {
                    lea_rsp += 1;
                }
                pos = s.next;
            }
            return .{ .rsp_sib = rsp_sib, .lea_rsp = lea_rsp };
        }
    }.run;

    var m = ssa.Module{};
    defer m.deinit(a);

    // 1. Two stack arrays so `w` has a non-zero frame offset; exercises `gep(w, sub(i, 15), 4)`,
    //    `gep(w, add(i, -2), 4)`, `add(w, shl(sub(i, 7), 2))`, and indexed store `gep(w, i, 4)`.
    const fn_sib = blk: {
        var b = try ssa.SsaBuilder.init(a, "stack_sib", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const idx = try b.param(0);
        const val = try b.param(1);
        const pad = try b.stackAlloc(32, 16);
        const w = try b.stackAlloc(256, 16);
        // Touch `pad` so it stays allocated alongside `w`.
        try b.store64(pad, val, 0);
        // Populate w[0], w[idx - 15], w[idx - 2], w[idx - 7] using distinct values.
        const p_i15 = try b.gep(w, try b.sub(idx, try b.constU64(15)), 4);
        try b.store32(p_i15, try b.constU64(0x1111_2222), 0);
        const p_i2 = try b.gep(w, try b.add(idx, try b.constU64(@bitCast(@as(i64, -2)))), 4);
        try b.store32(p_i2, try b.constU64(0x3333_4444), 0);
        const p_i7 = try b.add(w, try b.shl(try b.sub(idx, try b.constU64(7)), try b.constU64(2)));
        try b.store32(p_i7, try b.constU64(0x5555_6666), 0);
        // Read back through fresh `gep`/`shl+add` with negative offsets and store to `w[idx]`.
        const v15 = try b.load32(try b.gep(w, try b.sub(idx, try b.constU64(15)), 4), 0);
        const v2 = try b.load32(try b.gep(w, try b.add(idx, try b.constU64(@bitCast(@as(i64, -2)))), 4), 0);
        const v7 = try b.load32(try b.add(w, try b.shl(try b.sub(idx, try b.constU64(7)), try b.constU64(2))), 0);
        const sum = try b.bitAnd(try b.add(try b.add(v15, v2), v7), try b.constU64(0xffff_ffff));
        try b.store32(try b.gep(w, idx, 4), sum, 0);
        const out_w = try b.load32(try b.gep(w, idx, 4), 0);
        const out_pad = try b.load64(pad, 0);
        try b.ret(try b.add(out_w, out_pad));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Negative control: `c * scale` overflows signed `i32` (`0x3000_0000 * 4 == 0xc000_0000`).
    const fn_ovf = blk: {
        var b = try ssa.SsaBuilder.init(a, "disp_ovf", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const base = try b.param(0);
        const idx = try b.param(1);
        const shifted_idx = try b.add(idx, try b.constU64(0x3000_0000));
        const ptr = try b.gep(base, shifted_idx, 4);
        try b.ret(try b.load32(ptr, 0));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Negative control: 32-bit wrapped index `((idx - 16) & 0xffff_ffff)` must NOT fold into 64-bit SIB.
    const fn_wrap32 = blk: {
        var b = try ssa.SsaBuilder.init(a, "wrap32_idx", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const base = try b.param(0);
        const idx = try b.param(1);
        const sub_idx = try b.sub(idx, try b.constU64(16));
        const wrapped = try b.bitAnd(sub_idx, try b.constU64(0xffff_ffff));
        const ptr = try b.gep(base, wrapped, 4);
        try b.ret(try b.load32(ptr, 0));
        break :blk try m.addFunction(a, try b.finish());
    };

    var code = try compileModule(a, &m, .native);
    defer code.deinit(a);
    // Also verify Win64 compilation and `regalloc_check` pass across all positive/negative shapes.
    var win_code = try compileModule(a, &m, .native_windows);
    defer win_code.deinit(a);

    const sib_stats = scanStackSib(code.functionBytes(fn_sib));
    try t.expect(sib_stats.rsp_sib >= 6);
    try t.expectEqual(@as(usize, 0), sib_stats.lea_rsp);

    if (comptime @import("builtin").cpu.arch == .x86_64) {
        var arena = try @import("jit.zig").JitArena.load(a, &code);
        defer arena.deinit();
        const run_sib = try arena.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, fn_sib);
        const want_sum: u64 = (0x1111_2222 +% 0x3333_4444 +% 0x5555_6666) & 0xffff_ffff;
        for ([_]u64{ 15, 16, 32, 63 }) |idx| {
            try t.expectEqual(want_sum +% 0xdead_beef_0000_0001, run_sib(idx, 0xdead_beef_0000_0001));
        }

        const run_ovf = try arena.getFn(*const fn ([*]const u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64, fn_ovf);
        const arr = [_]u32{ 0xaaaa_0001, 0xbbbb_0002, 0xcccc_0003, 0xdddd_0004 };
        // `idx = -0x3000_0000 + 2` (mod 2^64) => `shifted_idx == 2`.
        const idx_ovf: u64 = (0 -% @as(u64, 0x3000_0000)) +% 2;
        try t.expectEqual(@as(u64, 0xcccc_0003), run_ovf(&arr, idx_ovf));

        const run_wrap = try arena.getFn(
            *const fn ([*]const u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
            fn_wrap32,
        );
        // High 32 bits non-zero: `(0x1_0000_0013 - 16) & 0xffff_ffff == 3`, whereas 64-bit SIB would OOB!
        try t.expectEqual(@as(u64, 0xdddd_0004), run_wrap(&arr, 0x1_0000_0013));
    }

    // 4. `regalloc_check` Witness negative controls: corrupting displacement or scale on `[rsp + idx*4 + disp]`
    //    must be refused with `.wrong_value`.
    var neg_m = ssa.Module{};
    defer neg_m.deinit(a);
    {
        var b = try ssa.SsaBuilder.init(a, "neg_rsp_sib", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const idx = try b.param(0);
        const w = try b.stackAlloc(256, 16);
        const p = try b.gep(w, try b.sub(idx, try b.constU64(4)), 4);
        try b.ret(try b.load32(p, 0));
        _ = try neg_m.addFunction(a, try b.finish());
    }
    const CorruptRspSib = struct {
        const Mode = enum { disp, scale };
        const Isa = struct {
            isa: check.Decoder,
            mode: Mode,
            mutated: *u32,

            pub fn decode(self: @This(), pos: u32) ?regalloc_check.Step {
                var s = self.isa.decode(pos) orelse return null;
                if (s.kind == .load and s.base == regalloc_check.SP and s.index != regalloc_check.NO) {
                    switch (self.mode) {
                        .disp => s.disp += 4,
                        .scale => s.scale = 1,
                    }
                    self.mutated.* += 1;
                }
                return s;
            }
        };
        witness: check.Witness = .{ .see = see },
        mode: Mode,
        mutated: u32 = 0,
        refused: u32 = 0,
        passed: u32 = 0,

        fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            var fault: regalloc_check.Fault = .{};
            if (regalloc_check.For(Isa).run(
                arena.allocator(),
                in,
                .{ .isa = isa, .mode = self.mode, .mutated = &self.mutated },
                &fault,
            )) |_| {
                self.passed += 1;
            } else |_| if (fault.kind == .wrong_value) {
                self.refused += 1;
            }
        }
    };
    for ([_]CorruptRspSib.Mode{ .disp, .scale }) |mode| {
        var w = CorruptRspSib{ .mode = mode };
        check.witness = &w.witness;
        defer check.witness = null;
        var out = try compileModule(a, &neg_m, .native);
        out.deinit(a);
        try t.expect(w.mutated > 0);
        try t.expectEqual([2]u32{ 1, 0 }, .{ w.refused, w.passed });
    }
}

test "x86 load32 memory-operand ALU folding and 32-bit soundness guards" {
    const t = testing;
    const a = t.allocator;

    const countMemAlu32 = struct {
        fn run(bytes: []const u8) usize {
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var n: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos) orelse break;
                if (s.kind == .load and s.width == 4 and s.rd != regalloc_check.NO and s.rd < regalloc_check.FP and
                    (s.mem_arith == .any or s.mem_arith == .ordered))
                {
                    n += 1;
                }
                pos = s.next;
            }
            return n;
        }
    }.run;

    var m = ssa.Module{};
    defer m.deinit(a);

    // 1. Positive: `and` with arbitrary 64-bit `other` -> always folds to 32-bit `and r32, DWORD PTR [mem]`.
    const fn_and = blk: {
        var b = try ssa.SsaBuilder.init(a, "mem32_and", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p = try b.param(0);
        const x = try b.param(1);
        const v = try b.load32(p, 4);
        try b.ret(try b.bitAnd(x, v));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Positive: `xor` and `or` where `other` is `inLow32` (loaded from 32-bit memory) -> folds to 32-bit mem-ALU.
    const fn_xor_or = blk: {
        var b = try ssa.SsaBuilder.init(a, "mem32_xor_or", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p = try b.param(0);
        const idx = try b.param(1);
        const a0 = try b.load32(p, 0);
        const a1 = try b.load32(try b.gep(p, idx, 4), 0);
        const x0 = try b.bitXor(a0, a1);
        const a2 = try b.load32(p, 8);
        try b.ret(try b.bitOr(x0, a2));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Positive: non-zero stack offset (`pad` + 32B-aligned `w`) with folded `[rsp + idx*4 + disp]`
    //    `add` (`!needs_hi32`) and `sub` (`has_mask32` 3-inst group) plus folded `[rsp + idx*8 + disp]` `cmp`.
    const fn_add_sub = blk: {
        var b = try ssa.SsaBuilder.init(a, "mem32_add_sub", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const out_p = try b.param(0);
        const idx = try b.param(1);
        const seed = try b.param(2);
        const pad = try b.stackAlloc(32, 32);
        const w = try b.stackAlloc(64, 32);
        try b.store64(pad, seed, 0);
        try b.store32(try b.gep(w, idx, 4), try b.constU64(0x8000_0005), 0);
        const v0 = try b.load32(try b.gep(w, idx, 4), 0);
        // `add` whose upper 32 bits are dead (`!needs_hi32` because it only feeds `sub` -> `bit_and 0xffff_ffff`).
        const s0 = try b.add(seed, v0);
        const mask32 = try b.constU64(0xffff_ffff);
        const v1 = try b.load32(out_p, 0);
        // `sub` folded with `& 0xffff_ffff` by `tryFoldNarrow32` (`has_mask32` 3-inst group).
        const s1 = try b.bitAnd(try b.sub(s0, v1), mask32);
        try b.store32(out_p, s1, 4);
        // Keep `pad` live and exercise `[rsp + idx*8 + disp]` folded compare too.
        const cmp_v = try b.load64(try b.gep(pad, try b.bitAnd(idx, try b.constU64(3)), 8), 0);
        const eq = try b.binop(.cmp_eq, .u64, seed, cmp_v);
        try b.ret(try b.add(s1, eq));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 4. Negative control: `add` returning full 64-bit `u64` (carry into bit 32 MUST survive!).
    const fn_neg_add64 = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_add64", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p = try b.param(0);
        const x = try b.param(1);
        const v = try b.load32(p, 0);
        try b.ret(try b.add(x, v));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 5. Negative control: `xor`/`or` with arbitrary 64-bit `other` (upper 32 bits MUST survive!).
    const fn_neg_xor64 = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_xor64", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p = try b.param(0);
        const x = try b.param(1);
        const v = try b.load32(p, 0);
        try b.ret(try b.bitXor(x, v));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 6. Negative control: intervening `store32` between `load32` and `bit_and` must preserve pre-store value.
    const fn_neg_store = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_store", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p = try b.param(0);
        const x = try b.param(1);
        const v = try b.load32(p, 0);
        try b.store32(p, try b.constU64(0xdead_beef), 0);
        try b.ret(try b.bitAnd(x, v));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 7. Negative control: multi-use `load32` must not fold.
    const fn_neg_multi = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_multi", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p = try b.param(0);
        const x = try b.param(1);
        const v = try b.load32(p, 0);
        const a0 = try b.bitAnd(x, v);
        try b.ret(try b.add(a0, v));
        break :blk try m.addFunction(a, try b.finish());
    };

    var code = try compileModule(a, &m, .native);
    defer code.deinit(a);
    // Also verify Win64 compilation and `regalloc_check` pass across all positive/negative shapes.
    var win_code = try compileModule(a, &m, .native_windows);
    defer win_code.deinit(a);

    try t.expectEqual(@as(usize, 1), countMemAlu32(code.functionBytes(fn_and)));
    try t.expectEqual(@as(usize, 2), countMemAlu32(code.functionBytes(fn_xor_or)));
    try t.expectEqual(@as(usize, 2), countMemAlu32(code.functionBytes(fn_add_sub)));
    try t.expectEqual(@as(usize, 0), countMemAlu32(code.functionBytes(fn_neg_add64)));
    try t.expectEqual(@as(usize, 0), countMemAlu32(code.functionBytes(fn_neg_xor64)));
    try t.expectEqual(@as(usize, 0), countMemAlu32(code.functionBytes(fn_neg_store)));
    try t.expectEqual(@as(usize, 0), countMemAlu32(code.functionBytes(fn_neg_multi)));

    if (comptime @import("builtin").cpu.arch == .x86_64) {
        var arena = try @import("jit.zig").JitArena.load(a, &code);
        defer arena.deinit();

        const run_and = try arena.getFn(*const fn ([*]const u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64, fn_and);
        const buf = [_]u32{ 0x1234_5678, 0x0f0f_f0f0, 0x00ff_00ff, 0xabcd_ef01 };
        try t.expectEqual(@as(u64, 0x0f0f_f0f0) & 0xffff_ffff_1234_5678, run_and(&buf, 0xffff_ffff_1234_5678));

        const run_xo = try arena.getFn(*const fn ([*]const u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64, fn_xor_or);
        try t.expectEqual(@as(u64, (buf[0] ^ buf[3]) | buf[2]), run_xo(&buf, 3));

        const run_as = try arena.getFn(
            *const fn ([*]u32, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
            fn_add_sub,
        );
        var io = [_]u32{ 0x0000_0007, 0 };
        // `idx = 4` -> `idx & 3 == 0` -> `pad[0] == seed`, so `eq == 1`.
        // `seed = 0x1_8000_0002`: `(seed + 0x8000_0005 - 7) & 0xffff_ffff == 0`.
        try t.expectEqual(@as(u64, 1), run_as(&io, 4, 0x1_8000_0002));
        try t.expectEqual(@as(u32, 0), io[1]);
        try t.expectEqual(@as(u64, 0xffff_ffff), run_as(&io, 4, 0x8000_0000));
        try t.expectEqual(@as(u32, 0xffff_fffe), io[1]);

        const run_add64 = try arena.getFn(
            *const fn ([*]const u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
            fn_neg_add64,
        );
        const hi_buf = [_]u32{0xffff_ffff};
        try t.expectEqual(@as(u64, 0x1_0000_0000), run_add64(&hi_buf, 1));

        const run_xor64 = try arena.getFn(
            *const fn ([*]const u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
            fn_neg_xor64,
        );
        try t.expectEqual(@as(u64, 0x1234_5678_ffff_fffe), run_xor64(&hi_buf, 0x1234_5678_0000_0001));

        const run_store = try arena.getFn(
            *const fn ([*]u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
            fn_neg_store,
        );
        var mut_buf = [_]u32{0x1357_2468};
        try t.expectEqual(@as(u64, 0x1357_2468) & 0xffff_ffff, run_store(&mut_buf, 0xffff_ffff_ffff_ffff));
        try t.expectEqual(@as(u32, 0xdead_beef), mut_buf[0]);

        const run_multi = try arena.getFn(
            *const fn ([*]const u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
            fn_neg_multi,
        );
        try t.expectEqual(@as(u64, (0xffff_ffff & 0x0f0f_0f0f) +% 0xffff_ffff), run_multi(&hi_buf, 0x0f0f_0f0f));
    }
}

test "x86 SipHash rotate-xor rounds coalesce rorx into consuming xor with minimal moves" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    const fn_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "sipround2", &.{ .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        var v0 = try b.param(0);
        var v1 = try b.param(1);
        var v2 = try b.param(2);
        var v3 = try b.param(3);
        const c51 = try b.constU64(51);
        const c48 = try b.constU64(48);
        const c32 = try b.constU64(32);
        const c47 = try b.constU64(47);
        const c43 = try b.constU64(43);
        for (0..2) |_| {
            v0 = try b.add(v0, v1);
            v1 = try b.bitXor(try b.binop(.ror, .u64, v1, c51), v0);
            v0 = try b.binop(.ror, .u64, v0, c32);
            v2 = try b.add(v2, v3);
            v3 = try b.bitXor(try b.binop(.ror, .u64, v3, c48), v2);
            v0 = try b.add(v0, v3);
            v3 = try b.bitXor(try b.binop(.ror, .u64, v3, c43), v0);
            v2 = try b.add(v2, v1);
            v1 = try b.bitXor(try b.binop(.ror, .u64, v1, c47), v2);
            v2 = try b.binop(.ror, .u64, v2, c32);
        }
        try b.ret(try b.bitXor(try b.bitXor(v0, v1), try b.bitXor(v2, v3)));
        break :blk try m.addFunction(a, try b.finish());
    };

    const bmi2_cpu = CpuFeatures{ .bmi2 = true };
    var code = try compileModuleFor(a, &m, .native, bmi2_cpu);
    defer code.deinit(a);
    const bytes = code.functionBytes(fn_id);
    const dec = check.Decoder{ .code = bytes };
    var reg_movs: u32 = 0;
    var rorx_followed_by_mov: u32 = 0;
    var rorx_count: u32 = 0;
    var pos: u32 = 0;
    while (pos < bytes.len) {
        const s = dec.decode(pos).?;
        if (s.kind == .move and s.rd < 16 and s.a < 16) reg_movs += 1;
        // VEX.LZ.F2.0F3A.W1 F0 = 64-bit `rorx r64, r/m64, imm8`.
        if (pos + 6 <= bytes.len and bytes[pos] == 0xc4 and (bytes[pos + 1] & 0x1f) == 3 and bytes[pos + 3] == 0xf0) {
            rorx_count += 1;
            if (s.next < bytes.len) {
                const next_s = dec.decode(s.next).?;
                if (next_s.kind == .move and next_s.rd < 16 and next_s.a == s.rd) rorx_followed_by_mov += 1;
            }
        }
        pos = s.next;
    }
    try t.expectEqual(@as(u32, 12), rorx_count);
    // Every `rorx` feeds its consuming `xor` directly with zero intervening `mov`.
    try t.expectEqual(@as(u32, 0), rorx_followed_by_mov);
    try t.expect(reg_movs <= 3);

    if (comptime @import("builtin").cpu.arch == .x86_64) {
        if (CpuFeatures.native().bmi2) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const run = try arena.getFn(
                *const fn (u64, u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
                fn_id,
            );
            var v0: u64 = 0x736f6d6570736575;
            var v1: u64 = 0x646f72616e646f6d;
            var v2: u64 = 0x6c7967656e657261;
            var v3: u64 = 0x7465646279746573;
            const got = run(v0, v1, v2, v3);
            for (0..2) |_| {
                v0 +%= v1;
                v1 = math.rotr(u64, v1, 51) ^ v0;
                v0 = math.rotr(u64, v0, 32);
                v2 +%= v3;
                v3 = math.rotr(u64, v3, 48) ^ v2;
                v0 +%= v3;
                v3 = math.rotr(u64, v3, 43) ^ v0;
                v2 +%= v1;
                v1 = math.rotr(u64, v1, 47) ^ v2;
                v2 = math.rotr(u64, v2, 32);
            }
            try t.expectEqual((v0 ^ v1) ^ (v2 ^ v3), got);
        }
    }
}

test "x86 multi-use shl folds into scaled SIB loads and stores" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Positive: `shl(idx, 2)` shared across three `add` users (two loads + one store) folds into scaled SIB.
    const fn_triple = blk: {
        var b = try ssa.SsaBuilder.init(a, "multi_shl_triple", &.{ .ptr, .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const dst = try b.param(2);
        const idx = try b.param(3);
        const off = try b.shl(idx, try b.constU64(2));
        const v0 = try b.load32(try b.add(p0, off), 0);
        const v1 = try b.load32(try b.add(p1, off), 0);
        const sum = try b.add(v0, v1);
        try b.store32(try b.add(dst, off), sum, 0);
        try b.ret(sum);
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Positive: `shl(idx, 2)` shared between a `stack_alloc` buffer and an external pointer (`w[i] + k[i]`).
    const fn_stack = blk: {
        var b = try ssa.SsaBuilder.init(a, "multi_shl_stack", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const ext = try b.param(0);
        const idx = try b.param(1);
        const buf = try b.stackAlloc(16, 4);
        try b.store32(buf, try b.constU64(11), 0);
        try b.store32(buf, try b.constU64(22), 4);
        try b.store32(buf, try b.constU64(33), 8);
        try b.store32(buf, try b.constU64(44), 12);
        const off = try b.shl(idx, try b.constU64(2));
        const a0 = try b.load32(try b.add(buf, off), 0);
        const a1 = try b.load32(try b.add(ext, off), 0);
        try b.ret(try b.add(a0, a1));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. Negative: extra non-`add` user keeps the shift materialized; scale > 3 also stays materialized.
    const fn_kept = blk: {
        var b = try ssa.SsaBuilder.init(a, "multi_shl_kept", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const idx = try b.param(2);
        const off = try b.shl(idx, try b.constU64(2));
        const v0 = try b.load32(try b.add(p0, off), 0);
        const v1 = try b.load32(try b.add(p1, off), 0);
        try b.ret(try b.bitXor(try b.add(v0, v1), off));
        break :blk try m.addFunction(a, try b.finish());
    };

    const fn_scale4 = blk: {
        var b = try ssa.SsaBuilder.init(a, "multi_shl_scale4", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const idx = try b.param(2);
        const off = try b.shl(idx, try b.constU64(4));
        const v0 = try b.load32(try b.add(p0, off), 0);
        const v1 = try b.load32(try b.add(p1, off), 0);
        try b.ret(try b.add(v0, v1));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 4. Regression: `(base - imm) + (idx << 2)` feeding `load64` -> `reinterpret` -> 5 chained `fsub`s
    //    must stay within `regalloc_check`'s 8-pair group budget.
    const fn_fp_budget = blk: {
        var b = try ssa.SsaBuilder.init(a, "multi_shl_fp_budget", &.{ .ptr, .ptr, .u64, .f64 }, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const idx = try b.param(2);
        const seed = try b.param(3);
        const base0 = try b.sub(p0, try b.constU64(8));
        const off = try b.shl(idx, try b.constU64(3));
        const other = try b.load64(try b.add(p1, off), 0);
        const raw = try b.load64(try b.add(base0, off), 0);
        const fp = try b.reinterpret(raw, .f64);
        const f0 = try b.fsub(seed, fp);
        const f1 = try b.fsub(f0, seed);
        const f2 = try b.fsub(f1, seed);
        const f3 = try b.fsub(f2, seed);
        const f4 = try b.fsub(f3, seed);
        const other_f = try b.reinterpret(other, .f64);
        try b.ret(try b.fsub(f4, other_f));
        break :blk try m.addFunction(a, try b.finish());
    };

    const scan = struct {
        fn count(
            bytes: []const u8,
            want_scale: u2,
        ) struct { scaled_loads: usize, scaled_stores: usize, shl_imm: usize } {
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var scaled_loads: usize = 0;
            var scaled_stores: usize = 0;
            var shl_imm: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (s.kind == .load and s.index != regalloc_check.NO and s.scale == want_scale) scaled_loads += 1;
                if (s.kind == .store and s.index != regalloc_check.NO and s.scale == want_scale) scaled_stores += 1;
                // REX.W + C1 /4 ib (`shl r64, imm8`).
                if (pos + 4 == s.next and (bytes[pos] & 0xf8) == 0x48 and
                    bytes[pos + 1] == 0xc1 and ((bytes[pos + 2] >> 3) & 7) == 4)
                {
                    shl_imm += 1;
                }
                pos = s.next;
            }
            return .{ .scaled_loads = scaled_loads, .scaled_stores = scaled_stores, .shl_imm = shl_imm };
        }
    };

    for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);

        const s_triple = scan.count(code.functionBytes(fn_triple), 2);
        try t.expectEqual(@as(usize, 2), s_triple.scaled_loads);
        try t.expectEqual(@as(usize, 1), s_triple.scaled_stores);
        try t.expectEqual(@as(usize, 0), s_triple.shl_imm);

        const s_stack = scan.count(code.functionBytes(fn_stack), 2);
        try t.expectEqual(@as(usize, 2), s_stack.scaled_loads);
        try t.expectEqual(@as(usize, 0), s_stack.shl_imm);

        const s_kept = scan.count(code.functionBytes(fn_kept), 2);
        try t.expectEqual(@as(usize, 1), s_kept.shl_imm);

        const s_scale4 = scan.count(code.functionBytes(fn_scale4), 2);
        try t.expectEqual(@as(usize, 1), s_scale4.shl_imm);

        const s_fp = scan.count(code.functionBytes(fn_fp_budget), 3);
        try t.expectEqual(@as(usize, 0), s_fp.shl_imm);

        if (mode == .native and comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const runTriple = try arena.getFn(
                *const fn ([*]const u32, [*]const u32, [*]u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
                fn_triple,
            );
            const runStack = try arena.getFn(
                *const fn ([*]const u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
                fn_stack,
            );
            const runKept = try arena.getFn(
                *const fn ([*]const u32, [*]const u32, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
                fn_kept,
            );
            const a_buf = [_]u32{ 10, 20, 30, 40 };
            const b_buf = [_]u32{ 1, 2, 3, 4 };
            var dst_buf = [_]u32{ 0, 0, 0, 0 };
            try t.expectEqual(@as(u64, 33), runTriple(&a_buf, &b_buf, &dst_buf, 2));
            try t.expectEqual(@as(u32, 33), dst_buf[2]);
            try t.expectEqual(@as(u64, 33 + 30), runStack(&a_buf, 2));
            try t.expectEqual(@as(u64, 33 ^ 8), runKept(&a_buf, &b_buf, 2));
        }
    }
}

test "x86 two-LEA gep strides and in-place neg for mul by -1" {
    const t = testing;
    const a = t.allocator;
    const strides = [_]u32{ 3, 5, 6, 9, 10, 12, 16, 18, 20, 24, 36, 40, 72 };

    var m: ssa.Module = .{};
    defer m.deinit(a);
    var gep_fns: [strides.len]ssa.FnId = undefined;
    for (strides, 0..) |stride, k| {
        var b = try ssa.SsaBuilder.init(a, "gep", &.{ .ptr, .u64 }, .ptr);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.gep(try b.param(0), try b.param(1), stride));
        gep_fns[k] = try m.addFunction(a, try b.finish());
    }
    const fn_same = blk: {
        var b = try ssa.SsaBuilder.init(a, "gep_same", &.{.u64}, .ptr);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        try b.ret(try b.gep(p, p, 24));
        break :blk try m.addFunction(a, try b.finish());
    };
    const fn_other = blk: {
        var b = try ssa.SsaBuilder.init(a, "gep_48", &.{ .ptr, .u64 }, .ptr);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.gep(try b.param(0), try b.param(1), 48));
        break :blk try m.addFunction(a, try b.finish());
    };
    const fn_neg = blk: {
        var b = try ssa.SsaBuilder.init(a, "mul_neg1", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.mul(try b.param(0), try b.constU64(@bitCast(@as(i64, -1)))));
        break :blk try m.addFunction(a, try b.finish());
    };

    const countOps = struct {
        fn scan(bytes: []const u8) struct { lea: usize, imul_imm: usize, neg: usize } {
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var lea: usize = 0;
            var imul_imm: usize = 0;
            var neg: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos) orelse break;
                var at: usize = pos;
                if (at < s.next and (bytes[at] & 0xf0) == 0x40) at += 1;
                if (at < s.next) {
                    const op = bytes[at];
                    if (op == 0x8d) lea += 1;
                    if (op == 0x69 or op == 0x6b) imul_imm += 1;
                    if (op == 0xf7 and at + 1 < s.next and ((bytes[at + 1] >> 3) & 7) == 3) neg += 1;
                }
                pos = s.next;
            }
            return .{ .lea = lea, .imul_imm = imul_imm, .neg = neg };
        }
    }.scan;

    for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);

        for (gep_fns) |fid| {
            const c = countOps(code.functionBytes(fid));
            try t.expectEqual(@as(usize, 0), c.imul_imm);
            try t.expect(c.lea >= 2);
        }
        const c_same = countOps(code.functionBytes(fn_same));
        try t.expectEqual(@as(usize, 0), c_same.imul_imm);
        try t.expect(c_same.lea >= 2);

        const c_other = countOps(code.functionBytes(fn_other));
        try t.expectEqual(@as(usize, 1), c_other.imul_imm);

        const c_neg = countOps(code.functionBytes(fn_neg));
        try t.expectEqual(@as(usize, 0), c_neg.imul_imm);
        try t.expectEqual(@as(usize, 1), c_neg.neg);

        if (mode == .native and comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            for (strides, gep_fns) |stride, fid| {
                const run = try arena.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, fid);
                try t.expectEqual(@as(u64, 1000 +% 7 *% @as(u64, stride)), run(1000, 7));
                try t.expectEqual(@as(u64, 0x1234 +% 13 *% @as(u64, stride)), run(0x1234, 13));
            }
            const runSame = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, fn_same);
            try t.expectEqual(@as(u64, 17 *% 25), runSame(17));
            const runOther = try arena.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, fn_other);
            try t.expectEqual(@as(u64, 500 +% 9 *% 48), runOther(500, 9));
            const runNeg = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, fn_neg);
            try t.expectEqual(@as(u64, @bitCast(@as(i64, -42))), runNeg(42));
            try t.expectEqual(@as(u64, 0), runNeg(0));
        }
    }
}

test "x86 vector stack slots use direct rsp/rbp addressing without lea" {
    const t = testing;
    const a = t.allocator;

    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Stack-resident 16-byte vector slots (scalar stores prevent XMM promotion) across
    //    `vwords`, `vxor128`, `vshli`, `vword1`, and `vsum_u64x2` -> zero `lea` instructions.
    const fn_stack_128 = blk: {
        var b = try ssa.SsaBuilder.init(a, "vec_stack_128", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const lo = try b.param(0);
        const hi = try b.param(1);
        const c = try b.param(2);
        const s0 = try b.stackAlloc(16, 16);
        const s1 = try b.stackAlloc(16, 16);
        const s2 = try b.stackAlloc(16, 16);
        // Scalar store to `s0` + `s1` + `s2` keeps all three as `.stack_obj` instead of XMM-promoted.
        try b.store64(s0, lo, 0);
        try b.store64(s0, hi, 8);
        _ = try b.vector(.vwords, lo, c, s1);
        _ = try b.vector(.vxor128, s0, s1, s2);
        try b.store64(s1, try b.load64(s2, 0), 0);
        const w1 = try b.vector(.vword1, s2, ssa.NONE, ssa.NONE);
        const sum = try b.vector(.vsum_u64x2, s2, ssa.NONE, ssa.NONE);
        try b.ret(try b.add(w1, sum));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 2. Over-aligned 64-byte stack buffer with remat `add(stack_alloc, 16)` for `vwords`/`vload128`/`vstore128`
    //    (alignment 32 exercises `spillAddr` frame realignment, scalar reads at `buf+16`/`buf+32` verify exact
    //    displacement so shifted accesses cannot mask each other) -> zero `lea` instructions.
    const fn_stack_off = blk: {
        var b = try ssa.SsaBuilder.init(a, "vec_stack_off", &.{ .ptr, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        const buf = try b.stackAlloc(64, 32);
        const tmp = try b.stackAlloc(16, 16);
        const buf16 = try b.add(buf, try b.constU64(16));
        _ = try b.vector(.vload128, src, ssa.NONE, tmp);
        _ = try b.vector(.vstore128, tmp, buf16, ssa.NONE);
        const buf32 = try b.add(buf, try b.constU64(32));
        _ = try b.vector(.vwords, try b.constU64(0x11223344), try b.constU64(0x55667788), buf32);
        const buf16_r = try b.add(buf, try b.constU64(16));
        const tmp2 = try b.stackAlloc(16, 16);
        _ = try b.vector(.vload128, buf16_r, ssa.NONE, tmp2);
        _ = try b.vector(.vstore128, tmp2, dst, ssa.NONE);
        const check_w0 = try b.load64(buf, 16);
        const check_w1 = try b.load64(buf, 40);
        try b.ret(try b.add(check_w0, check_w1));
        break :blk try m.addFunction(a, try b.finish());
    };

    // 3. 256-bit wide stack-resident vector ops (`vload128`/`vstore128`) + remat `add(stack_alloc(64, 32), 32)`
    //    with scalar verification at `buf+40` -> zero `lea` instructions on AVX2.
    const fn_stack_256 = blk: {
        var b = try ssa.SsaBuilder.init(a, "vec_stack_256", &.{ .ptr, .ptr }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const src = try b.param(0);
        const dst = try b.param(1);
        const buf = try b.stackAlloc(64, 32);
        const slot = try b.stackAlloc(32, 32);
        // Scalar touch keeps `slot` stack-resident so `readVec`/`storeVec`/`operandVec` use `[rsp+disp]`.
        try b.store64(slot, try b.load64(src, 0), 0);
        const buf32 = try b.add(buf, try b.constU64(32));
        _ = try b.vector(.vload128, src, ssa.NONE, slot);
        _ = try b.vector(.vstore128, slot, buf32, ssa.NONE);
        const buf32_r = try b.add(buf, try b.constU64(32));
        const out_slot = try b.stackAlloc(32, 32);
        try b.store64(out_slot, try b.load64(src, 0), 0);
        _ = try b.vector(.vload128, buf32_r, ssa.NONE, out_slot);
        _ = try b.vector(.vstore128, out_slot, dst, ssa.NONE);
        try b.ret(try b.load64(buf, 40));
        var f = try b.finish();
        for (f.insts.items(.op), f.insts.items(.aux)) |op, *aux_ptr| {
            if (op == .vector) aux_ptr.* = ssa.VectorOp.decode(aux_ptr.*).?.encodeWide();
        }
        break :blk try m.addFunction(a, f);
    };

    const countLea = struct {
        fn scan(bytes: []const u8) usize {
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var lea: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos) orelse break;
                var at: usize = pos;
                if (at < s.next and (bytes[at] & 0xf0) == 0x40) at += 1;
                if (at < s.next and bytes[at] == 0x8d) lea += 1;
                pos = s.next;
            }
            return lea;
        }
    }.scan;

    for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var m128: ssa.Module = .{};
        defer m128.deinit(a);
        const f0 = try m128.addFunction(a, try m.functions.items[fn_stack_128].clone(a));
        const f1 = try m128.addFunction(a, try m.functions.items[fn_stack_off].clone(a));

        for ([_]CpuFeatures{ .{}, .{ .avx = true, .avx2 = true } }) |cpu| {
            var code = try compileModuleFor(a, &m128, mode, cpu);
            defer code.deinit(a);

            try t.expectEqual(@as(usize, 0), countLea(code.functionBytes(f0)));
            try t.expectEqual(@as(usize, 0), countLea(code.functionBytes(f1)));

            if (mode == .native and comptime @import("builtin").cpu.arch == .x86_64) {
                const host = CpuFeatures.native();
                if (!cpu.avx or host.avx) {
                    var arena = try @import("jit.zig").JitArena.load(a, &code);
                    defer arena.deinit();
                    const run128 = try arena.getFn(
                        *const fn (u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
                        f0,
                    );
                    const lo: u64 = 0x1122334455667788;
                    const hi: u64 = 0x99aabbccddeeff00;
                    const c_val: u64 = 0x0f0f0f0f0f0f0f0f;
                    const x_lo = lo ^ lo;
                    const x_hi = hi ^ c_val;
                    try t.expectEqual(x_hi +% (x_lo +% x_hi), run128(lo, hi, c_val));

                    const runOff = try arena.getFn(
                        *const fn (*const [16]u8, *[16]u8) callconv(.{ .x86_64_sysv = .{} }) u64,
                        f1,
                    );
                    const src_bytes: [16]u8 = .{ 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 };
                    var dst_bytes: [16]u8 = @splat(0);
                    const expected_w0 = mem.readInt(u64, src_bytes[0..8], .little);
                    try t.expectEqual(expected_w0 +% 0x55667788, runOff(&src_bytes, &dst_bytes));
                    try t.expectEqualSlices(u8, &src_bytes, &dst_bytes);
                }
            }
        }

        // Wide 256-bit test on AVX2.
        var code256 = try compileModuleFor(a, &m, mode, .{ .avx = true, .avx2 = true });
        defer code256.deinit(a);
        try t.expectEqual(@as(usize, 0), countLea(code256.functionBytes(fn_stack_256)));
        if (mode == .native and comptime @import("builtin").cpu.arch == .x86_64) {
            if (CpuFeatures.native().avx2) {
                var arena = try @import("jit.zig").JitArena.load(a, &code256);
                defer arena.deinit();
                const run256 = try arena.getFn(
                    *const fn (*const [32]u8, *[32]u8) callconv(.{ .x86_64_sysv = .{} }) u64,
                    fn_stack_256,
                );
                var src32: [32]u8 = undefined;
                for (&src32, 0..) |*b_ptr, idx| b_ptr.* = @intCast(idx + 1);
                var dst32: [32]u8 = @splat(0);
                const expected_lane1 = mem.readInt(u64, src32[8..16], .little);
                try t.expectEqual(expected_lane1, run256(&src32, &dst32));
                try t.expectEqualSlices(u8, &src32, &dst32);
            }
        }
    }
}

test "x86 scalar loads and stores address remat stack offsets directly" {
    const t = testing;
    const a = t.allocator;

    var m: ssa.Module = .{};
    defer m.deinit(a);

    // 1. Over-aligned 64-byte stack buffer accessed via remat `add(buf, 16)` across scalar
    //    `store64`, `store8`, `load64`, `load8`, folded memory-ALU `add`, and indexed `gep` -> zero `lea`.
    const fn_scalar_remat = blk: {
        var b = try ssa.SsaBuilder.init(a, "scalar_remat_stack", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        const idx = try b.param(2);
        const buf = try b.stackAlloc(64, 32);
        try b.store64(try b.add(buf, try b.constU64(16)), x, 0);
        try b.store64(try b.add(buf, try b.constU64(16)), y, 8);
        try b.store64(try b.add(buf, try b.constU64(16)), try b.constU64(0x2a), 16);
        try b.store8(try b.add(buf, try b.constU64(16)), try b.constU64(7), 24);
        const v_alu = try b.bitXor(x, try b.load64(try b.add(buf, try b.constU64(16)), 8));
        const v_byte = try b.load8(try b.add(buf, try b.constU64(16)), 24);
        const elem_ptr = try b.gep(try b.add(buf, try b.constU64(16)), idx, 8);
        const v_idx = try b.load64(elem_ptr, 0);
        const direct_check = try b.load64(buf, 24);
        try b.ret(try b.bitXor(try b.bitXor(v_alu, v_byte), try b.bitXor(v_idx, direct_check)));
        break :blk try m.addFunction(a, try b.finish());
    };

    const countLea = struct {
        fn scan(bytes: []const u8) usize {
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var lea: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos) orelse break;
                var at: usize = pos;
                if (at < s.next and (bytes[at] & 0xf0) == 0x40) at += 1;
                if (at < s.next and bytes[at] == 0x8d) lea += 1;
                pos = s.next;
            }
            return lea;
        }
    }.scan;

    for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        try t.expectEqual(@as(usize, 0), countLea(code.functionBytes(fn_scalar_remat)));

        if (mode == .native and comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const run = try arena.getFn(
                *const fn (u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
                fn_scalar_remat,
            );
            // idx = 0 -> v_idx = x; v_alu = x ^ y; v_byte = 7; direct_check = buf[24] = y
            try t.expectEqual(@as(u64, ((100 ^ 200) ^ 7) ^ (100 ^ 200)), run(100, 200, 0));
            // idx = 2 -> v_idx = 0x2a
            try t.expectEqual(@as(u64, ((100 ^ 200) ^ 7) ^ (0x2a ^ 200)), run(100, 200, 2));
        }
    }
}

test "x86 movImmAuto encodes negative i32 constants with 7-byte sign-extended mov and vsplat uses zero/all-ones idioms" {
    const t = testing;
    const a = t.allocator;

    // 1. Direct encoding + regalloc_decode verification of `enc.movImmAuto` across i32/u32/i64 boundaries.
    const ImmCase = struct { reg: enc.Reg, val: u64, want_len: usize };
    const cases = [_]ImmCase{
        .{ .reg = .rax, .val = 0, .want_len = 5 },
        .{ .reg = .r10, .val = 0xffff_ffff, .want_len = 6 },
        .{ .reg = .rax, .val = @bitCast(@as(i64, -1)), .want_len = 7 },
        .{ .reg = .r10, .val = @bitCast(@as(i64, -65)), .want_len = 7 },
        .{ .reg = .rax, .val = @bitCast(@as(i64, math.minInt(i32))), .want_len = 7 },
        .{ .reg = .rax, .val = @bitCast(@as(i64, math.minInt(i32)) - 1), .want_len = 10 },
        .{ .reg = .r10, .val = 0x1_0000_0000, .want_len = 10 },
    };
    for (cases) |tc| {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try enc.movImmAuto(&code, a, tc.reg, tc.val);
        try t.expectEqual(tc.want_len, code.items.len);
        const dec = check.Decoder{ .code = code.items };
        const step = dec.decode(0).?;
        try t.expectEqual(@as(u32, @intCast(tc.want_len)), step.next);
        try t.expectEqual(.imm, step.kind);
        try t.expectEqual(tc.val, step.imm);
    }

    // 2. End-to-end SSA compilation + regalloc_check + live JIT execution for negative i32 constants,
    //    128-bit & 256-bit zero/all-ones vector splats (including masked sub-word constants), and direct GP splat.
    var m128: ssa.Module = .{};
    defer m128.deinit(a);

    const fn_neg_consts = blk: {
        var b = try ssa.SsaBuilder.init(a, "neg_consts", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const sel = try b.param(0);
        const c_m1 = try b.constU64(@bitCast(@as(i64, -1)));
        const c_min = try b.constU64(@bitCast(@as(i64, math.minInt(i32))));
        const c_lo = try b.constU64(@bitCast(@as(i64, math.minInt(i32)) - 1));
        const r0 = try b.select(.u64, try b.cmp(.cmp_eq, sel, try b.constU64(0)), c_m1, c_min);
        try b.ret(try b.select(.u64, try b.cmp(.cmp_eq, sel, try b.constU64(2)), c_lo, r0));
        break :blk try m128.addFunction(a, try b.finish());
    };

    const fn_splat_128 = blk: {
        var b = try ssa.SsaBuilder.init(a, "splat_128", &.{ .ptr, .u64 }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const out = try b.param(0);
        const dyn = try b.param(1);
        const s0 = try b.stackAlloc(16, 16);
        const s1 = try b.stackAlloc(16, 16);
        const s2 = try b.stackAlloc(16, 16);
        const s3 = try b.stackAlloc(16, 16);
        const s4 = try b.stackAlloc(16, 16);
        const s5 = try b.stackAlloc(16, 16);
        const s6 = try b.stackAlloc(16, 16);
        _ = try b.vector(.vsplat64, try b.constU64(0), ssa.NONE, s0);
        _ = try b.vector(.vsplat64, try b.constU64(math.maxInt(u64)), ssa.NONE, s1);
        _ = try b.vector(.vsplat32, try b.constU64(0x1234_ffff_ffff), ssa.NONE, s2);
        _ = try b.vector(.splat, try b.constU64(0xabff), ssa.NONE, s3);
        _ = try b.vector(.splat, try b.constU64(0xab00), ssa.NONE, s4);
        _ = try b.vector(.vsplat64, dyn, ssa.NONE, s5);
        _ = try b.vector(.veq_u32x4, s5, s5, s6);
        _ = try b.vector(.vstore128, s0, out, ssa.NONE);
        _ = try b.vector(.vstore128, s1, try b.add(out, try b.constU64(16)), ssa.NONE);
        _ = try b.vector(.vstore128, s2, try b.add(out, try b.constU64(32)), ssa.NONE);
        _ = try b.vector(.vstore128, s3, try b.add(out, try b.constU64(48)), ssa.NONE);
        _ = try b.vector(.vstore128, s4, try b.add(out, try b.constU64(64)), ssa.NONE);
        _ = try b.vector(.vstore128, s5, try b.add(out, try b.constU64(80)), ssa.NONE);
        _ = try b.vector(.vstore128, s6, try b.add(out, try b.constU64(96)), ssa.NONE);
        try b.ret(ssa.NONE);
        break :blk try m128.addFunction(a, try b.finish());
    };

    var m256: ssa.Module = .{};
    defer m256.deinit(a);
    const fn_splat_256 = blk: {
        var b = try ssa.SsaBuilder.init(a, "splat_256", &.{ .ptr, .u64 }, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const out = try b.param(0);
        const dyn = try b.param(1);
        const s0 = try b.stackAlloc(32, 32);
        const s1 = try b.stackAlloc(32, 32);
        const s2 = try b.stackAlloc(32, 32);
        _ = try b.vector(.vsplat64, try b.constU64(0), ssa.NONE, s0);
        _ = try b.vector(.vsplat64, try b.constU64(math.maxInt(u64)), ssa.NONE, s1);
        _ = try b.vector(.vsplat64, dyn, ssa.NONE, s2);
        _ = try b.vector(.vstore128, s0, out, ssa.NONE);
        _ = try b.vector(.vstore128, s1, try b.add(out, try b.constU64(32)), ssa.NONE);
        _ = try b.vector(.vstore128, s2, try b.add(out, try b.constU64(64)), ssa.NONE);
        try b.ret(ssa.NONE);
        var f = try b.finish();
        for (f.insts.items(.op), f.insts.items(.aux)) |op, *aux_ptr| {
            if (op == .vector) aux_ptr.* = ssa.VectorOp.decode(aux_ptr.*).?.encodeWide();
        }
        break :blk try m256.addFunction(a, f);
    };

    const hasMovAbs = struct {
        fn scan(bytes: []const u8) usize {
            const dec = check.Decoder{ .code = bytes };
            var pos: u32 = 0;
            var cnt: usize = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos) orelse break;
                if (s.next - pos == 10 and (bytes[pos] == 0x48 or bytes[pos] == 0x49) and
                    bytes[pos + 1] >= 0xb8 and bytes[pos + 1] <= 0xbf)
                {
                    cnt += 1;
                }
                pos = s.next;
            }
            return cnt;
        }
    }.scan;

    const zeros16: [16]u8 = @splat(0);
    const ones48: [48]u8 = @splat(0xff);
    const zeros32: [32]u8 = @splat(0);
    const ones32: [32]u8 = @splat(0xff);

    for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code_sse = try compileModuleFor(a, &m128, mode, .{});
        defer code_sse.deinit(a);
        // Only `c_lo` (`minInt(i32) - 1`) should emit a 10-byte `movabs` in `fn_neg_consts`; `c_m1` and `c_min` use 7-byte `c7`.
        try t.expectEqual(@as(usize, 1), hasMovAbs(code_sse.functionBytes(fn_neg_consts)));
        try t.expectEqual(@as(usize, 0), hasMovAbs(code_sse.functionBytes(fn_splat_128)));

        var code_avx2 = try compileModuleFor(a, &m256, mode, .{ .avx = true, .avx2 = true });
        defer code_avx2.deinit(a);
        try t.expectEqual(@as(usize, 0), hasMovAbs(code_avx2.functionBytes(fn_splat_256)));

        if (mode == .native and comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code_sse);
            defer arena.deinit();
            const runNeg = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, fn_neg_consts);
            try t.expectEqual(@as(u64, @bitCast(@as(i64, -1))), runNeg(0));
            try t.expectEqual(@as(u64, @bitCast(@as(i64, math.minInt(i32)))), runNeg(1));
            try t.expectEqual(@as(u64, @bitCast(@as(i64, math.minInt(i32)) - 1)), runNeg(2));

            const runSplat128 = try arena.getFn(
                *const fn (*[112]u8, u64) callconv(.{ .x86_64_sysv = .{} }) void,
                fn_splat_128,
            );
            var buf128: [112]u8 = @splat(0x55);
            runSplat128(&buf128, 0x0123_4567_89ab_cdef);
            try t.expectEqualSlices(u8, &zeros16, buf128[0..16]);
            try t.expectEqualSlices(u8, &ones48, buf128[16..64]);
            try t.expectEqualSlices(u8, &zeros16, buf128[64..80]);
            try t.expectEqual(@as(u64, 0x0123_4567_89ab_cdef), mem.readInt(u64, buf128[80..88], .little));
            try t.expectEqual(@as(u64, 0x0123_4567_89ab_cdef), mem.readInt(u64, buf128[88..96], .little));
            try t.expectEqualSlices(u8, ones48[0..16], buf128[96..112]);

            if (CpuFeatures.native().avx2) {
                var arena2 = try @import("jit.zig").JitArena.load(a, &code_avx2);
                defer arena2.deinit();
                const runSplat256 = try arena2.getFn(
                    *const fn (*[96]u8, u64) callconv(.{ .x86_64_sysv = .{} }) void,
                    fn_splat_256,
                );
                var buf256: [96]u8 = @splat(0x55);
                runSplat256(&buf256, 0xfedc_ba98_7654_3210);
                try t.expectEqualSlices(u8, &zeros32, buf256[0..32]);
                try t.expectEqualSlices(u8, &ones32, buf256[32..64]);
                for (0..4) |lane| {
                    try t.expectEqual(
                        @as(u64, 0xfedc_ba98_7654_3210),
                        mem.readInt(u64, buf256[64 + lane * 8 ..][0..8], .little),
                    );
                }
            }
        }
    }
}
