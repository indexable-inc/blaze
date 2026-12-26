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
const lang = std.lang;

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
    OutOfMemory,
};

const image = @import("x86_64/module.zig");
pub const CompiledModule = image.CompiledModule;
pub const GlobalPatch = common.GlobalPatch;
pub const ExternPatch = common.ExternPatch;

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
    } else if (off <= math.maxInt(i32) and c.loc[x.lhs].tag == .reg) {
        base = reg(c.loc[x.lhs]);
        disp = @intCast(off);
    } else if (c.f.insts.items(.op)[x.lhs] == .stack_alloc and
        c.loc[x.lhs].tag == .stack_obj and
        width != 0 and
        width <= 8 and
        off <= c.f.insts.items(.lhs)[x.lhs] and
        width <= c.f.insts.items(.lhs)[x.lhs] - off and
        off <= @as(u32, math.maxInt(i32)) - c.loc[x.lhs].val)
    {
        base = .rsp;
        disp = @intCast(c.loc[x.lhs].val + off);
    } else {
        try c.read(x.lhs, base);
        // x86 sign-extends disp32, while SSA offsets are unsigned.
        if (off > math.maxInt(i32)) {
            try enc.movImm32(b, a, .r11, off);
            try enc.addReg64(b, a, base, .r11);
        } else disp = @intCast(off);
    }
    // Narrow `.u16` results of wider loads stay in rax so the trailing `scalar.narrow` runs.
    const direct_load = !c.strict and c.loc[i].tag == .reg and (x.ty != .u16 or x.op == .load8 or x.op == .load16);
    const target: Reg = if (store)
        (if (!c.strict and c.loc[x.rhs].tag == .reg) reg(c.loc[x.rhs]) else blk: {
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

const scalar = @import("x86_64/scalar.zig");
const mir = @import("mfunc.zig");
const selection = @import("selection.zig");

fn arithmetic(f: *const ssa.Function, i: u32) ?mir.Inst {
    if (selection.alu(f.insts.items(.op)[i])) |op| {
        return .{ .op = op, .lhs = .of(f.insts.items(.lhs)[i]), .rhs = .of(f.insts.items(.rhs)[i]) };
    }
    return selection.float(f, i);
}

fn selectScalar(a: Allocator, f: *const ssa.Function) !mir.MFunc {
    var m = try mir.MFunc.init(a, f.blocks.items);
    m.begin(0, @intCast(f.insts.len));
    for (f.blocks.items) |block| {
        var i = block.inst_start + 1;
        while (i < block.inst_end) : (i += 1) {
            if (arithmetic(f, i)) |row| m.set(i, row);
        }
    }
    return m;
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

fn emitAlu(c: *Lower, row: mir.Inst, dst: Loc, ty: ssa.IrType) CodegenError!Reg {
    var lhs = row.lhs.id();
    var rhs = row.rhs.id();
    const commutative = row.op != .sub;
    const direct = !c.strict and ty != .u16;
    // Native group-1 arithmetic sign extends its immediate. Keep SFI's
    // existing register-only encoding and explicit stack addresses.
    var imm: ?i32 = if (!c.strict and c.loc[lhs].tag != .stack_obj) imm32(c.f, rhs) else null;
    if (direct and imm == null and commutative and c.loc[rhs].tag != .stack_obj) {
        if (imm32(c.f, lhs)) |v| {
            mem.swap(u32, &lhs, &rhs);
            imm = v;
        }
    }
    if (direct and imm == null and commutative and dst.tag == .reg and
        c.loc[rhs].tag == .reg and c.loc[rhs].val == dst.val and
        !(c.loc[lhs].tag == .reg and c.loc[lhs].val == dst.val))
    {
        mem.swap(u32, &lhs, &rhs);
    }
    const lhs_loc = c.loc[lhs];
    const rhs_loc = c.loc[rhs];
    const aliases_rhs = imm == null and dst.tag == .reg and rhs_loc.tag == .reg and rhs_loc.val == dst.val and
        !(lhs_loc.tag == .reg and lhs_loc.val == dst.val);
    const target: Reg = if (direct and dst.tag == .reg and !aliases_rhs) reg(dst) else .rax;
    if (imm) |v| {
        if (direct and lhs_loc.tag == .reg and reg(lhs_loc) != target) {
            if (row.op == .add) {
                try enc.leaBase64(c.b, c.a, target, reg(lhs_loc), v);
                return target;
            }
            if (row.op == .sub and v != math.minInt(i32)) {
                try enc.leaBase64(c.b, c.a, target, reg(lhs_loc), -v);
                return target;
            }
        }
        try c.read(lhs, target);
        switch (row.op) {
            inline .add, .sub, .and_, .orr, .eor => |op| try @field(enc, aluPrefix(op) ++ "Imm64")(c.b, c.a, target, v),
            else => unreachable,
        }
        return target;
    }
    try c.read(lhs, target);
    // `xor r, r` decodes as an immediate zero rather than reading `r`.
    const rhs_reg: Reg = if (!c.strict and rhs_loc.tag == .reg and (row.op != .eor or reg(rhs_loc) != target))
        reg(rhs_loc)
    else blk: {
        try c.read(rhs, .r10);
        break :blk .r10;
    };
    switch (row.op) {
        inline .add, .sub, .and_, .orr, .eor => |op| try @field(enc, aluPrefix(op) ++ "Reg64")(
            c.b,
            c.a,
            target,
            rhs_reg,
        ),
        else => unreachable,
    }
    return target;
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

fn emitCompare(c: *Lower, x: ssa.Inst) CodegenError!Cond {
    const cc = condition(x.op).?;
    if (c.strict or c.f.insts.items(.ty)[x.lhs] == .u16) {
        try c.read(x.lhs, .rax);
        try c.read(x.rhs, .r10);
        try scalar.signed(c, x);
        try enc.cmpReg64(c.b, c.a, .rax, .r10);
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
    const l = try c.regOr(x.lhs, .rax);
    const r = try c.regOr(x.rhs, .r10);
    try enc.cmpReg64(c.b, c.a, l, r);
    return cc;
}

fn emitShift(c: *Lower, i: usize, x: ssa.Inst) CodegenError!Reg {
    const a = c.a;
    const b = c.b;
    const dst = c.loc[i];
    // `scalar.signed` sign-extends a `.u16` left operand in rax, even when the shift result is wider.
    const needs_sext = x.op == .asr and c.f.insts.items(.ty)[x.lhs] == .u16;
    const target: Reg = if (!c.strict and x.ty != .u16 and !needs_sext and dst.tag == .reg) reg(dst) else .rax;
    const mask: u8 = if (x.ty == .u16) 15 else 63;
    assert(x.op != .ror32 or x.ty == .u64);
    assert(!needs_sext or target == .rax);
    if (c.f.insts.items(.op)[x.rhs] == .const_u64) {
        try c.read(x.lhs, target);
        if (x.op == .asr) try scalar.signed(c, x);
        const k: u8 = @intCast(c.f.constValueAt(x.rhs) & mask);
        // A rotation of the low half still clears the other.
        if (k == 0 and x.op != .ror32) return target;
        switch (x.op) {
            .shl => try enc.shlImm64(b, a, target, k),
            .lsr => try enc.shrImm64(b, a, target, k),
            .asr => try enc.sarImm64(b, a, target, k),
            .ror => try enc.rorImm64(b, a, target, k),
            .ror32 => try enc.rorImm32(b, a, target, k),
            else => unreachable,
        }
        return target;
    }
    if (!c.strict) {
        // Read the shift count into rcx first so writing `target` cannot overwrite it.
        try c.read(x.rhs, .rcx);
        try c.read(x.lhs, target);
        if (x.op == .asr) try scalar.signed(c, x);
        if (mask == 15) try enc.andImm64(b, a, .rcx, 15);
        switch (x.op) {
            .shl => try enc.shlCl64(b, a, target),
            .lsr => try enc.shrCl64(b, a, target),
            .asr => try enc.sarCl64(b, a, target),
            .ror => try enc.rorCl64(b, a, target),
            .ror32 => try enc.rorCl32(b, a, target),
            else => unreachable,
        }
        return target;
    }
    try c.read(x.lhs, .rax);
    if (x.op == .asr) try scalar.signed(c, x);
    try c.read(x.rhs, .r10);
    // Each stage skips precisely one four-byte REX.W C1 instruction.
    for ([_]u8{ 1, 2, 4, 8, 16, 32 }) |bit| {
        try enc.movReg64(b, a, .r11, .r10);
        try enc.andImm64(b, a, .r11, bit);
        try enc.testReg64(b, a, .r11, .r11);
        try enc.jccRel8(b, a, .e, 4);
        switch (x.op) {
            .shl => try enc.shlImm64(b, a, .rax, bit),
            .lsr => try enc.shrImm64(b, a, .rax, bit),
            .asr => try enc.sarImm64(b, a, .rax, bit),
            else => unreachable,
        }
    }
    return .rax;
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
        .shl, .lsr, .asr => return emitShift(c, i, x),
        .ror, .ror32 => return if (c.strict) error.UnsupportedOp else emitShift(c, i, x),
        .mul, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .select, .gep => {},
        .udiv, .sdiv, .urem, .umulh, .smulh => if (c.strict) return error.UnsupportedOp,
        else => return error.UnsupportedOp,
    }
    const dst = c.loc[i];
    const direct = !c.strict and x.ty != .u16;
    if (x.op == .mul and direct) {
        var lhs = x.lhs;
        var rhs = x.rhs;
        if (dst.tag == .reg and c.loc[rhs].tag == .reg and c.loc[rhs].val == dst.val and
            !(c.loc[lhs].tag == .reg and c.loc[lhs].val == dst.val))
        {
            mem.swap(u32, &lhs, &rhs);
        }
        const target: Reg = if (dst.tag == .reg) reg(dst) else .rax;
        try c.read(lhs, target);
        const rhs_reg = try c.regOr(rhs, .r10);
        try enc.imulReg64(b, a, target, rhs_reg);
        return target;
    }
    if (condition(x.op) != null and !c.strict) {
        const cc = try emitCompare(c, x);
        const target: Reg = if (dst.tag == .reg and x.ty != .u16) reg(dst) else .rax;
        try enc.movImm32(b, a, target, 1);
        const skip = try enc.forward(c, cc);
        try enc.movImm32(b, a, target, 0);
        enc.bind(c, skip);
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
    if (before.len < 3) return false;
    const last = before[before.len - 3 ..];
    if (last[1] == 0xFF) return last[2] == 0x15 or last[2] == 0x25;
    return last[0] & 0xF8 == 0x48 and last[1] == 0x8B and last[2] & 0xC7 == 0x05;
}

const BitCount = @import("../ir/opt.zig").BitCount;
/// What an instruction becomes that is not what its operation says.
const Scan = union(enum) { ordinary, dead, count: BitCount.Count, swap: struct { wide: bool, src: u32 } };

pub const CpuFeatures = @import("../cpu_features.zig").CpuFeatures;

/// Finds bit counts answered by BSF/BSR (baseline), POPCNT/TZCNT/LZCNT (when `cpu` has them), and BSWAP.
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
                .{ .swap = .{ .wide = true, .src = src } }
            else if (p.reverseBytes(@intCast(i), u32)) |src|
                .{ .swap = .{ .wide = false, .src = src } }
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

/// Leaves the count in rax. Uses POPCNT/TZCNT/LZCNT when `c.cpu` has them; otherwise falls back to BSF/BSR + CMOVE.
fn emitCount(c: *Lower, x: BitCount.Count) CodegenError!void {
    const b = c.b;
    const a = c.a;
    const width: u8 = if (x.wide) 64 else 32;
    try c.read(x.src, .rax);
    if (directCount(c.cpu, x)) {
        const op: u8 = switch (x.kind) {
            .ones => 0xb8,
            .trailing => 0xbc,
            .leading => 0xbd,
        };
        try b.append(a, 0xf3);
        if (x.wide) try b.append(a, 0x48);
        return b.appendSlice(a, &.{ 0x0f, op, 0xc0 });
    }
    const last = x.kind == .trailing;
    try enc.movImm32(b, a, .r10, countOfZero(x));
    if (x.wide) try b.append(a, 0x48);
    try b.appendSlice(a, &.{ 0x0f, if (last) 0xbc else 0xbd, 0xc0 }); // bsf/bsr rax,rax
    try b.appendSlice(a, &.{ if (x.wide) 0x49 else 0x41, 0x0f, 0x44, 0xc2 }); // cmove rax,r10
    if (!last) try enc.xorImm64(b, a, .rax, width - 1);
}

const Bytes = ArrayListUnmanaged(u8);
const Relocation = image.Relocation;
const patch = image.patch;

fn compileFunction(
    a: Allocator,
    f: *const ssa.Function,
    mode: CodegenMode,
    cpu: CpuFeatures,
    result: *image.FunctionCode,
    trace: ?*@import("../ir/explain.zig").Trace,
) CodegenError!u32 {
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
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const vector_homes = @import("vector_homes.zig");
    const x86_vecs = @import("x86_64/vector_registers.zig");
    const opt = @import("../ir/opt.zig");
    const fn_target = f.convention.target(if (mode == .native_windows) .win64 else .sysv);
    const vec_bank = if (fn_target == .win64) x86_vecs.win64 else x86_vecs.sysv;
    var homes = try vector_homes.lower(scratch.allocator(), f);
    if (homes) |*h| {
        if (!mode.isSfi() and opt.passes.runs(.late_constants)) {
            if (try vector_homes.constants(scratch.allocator(), scratch.allocator(), h, &.{})) |moved| h.* = moved;
        }
        if (!mode.isSfi() and opt.passes.runs(.vector_splits)) {
            if (try vector_homes.splitFor(vec_bank, scratch.allocator(), scratch.allocator(), h, &.{})) |parted| {
                h.* = parted;
            }
        }
    }
    var c = Lower{
        .a = a,
        .tmp = scratch.allocator(),
        .b = &result.bytes,
        .f = if (homes) |*h| h else f,
        .mode = mode,
        .cpu = if (mode.isSfi()) .{} else cpu,
        .strict = mode.isSfi(),
        .refs = &result.refs,
        .landings = &result.landings,
    };
    var lowered: ?ssa.Function = null;
    if (!c.strict) {
        try @import("rotations.zig").lower(c.tmp, c.f, &lowered);
        try @import("low_parts.zig").lower(c.tmp, c.f, &lowered);
        c.counts = try countBits(c.tmp, c.f, &lowered, c.cpu);
    }
    if (lowered) |*l| c.f = l;
    if (trace) |t| if (homes != null or lowered != null) try t.lower(c.f);
    try c.run(trace);
    if (!c.strict) result.unwinding = c.unwinding();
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

pub fn compileStored(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
    store: ?*@import("native_store.zig").Store,
) CodegenError!CompiledModule {
    try regalloc_check.signatures(m);
    return image.compile(a, m, mode, cpu, compileFunction, store);
}

const common = @import("common.zig");
const Loc = common.Loc;
const tables = @import("unwind_tables.zig");

fn ArchConfig(comptime win: bool) type {
    return struct {
        pub const CodegenMode = @import("x86_64.zig").CodegenMode;
        pub const CodegenError = @import("x86_64.zig").CodegenError;
        pub const MAX_PARAMS = math.maxInt(u8);
        const row = ssa.convention.of(if (win) .win64 else .sysv);
        pub const LINK_REGISTER = false;
        pub const THREAD_LOST: ?u16 = null;

        pub fn vectorKeepsWords(op: ?ssa.VectorOp) bool {
            return if (op) |x| x != .cas128 else false;
        }

        pub fn savedVector(_: u5) bool {
            return false;
        }

        pub const REMAT_CONSTANTS = true;

        pub fn canFoldConst(func: *const ssa.Function, c: ssa.ValueId, user: u32, is_rhs: bool) bool {
            const val = func.constValueAt(c);
            const x = func.insts.get(user);
            const fits_i32 = math.cast(i32, @as(i64, @bitCast(val))) != null;
            const inst_ops = func.insts.items(.op);
            return switch (x.op) {
                .add, .bit_and, .bit_or, .bit_xor => blk: {
                    const other = inst_ops[if (is_rhs) x.lhs else x.rhs];
                    break :blk fits_i32 and
                        other != .stack_alloc and
                        other != .argument_area and
                        (is_rhs or (x.ty != .u16 and other != .const_u64));
                },
                .sub => is_rhs and fits_i32 and inst_ops[x.lhs] != .stack_alloc and inst_ops[x.lhs] != .argument_area,
                .shl, .lsr, .asr, .ror, .ror32 => is_rhs,
                .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => fits_i32 and
                    func.insts.items(.ty)[x.lhs] != .u16 and
                    (is_rhs or inst_ops[x.rhs] != .const_u64),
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

        /// The code around a call does not do it yet.
        pub const SAVES = false;
        pub const NATIVE_CALLER_REGS = CALLER_REGS;
        pub const MAX_FRAME = math.maxInt(u24);

        pub fn guardedFrame(_: @This().CodegenMode) bool {
            return false;
        }

        pub fn validAlignment(al: u32) bool {
            return al <= 4096 and math.isPowerOfTwo(al);
        }

        pub const MAX_REGS = 16;
        pub const ARG_REGS: []const u5 = row.gp;
        // rax, r10, r11 are scratch. Shifts and division own rcx and rdx.
        pub const CALLER_REGS: []const u5 = if (win) &.{ 8, 9 } else &.{ 7, 6, 8, 9 };
        // Indexed sandbox accesses use r15 even in native mode.
        pub const CALLEE_REGS_NATIVE: []const u5 = &.{ 3, 12, 13, 14 };
        pub const CALLEE_REGS_SFI: []const u5 = &.{};
        comptime {
            const saved = ssa.convention.set(CALLEE_REGS_NATIVE);
            if (saved & row.clobbers.gp != 0 or ssa.convention.set(CALLER_REGS) & ~row.clobbers.gp != 0) {
                @compileError("allocator register sets disagree with the calling convention");
            }
        }
    };
}

const Config = ArchConfig(false);
const Win = ArchConfig(true);

fn register(r: Reg) Loc {
    return .{ .tag = .reg, .val = @backingInt(r) };
}

fn reg(loc: Loc) Reg {
    return @fromBackingInt(@intCast(loc.val));
}

const check = @import("x86_64/regalloc_decode.zig");
const Edge = check.Emitted.Edge;
const Lower = struct {
    a: Allocator,
    tmp: Allocator,
    b: *Bytes,
    f: *const ssa.Function,
    strict: bool,
    mode: CodegenMode,
    cpu: CpuFeatures = .{},
    use_count: []const u32 = &.{},
    counts: []Scan = &.{},
    /// Of the first saved register from RBP, which realigning SP leaves where the unwinder finds it.
    save_base: i32 = 0,
    vector_base: u32 = 0,
    register_save: ?usize = null,
    has_syscall: bool = false,
    refs: *ArrayListUnmanaged(Relocation),
    landings: *ArrayListUnmanaged(common.Landing),
    loc: []const Loc = &.{},
    edges: ArrayListUnmanaged(Edge) = .empty,
    frame: i32 = 0,
    alignment: u32 = 16,
    saves: []const u5 = &.{},
    /// Vector registers that the caller keeps and that some call here or allocated home may change.
    vector_saves: u16 = 0,
    /// Promoted 128-bit stack slots kept in XMM registers (`xmm4..xmm15`), indexed by SSA value ID.
    vec_regs: []const u5 = &.{},
    fuel: bool = false,

    pub fn vecReg(c: *const Lower, v: u32) ?u4 {
        if (v >= c.vec_regs.len) return null;
        const r = c.vec_regs[v];
        return if (r == 0) null else @intCast(r);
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

    /// Only a fallback BSF/BSR count reads a constant that is no operand of its value.
    fn ownConstant(c: *const Lower, i: usize) ?u64 {
        if (c.counts.len != 0 and c.counts[i] == .count and !directCount(c.cpu, c.counts[i].count)) {
            return countOfZero(c.counts[i].count);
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
            .call, .call_indirect => if (c.strict) return error.DirectCallForbiddenInSfi,
            .syscall => {
                if (c.strict) return error.SyscallForbiddenInSfi;
                const aux = c.f.insts.items(.aux)[i];
                if (aux != ssa.SMULH and ssa.Neon.decode(aux) == null) c.has_syscall = true;
            },
            .const_u64 => if (c.f.insts.items(.ty)[i] == .u16 and c.f.constValueAt(i) > 0xffff) {
                return error.UnsupportedOp;
            },
            .global_addr, .extern_addr, .thread_addr, .vector => if (c.strict) return error.UnconfinedMemForbiddenInSfi,
            else => {},
        };
        return if (c.target() == .win64) c.allocate(Win) else c.allocate(Config);
    }

    fn allocate(c: *Lower, comptime Arch: type) !void {
        const ra = @import("regalloc.zig").For(Arch);
        const allocation = try c.tmp.create(ra.Allocation);
        const kind: CodegenMode = if (c.strict) .sfi_x86_64_v1_strict else .native;
        const split = try @import("splits.zig").For(ra).run(c.tmp, c.f, kind, &.{});
        if (split.map.len != 0) try c.follow(split.plan.func, split.map);
        allocation.* = try ra.settle(c.tmp, split.plan, kind);
        if (!c.strict) {
            const vector_homes = @import("vector_homes.zig");
            const x86_vecs = @import("x86_64/vector_registers.zig");
            const vec_bank = if (c.target() == .win64) x86_vecs.win64 else x86_vecs.sysv;
            const given = try vector_homes.registersFor(
                vec_bank,
                c.tmp,
                c.f,
                allocation.use_count,
                split.plan.often,
            );
            c.vec_regs = given.registers;
            if (given.registers.len != 0) try allocation.leaveOut(c.f, given.registers, 0);
        }
        // Home space precedes outgoing stack arguments. A SysV call or a syscall may change
        // registers that a Win64 function keeps for its caller.
        var home: u32 = 0;
        var lost: struct { gp: u32, fp: u32 } = if (c.has_syscall)
            .{ .gp = ssa.convention.of(.sysv).clobbers.gp, .fp = 0 }
        else
            .{ .gp = 0, .fp = 0 };
        for (c.vec_regs) |r| {
            if (r != 0) lost.fp |= @as(u32, 1) << r;
        }
        for (c.f.insts.items(.op), 0..) |op, i| {
            if (op == .call or op == .call_indirect) {
                const callee = c.callRow(i);
                home = @max(home, callee.shadow);
                lost.gp |= callee.clobbers.gp;
                lost.fp |= callee.clobbers.fp;
            }
        }
        lost.gp &= ~c.row().clobbers.gp;
        lost.fp &= ~c.row().clobbers.fp;
        var extra = home;
        while (lost.gp != 0) : (lost.gp &= lost.gp - 1) {
            allocation.saved_callee[allocation.saved_callee_len] = @intCast(@ctz(lost.gp));
            allocation.saved_callee_len += 1;
            extra += 8;
        }
        extra = mem.alignForward(u32, extra, 16) + @as(u32, @popCount(lost.fp)) * 16;
        c.vector_saves = @intCast(lost.fp);
        // The allocator aligns objects relative to the first local. Align
        // that origin too, after outgoing arguments and saved registers.
        if (c.alignment > 16) {
            for (allocation.locs) |loc| {
                if (loc.tag == .stack_obj) {
                    const origin = loc.val + extra;
                    extra += mem.alignForward(u32, origin, c.alignment) - origin;
                    break;
                }
            }
        }
        // Only the top of the frame lies at a known distance from RBP once SP is realigned.
        const saves = @as(u32, @intCast(allocation.saved_callee_len)) * 8;
        const top: u32 = if (c.alignment > 16) mem.alignForward(u32, saves, 16) else 0;
        const frame = allocation.frame_size + extra + top;
        if (frame > Config.MAX_FRAME) return error.FrameTooLarge;
        if (extra != 0) {
            for (allocation.locs) |*loc| {
                if (loc.tag == .spill or loc.tag == .stack_obj) loc.val += extra;
            }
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
        c.save_base = @as(
            i32,
            @intCast(if (top != 0) frame - top else home + allocation.outgoing_bytes),
        ) - @as(i32, @intCast(frame));
        c.vector_base = home + allocation.outgoing_bytes + saves;
        c.use_count = allocation.use_count;
        c.loc = allocation.locs;
        c.saves = allocation.saved_callee[0..allocation.saved_callee_len];
        c.frame = @intCast(frame);
    }

    /// Goes on with `f`, where instruction `i` of the old function is `map[i]`.
    fn follow(c: *Lower, f: *const ssa.Function, map: []const u32) !void {
        if (c.register_save) |i| c.register_save = map[i];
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
        return c.save_base + @as(i32, @intCast(j * 8));
    }

    /// Where the prologue leaves what the caller needs back. The system's unwinder keeps no vector registers.
    fn unwinding(c: *const Lower) ?tables.Frame {
        for (c.f.insts.items(.op)) |op| {
            if (op == .call or op == .call_indirect) break;
        } else return null;
        const link = 16;
        const numbers = [16]u8{ 0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15 };
        var f: tables.Frame = .{ .base = numbers[@backingInt(Reg.rbp)], .size = link };
        f.save(f.base, 0);
        for (c.saves, 0..) |r, j| f.keep(numbers[r], @intCast(link - c.saved(j)));
        return f;
    }

    pub fn read(c: *Lower, v: u32, r: Reg) !void {
        try c.emitMove(register(r), c.loc[v]);
    }

    fn regOr(c: *Lower, v: u32, scratch: Reg) CodegenError!Reg {
        if (!c.strict and c.loc[v].tag == .reg) return reg(c.loc[v]);
        try c.read(v, scratch);
        return scratch;
    }

    pub fn emitMove(c: *Lower, dst: Loc, src: Loc) CodegenError!void {
        if (dst.tag == .none or (dst.tag == src.tag and dst.val == src.val)) return;
        assert(dst.tag != .remat);
        const r: Reg = if (dst.tag == .reg) reg(dst) else if (src.tag == .reg) reg(src) else .r10;
        switch (src.tag) {
            .reg => if (reg(src) != r) try enc.movReg64(c.b, c.a, r, reg(src)),
            .spill, .stack_obj => {
                // Realigning SP leaves the caller's frame at a fixed distance
                // from RBP only.
                const caller = c.alignment > 16 and src.val >= @as(u32, @intCast(c.frame));
                const base: Reg = if (caller) .rbp else .rsp;
                const disp = @as(i32, @intCast(src.val)) - if (caller) c.frame else 0;
                if (src.tag == .spill) {
                    try enc.loadBase64(c.b, c.a, r, base, disp);
                } else {
                    if (c.strict) return error.UnconfinedMemForbiddenInSfi;
                    try enc.leaBase64(c.b, c.a, r, base, disp);
                }
            },
            .remat => {
                const v = c.f.constValueAt(src.val);
                assert(c.f.insts.items(.ty)[src.val] != .u16 or v <= 0xffff);
                if (v == 0) try enc.xorReg32(c.b, c.a, r, r) else try enc.movImmAuto(c.b, c.a, r, v);
            },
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
        for (c.saves, 0..) |r, j| try enc.loadBase64(c.b, c.a, @fromBackingInt(@intCast(r)), .rbp, c.saved(j));
        try c.vectors(enc.loadRspXmm);
        if (c.alignment > 16) {
            try enc.movReg64(c.b, c.a, .rsp, .rbp);
        } else if (c.frame != 0) {
            try enc.addImm64(c.b, c.a, .rsp, c.frame);
        }
        if (!c.strict) try enc.popReg(c.b, c.a, .rbp);
    }

    fn vectors(c: *Lower, comptime move: anytype) !void {
        var at = c.vector_base;
        var left = c.vector_saves;
        while (left != 0) : (left &= left - 1) {
            try move(c.b, c.a, @intCast(@ctz(left)), @intCast(at));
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

    fn run(lowering: *Lower, trace: ?*@import("../ir/explain.zig").Trace) !void {
        const whole = lowering.f;
        try lowering.plan();
        if (trace) |t| if (t.enabled and lowering.f != whole) try t.lower(lowering.f);
        const machine: mir.MFunc = if (lowering.strict) .{} else try selectScalar(lowering.tmp, lowering.f);
        try BitCount.prune(lowering.tmp, lowering.f, lowering.counts, lowering.use_count);
        const machine_code = lowering.b;
        const a = lowering.a;
        if (!lowering.strict) {
            try enc.pushReg(machine_code, a, .rbp);
            try enc.movReg64(machine_code, a, .rbp, .rsp);
        }
        // Grow the Win64 stack one guard page at a time without __chkstk.
        var remaining = lowering.frame;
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
        for (lowering.saves, 0..) |r, j| {
            try enc.storeBase64(machine_code, a, @fromBackingInt(@intCast(r)), .rbp, lowering.saved(j));
        }
        try lowering.vectors(enc.storeRspXmm);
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
                    try enc.storeRspXmm(
                        machine_code,
                        a,
                        @intCast(r),
                        @intCast(slot.val + lowering.row().savedGp() + j * 16),
                    );
                }
            }
        }
        try scalar.parameters(lowering, lowering.row());
        if (lowering.f.ret_type.isVector() or (lowering.strict and lowering.f.ret_type.isFloat())) {
            return error.UnsupportedOp;
        }
        const starts = try lowering.tmp.alloc(usize, lowering.f.blocks.items.len);
        var marks: ArrayListUnmanaged(check.Mark) = .empty;
        for (lowering.f.blocks.items, 0..) |blk, block_id| {
            starts[block_id] = machine_code.items.len;
            var fused: ?Cond = null;
            for (blk.inst_start..blk.inst_end) |inst_index| {
                const ssa_inst = lowering.f.insts.get(inst_index);
                // The `ret` of a tail call is the jump of its call, and the check reads both as one.
                if (check.on and
                    fused == null and
                    ssa_inst.op != .block and
                    !(ssa_inst.op == .ret and ssa_inst.rhs == ssa.TAIL))
                {
                    try marks.append(lowering.tmp, .{
                        .inst = @intCast(inst_index),
                        .pos = @intCast(machine_code.items.len),
                        .own = lowering.ownConstant(inst_index),
                    });
                }
                if (lowering.counts.len != 0) switch (lowering.counts[inst_index]) {
                    .ordinary => {},
                    .dead => continue,
                    .count => |scan| {
                        try emitCount(lowering, scan);
                        try lowering.emitMove(lowering.loc[inst_index], register(.rax));
                        continue;
                    },
                    .swap => |word| {
                        try lowering.read(word.src, .rax);
                        try machine_code.appendSlice(a, if (word.wide) "\x48\x0f\xc8" else "\x0f\xc8"); // bswap
                        try lowering.emitMove(lowering.loc[inst_index], register(.rax));
                        continue;
                    },
                };
                if (ssa_inst.ty.isVector() or (lowering.strict and (ssa_inst.ty == .u16 or ssa_inst.ty.isFloat()))) {
                    return error.UnsupportedOp;
                }
                if (!lowering.strict and
                    lowering.use_count[inst_index] == 1 and
                    inst_index + 1 < blk.inst_end and
                    lowering.f.insts.items(.op)[inst_index + 1] == .branch and
                    lowering.f.insts.items(.lhs)[inst_index + 1] == inst_index)
                {
                    if (condition(ssa_inst.op) != null) {
                        fused = try emitCompare(lowering, ssa_inst);
                        continue;
                    }
                    fused = try floats.compare(lowering, ssa_inst);
                    if (fused != null) continue;
                }
                if (!lowering.strict and ssa_inst.op == .const_u64) {
                    const dst = lowering.loc[inst_index];
                    if (dst.tag != .none and dst.tag != .remat) {
                        try lowering.emitMove(dst, .{ .tag = .remat, .val = @intCast(inst_index) });
                    }
                    continue;
                }
                // From a slot into its register, and not by way of rax. A copy of 16 bits may have to cut.
                if (ssa_inst.op == .copy and ssa_inst.ty != .u16) {
                    if (lowering.loc[inst_index].tag != .none) {
                        try lowering.emitMove(lowering.loc[inst_index], lowering.loc[ssa_inst.lhs]);
                    }
                    continue;
                }
                const selected = if (lowering.strict)
                    arithmetic(lowering.f, @intCast(inst_index)) orelse mir.Inst{ .op = .expand }
                else
                    machine.get(@intCast(inst_index));
                var result: Reg = .rax;
                if (selected.op == .fp) {
                    if (lowering.strict) return error.UnsupportedOp;
                    try floats.arithmetic(lowering, selected);
                } else if (selected.op != .expand) {
                    result = try emitAlu(lowering, selected, lowering.loc[inst_index], ssa_inst.ty);
                } else switch (ssa_inst.op) {
                    .block, .param, .nop, .argument_area, .stack_alloc, .phi => continue,
                    .jump => try lowering.edge(block_id, ssa_inst.aux),
                    .unwind => {
                        if (lowering.strict) return error.UnsupportedOp;
                        try lowering.carry(block_id, ssa_inst.aux);
                        // A landing pad costs a returning call nothing.
                        if (ssa_inst.aux != block_id + 1) try lowering.hop(ssa_inst.aux);
                    },
                    // The unwinder put it in rax, where a result is stored from below.
                    .caught => {},
                    .branch => {
                        var unordered_false: ?usize = null;
                        if (fused) |cc| {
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
                            fused = null;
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
                            continue;
                        }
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
                                    try machine_code.appendSlice(a, "\x66\x48\x0f\x6e\xca\x66\x0f\x6c\xc1");
                                }
                            }
                        } else if (ssa_inst.lhs != ssa.NONE) try lowering.read(ssa_inst.lhs, .rax);
                        if (lowering.f.ret_type.isFloat()) try scalar.toXmm(lowering, 0, lowering.f.ret_type);
                        try lowering.finish();
                    },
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
                    => if (lowering.strict) return error.UnsupportedOp else try floats.emit(lowering, ssa_inst),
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
                    .memchr,
                    => if (lowering.strict)
                        return error.UnconfinedMemForbiddenInSfi
                    else
                        try ops.emit(lowering, ssa_inst),
                    .fn_ptr, .str_ptr, .global_addr, .extern_addr => {
                        if (lowering.strict) return error.UnsupportedOp;
                        // The address of an import is in a slot that the loader or the JIT fills.
                        if (ssa_inst.op == .extern_addr) {
                            try enc.loadRipRel32(machine_code, a, .rax, 0);
                        } else {
                            try enc.leaRipRel32(machine_code, a, .rax, 0);
                        }
                        const code_offset = math.cast(u32, machine_code.items.len) orelse return error.RipOutOfRange;
                        try lowering.refs.append(a, switch (ssa_inst.op) {
                            .global_addr => .{ .global = .{
                                .word_idx = code_offset - 4,
                                .target = .{ .global = ssa_inst.lhs },
                                .rd = 0,
                            } },
                            .extern_addr => .{ .external = .{
                                .word_idx = code_offset - 4,
                                .sym_id = ssa_inst.lhs,
                                .rd = 0,
                            } },
                            .str_ptr => .{ .data = .{
                                .word_idx = code_offset - 4,
                                .rodata_offset = ssa_inst.lhs,
                                .rd = 0,
                            } },
                            .fn_ptr => .{ .function = .{
                                .word_idx = code_offset - 4,
                                .target_fn = ssa_inst.aux,
                                .rd = 0,
                            } },
                            else => unreachable,
                        });
                    },
                    .thread_addr => {
                        if (lowering.strict) return error.UnsupportedOp;
                        const code_offset = math.cast(u32, machine_code.items.len) orelse return error.RipOutOfRange;
                        try machine_code.appendNTimes(a, 0x90, image.thread_site); // NOP
                        try lowering.refs.append(a, .{ .global = .{
                            .word_idx = code_offset,
                            .target = .{ .thread = ssa_inst.lhs },
                            .rd = 0,
                        } });
                    },
                    .v128, .encoded, .load128, .peek128, .store128 => return error.UnsupportedOp,
                    .call, .call_indirect, .syscall, .vector => {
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
                                continue;
                            }
                            if (ssa.Neon.decode(ssa_inst.aux)) |op| {
                                try floats.vector(lowering, op, ssa_inst.aux, args);
                                if (ssa_inst.ty != .void) {
                                    try lowering.emitMove(lowering.loc[inst_index], register(.rax));
                                }
                                continue;
                            }
                            if (ssa_inst.op == .vector) return error.UnsupportedOp;
                        }
                        if (ssa_inst.op == .call_indirect) try lowering.read(ssa_inst.aux, .r11);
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
                            if (pair or variadic or lowering.strict or scalar.stacked(lowering, args, called)) {
                                return error.TailCallLost;
                            }
                            try lowering.undo();
                            if (ssa_inst.op == .call_indirect) {
                                try enc.jmpReg64(machine_code, a, .r11);
                            } else {
                                try enc.jmpRel32(machine_code, a, 0);
                                const code_offset = math.cast(u32, machine_code.items.len) orelse
                                    return error.BranchOutOfRange;
                                try lowering.refs.append(a, .{ .call = .{
                                    .word_idx = code_offset - 4,
                                    .callee = ssa_inst.aux,
                                } });
                            }
                            continue;
                        }
                        if (ssa_inst.op == .syscall) {
                            try enc.movImm32(machine_code, a, .rax, ssa_inst.aux);
                            try enc.syscall(machine_code, a);
                        } else if (ssa_inst.op == .call_indirect) {
                            try enc.callReg64(machine_code, a, .r11);
                        } else {
                            try enc.callRel32(machine_code, a, 0);
                            const code_offset = math.cast(u32, machine_code.items.len) orelse
                                return error.BranchOutOfRange;
                            try lowering.refs.append(a, .{ .call = .{
                                .word_idx = code_offset - 4,
                                .callee = ssa_inst.aux,
                                .site = @intCast(inst_index),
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
                            const slot = lowering.loc[all[0]];
                            if (slot.tag != .stack_obj) return error.UnsupportedOp;
                            if (ssa_inst.ty != .pair64) {
                                if (called.records == .integer) return error.UnsupportedOp;
                                try scalar.receivePair(lowering, ssa_inst.ty, slot.val);
                                continue;
                            }
                            if (called.wide_result == .vector) {
                                try scalar.fromXmm(lowering, 0, .f64);
                                try machine_code.appendSlice(a, "\x66\x0f\x73\xd8\x08\x66\x48\x0f\x7e\xc2");
                            }
                            try enc.storeRsp64(machine_code, a, .rax, @intCast(slot.val));
                            try enc.storeRsp64(machine_code, a, .rdx, @intCast(slot.val + 8));
                            continue;
                        }
                        if (ssa_inst.ty.isFloat()) try scalar.fromXmm(lowering, 0, ssa_inst.ty);
                    },
                    else => result = try instruction(lowering, inst_index, ssa_inst),
                }
                if (ssa_inst.op.producesValue()) {
                    if (ssa_inst.ty == .u16 and result == .rax) try scalar.narrow(lowering);
                    try lowering.emitMove(lowering.loc[inst_index], register(result));
                }
            }
        }
        const exit = machine_code.items.len;
        if (lowering.fuel) try lowering.finish();
        for (lowering.edges.items) |e| {
            try patch(machine_code, e.end, if (e.block) |block_id| starts[block_id] else exit);
        }
        common.Landing.place(lowering.landings.items, starts);
        if (check.on) {
            try check.verify(
                lowering.a,
                lowering.f,
                if (lowering.strict) .strict else if (lowering.mode == .native_windows) .win64 else .sysv,
                lowering.loc,
                lowering.refs.items,
                .{
                    .code = machine_code.items,
                    .marks = marks.items,
                    .starts = starts,
                    .edges = lowering.edges.items,
                    .exit = exit,
                    .frame = @intCast(lowering.frame),
                    .alignment = lowering.alignment,
                    .landings = lowering.landings.items,
                    .vectors = lowering.vec_regs,
                },
                trace,
            );
        }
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
            "\xf3\x0f\x7f", "\x66\x0f\xf4",         "\x66\x0f\xd4",     "\x66\x0f\xfe",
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
        const add_imm: []const u8 = if (mode == .native) "\x48\x83\xc7\x7f" else "\x49\x83\xc0\x7f";
        const sub_imm: []const u8 = if (mode == .native)
            "\x48\x81\xef\x80\x00\x00\x00"
        else
            "\x49\x81\xe8\x80\x00\x00\x00";
        const bad_xor: []const u8 = if (mode == .native)
            "\x48\x81\xf7\x00\x00\x00\x80"
        else
            "\x49\x81\xf0\x00\x00\x00\x80";
        try t.expect(mem.find(u8, bytes, add_imm) != null);
        try t.expect(mem.find(u8, bytes, sub_imm) != null);
        try t.expect(mem.find(u8, bytes, bad_xor) == null);
        try t.expect(mem.find(u8, code.functionBytes(double), "\xf2\x0f\x51\xc0") != null);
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
    for (cases, 0..) |case, i| {
        try t.expectEqual(@intFromBool(case.whole), mem.count(u8, code.functionBytes(@intCast(i)), "\x0f\xc8"));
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
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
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
        const scan = [_]u8{ 0x0f, if (case.last) 0xbc else 0xbd, 0xc0 };
        try t.expectEqual(1, mem.count(u8, bytes, &scan));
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
