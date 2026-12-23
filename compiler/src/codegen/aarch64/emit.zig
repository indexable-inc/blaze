const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const Op = ssa.Op;
const Function = ssa.Function;
const common = @import("../common.zig");
const types = @import("types.zig");
const CodegenMode = types.CodegenMode;
const CodegenError = types.CodegenError;
const SP = types.SP;
const SCR0 = types.SCR0;
const SCR1 = types.SCR1;
const SCR2 = types.SCR2;
const SFI_FUEL_REG = types.SFI_FUEL_REG;
const Loc = types.Loc;
const Move = types.Move;
const enc = @import("enc.zig");

// ============================================================================
// Emission Helpers
// ============================================================================

pub const alignUp = common.alignUp;

pub inline fn dstRegOr(loc: Loc, fallback: u5) u5 {
    return if (loc.tag == .reg) @intCast(loc.val) else fallback;
}

pub fn emitFuelCheck(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), scratch: Allocator, patches: *std.ArrayListUnmanaged(u32), cost: u12) !void {
    // x0 is reserved in SFI. Clear the result before the verifier-required guard pair.
    try code.append(allocator, enc.movz(0, 0, 0));
    try code.append(allocator, enc.subsImm(SFI_FUEL_REG, SFI_FUEL_REG, cost));
    try patches.append(scratch, @intCast(code.items.len));
    try code.append(allocator, enc.NOP);
}

pub fn emitImm64(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), rd: u5, val: u64, mode: CodegenMode) !void {
    if (val == 0) {
        try code.append(allocator, enc.movz(rd, 0, 0));
        return;
    }
    if (val == std.math.maxInt(u64)) {
        try code.append(allocator, enc.movn(rd, 0, 0));
        return;
    }
    if (mode == .native) {
        // Normalize to the first nonzero halfword to test MOVZ and MOVN.
        const shift: u6 = @intCast(@ctz(val) & 0x30);
        if (val >> shift <= 0xffff) return code.append(allocator, enc.movz(rd, @intCast(val >> shift), @intCast(shift >> 4)));
        const inv_shift: u6 = @intCast(@ctz(~val) & 0x30);
        if (~val >> inv_shift <= 0xffff) return code.append(allocator, enc.movn(rd, @intCast(~val >> inv_shift), @intCast(inv_shift >> 4)));
        if (enc.encodeLogicalImm64(val)) |imm| return code.append(allocator, enc.orrImm(rd, types.XZR, imm));
        // Rounded reciprocals often differ by one from a logical immediate.
        // Materialize the repeating bits once and patch the low halfword.
        if (val & 0xffff != 0 and val >> 32 != 0) {
            if (enc.encodeLogicalImm64(val - 1)) |imm| {
                try code.append(allocator, enc.orrImm(rd, types.XZR, imm));
                return code.append(allocator, enc.movk(rd, @truncate(val), 0));
            }
        }
    }
    var emitted = false;
    inline for (0..4) |hw_usize| {
        const hw: u2 = @intCast(hw_usize);
        const chunk: u16 = @truncate(val >> (@as(u6, hw) * 16));
        if (chunk != 0) {
            if (!emitted) {
                try code.append(allocator, enc.movz(rd, chunk, hw));
                emitted = true;
            } else {
                try code.append(allocator, enc.movk(rd, chunk, hw));
            }
        }
    }
}

pub fn emitSubSp(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), bytes: u32) !void {
    const hi: u32 = bytes >> 12;
    const lo: u12 = @truncate(bytes);
    if (hi > 0) try code.append(allocator, enc.subImm(SP, SP, @intCast(hi), true));
    if (lo > 0) try code.append(allocator, enc.subImm(SP, SP, lo, false));
}

pub fn emitAddSp(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), bytes: u32) !void {
    const hi: u32 = bytes >> 12;
    const lo: u12 = @truncate(bytes);
    if (hi > 0) try code.append(allocator, enc.addImm(SP, SP, @intCast(hi), true));
    if (lo > 0) try code.append(allocator, enc.addImm(SP, SP, lo, false));
}

pub fn memoryOffset(mode: CodegenMode, op: Op, ptr: Loc, off: u32, size: u32, locals: u32, spills: u32, frame: u32) CodegenError!u32 {
    if (ptr.tag != .stack_obj) return off;
    const denied = error.UnconfinedMemForbiddenInSfi;
    const total = std.math.add(u32, ptr.val, off) catch return denied;
    if (!mode.isSfi()) return total;
    const width: u32 = switch (op) {
        .load8, .store8 => 1,
        .load16, .store16 => return denied,
        .load32, .store32 => 4,
        .load64, .store64 => 8,
        else => unreachable,
    };
    if (off > size or width > size - off) return denied;
    const end = std.math.add(u32, total, width) catch return denied;
    if (total < locals or end > spills or end > frame) return denied;
    if (total % width != 0 or total / width > std.math.maxInt(u12)) return denied;
    return total;
}

pub fn emitLoadFromLoc(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, loc: Loc, scratch: u5) !u5 {
    switch (loc.tag) {
        .reg => return @intCast(loc.val),
        .remat => {
            try emitImm64(allocator, code, scratch, func.constValueAt(loc.val), mode);
            return scratch;
        },
        .spill => {
            try emitLoadMem(allocator, code, .load64, scratch, SP, loc.val);
            return scratch;
        },
        .stack_obj => {
            if (mode.isSfi()) return error.UnconfinedMemForbiddenInSfi;
            try emitAddImmLarge(allocator, code, scratch, SP, loc.val);
            return scratch;
        },
        .none => return error.UnallocatedValue,
    }
}

/// Only for operands where register 31 denotes the zero register.
pub fn emitLoadFromLocZero(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, loc: Loc, scratch: u5) !u5 {
    if (mode == .native and loc.tag == .remat and func.constValueAt(loc.val) == 0) return types.XZR;
    return emitLoadFromLoc(allocator, code, func, mode, loc, scratch);
}

pub fn emitStoreToLoc(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), loc: Loc, src_reg: u5) !void {
    switch (loc.tag) {
        .reg => {
            const dst_r: u5 = @intCast(loc.val);
            if (dst_r != src_reg) try code.append(allocator, enc.movReg(dst_r, src_reg));
        },
        .spill => {
            try emitStoreMem(allocator, code, .store64, src_reg, SP, loc.val);
        },
        .remat => unreachable,
        .stack_obj, .none => {},
    }
}

pub fn emitAddImmLarge(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), rd: u5, rn: u5, imm: u32) !void {
    if (imm <= 4095) {
        try code.append(allocator, enc.addImm(rd, rn, @intCast(imm), false));
    } else {
        const hi: u32 = imm >> 12;
        if (hi > std.math.maxInt(u12)) return error.FrameTooLarge;
        const lo: u12 = @truncate(imm);
        try code.append(allocator, enc.addImm(rd, rn, @intCast(hi), true));
        if (lo > 0) try code.append(allocator, enc.addImm(rd, rd, lo, false));
    }
}

// SFI stack accesses pass memoryOffset alignment checks and spills are
// eight-byte aligned, so only native accesses need unscaled addressing.
pub fn emitLoadMem(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), op: Op, rt: u5, base: u5, offset: u32) !void {
    switch (op) {
        .load8 => {
            if (offset <= 4095) {
                try code.append(allocator, enc.ldrbImm(rt, base, @intCast(offset)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.ldrbImm(rt, SCR2, 0));
            }
        },
        .load16 => {
            if ((offset & 1) == 0 and (offset >> 1) <= 4095) {
                try code.append(allocator, enc.ldrhImm(rt, base, @intCast(offset >> 1)));
            } else if (offset <= 255) {
                try code.append(allocator, enc.ldurH(rt, base, @intCast(offset)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.ldrhImm(rt, SCR2, 0));
            }
        },
        .load32 => {
            if ((offset & 3) == 0 and (offset >> 2) <= 4095) {
                try code.append(allocator, enc.ldr32Imm(rt, base, @intCast(offset >> 2)));
            } else if (offset <= 255) {
                try code.append(allocator, enc.ldurW(rt, base, @intCast(offset)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.ldr32Imm(rt, SCR2, 0));
            }
        },
        .load64 => {
            if ((offset & 7) == 0 and (offset >> 3) <= 4095) {
                try code.append(allocator, enc.ldr64Imm(rt, base, @intCast(offset >> 3)));
            } else if (offset <= 255) {
                try code.append(allocator, enc.ldur(rt, base, @intCast(offset)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.ldr64Imm(rt, SCR2, 0));
            }
        },
        else => unreachable,
    }
}

pub fn emitStoreMem(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), op: Op, rt: u5, base: u5, offset: u32) !void {
    switch (op) {
        .store8 => {
            if (offset <= 4095) {
                try code.append(allocator, enc.strbImm(rt, base, @intCast(offset)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.strbImm(rt, SCR2, 0));
            }
        },
        .store16 => {
            if ((offset & 1) == 0 and (offset >> 1) <= 4095) {
                try code.append(allocator, enc.strhImm(rt, base, @intCast(offset >> 1)));
            } else if (offset <= 255) {
                try code.append(allocator, enc.sturH(rt, base, @intCast(offset)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.strhImm(rt, SCR2, 0));
            }
        },
        .store32 => {
            if ((offset & 3) == 0 and (offset >> 2) <= 4095) {
                try code.append(allocator, enc.str32Imm(rt, base, @intCast(offset >> 2)));
            } else if (offset <= 255) {
                try code.append(allocator, enc.sturW(rt, base, @intCast(offset)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.str32Imm(rt, SCR2, 0));
            }
        },
        .store64 => {
            if ((offset & 7) == 0 and (offset >> 3) <= 4095) {
                try code.append(allocator, enc.str64Imm(rt, base, @intCast(offset >> 3)));
            } else if (offset <= 255) {
                try code.append(allocator, enc.stur(rt, base, @intCast(offset)));
            } else {
                try emitAddImmLarge(allocator, code, SCR2, base, offset);
                try code.append(allocator, enc.str64Imm(rt, SCR2, 0));
            }
        },
        else => unreachable,
    }
}

pub const collectPhiMoves = common.collectPhiMoves;

const MoveEmitter = struct {
    allocator: Allocator,
    code: *std.ArrayListUnmanaged(u32),
    func: *const Function,
    mode: CodegenMode,

    pub fn emitMove(self: @This(), dst: Loc, src: Loc) !void {
        const r = try emitLoadFromLoc(self.allocator, self.code, self.func, self.mode, src, dstRegOr(dst, SCR0));
        try emitStoreToLoc(self.allocator, self.code, dst, r);
    }
};

pub fn emitParallelMoves(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, moves_in: []const Move) !void {
    // Register-only destinations can load spills directly. Keep x17 intact
    // for BLR even when a later argument cycle needs a temporary.
    const cycle_reg: u5 = for (moves_in) |m| {
        if (m.dst.tag != .reg) break SCR1;
    } else SCR0;
    try common.emitParallelMoves(allocator, moves_in, cycle_reg, MoveEmitter{
        .allocator = allocator,
        .code = code,
        .func = func,
        .mode = mode,
    });
}

pub fn emitMemchr(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), page_safe: bool) !void {
    try code.appendSlice(allocator, &.{
        enc.andByteW(1, 1),
        enc.movReg(3, 0),
        enc.movReg(4, 2),
        enc.dup16B(4, 1),
    });
    const retry = code.items.len;
    var crossings: [2]usize = undefined;
    var hits: [2]usize = undefined;
    inline for (.{ 64, 16 }, 0..) |width, idx| {
        const scan = code.items.len;
        try code.append(allocator, enc.cmpImm(4, width));
        const tail = code.items.len;
        try code.append(allocator, enc.NOP);
        // An early return proves readability only through the first hit.
        // Peel at page boundaries before issuing any speculative load.
        if (page_safe) {
            try code.appendSlice(allocator, &.{ enc.ubfx(9, 3, comptime enc.BitRange.init(0, 12).?), enc.cmpImm(9, 4096 - width) });
            crossings[idx] = code.items.len;
            try code.append(allocator, enc.NOP);
        }
        if (width == 64) try code.append(allocator, enc.prfm(enc.PLDL1STRM, 3, 64));
        inline for (0..width / 16) |v| try code.append(allocator, enc.ldrQ(v, 3, v));
        inline for (0..width / 16) |v| try code.append(allocator, enc.cmeq16B(v, v, 4));
        if (width == 64) try code.appendSlice(allocator, &.{
            enc.orr16B(6, 0, 1),
            enc.orr16B(7, 2, 3),
            enc.orr16B(6, 6, 7),
        });
        try code.append(allocator, enc.umaxv16B(7, if (width == 64) 6 else 0));
        try code.append(allocator, enc.umovW_B0(9, 7));
        hits[idx] = code.items.len;
        try code.appendSlice(allocator, &.{
            enc.NOP,
            enc.addImm(3, 3, width, false),
            enc.subImm(4, 4, width, false),
        });
        try code.append(allocator, enc.b(-@as(i26, @intCast(code.items.len - scan))));
        code.items[tail] = enc.bCond(.cc, @intCast(code.items.len - tail));
    }

    const scalar = code.items.len;
    if (page_safe) {
        for (crossings) |cross| code.items[cross] = enc.bCond(.hi, @intCast(scalar - cross));
    }
    try code.appendSlice(allocator, &.{
        enc.NOP,
        enc.ldrbImm(9, 3, 0),
        enc.cmpWReg(9, 1),
    });
    const found = code.items.len;
    try code.appendSlice(allocator, &.{
        enc.NOP,
        enc.addImm(3, 3, 1, false),
        enc.subImm(4, 4, 1, false),
    });
    try code.append(allocator, enc.b(-@as(i26, @intCast(code.items.len - (if (page_safe) retry else scalar)))));
    code.items[scalar] = enc.cbz(4, @intCast(code.items.len - scalar));
    try code.append(allocator, enc.movn(3, 0, 0));
    const miss = code.items.len;
    try code.append(allocator, enc.NOP);

    // Both reductions prove a nonzero half. A 16-byte hit therefore
    // exits within the first two checks, before touching v1..v3.
    for (hits) |hit| code.items[hit] = enc.cbnzW(9, @intCast(code.items.len - hit));
    var halves: [8]usize = undefined;
    inline for (0..8) |h| {
        if (h != 0) try code.append(allocator, enc.addImm(3, 3, 8, false));
        try code.append(allocator, if (h % 2 == 0) enc.fmovDToGpr(9, h / 2) else enc.umovX_D1(9, h / 2));
        halves[h] = code.items.len;
        try code.append(allocator, enc.NOP);
    }
    for (halves) |half| code.items[half] = enc.cbnz(9, @intCast(code.items.len - half));
    try code.appendSlice(allocator, &.{
        enc.rbit(9, 9),
        enc.clz(9, 9),
        enc.lsrImm(9, 9, 3),
        enc.addReg(3, 3, 9),
    });
    code.items[found] = enc.bCond(.eq, @intCast(code.items.len - found));
    try code.append(allocator, enc.subReg(3, 3, 0));
    code.items[miss] = enc.b(@intCast(code.items.len - miss));
}

pub const Scalar = union(enum) { ordinary, dead, cnt, ctz, clz, cnt32, ctz32, clz32, rbit, rbit32, abs, ror32: u5 };

pub fn emitScalar(a: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, src: Loc, dst: Loc, kind: Scalar) !void {
    const rn = try emitLoadFromLoc(a, code, func, .native, src, SCR0);
    const rd = dstRegOr(dst, SCR0);
    try code.append(a, switch (kind) {
        .cnt => enc.cnt(rd, rn),
        .ctz => enc.ctz(rd, rn),
        .clz => enc.clz(rd, rn),
        .cnt32 => enc.cntW(rd, rn),
        .ctz32 => enc.ctzW(rd, rn),
        .clz32 => enc.clzW(rd, rn),
        .rbit => enc.rbit(rd, rn),
        .rbit32 => enc.rbitW(rd, rn),
        .abs => enc.abs(rd, rn),
        .ror32 => |k| enc.rorW(rd, rn, k),
        .ordinary, .dead => unreachable,
    });
    try emitStoreToLoc(a, code, dst, rd);
}
