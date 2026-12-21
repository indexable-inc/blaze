const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa.zig");
const Function = ssa.Function;
const types = @import("types.zig");
const CodegenMode = types.CodegenMode;
const CodegenError = types.CodegenError;
const Cond = types.Cond;
const XZR = types.XZR;
const SCR0 = types.SCR0;
const SCR1 = types.SCR1;
const SCR2 = types.SCR2;
const Loc = types.Loc;
const emit = @import("emit.zig");
const dstRegOr = emit.dstRegOr;
const emitLoadFromLoc = emit.emitLoadFromLoc;
const emitStoreToLoc = emit.emitStoreToLoc;
const enc = @import("enc.zig");

pub fn integer(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, i: u32, scratch: Allocator, div_trap_patches: *std.ArrayListUnmanaged(u32)) CodegenError!void {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const op = ops[i];
    const dst = locs[i];
    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
    const rd = dstRegOr(dst, SCR0);
    const rhs = locs[rhss[i]];
    if (rhs.tag == .remat) {
        const imm = func.constValueAt(rhs.val);
        const shift: u6 = @truncate(imm);
        const word: ?u32 = switch (op) {
            .add => if (imm <= 4095) enc.addImm(rd, ra, @intCast(imm), false) else null,
            .sub => if (imm <= 4095) enc.subImm(rd, ra, @intCast(imm), false) else null,
            .lsr => if (shift == 0) enc.movReg(rd, ra) else enc.lsrImm(rd, ra, shift),
            .shl => if (shift == 0) enc.movReg(rd, ra) else enc.lslImm(rd, ra, shift),
            .asr => if (shift == 0) enc.movReg(rd, ra) else enc.asrImm(rd, ra, shift),
            .bit_and => if (imm != 0 and imm != std.math.maxInt(u64) and (imm & (imm + 1)) == 0)
                enc.andMaskImm(rd, ra, @intCast(@ctz(~imm)))
            else
                null,
            else => null,
        };
        if (word) |inst| {
            try code.append(allocator, inst);
            if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
            return;
        }
    }
    const rb = try emitLoadFromLoc(allocator, code, func, mode, rhs, SCR1);
    if ((op == .udiv or op == .sdiv or op == .urem) and
        (ops[rhss[i]] != .const_u64 or func.constValueAt(rhss[i]) == 0))
    {
        if (mode == .sc_sfi_guard4g) {
            try code.append(allocator, enc.cbnz(rb, 3));
            try code.append(allocator, enc.movz(0, 0, 0));
            try div_trap_patches.append(scratch, @intCast(code.items.len));
            try code.append(allocator, enc.NOP);
        } else {
            try code.append(allocator, enc.cbnz(rb, 2));
            try code.append(allocator, enc.brk(2));
        }
    }
    switch (op) {
        .add => try code.append(allocator, enc.addReg(rd, ra, rb)),
        .sub => try code.append(allocator, enc.subReg(rd, ra, rb)),
        .umulh => try code.append(allocator, enc.umulhReg(rd, ra, rb)),
        .adds_c => {
            try code.append(allocator, enc.addsReg(SCR2, ra, rb));
            try code.append(allocator, enc.adcsReg(rd, XZR, XZR));
        },
        .subs_b => {
            try code.append(allocator, enc.subsReg(SCR2, ra, rb));
            try code.append(allocator, enc.sbcsReg(SCR2, XZR, XZR));
            try code.append(allocator, enc.subReg(rd, XZR, SCR2));
        },
        .mul => try code.append(allocator, enc.mulReg(rd, ra, rb)),
        .udiv => try code.append(allocator, enc.udivReg(rd, ra, rb)),
        .sdiv => try code.append(allocator, enc.sdivReg(rd, ra, rb)),
        .urem => {
            // q = udiv(a, b); rd = a - q * b
            try code.append(allocator, enc.udivReg(SCR2, ra, rb));
            try code.append(allocator, enc.msubReg(rd, SCR2, rb, ra));
        },
        .bit_and => try code.append(allocator, enc.andReg(rd, ra, rb)),
        .bit_or => try code.append(allocator, enc.orrReg(rd, ra, rb)),
        .bit_xor => try code.append(allocator, enc.eorReg(rd, ra, rb)),
        .shl => try code.append(allocator, enc.lslvReg(rd, ra, rb)),
        .lsr => try code.append(allocator, enc.lsrvReg(rd, ra, rb)),
        .asr => try code.append(allocator, enc.asrvReg(rd, ra, rb)),
        else => unreachable,
    }
    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
}

pub fn compare(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, i: u32) CodegenError!void {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const op = ops[i];
    const dst = locs[i];
    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
    const rhs = locs[rhss[i]];
    const rd = dstRegOr(dst, SCR0);
    const cond: Cond = switch (op) {
        .cmp_eq => .eq,
        .cmp_ne => .ne,
        .cmp_lt => .lt,
        .cmp_le => .le,
        .cmp_ult => .cc,
        .cmp_ule => .ls,
        else => unreachable,
    };
    if (rhs.tag == .remat and func.constValueAt(rhs.val) <= 4095) {
        try code.append(allocator, enc.cmpImm(ra, @intCast(func.constValueAt(rhs.val))));
    } else {
        const rb = try emitLoadFromLoc(allocator, code, func, mode, rhs, SCR1);
        try code.append(allocator, enc.cmpReg(ra, rb));
    }
    if (mode == .sc_sfi_guard4g) {
        // `sc-sfi-verify` whitelists `movz` + `b.cond` (does not whitelist `cset`).
        try code.append(allocator, enc.movz(rd, 1, 0));
        try code.append(allocator, enc.bCond(cond, 2));
        try code.append(allocator, enc.movz(rd, 0, 0));
    } else {
        try code.append(allocator, enc.cset(rd, cond));
    }
    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
}

pub fn floatBinary(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, i: u32) CodegenError!void {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const op = ops[i];
    const dst = locs[i];
    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
    const rb = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR1);
    const rd = dstRegOr(dst, SCR0);
    try code.append(allocator, enc.fmovGprToD(0, ra));
    try code.append(allocator, enc.fmovGprToD(1, rb));
    switch (op) {
        .fadd => try code.append(allocator, enc.faddD(0, 0, 1)),
        .fsub => try code.append(allocator, enc.fsubD(0, 0, 1)),
        .fmul => try code.append(allocator, enc.fmulD(0, 0, 1)),
        .fdiv => try code.append(allocator, enc.fdivD(0, 0, 1)),
        else => unreachable,
    }
    try code.append(allocator, enc.fmovDToGpr(rd, 0));
    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
}

pub fn floatCompare(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, i: u32) CodegenError!void {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const op = ops[i];
    const dst = locs[i];
    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
    const rb = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR1);
    const rd = dstRegOr(dst, SCR0);
    const cond: Cond = switch (op) {
        .fcmp_eq => .eq,
        .fcmp_ne => .ne,
        .fcmp_lt => .mi,
        .fcmp_le => .ls,
        else => unreachable,
    };
    try code.append(allocator, enc.fmovGprToD(0, ra));
    try code.append(allocator, enc.fmovGprToD(1, rb));
    try code.append(allocator, enc.fcmpD(0, 1));
    try code.append(allocator, enc.cset(rd, cond));
    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
}

pub fn convert(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, i: u32) CodegenError!void {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const op = ops[i];
    const dst = locs[i];
    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
    const rd = dstRegOr(dst, SCR0);
    switch (op) {
        .fneg => {
            try code.append(allocator, enc.fmovGprToD(0, ra));
            try code.append(allocator, enc.fnegD(0, 0));
            try code.append(allocator, enc.fmovDToGpr(rd, 0));
        },
        .fsqrt => {
            try code.append(allocator, enc.fmovGprToD(0, ra));
            try code.append(allocator, enc.fsqrtD(0, 0));
            try code.append(allocator, enc.fmovDToGpr(rd, 0));
        },
        .u64_to_f64 => {
            try code.append(allocator, enc.ucvtfD(0, ra));
            try code.append(allocator, enc.fmovDToGpr(rd, 0));
        },
        .i64_to_f64 => {
            try code.append(allocator, enc.scvtfD(0, ra));
            try code.append(allocator, enc.fmovDToGpr(rd, 0));
        },
        .f64_to_u64 => {
            try code.append(allocator, enc.fmovGprToD(0, ra));
            try code.append(allocator, enc.fcvtzuD(rd, 0));
        },
        .f64_to_i64 => {
            try code.append(allocator, enc.fmovGprToD(0, ra));
            try code.append(allocator, enc.fcvtzsD(rd, 0));
        },
        else => unreachable,
    }
    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
}

pub fn select(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, i: u32) CodegenError!void {
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);
    const dst = locs[i];
    // Load true/false arms BEFORE condition so a large-offset spill reload of
    // `rt`/`rf` (which uses SCR2 as address scratch) can never clobber `rc` in SCR2.
    const rt = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR0);
    const rf = try emitLoadFromLoc(allocator, code, func, mode, locs[auxs[i]], SCR1);
    const rc = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR2);
    const rd = dstRegOr(dst, SCR0);
    if (mode == .sc_sfi_guard4g) {
        try code.append(allocator, enc.cbnz(rc, 3));
        try code.append(allocator, enc.movReg(rd, rf));
        try code.append(allocator, enc.b(2));
        try code.append(allocator, enc.movReg(rd, rt));
    } else {
        try code.append(allocator, enc.cmpImm(rc, 0));
        try code.append(allocator, enc.csel(rd, rt, rf, .ne));
    }
    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
}
