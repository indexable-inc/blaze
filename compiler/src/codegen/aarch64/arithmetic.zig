const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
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
    const ra = if (mode == .native and op == .sub)
        try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[lhss[i]], SCR0)
    else
        try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
    const rd = dstRegOr(dst, SCR0);
    const rhs = locs[rhss[i]];
    // SUB immediate interprets register 31 as SP, unlike SUB register.
    if (rhs.tag == .remat and ra != XZR) {
        const imm = func.constValueAt(rhs.val);
        const shift: u6 = @truncate(imm);
        const mask = if (mode == .native and (op == .bit_and or op == .bit_or or op == .bit_xor)) enc.encodeLogicalImm64(imm) else if (op == .bit_and) enc.LogicalImm64.lowMask(imm) else null;
        const word: ?u32 = switch (op) {
            .add => if (imm <= 4095) enc.addImm(rd, ra, @intCast(imm), false) else null,
            .sub => if (imm <= 4095) enc.subImm(rd, ra, @intCast(imm), false) else null,
            .lsr => if (shift == 0) enc.movReg(rd, ra) else enc.lsrImm(rd, ra, shift),
            .shl => if (shift == 0) enc.movReg(rd, ra) else enc.lslImm(rd, ra, shift),
            .asr => if (shift == 0) enc.movReg(rd, ra) else enc.asrImm(rd, ra, shift),
            .bit_or => if (mask) |m| enc.orrImm(rd, ra, m) else null,
            .bit_xor => if (imm == std.math.maxInt(u64)) enc.mvnReg(rd, ra) else if (mask) |m| enc.eorImm(rd, ra, m) else null,
            .bit_and => if (mask) |m| enc.andImm(rd, ra, m) else null,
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
        .smulh => try code.append(allocator, enc.smulhReg(rd, ra, rb)),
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

pub fn flags(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, i: u32) CodegenError!Cond {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const op = ops[i];
    const floating = switch (op) {
        .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => true,
        else => false,
    };
    if (floating and mode == .sc_sfi_guard4g) return error.UnsupportedOp;
    const cond: Cond = switch (op) {
        .cmp_eq, .fcmp_eq => .eq,
        .cmp_ne, .fcmp_ne => .ne,
        .cmp_lt => .lt,
        .cmp_le => .le,
        .cmp_ult => .cc,
        .cmp_ule, .fcmp_le => .ls,
        .fcmp_lt => .mi,
        else => unreachable,
    };
    const rhs = locs[rhss[i]];
    if (floating) {
        const single = func.insts.items(.ty)[lhss[i]] == .f32;
        const left = try floatOperand(allocator, code, func, mode, locs[lhss[i]], single, SCR0, 0);
        const right = try floatOperand(allocator, code, func, mode, rhs, single, SCR1, 1);
        try code.append(allocator, enc.precision(enc.fcmpD(left, right), single));
        return cond;
    }
    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
    if (rhs.tag == .remat and func.constValueAt(rhs.val) <= 4095) {
        try code.append(allocator, enc.cmpImm(ra, @intCast(func.constValueAt(rhs.val))));
    } else {
        const rb = try emitLoadFromLoc(allocator, code, func, mode, rhs, SCR1);
        try code.append(allocator, enc.cmpReg(ra, rb));
    }
    return cond;
}

pub fn compare(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, i: u32) CodegenError!void {
    const dst = locs[i];
    const rd = dstRegOr(dst, SCR0);
    const cond = try flags(allocator, code, func, mode, locs, i);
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

const mir = @import("../mfunc.zig");

pub fn floatHome(loc: Loc) ?u5 {
    const fp = @import("../regalloc_check.zig").FP;
    return if (loc.tag == .reg and loc.val >= fp) @intCast(loc.val - fp) else null;
}

fn floatOperand(a: Allocator, code: *std.ArrayListUnmanaged(u32), f: *const Function, mode: CodegenMode, loc: Loc, single: bool, scratch: u5, temp: u5) CodegenError!u5 {
    if (floatHome(loc)) |r| return r;
    if (mode == .native and loc.tag == .remat) {
        const val = f.constValueAt(loc.val);
        if (val == 0) {
            try code.append(a, enc.precision(enc.fmovGprToD(temp, XZR), single));
            return temp;
        }
        if (enc.encodeFpImm8(val, single)) |imm8| {
            try code.append(a, enc.precision(enc.fmovDImm(temp, imm8), single));
            return temp;
        }
    }
    const gp = try emitLoadFromLoc(a, code, f, mode, loc, scratch);
    try code.append(a, enc.precision(enc.fmovGprToD(temp, gp), single));
    return temp;
}

pub fn emitFloat(a: Allocator, code: *std.ArrayListUnmanaged(u32), f: *const Function, mode: CodegenMode, locs: []const Loc, i: u32, inst: mir.Inst, held: mir.VReg) CodegenError!void {
    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
    const single = inst.fp.bank == .s;
    // A held operand is already in v0, including in the right-hand position
    // of subtraction and division. The other input then goes to v1.
    const temp: u5 = @intFromBool(held != .zero and inst.lhs != held);
    const left = if (inst.lhs == held) 0 else try floatOperand(a, code, f, mode, locs[inst.lhs.id()], single, SCR0, temp);
    const right = if (inst.rhs == .zero or inst.rhs == held) 0 else try floatOperand(a, code, f, mode, locs[inst.rhs.id()], single, SCR1, 1 - temp);
    const dst = locs[i];
    const target = floatHome(dst) orelse 0;
    const word = switch (inst.fp.op) {
        .add => enc.faddD(target, left, right),
        .sub => enc.fsubD(target, left, right),
        .mul => enc.fmulD(target, left, right),
        .div => enc.fdivD(target, left, right),
        .neg => enc.fnegD(target, left),
        .sqrt => enc.fsqrtD(target, left),
    };
    try code.append(a, enc.precision(word, single));
    if (inst.fp.forward or target != 0) return;
    const rd = dstRegOr(dst, SCR0);
    try code.append(a, enc.precision(enc.fmovDToGpr(rd, 0), single));
    if (dst.tag != .reg) try emitStoreToLoc(a, code, dst, rd);
}

/// u16 holds the bits of a half.
fn precisionOf(ty: ssa.IrType) CodegenError!enc.Precision {
    return switch (ty) {
        .u16 => .half,
        .f32 => .single,
        .f64 => .double,
        else => error.UnsupportedOp,
    };
}

pub fn convert(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, i: u32) CodegenError!void {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const op = ops[i];
    const dst = locs[i];
    const single = func.insts.items(.ty)[i] == .f32;
    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
    const src_loc = locs[lhss[i]];
    switch (op) {
        .reinterpret => {
            const src_single = func.insts.items(.ty)[lhss[i]] == .f32;
            if (floatHome(dst)) |vd| {
                if (floatHome(src_loc)) |vr| {
                    if (vd != vr) try code.append(allocator, enc.precision(enc.fmovDReg(vd, vr), single));
                } else {
                    _ = try floatOperand(allocator, code, func, mode, src_loc, single, SCR0, vd);
                }
                return;
            }
            const rd = dstRegOr(dst, SCR0);
            if (floatHome(src_loc)) |vr| {
                try code.append(allocator, enc.precision(enc.fmovDToGpr(rd, vr), src_single));
            } else {
                const ra = try emitLoadFromLoc(allocator, code, func, mode, src_loc, SCR0);
                if (single or src_single) {
                    try code.append(allocator, enc.andImm(rd, ra, comptime enc.LogicalImm64.lowMask(0xffffffff).?));
                } else if (rd != ra) try code.append(allocator, enc.movReg(rd, ra));
            }
            if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
        },
        .float_resize => {
            const from = try precisionOf(func.insts.items(.ty)[lhss[i]]);
            const to = try precisionOf(func.insts.items(.ty)[i]);
            const src = if (floatHome(src_loc)) |vr| vr else blk: {
                const ra = try emitLoadFromLoc(allocator, code, func, mode, src_loc, SCR0);
                try code.append(allocator, enc.precision(enc.fmovGprToD(0, ra), from != .double));
                break :blk 0;
            };
            const target = floatHome(dst) orelse 0;
            try code.append(allocator, enc.fcvt(target, to, src, from));
            if (target != 0) return;
            const rd = dstRegOr(dst, SCR0);
            // A narrow result clears the rest of its register, so 32 bits carry a half.
            try code.append(allocator, enc.precision(enc.fmovDToGpr(rd, 0), to != .double));
            if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
        },
        .u64_to_f64, .i64_to_f64 => {
            const ra = try emitLoadFromLoc(allocator, code, func, mode, src_loc, SCR0);
            const target = floatHome(dst) orelse 0;
            const word = if (op == .u64_to_f64) enc.ucvtfD(target, ra) else enc.scvtfD(target, ra);
            // Clear only the FP precision bit. The integer stays 64-bit.
            try code.append(allocator, if (single) word & ~@as(u32, 1 << 22) else word);
            if (target != 0) return;
            const rd = dstRegOr(dst, SCR0);
            try code.append(allocator, enc.precision(enc.fmovDToGpr(rd, 0), single));
            if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
        },
        .f64_to_u64, .f64_to_i64 => {
            const src = if (floatHome(src_loc)) |vr| vr else blk: {
                const ra = try emitLoadFromLoc(allocator, code, func, mode, src_loc, SCR0);
                try code.append(allocator, enc.fmovGprToD(0, ra));
                break :blk 0;
            };
            const rd = dstRegOr(dst, SCR0);
            try code.append(allocator, if (op == .f64_to_u64) enc.fcvtzuD(rd, src) else enc.fcvtzsD(rd, src));
            if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
        },
        else => unreachable,
    }
}

pub fn select(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, cpu: types.CpuFeatures, locs: []const Loc, i: u32, fused: ?u32, byte_only: bool) CodegenError!void {
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);
    const dst = locs[i];
    const rd = dstRegOr(dst, SCR0);
    const t = locs[rhss[i]];
    const f = locs[auxs[i]];
    const fused_cond: ?Cond = if (fused) |cmp| blk: {
        if (cpu.cssc and try extremum(allocator, code, func, locs, i, cmp)) return;
        std.debug.assert(mode == .native);
        const cond = try flags(allocator, code, func, mode, locs, cmp);
        if (t.tag == .remat and f.tag == .remat) {
            const tv = func.constValueAt(t.val);
            const fv = func.constValueAt(f.val);
            const value = tv | fv;
            const mask = value == std.math.maxInt(u64) or (byte_only and value == 0xff);
            if ((tv == 0 or fv == 0) and (mask or value == 1)) {
                const cc = if (tv == 0) cond.invert() else cond;
                try code.append(allocator, if (mask) enc.csetm(rd, cc) else enc.cset(rd, cc));
                if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                return;
            }
        }
        break :blk cond;
    } else null;
    // Reloads preserve NZCV but can use SCR2 for addresses, so load
    // the unfused condition into SCR2 only after both arms are ready.
    const rt = try emit.emitLoadFromLocZero(allocator, code, func, mode, t, SCR0);
    const rf = try emit.emitLoadFromLocZero(allocator, code, func, mode, f, SCR1);
    if (fused_cond) |cond| {
        try code.append(allocator, enc.csel(rd, rt, rf, cond));
    } else {
        const rc = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR2);
        if (mode == .sc_sfi_guard4g) {
            try code.append(allocator, enc.cbnz(rc, 3));
            try code.append(allocator, enc.movReg(rd, rf));
            try code.append(allocator, enc.b(2));
            try code.append(allocator, enc.movReg(rd, rt));
        } else {
            try code.append(allocator, enc.cmpImm(rc, 0));
            try code.append(allocator, enc.csel(rd, rt, rf, .ne));
        }
    }
    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
}

pub fn shifted(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, inst: mir.Inst, i: u32) CodegenError!void {
    std.debug.assert(mode == .native);
    const k = inst.shift.amount;
    const right = inst.shift.right;
    const rd = dstRegOr(locs[i], SCR0);
    const rm = try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[inst.rhs.id()], SCR0);
    const word = if (inst.op == .ubfx) enc.ubfx(rd, rm, .{ .first = k, .last = inst.field_end }) else alu: {
        const rn = try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[inst.lhs.id()], SCR1);
        break :alu switch (inst.op) {
            .add => enc.addRegShift(rd, rn, rm, right, k),
            .sub => enc.subRegShift(rd, rn, rm, right, k),
            .and_ => enc.andRegShift(rd, rn, rm, right, k),
            .orr => enc.orrRegShift(rd, rn, rm, right, k),
            .eor => enc.eorRegShift(rd, rn, rm, right, k),
            else => unreachable,
        };
    };
    try code.append(allocator, word);
    if (locs[i].tag != .reg) try emitStoreToLoc(allocator, code, locs[i], rd);
}

const Pattern = @import("../../ir/opt/bit_count.zig");

// After the highest one is smeared through the word, the complement
// has exactly the leading zeros set. Every stage must use its own input twice.
fn leading(p: Pattern, comptime Word: type, inverse: u32) ?u32 {
    const ones = std.math.maxInt(Word);
    var v = p.with(inverse, .bit_xor, ones) orelse return null;
    var shift: u64 = @bitSizeOf(Word) / 2;
    while (shift != 0) : (shift >>= 1) {
        if (p.ops[v] != .bit_or) return null;
        const a = p.l[v];
        const b = p.r[v];
        const x: u32, const base: u32 = if (p.with(b, .lsr, shift)) |s|
            .{ a, s }
        else if (p.with(a, .lsr, shift)) |s|
            .{ b, s }
        else
            return null;
        if (base != x) {
            // `(base | c) >> shift == base >> shift` when `c >> shift == 0`.
            if (p.ops[x] != .bit_or) return null;
            const other = if (p.l[x] == base) p.r[x] else if (p.r[x] == base) p.l[x] else return null;
            if (p.ops[other] != .const_u64 or (p.f.constValueAt(other) >> @intCast(shift)) != 0) return null;
        }
        v = x;
    }
    // Without the input mask, upper bits can enter the low word during smearing.
    return if (Word == u32) p.with(v, .bit_and, ones) else v;
}
fn count(p: Pattern, i: u32, comptime Word: type) ?Unary {
    const ones = std.math.maxInt(Word);
    const x = p.source(i, Word) orelse return null;
    if (leading(p, Word, x)) |source| return .{ .kind = if (Word == u32) .clz32 else .clz, .src = source };
    if (p.ops[x] == .bit_and) {
        for ([_]u32{ p.l[x], p.r[x] }, [_]u32{ p.r[x], p.l[x] }) |inv, diff| {
            const v = p.with(inv, .bit_xor, ones) orelse continue;
            const dec = p.narrow(Word, diff) orelse continue;
            if (p.with(dec, .sub, 1) == v or p.with(dec, .add, ones) == v) return .{ .kind = if (Word == u32) .ctz32 else .ctz, .src = p.with(v, .bit_and, ones) orelse v };
        }
    }
    return .{ .kind = if (Word == u32) .cnt32 else .cnt, .src = p.with(x, .bit_and, ones) orelse x };
}
fn absolute(p: Pattern, i: u32) ?Unary {
    const cmp = p.l[i];
    if (p.ops[cmp] != .cmp_lt and p.ops[cmp] != .cmp_le) return null;
    const neg = p.r[i];
    const x = p.f.insts.items(.aux)[i];
    if (p.l[cmp] != x or !p.lit(p.r[cmp], 0) or p.ops[neg] != .sub or !p.lit(p.l[neg], 0) or p.r[neg] != x) return null;
    return .{ .kind = .abs, .src = x };
}

const Unary = struct { kind: emit.Scalar, src: u32 };

fn u32Bounded(p: Pattern, v: u32, depth: u8) bool {
    if (p.narrow(u32, v) != null) return true;
    if (depth == 0) return false;
    return switch (p.ops[v]) {
        .load8, .load16, .load32 => true,
        .const_u64 => p.f.constValueAt(v) <= 0xffff_ffff,
        .bit_and => (p.ops[p.r[v]] == .const_u64 and p.f.constValueAt(p.r[v]) <= 0xffff_ffff) or
            (p.ops[p.l[v]] == .const_u64 and p.f.constValueAt(p.l[v]) <= 0xffff_ffff) or
            u32Bounded(p, p.l[v], depth - 1) or u32Bounded(p, p.r[v], depth - 1),
        .lsr => p.ops[p.r[v]] == .const_u64 and (p.f.constValueAt(p.r[v]) >= 32 or u32Bounded(p, p.l[v], depth - 1)),
        .add => blk: {
            // Common pattern: (word << 16) + word where word <= 65535 (e.g. crc = word * 65537).
            const a = p.l[v];
            const b = p.r[v];
            const a_hi = p.ops[a] == .shl and p.ops[p.r[a]] == .const_u64 and p.f.constValueAt(p.r[a]) <= 16 and
                p.ops[p.l[a]] == .bit_and and p.ops[p.r[p.l[a]]] == .const_u64 and p.f.constValueAt(p.r[p.l[a]]) <= 0xffff;
            const b_hi = p.ops[b] == .shl and p.ops[p.r[b]] == .const_u64 and p.f.constValueAt(p.r[b]) <= 16 and
                p.ops[p.l[b]] == .bit_and and p.ops[p.r[p.l[b]]] == .const_u64 and p.f.constValueAt(p.r[p.l[b]]) <= 0xffff;
            const a_lo = p.ops[a] == .bit_and and p.ops[p.r[a]] == .const_u64 and p.f.constValueAt(p.r[a]) <= 0xffff;
            const b_lo = p.ops[b] == .bit_and and p.ops[p.r[b]] == .const_u64 and p.f.constValueAt(p.r[b]) <= 0xffff;
            break :blk (a_hi and b_lo) or (b_hi and a_lo);
        },
        else => false,
    };
}

// A final low-word mask discards high bits of the left shift only.
// The logical right shift must start from a zero-extended word.
fn rotateWord(p: Pattern, i: u32) ?Unary {
    const outer = p.narrow(u32, i);
    const join = outer orelse i;
    if (p.ops[join] != .bit_or) return null;
    const reversed = p.ops[p.r[join]] == .lsr;
    const right = if (reversed) p.r[join] else p.l[join];
    if (p.ops[right] != .lsr or p.ops[p.r[right]] != .const_u64) return null;
    const k = p.f.constValueAt(p.r[right]);
    if (k == 0 or k >= 32) return null;
    const left_arm = if (reversed) p.l[join] else p.r[join];
    const left_masked = p.narrow(u32, left_arm);
    if (outer == null and left_masked == null) return null;
    const left = left_masked orelse left_arm;
    if (p.ops[left] != .shl or !p.lit(p.r[left], 32 - k)) return null;
    const word = p.l[right];
    const src = p.narrow(u32, word) orelse if (u32Bounded(p, word, 2)) word else return null;
    if (p.l[left] != word and p.l[left] != src) return null;
    return .{ .kind = .{ .ror32 = @intCast(k) }, .src = src };
}

fn reverse(p: Pattern, i: u32) ?Unary {
    if (p.reverseBits(i, u64)) |src| return .{ .kind = .rbit, .src = src };
    if (p.reverseBits(i, u32)) |src| return .{ .kind = .rbit32, .src = src };
    return null;
}

fn usedOutside(f: *const Function, v: u32, skip: u32) bool {
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const rhss = f.insts.items(.rhs);
    const auxs = f.insts.items(.aux);
    for (ops, 0..) |op, idx| {
        const u: u32 = @intCast(idx);
        if (u == skip) continue;
        switch (op.operands()) {
            .none => if (op == .phi) for (f.phiArgsOf(u)) |inc| if (inc.value == v) return true,
            .lhs => if (lhss[u] == v) return true,
            .pair => if (lhss[u] == v or rhss[u] == v) return true,
            .triple => if (lhss[u] == v or rhss[u] == v or auxs[u] == v) return true,
            .arguments, .indirect => {
                if (op == .call_indirect and auxs[u] == v) return true;
                for (f.callArgsOf(u)) |arg| if (arg == v) return true;
            },
        }
    }
    return false;
}

// Present a unary use to register allocation without changing shared SSA.
pub fn scalarize(scratch: Allocator, original: *const Function, lowered: *?Function, cssc: bool) ![]emit.Scalar {
    const f = if (lowered.*) |*v| v else original;
    const p = Pattern.init(f);
    var kinds: []emit.Scalar = &.{};
    for (p.ops, 0..) |op, idx| {
        const i: u32 = @intCast(idx);
        if (op == .bit_and) if (p.narrow(u32, i)) |inner| {
            if (kinds.len != 0 and (kinds[inner] == .rbit32 or kinds[inner] == .ror32)) {
                if (!usedOutside(&lowered.*.?, inner, i)) {
                    const src = lowered.*.?.insts.items(.lhs)[inner];
                    lowered.*.?.insts.set(inner, f.insts.get(inner));
                    kinds[i] = kinds[inner];
                    kinds[inner] = .ordinary;
                    lowered.*.?.insts.set(i, .{ .op = .copy, .ty = f.insts.items(.ty)[i], .lhs = src });
                }
                continue;
            }
        };
        const match = switch (op) {
            .bit_and => rotateWord(p, i) orelse (if (p.reverseBits(i, u32)) |src| Unary{ .kind = .rbit32, .src = src } else null),
            .bit_or => reverse(p, i) orelse rotateWord(p, i),
            .lsr => count(p, i, u64) orelse count(p, i, u32),
            .select => if (cssc) absolute(p, i) else null,
            else => null,
        } orelse continue;
        if (!cssc and match.kind != .clz and match.kind != .clz32 and match.kind != .ror32 and match.kind != .rbit and match.kind != .rbit32) continue;
        if (kinds.len == 0) {
            kinds = try scratch.alloc(emit.Scalar, f.insts.len);
            @memset(kinds, .ordinary);
            if (lowered.* == null) lowered.* = try @import("../../ir/verify_packet.zig").cloneFunction(scratch, original);
        }
        kinds[i] = match.kind;
        lowered.*.?.insts.set(i, .{ .op = .copy, .ty = f.insts.items(.ty)[i], .lhs = match.src });
    }
    return kinds;
}

// Keep shared intermediates and leave last-use fusion proofs intact.
pub fn prune(scratch: Allocator, f: *const Function, kinds: []emit.Scalar, uses: []const u32) !void {
    if (kinds.len == 0) return;
    const counts = try scratch.dupe(u32, uses);
    var i = counts.len;
    while (i > 0) {
        i -= 1;
        if (counts[i] != 0) continue;
        switch (f.insts.items(.op)[i]) {
            .add, .sub, .bit_xor, .bit_and, .bit_or, .mul, .lsr, .shl, .cmp_lt, .cmp_le => {
                counts[f.insts.items(.lhs)[i]] -= 1;
                counts[f.insts.items(.rhs)[i]] -= 1;
                kinds[i] = .dead;
            },
            else => {},
        }
    }
}

fn extremum(a: Allocator, code: *std.ArrayListUnmanaged(u32), f: *const Function, locs: []const Loc, i: u32, cmp: u32) !bool {
    const signed = switch (f.insts.items(.op)[cmp]) {
        .cmp_lt, .cmp_le => true,
        .cmp_ult, .cmp_ule => false,
        else => return false,
    };
    const x = f.insts.items(.lhs)[cmp];
    const y = f.insts.items(.rhs)[cmp];
    const t = f.insts.items(.rhs)[i];
    const e = f.insts.items(.aux)[i];
    const min = t == x and e == y;
    if (!min and !(t == y and e == x)) return false;
    // Preserve the native CMP/CSEL contract for a pair feeding both
    // signed and unsigned conditions across flag-preserving stores.
    const ops = f.insts.items(.op);
    var next = i + 1;
    while (next < ops.len and next - i <= 4) : (next += 1) {
        const other_signed = switch (ops[next]) {
            .store8, .store16, .store32, .store64 => continue,
            .cmp_lt, .cmp_le => true,
            .cmp_ult, .cmp_ule => false,
            else => break,
        };
        if (other_signed != signed and f.insts.items(.lhs)[next] == x and f.insts.items(.rhs)[next] == y) return false;
        break;
    }
    const swap = locs[x].tag == .remat;
    const rn = try emitLoadFromLoc(a, code, f, .native, locs[if (swap) y else x], SCR0);
    const other = locs[if (swap) x else y];
    const rd = dstRegOr(locs[i], SCR0);
    const word: u32 = blk: {
        if (other.tag == .remat) {
            const k = f.constValueAt(other.val);
            if (signed) {
                if (std.math.cast(i8, @as(i64, @bitCast(k)))) |imm| break :blk if (min) enc.sminImm(rd, rn, imm) else enc.smaxImm(rd, rn, imm);
            } else if (std.math.cast(u8, k)) |imm| break :blk if (min) enc.uminImm(rd, rn, imm) else enc.umaxImm(rd, rn, imm);
        }
        const rm = try emitLoadFromLoc(a, code, f, .native, other, SCR1);
        if (signed) break :blk if (min) enc.smin(rd, rn, rm) else enc.smax(rd, rn, rm);
        break :blk if (min) enc.umin(rd, rn, rm) else enc.umax(rd, rn, rm);
    };
    try code.append(a, word);
    try emitStoreToLoc(a, code, locs[i], rd);
    return true;
}
