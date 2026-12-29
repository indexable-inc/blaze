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
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const math = std.math;

pub fn integer(
    allocator: Allocator,
    code: *ArrayListUnmanaged(u32),
    func: *const Function,
    mode: CodegenMode,
    locs: []const Loc,
    i: u32,
    scratch: Allocator,
    div_trap_patches: *ArrayListUnmanaged(u32),
) CodegenError!void {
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
        const mask = if (mode == .native and (op == .bit_and or op == .bit_or or op == .bit_xor))
            enc.encodeLogicalImm64(imm)
        else if (op == .bit_and)
            enc.LogicalImm64.lowMask(imm)
        else
            null;
        const word: ?u32 = switch (op) {
            .add => if (imm <= 4095) enc.addImm(rd, ra, @intCast(imm), false) else null,
            .sub => if (imm <= 4095) enc.subImm(rd, ra, @intCast(imm), false) else null,
            .lsr => if (shift == 0) enc.movReg(rd, ra) else enc.lsrImm(rd, ra, shift),
            .shl => if (shift == 0) enc.movReg(rd, ra) else enc.lslImm(rd, ra, shift),
            .asr => if (shift == 0) enc.movReg(rd, ra) else enc.asrImm(rd, ra, shift),
            .ror => if (shift == 0) enc.movReg(rd, ra) else enc.extrReg(rd, ra, ra, shift),
            .ror32 => enc.rorW(rd, ra, @truncate(imm)),
            .bit_or => if (mask) |m| enc.orrImm(rd, ra, m) else null,
            .bit_xor => if (imm == math.maxInt(u64))
                enc.mvnReg(rd, ra)
            else if (mask) |m|
                enc.eorImm(rd, ra, m)
            else
                null,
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
        .ror => try code.append(allocator, enc.rorvReg(rd, ra, rb)),
        .ror32 => try code.append(allocator, enc.rorvW(rd, ra, rb)),
        else => unreachable,
    }
    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
}

pub fn flags(
    allocator: Allocator,
    code: *ArrayListUnmanaged(u32),
    func: *const Function,
    mode: CodegenMode,
    locs: []const Loc,
    i: u32,
) CodegenError!Cond {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const op = ops[i];
    const floating = switch (op) {
        .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => true,
        else => false,
    };
    if (!floating) {
        return if (joined.isJoin(op))
            joined.flags(allocator, code, func, locs, i, false, null)
        else
            integerFlags(allocator, code, func, mode, locs, i, false, null);
    }
    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
    const single = func.insts.items(.ty)[lhss[i]] == .f32;
    const left = try floatOperand(allocator, code, func, mode, locs[lhss[i]], single, SCR0, 0);
    const right = try floatOperand(allocator, code, func, mode, locs[rhss[i]], single, SCR1, 1);
    try code.append(allocator, enc.precision(enc.fcmpD(left, right), single));
    return switch (op) {
        .fcmp_eq => .eq,
        .fcmp_ne => .ne,
        .fcmp_lt => .mi,
        .fcmp_le => .ls,
        else => unreachable,
    };
}

/// The largest constant in the field of a sum.
pub const compare_limit = 4095;

/// A constant in the field of a compare. It subtracts, or adds the negative, and either sets the same flags.
pub const Field = struct {
    bits: u12,
    /// The field counts 4096s.
    high: bool = false,
    adds: bool = false,
    /// The low halves say it.
    half: bool = false,

    /// For the comparison `v` of its other operand with the constant `k`, behind another compare if `held`.
    pub fn init(f: *const Function, v: u32, k: u64, held: bool) ?Field {
        if (place(k, held)) |x| return x;
        if (place(0 -% k, held)) |x| return .{ .bits = x.bits, .high = x.high, .adds = true };
        const x = f.insts.get(v);
        // Zeros above both are as good as nothing above both, but not where the top bit is a sign.
        if (k >> 32 != 0 or x.op == .cmp_lt or x.op == .cmp_le) return null;
        const other = if (constantAt(f, x.rhs) == k) x.lhs else x.rhs;
        if (!inHalf(f, other)) return null;
        const y = place((1 << 32) - k, held) orelse return null;
        return .{ .bits = y.bits, .high = y.high, .adds = true, .half = true };
    }

    fn place(k: u64, held: bool) ?Field {
        if (k <= @as(u64, if (held) 31 else 4095)) return .{ .bits = @intCast(k) };
        if (!held and k & 4095 == 0 and k >> 24 == 0) return .{ .bits = @intCast(k >> 12), .high = true };
        return null;
    }

    fn word(x: Field, rn: u5) u32 {
        const w = enc.cmpImm(rn, x.bits) | @as(u32, @intFromBool(x.high)) << 22;
        return x.finish(w);
    }

    fn under(x: Field, rn: u5, held: Cond, otherwise: u4) u32 {
        return x.finish(enc.ccmpImm(rn, @intCast(x.bits), held, otherwise));
    }

    fn finish(x: Field, w: u32) u32 {
        return w & ~(@as(u32, @intFromBool(x.half)) << 31 | @as(u32, @intFromBool(x.adds)) << 30);
    }
};

fn constantAt(f: *const Function, v: u32) ?u64 {
    return if (f.insts.items(.op)[v] == .const_u64) f.constValueAt(v) else null;
}

/// Whether the word `v` ends below bit 32, as its own instruction says.
fn inHalf(f: *const Function, v: u32) bool {
    const x = f.insts.get(v);
    return switch (x.op) {
        .load8, .load16, .load32, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => true,
        .bit_and => (constantAt(f, x.rhs) orelse return false) >> 32 == 0,
        .lsr => x.ty == .u64 and (constantAt(f, x.rhs) orelse return false) -% 32 < 32,
        else => false,
    };
}

/// Compares the two sides of `i` and returns the condition under which it holds, or with `not` does not hold. With
/// `held` it compares only where that holds, and the condition is false everywhere else.
pub fn integerFlags(
    allocator: Allocator,
    code: *ArrayListUnmanaged(u32),
    func: *const Function,
    mode: CodegenMode,
    locs: []const Loc,
    i: u32,
    not: bool,
    held: ?Cond,
) CodegenError!Cond {
    const says: Cond = switch (func.insts.items(.op)[i]) {
        .cmp_eq => .eq,
        .cmp_ne => .ne,
        .cmp_lt => .lt,
        .cmp_le => .le,
        .cmp_ult => .cc,
        .cmp_ule => .ls,
        else => unreachable,
    };
    var cond = if (not) says.invert() else says;
    var lhs = locs[func.insts.items(.lhs)[i]];
    var rhs = locs[func.insts.items(.rhs)[i]];
    if (lhs.tag == .remat and rhs.tag != .remat and field(func, mode, i, lhs, held != null) != null) {
        std.mem.swap(Loc, &lhs, &rhs);
        cond = cond.swap();
    }
    // Neither loads nor constants change the flags.
    const ra = try emitLoadFromLoc(allocator, code, func, mode, lhs, SCR0);
    if (field(func, mode, i, rhs, held != null)) |k| {
        try code.append(allocator, if (held) |c| k.under(ra, c, cond.invert().example()) else k.word(ra));
    } else {
        const rb = try emitLoadFromLoc(allocator, code, func, mode, rhs, SCR1);
        try code.append(
            allocator,
            if (held) |c| enc.ccmpReg(ra, rb, c, cond.invert().example()) else enc.cmpReg(ra, rb),
        );
    }
    return cond;
}

/// A verifier knows only the plain one.
fn field(f: *const Function, mode: CodegenMode, v: u32, loc: Loc, held: bool) ?Field {
    if (loc.tag != .remat) return null;
    const x = Field.init(f, v, f.constValueAt(loc.val), held) orelse return null;
    return if (mode == .native or !(x.high or x.adds)) x else null;
}

/// The truth value of `i` in its place. Natively the flags say it too, under the condition that comes back.
pub fn compare(
    allocator: Allocator,
    code: *ArrayListUnmanaged(u32),
    func: *const Function,
    mode: CodegenMode,
    locs: []const Loc,
    i: u32,
) CodegenError!Cond {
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
    return cond;
}

const mir = @import("../mfunc.zig");
const joined = @import("joined.zig");

pub fn floatHome(loc: Loc) ?u5 {
    const fp = @import("../regalloc_check.zig").FP;
    return if (loc.tag == .reg and loc.val >= fp) @intCast(loc.val - fp) else null;
}

/// A spill always occupies eight bytes. A single still needs the integer
/// transfer to clear its upper word. Keep the sandbox's instruction set.
fn doubleSpill(mode: CodegenMode, loc: Loc, single: bool) ?u12 {
    if (single or mode.isSfi() or loc.tag != .spill) return null;
    if (loc.val % 8 != 0 or loc.val / 8 > math.maxInt(u12)) return null;
    return @intCast(loc.val / 8);
}

fn floatOperand(
    a: Allocator,
    code: *ArrayListUnmanaged(u32),
    f: *const Function,
    mode: CodegenMode,
    loc: Loc,
    single: bool,
    scratch: u5,
    temp: u5,
) CodegenError!u5 {
    if (floatHome(loc)) |r| return r;
    if (doubleSpill(mode, loc, single)) |at| {
        try code.append(a, enc.ldrD(temp, types.SP, at));
        return temp;
    }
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

pub fn emitFloat(
    a: Allocator,
    code: *ArrayListUnmanaged(u32),
    f: *const Function,
    mode: CodegenMode,
    locs: []const Loc,
    i: u32,
    inst: mir.Inst,
    held: mir.VReg,
) CodegenError!void {
    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
    const single = inst.fp.bank == .s;
    // A held operand is already in v0, including in the right-hand position
    // of subtraction and division. The other input then goes to v1.
    const temp: u5 = @intFromBool(held != .zero and inst.lhs != held);
    const x = inst.fp.left;
    const y = inst.fp.right;
    const left = if (inst.lhs == held)
        0
    else if (x.ready)
        x.reg
    else
        try floatOperand(a, code, f, mode, locs[inst.lhs.id()], single, SCR0, if (x.reg != 0) x.reg else temp);
    const right = if (inst.rhs == .zero or inst.rhs == held)
        0
    else if (y.ready)
        y.reg
    else
        try floatOperand(a, code, f, mode, locs[inst.rhs.id()], single, SCR1, if (y.reg != 0) y.reg else 1 - temp);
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
    if (doubleSpill(mode, dst, single)) |at| return code.append(a, enc.strD(0, types.SP, at));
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

pub fn convert(
    allocator: Allocator,
    code: *ArrayListUnmanaged(u32),
    func: *const Function,
    mode: CodegenMode,
    locs: []const Loc,
    i: u32,
) CodegenError!void {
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

/// What a conditional select can compute of its second register on the way.
pub const Changed = struct {
    of: u32,
    how: enum { more, negated, inverse },

    pub fn init(f: *const Function, v: u32) ?Changed {
        const x = f.insts.get(v);
        const l = constant(f, x.op, x.lhs);
        const r = constant(f, x.op, x.rhs);
        const ones = math.maxInt(u64);
        return switch (x.op) {
            .add => if (r == 1)
                .{ .of = x.lhs, .how = .more }
            else if (l == 1)
                .{ .of = x.rhs, .how = .more }
            else
                null,
            .sub => if (l == 0)
                .{ .of = x.rhs, .how = .negated }
            else if (l == ones)
                .{ .of = x.rhs, .how = .inverse }
            else if (r == ones)
                .{ .of = x.lhs, .how = .more }
            else
                null,
            .bit_xor => if (r == ones)
                .{ .of = x.lhs, .how = .inverse }
            else if (l == ones)
                .{ .of = x.rhs, .how = .inverse }
            else
                null,
            else => null,
        };
    }

    fn constant(f: *const Function, op: ssa.Op, v: u32) ?u64 {
        if (op != .add and op != .sub and op != .bit_xor) return null;
        return if (f.insts.items(.op)[v] == .const_u64) f.constValueAt(v) else null;
    }
};

/// `folded`: the one of the two values that is computed here, by the select itself. `extrema`: the least and the
/// greatest are one instruction. Returns the condition under which the flags say afterwards what this asked. Null: they
/// do not.
pub fn select(
    allocator: Allocator,
    code: *ArrayListUnmanaged(u32),
    func: *const Function,
    mode: CodegenMode,
    extrema: bool,
    locs: []const Loc,
    i: u32,
    asked: types.Asked,
    folded: ?u32,
    byte_only: bool,
) CodegenError!?Cond {
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const auxs = func.insts.items(.aux);
    const dst = locs[i];
    const rd = dstRegOr(dst, SCR0);
    const t = locs[rhss[i]];
    const f = locs[auxs[i]];
    if (extrema and asked == .comparison and try extremum(allocator, code, func, locs, i, asked.comparison)) {
        return null;
    }
    const held: ?Cond = switch (asked) {
        .value => null,
        .comparison => |cmp| try flags(allocator, code, func, mode, locs, cmp),
        .flags => |cond| cond,
    };
    if (folded) |v| {
        const x = Changed.init(func, v).?;
        const first = rhss[i] == v;
        const plain = try emit.emitLoadFromLocZero(allocator, code, func, mode, if (first) f else t, SCR0);
        const changed = try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[x.of], SCR1);
        const cond = held orelse asks: {
            const rc = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR2);
            try code.append(allocator, enc.cmpImm(rc, 0));
            break :asks .ne;
        };
        // The register that changes is taken where the condition does not hold.
        const cc = if (first) cond.invert() else cond;
        try code.append(allocator, switch (x.how) {
            .more => enc.csinc(rd, plain, changed, cc),
            .negated => enc.csneg(rd, plain, changed, cc),
            .inverse => enc.csinv(rd, plain, changed, cc),
        });
        if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
        return cond;
    }
    if (held) |cond| {
        std.debug.assert(mode == .native);
        if (t.tag == .remat and f.tag == .remat) {
            const tv = func.constValueAt(t.val);
            const fv = func.constValueAt(f.val);
            const value = tv | fv;
            const mask = value == math.maxInt(u64) or (byte_only and value == 0xff);
            if ((tv == 0 or fv == 0) and (mask or value == 1)) {
                const cc = if (tv == 0) cond.invert() else cond;
                try code.append(allocator, if (mask) enc.csetm(rd, cc) else enc.cset(rd, cc));
                if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
                return cond;
            }
        }
        // The inverse of zero, and one more than zero, need no register.
        for ([_]Loc{ t, f }, [_]Loc{ f, t }, [_]Cond{ cond.invert(), cond }) |made, other, cc| {
            if (made.tag != .remat) continue;
            const k = func.constValueAt(made.val);
            if (k != 1 and k != math.maxInt(u64)) continue;
            const r = try emit.emitLoadFromLocZero(allocator, code, func, mode, other, SCR0);
            try code.append(allocator, if (k == 1) enc.csinc(rd, r, XZR, cc) else enc.csinv(rd, r, XZR, cc));
            if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
            return cond;
        }
    }
    // Reloads preserve NZCV but can use SCR2 for addresses, so load
    // the unfused condition into SCR2 only after both arms are ready.
    const rt = try emit.emitLoadFromLocZero(allocator, code, func, mode, t, SCR0);
    const rf = try emit.emitLoadFromLocZero(allocator, code, func, mode, f, SCR1);
    if (held) |cond| {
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
    return held orelse if (mode == .native) .ne else null;
}

pub fn shifted(
    allocator: Allocator,
    code: *ArrayListUnmanaged(u32),
    func: *const Function,
    mode: CodegenMode,
    locs: []const Loc,
    inst: mir.Inst,
    i: u32,
) CodegenError!void {
    std.debug.assert(mode == .native);
    const k = inst.shift.amount;
    const how = inst.shift.how;
    const rd = dstRegOr(locs[i], SCR0);
    const rm = try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[inst.rhs.id()], SCR0);
    const word = if (inst.op == .ubfx or inst.op == .sbfx) field: {
        const range: enc.BitRange = .{ .first = k, .last = inst.field_end };
        break :field if (inst.op == .ubfx) enc.ubfx(rd, rm, range) else enc.sbfx(rd, rm, range);
    } else alu: {
        const rn = try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[inst.lhs.id()], SCR1);
        break :alu switch (inst.op) {
            .add => enc.addRegShift(rd, rn, rm, how, k),
            .sub => enc.subRegShift(rd, rn, rm, how, k),
            .and_ => enc.andRegShift(rd, rn, rm, how, k),
            .orr => enc.orrRegShift(rd, rn, rm, how, k),
            .eor => enc.eorRegShift(rd, rn, rm, how, k),
            .bic => enc.bicReg(rd, rn, rm),
            .orn => enc.ornReg(rd, rn, rm),
            .eon => enc.eonReg(rd, rn, rm),
            .minus => enc.subReg(rd, rn, rm),
            else => unreachable,
        };
    };
    try code.append(allocator, word);
    if (locs[i].tag != .reg) try emitStoreToLoc(allocator, code, locs[i], rd);
}

const Pattern = @import("../../ir/opt.zig").BitCount;

fn count(p: Pattern, i: u32) ?Unary {
    const c = p.count(i) orelse return null;
    return .{ .src = c.src, .kind = switch (c.kind) {
        .ones => if (c.wide) .cnt else .cnt32,
        .leading => if (c.wide) .clz else .clz32,
        .trailing => if (c.wide) .ctz else .ctz32,
    } };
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

fn reverse(p: Pattern, i: u32) ?Unary {
    if (p.reverseBits(i, u64)) |src| return .{ .kind = .rbit, .src = src };
    if (p.reverseBits(i, u32)) |src| return .{ .kind = .rbit32, .src = src };
    if (p.reverseBytes(i, u64)) |src| return .{ .kind = .rev, .src = src };
    if (p.reverseBytes(i, u32)) |src| return .{ .kind = .rev32, .src = src };
    if (p.reverseBytes(i, u16)) |src| return .{
        .kind = if (p.knownZeroUpper16(src)) .rev16 else .rev16_mask,
        .src = src,
    };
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
        if (op == .bit_and) {
            const inner_match: ?u32 = if (p.narrow(u32, i)) |inner|
                if (kinds.len != 0 and (kinds[inner] == .rbit32 or kinds[inner] == .rev32)) inner else null
            else if (p.narrow(u16, i)) |inner|
                if (kinds.len != 0 and (kinds[inner] == .rev16 or kinds[inner] == .rev16_mask)) inner else null
            else
                null;
            if (inner_match) |inner| {
                if (!usedOutside(&lowered.*.?, inner, i)) {
                    const src = lowered.*.?.insts.items(.lhs)[inner];
                    lowered.*.?.insts.set(inner, f.insts.get(inner));
                    kinds[i] = kinds[inner];
                    kinds[inner] = .ordinary;
                    lowered.*.?.insts.set(i, .{ .op = .copy, .ty = f.insts.items(.ty)[i], .lhs = src });
                }
                continue;
            }
        }
        const match = switch (op) {
            .bit_and => if (p.reverseBits(i, u32)) |src|
                Unary{ .kind = .rbit32, .src = src }
            else if (p.reverseBytes(i, u32)) |src|
                Unary{ .kind = .rev32, .src = src }
            else if (p.reverseBytes(i, u16)) |src|
                Unary{ .kind = if (p.knownZeroUpper16(src)) .rev16 else .rev16_mask, .src = src }
            else
                null,
            .bit_or => reverse(p, i),
            .lsr => count(p, i),
            .select => if (cssc) absolute(p, i) else null,
            else => null,
        } orelse continue;
        if (kinds.len == 0) {
            kinds = try scratch.alloc(emit.Scalar, f.insts.len);
            @memset(kinds, .ordinary);
            if (lowered.* == null) lowered.* = try original.clone(scratch);
        }
        kinds[i] = match.kind;
        lowered.*.?.insts.set(i, .{ .op = .copy, .ty = f.insts.items(.ty)[i], .lhs = match.src });
    }
    if (kinds.len != 0 and @import("../../ir/opt.zig").passes.runs(.sinking))
        return delayUpdates(scratch, &lowered.*.?, kinds);
    return kinds;
}

/// A selected count can stop reading one step of a loop update. If the
/// two operations now serve only the back edge, do them there. Keep IDs
/// stable for the selection table by appending the new block.
fn delayUpdates(a: Allocator, f: *Function, kinds: []emit.Scalar) ![]emit.Scalar {
    const opt = @import("../../ir/opt.zig");
    const blocks = f.blocks.items.len;
    var live: ?[]u32 = null;
    for (0..blocks) |i| {
        const head: u32 = @intCast(i);
        var phi = f.blocks.items[i].inst_start + 1;
        while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
            for (f.phiArgsOf(phi)) |arg| {
                if (arg.block >= blocks or f.terminator(arg.block).op != .branch) continue;
                const update = f.insts.get(arg.value);
                if (!movableWord(update)) continue;
                const other = if (update.lhs == phi) update.rhs else if (update.rhs == phi) update.lhs else continue;
                const info = f.blocks.items[arg.block];
                if (other <= info.inst_start or arg.value >= info.inst_end or other >= arg.value) continue;
                const step = f.insts.get(other);
                if (!movableWord(step)) continue;
                if (step.lhs != phi or f.insts.items(.op)[step.rhs] != .const_u64) continue;
                if (live == null) {
                    const counts = try @import("../vector_homes.zig").useCounts(a, f);
                    Pattern.markDead(f, kinds, counts);
                    live = counts;
                }
                if (live.?[arg.value] != 1 or live.?[other] != 1) continue;
                const b = try opt.splitEdge(a, f, arg.block, head) orelse continue;
                const at = f.blocks.items[b].inst_start + 1;
                const jump = f.insts.get(at);
                var next = update;
                if (next.lhs == other) next.lhs = at else next.rhs = at;
                f.insts.set(at, step);
                try f.insts.append(a, next);
                try f.insts.append(a, jump);
                f.blocks.items[b].inst_end += 2;
                for (f.phi_incomings.items[f.insts.items(.lhs)[phi]..][0..f.insts.items(.rhs)[phi]]) |*inc| {
                    if (inc.block == b) inc.value = at + 1;
                }
                kinds[arg.value] = .dead;
                kinds[other] = .dead;
            }
        }
    }
    if (kinds.len == f.insts.len) return kinds;
    // Erase the entire dead chain before allocating registers. A dead
    // destination can otherwise block folding a shift across the gap.
    for (kinds, 0..) |kind, id| {
        if (kind == .dead) f.insts.set(id, .{ .op = .nop, .ty = .void });
    }
    const out = try a.alloc(emit.Scalar, f.insts.len);
    @memcpy(out[0..kinds.len], kinds);
    @memset(out[kinds.len..], .ordinary);
    return out;
}

fn movableWord(x: ssa.Inst) bool {
    return x.ty == .u64 and switch (x.op) {
        .add, .sub, .bit_xor, .bit_and, .bit_or, .mul, .lsr, .shl, .ror => true,
        else => false,
    };
}

fn extremum(
    a: Allocator,
    code: *ArrayListUnmanaged(u32),
    f: *const Function,
    locs: []const Loc,
    i: u32,
    cmp: u32,
) !bool {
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
                if (math.cast(i8, @as(i64, @bitCast(k)))) |imm| {
                    break :blk if (min) enc.sminImm(rd, rn, imm) else enc.smaxImm(rd, rn, imm);
                }
            } else if (math.cast(u8, k)) |imm| {
                break :blk if (min) enc.uminImm(rd, rn, imm) else enc.umaxImm(rd, rn, imm);
            }
        }
        const rm = try emitLoadFromLoc(a, code, f, .native, other, SCR1);
        if (signed) break :blk if (min) enc.smin(rd, rn, rm) else enc.smax(rd, rn, rm);
        break :blk if (min) enc.umin(rd, rn, rm) else enc.umax(rd, rn, rm);
    };
    try code.append(a, word);
    try emitStoreToLoc(a, code, locs[i], rd);
    return true;
}
