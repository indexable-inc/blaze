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
    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
    const rhs = locs[rhss[i]];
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
    if (floating) {
        const single = func.insts.items(.ty)[lhss[i]] == .f32;
        const rb = try emitLoadFromLoc(allocator, code, func, mode, rhs, SCR1);
        try code.append(allocator, enc.precision(enc.fmovGprToD(0, ra), single));
        try code.append(allocator, enc.precision(enc.fmovGprToD(1, rb), single));
        try code.append(allocator, enc.precision(enc.fcmpD(0, 1), single));
    } else if (rhs.tag == .remat and func.constValueAt(rhs.val) <= 4095) {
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

pub fn floatBinary(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, i: u32) CodegenError!void {
    const ops = func.insts.items(.op);
    const lhss = func.insts.items(.lhs);
    const rhss = func.insts.items(.rhs);
    const op = ops[i];
    const dst = locs[i];
    const single = func.insts.items(.ty)[i] == .f32;
    if (mode == .sc_sfi_guard4g) return error.UnsupportedOp;
    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
    const rb = try emitLoadFromLoc(allocator, code, func, mode, locs[rhss[i]], SCR1);
    const rd = dstRegOr(dst, SCR0);
    try code.append(allocator, enc.precision(enc.fmovGprToD(0, ra), single));
    try code.append(allocator, enc.precision(enc.fmovGprToD(1, rb), single));
    switch (op) {
        .fadd => try code.append(allocator, enc.precision(enc.faddD(0, 0, 1), single)),
        .fsub => try code.append(allocator, enc.precision(enc.fsubD(0, 0, 1), single)),
        .fmul => try code.append(allocator, enc.precision(enc.fmulD(0, 0, 1), single)),
        .fdiv => try code.append(allocator, enc.precision(enc.fdivD(0, 0, 1), single)),
        else => unreachable,
    }
    try code.append(allocator, enc.precision(enc.fmovDToGpr(rd, 0), single));
    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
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
    const ra = try emitLoadFromLoc(allocator, code, func, mode, locs[lhss[i]], SCR0);
    const rd = dstRegOr(dst, SCR0);
    switch (op) {
        .fneg => {
            try code.append(allocator, enc.precision(enc.fmovGprToD(0, ra), single));
            try code.append(allocator, enc.precision(enc.fnegD(0, 0), single));
            try code.append(allocator, enc.precision(enc.fmovDToGpr(rd, 0), single));
        },
        .fsqrt => {
            try code.append(allocator, enc.precision(enc.fmovGprToD(0, ra), single));
            try code.append(allocator, enc.precision(enc.fsqrtD(0, 0), single));
            try code.append(allocator, enc.precision(enc.fmovDToGpr(rd, 0), single));
        },
        .reinterpret => {
            if (single or func.insts.items(.ty)[lhss[i]] == .f32) {
                try code.append(allocator, enc.andImm(rd, ra, comptime enc.LogicalImm64.lowMask(0xffffffff).?));
            } else if (rd != ra) try code.append(allocator, enc.movReg(rd, ra));
        },
        .float_resize => {
            const from = try precisionOf(func.insts.items(.ty)[lhss[i]]);
            const to = try precisionOf(func.insts.items(.ty)[i]);
            try code.append(allocator, enc.precision(enc.fmovGprToD(0, ra), from != .double));
            try code.append(allocator, enc.fcvt(0, to, 0, from));
            // A narrow result clears the rest of its register, so 32 bits carry a half.
            try code.append(allocator, enc.precision(enc.fmovDToGpr(rd, 0), to != .double));
        },
        .u64_to_f64, .i64_to_f64 => {
            const word = if (op == .u64_to_f64) enc.ucvtfD(0, ra) else enc.scvtfD(0, ra);
            // Clear only the FP precision bit. The integer stays 64-bit.
            try code.append(allocator, if (single) word & ~@as(u32, 1 << 22) else word);
            try code.append(allocator, enc.precision(enc.fmovDToGpr(rd, 0), single));
        },
        .f64_to_u64, .f64_to_i64 => {
            try code.append(allocator, enc.fmovGprToD(0, ra));
            try code.append(allocator, if (op == .f64_to_u64) enc.fcvtzuD(rd, 0) else enc.fcvtzsD(rd, 0));
        },
        else => unreachable,
    }
    if (dst.tag != .reg) try emitStoreToLoc(allocator, code, dst, rd);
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

pub fn shifted(allocator: Allocator, code: *std.ArrayListUnmanaged(u32), func: *const Function, mode: CodegenMode, locs: []const Loc, p: u32, i: u32) CodegenError!void {
    const ops = func.insts.items(.op);
    const lhs = func.insts.items(.lhs);
    const rhs = func.insts.items(.rhs);
    std.debug.assert(mode == .native and (ops[i] != .sub or rhs[i] == p));
    const other = if (rhs[i] == p) lhs[i] else rhs[i];
    const k: u6 = @intCast(func.constValueAt(rhs[p]));
    const right = ops[p] == .lsr;
    const rd = dstRegOr(locs[i], SCR0);
    const rm = try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[lhs[p]], SCR0);
    const word = inst: {
        if (right and ops[i] == .bit_and and ops[other] == .const_u64) {
            const mask = func.constValueAt(other);
            const width = @ctz(~mask);
            if (width < 64 and mask & (mask +% 1) == 0) {
                if (enc.BitRange.init(k, width)) |range| break :inst enc.ubfx(rd, rm, range);
            }
        }
        const rn = try emit.emitLoadFromLocZero(allocator, code, func, mode, locs[other], SCR1);
        break :inst switch (ops[i]) {
            .add => enc.addRegShift(rd, rn, rm, right, k),
            .sub => enc.subRegShift(rd, rn, rm, right, k),
            .bit_and => enc.andRegShift(rd, rn, rm, right, k),
            .bit_or => enc.orrRegShift(rd, rn, rm, right, k),
            .bit_xor => enc.eorRegShift(rd, rn, rm, right, k),
            else => unreachable,
        };
    };
    try code.append(allocator, word);
    if (locs[i].tag != .reg) try emitStoreToLoc(allocator, code, locs[i], rd);
}

// Recognize countLimb's complete SWAR identity. Definitions precede their
// dependent shifts even when commutative operands change order.
const Pattern = struct {
    f: *const Function,
    ops: []const ssa.Op,
    l: []const u32,
    r: []const u32,
    fn lit(p: Pattern, v: u32, k: u64) bool {
        return p.ops[v] == .const_u64 and p.f.constValueAt(v) == k;
    }
    fn with(p: Pattern, v: u32, tag: ssa.Op, k: u64) ?u32 {
        if (p.ops[v] != tag) return null;
        if (p.lit(p.r[v], k)) return p.l[v];
        if (tag != .lsr and tag != .sub and p.lit(p.l[v], k)) return p.r[v];
        return null;
    }
    // After the highest one is smeared through the word, the complement
    // has exactly the leading zeros set. Every stage must use its own input twice.
    fn leading(p: Pattern, comptime Word: type, inverse: u32) ?u32 {
        const ones = std.math.maxInt(Word);
        var v = p.with(inverse, .bit_xor, ones) orelse return null;
        var shift: u64 = @bitSizeOf(Word) / 2;
        while (shift != 0) : (shift >>= 1) {
            if (p.ops[v] != .bit_or) return null;
            const x = @min(p.l[v], p.r[v]);
            if (p.with(@max(p.l[v], p.r[v]), .lsr, shift) != x) return null;
            v = x;
        }
        // Without the input mask, upper bits can enter the low word during smearing.
        return if (Word == u32) p.with(v, .bit_and, ones) else v;
    }
    fn narrow(p: Pattern, comptime Word: type, v: u32) ?u32 {
        return if (Word == u32) p.with(v, .bit_and, std.math.maxInt(Word)) else v;
    }
    fn count(p: Pattern, i: u32, comptime Word: type) ?Unary {
        const ones = std.math.maxInt(Word);
        // The multiply accumulates byte totals modulo the word width. Without
        // truncation, shifting the full product would leave extra high bits.
        const product = p.narrow(Word, p.with(i, .lsr, @bitSizeOf(Word) - 8) orelse return null) orelse return null;
        const bytes = p.with(product, .mul, 0x0101010101010101 & ones) orelse return null;
        const sum = p.narrow(Word, p.with(bytes, .bit_and, 0x0f0f0f0f0f0f0f0f & ones) orelse return null) orelse return null;
        if (p.ops[sum] != .add) return null;
        const groups = @min(p.l[sum], p.r[sum]);
        if (p.with(@max(p.l[sum], p.r[sum]), .lsr, 4) != groups) return null;
        const pairs = p.narrow(Word, groups) orelse return null;
        if (p.ops[pairs] != .add) return null;
        const a = p.with(p.l[pairs], .bit_and, 0x3333333333333333 & ones) orelse return null;
        const b = p.with(p.r[pairs], .bit_and, 0x3333333333333333 & ones) orelse return null;
        const dif = @min(a, b);
        if (p.with(@max(a, b), .lsr, 2) != dif) return null;
        const sub = p.narrow(Word, dif) orelse return null;
        if (p.ops[sub] != .sub) return null;
        const x = p.l[sub];
        const half_bits = p.with(p.r[sub], .bit_and, 0x5555555555555555 & ones) orelse return null;
        if (p.with(half_bits, .lsr, 1) != x) return null;
        if (p.leading(Word, x)) |source| return .{ .kind = if (Word == u32) .clz32 else .clz, .src = source };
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
};

const Unary = struct { kind: emit.Scalar, src: u32 };

// Present a unary use to register allocation without changing shared SSA.
pub fn scalarize(scratch: Allocator, original: *const Function, lowered: *?Function, cssc: bool) ![]emit.Scalar {
    const f = if (lowered.*) |*v| v else original;
    const p = Pattern{ .f = f, .ops = f.insts.items(.op), .l = f.insts.items(.lhs), .r = f.insts.items(.rhs) };
    var kinds: []emit.Scalar = &.{};
    for (p.ops, 0..) |op, idx| {
        const i: u32 = @intCast(idx);
        const match = switch (op) {
            .lsr => p.count(i, u64) orelse p.count(i, u32),
            .select => if (cssc) p.absolute(i) else null,
            else => null,
        } orelse continue;
        if (!cssc and match.kind != .clz and match.kind != .clz32) continue;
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
            .add, .sub, .bit_xor, .bit_and, .bit_or, .mul, .lsr, .cmp_lt, .cmp_le => {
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
