//! One native function after frame.finish. Local branches are resolved,
//! module relocations still occupy opaque NOP runs. SFI is kept verbatim.
const std = @import("std");
const enc = @import("enc.zig");
const types = @import("types.zig");
const math = std.math;
pub const Rounding = enum { strict, contract };
pub const Patches = struct {
    /// Producer PCs with a sole use in the next instruction, proved by SSA.
    last_use: []const u32 = &.{},
    calls: []types.CallPatch = &.{},
    functions: []types.FnAddrPatch = &.{},
    rodata: []types.RodataPatch = &.{},
    globals: []types.GlobalPatch = &.{},
    externs: []types.ExternPatch = &.{},
    landings: []types.Landing = &.{},
    /// Filled when as long as the words: where each old word went, NONE inside
    /// a rewrite whose middle has no counterpart. `peephole_check` reads it.
    cuts: []u32 = &.{},
    /// How many of the returned words are literals behind the code.
    literals: ?*u32 = null,
};

fn rd(w: u32) u5 {
    return @truncate(w);
}

fn rn(w: u32) u5 {
    return @truncate(w >> 5);
}

fn rm(w: u32) u5 {
    return @truncate(w >> 16);
}

const Branch = enum {
    direct,
    conditional,
    bit,

    fn decode(w: u32) ?Branch {
        if (w & 0x7c000000 == 0x14000000) return .direct;
        if (w >> 24 == 0x54 or w & 0x7e000000 == 0x34000000) return .conditional;
        if (w & 0x7e000000 == 0x36000000) return .bit;
        return null;
    }

    fn target(self: Branch, w: u32, i: usize) i64 {
        const s: i32 = @bitCast(w);
        const d = switch (self) {
            .direct => (s << 6) >> 6,
            .conditional => (s << 8) >> 13,
            .bit => (s << 13) >> 18,
        };
        return @as(i64, @intCast(i)) + d;
    }

    fn relocate(self: Branch, w: u32, d: i64) u32 {
        // Monotone compaction cannot increase branch distance.
        const bits: u32 = @bitCast(@as(i32, @intCast(d)));
        const mask: u32 = switch (self) {
            .direct => 0x03ffffff,
            .conditional => 0x00ffffe0,
            .bit => 0x0007ffe0,
        };
        return (w & ~mask) | ((bits << @as(u5, if (self == .direct) 0 else 5)) & mask);
    }
};
/// A constant that `emitImm64` builds from halfwords: how many words, and what it is.
const Constant = struct {
    words: u32,
    value: u64,

    /// Two words are as fast as a load, and their literal would take the room of two.
    const least = 3;

    fn init(w: []const u32, entries: anytype) ?Constant {
        if (w[0] & 0xff800000 != 0xd2800000) return null;
        var c: Constant = .{ .words = 1, .value = part(w[0]) };
        while (c.words < w.len and
            w[c.words] & 0xff80001f == 0xf2800000 | @as(u32, rd(w[0])) and
            entries[c.words].incoming == 0) : (c.words += 1)
        {
            const shift: u6 = @intCast((w[c.words] >> 21 & 3) * 16);
            c.value = c.value & ~(@as(u64, 0xffff) << shift) | part(w[c.words]);
        }
        return if (c.words < least) null else c;
    }

    fn part(w: u32) u64 {
        return @as(u64, w >> 5 & 0xffff) << @intCast((w >> 21 & 3) * 16);
    }
};

fn move(w: u32) bool {
    return w & 0xffe0ffe0 == 0xaa0003e0;
}

fn identity(w: u32) bool {
    return (move(w) and rd(w) == rm(w)) or (w & 0xffbffc00 == 0x91000000 and rd(w) == rn(w));
}

// Bounded straight-line proof. Unknown words including pending calls
// are barriers. A pair returns in x0 and x1, with x18 reserved.
fn dead(words: []const u32, t: u5, fp: bool) bool {
    for (words[0..@min(words.len, 12)]) |w| {
        if (w == enc.RET) return if (fp) t > 0 and t < 8 else t > 1 and t < 18;
        if (fp) {
            if (w & 0xfffffc00 == enc.fmovDToGpr(0, 0) and rn(w) != t) continue;
            return w & 0xfffffc00 == enc.fmovGprToD(0, 0) and rd(w) == t;
        }
        if (w & 0xfffffc00 == enc.fmovGprToD(0, 0)) {
            if (rn(w) == t) return false;
            continue;
        }
        // A scaled LDR D or STR D reads only the address from the integer
        // bank. Its data register never reads or overwrites the same-numbered X.
        if (w & 0xff800000 == enc.strD(0, 0, 0)) {
            if (rn(w) == t) return false;
            continue;
        }
        // Scalar FMUL, FDIV, FADD, FSUB and FSQRT have no integer operands.
        if (w & 0xffe0cc00 == enc.fmulD(0, 0, 0) or w & 0xfffffc00 == enc.fsqrtD(0, 0)) continue;
        if (move(w)) {
            if (rm(w) == t) return false;
        } else if (w & 0xff800000 == 0xd2800000 or
            w & 0xff800000 == 0x92800000 or
            w & 0xfffffc00 == enc.fmovDToGpr(0, 0))
        {
            // MOVZ, MOVN and a move from a double read no integer register.
        } else if (w & 0xff000000 == 0x8b000000 or w & 0xff000000 == 0xcb000000) {
            if (rn(w) == t or rm(w) == t) return false;
        } else if (w & 0xff800000 == 0x91000000 or w & 0xff800000 == 0xd1000000 or w & 0xffc00000 == 0xf9400000 or
            w & 0xffc00000 == 0xd3400000 or w & 0xffc00000 == 0x93400000)
        {
            if (rn(w) == t) return false;
        } else return false;
        if (rd(w) == t) return true;
    }
    return false;
}

/// LDR D and STR D move the same eight bytes as a transfer through X. A store
/// must still use the original address, even if the temporary dies right after it.
fn floatMemory(a: u32, b: u32, tail: []const u32) ?u32 {
    const t = rd(a);
    if (t == 31) return null;
    if (a & 0xffc00000 == enc.ldr64Imm(0, 0, 0) and b == enc.fmovGprToD(rd(b), t)) {
        if (dead(tail, t, false)) return enc.ldrD(rd(b), rn(a), @truncate(a >> 10));
    }
    if (a == enc.fmovDToGpr(t, rn(a)) and b & 0xffc0001f == enc.str64Imm(t, 0, 0) and rn(b) != t) {
        if (dead(tail, t, false)) return enc.strD(rn(a), rn(b), @truncate(b >> 10));
    }
    return null;
}

fn arithmetic(a: u32, b: u32, tail: []const u32, last_use: bool, rounding: Rounding) ?u32 {
    const t = rd(a);
    const d = rd(b);
    const op = b & 0xffe0fc00;
    const fp = a & 0xffe0fc00 == 0x1e600800;
    if (fp) {
        if (rounding == .strict or (op != 0x1e602800 and op != 0x1e603800)) return null;
    } else if (t == 31 or (op != 0x8b000000 and op != 0xcb000000)) return null;
    const sub = op == 0xcb000000 or op == 0x1e603800;
    const c = if (rm(b) == t) rn(b) else if (!sub and rn(b) == t) rm(b) else return null;
    if (c == t or (d != t and !last_use and !dead(tail, t, fp))) return null;
    if (fp) return if (sub) enc.fmsubD(d, rn(a), rm(a), c) else enc.fmaddD(d, rn(a), rm(a), c);
    if (a & 0xffe0fc00 == 0x9b007c00) {
        return if (sub) enc.msubReg(d, rn(a), rm(a), c) else enc.maddReg(d, rn(a), rm(a), c);
    }
    if (a & 0xffc00000 == 0xd3400000) {
        const k: u6 = 0 -% @as(u6, @truncate(a >> 16));
        if (a == enc.lslImm(t, rn(a), k)) {
            return if (sub) enc.subRegShift(d, c, rn(a), .lsl, k) else enc.addRegShift(d, c, rn(a), .lsl, k);
        }
    }
    return null;
}

/// Of a word, a half word or a whole vector at a fixed distance from a register.
const Access = struct {
    load: bool,
    offset: i32,
    width: u8,

    fn decode(w: u32) ?Access {
        if (w & 0xff800000 == 0x3d800000) {
            return .{ .load = w & 0x400000 != 0, .offset = @intCast((w >> 10 & 4095) * 16), .width = 16 };
        }
        const width: u8 = if (w >> 30 & 1 == 1) 8 else 4;
        const offset: i32 = if (w & 0xbf800000 == 0xb9000000)
            @intCast((w >> 10 & 4095) * width)
        else if (w & 0xbfa00c00 == 0xb8000000)
            @as(i9, @bitCast(@as(u9, @truncate(w >> 12))))
        else
            return null;
        return .{ .load = w & 0x400000 != 0, .offset = offset, .width = width };
    }
};

/// Two neighbours in memory at once, whichever comes first in the code: the processor promises no order for the two of
/// a pair, and nothing that needs one is a plain access.
fn pair(a: u32, b: u32) ?u32 {
    if (rn(a) != rn(b)) return null;
    const x = Access.decode(a) orelse return null;
    const y = Access.decode(b) orelse return null;
    if (x.load != y.load or x.width != y.width) return null;
    // The first load must leave the address to the second one.
    if (x.load and (rd(a) == rd(b) or (x.width != 16 and rn(a) != 31 and rd(a) == rn(a)))) return null;
    const low, const high, const start = if (x.offset + x.width == y.offset)
        .{ rd(a), rd(b), x.offset }
    else if (y.offset + y.width == x.offset)
        .{ rd(b), rd(a), y.offset }
    else
        return null;
    if (@mod(start, x.width) != 0) return null;
    const off = math.cast(i7, @divExact(start, x.width)) orelse return null;
    return switch (x.width) {
        4 => if (x.load) enc.ldp32(low, high, rn(a), off) else enc.stp32(low, high, rn(a), off),
        8 => if (x.load) enc.ldp64(low, high, rn(a), off) else enc.stp64(low, high, rn(a), off),
        else => if (x.load) enc.ldpQ(low, high, rn(a), off) else enc.stpQ(low, high, rn(a), off),
    };
}

/// What an instruction reads and writes, a bit for each integer register and above them one for each vector. 31 stands
/// for zero and for the stack pointer, and a field that is no register may be counted as one: too much is safe.
const Registers = struct {
    reads: u64,
    writes: u64,

    fn integer(r: u5) u64 {
        return @as(u64, 1) << r;
    }

    /// The one that an access moves.
    fn moved(w: u32, x: Access) u64 {
        return integer(rd(w)) << if (x.width == 16) 32 else 0;
    }

    /// For arithmetic. Null for everything else, also for the place of a word that is still to come.
    fn of(w: u32) ?Registers {
        const d = integer(rd(w));
        const n = integer(rn(w));
        const m = integer(rm(w));
        if (w & 0x0e000000 == 0x0e000000) {
            // A table of several vectors names the first one only, and a lane of another vector takes a bit of its
            // name.
            if (w & 0xbfe08c00 == 0x0e000000 and w & 0x6000 != 0 or w & 0x9f000400 == 0x0f000000) return null;
            const third = if (w & 0x1f000000 == 0x1f000000 or w >> 24 == 0xce) integer(@truncate(w >> 10)) else 0;
            // Some take a number from an integer register or leave one there.
            const both = 1 << 32 | 1;
            return .{ .reads = (n | m | third) * both, .writes = d * both };
        }
        if (w & 0x0e000000 == 0x0a000000) {
            const third = if (w & 0x1f000000 == 0x1b000000) integer(@truncate(w >> 10)) else 0;
            return .{ .reads = n | m | third, .writes = d };
        }
        return switch (w >> 23 & 63) {
            0b100010, 0b100011, 0b100100 => .{ .reads = n, .writes = d },
            // Some of these keep a part of what the register held.
            0b100101 => .{ .reads = d, .writes = d },
            0b100110 => .{ .reads = n | d, .writes = d },
            0b100111 => .{ .reads = n | m, .writes = d },
            else => null,
        };
    }

    /// For a plain load of one register, integer or vector, at a fixed distance from another.
    fn loaded(w: u32) ?Registers {
        const vector = w & 0x04000000 != 0;
        const at = w & 0x3b000000 == 0x39000000 or w & 0x3b200c00 == 0x38000000;
        const opc = w >> 22 & 3;
        if (!at or opc != 1 and !(vector and opc == 3)) return null;
        return .{ .reads = integer(rn(w)), .writes = integer(rd(w)) << if (vector) 32 else 0 };
    }
};
/// How many words may stand between two accesses that become one. A turn of a hash is a product, a sum, a rotation, a
/// product and a mask.
const reach = 6;

/// A spilled vector can stay in the scratch register across arithmetic that leaves it and SP alone.
fn lastReload(w: []const u32, entries: anytype) usize {
    if (rn(w[0]) != 31) return 0;
    const x = Access.decode(w[0]) orelse return 0;
    if (!x.load or x.width != 16) return 0;
    const keep = Registers.integer(31) | Registers.moved(w[0], x);
    var last: usize = 0;
    for (1..@min(w.len, reach + 2)) |k| {
        if (entries[k].incoming != 0) break;
        if (w[k] == w[0]) {
            last = k;
            continue;
        }
        const r = Registers.of(w[k]) orelse break;
        if (r.writes & keep != 0) break;
    }
    return last;
}

/// The place of a neighbour in memory that can come next to the access `w[0]`: a load goes up to the first one, over
/// arithmetic and other loads, and for a store the first one goes down to it, over arithmetic. Null too if it is next
/// to it already.
fn neighbour(w: []const u32, entries: anytype) ?usize {
    const a = w[0];
    const x = Access.decode(a) orelse return null;
    var between: Registers = .{ .reads = 0, .writes = 0 };
    for (1..@min(w.len, reach + 2)) |k| {
        if (entries[k].incoming != 0) return null;
        if (pair(a, w[k]) == null) {
            const r = Registers.of(w[k]) orelse (if (x.load) Registers.loaded(w[k]) else null) orelse return null;
            between.reads |= r.reads;
            between.writes |= r.writes;
            continue;
        }
        if (k == 1) return null;
        const base = Registers.integer(rn(a));
        const lost = if (x.load)
            (between.writes & base) | ((between.reads | between.writes) & Registers.moved(w[k], x))
        else
            between.writes & (base | Registers.moved(a, x));
        return if (lost == 0) k else null;
    }
    return null;
}

// Hoist the second access over one scratch-register copy. Stores can
// consume the original source directly. Loads cannot change the copy.
fn pairAcrossMove(a: u32, copy: u32, b: u32) ?u32 {
    const dst = rd(copy);
    if (dst >= 18 or dst == rn(b) or dst == rm(copy)) return null;
    const access = Access.decode(b) orelse return null;
    if (access.width == 16) return null;
    if (access.load and (rd(b) == dst or rd(b) == rm(copy))) return null;
    const forwarded = if (rd(b) == dst) (b & ~@as(u32, 31)) | rm(copy) else b;
    return pair(a, forwarded);
}

fn narrow32(a: u32, b: u32, tail: []const u32, last_use: bool) ?u32 {
    // `and xD, xT, #0xffffffff` (N=1, immr=0, imms=31 => 0x9240_7C00).
    if (b & 0xffff_fc00 != 0x9240_7c00) return null;
    const t = rd(a);
    const d = rd(b);
    if (t == 31 or d == 31 or rn(b) != t) return null;
    const is_alu_reg = a & 0xBFE0_0000 == 0x8B00_0000 and (a >> 10 & 63) < 32;
    const is_alu_imm = a & 0xBF80_0000 == 0x9100_0000 and rn(a) != 31;
    const is_mul = a & 0xFFE0_0000 == 0x9B00_0000;
    if (!is_alu_reg and !is_alu_imm and !is_mul) return null;
    if (d != t and !last_use and !dead(tail, t, false)) return null;
    return (a & 0x7FFF_FFE0) | d;
}

/// `ldrb wT; sxtb xD, wT`, and the same with 2 and 4 bytes: the load that brings the sign with it.
fn signedLoad(a: u32, b: u32, tail: []const u32, last_use: bool) ?u32 {
    const size = a >> 30;
    // LDR with an unsigned offset, with a small signed one, and with a register.
    if (size == 3 or
        (a & 0x3FC0_0000 != 0x3940_0000 and a & 0x3FE0_0C00 != 0x3840_0000 and a & 0x3FE0_0C00 != 0x3860_0800))
    {
        return null;
    }
    const last = (@as(u32, 8) << @intCast(size)) - 1;
    const t = rd(a);
    if (b & 0xFFFF_FC00 != 0x9340_0000 | last << 10 or rn(b) != t or t == 31 or rd(b) == 31) return null;
    if (rd(b) != t and !last_use and !dead(tail, t, false)) return null;
    return (a & ~@as(u32, 0x00C0_001F)) | 0x0080_0000 | rd(b);
}

fn subCompare(a: u32, b: u32) ?u32 {
    const r = rd(a);
    if (r == 31) return null;
    if (a & 0xFFE0_0000 == 0xCB00_0000 and r != rn(a) and r != rm(a) and b == (a | 0x2000_001F))
        return a | 0x2000_0000;
    if (a & 0xFF80_0000 == 0xD100_0000 and rn(a) != 31 and r != rn(a) and b == (a | 0x2000_001F))
        return a | 0x2000_0000;
    return null;
}

fn addOverflow(a: u32, b: u32, c: u32) ?[2]u32 {
    const r = rd(a);
    if (r == 31) return null;
    const adds: u32 = blk: {
        if (a & 0xFFE0_FC00 == 0x8B00_0000) {
            const x = rn(a);
            const y = rm(a);
            const match_x = r != x and x != 31 and b == enc.cmpReg(r, x);
            const match_y = r != y and y != 31 and b == enc.cmpReg(r, y);
            if (!match_x and !match_y) return null;
            break :blk a | 0x2000_0000;
        }
        if (a & 0xFF80_0000 == 0x9100_0000 and rn(a) != 31) {
            const x = rn(a);
            const match_x = r != x and b == enc.cmpReg(r, x);
            const match_imm = b == (0xF100_001F | (a & 0x007F_FC00) | (@as(u32, r) << 5));
            if (!match_x and !match_imm) return null;
            break :blk a | 0x2000_0000;
        }
        return null;
    };
    if (c & 0xFF00_000E == 0x5400_0002) return .{ adds, c ^ 1 };
    // Any of the four conditional selects.
    if (c & 0xBFE0_0800 == 0x9A80_0000 and (c >> 12 & 14) == 2) return .{ adds, c ^ (1 << 12) };
    return null;
}

/// A conditional that skips one jump can branch straight to the jump's
/// destination. AL and NV are both unconditional on AArch64.
fn branchOverJump(test_word: u32, jump: u32) ?u32 {
    const kind = Branch.decode(test_word) orelse return null;
    if (kind == .direct or kind.target(test_word, 0) != 2) return null;
    const distance = Branch.direct.target(jump, 0);
    if (kind == .bit) {
        if (math.cast(i14, distance) == null) return null;
    } else if (math.cast(i19, distance) == null) return null;
    const flags = test_word >> 24 == 0x54;
    if (flags and test_word & 14 == 14) return null;
    return kind.relocate(test_word ^ (if (flags) @as(u32, 1) else 1 << 24), distance);
}

/// `adc xR, xzr, xzr; cbz/cbnz xR`: the flags have the carry already. They stay as they were, so whoever reads them
/// behind the branch reads the same.
fn carryBranch(a: u32, b: u32) ?u32 {
    if (a & 0xFFFF_FFE0 != 0x9A1F_03E0 or rd(a) == 31 or b & 0xFE00_001F != 0xB400_0000 | @as(u32, rd(a))) return null;
    // Without a carry (3), or with one (2).
    return 0x5400_0003 - (b >> 24 & 1) | (b & 0x00FF_FFE0);
}

/// `and xT, xN, #1 << k; cbz/cbnz xT`: the branch that asks one bit, for a target `distance` words from the second.
fn bitBranch(a: u32, b: u32, distance: i64) ?u32 {
    const t = rd(a);
    // One bit alone, turned to its place.
    if (a & 0xFFC0_FC00 != 0x9240_0000 or t == 31 or rn(a) == 31 or b & 0xFE00_001F != 0xB400_0000 | @as(u32, t)) {
        return null;
    }
    // Words go and none come, so the target only gets nearer.
    if (distance < -(1 << 13) or distance >= 1 << 13) return null;
    const k = 64 - (a >> 16 & 63) & 63;
    return 0x3600_0000 | (k >> 5) << 31 | (b & 0x0100_0000) | (k & 31) << 19 | Branch.bit.relocate(0, distance) | rn(a);
}

fn flagsDead(words: []const u32) bool {
    for (words[0..@min(words.len, 32)]) |w| {
        if (w == enc.RET or w & 0xFFE0_001F == 0xD420_0000 or
            w & 0xBF80_0000 == 0xB100_0000 or w & 0xBF20_0000 == 0xAB00_0000) return true;
        if (move(w) or
            w >> 24 == 0x58 or
            w & 0xff800000 == 0xf2800000 or
            w & 0xff800000 == 0xd2800000 or
            Access.decode(w) != null or
            w & 0xBF80_0000 == 0x9100_0000 or
            w & 0xBF00_0000 == 0x8B00_0000 or
            w & 0xFF00_0000 == 0x9B00_0000 or
            w & 0xFF00_0000 == 0xAA00_0000 or
            w & 0xFF80_0000 == 0xB200_0000 or
            w & 0xFF80_0000 == 0x9200_0000 or
            w & 0xFFC0_0000 == 0xD340_0000 or
            w & 0xFFC0_0000 == 0x9340_0000) continue;
        return false;
    }
    return false;
}

/// Non-flag-modifying pure integer ALU op that neither reads nor writes `reg`.
fn preservesFlagsAndReg(w: u32, reg: u5) bool {
    if (rd(w) == reg or rd(w) == 31) return false;
    // ADD/SUB immediate (non-flag-setting): 0x91... / 0xD1...
    if (w & 0xBF80_0000 == 0x9100_0000) return rn(w) != reg;
    // ADD/SUB shifted register (non-flag-setting): 0x8B... / 0xCB...
    if (w & 0xBF20_0000 == 0x8B00_0000) return rn(w) != reg and rm(w) != reg;
    // MOVZ/MOVK
    if (w & 0xFF80_0000 == 0xD280_0000 or w & 0xFF80_0000 == 0xF280_0000) return true;
    return false;
}

/// Fold `cset xR, cond; <0..4 flag-preserving ALU ops>; (cmp xR, #0; csel xD, xT, xF, ne/eq)+`
/// into `<0..4 ALU ops>; (csel xD, xT, xF, cond/!cond)+` when xR and NZCV are dead afterwards.
const CsetSelect = struct {
    consumed: usize,
    out_len: usize,
    words: [6]u32,
};

fn csetSelect(w: []const u32, entries: anytype, i: usize) ?CsetSelect {
    // cset xR, cond == csinc xR, xzr, xzr, invert(cond): 0x9A9F_07E0 | (inv << 12) | rd
    const a = w[0];
    if (a & 0xFFFF_0FE0 != 0x9A9F_07E0) return null;
    const r = rd(a);
    if (r == 31) return null;
    const inv_bits: u4 = @truncate(a >> 12);
    if (inv_bits >= 14) return null;
    const cond_bits: u4 = inv_bits ^ 1;

    var res: CsetSelect = .{ .consumed = 0, .out_len = 0, .words = undefined };
    var k: usize = 1;
    while (k < w.len and k <= 5 and k - 1 < 4) : (k += 1) {
        if (entries[i + k].incoming != 0) return null;
        if (w[k] == enc.cmpImm(r, 0)) break;
        if (!preservesFlagsAndReg(w[k], r)) return null;
        res.words[res.out_len] = w[k];
        res.out_len += 1;
    }
    var n_sel: usize = 0;
    var overwritten = false;
    while (k + 1 < w.len and n_sel < 2) {
        if (entries[i + k].incoming != 0 or entries[i + k + 1].incoming != 0) break;
        if (w[k] != enc.cmpImm(r, 0)) break;
        const sel = w[k + 1];
        // csel xD, xT, xF, eq(0)/ne(1): 0x9A80_0000, cond in bits 15..12
        if (sel & 0xFFE0_0C00 != 0x9A80_0000) break;
        const sel_cc: u4 = @truncate(sel >> 12);
        if (sel_cc != 0 and sel_cc != 1) break;
        if (rn(sel) == r or rm(sel) == r) break;
        const new_cc: u4 = if (sel_cc == 1) cond_bits else inv_bits;
        res.words[res.out_len] = (sel & ~@as(u32, 0xF000)) | (@as(u32, new_cc) << 12);
        res.out_len += 1;
        k += 2;
        n_sel += 1;
        if (rd(sel) == r) {
            overwritten = true;
            break;
        }
    }
    if (n_sel == 0) return null;
    const tail = w[k..];
    if (!overwritten and !dead(tail, r, false)) return null;
    if (!flagsDead(tail)) return null;
    res.consumed = k;
    return res;
}

fn diamond(w: []const u32) ?u32 {
    if (w[0] & 0xfffffff0 != 0x54000060 or w[2] != enc.b(2) or rd(w[1]) != rd(w[3])) return null;
    const bits: u4 = @truncate(w[0]);
    if (bits == 6 or bits == 7 or bits >= 14) return null;
    const cond: types.Cond = @fromBackingInt(bits);
    const d = rd(w[1]);
    if (move(w[1]) and move(w[3])) return enc.csel(d, rm(w[3]), rm(w[1]), cond);
    if (w[1] == enc.movz(d, 0, 0) and w[3] == enc.movz(d, 1, 0)) return enc.cset(d, cond);
    if (w[1] == enc.movz(d, 1, 0) and w[3] == enc.movz(d, 0, 0)) return enc.cset(d, cond.invert());
    return null;
}

// CBZ preserves NZCV. Follow one already emitted back edge to prove
// the next iteration overwrites the flags before replacing AND by TST.
fn latchFlagsDead(words: []const u32, start: usize, emitted: []const u32, map: []const u32) bool {
    const tail = words[start..];
    if (flagsDead(tail)) return true;
    for (tail[0..@min(tail.len, 12)], 0..) |w, j| {
        if (w >> 26 == 0b000101) {
            const target: usize = @intCast(Branch.direct.target(w, start + j));
            return target < map.len and flagsDead(emitted[map[target]..]);
        }
        if (!move(w) and w & 0xff800000 != 0x91000000 and w & 0xff200000 != 0x8b000000) return false;
    }
    return false;
}

// AND; CBZ; ADD shifted; ADD immediate; MOV; B; LSR; MOV.
// Both paths define t and copy it to d. Use d for the speculative
// addition and preserve the intermediate register on the taken edge.
fn shiftedDiamond(w: []const u32) ?[6]u32 {
    const t = rd(w[0]);
    const x = rn(w[0]);
    const tmp = rd(w[2]);
    const d = rd(w[4]);
    if (t == 31 or x == 31 or tmp == 31 or d == 31 or
        x == t or x == d or x == tmp or t == tmp or t == d or tmp == d) return null;
    if (w[1] != enc.cbz(t, 5) or w[2] & 0xffe003ff != enc.addRegLsl(tmp, x, 0, 0) or rm(w[2]) != x or
        w[3] & 0xff8003ff != enc.addImm(t, tmp, 0, false) or w[4] != enc.movReg(d, t) or
        w[5] != enc.b(3) or w[6] & 0xffc0ffff != enc.lsrImm(t, x, 0) or w[7] != w[4]) return null;
    return .{
        w[0] | 0x6000001f,
        (w[2] & ~@as(u32, 31)) | d,
        enc.csel(tmp, tmp, d, .eq),
        (w[3] & ~@as(u32, 1023)) | (@as(u32, d) << 5) | d,
        w[6],
        enc.csel(d, t, d, .eq),
    };
}

pub fn optimize(
    allocator: std.mem.Allocator,
    words: []u32,
    rounding: Rounding,
    patches: Patches,
) types.CodegenError!usize {
    for (patches.cuts, 0..) |*to, i| to.* = @intCast(i);
    if (words.len < 2) return words.len;
    const Entry = packed struct { incoming: u2 = 0, last_use: bool = false, inside: bool = false };
    const entries = try allocator.alloc(Entry, words.len + 1);
    defer allocator.free(entries);
    @memset(entries, .{});
    for (patches.last_use) |pc| entries[pc].last_use = true;
    // The unwinder enters a landing pad without a branch word.
    for (patches.landings) |l| entries[l.pad].incoming +|= 1;
    for (words, 0..) |w, i| {
        if (Branch.decode(w)) |branch| {
            const dest = branch.target(w, i);
            if (dest < 0 or dest > words.len) return error.BranchOutOfRange;
            entries[@intCast(dest)].incoming +|= 1;
        }
        // A literal load or resolved ADR would require a separate data map.
        if (w & 0x1f000000 == 0x10000000 or w & 0x3b000000 == 0x18000000) return words.len;
    }
    const map = try allocator.alloc(u32, words.len + 1);
    defer allocator.free(map);
    // Each literal once, behind the code. `ldr` counts to its place there only at the end.
    var literals: std.ArrayListUnmanaged(u64) = .empty;
    defer literals.deinit(allocator);
    var loads: std.ArrayListUnmanaged(struct { at: u32, literal: u32 }) = .empty;
    defer loads.deinit(allocator);
    var out: u32 = 0;
    var i: usize = 0;
    while (i < words.len) {
        const w = words[i..];
        const last = lastReload(w, entries[i..]);
        if (last != 0) {
            const load = w[0];
            for (w[0 .. last + 1], 0..) |word, k| {
                map[i + k] = out;
                if (k != 0 and word == load) continue;
                words[out] = word;
                out += 1;
            }
            i += last + 1;
            continue;
        }
        if (neighbour(w, entries[i..])) |k| {
            const moved, const by: usize = if (w[0] & 0x400000 != 0)
                .{ .{ i + 1, i + k + 1 }, k - 1 }
            else
                .{ .{ i, i + k }, 1 };
            std.mem.rotate(u32, words[moved[0]..moved[1]], by);
            // Who comes in at the first of them still finds all of them.
            var ends: [reach + 1]bool = undefined;
            const last_use = ends[0 .. moved[1] - moved[0]];
            for (last_use, entries[moved[0]..moved[1]]) |*to, entry| to.* = entry.last_use;
            std.mem.rotate(bool, last_use, by);
            for (last_use, entries[moved[0]..moved[1]]) |from, *entry| entry.last_use = from;
            for (entries[i + 1 .. i + k + 1]) |*entry| entry.inside = true;
        }
        const a = w[0];
        map[i] = out;
        // The preceding word can itself be a fused bit test. The jump owns
        // the retained word for relocation, but cannot be entered separately.
        // Two consecutive jumps are the full-range edges of a long branch.
        // Only shorten a diamond with a real fallthrough.
        if (a >> 26 == 5 and
            w.len >= 2 and
            w[1] >> 26 != 5 and
            entries[i].incoming == 0 and
            out != 0 and
            map[i - 1] == out - 1)
        {
            if (branchOverJump(words[out - 1], a)) |reversed| {
                words[out - 1] = reversed;
                map[i] = out - 1;
                entries[i].inside = true;
                i += 1;
                continue;
            }
        }
        if (Constant.init(w, entries[i..])) |c| {
            const known = std.mem.findScalar(u64, literals.items, c.value) orelse literals.items.len;
            if (known == literals.items.len) try literals.append(allocator, c.value);
            try loads.append(allocator, .{ .at = out, .literal = @intCast(known) });
            @memset(map[i..][0..c.words], out);
            for (entries[i + 1 ..][0 .. c.words - 1]) |*entry| entry.inside = true;
            words[out] = 0x58000000 | @as(u32, rd(a));
            out += 1;
            i += c.words;
            continue;
        }
        if (a & 0xff800000 == 0x92000000 and w.len >= 8) {
            if (shiftedDiamond(w)) |seq| fuse: {
                for (1..8) |j| if (entries[i + j].incoming != @as(u2, @intFromBool(j == 6))) break :fuse;
                if (!dead(w[8..], rd(a), false) or !latchFlagsDead(words, i + 8, words[0..out], map[0..i])) break :fuse;
                for (seq, 0..) |word, j| {
                    map[i + j] = out;
                    words[out] = word;
                    out += 1;
                }
                @memset(map[i + 6 ..][0..2], out);
                for (entries[i + 1 ..][0..7]) |*entry| entry.inside = true;
                i += 8;
                continue;
            }
        }
        if (identity(a)) {
            i += 1;
            continue;
        }
        if (w.len >= 3 and a & 0xFFFF_0FE0 == 0x9A9F_07E0) {
            if (csetSelect(w, entries, i)) |cs| {
                for (0..cs.out_len) |j| {
                    words[out + j] = cs.words[j];
                }
                for (0..cs.consumed) |j| {
                    map[i + j] = out;
                    if (j > 0) entries[i + j].inside = true;
                }
                out += @intCast(cs.out_len);
                i += cs.consumed;
                continue;
            }
        }
        if (w.len >= 4 and
            entries[i + 1].incoming == 0 and
            entries[i + 2].incoming == 0 and
            entries[i + 3].incoming == 1)
        {
            if (diamond(w)) |sel| {
                @memset(map[i..][0..4], out);
                for (entries[i + 1 ..][0..3]) |*entry| entry.inside = true;
                words[out] = sel;
                out += 1;
                i += 4;
                continue;
            }
        }
        if (w.len >= 2 and entries[i + 1].incoming == 0) {
            const b = w[1];
            if (entries[i].last_use) {
                if (carryBranch(a, b) orelse bitBranch(a, b, Branch.conditional.target(b, 0))) |fused| {
                    map[i + 1] = out;
                    words[out] = fused;
                    out += 1;
                    i += 2;
                    continue;
                }
            }
            if (w.len >= 3 and entries[i + 2].incoming == 0) {
                if (addOverflow(a, b, w[2])) |seq| {
                    const is_branch = w[2] >> 24 == 0x54;
                    const safe = flagsDead(w[3..]) and (!is_branch or blk: {
                        const dest: usize = @intCast(Branch.conditional.target(w[2], i + 2));
                        const taken = if (dest < i) words[map[dest]..out] else words[dest..];
                        break :blk flagsDead(taken);
                    });
                    if (safe) {
                        words[out] = seq[0];
                        words[out + 1] = seq[1];
                        map[i + 1] = out + 1;
                        map[i + 2] = out + 1;
                        entries[i + 1].inside = true;
                        entries[i + 2].inside = true;
                        out += 2;
                        i += 3;
                        continue;
                    }
                }
            }
            if (pair(a, b) orelse
                subCompare(a, b) orelse
                floatMemory(a, b, w[2..]) orelse
                narrow32(a, b, w[2..], entries[i].last_use) orelse
                signedLoad(a, b, w[2..], entries[i].last_use)) |fused|
            {
                map[i + 1] = out;
                words[out] = fused;
                out += 1;
                i += 2;
                continue;
            }
            if (arithmetic(a, b, w[2..], entries[i].last_use, rounding)) |fused| {
                if (w.len >= 3 and entries[i + 2].incoming == 0) {
                    if (narrow32(fused, w[2], w[3..], entries[i + 1].last_use)) |w32| {
                        map[i + 1] = out;
                        map[i + 2] = out;
                        entries[i + 1].inside = true;
                        entries[i + 2].inside = true;
                        words[out] = w32;
                        out += 1;
                        i += 3;
                        continue;
                    }
                }
                map[i + 1] = out;
                words[out] = fused;
                out += 1;
                i += 2;
                continue;
            }
            if (move(b) and w.len >= 3 and entries[i + 2].incoming == 0) {
                if (pairAcrossMove(a, b, w[2])) |fused| {
                    words[out] = fused;
                    words[out + 1] = b;
                    map[i + 1] = out + 1;
                    map[i + 2] = out + 1;
                    entries[i + 1].inside = true;
                    entries[i + 2].inside = true;
                    out += 2;
                    i += 3;
                    continue;
                }
            }
            if (rn(a) == 31 and rn(b) == 31) {
                if (Access.decode(a)) |store| {
                    if (Access.decode(b)) |load| {
                        if (store.width == 8 and
                            load.width == 8 and
                            !store.load and
                            load.load and
                            store.offset == load.offset)
                        {
                            words[out] = a;
                            out += 1;
                            map[i + 1] = out;
                            if (rd(a) != rd(b)) {
                                words[out] = enc.movReg(rd(b), rd(a));
                                out += 1;
                            }
                            i += 2;
                            continue;
                        }
                    }
                }
            }
            // CMP immediate reads SP for Rn=31 whereas CBZ tests XZR.
            if (a == enc.cmpImm(rn(a), 0) and rn(a) != 31 and b & 0xff00001e == 0x54000000) {
                const dest: usize = @intCast(Branch.conditional.target(b, i + 1));
                const taken = if (dest < i) words[map[dest]..out] else words[dest..];
                if (flagsDead(w[2..]) and flagsDead(taken)) {
                    map[i + 1] = out;
                    words[out] = (b & 0x00ffffe0) | 0xb4000000 | ((b & 1) << 24) | rn(a);
                    out += 1;
                    i += 2;
                    continue;
                }
            }
        }
        words[out] = a;
        out += 1;
        i += 1;
    }
    map[words.len] = out;
    for (patches.cuts, map[0..patches.cuts.len], entries[0..patches.cuts.len]) |*to, pc, entry| {
        to.* = if (entry.inside) math.maxInt(u32) else pc;
    }
    if (out == words.len) return out;
    // A consumed run maps to a single PC. The last input index owns the
    // retained word (including the branch in a CMP+B.cond rewrite).
    for (0..words.len) |src| {
        const pc = map[src];
        if (pc == map[src + 1]) continue;
        const w = words[pc];
        if (Branch.decode(w)) |branch| {
            const dest = map[@intCast(branch.target(w, src))];
            words[pc] = branch.relocate(w, @as(i64, dest) - pc);
        }
    }
    inline for (.{ patches.calls, patches.functions, patches.rodata, patches.globals, patches.externs }) |list| {
        for (list) |*p| p.word_idx = map[p.word_idx];
    }
    for (patches.landings) |*l| l.* = .{ .returns = map[l.returns - 1] + 1, .pad = map[l.pad], .catches = l.catches };
    for (loads.items) |l| {
        const distance = math.cast(i19, out + 2 * l.literal - l.at) orelse return error.BranchOutOfRange;
        words[l.at] |= @as(u32, @intCast(distance)) << 5;
    }
    // Each took the place of three words or more, so there is room for all.
    for (literals.items) |value| {
        words[out..][0..2].* = .{ @truncate(value), @truncate(value >> 32) };
        out += 2;
    }
    if (patches.literals) |n| n.* = @intCast(2 * literals.items.len);
    return out;
}
