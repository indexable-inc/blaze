//! Encodes the text of aarch64 instructions, one statement at a time. Forms come from the tables below;
//! what no row covers is refused.
const std = @import("std");
const asmr = @import("../assembler.zig");
const enc = @import("enc.zig");
const simd = @import("simd_asm.zig");
const Error = asmr.Error;
const Output = asmr.Output;
const eql = std.mem.eql;
const fmt = std.fmt;
const math = std.math;
const mem = std.mem;
const meta = std.meta;

const zero_64 = "xzr";
const zero_32 = "wzr";
const blanks = " \t";
const tlbi = "tlbi";

const Width = enum { w, x };
/// Element size and count of a vector: `v0.4s` is 4 elements of size 2.
pub const Shape = struct { size: u2, q: bool };
pub const Reg = struct {
    n: u5,
    kind: union(enum) {
        gp: Width,
        sp: Width,
        fp: enum(u3) { b, h, s, d, q },
        vector: Shape,
        part: struct { size: u2, index: u8 },
        whole,
    },

    fn width(r: Reg) ?Width {
        return switch (r.kind) {
            .gp, .sp => |w| w,
            else => null,
        };
    }
};

const conds = [_][]const u8{
    "eq",
    "ne",
    "hs",
    "lo",
    "mi",
    "pl",
    "vs",
    "vc",
    "hi",
    "ls",
    "ge",
    "lt",
    "gt",
    "le",
    "al",
    "nv",
};

fn cond(s: []const u8) Error!u32 {
    for (conds, 0..) |c, i| if (eql(u8, s, c)) return @intCast(i);
    if (eql(u8, s, "cs")) return 2;
    if (eql(u8, s, "cc")) return 3;
    return error.InvalidOperands;
}

pub fn register(s: []const u8) ?Reg {
    const fixed = [_]struct { []const u8, Reg }{
        .{ "sp", .{ .n = 31, .kind = .{ .sp = .x } } },    .{ "wsp", .{ .n = 31, .kind = .{ .sp = .w } } },
        .{ zero_64, .{ .n = 31, .kind = .{ .gp = .x } } }, .{ zero_32, .{ .n = 31, .kind = .{ .gp = .w } } },
        .{ "lr", .{ .n = 30, .kind = .{ .gp = .x } } },    .{ "fp", .{ .n = 29, .kind = .{ .gp = .x } } },
    };
    for (fixed) |f| if (eql(u8, s, f[0])) return f[1];
    if (s.len < 2) return null;
    const dot = mem.findScalar(u8, s, '.');
    if (dot) |at| if (at < 2) return null;
    const digits = s[1 .. dot orelse s.len];
    if (digits.len == 0 or digits.len > 2 or (digits.len == 2 and digits[0] == '0')) return null;
    const n = fmt.parseInt(u5, digits, 10) catch return null;
    if (dot) |at| {
        if (s[0] != 'v') return null;
        const tail = s[at + 1 ..];
        if (mem.findScalar(u8, tail, '[')) |open| {
            if (tail[tail.len - 1] != ']') return null;
            const letter = tail[if (open > 0) open - 1 else return null];
            const size: u2 = @intCast(mem.findScalar(u8, "bhsd", letter) orelse return null);
            // `v0.4b[1]` names four bytes at once, which is another instruction.
            if (open != 1) return null;
            const v = asmr.evaluate(tail[open + 1 .. tail.len - 1]) catch return null;
            if (v < 0 or v >= @as(u8, 16) >> size) return null;
            return .{ .n = n, .kind = .{ .part = .{ .size = size, .index = @intCast(v) } } };
        }
        const shapes = [_]struct { []const u8, Shape }{
            .{ "8b", .{ .size = 0, .q = false } }, .{ "16b", .{ .size = 0, .q = true } },
            .{ "4h", .{ .size = 1, .q = false } }, .{ "8h", .{ .size = 1, .q = true } },
            .{ "2s", .{ .size = 2, .q = false } }, .{ "4s", .{ .size = 2, .q = true } },
            .{ "1d", .{ .size = 3, .q = false } }, .{ "2d", .{ .size = 3, .q = true } },
        };
        for (shapes) |x| if (eql(u8, tail, x[0])) return .{ .n = n, .kind = .{ .vector = x[1] } };
        return null;
    }
    return switch (s[0]) {
        'x', 'w' => if (n == 31) null else .{ .n = n, .kind = .{ .gp = if (s[0] == 'x') .x else .w } },
        'b' => .{ .n = n, .kind = .{ .fp = .b } },
        'h' => .{ .n = n, .kind = .{ .fp = .h } },
        's' => .{ .n = n, .kind = .{ .fp = .s } },
        'd' => .{ .n = n, .kind = .{ .fp = .d } },
        'q' => .{ .n = n, .kind = .{ .fp = .q } },
        'v' => .{ .n = n, .kind = .whole },
        else => null,
    };
}

fn gp(s: []const u8) Error!Reg {
    const r = register(s) orelse return error.InvalidOperands;
    return if (r.kind == .gp) r else error.InvalidOperands;
}

/// Register 31 means the stack pointer here.
fn gpSp(s: []const u8) Error!Reg {
    const r = register(s) orelse return error.InvalidOperands;
    if (r.kind == .sp or (r.kind == .gp and r.n != 31)) return r;
    return error.InvalidOperands;
}

pub fn need(ok: bool) Error!void {
    if (!ok) return error.InvalidOperands;
}

fn wide(s: []const u8) Error!u32 {
    const r = try gp(s);
    try need(r.kind.gp == .x);
    return r.n;
}

fn narrow(s: []const u8) Error!u32 {
    const r = try gp(s);
    try need(r.kind.gp == .w);
    return r.n;
}

/// Registers of one width.
fn same(list: []const []const u8, out: []u32) Error!u32 {
    const first = (try gp(list[0])).kind.gp;
    try need(list.len <= out.len);
    for (list, out[0..list.len]) |s, *n| {
        const r = try gp(s);
        try need(r.kind.gp == first);
        n.* = r.n;
    }
    return @intFromBool(first == .x);
}

pub fn number(s: []const u8) Error!i128 {
    return asmr.evaluate(if (s.len != 0 and s[0] == '#') s[1..] else s);
}

fn isNumber(s: []const u8) bool {
    return s.len != 0 and (s[0] == '#' or (register(s) == null and mem.findScalar(u8, "0123456789-(~", s[0]) != null));
}

/// An unsigned immediate of so many bits.
pub fn unsigned(s: []const u8, bits: u5) Error!u32 {
    const v = try number(s);
    if (v < 0 or v >= @as(i128, 1) << bits) return error.ImmediateRange;
    return @intCast(v);
}

const Extension = struct { kind: union(enum) { shift: u2, extend: u3 }, amount: ?u8 };

fn extension(s: []const u8) Error!Extension {
    const end = mem.findAny(u8, s, " \t#") orelse s.len;
    const rest = mem.trim(u8, s[end..], blanks);
    const amount: ?u8 = if (rest.len == 0) null else @intCast(try unsigned(rest, 6));
    for ([_][]const u8{ "lsl", "lsr", "asr", "ror" }, 0..) |name, i| {
        if (eql(u8, s[0..end], name)) {
            return .{ .kind = .{ .shift = @intCast(i) }, .amount = amount orelse return error.InvalidOperands };
        }
    }
    for ([_][]const u8{ "uxtb", "uxth", "uxtw", "uxtx", "sxtb", "sxth", "sxtw", "sxtx" }, 0..) |name, i| {
        if (eql(u8, s[0..end], name)) return .{ .kind = .{ .extend = @intCast(i) }, .amount = amount };
    }
    return error.InvalidOperands;
}

/// N:immr:imms of an immediate of the logical instructions.
fn bitmask(value: u64, sf: u32) ?u32 {
    const v = if (sf == 1) value else blk: {
        const half = value & 0xffff_ffff;
        break :blk half << 32 | half;
    };
    const f = enc.encodeLogicalImm64(v) orelse return null;
    if (sf == 0 and f.n != 0) return null;
    return @as(u32, f.n) << 12 | @as(u32, f.immr) << 6 | f.imms;
}

const Memory = struct {
    base: u32,
    kind: union(enum) {
        offset: i128,
        pre: i128,
        post: i128,
        /// After it, `x2` instead of a number.
        post_reg: u32,
        index: struct { n: u32, option: u32, shifted: ?u8 },
    },
};

fn memory(ops: []const []const u8) Error!Memory {
    if (ops.len == 0 or ops.len > 2) return error.InvalidOperands;
    var s = ops[0];
    const pre = s.len != 0 and s[s.len - 1] == '!';
    if (pre) s = mem.trim(u8, s[0 .. s.len - 1], blanks);
    if (s.len < 3 or s[0] != '[' or s[s.len - 1] != ']') return error.InvalidOperands;
    var buffer: [4][]const u8 = undefined;
    const parts = try asmr.split(mem.trim(u8, s[1 .. s.len - 1], blanks), &buffer);
    if (parts.len == 0) return error.InvalidOperands;
    const b = try gpSp(parts[0]);
    try need(b.width().? == .x);
    if (ops.len == 2) {
        try need(!pre and parts.len == 1);
        if (register(ops[1]) != null) return .{ .base = b.n, .kind = .{ .post_reg = try wide(ops[1]) } };
        return .{ .base = b.n, .kind = .{ .post = try number(ops[1]) } };
    }
    if (parts.len == 1) return .{ .base = b.n, .kind = if (pre) .{ .pre = 0 } else .{ .offset = 0 } };
    if (parts.len == 2 and register(parts[1]) == null) {
        const v = try number(parts[1]);
        return .{ .base = b.n, .kind = if (pre) .{ .pre = v } else .{ .offset = v } };
    }
    try need(!pre and parts.len <= 3);
    const i = try gp(parts[1]);
    if (parts.len == 2) {
        try need(i.kind.gp == .x);
        return .{ .base = b.n, .kind = .{ .index = .{ .n = i.n, .option = 3, .shifted = null } } };
    }
    const e = try extension(parts[2]);
    const option: u32 = switch (e.kind) {
        .shift => |k| if (k == 0) 3 else return error.InvalidOperands,
        .extend => |k| k,
    };
    try need(option & 2 != 0 and (option & 1 != 0) == (i.kind.gp == .x));
    return .{ .base = b.n, .kind = .{ .index = .{ .n = i.n, .option = option, .shifted = e.amount } } };
}

/// `[x0]` and nothing else.
pub fn bare(ops: []const []const u8) Error!u32 {
    const m = try memory(ops);
    try need(ops.len == 1 and m.kind == .offset and m.kind.offset == 0);
    return m.base;
}

fn system(s: []const u8) ?u32 {
    const f = struct {
        fn f(op0: u32, op1: u32, n: u32, m: u32, op2: u32) u32 {
            return op0 << 19 | op1 << 16 | n << 12 | m << 8 | op2 << 5;
        }
    }.f;
    // `s3_3_c13_c0_2`
    if (s.len >= 9 and s[0] == 's' and (s[1] == '2' or s[1] == '3') and s[2] == '_') {
        var it = mem.splitScalar(u8, s[1..], '_');
        var v: [5]u32 = undefined;
        for (&v, 0..) |*x, i| {
            const part = it.next() orelse return null;
            const c = i == 2 or i == 3;
            if (part.len == 0 or (c and part[0] != 'c')) return null;
            x.* = fmt.parseInt(u4, part[@intFromBool(c)..], 10) catch return null;
            if (!c and i != 0 and x.* > 7) return null;
        }
        return if (it.next() == null) f(v[0], v[1], v[2], v[3], v[4]) else null;
    }
    const Row = struct { []const u8, u32, u32, u32, u32, u32 };
    const rows = [_]Row{
        .{ "nzcv", 3, 3, 4, 2, 0 },             .{ "daif", 3, 3, 4, 2, 1 },
        .{ "fpcr", 3, 3, 4, 4, 0 },             .{ "fpsr", 3, 3, 4, 4, 1 },
        .{ "tpidr_el0", 3, 3, 13, 0, 2 },       .{ "tpidrro_el0", 3, 3, 13, 0, 3 },
        .{ "tpidr_el1", 3, 0, 13, 0, 4 },       .{ "tpidr_el2", 3, 4, 13, 0, 2 },
        .{ "cntvct_el0", 3, 3, 14, 0, 2 },      .{ "cntpct_el0", 3, 3, 14, 0, 1 },
        .{ "cntfrq_el0", 3, 3, 14, 0, 0 },      .{ "cntvctss_el0", 3, 3, 14, 0, 6 },
        .{ "cntp_tval_el0", 3, 3, 14, 2, 0 },   .{ "cntp_ctl_el0", 3, 3, 14, 2, 1 },
        .{ "cntp_cval_el0", 3, 3, 14, 2, 2 },   .{ "cntv_tval_el0", 3, 3, 14, 3, 0 },
        .{ "cntv_ctl_el0", 3, 3, 14, 3, 1 },    .{ "cntv_cval_el0", 3, 3, 14, 3, 2 },
        .{ "ctr_el0", 3, 3, 0, 0, 1 },          .{ "dczid_el0", 3, 3, 0, 0, 7 },
        .{ "currentel", 3, 0, 4, 2, 2 },        .{ "spsel", 3, 0, 4, 2, 0 },
        .{ "sp_el0", 3, 0, 4, 1, 0 },           .{ "midr_el1", 3, 0, 0, 0, 0 },
        .{ "mpidr_el1", 3, 0, 0, 0, 5 },        .{ "id_aa64pfr0_el1", 3, 0, 0, 4, 0 },
        .{ "id_aa64pfr1_el1", 3, 0, 0, 4, 1 },  .{ "id_aa64zfr0_el1", 3, 0, 0, 4, 4 },
        .{ "id_aa64isar0_el1", 3, 0, 0, 6, 0 }, .{ "id_aa64isar1_el1", 3, 0, 0, 6, 1 },
        .{ "id_aa64isar2_el1", 3, 0, 0, 6, 2 }, .{ "id_aa64mmfr0_el1", 3, 0, 0, 7, 0 },
        .{ "id_aa64mmfr1_el1", 3, 0, 0, 7, 1 }, .{ "id_aa64mmfr2_el1", 3, 0, 0, 7, 2 },
        .{ "id_aa64dfr0_el1", 3, 0, 0, 5, 0 },  .{ "sctlr_el1", 3, 0, 1, 0, 0 },
        .{ "cpacr_el1", 3, 0, 1, 0, 2 },        .{ "ttbr0_el1", 3, 0, 2, 0, 0 },
        .{ "ttbr1_el1", 3, 0, 2, 0, 1 },        .{ "tcr_el1", 3, 0, 2, 0, 2 },
        .{ "spsr_el1", 3, 0, 4, 0, 0 },         .{ "elr_el1", 3, 0, 4, 0, 1 },
        .{ "esr_el1", 3, 0, 5, 2, 0 },          .{ "far_el1", 3, 0, 6, 0, 0 },
        .{ "par_el1", 3, 0, 7, 4, 0 },          .{ "mair_el1", 3, 0, 10, 2, 0 },
        .{ "vbar_el1", 3, 0, 12, 0, 0 },        .{ "contextidr_el1", 3, 0, 13, 0, 1 },
        .{ "pmccntr_el0", 3, 3, 9, 13, 0 },     .{ "pmcr_el0", 3, 3, 9, 12, 0 },
        .{ "pmcntenset_el0", 3, 3, 9, 12, 1 },  .{ "pmuserenr_el0", 3, 3, 9, 14, 0 },
        .{ "rndr", 3, 3, 2, 4, 0 },             .{ "rndrrs", 3, 3, 2, 4, 1 },
        .{ "dit", 3, 3, 4, 2, 5 },              .{ "ssbs", 3, 3, 4, 2, 6 },
        .{ "tco", 3, 3, 4, 2, 7 },              .{ "pan", 3, 0, 4, 2, 3 },
        .{ "uao", 3, 0, 4, 2, 4 },
    };
    for (rows) |r| if (eql(u8, s, r[0])) return f(r[1], r[2], r[3], r[4], r[5]);
    return null;
}

fn fixedWord(name: []const u8) ?u32 {
    const Row = struct { []const u8, u32 };
    const rows = [_]Row{
        .{ "nop", 0xd503201f },       .{ "yield", 0xd503203f },     .{ "wfe", 0xd503205f },
        .{ "wfi", 0xd503207f },       .{ "sev", 0xd503209f },       .{ "sevl", 0xd50320bf },
        .{ "xpaclri", 0xd50320ff },   .{ "esb", 0xd503221f },       .{ "csdb", 0xd503229f },
        .{ "paciaz", 0xd503231f },    .{ "paciasp", 0xd503233f },   .{ "pacibz", 0xd503235f },
        .{ "pacibsp", 0xd503237f },   .{ "autiaz", 0xd503239f },    .{ "autiasp", 0xd50323bf },
        .{ "autibz", 0xd50323df },    .{ "autibsp", 0xd50323ff },   .{ "pacia1716", 0xd503211f },
        .{ "pacib1716", 0xd503215f }, .{ "autia1716", 0xd503219f }, .{ "autib1716", 0xd50321df },
        .{ "eret", 0xd69f03e0 },      .{ "drps", 0xd6bf03e0 },      .{ "ret", 0xd65f03c0 },
        .{ "sb", 0xd50330ff },        .{ "ssbb", 0xd503309f },      .{ "pssbb", 0xd503349f },
        .{ "isb", 0xd5033fdf },       .{ "clrex", 0xd5033f5f },     .{ "bti", 0xd503241f },
        .{ "retaa", 0xd65f0bff },     .{ "retab", 0xd65f0fff },
    };
    for (rows) |r| if (eql(u8, name, r[0])) return r[1];
    return null;
}

/// Cuts a prefix off.
fn after(name: []const u8, prefix: []const u8) ?[]const u8 {
    return if (mem.startsWith(u8, name, prefix)) name[prefix.len..] else null;
}

pub const Target = struct {
    pub const word = 4;
    pub const align_is_power = true;
    pub const nop = "\x1f\x20\x03\xd5";
    /// The code after them runs only if something goes there.
    pub const last: []const []const u8 = &.{ "b", "br", "ret", "eret", "udf", "brk" };
    pub const comments: asmr.Comments = .{ .line = &.{"//"} };
    /// Darwin's assembler takes `;` as a comment and `%%` as the separator.
    pub const darwin_comments: asmr.Comments = .{ .line = &.{ "//", ";" }, .separator = "%%" };
    pub const cfa_reg: u16 = 31; // sp
    pub const cfa_offset: i64 = 0;
    pub const has_negate_ra_state = true;

    /// DWARF register number for a lower-case AArch64 register name.
    pub fn dwarfRegister(raw: []const u8) ?u16 {
        const r = register(raw) orelse return null;
        return switch (r.kind) {
            .gp => if (r.n == 31) null else r.n,
            .sp => 31,
            .fp, .whole => @as(u16, 64) + r.n,
            else => null,
        };
    }

    /// The register and symbol of an `adrp` whose `add` comes next.
    page: ?struct { rd: u5, symbol: u32 } = null,
    /// The text counts bytes itself, or an address takes more of them than it counts.
    counted: bool = false,
    addressed: bool = false,

    pub fn directive(_: *Target, _: *Output, _: []const u8, _: []const u8) Error!void {
        return error.UnknownInstruction;
    }

    pub fn instruction(t: *Target, o: *Output, name: []const u8, written: []const u8) Error!void {
        const args = try std.ascii.allocLowerString(o.a, written);
        var buffer: [8][]const u8 = undefined;
        const ops = try asmr.split(args, &buffer);
        if (t.page) |page| {
            // The two are one relocation.
            t.page = null;
            if (!eql(u8, name, "add") or ops.len != 3) return error.InvalidOperands;
            var s = ops[2];
            if (after(s, "#")) |x| s = x;
            if (after(s, ":lo12:")) |x| {
                s = x;
            } else if (mem.endsWith(u8, s, "@pageoff")) {
                s = s[0 .. s.len - 8];
            } else {
                return error.InvalidOperands;
            }
            if (asmr.marked(s, asmr.symbol_mark) != page.symbol or
                try wide(ops[0]) != page.rd or
                try wide(ops[1]) != page.rd)
            {
                return error.InvalidOperands;
            }
            try o.refs.append(o.a, .{ .at = o.here() - 4, .symbol = page.symbol, .kind = .{ .address = page.rd } });
            try o.word(0xd503201f);
            return;
        }
        if (try t.branch(o, name, ops, written)) return;
        const w = try encode(name, ops) orelse return error.UnknownInstruction;
        try o.word(w);
    }

    fn label(o: *Output, base: u32, kind: @FieldType(asmr.Fix, "kind"), written: []const u8) Error!void {
        // The name keeps its case.
        const at = if (mem.findScalarLast(u8, written, ',')) |i| i + 1 else 0;
        const name = mem.trim(u8, written[at..], blanks);
        if (!asmr.isLabel(name)) return error.InvalidOperands;
        try o.fixes.append(o.a, .{ .at = o.here(), .label = name, .kind = kind });
        try o.word(base);
    }

    fn branch(t: *Target, o: *Output, name: []const u8, ops: []const []const u8, written: []const u8) Error!bool {
        if (eql(u8, name, "b") or eql(u8, name, "bl")) {
            try need(ops.len == 1);
            const link = name.len == 2;
            if (asmr.marked(ops[0], asmr.symbol_mark)) |symbol| {
                try o.refs.append(o.a, .{ .at = o.here(), .symbol = symbol, .kind = .call });
                try o.word(if (link) 0x94000000 else 0x14000000);
            } else try label(o, if (link) 0x94000000 else 0x14000000, .b26, written);
            return true;
        }
        if (after(name, "b.") orelse if (name.len == 3 and name[0] == 'b') name[1..] else null) |c| {
            if (cond(c) catch null) |n| {
                try need(ops.len == 1);
                try label(o, 0x54000000 | n, .b19, written);
                return true;
            }
        }
        if (eql(u8, name, "cbz") or eql(u8, name, "cbnz")) {
            try need(ops.len == 2);
            const r = try gp(ops[0]);
            try label(
                o,
                0x34000000 |
                    @as(u32, @intFromBool(r.kind.gp == .x)) << 31 |
                    @as(u32, @intFromBool(name.len == 4)) << 24 |
                    r.n,
                .b19,
                written,
            );
            return true;
        }
        if (eql(u8, name, "tbz") or eql(u8, name, "tbnz")) {
            try need(ops.len == 3);
            const r = try gp(ops[0]);
            const bit = try unsigned(ops[1], if (r.kind.gp == .x) 6 else 5);
            try label(
                o,
                0x36000000 | (bit >> 5) << 31 | @as(u32, @intFromBool(name.len == 4)) << 24 | (bit & 31) << 19 | r.n,
                .b14,
                written,
            );
            return true;
        }
        if (eql(u8, name, "adr")) {
            try need(ops.len == 2);
            const rd = try wide(ops[0]);
            if (isNumber(ops[1]) and !asmr.isLabel(ops[1])) {
                const d = math.cast(i21, try number(ops[1])) orelse return error.ImmediateRange;
                t.counted = true;
                const bits: u21 = @bitCast(d);
                try o.word(0x10000000 | @as(u32, bits & 3) << 29 | @as(u32, bits >> 2) << 5 | rd);
            } else {
                try label(o, 0x10000000 | rd, .adr, written);
                // The label of a module's text can start another function, which lies anywhere: then this becomes an
                // address.
                if (o.global != null) {
                    t.addressed = true;
                    try o.word(0xd503201f);
                }
            }
            return true;
        }
        if (eql(u8, name, "adrp")) {
            try need(ops.len == 2);
            const rd = try wide(ops[0]);
            const s = if (mem.endsWith(u8, ops[1], "@page")) ops[1][0 .. ops[1].len - 5] else ops[1];
            // The page of a label depends on where the code lies.
            t.page = .{
                .rd = @intCast(rd),
                .symbol = asmr.marked(s, asmr.symbol_mark) orelse return error.InvalidOperands,
            };
            try o.word(0xd503201f);
            return true;
        }
        if (eql(u8, name, "ldr") and ops.len == 2 and ops[1].len != 0 and ops[1][0] != '[' and ops[1][0] != '=') {
            const r = register(ops[0]) orelse return error.InvalidOperands;
            const base: u32 = switch (r.kind) {
                .gp => |w| if (w == .x) 0x58000000 else 0x18000000,
                .fp => |k| switch (k) {
                    .s => 0x1c000000,
                    .d => 0x5c000000,
                    .q => 0x9c000000,
                    .b, .h => return error.InvalidOperands,
                },
                else => return error.InvalidOperands,
            };
            try label(o, base | r.n, .b19, written);
            return true;
        }
        return false;
    }

    /// The text is over: an `adrp` without its `add` stays unfinished.
    pub fn end(t: *const Target) Error!void {
        if (t.page != null or (t.counted and t.addressed)) return error.InvalidOperands;
    }
};

fn encode(name: []const u8, ops: []const []const u8) Error!?u32 {
    if (ops.len == 0) return fixedWord(name);
    inline for (.{
        control, logical,     arithmetic, moves,   fields, multiply, selects, exclusive,
        loads,   simd.encode, floats,     vectors, crypto,
    }) |group| {
        if (try group(name, ops)) |w| return w;
    }
    return null;
}

fn control(name: []const u8, ops: []const []const u8) Error!?u32 {
    const Trap = struct { []const u8, u32 };
    for ([_]Trap{
        .{ "svc", 0xd4000001 }, .{ "hvc", 0xd4000002 }, .{ "smc", 0xd4000003 }, .{ "brk", 0xd4200000 },
        .{ "hlt", 0xd4400000 },
    }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == 1);
            return x[1] | try unsigned(ops[0], 16) << 5;
        }
    }
    if (eql(u8, name, "udf")) {
        try need(ops.len == 1);
        return try unsigned(ops[0], 16);
    }
    if (eql(u8, name, "hint")) {
        try need(ops.len == 1);
        return 0xd503201f | try unsigned(ops[0], 7) << 5;
    }
    if (eql(u8, name, "bti")) {
        for ([_][]const u8{ "c", "j", "jc" }, 1..) |x, i| {
            if (ops.len == 1 and eql(u8, ops[0], x)) return 0xd503241f | @as(u32, @intCast(i)) << 6;
        }
        return error.InvalidOperands;
    }
    for ([_][]const u8{ "dsb", "dmb", "isb" }, 4..) |x, op| {
        if (eql(u8, name, x)) {
            try need(ops.len == 1);
            const names = [_][]const u8{
                "",    "oshld", "oshst", "osh", "",   "nshld", "nshst", "nsh", "", "ishld", "ishst",
                "ish", "",      "ld",    "st",  "sy",
            };
            const option = for (names, 0..) |n, i| {
                if (n.len != 0 and eql(u8, n, ops[0]) and (op != 6 or i == 15)) break @as(u32, @intCast(i));
            } else try unsigned(ops[0], 4);
            return 0xd503301f | option << 8 | @as(u32, @intCast(op)) << 5;
        }
    }
    for ([_][]const u8{ "br", "blr", "ret" }, 0..) |x, op| {
        if (eql(u8, name, x)) {
            try need(ops.len == 1);
            return 0xd61f0000 | @as(u32, @intCast(op)) << 21 | try wide(ops[0]) << 5;
        }
    }
    if (eql(u8, name, "mrs")) {
        try need(ops.len == 2);
        return 0xd5200000 | (system(ops[1]) orelse return error.InvalidOperands) | try wide(ops[0]);
    }
    if (eql(u8, name, "msr")) {
        try need(ops.len == 2);
        const State = struct { []const u8, u32, u32, u5 };
        if (isNumber(ops[1])) {
            for ([_]State{
                .{ "daifset", 3, 6, 4 }, .{ "daifclr", 3, 7, 4 }, .{ "spsel", 0, 5, 1 }, .{ "pan", 0, 4, 1 },
                .{ "uao", 0, 3, 1 },     .{ "dit", 3, 2, 1 },     .{ "ssbs", 3, 1, 1 },  .{ "tco", 3, 4, 1 },
            }) |s| {
                if (eql(u8, ops[0], s[0])) return 0xd500401f | s[1] << 16 | try unsigned(ops[1], s[3]) << 8 | s[2] << 5;
            }
            return error.InvalidOperands;
        }
        return 0xd5000000 | (system(ops[0]) orelse return error.InvalidOperands) | try wide(ops[1]);
    }
    const Cache = struct { []const u8, []const u8, u32, u32, u32, bool };
    const caches = [_]Cache{
        .{ "dc", "zva", 3, 4, 1, true },
        .{ "dc", "ivac", 0, 6, 1, true },
        .{ "dc", "isw", 0, 6, 2, true },
        .{ "dc", "cvac", 3, 10, 1, true },
        .{ "dc", "csw", 0, 10, 2, true },
        .{ "dc", "cvau", 3, 11, 1, true },
        .{ "dc", "cvap", 3, 12, 1, true },
        .{ "dc", "civac", 3, 14, 1, true },
        .{ "dc", "cisw", 0, 14, 2, true },
        .{ "ic", "ialluis", 0, 1, 0, false },
        .{ "ic", "iallu", 0, 5, 0, false },
        .{ "ic", "ivau", 3, 5, 1, true },
        .{ "at", "s1e1r", 0, 8, 0, true },
        .{ "at", "s1e1w", 0, 8, 1, true },
        .{ "at", "s1e0r", 0, 8, 2, true },
        .{ "at", "s1e0w", 0, 8, 3, true },
        .{ tlbi, "vmalle1is", 0, 0x13, 0, false },
        .{ tlbi, "vae1is", 0, 0x13, 1, true },
        .{ tlbi, "aside1is", 0, 0x13, 2, true },
        .{ tlbi, "vaae1is", 0, 0x13, 3, true },
        .{ tlbi, "vmalle1", 0, 0x17, 0, false },
        .{ tlbi, "vae1", 0, 0x17, 1, true },
        .{ tlbi, "aside1", 0, 0x17, 2, true },
        .{ tlbi, "vaae1", 0, 0x17, 3, true },
    };
    for (caches) |c| {
        if (eql(u8, name, c[0]) and eql(u8, ops[0], c[1])) {
            try need(ops.len == @as(usize, if (c[5]) 2 else 1));
            const crn: u32 = if (name[0] == 't') 8 else 7;
            return 0xd5080000 |
                c[2] << 16 |
                crn << 12 |
                (c[3] & 15) << 8 |
                c[4] << 5 |
                if (c[5]) try wide(ops[1]) else 31;
        }
    }
    if (eql(u8, name, "prfm")) {
        try need(ops.len >= 2);
        const what = ops[0];
        const op: u32 = blk: {
            if (isNumber(what)) break :blk try unsigned(what, 5);
            if (what.len != 9) return error.InvalidOperands;
            const kind: u32 = for ([_][]const u8{ "pld", "pli", "pst" }, 0..) |x, i| {
                if (eql(u8, what[0..3], x)) break @intCast(i);
            } else return error.InvalidOperands;
            const level: u32 = @intCast(mem.findScalar(u8, "123", what[4]) orelse return error.InvalidOperands);
            const once = eql(u8, what[5..], "strm");
            try need(what[3] == 'l' and (once or eql(u8, what[5..], "keep")));
            break :blk kind << 3 | level << 1 | @intFromBool(once);
        };
        return try access(0xf9800000, 3, op, ops[1..], false);
    }
    return null;
}

fn logical(name: []const u8, ops: []const []const u8) Error!?u32 {
    var list: [4][]const u8 = undefined;
    var n = name;
    var args = ops;
    if (eql(u8, name, "tst")) {
        try need(ops.len >= 2 and ops.len <= 3);
        n = "ands";
        list[0] = if ((try gp(ops[0])).kind.gp == .x) zero_64 else zero_32;
        @memcpy(list[1..][0..ops.len], ops);
        args = list[0 .. ops.len + 1];
    } else if (eql(u8, name, "mvn")) {
        const r = register(ops[0]) orelse return error.InvalidOperands;
        if (r.kind != .gp) return null;
        try need(ops.len >= 2 and ops.len <= 3);
        n = "orn";
        list[0] = ops[0];
        list[1] = if (r.kind.gp == .x) zero_64 else zero_32;
        @memcpy(list[2..][0 .. ops.len - 1], ops[1..]);
        args = list[0 .. ops.len + 1];
    }
    for ([_][]const u8{ "and", "bic", "orr", "orn", "eor", "eon", "ands", "bics" }, 0..) |x, i| {
        if (eql(u8, n, x)) {
            try need(args.len >= 3);
            const op: u32 = @intCast(i >> 1);
            const invert: u32 = @intCast(i & 1);
            const rd = register(args[0]) orelse return error.InvalidOperands;
            if (rd.width() == null) return null;
            if (isNumber(args[2])) {
                try need(args.len == 3);
                // Only `ands` keeps its result out of the stack pointer.
                const d = if (op == 3) try gp(args[0]) else try gpSp(args[0]);
                const s = try gp(args[1]);
                const w = d.width().?;
                try need(w == s.kind.gp);
                const sf: u32 = @intFromBool(w == .x);
                var v = try number(args[2]);
                const bits: u7 = if (sf == 1) 64 else 32;
                if (v >= @as(i128, 1) << bits or v < -(@as(i128, 1) << (bits - 1))) return error.ImmediateRange;
                if (invert == 1) v = ~v;
                const field = bitmask(@truncate(@as(u128, @bitCast(v))), sf) orelse return error.ImmediateRange;
                return sf << 31 | op << 29 | 0x12000000 | field << 10 | @as(u32, s.n) << 5 | d.n;
            }
            try need(args.len <= 4);
            var r: [3]u32 = undefined;
            const sf = try same(args[0..3], &r);
            return sf << 31 |
                op << 29 |
                0x0a000000 |
                invert << 21 |
                try shifted(args[3..], sf, true) |
                r[2] << 16 |
                r[1] << 5 |
                r[0];
        }
    }
    return null;
}

/// Shift kind and amount of a last operand that may be missing.
fn shifted(rest: []const []const u8, sf: u32, rotates: bool) Error!u32 {
    if (rest.len == 0) return 0;
    const e = try extension(rest[0]);
    try need(e.kind == .shift and (rotates or e.kind.shift != 3) and e.amount.? < @as(u8, 32) << @intCast(sf));
    return @as(u32, e.kind.shift) << 22 | @as(u32, e.amount.?) << 10;
}

fn arithmetic(name: []const u8, ops: []const []const u8) Error!?u32 {
    var list: [5][]const u8 = undefined;
    var n = name;
    var args = ops;
    const first = register(ops[0]) orelse return null;
    const w = first.width() orelse return null;
    const zero: []const u8 = if (w == .x) zero_64 else zero_32;
    if (eql(u8, name, "cmp") or eql(u8, name, "cmn")) {
        try need(ops.len >= 2 and ops.len <= 3);
        n = if (name[2] == 'p') "subs" else "adds";
        list[0] = zero;
        @memcpy(list[1..][0..ops.len], ops);
        args = list[0 .. ops.len + 1];
    } else if (eql(u8, name, "neg") or eql(u8, name, "negs") or eql(u8, name, "ngc") or eql(u8, name, "ngcs")) {
        try need(ops.len >= 2 and ops.len <= 3);
        n = if (eql(u8, name, "neg"))
            "sub"
        else if (eql(u8, name, "negs"))
            "subs"
        else if (name.len == 3)
            "sbc"
        else
            "sbcs";
        list[0] = ops[0];
        list[1] = zero;
        @memcpy(list[2..][0 .. ops.len - 1], ops[1..]);
        args = list[0 .. ops.len + 1];
    }
    for ([_][]const u8{ "adc", "adcs", "sbc", "sbcs" }, 0..) |x, op| {
        if (eql(u8, n, x)) {
            try need(args.len == 3);
            var r: [3]u32 = undefined;
            const sf = try same(args, &r);
            return sf << 31 | @as(u32, @intCast(op)) << 29 | 0x1a000000 | r[2] << 16 | r[1] << 5 | r[0];
        }
    }
    for ([_][]const u8{ "add", "adds", "sub", "subs" }, 0..) |x, i| {
        if (eql(u8, n, x)) {
            try need(args.len >= 3 and args.len <= 4);
            const op: u32 = @intCast(i);
            const sf: u32 = @intFromBool(w == .x);
            const sets = op & 1 != 0;
            if (isNumber(args[2])) {
                const d = if (sets) try gp(args[0]) else try gpSp(args[0]);
                const s = try gpSp(args[1]);
                try need(d.width().? == w and s.width().? == w);
                var v = try number(args[2]);
                var flip: u32 = 0;
                if (v < 0) {
                    v = -v;
                    flip = 2;
                }
                var high: u32 = 0;
                if (args.len == 4) {
                    const e = try extension(args[3]);
                    try need(e.kind == .shift and e.kind.shift == 0 and (e.amount.? == 0 or e.amount.? == 12));
                    high = @intFromBool(e.amount.? == 12);
                } else if (v >= 4096 and @mod(v, 4096) == 0) {
                    v = @divExact(v, 4096);
                    high = 1;
                }
                if (v >= 4096) return error.ImmediateRange;
                return sf << 31 |
                    (op ^ flip) << 29 |
                    0x11000000 |
                    high << 22 |
                    @as(u32, @intCast(v)) << 10 |
                    @as(u32, s.n) << 5 |
                    d.n;
            }
            const d = register(args[0]) orelse return error.InvalidOperands;
            const s = register(args[1]) orelse return error.InvalidOperands;
            const m = try gp(args[2]);
            const e: ?Extension = if (args.len == 4) try extension(args[3]) else null;
            if (d.kind == .sp or s.kind == .sp or (e != null and e.?.kind == .extend)) {
                const rd = if (sets) try gp(args[0]) else try gpSp(args[0]);
                const rn = try gpSp(args[1]);
                try need(rd.width().? == w and rn.width().? == w);
                var option: u32 = if (sf == 1) 3 else 2;
                var amount: u32 = 0;
                if (e) |by| {
                    amount = by.amount orelse 0;
                    switch (by.kind) {
                        .shift => |k| try need(k == 0),
                        .extend => |k| option = k,
                    }
                }
                try need(amount <= 4 and (m.kind.gp == .x) == (sf == 1 and option & 3 == 3));
                return sf << 31 |
                    op << 29 |
                    0x0b200000 |
                    @as(u32, m.n) << 16 |
                    option << 13 |
                    amount << 10 |
                    @as(u32, rn.n) << 5 |
                    rd.n;
            }
            var r: [3]u32 = undefined;
            _ = try same(args[0..3], &r);
            return sf << 31 | op << 29 | 0x0b000000 | try shifted(args[3..], sf, false) | r[2] << 16 | r[1] << 5 | r[0];
        }
    }
    return null;
}

fn wideMove(value: u64, sf: u32, rd: u32) ?u32 {
    const all: u64 = if (sf == 1) math.maxInt(u64) else 0xffff_ffff;
    const v = value & all;
    for (0..@as(usize, if (sf == 1) 4 else 2)) |hw| {
        const shift: u6 = @intCast(hw * 16);
        const mask = @as(u64, 0xffff) << shift;
        const field = @as(u32, @intCast(hw)) << 21 | rd;
        if (v & ~mask == 0) return sf << 31 | 0x52800000 | field | @as(u32, @intCast(v >> shift)) << 5;
    }
    for (0..@as(usize, if (sf == 1) 4 else 2)) |hw| {
        const shift: u6 = @intCast(hw * 16);
        const mask = @as(u64, 0xffff) << shift;
        const field = @as(u32, @intCast(hw)) << 21 | rd;
        if (~v & all & ~mask == 0) return sf << 31 | 0x12800000 | field | @as(u32, @intCast((~v & all) >> shift)) << 5;
    }
    return null;
}

fn moves(name: []const u8, ops: []const []const u8) Error!?u32 {
    for ([_][]const u8{ "movn", "", "movz", "movk" }, 0..) |x, opc| {
        if (eql(u8, name, x)) {
            try need(ops.len == 2 or ops.len == 3);
            const r = try gp(ops[0]);
            const sf: u32 = @intFromBool(r.kind.gp == .x);
            var hw: u32 = 0;
            if (ops.len == 3) {
                const e = try extension(ops[2]);
                try need(e.kind == .shift and
                    e.kind.shift == 0 and
                    e.amount.? % 16 == 0 and
                    e.amount.? < @as(u8, 32) << @intCast(sf));
                hw = e.amount.? / 16;
            }
            return sf << 31 |
                @as(u32, @intCast(opc)) << 29 |
                0x12800000 |
                hw << 21 |
                try unsigned(ops[1], 16) << 5 |
                r.n;
        }
    }
    if (!eql(u8, name, "mov")) return null;
    try need(ops.len == 2);
    const d = register(ops[0]) orelse return error.InvalidOperands;
    const w = d.width() orelse return null;
    const sf: u32 = @intFromBool(w == .x);
    if (isNumber(ops[1])) {
        const v = try number(ops[1]);
        const bits: u7 = if (sf == 1) 64 else 32;
        if (v >= @as(i128, 1) << bits or v < -(@as(i128, 1) << (bits - 1))) return error.ImmediateRange;
        const value: u64 = @truncate(@as(u128, @bitCast(v)));
        if (d.kind == .gp) if (wideMove(value, sf, d.n)) |x| return x;
        if (d.kind == .gp and d.n == 31) return error.ImmediateRange;
        return sf << 31 | 0x320003e0 | (bitmask(value, sf) orelse return error.ImmediateRange) << 10 | d.n;
    }
    const s = register(ops[1]) orelse return error.InvalidOperands;
    if (s.kind == .part) return null;
    try need(s.width() != null and s.width().? == w);
    if (d.kind == .sp or s.kind == .sp) {
        _ = try gpSp(ops[0]);
        _ = try gpSp(ops[1]);
        return sf << 31 | 0x11000000 | @as(u32, s.n) << 5 | d.n;
    }
    return sf << 31 | 0x2a0003e0 | @as(u32, s.n) << 16 | d.n;
}

fn fields(name: []const u8, ops: []const []const u8) Error!?u32 {
    const first = register(ops[0]) orelse return null;
    if (first.kind != .gp) return null;
    const sf: u32 = @intFromBool(first.kind.gp == .x);
    const top: u32 = if (sf == 1) 63 else 31;
    const bits: u5 = if (sf == 1) 6 else 5;
    const form = struct {
        fn form(s: u32, opc: u32, immr: u32, imms: u32, n: u32, d: u32) u32 {
            return s << 31 | opc << 29 | 0x13000000 | s << 22 | immr << 16 | imms << 10 | n << 5 | d;
        }
    }.form;
    for ([_][]const u8{ "sxtb", "sxth", "sxtw", "", "uxtb", "uxth" }, 0..) |x, i| {
        if (eql(u8, name, x)) {
            try need(ops.len == 2);
            const s = try narrow(ops[1]);
            try need(sf == 1 or i != 2);
            try need(i < 3 or sf == 0);
            return form(sf, if (i < 3) 0 else 2, 0, (@as(u32, 8) << @intCast(i & 3)) - 1, s, first.n);
        }
    }
    for ([_][]const u8{ "lsl", "lsr", "asr", "ror" }, 0..) |x, i| {
        if (eql(u8, name, x) or (name.len == 4 and name[3] == 'v' and eql(u8, name[0..3], x))) {
            try need(ops.len == 3);
            var r: [3]u32 = undefined;
            if (!isNumber(ops[2])) {
                _ = try same(ops, &r);
                return sf << 31 | 0x1ac02000 | r[2] << 16 | @as(u32, @intCast(i)) << 10 | r[1] << 5 | r[0];
            }
            try need(name.len == 3);
            _ = try same(ops[0..2], &r);
            const n = try unsigned(ops[2], bits);
            return switch (i) {
                0 => form(sf, 2, (top + 1 - n) & top, top - n, r[1], r[0]),
                1 => form(sf, 2, n, top, r[1], r[0]),
                2 => form(sf, 0, n, top, r[1], r[0]),
                else => sf << 31 | 0x13800000 | sf << 22 | r[1] << 16 | n << 10 | r[1] << 5 | r[0],
            };
        }
    }
    if (eql(u8, name, "extr")) {
        try need(ops.len == 4);
        var r: [3]u32 = undefined;
        _ = try same(ops[0..3], &r);
        return sf << 31 | 0x13800000 | sf << 22 | r[2] << 16 | try unsigned(ops[3], bits) << 10 | r[1] << 5 | r[0];
    }
    if (eql(u8, name, "bfc")) {
        try need(ops.len == 3);
        const low = try unsigned(ops[1], bits);
        const count = try unsigned(ops[2], 7);
        try need(count != 0 and low + count <= top + 1);
        return form(sf, 1, (top + 1 - low) & top, count - 1, 31, first.n);
    }
    const Field = struct { []const u8, u32, enum { raw, extract, insert } };
    for ([_]Field{
        .{ "sbfm", 0, .raw },      .{ "bfm", 1, .raw },      .{ "ubfm", 2, .raw },     .{ "sbfx", 0, .extract },
        .{ "bfxil", 1, .extract }, .{ "ubfx", 2, .extract }, .{ "sbfiz", 0, .insert }, .{ "bfi", 1, .insert },
        .{ "ubfiz", 2, .insert },
    }) |f| {
        if (eql(u8, name, f[0])) {
            try need(ops.len == 4);
            var r: [2]u32 = undefined;
            _ = try same(ops[0..2], &r);
            const low = try unsigned(ops[2], bits);
            if (f[2] == .raw) return form(sf, f[1], low, try unsigned(ops[3], bits), r[1], r[0]);
            const count = try unsigned(ops[3], 7);
            try need(count != 0 and low + count <= top + 1);
            return if (f[2] == .extract)
                form(sf, f[1], low, low + count - 1, r[1], r[0])
            else
                form(sf, f[1], (top + 1 - low) & top, count - 1, r[1], r[0]);
        }
    }
    for ([_][]const u8{ "rbit", "rev16", "rev32", "rev", "clz", "cls" }, 0..) |x, i| {
        if (eql(u8, name, x)) {
            try need(ops.len == 2 and (sf == 1 or i != 2));
            var r: [2]u32 = undefined;
            _ = try same(ops, &r);
            const op: u32 = if (i == 3 and sf == 0) 2 else @intCast(i);
            return sf << 31 | 0x5ac00000 | op << 10 | r[1] << 5 | r[0];
        }
    }
    return null;
}

fn multiply(name: []const u8, ops: []const []const u8) Error!?u32 {
    const first = register(ops[0]) orelse return null;
    if (first.kind != .gp) return null;
    const Two = struct { []const u8, u32 };
    for ([_]Two{ .{ "udiv", 0x1ac00800 }, .{ "sdiv", 0x1ac00c00 } }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == 3);
            var r: [3]u32 = undefined;
            const sf = try same(ops, &r);
            return sf << 31 | x[1] | r[2] << 16 | r[1] << 5 | r[0];
        }
    }
    for ([_]Two{ .{ "madd", 0 }, .{ "msub", 0x8000 }, .{ "mul", 0 }, .{ "mneg", 0x8000 } }) |x| {
        if (eql(u8, name, x[0])) {
            const four = x[0][1] == 'a' or x[0][1] == 's';
            try need(ops.len == @as(usize, if (four) 4 else 3));
            var r: [4]u32 = .{ 0, 0, 0, 31 };
            const sf = try same(ops, r[0..ops.len]);
            return sf << 31 | 0x1b000000 | x[1] | r[2] << 16 | r[3] << 10 | r[1] << 5 | r[0];
        }
    }
    for ([_]Two{ .{ "smulh", 0x9b407c00 }, .{ "umulh", 0x9bc07c00 } }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == 3);
            return x[1] | try wide(ops[2]) << 16 | try wide(ops[1]) << 5 | try wide(ops[0]);
        }
    }
    for ([_]Two{
        .{ "smaddl", 0x9b200000 }, .{ "smsubl", 0x9b208000 }, .{ "umaddl", 0x9ba00000 }, .{ "umsubl", 0x9ba08000 },
        .{ "smull", 0x9b200000 },  .{ "umull", 0x9ba00000 },  .{ "smnegl", 0x9b208000 }, .{ "umnegl", 0x9ba08000 },
    }, 0..) |x, i| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == @as(usize, if (i < 4) 4 else 3));
            return x[1] |
                try narrow(ops[2]) << 16 |
                (if (i < 4) try wide(ops[3]) else 31) << 10 |
                try narrow(ops[1]) << 5 |
                try wide(ops[0]);
        }
    }
    if (after(name, "crc32")) |rest| {
        try need(ops.len == 3);
        const castagnoli = rest.len == 2 and rest[0] == 'c';
        if (!castagnoli and rest.len != 1) return null;
        const size: u32 = @intCast(mem.findScalar(u8, "bhwx", rest[rest.len - 1]) orelse return null);
        const m = if (size == 3) try wide(ops[2]) else try narrow(ops[2]);
        return 0x1ac04000 |
            (if (size == 3) @as(u32, 1) << 31 else 0) |
            m << 16 |
            @as(u32, @intFromBool(castagnoli)) << 12 |
            size << 10 |
            try narrow(ops[1]) << 5 |
            try narrow(ops[0]);
    }
    return null;
}

fn selects(name: []const u8, ops: []const []const u8) Error!?u32 {
    const first = register(ops[0]) orelse return null;
    if (first.kind != .gp) return null;
    for ([_][]const u8{ "csel", "csinc", "csinv", "csneg" }, 0..) |x, i| {
        if (eql(u8, name, x)) {
            try need(ops.len == 4);
            var r: [3]u32 = undefined;
            const sf = try same(ops[0..3], &r);
            const op: u32 = @intCast(i);
            return sf << 31 |
                (op >> 1) << 30 |
                0x1a800000 |
                (op & 1) << 10 |
                r[2] << 16 |
                try cond(ops[3]) << 12 |
                r[1] << 5 |
                r[0];
        }
    }
    for ([_][]const u8{ "cset", "csetm" }, 0..) |x, i| {
        if (eql(u8, name, x)) {
            try need(ops.len == 2);
            const c = try cond(ops[1]);
            try need(c < 14);
            return (if (i == 0) @as(u32, 0x1a9f07e0) else 0x5a9f03e0) |
                @as(u32, @intFromBool(first.kind.gp == .x)) << 31 |
                (c ^ 1) << 12 |
                first.n;
        }
    }
    for ([_][]const u8{ "cinc", "cinv", "cneg" }, 0..) |x, i| {
        if (eql(u8, name, x)) {
            try need(ops.len == 3);
            var r: [2]u32 = undefined;
            const sf = try same(ops[0..2], &r);
            const c = try cond(ops[2]);
            try need(c < 14);
            return sf << 31 |
                ([_]u32{ 0x1a800400, 0x5a800000, 0x5a800400 })[i] |
                r[1] << 16 |
                (c ^ 1) << 12 |
                r[1] << 5 |
                r[0];
        }
    }
    for ([_][]const u8{ "ccmn", "ccmp" }, 0..) |x, i| {
        if (eql(u8, name, x)) {
            try need(ops.len == 4);
            const base = @as(u32, @intFromBool(first.kind.gp == .x)) << 31 |
                @as(u32, @intCast(i)) << 30 |
                0x3a400000 |
                try unsigned(ops[2], 4) |
                try cond(ops[3]) << 12 |
                @as(u32, first.n) << 5;
            if (isNumber(ops[1])) return base | 1 << 11 | try unsigned(ops[1], 5) << 16;
            var r: [2]u32 = undefined;
            _ = try same(ops[0..2], &r);
            return base | r[1] << 16;
        }
    }
    return null;
}

/// Size field of an access that the last letters of its name choose, or the register does.
fn sized(rest: []const u8, r: Reg) ?u32 {
    if (rest.len == 0) return switch (r.kind) {
        .gp => |w| if (w == .x) 3 else 2,
        else => null,
    };
    if (r.kind != .gp or r.kind.gp != .w) return null;
    return if (eql(u8, rest, "b")) 0 else if (eql(u8, rest, "h")) 1 else null;
}

fn exclusive(name: []const u8, ops: []const []const u8) Error!?u32 {
    const One = struct { []const u8, u32 };
    // Pairs first: `stxp` also starts with `stx`.
    for ([_]One{ .{ "ldxp", 0x887f0000 }, .{ "ldaxp", 0x887f8000 } }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == 3);
            var r: [2]u32 = undefined;
            const sf = try same(ops[0..2], &r);
            return x[1] | sf << 30 | r[1] << 10 | try bare(ops[2..]) << 5 | r[0];
        }
    }
    // They move the address by the size of the pair or not at all.
    for ([_]One{ .{ "ldiapp", 0x99400800 }, .{ "stilp", 0x99000800 } }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len >= 3);
            var r: [2]u32 = undefined;
            const sf = try same(ops[0..2], &r);
            const size: i128 = if (sf == 1) 16 else 8;
            const m = try memory(ops[2..]);
            const still: u32 = switch (m.kind) {
                .offset => |d| if (d == 0) 0x1000 else return error.InvalidOperands,
                .post => |d| if (name[0] == 'l' and d == size) 0 else return error.InvalidOperands,
                .pre => |d| if (name[0] == 's' and d == -size) 0 else return error.InvalidOperands,
                else => return error.InvalidOperands,
            };
            return x[1] | sf << 30 | still | r[1] << 16 | m.base << 5 | r[0];
        }
    }
    for ([_]One{ .{ "stxp", 0x88200000 }, .{ "stlxp", 0x88208000 } }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == 4);
            var r: [2]u32 = undefined;
            const sf = try same(ops[1..3], &r);
            return x[1] | sf << 30 | try narrow(ops[0]) << 16 | r[1] << 10 | try bare(ops[3..]) << 5 | r[0];
        }
    }
    for ([_]One{
        .{ "ldxr", 0x085f7c00 },  .{ "ldaxr", 0x085ffc00 }, .{ "ldar", 0x08dffc00 }, .{ "stlr", 0x089ffc00 },
        .{ "ldapr", 0x38bfc000 },
    }) |x| {
        if (after(name, x[0])) |rest| {
            if (rest.len > 1) continue;
            try need(ops.len == 2);
            const r = try gp(ops[0]);
            return x[1] | (sized(rest, r) orelse return error.InvalidOperands) << 30 | try bare(ops[1..]) << 5 | r.n;
        }
    }
    for ([_]One{ .{ "stxr", 0x08007c00 }, .{ "stlxr", 0x0800fc00 } }) |x| {
        if (after(name, x[0])) |rest| {
            if (rest.len > 1) continue;
            try need(ops.len == 3);
            const r = try gp(ops[1]);
            return x[1] |
                (sized(rest, r) orelse return error.InvalidOperands) << 30 |
                try narrow(ops[0]) << 16 |
                try bare(ops[2..]) << 5 |
                r.n;
        }
    }
    // Atomic operations: a name, then `a` and `l`, then the size.
    const Order = struct {
        fn cut(s: []const u8) struct { a: u32, l: u32, rest: []const u8 } {
            var rest = s;
            const a = rest.len != 0 and rest[0] == 'a';
            if (a) rest = rest[1..];
            const l = rest.len != 0 and rest[0] == 'l';
            if (l) rest = rest[1..];
            return .{ .a = @intFromBool(a), .l = @intFromBool(l), .rest = rest };
        }
    };
    for ([_]One{ .{ "ldclrp", 0x19201000 }, .{ "ldsetp", 0x19203000 }, .{ "swpp", 0x19208000 } }) |x| {
        if (after(name, x[0])) |tail| {
            const m = Order.cut(tail);
            if (m.rest.len != 0) return null;
            try need(ops.len == 3);
            return x[1] | m.a << 23 | m.l << 22 | try wide(ops[1]) << 16 | try bare(ops[2..]) << 5 | try wide(ops[0]);
        }
    }
    if (after(name, "casp")) |tail| {
        const m = Order.cut(tail);
        if (m.rest.len != 0) return null;
        try need(ops.len == 5);
        var r: [4]u32 = undefined;
        const sf = try same(ops[0..4], &r);
        try need(r[0] % 2 == 0 and r[1] == r[0] + 1 and r[2] % 2 == 0 and r[3] == r[2] + 1);
        return 0x08207c00 | sf << 30 | m.a << 22 | r[0] << 16 | m.l << 15 | try bare(ops[4..]) << 5 | r[2];
    }
    if (after(name, "cas")) |tail| {
        const m = Order.cut(tail);
        try need(ops.len == 3);
        var r: [2]u32 = undefined;
        _ = try same(ops[0..2], &r);
        const size = sized(m.rest, try gp(ops[0])) orelse return null;
        return 0x08a07c00 | size << 30 | m.a << 22 | r[0] << 16 | m.l << 15 | try bare(ops[2..]) << 5 | r[1];
    }
    for ([_]One{
        .{ "add", 0 },  .{ "clr", 1 }, .{ "eor", 2 }, .{ "set", 3 }, .{ "smax", 4 }, .{ "smin", 5 }, .{ "umax", 6 },
        .{ "umin", 7 }, .{ "swp", 8 },
    }) |x| {
        const swap = x[1] == 8;
        if (!swap and name.len < 3) continue;
        const store = !swap and mem.startsWith(u8, name, "st");
        if (!swap and !store and !mem.startsWith(u8, name, "ld")) continue;
        const tail = after(if (swap) name else name[2..], x[0]) orelse continue;
        const m = Order.cut(tail);
        if (m.rest.len > 1 or (store and m.a == 1)) continue;
        try need(ops.len == @as(usize, if (store) 2 else 3));
        var r: [2]u32 = .{ 0, 31 };
        _ = try same(ops[0 .. ops.len - 1], r[0 .. ops.len - 1]);
        const size = sized(m.rest, try gp(ops[0])) orelse return null;
        return 0x38200000 |
            size << 30 |
            m.a << 23 |
            m.l << 22 |
            r[0] << 16 |
            x[1] << 12 |
            try bare(ops[ops.len - 1 ..]) << 5 |
            r[1];
    }
    return null;
}

/// One register and memory. `base` is the form with an unsigned offset; `scale` the log of the size.
fn access(base: u32, scale: u3, rt: u32, ops: []const []const u8, writes: bool) Error!u32 {
    const m = try memory(ops);
    const n = m.base << 5 | rt;
    // The other forms have bit 24 clear.
    const near = base & ~@as(u32, 1 << 24);
    switch (m.kind) {
        .offset => |d| {
            const size = @as(i128, 1) << scale;
            if (d >= 0 and @mod(d, size) == 0 and @divExact(d, size) < 4096) {
                return base | @as(u32, @intCast(@divExact(d, size))) << 10 | n;
            }
            return near | try nine(d) | n;
        },
        inline .pre, .post => |d, tag| {
            try need(writes);
            return near | try nine(d) | (if (tag == .pre) @as(u32, 0xc00) else 0x400) | n;
        },
        .post_reg => return error.InvalidOperands,
        .index => |i| {
            const amount = i.shifted orelse 0;
            try need(amount == 0 or amount == scale);
            // `lsl #0` on bytes sets the bit that says a shift was written.
            const s: u32 = @intFromBool(if (scale == 0) i.shifted != null else amount != 0);
            return near | 0x200800 | i.n << 16 | i.option << 13 | s << 12 | n;
        },
    }
}

fn nine(d: i128) Error!u32 {
    return @as(u32, @as(u9, @bitCast(math.cast(i9, d) orelse return error.ImmediateRange))) << 12;
}

fn loads(name: []const u8, ops: []const []const u8) Error!?u32 {
    const One = struct { []const u8, u32, u3, enum { narrow, wide, either } };
    const rows = [_]One{
        .{ "ldrb", 0x39400000, 0, .narrow }, .{ "strb", 0x39000000, 0, .narrow },  .{ "ldrh", 0x79400000, 1, .narrow },
        .{ "strh", 0x79000000, 1, .narrow }, .{ "ldrsb", 0x39800000, 0, .either }, .{ "ldrsh", 0x79800000, 1, .either },
        .{ "ldrsw", 0xb9800000, 2, .wide },  .{ "ldr", 0, 0, .either },            .{ "str", 0, 0, .either },
    };
    for (rows) |x| {
        const near = name.len == x[0].len + 1 and
            eql(u8, name[0..2], x[0][0..2]) and
            name[2] == 'u' and
            eql(u8, name[3..], x[0][2..]);
        if (!near and !eql(u8, name, x[0])) continue;
        try need(ops.len >= 2);
        const r = register(ops[0]) orelse return error.InvalidOperands;
        var base = x[1];
        var scale = x[2];
        if (x[0].len == 3) {
            const load: u32 = @intFromBool(x[0][0] == 'l');
            switch (r.kind) {
                .gp => |w| {
                    scale = if (w == .x) 3 else 2;
                    base = @as(u32, scale) << 30 | 0x39000000 | load << 22;
                },
                .fp => |k| {
                    scale = @backingInt(k);
                    base = 0x3d000000 | load << 22 | if (k == .q) @as(u32, 1 << 23) else @as(u32, scale) << 30;
                },
                else => return error.InvalidOperands,
            }
        } else {
            try need(r.kind == .gp);
            switch (x[3]) {
                .narrow => try need(r.kind.gp == .w),
                .wide => try need(r.kind.gp == .x),
                .either => if (r.kind.gp == .w) {
                    base |= 1 << 22;
                },
            }
        }
        if (near) {
            const m = try memory(ops[1..]);
            try need(m.kind == .offset);
            return (base & ~@as(u32, 1 << 24)) | try nine(m.kind.offset) | m.base << 5 | r.n;
        }
        return try access(base, scale, r.n, ops[1..], true);
    }
    const Pair = struct { []const u8, u32, bool };
    for ([_]Pair{
        .{ "ldp", 1, false },   .{ "stp", 0, false }, .{ "ldnp", 1, true }, .{ "stnp", 0, true },
        .{ "ldpsw", 1, false },
    }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len >= 3);
            const a = register(ops[0]) orelse return error.InvalidOperands;
            const b = register(ops[1]) orelse return error.InvalidOperands;
            try need(meta.eql(a.kind, b.kind));
            var scale: u3 = undefined;
            var base: u32 = switch (a.kind) {
                .gp => |w| blk: {
                    scale = if (w == .x) 3 else 2;
                    break :blk @as(u32, if (w == .x) 2 else 0) << 30 | 0x28000000;
                },
                .fp => |k| blk: {
                    try need(@backingInt(k) >= 2);
                    scale = @backingInt(k);
                    break :blk @as(u32, scale - 2) << 30 | 0x2c000000;
                },
                else => return error.InvalidOperands,
            };
            if (name.len == 5) {
                try need(a.kind == .gp and a.kind.gp == .x);
                scale = 2;
                base = 0x68000000;
            }
            const m = try memory(ops[2..]);
            const d, const mode: u32 = switch (m.kind) {
                .offset => |d| .{ d, if (x[2]) 0 else 2 },
                .pre => |d| .{ d, 3 },
                .post => |d| .{ d, 1 },
                else => return error.InvalidOperands,
            };
            try need(!x[2] or mode == 0);
            if (@mod(d, @as(i128, 1) << scale) != 0) return error.ImmediateRange;
            const field: u7 = @bitCast(math.cast(i7, d >> scale) orelse return error.ImmediateRange);
            return base | mode << 23 | x[1] << 22 | @as(u32, field) << 15 | @as(u32, b.n) << 10 | m.base << 5 | a.n;
        }
    }
    return null;
}

/// The type field of a scalar float instruction.
pub fn precision(r: Reg) Error!u32 {
    if (r.kind != .fp) return error.InvalidOperands;
    return switch (r.kind.fp) {
        .s => 0,
        .d => 1,
        .h => 3,
        .b, .q => error.InvalidOperands,
    };
}

fn sameFloats(list: []const []const u8, out: []u32) Error!u32 {
    const p = try precision(register(list[0]) orelse return error.InvalidOperands);
    try need(list.len <= out.len);
    for (list, out[0..list.len]) |s, *n| {
        const r = register(s) orelse return error.InvalidOperands;
        try need(try precision(r) == p);
        n.* = r.n;
    }
    return p << 22;
}

/// The eight bits that stand for a float immediate.
fn floatImmediate(s: []const u8) Error!u32 {
    const text = if (s[0] == '#') s[1..] else s;
    const v = fmt.parseFloat(f64, text) catch return error.InvalidExpression;
    for (0..256) |i| {
        const sign: f64 = if (i & 128 != 0) -1 else 1;
        const exponent: i32 = @as(i32, @intCast((i >> 4) & 7 ^ 4)) - 3;
        const x = sign * math.ldexp(1.0 + @as(f64, @floatFromInt(i & 15)) / 16.0, exponent);
        if (x == v) return @intCast(i);
    }
    return error.ImmediateRange;
}

pub fn isZero(s: []const u8) bool {
    return s.len != 0 and (fmt.parseFloat(f64, if (s[0] == '#') s[1..] else s) catch 1) == 0;
}

fn floats(name: []const u8, ops: []const []const u8) Error!?u32 {
    const first = register(ops[0]) orelse return null;
    if (first.kind != .fp and !(first.kind == .gp and (mem.startsWith(u8, name, "fcvt") or eql(u8, name, "fmov")))) {
        return null;
    }
    const Row = struct { []const u8, u32 };
    for ([_][]const u8{ "fmul", "fdiv", "fadd", "fsub", "fmax", "fmin", "fmaxnm", "fminnm", "fnmul" }, 0..) |x, i| {
        if (eql(u8, name, x)) {
            try need(ops.len == 3);
            var r: [3]u32 = undefined;
            const p = try sameFloats(ops, &r);
            return 0x1e200800 | p | @as(u32, @intCast(i)) << 12 | r[2] << 16 | r[1] << 5 | r[0];
        }
    }
    for ([_]Row{
        .{ "fmadd", 0x1f000000 },
        .{ "fmsub", 0x1f008000 },
        .{ "fnmadd", 0x1f200000 },
        .{ "fnmsub", 0x1f208000 },
    }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == 4);
            var r: [4]u32 = undefined;
            const p = try sameFloats(ops, &r);
            return x[1] | p | r[2] << 16 | r[3] << 10 | r[1] << 5 | r[0];
        }
    }
    for ([_][]const u8{
        "",       "fabs",   "fneg", "fsqrt",  "",       "", "", "", "frintn", "frintp", "frintm",
        "frintz", "frinta", "",     "frintx", "frinti",
    }, 0..) |x, i| {
        if (x.len != 0 and eql(u8, name, x)) {
            try need(ops.len == 2);
            var r: [2]u32 = undefined;
            const p = try sameFloats(ops, &r);
            return 0x1e204000 | p | @as(u32, @intCast(i)) << 15 | r[1] << 5 | r[0];
        }
    }
    if (eql(u8, name, "fcvt")) {
        try need(ops.len == 2);
        const from = register(ops[1]) orelse return error.InvalidOperands;
        const to = try precision(first);
        const p = try precision(from);
        try need(to != p);
        return 0x1e224000 | p << 22 | to << 15 | @as(u32, from.n) << 5 | first.n;
    }
    if (eql(u8, name, "fcmp") or eql(u8, name, "fcmpe")) {
        try need(ops.len == 2);
        const e: u32 = if (name.len == 5) 0x10 else 0;
        if (register(ops[1]) == null) {
            try need(isZero(ops[1]));
            return 0x1e202008 | try precision(first) << 22 | e | @as(u32, first.n) << 5;
        }
        var r: [2]u32 = undefined;
        const p = try sameFloats(ops, &r);
        return 0x1e202000 | p | e | r[1] << 16 | r[0] << 5;
    }
    if (eql(u8, name, "fcsel")) {
        try need(ops.len == 4);
        var r: [3]u32 = undefined;
        const p = try sameFloats(ops[0..3], &r);
        return 0x1e200c00 | p | r[2] << 16 | try cond(ops[3]) << 12 | r[1] << 5 | r[0];
    }
    if (eql(u8, name, "fmov")) {
        try need(ops.len == 2);
        const s = register(ops[1]) orelse {
            if (first.kind == .gp) return error.InvalidOperands;
            return 0x1e201000 | try precision(first) << 22 | try floatImmediate(ops[1]) << 13 | first.n;
        };
        if (first.kind == .fp and s.kind == .fp) {
            var r: [2]u32 = undefined;
            return 0x1e204000 | try sameFloats(ops, &r) | r[1] << 5 | r[0];
        }
        const float, const int = if (first.kind == .fp) .{ first, s } else .{ s, first };
        if (float.kind != .fp) return null;
        try need(int.kind == .gp);
        const p = try precision(float);
        const x = int.kind.gp == .x;
        try need(p == 3 or x == (p == 1));
        return @as(u32, @intFromBool(x)) << 31 |
            0x1e260000 |
            p << 22 |
            @as(u32, @intFromBool(first.kind == .fp)) << 16 |
            @as(u32, s.n) << 5 |
            first.n;
    }
    for ([_][]const u8{ "scvtf", "ucvtf" }, 2..) |x, op| {
        if (eql(u8, name, x)) {
            try need(ops.len == 2);
            const s = register(ops[1]) orelse return error.InvalidOperands;
            if (s.kind == .fp) return null;
            try need(s.kind == .gp);
            return @as(u32, @intFromBool(s.kind.gp == .x)) << 31 |
                0x1e200000 |
                try precision(first) << 22 |
                @as(u32, @intCast(op)) << 16 |
                @as(u32, s.n) << 5 |
                first.n;
        }
    }
    if (after(name, "fcvt")) |tail| {
        if (tail.len == 2 and first.kind == .gp) {
            const mode: u32 = switch (tail[0]) {
                'n' => 0,
                'p' => 1 << 3,
                'm' => 2 << 3,
                'z' => 3 << 3,
                'a' => 4,
                else => return null,
            };
            const op: u32 = if (tail[1] == 's') mode else if (tail[1] == 'u') mode | 1 else return null;
            try need(ops.len == 2);
            const s = register(ops[1]) orelse return error.InvalidOperands;
            return @as(u32, @intFromBool(first.kind.gp == .x)) << 31 |
                0x1e200000 |
                try precision(s) << 22 |
                op << 16 |
                @as(u32, s.n) << 5 |
                first.n;
        }
    }
    return null;
}

pub fn shape(s: []const u8) ?struct { n: u32, v: Shape } {
    const r = register(s) orelse return null;
    return if (r.kind == .vector) .{ .n = r.n, .v = r.kind.vector } else null;
}

fn vectors(name: []const u8, ops: []const []const u8) Error!?u32 {
    if (try structures(name, ops)) |w| return w;
    const d = shape(ops[0]) orelse {
        // Out of a vector: `umov w0, v1.b[3]` and the name `mov` for its whole-register forms.
        const r = register(ops[0]) orelse return null;
        if (ops.len != 2) return null;
        const s = register(ops[1]) orelse return null;
        if (r.kind == .gp and s.kind == .part) {
            const p = s.kind.part;
            const x = r.kind.gp == .x;
            const signed = eql(u8, name, "smov");
            if (!signed and !eql(u8, name, "umov") and !(eql(u8, name, "mov") and p.size >= 2)) return null;
            try need(if (signed) p.size < 2 or (x and p.size == 2) else x == (p.size == 3));
            return 0x0e002c00 |
                @as(u32, if (signed) 0 else 0x1000) |
                @as(u32, @intFromBool(x)) << 30 |
                element(p.size, p.index) << 16 |
                @as(u32, s.n) << 5 |
                r.n;
        }
        // One lane into a scalar register.
        if (r.kind == .fp and s.kind == .part and (eql(u8, name, "mov") or eql(u8, name, "dup"))) {
            const p = s.kind.part;
            try need(@backingInt(r.kind.fp) == p.size);
            return 0x5e000400 | element(p.size, p.index) << 16 | @as(u32, s.n) << 5 | r.n;
        }
        if (r.kind == .part and (eql(u8, name, "mov") or eql(u8, name, "ins"))) {
            const p = r.kind.part;
            if (s.kind == .gp) {
                try need((s.kind.gp == .x) == (p.size == 3));
                return 0x4e001c00 | element(p.size, p.index) << 16 | @as(u32, s.n) << 5 | r.n;
            }
            try need(s.kind == .part and s.kind.part.size == p.size);
            return 0x6e000400 |
                element(p.size, p.index) << 16 |
                (@as(u32, s.kind.part.index) << p.size) << 11 |
                @as(u32, s.n) << 5 |
                r.n;
        }
        return null;
    };
    const q: u32 = @as(u32, @intFromBool(d.v.q)) << 30;
    const size: u32 = @as(u32, d.v.size) << 22;
    if (eql(u8, name, "movi") or eql(u8, name, "mvni")) {
        const inverted = name[1] == 'v';
        try need(ops.len >= 2);
        const v = try number(ops[1]);
        if (d.v.size == 1 or d.v.size == 2) {
            const b = math.cast(u8, v) orelse return error.ImmediateRange;
            var mode: u32 = if (d.v.size == 1) 8 else 0;
            if (ops.len == 3) {
                const ones = mem.startsWith(u8, ops[2], "msl ");
                try need(ones or mem.startsWith(u8, ops[2], "lsl "));
                const by = try unsigned(mem.trim(u8, ops[2][4..], blanks), 5);
                try need(by % 8 == 0 and
                    if (ones) d.v.size == 2 and (by == 8 or by == 16) else by < @as(u32, 8) << d.v.size);
                mode = if (ones) 12 | by / 16 else mode | by / 4;
            } else try need(ops.len == 2);
            return 0x0f000400 |
                q |
                @as(u32, @intFromBool(inverted)) << 29 |
                @as(u32, b >> 5) << 16 |
                mode << 12 |
                @as(u32, b & 31) << 5 |
                d.n;
        }
        try need(ops.len == 2 and !inverted);
        if (d.v.size == 0) {
            const b = math.cast(u8, v) orelse return error.ImmediateRange;
            return 0x0f00e400 | q | @as(u32, b >> 5) << 16 | @as(u32, b & 31) << 5 | d.n;
        }
        try need(d.v.size == 3 and d.v.q);
        const bits = math.cast(u64, v) orelse return error.ImmediateRange;
        var b: u32 = 0;
        for (0..8) |i| switch (@as(u8, @truncate(bits >> @intCast(i * 8)))) {
            0 => {},
            0xff => b |= @as(u32, 1) << @intCast(i),
            else => return error.ImmediateRange,
        };
        return 0x6f00e400 | (b >> 5) << 16 | (b & 31) << 5 | d.n;
    }
    if (eql(u8, name, "dup")) {
        try need(ops.len == 2);
        const s = register(ops[1]) orelse return error.InvalidOperands;
        switch (s.kind) {
            .gp => |w| {
                try need((w == .x) == (d.v.size == 3));
                return 0x0e000c00 | q | element(d.v.size, 0) << 16 | @as(u32, s.n) << 5 | d.n;
            },
            .part => |p| {
                try need(p.size == d.v.size);
                return 0x0e000400 | q | element(p.size, p.index) << 16 | @as(u32, s.n) << 5 | d.n;
            },
            else => return error.InvalidOperands,
        }
    }
    const Row = struct { []const u8, u32 };
    // Bits only, so bytes are the one shape.
    for ([_]Row{
        .{ "and", 0x0e201c00 }, .{ "bic", 0x0e601c00 }, .{ "orr", 0x0ea01c00 }, .{ "orn", 0x0ee01c00 },
        .{ "eor", 0x2e201c00 }, .{ "bsl", 0x2e601c00 }, .{ "bit", 0x2ea01c00 }, .{ "bif", 0x2ee01c00 },
        .{ "mov", 0x0ea01c00 },
    }) |x| {
        if (eql(u8, name, x[0])) {
            const move = eql(u8, name, "mov");
            try need(ops.len == @as(usize, if (move) 2 else 3) and d.v.size == 0);
            const n = shape(ops[1]) orelse return error.InvalidOperands;
            const m = if (move) n else shape(ops[2]) orelse return error.InvalidOperands;
            try need(meta.eql(n.v, d.v) and meta.eql(m.v, d.v));
            return x[1] | q | m.n << 16 | n.n << 5 | d.n;
        }
    }
    // Integers of the shape's size.
    for ([_]Row{
        .{ "mul", 0x0e209c00 },  .{ "mla", 0x0e209400 },  .{ "mls", 0x2e209400 },  .{ "umax", 0x2e206400 },
        .{ "umin", 0x2e206c00 }, .{ "smax", 0x0e206400 }, .{ "smin", 0x0e206c00 }, .{ "addp", 0x0e20bc00 },
        .{ "zip1", 0x0e003800 }, .{ "zip2", 0x0e007800 }, .{ "uzp1", 0x0e001800 }, .{ "uzp2", 0x0e005800 },
        .{ "trn1", 0x0e002800 }, .{ "trn2", 0x0e006800 },
    }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == 3 and (d.v.size != 3 or d.v.q));
            const n = shape(ops[1]) orelse return error.InvalidOperands;
            const m = shape(ops[2]) orelse return error.InvalidOperands;
            try need(meta.eql(n.v, d.v) and meta.eql(m.v, d.v));
            // Products and extremes have no doublewords.
            if (d.v.size == 3) {
                for ([_][]const u8{ "mul", "mla", "mls", "umax", "umin", "smax", "smin" }) |bad| {
                    try need(!eql(u8, name, bad));
                }
            }
            return x[1] | q | size | m.n << 16 | n.n << 5 | d.n;
        }
    }
    // Floats: halves have their own encoding.
    for ([_]Row{
        .{ "fadd", 0x0e20d400 },   .{ "fsub", 0x0ea0d400 },   .{ "fmul", 0x2e20dc00 },  .{ "fdiv", 0x2e20fc00 },
        .{ "fmla", 0x0e20cc00 },   .{ "fmls", 0x0ea0cc00 },   .{ "fmax", 0x0e20f400 },  .{ "fmin", 0x0ea0f400 },
        .{ "fmaxnm", 0x0e20c400 }, .{ "fminnm", 0x0ea0c400 }, .{ "faddp", 0x2e20d400 },
    }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == 3 and d.v.size != 0 and (d.v.size != 3 or d.v.q));
            const n = shape(ops[1]) orelse return error.InvalidOperands;
            const m = shape(ops[2]) orelse return error.InvalidOperands;
            try need(meta.eql(n.v, d.v) and meta.eql(m.v, d.v));
            const base = if (d.v.size == 1)
                x[1] & ~@as(u32, 0x0020c000) | 0x00400000
            else
                x[1] | @as(u32, d.v.size & 1) << 22;
            return base | q | m.n << 16 | n.n << 5 | d.n;
        }
    }
    for ([_]Row{
        .{ "fabs", 0x0ea0f800 },   .{ "fneg", 0x2ea0f800 },   .{ "fsqrt", 0x2ea1f800 },  .{ "frintn", 0x0e218800 },
        .{ "frintm", 0x0e219800 }, .{ "frintp", 0x0ea18800 }, .{ "frintz", 0x0ea19800 }, .{ "frinta", 0x2e218800 },
        .{ "frintx", 0x2e219800 }, .{ "frinti", 0x2ea19800 },
    }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == 2 and d.v.size != 0 and (d.v.size != 3 or d.v.q));
            const n = shape(ops[1]) orelse return error.InvalidOperands;
            try need(meta.eql(n.v, d.v));
            const base = if (d.v.size == 1) x[1] | 0x00580000 else x[1] | @as(u32, d.v.size & 1) << 22;
            return base | q | n.n << 5 | d.n;
        }
    }
    for ([_]Row{
        .{ "rev64", 0x0e200800 }, .{ "rev32", 0x2e200800 }, .{ "rev16", 0x0e201800 }, .{ "cnt", 0x0e205800 },
        .{ "not", 0x2e205800 },   .{ "mvn", 0x2e205800 },
    }) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == 2);
            const n = shape(ops[1]) orelse return error.InvalidOperands;
            const limit: u8 = switch (x[1]) {
                0x0e200800 => 2,
                0x2e200800 => 1,
                else => 0,
            };
            try need(meta.eql(n.v, d.v) and d.v.size <= limit);
            return x[1] | q | size | n.n << 5 | d.n;
        }
    }
    // To twice the size and to half of it.
    for ([_]Row{ .{ "fcvtl", 0x0e217800 }, .{ "fcvtn", 0x0e216800 } }) |x| {
        if (after(name, x[0])) |tail| {
            if (tail.len != 0 and !eql(u8, tail, "2")) return null;
            try need(ops.len == 2);
            const n = shape(ops[1]) orelse return error.InvalidOperands;
            const small, const large = if (name[4] == 'l') .{ n, d } else .{ d, n };
            try need(large.v.q and
                small.v.q == (tail.len == 1) and
                small.v.size >= 1 and
                small.v.size <= 2 and
                large.v.size == small.v.size + 1);
            return x[1] |
                @as(u32, @intFromBool(tail.len == 1)) << 30 |
                @as(u32, small.v.size - 1) << 22 |
                n.n << 5 |
                d.n;
        }
    }
    if (eql(u8, name, "ext")) {
        try need(ops.len == 4 and d.v.size == 0);
        const n = shape(ops[1]) orelse return error.InvalidOperands;
        const m = shape(ops[2]) orelse return error.InvalidOperands;
        try need(meta.eql(n.v, d.v) and meta.eql(m.v, d.v));
        return 0x2e000000 | q | m.n << 16 | try unsigned(ops[3], if (d.v.q) 4 else 3) << 11 | n.n << 5 | d.n;
    }
    return null;
}

fn element(size: u2, index: u8) u32 {
    return (@as(u32, index) << 1 | 1) << size;
}

/// `ld1 {v0.16b, v1.16b}, [x0], #32` and its kin.
fn structures(name: []const u8, ops: []const []const u8) Error!?u32 {
    if (name.len != 3 or ops[0].len < 3 or ops[0][0] != '{') return null;
    const load = eql(u8, name[0..2], "ld");
    if (!load and !eql(u8, name[0..2], "st")) return null;
    const each = math.sub(u8, name[2], '0') catch return null;
    if (each < 1 or each > 4) return null;
    // One element of a register comes as `{v0.s}[1]`, which is another form.
    try need(ops[0][ops[0].len - 1] == '}' and ops.len >= 2);
    var buffer: [5][]const u8 = undefined;
    var list = try asmr.split(mem.trim(u8, ops[0][1 .. ops[0].len - 1], blanks), &buffer);
    const v = shape(if (list.len == 1)
        mem.trim(u8, if (mem.findScalar(u8, list[0], '-')) |i| list[0][0..i] else list[0], blanks)
    else
        list[0]) orelse return error.InvalidOperands;
    var count: u32 = @intCast(list.len);
    if (list.len == 1) {
        if (mem.findScalar(u8, list[0], '-')) |i| {
            const last = shape(mem.trim(u8, list[0][i + 1 ..], blanks)) orelse return error.InvalidOperands;
            try need(meta.eql(last.v, v.v));
            count = ((last.n + 32 - v.n) & 31) + 1;
        }
    } else for (list, 0..) |s, i| {
        const x = shape(s) orelse return error.InvalidOperands;
        try need(meta.eql(x.v, v.v) and x.n == (v.n + i) & 31);
    }
    const opcode: u32 = switch (each) {
        1 => switch (count) {
            1 => 7,
            2 => 10,
            3 => 6,
            4 => 2,
            else => return error.InvalidOperands,
        },
        2 => 8,
        3 => 4,
        else => 0,
    };
    try need(each == 1 or (count == each and (v.v.size != 3 or v.v.q)));
    const m = try memory(ops[1..]);
    const q: u32 = @as(u32, @intFromBool(v.v.q)) << 30;
    const base = 0x0c000000 |
        q |
        @as(u32, @intFromBool(load)) << 22 |
        opcode << 12 |
        @as(u32, v.v.size) << 10 |
        m.base << 5 |
        v.n;
    switch (m.kind) {
        .offset => |d| try need(d == 0),
        .post => |d| {
            try need(d == count * @as(u32, if (v.v.q) 16 else 8));
            return base | 0x009f0000;
        },
        .post_reg => |r| {
            try need(r != 31);
            return base | 0x00800000 | r << 16;
        },
        else => return error.InvalidOperands,
    }
    return base;
}

fn crypto(name: []const u8, ops: []const []const u8) Error!?u32 {
    // The operands, one letter each: a vector shape, or a scalar `q` or `s`.
    const Row = struct { []const u8, u32, []const u8 };
    const rows = [_]Row{
        .{ "aese", 0x4e284800, "BB" },       .{ "aesd", 0x4e285800, "BB" },       .{ "aesmc", 0x4e286800, "BB" },
        .{ "aesimc", 0x4e287800, "BB" },     .{ "sha1c", 0x5e000000, "qsS" },     .{ "sha1p", 0x5e001000, "qsS" },
        .{ "sha1m", 0x5e002000, "qsS" },     .{ "sha1su0", 0x5e003000, "SSS" },   .{ "sha256h", 0x5e004000, "qqS" },
        .{ "sha256h2", 0x5e005000, "qqS" },  .{ "sha256su1", 0x5e006000, "SSS" }, .{ "sha1h", 0x5e280800, "ss" },
        .{ "sha1su1", 0x5e281800, "SS" },    .{ "sha256su0", 0x5e282800, "SS" },  .{ "sha512h", 0xce608000, "qqD" },
        .{ "sha512h2", 0xce608400, "qqD" },  .{ "sha512su0", 0xcec08000, "DD" },  .{ "sha512su1", 0xce608800, "DDD" },
        .{ "rax1", 0xce608c00, "DDD" },      .{ "eor3", 0xce000000, "BBBB" },     .{ "bcax", 0xce200000, "BBBB" },
        .{ "sm3partw1", 0xce60c000, "SSS" }, .{ "sm3partw2", 0xce60c400, "SSS" }, .{ "sm4e", 0xcec08400, "SS" },
        .{ "sm4ekey", 0xce60c800, "SSS" },
    };
    for (rows) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len == x[2].len);
            var n: [4]u32 = @splat(0);
            for (ops, x[2], n[0..ops.len]) |s, letter, *to| {
                const r = register(s) orelse return error.InvalidOperands;
                to.* = r.n;
                try need(switch (letter) {
                    'q' => r.kind == .fp and r.kind.fp == .q,
                    's' => r.kind == .fp and r.kind.fp == .s,
                    else => r.kind == .vector and r.kind.vector.q and r.kind.vector.size == @as(u2, switch (letter) {
                        'B' => 0,
                        'S' => 2,
                        else => 3,
                    }),
                });
            }
            return x[1] | n[0] | n[1] << 5 | n[2] << 16 | n[3] << 10;
        }
    }
    if (after(name, "pmull")) |tail| {
        if (tail.len != 0 and !eql(u8, tail, "2")) return null;
        try need(ops.len == 3);
        const n = shape(ops[1]) orelse return error.InvalidOperands;
        const m = shape(ops[2]) orelse return error.InvalidOperands;
        try need(meta.eql(n.v, m.v) and n.v.q == (tail.len == 1) and (n.v.size == 0 or n.v.size == 3));
        // `.1q` is a shape of this instruction alone.
        const whole = mem.endsWith(u8, ops[0], ".1q");
        const d = register(if (whole) ops[0][0 .. ops[0].len - 3] else ops[0]) orelse return error.InvalidOperands;
        try need(if (n.v.size == 3)
            whole and d.kind == .whole
        else
            d.kind == .vector and d.kind.vector.q and d.kind.vector.size == 1);
        return 0x0e20e000 | @as(u32, @intFromBool(n.v.q)) << 30 | @as(u32, n.v.size) << 22 | m.n << 16 | n.n << 5 | d.n;
    }
    return null;
}

// Each line is what LLVM makes of a text: `dev asm-cases` writes the file.
test "codegen.aarch64.asm encodes as LLVM does" {
    try asmr.agree(Target, Target.comments, @embedFile("asm_cases.txt"));
}

test "codegen.aarch64.asm branches, symbols and refusals" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var target: Target = .{};
    var o: Output = .{ .a = arena.allocator() };
    try asmr.assemble(
        &o,
        "2: cbz x0, 3f // no\n b.ne 2b\n tbnz w1, #3, 3f\n adr x2, 2b\n b Done\n 3: bl \x011\n adrp x3, \x017\n add x3, x3, :lo12:\x017\nDone:",
        Target.comments,
        &target,
    );
    try target.end();
    try o.finish();
    const words = [_]u32{
        0xb40000a0,
        0x54ffffe1,
        0x37180061,
        0x10ffffa2,
        0x14000004,
        0x94000000,
        0xd503201f,
        0xd503201f,
    };
    try t.expectEqualSlices(u8, mem.sliceAsBytes(&words), o.bytes.items);
    try t.expectEqual(2, o.refs.items.len);
    try t.expectEqual(asmr.Ref{ .at = 20, .symbol = 1, .kind = .call }, o.refs.items[0]);
    try t.expectEqual(asmr.Ref{ .at = 24, .symbol = 7, .kind = .{ .address = 3 } }, o.refs.items[1]);
    // An address takes the two instructions that a distance in bytes counts.
    try asmr.assemble(&o, "adr x2, #12\n adrp x3, \x017\n add x3, x3, :lo12:\x017", Target.comments, &target);
    try target.end();
    // One that was a single instruction takes one more.
    o.global = .empty;
    try asmr.assemble(&o, "1: adr x2, #12\n adr x3, 1b", Target.comments, &target);
    try t.expectError(error.InvalidOperands, target.end());
    inline for (.{
        .{ "frobnicate x0", error.UnknownInstruction },
        .{ "add x0, w1, x2", error.InvalidOperands },
        .{ "mov x0, #0x12345", error.ImmediateRange },
        .{ "ldr x0, =5", error.InvalidOperands },
        .{ "and x0, x1, #5", error.ImmediateRange },
        .{ "add x0, x1, #4097", error.ImmediateRange },
        .{ ".section .init", error.UnknownInstruction },
        .{ "mov x0, sp, x1", error.InvalidOperands },
        .{ "casp x1, x2, x4, x5, [x0]", error.InvalidOperands },
    }) |bad| {
        o = .{ .a = arena.allocator() };
        try t.expectError(bad[1], asmr.assemble(&o, bad[0], Target.comments, &target));
        try t.expectEqualStrings(bad[0], o.fault);
    }
}
