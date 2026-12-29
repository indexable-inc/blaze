//! Encodes the text of x86-64 instructions, one statement at a time, in Intel syntax or as `att.zig` reads it. Forms
//! come from the tables below, and for AVX-512 from `evex.zig`; what no row covers is refused.
const std = @import("std");
const asmr = @import("../assembler.zig");
const evex = @import("evex.zig");
const att = @import("att.zig");
const Error = asmr.Error;
const Output = asmr.Output;
const eql = std.mem.eql;
const fmt = std.fmt;
const math = std.math;

const blanks = " \t";
const group_6 = "\x0f\x00";
const group_7 = "\x0f\x01";
const group_9 = "\x0f\xc7";
const group_15 = "\x0f\xae";
const group_16 = "\x0f\x18";
const x87_d9 = "\xd9";
const sqrt_op = "\x0f\x51";
const add_op = "\x0f\x58";
const mul_op = "\x0f\x59";
const sub_op = "\x0f\x5c";
const min_op = "\x0f\x5d";
const div_op = "\x0f\x5e";
const max_op = "\x0f\x5f";
const compare_op = "\x0f\xc2";

const Class = enum { gp, vector, mask, segment, control, debug };
pub const Reg = struct {
    n: u4,
    /// One of the vectors 16 to 31, which only AVX-512 has.
    upper: bool = false,
    /// Bytes.
    size: u8,
    class: Class = .gp,
    /// `ah`, `ch`, `dh`, `bh`: 4 to 7 without REX.
    high: bool = false,

    pub fn number(r: Reg) u5 {
        return @as(u5, @intFromBool(r.upper)) << 4 | r.n;
    }
};
pub const Memory = struct {
    /// Bytes, or 0 when the text does not say.
    size: u8 = 0,
    segment: ?u8 = null,
    base: ?u4 = null,
    index: ?u4 = null,
    /// Bytes of the index if it is a vector register, which only a gather has.
    lanes: u8 = 0,
    /// The index is one of the vectors 16 to 31.
    upper: bool = false,
    /// How often one element is repeated, if the text says so.
    times: u8 = 0,
    scale: u2 = 0,
    /// Bytes of the registers that make the address, once there is one. The upper half of four counts as zero.
    width: u8 = 0,
    disp: i32 = 0,
    /// Relative to the next instruction.
    rip: bool = false,
    symbol: ?u32 = null,
    label: ?[]const u8 = null,

    /// One more register of the address.
    pub fn add(m: *Memory, r: Reg) Error!void {
        try need(r.class == .gp and (r.size == 8 or r.size == 4) and (m.width == 0 or m.width == r.size));
        m.width = r.size;
    }
};
pub const Operand = union(enum) { reg: Reg, mem: Memory, imm: i128, name: []const u8 };

fn need(ok: bool) Error!void {
    if (!ok) return error.InvalidOperands;
}

pub fn register(s: []const u8) ?Reg {
    const old = [_][]const u8{ "ax", "cx", "dx", "bx", "sp", "bp", "si", "di" };
    if (s.len == 3 and (s[0] == 'r' or s[0] == 'e')) {
        for (old, 0..) |name, i| {
            if (eql(u8, s[1..], name)) return .{ .n = @intCast(i), .size = if (s[0] == 'r') 8 else 4 };
        }
    }
    if (s.len == 2) {
        for (old, 0..) |name, i| if (eql(u8, s, name)) return .{ .n = @intCast(i), .size = 2 };
        for ([_][]const u8{ "al", "cl", "dl", "bl", "ah", "ch", "dh", "bh" }, 0..) |name, i| {
            if (eql(u8, s, name)) return .{ .n = @intCast(i), .size = 1, .high = i > 3 };
        }
        for ([_][]const u8{ "es", "cs", "ss", "ds", "fs", "gs" }, 0..) |name, i| {
            if (eql(u8, s, name)) return .{ .n = @intCast(i), .size = 2, .class = .segment };
        }
    }
    if (s.len == 2 and s[0] == 'k' and s[1] >= '0' and s[1] <= '7') {
        return .{ .n = @intCast(s[1] - '0'), .size = 8, .class = .mask };
    }
    if (s.len == 3 and s[2] == 'l') {
        for (old[4..], 4..) |name, i| if (eql(u8, s[0..2], name)) return .{ .n = @intCast(i), .size = 1 };
    }
    const Prefix = struct { []const u8, u8, Class };
    for ([_]Prefix{
        .{ "xmm", 16, .vector }, .{ "ymm", 32, .vector }, .{ "zmm", 64, .vector }, .{ "cr", 8, .control },
        .{ "dr", 8, .debug },
    }) |p| {
        if (std.mem.startsWith(u8, s, p[0])) {
            const n = fmt.parseInt(u5, s[p[0].len..], 10) catch return null;
            if (n > 15 and p[2] != .vector) return null;
            return .{ .n = @truncate(n), .upper = n > 15, .size = p[1], .class = p[2] };
        }
    }
    if (s.len >= 2 and s[0] == 'r' and std.ascii.isDigit(s[1])) {
        const last = s[s.len - 1];
        const size: u8 = switch (last) {
            'b', 'l' => 1,
            'w' => 2,
            'd' => 4,
            else => 8,
        };
        const n = fmt.parseInt(u4, s[1 .. s.len - @intFromBool(size != 8)], 10) catch return null;
        return if (n < 8) null else .{ .n = n, .size = size };
    }
    return null;
}

/// The prefix of each segment register.
pub const segments = [_]u8{ 0x26, 0x2e, 0x36, 0x3e, 0x64, 0x65 };

/// `text` keeps the case that names of labels have.
fn operand(low: []const u8, text: []const u8) Error!Operand {
    if (register(low)) |r| return .{ .reg = r };
    var m: Memory = .{};
    var s = low;
    var t = text;
    const Size = struct { []const u8, u8 };
    var memory = for ([_]Size{
        .{ "byte", 1 },     .{ "word", 2 },     .{ "dword", 4 },    .{ "qword", 8 }, .{ "tbyte", 10 },
        .{ "xmmword", 16 }, .{ "ymmword", 32 }, .{ "zmmword", 64 },
    }) |x| {
        if (!std.mem.startsWith(u8, s, x[0])) continue;
        const rest = std.mem.trimStart(u8, s[x[0].len..], blanks);
        if (!std.mem.startsWith(u8, rest, "ptr")) continue;
        m.size = x[1];
        const cut = s.len - std.mem.trimStart(u8, rest[3..], blanks).len;
        s = s[cut..];
        t = t[cut..];
        break true;
    } else false;
    if (s.len > 3 and s[2] == ':') {
        if (register(s[0..2])) |r| {
            if (r.class == .segment) {
                m.segment = segments[r.n];
                s = s[3..];
                t = t[3..];
                memory = true;
            }
        }
    }
    if (s.len != 0 and s[s.len - 1] == '}') {
        if (std.mem.findLast(u8, s, "{1to")) |open| {
            m.times = fmt.parseInt(u8, s[open + 4 .. s.len - 1], 10) catch return error.InvalidOperands;
            try need(m.times != 0);
            s = std.mem.trimEnd(u8, s[0..open], blanks);
            t = t[0..s.len];
            try need(s.len != 0 and s[s.len - 1] == ']');
        }
    }
    if (std.mem.findScalar(u8, s, '[')) |open| {
        try need(s.len != 0 and s[s.len - 1] == ']' and std.mem.findScalarPos(u8, s, open + 1, '[') == null);
        // `symbol[rip]` and `8[rax]` add what stands before.
        if (open != 0) try terms(&m, s[0..open], t[0..open]);
        try terms(&m, s[open + 1 .. s.len - 1], t[open + 1 .. s.len - 1]);
        try need(!m.rip or (m.base == null and m.index == null));
        try need((m.symbol == null and m.label == null) or m.rip);
        return .{ .mem = m };
    }
    if (memory) {
        try terms(&m, s, t);
        try need(m.base == null and m.symbol == null and m.label == null);
        return .{ .mem = m };
    }
    if (std.mem.startsWith(u8, s, "offset ")) return error.InvalidOperands;
    if (asmr.evaluate(s)) |v| return .{ .imm = v } else |err| if (err != error.InvalidExpression) return err;
    if (asmr.isLabel(t) or asmr.marked(t, asmr.symbol_mark) != null) return .{ .name = t };
    return error.InvalidOperands;
}

/// Adds the terms of an address.
pub fn terms(m: *Memory, low: []const u8, text: []const u8) Error!void {
    var at: usize = 0;
    var negative = false;
    while (at < low.len) {
        var depth: u32 = 0;
        var end = at;
        while (end < low.len) : (end += 1) switch (low[end]) {
            '(' => depth += 1,
            ')' => depth = math.sub(u32, depth, 1) catch return error.InvalidOperands,
            '+', '-' => if (depth == 0 and std.mem.trim(u8, low[at..end], blanks).len != 0) break,
            else => {},
        };
        const s = std.mem.trim(u8, low[at..end], blanks);
        const named = std.mem.trim(u8, text[at..end], blanks);
        try term(m, s, named, negative);
        negative = end < low.len and low[end] == '-';
        at = end + 1;
        if (at == low.len) return error.InvalidOperands;
    }
}

fn term(m: *Memory, s: []const u8, named: []const u8, negative: bool) Error!void {
    if (eql(u8, s, "rip") or eql(u8, s, "eip")) {
        m.rip = true;
        m.width = if (s[0] == 'e') 4 else 8;
        return need(!negative);
    }
    if (register(s)) |r| {
        try need(!negative);
        try m.add(r);
        if (m.base == null) m.base = r.n else if (m.index == null) m.index = r.n else return error.InvalidOperands;
        // The stack pointer is no index.
        if (m.index == 4 and m.scale == 0) std.mem.swap(?u4, &m.base, &m.index);
        return need(m.index != 4);
    }
    if (std.mem.findScalar(u8, s, '*')) |star| {
        const a = std.mem.trim(u8, s[0..star], blanks);
        const b = std.mem.trim(u8, s[star + 1 ..], blanks);
        const r, const by = if (register(a)) |r|
            .{ r, b }
        else if (register(b)) |r|
            .{ r, a }
        else
            return displace(m, s, negative);
        try need(!negative);
        if (r.class == .vector) m.lanes = r.size else try m.add(r);
        m.upper = r.upper;
        const scale: u2 = switch (try asmr.evaluate(by)) {
            1 => 0,
            2 => 1,
            4 => 2,
            8 => 3,
            else => return error.InvalidOperands,
        };
        if (m.index) |old| {
            try need(m.base == null and m.scale == 0);
            m.base = old;
        }
        m.index = r.n;
        m.scale = scale;
        return need(r.n != 4 or r.class == .vector);
    }
    if (asmr.marked(named, asmr.symbol_mark)) |symbol| {
        try need(m.symbol == null and !negative);
        m.symbol = symbol;
        return;
    }
    if (named.len != 0 and asmr.isLabel(named)) {
        try need(m.label == null and !negative);
        m.label = named;
        return;
    }
    return displace(m, s, negative);
}

fn displace(m: *Memory, s: []const u8, negative: bool) Error!void {
    const v = try asmr.evaluate(s);
    m.disp = math.cast(i32, @as(i128, m.disp) + if (negative) -v else v) orelse return error.ImmediateRange;
}

/// One instruction: prefixes, opcode, the two operands of ModRM and an immediate.
pub const Form = struct {
    /// 0x66, 0xf2 or 0xf3 before the opcode. `size` adds its own 0x66.
    prefix: u8 = 0,
    op: []const u8,
    /// Bytes of the operand, when that chooses 0x66 and REX.W.
    size: u8 = 4,
    /// REX says which bytes `sil` and its kin are.
    bytes: ?[2]?Reg = null,
    reg: u4 = 0,
    rm: ?Operand = null,
    /// Without ModRM: added to the last byte.
    short: ?u4 = null,
    imm: ?struct { value: i128, size: u8 } = null,
    vex: ?struct { v: u4 = 0, long: bool = false, w: bool = false } = null,
    evex: ?struct {
        map: u8,
        w: bool,
        length: u2,
        v: u5,
        /// `reg` is 16 more.
        upper: bool,
        mask: u3,
        zeroing: bool,
        b: bool,
        /// What one byte of displacement counts in.
        scale: u8,
    } = null,
    /// The index of the address is a vector.
    gather: bool = false,
};

pub fn emit(o: *Output, f: Form) Error!void {
    var rex: u8 = 0;
    if (f.size == 8) rex |= 0x48;
    if (f.reg > 7) rex |= 0x44;
    if (f.short) |n| {
        if (n > 7) {
            rex |= 0x41;
        }
    }
    const rm = f.rm;
    if (rm) |x| switch (x) {
        .reg => |r| if (r.n > 7) {
            rex |= 0x41;
        },
        .mem => |m| {
            try need((m.lanes != 0) == f.gather);
            if (m.base) |b| {
                if (b > 7) {
                    rex |= 0x41;
                }
            }
            if (m.index) |i| {
                if (i > 7) {
                    rex |= 0x42;
                }
            }
        },
        else => return error.InvalidOperands,
    };
    var high = false;
    if (f.bytes) |list| {
        for (list) |r| {
            if (r) |x| {
                if (x.size == 1 and x.class == .gp) {
                    if (x.high) high = true else if (x.n > 3 and x.n < 8) rex |= 0x40;
                }
            }
        }
    }
    if (high and rex != 0) return error.InvalidOperands;
    if (rm) |x| {
        if (x == .mem) {
            if (x.mem.segment) |s| try o.bytes.append(o.a, s);
            if (x.mem.width == 4) try o.bytes.append(o.a, 0x67);
        }
    }
    const prefixes: u8 = switch (f.prefix) {
        0 => 0,
        0x66 => 1,
        0xf3 => 2,
        else => 3,
    };
    if (f.evex) |v| {
        // The registers of ModRM and the index have a fifth bit here, and every bit is inverted.
        var fifth: u8 = @as(u8, @intFromBool(v.upper)) << 4;
        var last: u8 = @as(u8, v.v >> 4) << 3;
        if (rm) |x| switch (x) {
            .reg => |r| if (r.upper) {
                fifth |= 0x40;
            },
            .mem => |m| if (m.upper) {
                last |= 8;
            },
            else => {},
        };
        const low = (rex & 7) << 5 | fifth;
        try o.bytes.appendSlice(o.a, &.{
            0x62,
            (~low & 0xf0) | v.map,
            @as(u8, @intFromBool(v.w)) << 7 | @as(u8, ~@as(u4, @truncate(v.v))) << 3 | 4 | prefixes,
            @as(u8, @intFromBool(v.zeroing)) << 7 |
                @as(u8, v.length) << 5 |
                @as(u8, @intFromBool(v.b)) << 4 |
                (~last & 8) |
                v.mask,
            f.op[f.op.len - 1],
        });
    } else if (f.vex) |v| {
        // The map is the second byte of the opcode.
        const map: u8 = if (f.op.len == 2) 1 else if (f.op[1] == 0x38) 2 else 3;
        const low = @as(u8, ~v.v) << 3 | @as(u8, @intFromBool(v.long)) << 2 | prefixes;
        if (map == 1 and rex & 3 == 0 and !v.w) {
            try o.bytes.appendSlice(o.a, &.{ 0xc5, (if (rex & 4 == 0) @as(u8, 0x80) else 0) | low });
        } else try o.bytes.appendSlice(o.a, &.{ 0xc4, (~rex & 7) << 5 | map, @as(u8, @intFromBool(v.w)) << 7 | low });
        try o.bytes.append(o.a, f.op[f.op.len - 1]);
    } else {
        if (f.size == 2) try o.bytes.append(o.a, 0x66);
        if (f.prefix != 0) try o.bytes.append(o.a, f.prefix);
        if (rex != 0) try o.bytes.append(o.a, rex);
        try o.bytes.appendSlice(o.a, f.op);
    }
    if (f.short) |n| o.bytes.items[o.bytes.items.len - 1] += n & 7;
    const wait = o.fixes.items.len;
    if (rm) |x| {
        const reg = @as(u8, f.reg & 7) << 3;
        switch (x) {
            .reg => |r| try o.bytes.append(o.a, 0xc0 | reg | (r.n & 7)),
            .mem => |m| if (m.rip) {
                try o.bytes.append(o.a, 5 | reg);
                if (m.symbol) |symbol| {
                    // The field reaches its target from its own end.
                    try need(m.disp == 0 and m.label == null and f.imm == null);
                    try o.refs.append(o.a, .{ .at = o.here(), .symbol = symbol, .kind = .{ .address = 0 } });
                } else if (m.label) |label| {
                    try need(m.disp == 0);
                    try o.fixes.append(o.a, .{ .at = o.here(), .label = label, .kind = .rel32, .goes = false });
                }
                try o.little(m.disp, 4);
            } else {
                const plain = m.index == null and m.base != null and m.base.? & 7 != 4;
                // Without a base there is a displacement of four bytes; `rbp` and `r13` have no form without one.
                const scale: i32 = if (f.evex) |v| v.scale else 1;
                const short = if (@rem(m.disp, scale) == 0) math.cast(i8, @divTrunc(m.disp, scale)) else null;
                const mode: u8 = if (m.base == null)
                    0
                else if (m.disp == 0 and m.base.? & 7 != 5)
                    0
                else if (short != null)
                    0x40
                else
                    0x80;
                if (plain) {
                    try o.bytes.append(o.a, mode | reg | (m.base.? & 7));
                } else {
                    try o.bytes.append(o.a, mode | reg | 4);
                    const index: u8 = if (m.index) |i| i & 7 else 4;
                    try o.bytes.append(o.a, @as(u8, m.scale) << 6 | index << 3 | if (m.base) |b| @as(u8, b & 7) else 5);
                }
                if (m.base == null or mode == 0x80) {
                    try o.little(m.disp, 4);
                } else if (mode == 0x40) {
                    try o.little(short.?, 1);
                }
            },
            else => unreachable,
        }
    }
    if (f.imm) |i| {
        try fits(i.value, i.size);
        try o.little(i.value, i.size);
    }
    for (o.fixes.items[wait..]) |*fix| fix.end = o.here();
}

/// An immediate is written signed or unsigned.
fn fits(v: i128, size: u8) Error!void {
    const bits: u7 = @intCast(size * 8);
    if (v >= @as(i128, 1) << bits or v < -(@as(i128, 1) << (bits - 1))) return error.ImmediateRange;
}

/// The value that `size` bytes hold, read signed.
fn signed(v: i128, size: u8) Error!i128 {
    try fits(v, size);
    const bits: u7 = @intCast(size * 8);
    return if (v >= @as(i128, 1) << (bits - 1)) v - (@as(i128, 1) << bits) else v;
}

const conds = [_]struct { []const u8, u4 }{
    .{ "o", 0 },   .{ "no", 1 },   .{ "b", 2 },    .{ "c", 2 },   .{ "nae", 2 }, .{ "ae", 3 },  .{ "nb", 3 },
    .{ "nc", 3 },  .{ "e", 4 },    .{ "z", 4 },    .{ "ne", 5 },  .{ "nz", 5 },  .{ "be", 6 },  .{ "na", 6 },
    .{ "a", 7 },   .{ "nbe", 7 },  .{ "s", 8 },    .{ "ns", 9 },  .{ "p", 10 },  .{ "pe", 10 }, .{ "np", 11 },
    .{ "po", 11 }, .{ "l", 12 },   .{ "nge", 12 }, .{ "ge", 13 }, .{ "nl", 13 }, .{ "le", 14 }, .{ "ng", 14 },
    .{ "g", 15 },  .{ "nle", 15 },
};

pub fn cond(s: []const u8) ?u4 {
    for (conds) |c| if (eql(u8, s, c[0])) return c[1];
    return null;
}

pub fn fixedBytes(name: []const u8) ?[]const u8 {
    const Row = struct { []const u8, []const u8 };
    const rows = [_]Row{
        .{ "nop", "\x90" },                 .{ "pause", "\xf3\x90" },        .{ "ret", "\xc3" },
        .{ "retq", "\xc3" },                .{ "int3", "\xcc" },             .{ "ud2", "\x0f\x0b" },
        .{ "hlt", "\xf4" },                 .{ "syscall", "\x0f\x05" },      .{ "sysenter", "\x0f\x34" },
        .{ "sysret", "\x0f\x07" },          .{ "sysretq", "\x48\x0f\x07" },  .{ "cpuid", "\x0f\xa2" },
        .{ "rdtsc", "\x0f\x31" },           .{ "rdtscp", "\x0f\x01\xf9" },   .{ "rdpmc", "\x0f\x33" },
        .{ "xgetbv", "\x0f\x01\xd0" },      .{ "xsetbv", "\x0f\x01\xd1" },   .{ "rdmsr", "\x0f\x32" },
        .{ "wrmsr", "\x0f\x30" },           .{ "cli", "\xfa" },              .{ "sti", "\xfb" },
        .{ "cld", "\xfc" },                 .{ "std", "\xfd" },              .{ "clc", "\xf8" },
        .{ "stc", "\xf9" },                 .{ "cmc", "\xf5" },              .{ "mfence", "\x0f\xae\xf0" },
        .{ "lfence", "\x0f\xae\xe8" },      .{ "sfence", "\x0f\xae\xf8" },   .{ "pushfq", "\x9c" },
        .{ "pushf", "\x9c" },               .{ "popfq", "\x9d" },            .{ "popf", "\x9d" },
        .{ "cdq", "\x99" },                 .{ "cqo", "\x48\x99" },          .{ "cdqe", "\x48\x98" },
        .{ "cwde", "\x98" },                .{ "cwd", "\x66\x99" },          .{ "cbw", "\x66\x98" },
        .{ "swapgs", "\x0f\x01\xf8" },      .{ "iretq", "\x48\xcf" },        .{ "iretd", "\xcf" },
        .{ "wbinvd", "\x0f\x09" },          .{ "invd", "\x0f\x08" },         .{ "leave", "\xc9" },
        .{ "fninit", "\xdb\xe3" },          .{ "fnclex", "\xdb\xe2" },       .{ "emms", "\x0f\x77" },
        .{ "endbr64", "\xf3\x0f\x1e\xfa" }, .{ "sahf", "\x9e" },             .{ "lahf", "\x9f" },
        .{ "vzeroupper", "\xc5\xf8\x77" },  .{ "vzeroall", "\xc5\xfc\x77" }, .{ "movsb", "\xa4" },
        .{ "movsw", "\x66\xa5" },           .{ "movsd", "\xa5" },            .{ "movsq", "\x48\xa5" },
        .{ "stosb", "\xaa" },               .{ "stosw", "\x66\xab" },        .{ "stosd", "\xab" },
        .{ "stosq", "\x48\xab" },           .{ "lodsb", "\xac" },            .{ "lodsw", "\x66\xad" },
        .{ "lodsd", "\xad" },               .{ "lodsq", "\x48\xad" },        .{ "scasb", "\xae" },
        .{ "scasw", "\x66\xaf" },           .{ "scasd", "\xaf" },            .{ "scasq", "\x48\xaf" },
        .{ "cmpsb", "\xa6" },               .{ "cmpsw", "\x66\xa7" },        .{ "cmpsd", "\xa7" },
        .{ "cmpsq", "\x48\xa7" },           .{ "insb", "\x6c" },             .{ "insw", "\x66\x6d" },
        .{ "insd", "\x6d" },                .{ "outsb", "\x6e" },            .{ "outsw", "\x66\x6f" },
        .{ "outsd", "\x6f" },               .{ "monitor", "\x0f\x01\xc8" },  .{ "mwait", "\x0f\x01\xc9" },
        .{ "stac", "\x0f\x01\xcb" },        .{ "clac", "\x0f\x01\xca" },     .{ "clts", "\x0f\x06" },
        .{ "vmcall", "\x0f\x01\xc1" },      .{ "xend", "\x0f\x01\xd5" },     .{ "xtest", "\x0f\x01\xd6" },
        .{ "serialize", "\x0f\x01\xe8" },   .{ "vmlaunch", "\x0f\x01\xc2" }, .{ "vmresume", "\x0f\x01\xc3" },
        .{ "vmxoff", "\x0f\x01\xc4" },      .{ "vmfunc", "\x0f\x01\xd4" },   .{ "vmmcall", "\x0f\x01\xd9" },
        .{ "stgi", "\x0f\x01\xdc" },        .{ "clgi", "\x0f\x01\xdd" },     .{ "encls", "\x0f\x01\xcf" },
        .{ "enclu", "\x0f\x01\xd7" },       .{ "enclv", "\x0f\x01\xc0" },    .{ "retf", "\xcb" },
        .{ "retfq", "\x48\xcb" },           .{ "rsm", "\x0f\xaa" },          .{ "fnop", "\xd9\xd0" },
    };
    for (rows) |r| if (eql(u8, name, r[0])) return r[1];
    return null;
}

/// The general register of this name.
pub fn general(name: []const u8) ?struct { n: u4, size: u8 } {
    const r = register(name) orelse return null;
    // Two operands could hold halves of one register, which no caller tells apart.
    return if (r.class != .gp or r.high) null else .{ .n = r.n, .size = r.size };
}

pub fn generalName(a: std.mem.Allocator, n: u4, size: u8) Error![]const u8 {
    if (n > 7) return fmt.allocPrint(a, "r{d}{s}", .{ n, switch (size) {
        1 => "b",
        2 => "w",
        4 => "d",
        8 => "",
        else => return error.InvalidOperands,
    } });
    const old = [_][]const u8{ "ax", "cx", "dx", "bx", "sp", "bp", "si", "di" };
    return switch (size) {
        1 => if (n < 4) fmt.allocPrint(a, "{c}l", .{old[n][0]}) else fmt.allocPrint(a, "{s}l", .{old[n]}),
        2 => old[n],
        4 => fmt.allocPrint(a, "e{s}", .{old[n]}),
        8 => fmt.allocPrint(a, "r{s}", .{old[n]}),
        else => error.InvalidOperands,
    };
}

pub const Target = struct {
    pub const word = 2;
    pub const align_is_power = false;
    pub const nop = "\x90";
    /// The code after them runs only if something goes there.
    pub const last: []const []const u8 = &.{
        "jmp",  "jmpq",  "ret",  "retq",  "ud2",   "hlt", "iretq", "iretd", "sysretq", "sysret",
        "retf", "retfq", "lret", "lretq", "lretl",
    };
    pub const comments: asmr.Comments = .{ .line = &.{ "#", "//" } };
    pub const cfa_reg: u16 = 7; // rsp
    pub const cfa_offset: i64 = 8;

    /// DWARF register number for a lower-case x86-64 register name (optional `%` prefix).
    pub fn dwarfRegister(raw: []const u8) ?u16 {
        const s = if (raw.len > 1 and raw[0] == '%') raw[1..] else raw;
        if (eql(u8, s, "rip")) return 16;
        if (eql(u8, s, "rflags") or eql(u8, s, "eflags")) return 49;
        const r = register(s) orelse return null;
        return switch (r.class) {
            .gp => if (r.high) null else ([16]u16{ 0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15 })[r.n],
            .vector => if (r.number() < 16) @as(u16, 17) + r.number() else @as(u16, 67) + (r.number() - 16),
            .segment => @as(u16, 50) + r.n,
            .mask => @as(u16, 118) + r.n,
            else => null,
        };
    }

    /// The syntax is AT&T's.
    att: bool = false,
    form: @FieldType(evex.Extra, "form") = .any,

    pub fn directive(t: *Target, _: *Output, name: []const u8, args: []const u8) Error!void {
        if (eql(u8, name, ".intel_syntax") and (args.len == 0 or eql(u8, args, "noprefix"))) {
            t.att = false;
        } else if (eql(u8, name, ".att_syntax") and (args.len == 0 or eql(u8, args, "prefix"))) {
            t.att = true;
        } else return error.UnknownInstruction;
    }

    pub fn instruction(t: *Target, o: *Output, name: []const u8, text: []const u8) Error!void {
        const low = try std.ascii.allocLowerString(o.a, text);
        for ([_]struct { []const u8, u8 }{
            .{ "lock", 0xf0 },  .{ "rep", 0xf3 },   .{ "repe", 0xf3 },     .{ "repz", 0xf3 },
            .{ "repne", 0xf2 }, .{ "repnz", 0xf2 }, .{ "xacquire", 0xf2 }, .{ "xrelease", 0xf3 },
        }) |p| {
            if (eql(u8, name, p[0])) {
                const end = std.mem.findAny(u8, low, blanks) orelse low.len;
                // 0x66 would come first, as LLVM writes it, and either order means the same.
                try o.bytes.append(o.a, p[1]);
                // A lock before `;` stands alone.
                if (end == 0) return;
                return t.instruction(o, low[0..end], std.mem.trim(u8, text[end..], blanks));
            }
        }
        if (eql(u8, name, "{vex}") or eql(u8, name, "{evex}")) {
            const end = std.mem.findAny(u8, low, blanks) orelse return error.InvalidOperands;
            // Only names with `v` are known to have the form that is asked for.
            try need(low[0] == 'v' and t.form == .any);
            t.form = if (name[1] == 'v') .vex else .evex;
            defer t.form = .any;
            return t.instruction(o, low[0..end], std.mem.trim(u8, text[end..], blanks));
        }
        if (t.att) return att.instruction(o, name, text, .{ .form = t.form });
        if (low.len == 0) return o.bytes.appendSlice(o.a, fixedBytes(name) orelse return error.UnknownInstruction);
        var low_parts: [6][]const u8 = undefined;
        var parts: [6][]const u8 = undefined;
        const lows = try asmr.split(low, &low_parts);
        const names = try asmr.split(text, &parts);
        // `movsb` and its kin may name what they move.
        var list: [6]Operand = undefined;
        var count: usize = 0;
        var extra: evex.Extra = .{ .form = t.form };
        for (lows, names, 0..) |l, n, i| {
            if (evex.Extra.rounding(l)) |q| {
                try need(extra.quiet == null and i != 0);
                extra.quiet = q;
                continue;
            }
            const s = if (i == 0) try extra.strip(l) else l;
            list[count] = try operand(s, n[0..s.len]);
            count += 1;
        }
        return encode(o, name, list[0..count], extra);
    }
};

/// The comparisons that a name can hold in place of a number. The first eight are those of SSE.
const predicates = [_][]const u8{
    "eq",       "lt",      "le",     "unord",  "neq",     "nlt",   "nle",   "ord",    "eq_uq",
    "nge",      "ngt",     "false",  "neq_oq", "ge",      "gt",    "true",  "eq_os",  "lt_oq",
    "le_oq",    "unord_s", "neq_us", "nlt_uq", "nle_uq",  "ord_s", "eq_us", "nge_uq", "ngt_uq",
    "false_os", "neq_os",  "ge_oq",  "gt_oq",  "true_us",
};

/// `cmpltps` is `cmpps` with 1 at its end, and `vpcmpleud` is `vpcmpud` with 2.
fn compared(a: std.mem.Allocator, name: []const u8) Error!?struct { []const u8, u8 } {
    const vex = name[0] == 'v';
    const lead: []const u8 = if (!vex) "cmp" else if (std.mem.startsWith(u8, name, "vpcmp")) "vpcmp" else "vcmp";
    if (!std.mem.startsWith(u8, name, lead)) return null;
    const integers = lead.len == 5;
    // `vpcmpeqd` and `vpcmpgtd` are instructions of their own.
    const tails: []const []const u8 = if (integers)
        &.{ "ub", "uw", "ud", "uq", "b", "w", "d", "q" }
    else
        &.{ "ps", "pd", "ss", "sd", "ph", "sh" };
    for (tails) |tail| {
        if (name.len > lead.len + tail.len and std.mem.endsWith(u8, name, tail)) {
            const word = name[lead.len .. name.len - tail.len];
            for (predicates[0..if (vex and !integers) 32 else 8], 0..) |p, i| {
                if (eql(u8, p, word)) {
                    if (integers and (i == 3 or i == 7 or (i == 0 and tail.len == 1))) return null;
                    return .{ try std.mem.concat(a, u8, &.{ lead, tail }), @intCast(i) };
                }
            }
        }
    }
    return null;
}

/// Encodes one instruction with operands, in the order of Intel's syntax.
pub fn encode(o: *Output, name: []const u8, v: []const Operand, extra: evex.Extra) Error!void {
    if (v.len < 6) {
        if (try compared(o.a, name)) |c| {
            var list: [6]Operand = undefined;
            @memcpy(list[0..v.len], v);
            list[v.len] = .{ .imm = c[1] };
            return encode(o, c[0], list[0 .. v.len + 1], extra);
        }
    }
    // Only AVX-512 has these, and nothing else may see them.
    var wide = false;
    for (v) |x| switch (x) {
        .reg => |r| wide = wide or r.upper or r.class == .mask or (r.class == .vector and r.size == 64),
        .mem => |m| wide = wide or m.upper or m.times != 0 or m.size == 64 or m.lanes == 64,
        else => {},
    };
    if (extra.form == .vex and (wide or extra.any())) return error.InvalidOperands;
    if (wide or extra.any()) return if (!try evex.encode(o, name, v, extra)) error.UnknownInstruction;
    const at = o.bytes.items.len;
    inline for (.{ flow, integer, system, vector }) |group| if (group(o, name, v) catch |err| {
        // Older forms of an instruction take less than its form with EVEX.
        if (err != error.InvalidOperands or name[0] != 'v') return err;
        o.bytes.shrinkRetainingCapacity(at);
        return if (!(evex.encode(o, name, v, extra) catch return err)) err;
    }) return;
    return if (!try evex.encode(o, name, v, extra)) error.UnknownInstruction;
}

fn sizeOf(v: Operand) u8 {
    return switch (v) {
        .reg => |r| r.size,
        .mem => |m| m.size,
        else => 0,
    };
}

fn gpReg(v: Operand) Error!Reg {
    return if (v == .reg and v.reg.class == .gp) v.reg else error.InvalidOperands;
}

fn isGp(v: Operand) bool {
    return v == .reg and v.reg.class == .gp;
}

fn isReg(v: Operand, class: Class) bool {
    return v == .reg and v.reg.class == class;
}

fn asByte(v: Operand) ?Reg {
    return if (v == .reg) v.reg else null;
}

/// ModRM forms of integers: `op` for more than one byte, `op - 1` for one byte.
fn modrm(o: *Output, comptime lead: []const u8, op: u8, size: u8, reg: Operand, rm: Operand) Error!void {
    const r = try gpReg(reg);
    try need(size == 1 or size == 2 or size == 4 or size == 8);
    return emit(o, .{
        .op = lead ++ &[_]u8{if (size == 1) op - 1 else op},
        .size = if (size == 1) 4 else size,
        .bytes = .{ r, asByte(rm) },
        .reg = r.n,
        .rm = rm,
    });
}

/// The same with a number in place of the register.
fn extended(
    o: *Output,
    comptime lead: []const u8,
    op: u8,
    digit: u4,
    size: u8,
    rm: Operand,
    imm: @FieldType(Form, "imm"),
) Error!void {
    try need(rm == .mem or isGp(rm));
    try need(size == 1 or size == 2 or size == 4 or size == 8);
    return emit(o, .{
        .op = lead ++ &[_]u8{if (size == 1) op - 1 else op},
        .size = if (size == 1) 4 else size,
        .bytes = .{ asByte(rm), null },
        .reg = digit,
        .rm = rm,
        .imm = imm,
    });
}

/// The size that two operands share.
fn shared(a: Operand, b: Operand) Error!u8 {
    const x = sizeOf(a);
    const y = sizeOf(b);
    try need((x != 0 or y != 0) and (x == 0 or y == 0 or x == y));
    return @max(x, y);
}

fn flow(o: *Output, name: []const u8, v: []const Operand) Error!bool {
    const call = eql(u8, name, "call");
    const jump = eql(u8, name, "jmp");
    if (call or jump) {
        try need(v.len == 1);
        switch (v[0]) {
            .name => |n| {
                const symbol = asmr.marked(n, asmr.symbol_mark);
                try o.bytes.append(o.a, if (call) 0xe8 else 0xe9);
                if (symbol) |s| {
                    try o.refs.append(o.a, .{ .at = o.here(), .symbol = s, .kind = .call });
                } else try o.fixes.append(o.a, .{ .at = o.here(), .end = o.here() + 4, .label = n, .kind = .rel32 });
                try o.little(0, 4);
            },
            .reg, .mem => {
                try need(if (v[0] == .reg)
                    isGp(v[0]) and v[0].reg.size == 8
                else
                    v[0].mem.size == 0 or v[0].mem.size == 8);
                try emit(o, .{ .op = "\xff", .reg = if (call) 2 else 4, .rm = v[0] });
            },
            .imm => return error.InvalidOperands,
        }
        return true;
    }
    if (name.len > 1 and name[0] == 'j') {
        if (cond(name[1..])) |c| {
            try need(v.len == 1 and v[0] == .name and asmr.isLabel(v[0].name));
            try o.bytes.appendSlice(o.a, &.{ 0x0f, 0x80 + @as(u8, c) });
            try o.fixes.append(o.a, .{ .at = o.here(), .end = o.here() + 4, .label = v[0].name, .kind = .rel32 });
            try o.little(0, 4);
            return true;
        }
    }
    const Near = struct { []const u8, u8 };
    for ([_]Near{ .{ "loopne", 0xe0 }, .{ "loope", 0xe1 }, .{ "loop", 0xe2 }, .{ "jrcxz", 0xe3 } }) |x| {
        if (eql(u8, name, x[0])) {
            try need(v.len == 1 and v[0] == .name and asmr.isLabel(v[0].name));
            try o.bytes.append(o.a, x[1]);
            try o.fixes.append(o.a, .{ .at = o.here(), .end = o.here() + 1, .label = v[0].name, .kind = .rel8 });
            try o.little(0, 1);
            return true;
        }
    }
    if (eql(u8, name, "ret")) {
        try need(v.len == 1 and v[0] == .imm);
        try emit(o, .{ .op = "\xc2", .imm = .{ .value = v[0].imm, .size = 2 } });
        return true;
    }
    if (eql(u8, name, "int")) {
        try need(v.len == 1 and v[0] == .imm);
        if (v[0].imm == 3) {
            try o.bytes.append(o.a, 0xcc);
        } else {
            try emit(o, .{ .op = "\xcd", .imm = .{ .value = v[0].imm, .size = 1 } });
        }
        return true;
    }
    return false;
}

fn regMem(o: *Output, store: u8, load: u8, dst: Operand, src: Operand) Error!void {
    const size = try shared(dst, src);
    if (src == .mem) return modrm(o, "", load, size, dst, src);
    return modrm(o, "", store, size, src, dst);
}

fn move(o: *Output, dst: Operand, src: Operand, kind: enum { mov, movabs }) Error!void {
    // `movabs` with an address of eight bytes is another instruction.
    try need(kind == .mov or src == .imm);
    const to_special = isReg(dst, .control) or isReg(dst, .debug);
    if (to_special or isReg(src, .control) or isReg(src, .debug)) {
        const special = (if (to_special) dst else src).reg;
        const r = if (to_special) src else dst;
        try need(isGp(r) and r.reg.size == 8);
        const op = [_]u8{
            0x0f,
            @as(u8, 0x20) + @as(u8, @intFromBool(special.class == .debug)) + @as(u8, if (to_special) 2 else 0),
        };
        try emit(o, .{ .op = &op, .reg = special.n, .rm = r });
        return;
    }
    if (isReg(dst, .segment) or isReg(src, .segment)) {
        const to = isReg(dst, .segment);
        const r = if (to) src else dst;
        try need(r == .mem or isGp(r));
        // Into a segment register, the width of the source says nothing.
        const size: u8 = if (r == .reg and r.reg.size == 8 and !to) 8 else 4;
        try emit(o, .{ .op = if (to) "\x8e" else "\x8c", .size = size, .reg = (if (to) dst else src).reg.n, .rm = r });
        return;
    }
    if (src == .imm) {
        const size = sizeOf(dst);
        try need(size != 0 and size <= 8);
        const value = if (size == 8 and kind == .mov) try signed(src.imm, size) else src.imm;
        try fits(value, size);
        const small = size == 8 and math.cast(i32, value) != null and kind == .mov;
        if (isGp(dst) and !small) {
            const r = dst.reg;
            try emit(o, .{
                .op = if (size == 1) "\xb0" else "\xb8",
                .size = if (size == 1) 4 else size,
                .bytes = .{ r, null },
                .short = r.n,
                .imm = .{ .value = value, .size = size },
            });
            return;
        }
        if (size == 8 and math.cast(i32, value) == null) return error.ImmediateRange;
        try extended(o, "", 0xc7, 0, size, dst, .{ .value = value, .size = @min(size, 4) });
        return;
    }
    return regMem(o, 0x89, 0x8b, dst, src);
}

fn integer(output: *Output, name: []const u8, operands: []const Operand) Error!bool {
    for ([_][]const u8{ "add", "or", "adc", "sbb", "and", "sub", "xor", "cmp" }, 0..) |x, i| {
        if (eql(u8, name, x)) {
            try need(operands.len == 2);
            const base: u8 = @intCast(i * 8);
            const n: u4 = @intCast(i);
            if (operands[1] == .imm) {
                const size = sizeOf(operands[0]);
                try need(size != 0 and size <= 8);
                // Eight bytes take four, which extend their sign.
                const value = if (size == 8) operands[1].imm else try signed(operands[1].imm, size);
                const wide = @min(size, 4);
                if (size != 1 and math.cast(i8, value) != null) {
                    try extended(output, "", 0x83, n, size, operands[0], .{ .value = value, .size = 1 });
                } else if (math.cast(i32, value) == null) {
                    return error.ImmediateRange;
                } else if (isGp(operands[0]) and operands[0].reg.n == 0 and !operands[0].reg.high) {
                    try emit(output, .{
                        .op = &.{base + 4 + @as(u8, @intFromBool(size != 1))},
                        .size = if (size == 1) 4 else size,
                        .imm = .{ .value = value, .size = wide },
                    });
                } else try extended(output, "", 0x81, n, size, operands[0], .{ .value = value, .size = wide });
            } else try regMem(output, base + 1, base + 3, operands[0], operands[1]);
            return true;
        }
    }
    if (eql(u8, name, "mov") or eql(u8, name, "movabs")) {
        try need(operands.len == 2);
        try move(output, operands[0], operands[1], if (name.len == 3) .mov else .movabs);
        return true;
    }
    if (eql(u8, name, "test")) {
        try need(operands.len == 2);
        if (operands[1] == .imm) {
            const size = sizeOf(operands[0]);
            try need(size != 0 and size <= 8);
            if (size == 8 and math.cast(i32, operands[1].imm) == null) return error.ImmediateRange;
            const imm: @FieldType(Form, "imm") = .{ .value = operands[1].imm, .size = @min(size, 4) };
            if (isGp(operands[0]) and operands[0].reg.n == 0 and !operands[0].reg.high) {
                try emit(output, .{
                    .op = if (size == 1) "\xa8" else "\xa9",
                    .size = if (size == 1) 4 else size,
                    .imm = imm,
                });
            } else try extended(output, "", 0xf7, 0, size, operands[0], imm);
        } else try regMem(output, 0x85, 0x85, operands[0], operands[1]);
        return true;
    }
    if (eql(u8, name, "xchg")) {
        try need(operands.len == 2);
        const size = try shared(operands[0], operands[1]);
        if (isGp(operands[0]) and isGp(operands[1]) and size != 1) {
            for (0..2) |i| {
                if (operands[i].reg.n == 0) {
                    const other = operands[1 - i].reg.n;
                    // `xchg eax, eax` clears the upper half, which 0x90 does not.
                    if (other == 0 and size == 4) break;
                    try emit(output, .{ .op = "\x90", .size = size, .short = other });
                    return true;
                }
            }
        }
        const swap = operands[1] == .mem or operands[0] == .reg;
        try modrm(output, "", 0x87, size, operands[if (swap) 0 else 1], operands[if (swap) 1 else 0]);
        return true;
    }
    for ([_][]const u8{ "inc", "dec", "not", "neg", "mul", "imul", "div", "idiv" }, 0..) |x, i| {
        if (eql(u8, name, x) and operands.len == 1) {
            const size = sizeOf(operands[0]);
            try need(size != 0);
            try extended(output, "", if (i < 2) 0xff else 0xf7, @intCast(i), size, operands[0], null);
            return true;
        }
    }
    if (eql(u8, name, "imul")) {
        const size = try shared(
            operands[0],
            if (operands.len > 1 and operands[1] != .imm) operands[1] else operands[0],
        );
        try need(isGp(operands[0]) and size != 1 and operands.len <= 3);
        if (operands.len == 2 and operands[1] != .imm) {
            try modrm(output, "\x0f", 0xaf, size, operands[0], operands[1]);
            return true;
        }
        const last = operands[operands.len - 1];
        try need(last == .imm);
        const value = if (size == 8) last.imm else try signed(last.imm, size);
        const small = math.cast(i8, value) != null;
        if (math.cast(i32, value) == null) return error.ImmediateRange;
        try emit(output, .{
            .op = if (small) "\x6b" else "\x69",
            .size = size,
            .reg = operands[0].reg.n,
            .rm = operands[operands.len - 2],
            .imm = .{ .value = value, .size = if (small) 1 else @min(size, 4) },
        });
        return true;
    }
    if (eql(u8, name, "push") or eql(u8, name, "pop")) {
        try need(operands.len == 1);
        const push = name.len == 4;
        switch (operands[0]) {
            .reg => |r| {
                if (r.class == .segment) {
                    try need(r.n >= 4);
                    // LLVM reads the name as the form of two bytes.
                    try output.bytes.appendSlice(
                        output.a,
                        &.{ 0x66, 0x0f, @as(u8, if (r.n == 4) 0xa0 else 0xa8) + @as(u8, @intFromBool(!push)) },
                    );
                    return true;
                }
                try need(r.class == .gp and (r.size == 8 or r.size == 2));
                try emit(output, .{
                    .op = if (push) "\x50" else "\x58",
                    .size = if (r.size == 2) 2 else 4,
                    .short = r.n,
                });
            },
            .mem => |m| {
                try need(m.size == 8 or m.size == 0);
                try emit(output, .{ .op = if (push) "\xff" else "\x8f", .reg = if (push) 6 else 0, .rm = operands[0] });
            },
            .imm => |x| {
                try need(push);
                if (math.cast(i32, x) == null) return error.ImmediateRange;
                const small = math.cast(i8, x) != null;
                try emit(output, .{
                    .op = if (small) "\x6a" else "\x68",
                    .imm = .{ .value = x, .size = if (small) 1 else 4 },
                });
            },
            .name => return error.InvalidOperands,
        }
        return true;
    }
    for ([_][]const u8{ "rol", "ror", "rcl", "rcr", "shl", "shr", "sal", "sar" }, 0..) |x, i| {
        if (eql(u8, name, x)) {
            try need(operands.len == 1 or operands.len == 2);
            const digit: u4 = if (i == 6) 4 else @intCast(i);
            const size = sizeOf(operands[0]);
            try need(size != 0);
            if (operands.len == 1 or (operands[1] == .imm and operands[1].imm == 1)) {
                try extended(output, "", 0xd1, digit, size, operands[0], null);
            } else if (operands[1] == .imm) {
                try extended(output, "", 0xc1, digit, size, operands[0], .{ .value = operands[1].imm, .size = 1 });
            } else {
                const c = try gpReg(operands[1]);
                try need(c.n == 1 and c.size == 1);
                try extended(output, "", 0xd3, digit, size, operands[0], null);
            }
            return true;
        }
    }
    for ([_][]const u8{ "shld", "shrd" }, 0..) |x, i| {
        if (eql(u8, name, x)) {
            try need(operands.len == 3 and isGp(operands[1]) and operands[1].reg.size != 1);
            const size = try shared(operands[0], operands[1]);
            const cl = isGp(operands[2]) and operands[2].reg.n == 1 and operands[2].reg.size == 1;
            try need(cl or operands[2] == .imm);
            const op = [_]u8{ 0x0f, @as(u8, if (i == 0) 0xa4 else 0xac) + @as(u8, @intFromBool(cl)) };
            try emit(output, .{
                .op = &op,
                .size = size,
                .reg = operands[1].reg.n,
                .rm = operands[0],
                .imm = if (cl) null else .{ .value = operands[2].imm, .size = 1 },
            });
            return true;
        }
    }
    for ([_][]const u8{ "bt", "bts", "btr", "btc" }, 0..) |x, i| {
        if (eql(u8, name, x)) {
            try need(operands.len == 2);
            if (operands[1] == .imm) {
                try need(sizeOf(operands[0]) > 1);
                try extended(output, "\x0f", 0xba, @intCast(4 + i), sizeOf(operands[0]), operands[0], .{
                    .value = operands[1].imm,
                    .size = 1,
                });
            } else {
                const size = try shared(operands[0], operands[1]);
                try need(size != 1);
                try modrm(output, "\x0f", @intCast(0xa3 + 8 * i), size, operands[1], operands[0]);
            }
            return true;
        }
    }
    const Two = struct { []const u8, u8 };
    // Register into memory or register.
    for ([_]Two{ .{ "cmpxchg", 0xb1 }, .{ "xadd", 0xc1 } }) |x| {
        if (eql(u8, name, x[0])) {
            try need(operands.len == 2);
            try modrm(output, "\x0f", x[1], try shared(operands[0], operands[1]), operands[1], operands[0]);
            return true;
        }
    }
    if (eql(u8, name, "cmpxchg8b") or eql(u8, name, "cmpxchg16b")) {
        try need(operands.len == 1 and operands[0] == .mem);
        try emit(output, .{ .op = group_9, .size = if (name.len == 10) 8 else 4, .reg = 1, .rm = operands[0] });
        return true;
    }
    const Scan = struct { []const u8, u8, u8 };
    for ([_]Scan{
        .{ "bsf", 0, 0xbc },      .{ "bsr", 0, 0xbd }, .{ "popcnt", 0xf3, 0xb8 }, .{ "tzcnt", 0xf3, 0xbc },
        .{ "lzcnt", 0xf3, 0xbd },
    }) |x| {
        if (eql(u8, name, x[0])) {
            try need(operands.len == 2 and isGp(operands[0]) and (operands[1] == .mem or isGp(operands[1])));
            const size = try shared(operands[0], operands[1]);
            try need(size != 1);
            try emit(output, .{
                .prefix = x[1],
                .op = &.{ 0x0f, x[2] },
                .size = size,
                .reg = operands[0].reg.n,
                .rm = operands[1],
            });
            return true;
        }
    }
    for ([_]Two{ .{ "movzx", 0xb6 }, .{ "movsx", 0xbe } }) |x| {
        if (eql(u8, name, x[0])) {
            try need(operands.len == 2 and isGp(operands[0]) and (operands[1] == .mem or isGp(operands[1])));
            const from = sizeOf(operands[1]);
            try need((from == 1 or from == 2) and operands[0].reg.size > from);
            try emit(output, .{
                .op = &.{ 0x0f, x[1] + from - 1 },
                .size = operands[0].reg.size,
                .bytes = .{ asByte(operands[1]), null },
                .reg = operands[0].reg.n,
                .rm = operands[1],
            });
            return true;
        }
    }
    if (eql(u8, name, "crc32")) {
        const from = sizeOf(if (operands.len == 2) operands[1] else return error.InvalidOperands);
        try need(isGp(operands[0]) and (operands[1] == .mem or isGp(operands[1])) and from != 0);
        // Eight bytes go into a register of eight, and one byte may.
        try need(if (operands[0].reg.size == 8) from == 8 or from == 1 else operands[0].reg.size == 4 and from <= 4);
        try emit(output, .{
            .prefix = 0xf2,
            .op = if (from == 1) "\x0f\x38\xf0" else "\x0f\x38\xf1",
            .size = if (from == 2) 2 else operands[0].reg.size,
            .bytes = .{ asByte(operands[1]), null },
            .reg = operands[0].reg.n,
            .rm = operands[1],
        });
        return true;
    }
    if (eql(u8, name, "movsxd")) {
        try need(operands.len == 2 and
            isGp(operands[0]) and
            operands[0].reg.size == 8 and
            (sizeOf(operands[1]) == 4 or sizeOf(operands[1]) == 0));
        try emit(output, .{ .op = "\x63", .size = 8, .reg = operands[0].reg.n, .rm = operands[1] });
        return true;
    }
    if (eql(u8, name, "lea")) {
        try need(operands.len == 2 and isGp(operands[0]) and operands[0].reg.size != 1 and operands[1] == .mem);
        try emit(output, .{ .op = "\x8d", .size = operands[0].reg.size, .reg = operands[0].reg.n, .rm = operands[1] });
        return true;
    }
    if (eql(u8, name, "bswap")) {
        try need(operands.len == 1 and isGp(operands[0]) and operands[0].reg.size >= 4);
        try emit(output, .{ .op = "\x0f\xc8", .size = operands[0].reg.size, .short = operands[0].reg.n });
        return true;
    }
    if (std.mem.startsWith(u8, name, "set")) {
        if (cond(name[3..])) |c| {
            try need(operands.len == 1 and
                (sizeOf(operands[0]) == 1 or (operands[0] == .mem and operands[0].mem.size == 0)));
            try extended(output, "\x0f", 0x91 + @as(u8, c), 0, 1, operands[0], null);
            return true;
        }
    }
    if (std.mem.startsWith(u8, name, "cmov")) {
        if (cond(name[4..])) |c| {
            try need(operands.len == 2);
            const size = try shared(operands[0], operands[1]);
            try need(size != 1);
            try modrm(output, "\x0f", 0x40 + @as(u8, c), size, operands[0], operands[1]);
            return true;
        }
    }
    // BMI: the middle operand is in VEX.
    const Bmi = struct { []const u8, u8, u8, bool };
    for ([_]Bmi{
        .{ "andn", 0, 0xf2, false },    .{ "mulx", 0xf2, 0xf6, false }, .{ "pdep", 0xf2, 0xf5, false },
        .{ "pext", 0xf3, 0xf5, false }, .{ "bzhi", 0, 0xf5, true },     .{ "bextr", 0, 0xf7, true },
        .{ "shlx", 0x66, 0xf7, true },  .{ "shrx", 0xf2, 0xf7, true },  .{ "sarx", 0xf3, 0xf7, true },
    }) |x| {
        if (eql(u8, name, x[0])) {
            try need(operands.len == 3 and isGp(operands[0]));
            const middle = try gpReg(operands[if (x[3]) 2 else 1]);
            const rm = operands[if (x[3]) 1 else 2];
            const size = try shared(operands[0], rm);
            try need(size >= 4 and middle.size == size);
            try emit(output, .{
                .prefix = x[1],
                .op = &.{ 0x0f, 0x38, x[2] },
                .reg = operands[0].reg.n,
                .rm = rm,
                .vex = .{ .v = middle.n, .w = size == 8 },
            });
            return true;
        }
    }
    for ([_]Two{ .{ "adcx", 0x66 }, .{ "adox", 0xf3 } }) |x| {
        if (eql(u8, name, x[0])) {
            try need(operands.len == 2 and isGp(operands[0]));
            const size = try shared(operands[0], operands[1]);
            try need(size >= 4);
            try emit(output, .{
                .prefix = x[1],
                .op = "\x0f\x38\xf6",
                .size = size,
                .reg = operands[0].reg.n,
                .rm = operands[1],
            });
            return true;
        }
    }
    return false;
}

fn system(o: *Output, name: []const u8, v: []const Operand) Error!bool {
    // One operand in memory.
    const Row = struct { []const u8, u8, []const u8, u4, u8 };
    for ([_]Row{
        .{ "ldmxcsr", 0, group_15, 2, 4 },
        .{ "stmxcsr", 0, group_15, 3, 4 },
        .{ "vldmxcsr", 0, "", 2, 4 },
        .{ "vstmxcsr", 0, "", 3, 4 },
        .{ "fxsave", 0, group_15, 0, 4 },
        .{ "fxsave64", 0, group_15, 0, 8 },
        .{ "fxrstor", 0, group_15, 1, 4 },
        .{ "fxrstor64", 0, group_15, 1, 8 },
        .{ "xsave", 0, group_15, 4, 4 },
        .{ "xsave64", 0, group_15, 4, 8 },
        .{ "xrstor", 0, group_15, 5, 4 },
        .{ "xrstor64", 0, group_15, 5, 8 },
        .{ "xsaveopt", 0, group_15, 6, 4 },
        .{ "xsaveopt64", 0, group_15, 6, 8 },
        .{ "xsavec", 0, group_9, 4, 4 },
        .{ "xsavec64", 0, group_9, 4, 8 },
        .{ "xsaves", 0, group_9, 5, 4 },
        .{ "xsaves64", 0, group_9, 5, 8 },
        .{ "xrstors", 0, group_9, 3, 4 },
        .{ "xrstors64", 0, group_9, 3, 8 },
        .{ "clflush", 0, group_15, 7, 4 },
        .{ "clflushopt", 0x66, group_15, 7, 4 },
        .{ "clwb", 0x66, group_15, 6, 4 },
        .{ "fldcw", 0, x87_d9, 5, 4 },
        .{ "fnstcw", 0, x87_d9, 7, 4 },
        .{ "fnstenv", 0, x87_d9, 6, 4 },
        .{ "fldenv", 0, x87_d9, 4, 4 },
        .{ "invlpg", 0, group_7, 7, 4 },
        .{ "sgdt", 0, group_7, 0, 4 },
        .{ "sidt", 0, group_7, 1, 4 },
        .{ "lgdt", 0, group_7, 2, 4 },
        .{ "lidt", 0, group_7, 3, 4 },
        .{ "prefetchnta", 0, group_16, 0, 4 },
        .{ "prefetcht0", 0, group_16, 1, 4 },
        .{ "prefetcht1", 0, group_16, 2, 4 },
        .{ "prefetcht2", 0, group_16, 3, 4 },
        .{ "prefetchw", 0, "\x0f\x0d", 1, 4 },
        .{ "vmptrld", 0, group_9, 6, 4 },
        .{ "vmptrst", 0, group_9, 7, 4 },
        .{ "vmclear", 0x66, group_9, 6, 4 },
        .{ "vmxon", 0xf3, group_9, 6, 4 },
    }) |r| {
        if (eql(u8, name, r[0])) {
            if (r[2].len == 0) return false;
            try need(v.len == 1 and v[0] == .mem);
            try emit(o, .{ .prefix = r[1], .op = r[2], .size = r[4], .reg = r[3], .rm = v[0] });
            return true;
        }
    }
    if (eql(u8, name, "fld") or eql(u8, name, "fstp")) {
        try need(v.len == 1 and v[0] == .mem);
        const load = name.len == 3;
        const op: []const u8, const digit: u4 = switch (v[0].mem.size) {
            4 => .{ x87_d9, if (load) 0 else 3 },
            8 => .{ "\xdd", if (load) 0 else 3 },
            10 => .{ "\xdb", if (load) 5 else 7 },
            else => return error.InvalidOperands,
        };
        try emit(o, .{ .op = op, .reg = digit, .rm = v[0] });
        return true;
    }
    if (eql(u8, name, "fnstsw")) {
        try need(v.len == 1);
        if (isGp(v[0]) and v[0].reg.n == 0 and v[0].reg.size == 2) try o.bytes.appendSlice(o.a, "\xdf\xe0") else {
            try need(v[0] == .mem);
            try emit(o, .{ .op = "\xdd", .reg = 7, .rm = v[0] });
        }
        return true;
    }
    const One = struct { []const u8, u8, []const u8, u4, u8 };
    for ([_]One{
        .{ "rdrand", 0, group_9, 6, 0 },       .{ "rdseed", 0, group_9, 7, 0 },
        .{ "rdpid", 0xf3, group_9, 7, 4 },     .{ "rdfsbase", 0xf3, group_15, 0, 0 },
        .{ "rdgsbase", 0xf3, group_15, 1, 0 }, .{ "wrfsbase", 0xf3, group_15, 2, 0 },
        .{ "wrgsbase", 0xf3, group_15, 3, 0 },
    }) |r| {
        if (eql(u8, name, r[0])) {
            try need(v.len == 1 and isGp(v[0]) and v[0].reg.size != 1);
            try emit(o, .{
                .prefix = r[1],
                .op = r[2],
                .size = if (r[4] != 0) r[4] else v[0].reg.size,
                .reg = r[3],
                .rm = v[0],
            });
            return true;
        }
    }
    // Sixteen bits that the processor keeps. Into a register they fill it, and from one only they count.
    for ([_]struct { []const u8, []const u8, u4, bool }{
        .{ "sldt", group_6, 0, true }, .{ "str", group_6, 1, true },   .{ "lldt", group_6, 2, false },
        .{ "ltr", group_6, 3, false }, .{ "verr", group_6, 4, false }, .{ "verw", group_6, 5, false },
        .{ "smsw", group_7, 4, true }, .{ "lmsw", group_7, 6, false },
    }) |r| {
        if (eql(u8, name, r[0])) {
            try need(v.len == 1 and (v[0] == .mem or isGp(v[0])));
            const size = sizeOf(v[0]);
            try need(size == 2 or (v[0] == .mem and size == 0) or (r[3] and v[0] == .reg and size != 1));
            try emit(o, .{ .op = r[1], .size = if (r[3] and v[0] == .reg) size else 4, .reg = r[2], .rm = v[0] });
            return true;
        }
    }
    if (eql(u8, name, "vmread") or eql(u8, name, "vmwrite")) {
        const read = name.len == 6;
        try need(v.len == 2);
        const reg = try gpReg(v[@intFromBool(read)]);
        const rm = v[@intFromBool(!read)];
        try need(reg.size == 8 and (rm == .mem or isGp(rm)));
        try sized(rm, 8);
        try emit(o, .{ .op = if (read) "\x0f\x78" else "\x0f\x79", .reg = reg.n, .rm = rm });
        return true;
    }
    for ([_]struct { []const u8, u8 }{ .{ "invept", 0x80 }, .{ "invvpid", 0x81 } }) |r| {
        if (eql(u8, name, r[0])) {
            try need(v.len == 2 and isGp(v[0]) and v[0].reg.size == 8 and v[1] == .mem);
            try sized(v[1], 16);
            try emit(o, .{ .prefix = 0x66, .op = &.{ 0x0f, 0x38, r[1] }, .reg = v[0].reg.n, .rm = v[1] });
            return true;
        }
    }
    if (eql(u8, name, "retf")) {
        try need(v.len == 1 and v[0] == .imm);
        try emit(o, .{ .op = "\xca", .imm = .{ .value = v[0].imm, .size = 2 } });
        return true;
    }
    if (eql(u8, name, "in") or eql(u8, name, "out")) {
        try need(v.len == 2);
        const out = name.len == 3;
        const acc = try gpReg(v[@intFromBool(out)]);
        const port = v[@intFromBool(!out)];
        try need(acc.n == 0 and !acc.high and acc.size <= 4);
        const wide = @as(u8, @intFromBool(acc.size != 1)) + @as(u8, if (out) 2 else 0);
        if (port == .imm) {
            try emit(o, .{
                .op = &.{0xe4 + wide},
                .size = if (acc.size == 1) 4 else acc.size,
                .imm = .{ .value = port.imm, .size = 1 },
            });
        } else {
            const dx = try gpReg(port);
            try need(dx.n == 2 and dx.size == 2);
            try emit(o, .{ .op = &.{0xec + wide}, .size = if (acc.size == 1) 4 else acc.size });
        }
        return true;
    }
    if (eql(u8, name, "nop")) {
        try need(v.len == 1 and sizeOf(v[0]) >= 2);
        try extended(o, "\x0f", 0x1f, 0, sizeOf(v[0]), v[0], null);
        return true;
    }
    if (eql(u8, name, "invpcid")) {
        try need(v.len == 2 and isGp(v[0]) and v[1] == .mem);
        try emit(o, .{ .prefix = 0x66, .op = "\x0f\x38\x82", .reg = v[0].reg.n, .rm = v[1] });
        return true;
    }
    return false;
}

/// The size in memory of the last operand; 0 for the whole register.
const Sse = struct { []const u8, u8, []const u8, u8, enum { two, three, three_w, three_ymm, implicit_xmm0 } };
const sse = [_]Sse{
    .{ "sqrtss", 0xf3, sqrt_op, 4, .three },
    .{ "sqrtsd", 0xf2, sqrt_op, 8, .three },
    .{ "sqrtps", 0, sqrt_op, 0, .two },
    .{ "sqrtpd", 0x66, sqrt_op, 0, .two },
    .{ "rsqrtss", 0xf3, "\x0f\x52", 4, .three },
    .{ "rcpss", 0xf3, "\x0f\x53", 4, .three },
    .{ "andps", 0, "\x0f\x54", 0, .three },
    .{ "andpd", 0x66, "\x0f\x54", 0, .three },
    .{ "andnps", 0, "\x0f\x55", 0, .three },
    .{ "orps", 0, "\x0f\x56", 0, .three },
    .{ "xorps", 0, "\x0f\x57", 0, .three },
    .{ "xorpd", 0x66, "\x0f\x57", 0, .three },
    .{ "addss", 0xf3, add_op, 4, .three },
    .{ "addsd", 0xf2, add_op, 8, .three },
    .{ "addps", 0, add_op, 0, .three },
    .{ "addpd", 0x66, add_op, 0, .three },
    .{ "mulss", 0xf3, mul_op, 4, .three },
    .{ "mulsd", 0xf2, mul_op, 8, .three },
    .{ "mulps", 0, mul_op, 0, .three },
    .{ "mulpd", 0x66, mul_op, 0, .three },
    .{ "subss", 0xf3, sub_op, 4, .three },
    .{ "subsd", 0xf2, sub_op, 8, .three },
    .{ "subps", 0, sub_op, 0, .three },
    .{ "subpd", 0x66, sub_op, 0, .three },
    .{ "minss", 0xf3, min_op, 4, .three },
    .{ "minsd", 0xf2, min_op, 8, .three },
    .{ "divss", 0xf3, div_op, 4, .three },
    .{ "divsd", 0xf2, div_op, 8, .three },
    .{ "divps", 0, div_op, 0, .three },
    .{ "divpd", 0x66, div_op, 0, .three },
    .{ "maxss", 0xf3, max_op, 4, .three },
    .{ "maxsd", 0xf2, max_op, 8, .three },
    .{ "ucomiss", 0, "\x0f\x2e", 4, .two },
    .{ "ucomisd", 0x66, "\x0f\x2e", 8, .two },
    .{ "comiss", 0, "\x0f\x2f", 4, .two },
    .{ "comisd", 0x66, "\x0f\x2f", 8, .two },
    .{ "cvtss2sd", 0xf3, "\x0f\x5a", 4, .three },
    .{ "cvtsd2ss", 0xf2, "\x0f\x5a", 8, .three },
    .{ "cvtdq2ps", 0, "\x0f\x5b", 0, .two },
    .{ "cvtps2dq", 0x66, "\x0f\x5b", 0, .two },
    .{ "cvttps2dq", 0xf3, "\x0f\x5b", 0, .two },
    .{ "unpcklps", 0, "\x0f\x14", 0, .three },
    .{ "unpckhps", 0, "\x0f\x15", 0, .three },
    .{ "punpckldq", 0x66, "\x0f\x62", 0, .three },
    .{ "punpcklqdq", 0x66, "\x0f\x6c", 0, .three },
    .{ "punpckhqdq", 0x66, "\x0f\x6d", 0, .three },
    .{ "punpckhdq", 0x66, "\x0f\x6a", 0, .three },
    .{ "punpcklbw", 0x66, "\x0f\x60", 0, .three },
    .{ "pcmpeqb", 0x66, "\x0f\x74", 0, .three },
    .{ "pcmpeqw", 0x66, "\x0f\x75", 0, .three },
    .{ "pcmpeqd", 0x66, "\x0f\x76", 0, .three },
    .{ "pcmpgtb", 0x66, "\x0f\x64", 0, .three },
    .{ "pcmpgtd", 0x66, "\x0f\x66", 0, .three },
    .{ "paddb", 0x66, "\x0f\xfc", 0, .three },
    .{ "paddw", 0x66, "\x0f\xfd", 0, .three },
    .{ "paddd", 0x66, "\x0f\xfe", 0, .three },
    .{ "paddq", 0x66, "\x0f\xd4", 0, .three },
    .{ "psubb", 0x66, "\x0f\xf8", 0, .three },
    .{ "psubd", 0x66, "\x0f\xfa", 0, .three },
    .{ "psubq", 0x66, "\x0f\xfb", 0, .three },
    .{ "pmuludq", 0x66, "\x0f\xf4", 0, .three },
    .{ "pand", 0x66, "\x0f\xdb", 0, .three },
    .{ "pandn", 0x66, "\x0f\xdf", 0, .three },
    .{ "por", 0x66, "\x0f\xeb", 0, .three },
    .{ "pxor", 0x66, "\x0f\xef", 0, .three },
    .{ "pminub", 0x66, "\x0f\xda", 0, .three },
    .{ "pmaxub", 0x66, "\x0f\xde", 0, .three },
    .{ "pshufb", 0x66, "\x0f\x38\x00", 0, .three },
    .{ "pmulld", 0x66, "\x0f\x38\x40", 0, .three },
    .{ "ptest", 0x66, "\x0f\x38\x17", 0, .two },
    .{ "aesenc", 0x66, "\x0f\x38\xdc", 0, .three },
    .{ "aesenclast", 0x66, "\x0f\x38\xdd", 0, .three },
    .{ "aesdec", 0x66, "\x0f\x38\xde", 0, .three },
    .{ "aesdeclast", 0x66, "\x0f\x38\xdf", 0, .three },
    .{ "aesimc", 0x66, "\x0f\x38\xdb", 0, .two },
    .{ "sha1nexte", 0, "\x0f\x38\xc8", 0, .three },
    .{ "sha1msg1", 0, "\x0f\x38\xc9", 0, .three },
    .{ "sha1msg2", 0, "\x0f\x38\xca", 0, .three },
    .{ "sha256rnds2", 0, "\x0f\x38\xcb", 0, .implicit_xmm0 },
    .{ "sha256msg1", 0, "\x0f\x38\xcc", 0, .three },
    .{ "sha256msg2", 0, "\x0f\x38\xcd", 0, .three },
    .{ "packssdw", 0x66, "\x0f\x6b", 0, .three },
    .{ "packsswb", 0x66, "\x0f\x63", 0, .three },
    .{ "packusdw", 0x66, "\x0f\x38\x2b", 0, .three },
    .{ "packuswb", 0x66, "\x0f\x67", 0, .three },
    .{ "pavgb", 0x66, "\x0f\xe0", 0, .three },
    .{ "pavgw", 0x66, "\x0f\xe3", 0, .three },
    .{ "pmaddubsw", 0x66, "\x0f\x38\x04", 0, .three },
    .{ "pmaddwd", 0x66, "\x0f\xf5", 0, .three },
    .{ "pmulhrsw", 0x66, "\x0f\x38\x0b", 0, .three },
    .{ "pmulhw", 0x66, "\x0f\xe5", 0, .three },
    .{ "pmulhuw", 0x66, "\x0f\xe4", 0, .three },
    .{ "pmullw", 0x66, "\x0f\xd5", 0, .three },
    .{ "psadbw", 0x66, "\x0f\xf6", 0, .three },
    .{ "psignb", 0x66, "\x0f\x38\x08", 0, .three },
    .{ "psignw", 0x66, "\x0f\x38\x09", 0, .three },
    .{ "psignd", 0x66, "\x0f\x38\x0a", 0, .three },
    .{ "pcmpgtw", 0x66, "\x0f\x65", 0, .three },
    .{ "psubw", 0x66, "\x0f\xf9", 0, .three },
    .{ "minpd", 0x66, min_op, 0, .three },
    .{ "maxpd", 0x66, max_op, 0, .three },
    .{ "phminposuw", 0x66, "\x0f\x38\x41", 0, .two },
    .{ "gf2p8mulb", 0x66, "\x0f\x38\xcf", 0, .three },
    .{ "minps", 0, min_op, 0, .three },
    .{ "maxps", 0, max_op, 0, .three },
    .{ "rcpps", 0, "\x0f\x53", 0, .two },
    .{ "rsqrtps", 0, "\x0f\x52", 0, .two },
};
/// These require the leading v. Cross-lane permutations require YMM registers.
const vexed = [_]Sse{
    .{ "vpermilps", 0x66, "\x0f\x38\x0c", 0, .three },
    .{ "vpermilpd", 0x66, "\x0f\x38\x0d", 0, .three },
    .{ "vtestps", 0x66, "\x0f\x38\x0e", 0, .two },
    .{ "vtestpd", 0x66, "\x0f\x38\x0f", 0, .two },
    .{ "vpermps", 0x66, "\x0f\x38\x16", 0, .three_ymm },
    .{ "vpermd", 0x66, "\x0f\x38\x36", 0, .three_ymm },
    .{ "vpsrlvd", 0x66, "\x0f\x38\x45", 0, .three },
    .{ "vpsrlvq", 0x66, "\x0f\x38\x45", 0, .three_w },
    .{ "vpsravd", 0x66, "\x0f\x38\x46", 0, .three },
    .{ "vpsllvd", 0x66, "\x0f\x38\x47", 0, .three },
    .{ "vpsllvq", 0x66, "\x0f\x38\x47", 0, .three_w },
    .{ "vpdpbssd", 0xf2, "\x0f\x38\x50", 0, .three },
    .{ "vpdpbssds", 0xf2, "\x0f\x38\x51", 0, .three },
    .{ "vpdpbsud", 0xf3, "\x0f\x38\x50", 0, .three },
    .{ "vpdpbsuds", 0xf3, "\x0f\x38\x51", 0, .three },
    .{ "vpdpbuud", 0, "\x0f\x38\x50", 0, .three },
    .{ "vpdpbuuds", 0, "\x0f\x38\x51", 0, .three },
    .{ "vpdpwsud", 0xf3, "\x0f\x38\xd2", 0, .three },
    .{ "vpdpwsuds", 0xf3, "\x0f\x38\xd3", 0, .three },
    .{ "vpdpwusd", 0x66, "\x0f\x38\xd2", 0, .three },
    .{ "vpdpwusds", 0x66, "\x0f\x38\xd3", 0, .three },
    .{ "vpdpwuud", 0, "\x0f\x38\xd2", 0, .three },
    .{ "vpdpwuuds", 0, "\x0f\x38\xd3", 0, .three },
};
/// Loads by a vector of indices: the opcode, the bytes of an element, those of an index.
const Gather = struct { []const u8, u8, u8, u8 };
const gathers = [_]Gather{
    .{ "vpgatherdd", 0x90, 4, 4 }, .{ "vpgatherdq", 0x90, 8, 4 }, .{ "vpgatherqd", 0x91, 4, 8 },
    .{ "vpgatherqq", 0x91, 8, 8 }, .{ "vgatherdps", 0x92, 4, 4 }, .{ "vgatherdpd", 0x92, 8, 4 },
    .{ "vgatherqps", 0x93, 4, 8 }, .{ "vgatherqpd", 0x93, 8, 8 },
};
/// The same with an immediate byte.
const shuffles = [_]Sse{
    .{ "pshufd", 0x66, "\x0f\x70", 0, .two },
    .{ "pshuflw", 0xf2, "\x0f\x70", 0, .two },
    .{ "pshufhw", 0xf3, "\x0f\x70", 0, .two },
    .{ "shufps", 0, "\x0f\xc6", 0, .three },
    .{ "shufpd", 0x66, "\x0f\xc6", 0, .three },
    .{ "palignr", 0x66, "\x0f\x3a\x0f", 0, .three },
    .{ "aeskeygenassist", 0x66, "\x0f\x3a\xdf", 0, .two },
    .{ "pclmulqdq", 0x66, "\x0f\x3a\x44", 0, .three },
    .{ "cmpps", 0, compare_op, 0, .three },
    .{ "cmppd", 0x66, compare_op, 0, .three },
    .{ "cmpss", 0xf3, compare_op, 4, .three },
    .{ "cmpsd", 0xf2, compare_op, 8, .three },
    .{ "dpps", 0x66, "\x0f\x3a\x40", 0, .three },
    .{ "dppd", 0x66, "\x0f\x3a\x41", 0, .three },
    .{ "insertps", 0x66, "\x0f\x3a\x21", 4, .three },
    .{ "mpsadbw", 0x66, "\x0f\x3a\x42", 0, .three },
    .{ "roundps", 0x66, "\x0f\x3a\x08", 0, .two },
    .{ "roundpd", 0x66, "\x0f\x3a\x09", 0, .two },
    .{ "pcmpestrm", 0x66, "\x0f\x3a\x60", 0, .two },
    .{ "pcmpestri", 0x66, "\x0f\x3a\x61", 0, .two },
    .{ "pcmpistrm", 0x66, "\x0f\x3a\x62", 0, .two },
    .{ "pcmpistri", 0x66, "\x0f\x3a\x63", 0, .two },
    .{ "gf2p8affineqb", 0x66, "\x0f\x3a\xce", 0, .three_w },
    .{ "gf2p8affineinvqb", 0x66, "\x0f\x3a\xcf", 0, .three_w },
    .{ "roundss", 0x66, "\x0f\x3a\x0a", 4, .three },
    .{ "roundsd", 0x66, "\x0f\x3a\x0b", 8, .three },
    .{ "sha1rnds4", 0, "\x0f\x3a\xcc", 0, .three },
    .{ "pblendw", 0x66, "\x0f\x3a\x0e", 0, .three },
};
/// Loads and, with the second opcode, stores.
const Move = struct { []const u8, u8, u8, u8, u8 };
const vector_moves = [_]Move{
    .{ "movups", 0, 0x10, 0x11, 16 },    .{ "movupd", 0x66, 0x10, 0x11, 16 }, .{ "movss", 0xf3, 0x10, 0x11, 4 },
    .{ "movsd", 0xf2, 0x10, 0x11, 8 },   .{ "movaps", 0, 0x28, 0x29, 16 },    .{ "movapd", 0x66, 0x28, 0x29, 16 },
    .{ "movdqa", 0x66, 0x6f, 0x7f, 16 }, .{ "movdqu", 0xf3, 0x6f, 0x7f, 16 }, .{ "movntps", 0, 0, 0x2b, 16 },
    .{ "movntpd", 0x66, 0, 0x2b, 16 },   .{ "movntdq", 0x66, 0, 0xe7, 16 },   .{ "movlps", 0, 0x12, 0x13, 8 },
    .{ "movhps", 0, 0x16, 0x17, 8 },
};

/// Whether memory has the size that the instruction reads, or no size at all.
fn sized(v: Operand, size: u8) Error!void {
    try need(v != .mem or v.mem.size == 0 or v.mem.size == size);
}

fn packedVector(o: *Output, r: Sse, v: []const Operand, vex: bool, comptime kind: enum { plain, shuffle }) Error!bool {
    const immediate = kind == .shuffle;
    _, const prefix, const opcode, const memory, const form = r;
    const count: usize = if (vex and form != .two) 3 else 2;
    if (!vex and form == .implicit_xmm0 and v.len == 3) {
        try need(isReg(v[2], .vector) and v[2].reg.n == 0);
    } else try need(v.len == count + @intFromBool(immediate));
    if (immediate) try need(v[count] == .imm);
    try need(isReg(v[0], .vector));
    const size = v[0].reg.size;
    const long = size == 32;
    try need(!long or (vex and memory == 0));
    if (form == .three_ymm) try need(long);
    const rm = v[count - 1];
    try need(rm == .mem or (isReg(rm, .vector) and rm.reg.size == size));
    try sized(rm, if (memory == 0) size else memory);
    if (count == 3) try need(isReg(v[1], .vector) and v[1].reg.size == size);
    try emit(o, .{
        .prefix = prefix,
        .op = opcode,
        .reg = v[0].reg.n,
        .rm = rm,
        .imm = if (immediate) .{ .value = v[count].imm, .size = 1 } else null,
        .vex = if (vex) .{ .v = if (count == 3) v[1].reg.n else 0, .long = long, .w = form == .three_w } else null,
    });
    return true;
}

fn vector(out: *Output, name: []const u8, operands: []const Operand) Error!bool {
    const vex = name[0] == 'v';
    const bare = if (vex) name[1..] else name;
    for (sse) |row| if (eql(u8, bare, row[0])) return packedVector(out, row, operands, vex, .plain);
    for (shuffles) |row| if (eql(u8, bare, row[0])) return packedVector(out, row, operands, vex, .shuffle);
    for (vexed) |row| if (eql(u8, name, row[0])) return packedVector(out, row, operands, true, .plain);
    for (gathers) |row| {
        if (eql(u8, name, row[0])) {
            try need(operands.len == 3 and
                isReg(operands[0], .vector) and
                operands[1] == .mem and
                isReg(operands[2], .vector) and
                operands[2].reg.size == operands[0].reg.size);
            const m = operands[1].mem;
            const long = operands[0].reg.size == 32 or m.lanes == 32;
            // As many elements as indices, and the wider of the two fills the registers.
            const count = @as(u8, if (long) 32 else 16) / @max(row[2], row[3]);
            try need(m.lanes == @max(count * row[3], 16) and
                operands[0].reg.size == @max(count * row[2], 16) and
                (m.size == 0 or m.size == row[2]));
            // The three registers must differ, or the instruction faults.
            try need(m.index.? != operands[0].reg.n and
                m.index.? != operands[2].reg.n and
                operands[0].reg.n != operands[2].reg.n);
            try emit(out, .{
                .prefix = 0x66,
                .op = &.{ 0x0f, 0x38, row[1] },
                .reg = operands[0].reg.n,
                .rm = operands[1],
                .gather = true,
                .vex = .{ .v = operands[2].reg.n, .long = long, .w = row[2] == 8 },
            });
            return true;
        }
    }
    for ([_]struct { []const u8, u8 }{ .{ "cvtpd2dq", 0xf2 }, .{ "cvttpd2dq", 0x66 } }) |row| {
        if (eql(u8, bare, row[0])) {
            try need(operands.len == 2 and
                isReg(operands[0], .vector) and
                operands[0].reg.size == 16 and
                (operands[1] == .mem or isReg(operands[1], .vector)));
            const size = sizeOf(operands[1]);
            // With VEX the size of the memory decides.
            try need(size == 16 or (size == 32 and vex) or (size == 0 and !vex));
            try emit(out, .{
                .prefix = row[1],
                .op = "\x0f\xe6",
                .reg = operands[0].reg.n,
                .rm = operands[1],
                .vex = if (vex) .{ .long = size == 32 } else null,
            });
            return true;
        }
    }
    if (eql(u8, bare, "lddqu")) {
        try need(operands.len == 2 and
            isReg(operands[0], .vector) and
            operands[1] == .mem and
            (vex or operands[0].reg.size == 16));
        try sized(operands[1], operands[0].reg.size);
        try emit(out, .{
            .prefix = 0xf2,
            .op = "\x0f\xf0",
            .reg = operands[0].reg.n,
            .rm = operands[1],
            .vex = if (vex) .{ .long = operands[0].reg.size == 32 } else null,
        });
        return true;
    }
    if (eql(u8, bare, "maskmovdqu")) {
        try need(operands.len == 2 and
            isReg(operands[0], .vector) and
            isReg(operands[1], .vector) and
            operands[0].reg.size == 16 and
            operands[1].reg.size == 16);
        try emit(out, .{
            .prefix = 0x66,
            .op = "\x0f\xf7",
            .reg = operands[0].reg.n,
            .rm = operands[1],
            .vex = if (vex) .{} else null,
        });
        return true;
    }
    if (eql(u8, name, "vcvtps2ph")) {
        try need(operands.len == 3 and
            (operands[0] == .mem or (isReg(operands[0], .vector) and operands[0].reg.size == 16)) and
            isReg(operands[1], .vector) and
            operands[2] == .imm);
        try sized(operands[0], operands[1].reg.size / 2);
        try emit(out, .{
            .prefix = 0x66,
            .op = "\x0f\x3a\x1d",
            .reg = operands[1].reg.n,
            .rm = operands[0],
            .imm = .{ .value = operands[2].imm, .size = 1 },
            .vex = .{ .long = operands[1].reg.size == 32 },
        });
        return true;
    }
    // SSE4a: a field by two numbers, its length and where it starts, or by a register that holds both.
    const extract = eql(u8, name, "extrq");
    if (extract or eql(u8, name, "insertq")) {
        const registers: usize = if (extract and operands.len == 3) 1 else 2;
        try need(operands.len == 2 or operands.len == registers + 2);
        for (operands[0..registers]) |x| try need(isReg(x, .vector) and x.reg.size == 16);
        const prefix: u8 = if (extract) 0x66 else 0xf2;
        if (operands.len == 2) {
            try emit(out, .{ .prefix = prefix, .op = "\x0f\x79", .reg = operands[0].reg.n, .rm = operands[1] });
        } else {
            for (operands[registers..]) |x| {
                try need(x == .imm);
                try fits(x.imm, 1);
            }
            const both = (operands[registers].imm & 0xff) | (operands[registers + 1].imm & 0xff) << 8;
            try emit(out, .{
                .prefix = prefix,
                .op = "\x0f\x78",
                .reg = if (extract) 0 else operands[0].reg.n,
                .rm = operands[registers - 1],
                .imm = .{ .value = both, .size = 2 },
            });
        }
        return true;
    }
    for ([_]struct { []const u8, u8, u8 }{ .{ "movntss", 0xf3, 4 }, .{ "movntsd", 0xf2, 8 } }) |row| {
        if (eql(u8, name, row[0])) {
            try need(operands.len == 2 and
                operands[0] == .mem and
                isReg(operands[1], .vector) and
                operands[1].reg.size == 16);
            try sized(operands[0], row[2]);
            try emit(out, .{ .prefix = row[1], .op = "\x0f\x2b", .reg = operands[1].reg.n, .rm = operands[0] });
            return true;
        }
    }
    for (vector_moves) |row| {
        if (eql(u8, bare, row[0])) {
            try need(operands.len == 2);
            const store = operands[0] == .mem;
            const reg = operands[@intFromBool(store)];
            const rm = operands[@intFromBool(!store)];
            try need(isReg(reg, .vector) and (rm == .mem or isReg(rm, .vector)));
            const long = reg.reg.size == 32;
            try need((!long or (vex and row[4] == 16)) and (rm != .reg or rm.reg.size == reg.reg.size));
            // Between registers, one element joins a third register in VEX, and the halves have no form.
            if (rm == .reg) try need(row[2] != 0 and row[0][3] != 'l' and row[0][3] != 'h' and !(vex and row[4] < 16));
            if (vex and row[4] == 8 and row[1] == 0) try need(store);
            const op = if (store) row[3] else row[2];
            try need(op != 0);
            try sized(rm, if (long) 32 else row[4]);
            try emit(out, .{
                .prefix = row[1],
                .op = &.{ 0x0f, op },
                .reg = reg.reg.n,
                .rm = rm,
                .vex = if (vex) .{ .long = long } else null,
            });
            return true;
        }
    }
    if (eql(u8, name, "movntdqa")) {
        try need(operands.len == 2 and isReg(operands[0], .vector) and operands[1] == .mem);
        try emit(out, .{ .prefix = 0x66, .op = "\x0f\x38\x2a", .reg = operands[0].reg.n, .rm = operands[1] });
        return true;
    }
    if (eql(u8, name, "movnti")) {
        try need(operands.len == 2 and operands[0] == .mem and isGp(operands[1]) and operands[1].reg.size >= 4);
        try sized(operands[0], operands[1].reg.size);
        try emit(out, .{ .op = "\x0f\xc3", .size = operands[1].reg.size, .reg = operands[1].reg.n, .rm = operands[0] });
        return true;
    }
    if (eql(u8, name, "movd") or eql(u8, name, "movq")) {
        try need(operands.len == 2);
        const size: u8 = if (name[3] == 'd') 4 else 8;
        const to = isReg(operands[0], .vector);
        const reg = operands[@intFromBool(!to)];
        const rm = operands[@intFromBool(to)];
        try need(isReg(reg, .vector) and reg.reg.size == 16);
        try sized(rm, size);
        if (size == 8 and (rm == .mem or isReg(rm, .vector))) {
            const load = to;
            try emit(out, .{
                .prefix = if (load) 0xf3 else 0x66,
                .op = if (load) "\x0f\x7e" else "\x0f\xd6",
                .reg = reg.reg.n,
                .rm = rm,
            });
            return true;
        }
        try need(rm == .mem or (isGp(rm) and (rm.reg.size == size or (rm.reg.size == 8 and size == 4))));
        try emit(out, .{
            .prefix = 0x66,
            .op = if (to) "\x0f\x6e" else "\x0f\x7e",
            .size = if (rm == .reg) rm.reg.size else size,
            .reg = reg.reg.n,
            .rm = rm,
        });
        return true;
    }
    const Convert = struct { []const u8, u8, u8, bool, u8 };
    // Whether the result is an integer, and the size of the float.
    for ([_]Convert{
        .{ "cvtsi2ss", 0xf3, 0x2a, false, 4 }, .{ "cvtsi2sd", 0xf2, 0x2a, false, 8 },
        .{ "cvttss2si", 0xf3, 0x2c, true, 4 }, .{ "cvttsd2si", 0xf2, 0x2c, true, 8 },
        .{ "cvtss2si", 0xf3, 0x2d, true, 4 },  .{ "cvtsd2si", 0xf2, 0x2d, true, 8 },
    }) |row| {
        if (eql(u8, name, row[0])) {
            try need(operands.len == 2);
            if (row[3]) {
                try need(isGp(operands[0]) and
                    operands[0].reg.size >= 4 and
                    (operands[1] == .mem or isReg(operands[1], .vector)));
                try sized(operands[1], row[4]);
                try emit(out, .{
                    .prefix = row[1],
                    .op = &.{ 0x0f, row[2] },
                    .size = operands[0].reg.size,
                    .reg = operands[0].reg.n,
                    .rm = operands[1],
                });
            } else {
                const size = sizeOf(operands[1]);
                try need(isReg(operands[0], .vector) and
                    (operands[1] == .mem or isGp(operands[1])) and
                    (size == 4 or size == 8));
                try emit(out, .{
                    .prefix = row[1],
                    .op = &.{ 0x0f, row[2] },
                    .size = size,
                    .reg = operands[0].reg.n,
                    .rm = operands[1],
                });
            }
            return true;
        }
    }
    // Immediate opcode and ModRM digit, then the optional vector-count opcode.
    const Shift = struct { []const u8, u8, u4, ?u8 };
    for ([_]Shift{
        .{ "psllw", 0x71, 6, 0xf1 },  .{ "pslld", 0x72, 6, 0xf2 }, .{ "psllq", 0x73, 6, 0xf3 },
        .{ "psrlw", 0x71, 2, 0xd1 },  .{ "psrld", 0x72, 2, 0xd2 }, .{ "psrlq", 0x73, 2, 0xd3 },
        .{ "psraw", 0x71, 4, 0xe1 },  .{ "psrad", 0x72, 4, 0xe2 }, .{ "pslldq", 0x73, 7, null },
        .{ "psrldq", 0x73, 3, null },
    }) |shift| {
        if (eql(u8, bare, shift[0])) {
            _, const immediate, const digit, const variable = shift;
            // With VEX the result is a register of its own.
            try need(operands.len == @as(usize, if (vex) 3 else 2) and
                isReg(operands[0], .vector) and
                (vex or operands[0].reg.size == 16));
            const long = operands[0].reg.size == 32;
            const from = operands[operands.len - 2];
            const by = operands[operands.len - 1];
            try need(isReg(from, .vector) and from.reg.size == operands[0].reg.size);
            if (by == .imm) {
                try emit(out, .{
                    .prefix = 0x66,
                    .op = &.{ 0x0f, immediate },
                    .reg = digit,
                    .rm = from,
                    .imm = .{ .value = by.imm, .size = 1 },
                    .vex = if (vex) .{ .v = operands[0].reg.n, .long = long } else null,
                });
            } else {
                // The count has 16 bytes whatever the result has.
                const opcode = variable orelse return error.InvalidOperands;
                try need(by == .mem or (isReg(by, .vector) and by.reg.size == 16));
                try sized(by, 16);

                try emit(out, .{
                    .prefix = 0x66,
                    .op = &.{ 0x0f, opcode },
                    .reg = operands[0].reg.n,
                    .rm = by,
                    .vex = if (vex) .{ .v = from.reg.n, .long = long } else null,
                });
            }
            return true;
        }
    }
    for ([_][]const u8{ "pmovmskb", "movmskps", "movmskpd" }, 0..) |x, i| {
        if (eql(u8, bare, x)) {
            try need(operands.len == 2 and
                isGp(operands[0]) and
                operands[0].reg.size >= 4 and
                isReg(operands[1], .vector) and
                (vex or operands[1].reg.size == 16));
            try emit(out, .{
                .prefix = if (i == 1) 0 else 0x66,
                .op = if (i == 0) "\x0f\xd7" else "\x0f\x50",
                .reg = operands[0].reg.n,
                .rm = operands[1],
                .vex = if (vex) .{ .long = operands[1].reg.size == 32 } else null,
            });
            return true;
        }
    }
    // `vfmadd213sd`: the order chooses 0x90, 0xa0 or 0xb0.
    const Fused = struct { []const u8, u8 };
    if (vex) {
        for ([_]Fused{ .{ "fmadd", 8 }, .{ "fmsub", 10 }, .{ "fnmadd", 12 }, .{ "fnmsub", 14 } }) |row| {
            if (std.mem.startsWith(u8, bare, row[0])) {
                const tail = bare[row[0].len..];
                if (tail.len != 5 and tail.len != 2) return false;
                const kind = tail[tail.len - 2 ..];
                const double = kind[1] == 'd';
                const scalar = kind[0] == 's';
                if ((!double and kind[1] != 's') or (!scalar and kind[0] != 'p')) return false;
                try need(operands.len == @as(usize, if (tail.len == 5) 3 else 4) and
                    isReg(operands[0], .vector) and
                    isReg(operands[1], .vector) and
                    operands[1].reg.size == operands[0].reg.size);
                const long = operands[0].reg.size == 32;
                try need(!long or !scalar);
                const size: u8 = if (!scalar) operands[0].reg.size else if (double) 8 else 4;
                for (operands[2..]) |x| {
                    try need(x == .mem or (isReg(x, .vector) and x.reg.size == operands[0].reg.size));
                    try sized(x, size);
                }
                if (tail.len == 5) {
                    const order: u8 = if (eql(u8, tail[0..3], "132"))
                        0x90
                    else if (eql(u8, tail[0..3], "213"))
                        0xa0
                    else if (eql(u8, tail[0..3], "231"))
                        0xb0
                    else
                        return false;
                    try emit(out, .{
                        .prefix = 0x66,
                        .op = &.{ 0x0f, 0x38, order + row[1] + @intFromBool(scalar) },
                        .reg = operands[0].reg.n,
                        .rm = operands[2],
                        .vex = .{ .v = operands[1].reg.n, .long = long, .w = double },
                    });
                } else {
                    // Four operands: one of the last two is in the immediate, and W says which.
                    const swap = operands[2] == .mem;
                    try need(!swap or operands[3] == .reg);
                    const op: u8 = ([_]u8{
                        0x68,
                        0x6c,
                        0x78,
                        0x7c,
                    })[(row[1] - 8) / 2] + @as(u8, if (scalar) 2 else 0) + @intFromBool(double);
                    const in = operands[if (swap) 3 else 2].reg.n;
                    try emit(out, .{
                        .prefix = 0x66,
                        .op = &.{ 0x0f, 0x3a, op },
                        .reg = operands[0].reg.n,
                        .rm = operands[if (swap) 2 else 3],
                        .imm = .{ .value = @as(i128, in) << 4, .size = 1 },
                        .vex = .{ .v = operands[1].reg.n, .long = long, .w = !swap },
                    });
                }
                return true;
            }
        }
    }
    return false;
}

// Each line is what LLVM makes of a text: `dev asm-cases` writes the file.
test "codegen.x86_64.asm encodes as LLVM does" {
    try asmr.agree(Target, Target.comments, @embedFile("asm_cases.txt"));
}

test "codegen.x86_64.att encodes as LLVM does" {
    const Att = struct {
        t: Target = .{ .att = true },
        pub const word = Target.word;
        pub const align_is_power = Target.align_is_power;
        pub const nop = Target.nop;
        pub const last = Target.last;
        pub const cfa_reg = Target.cfa_reg;
        pub const cfa_offset = Target.cfa_offset;
        pub const dwarfRegister = Target.dwarfRegister;

        pub fn directive(x: *@This(), o: *Output, name: []const u8, args: []const u8) Error!void {
            return x.t.directive(o, name, args);
        }

        pub fn instruction(x: *@This(), o: *Output, name: []const u8, text: []const u8) Error!void {
            return x.t.instruction(o, name, text);
        }
    };
    try asmr.agree(Att, Target.comments, @embedFile("att_cases.txt"));
}

test "codegen.x86_64.att branches, symbols and refusals" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // The same text in both syntaxes.
    for ([_][2][]const u8{
        .{
            "2: jne 3f # no\ncallq \x014\ncall \x014@PLT\nmovl $7, 2b(%rip)\nloop 2b\n3: leaq \x015(%rip), %rcx",
            "2: jne 3f\ncall \x014\ncall \x014\nmov dword ptr [rip + 2b], 7\nloop 2b\n3: lea rcx, [rip + \x015]",
        },
        .{
            "jmp *%r11\ncall *8(%rax,%rcx,2)\njmpq *(%rdx)\njmp Out\nOut:",
            "jmp r11\ncall [rax + rcx*2 + 8]\njmp [rdx]\njmp Out\nOut:",
        },
        .{ ".intel_syntax noprefix\nmov rax, 5\n.att_syntax\nmov $5, %rax", "mov rax, 5\nmov rax, 5" },
    }) |both| {
        var os: [2]Output = undefined;
        for (&os, both, 0..) |*o, text, i| {
            o.* = .{ .a = a };
            var target: Target = .{ .att = i == 0 };
            try asmr.assemble(o, text, Target.comments, &target);
            try o.finish();
        }
        try t.expectEqualSlices(u8, os[1].bytes.items, os[0].bytes.items);
        try t.expectEqualSlices(asmr.Ref, os[1].refs.items, os[0].refs.items);
    }
    for ([_]struct { []const u8, Error }{
        .{ "frobnicate %rax", error.UnknownInstruction },
        .{ "movl %eax, %rbx", error.InvalidOperands },
        .{ "movl %rax, %rbx", error.InvalidOperands },
        .{ "mov $5, (%rax)", error.InvalidOperands },
        .{ "mov rax, rbx", error.InvalidOperands },
        .{ "mov %rax, [rbx]", error.InvalidOperands },
        .{ "addq $0x80000000, %rax", error.ImmediateRange },
        .{ "mov (%rbx,%rsp,2), %rax", error.InvalidOperands },
        .{ "mov Out, %rax", error.InvalidOperands },
        .{ "mov $Out, %rax", error.InvalidExpression },
        .{ "mov rax(%rip), %rax", error.InvalidOperands },
        .{ "jmp %rax", error.InvalidOperands },
        .{ "movzbl %ax, %eax", error.InvalidOperands },
        .{ "movabsq 8, %rax", error.InvalidOperands },
        .{ "stosd", error.UnknownInstruction },
        .{ "cdq", error.UnknownInstruction },
        .{ ".att_syntax noprefix", error.UnknownInstruction },
        .{ "movl %eax", error.InvalidOperands },
    }) |bad| {
        var o: Output = .{ .a = a };
        var target: Target = .{ .att = true };
        errdefer std.debug.print("{s}\n", .{bad[0]});
        try t.expectError(bad[1], asmr.assemble(&o, bad[0], Target.comments, &target));
    }
}

test "codegen.x86_64.asm branches, symbols and refusals" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var target: Target = .{};
    var o: Output = .{ .a = arena.allocator() };
    try asmr.assemble(
        &o,
        "2: jne 3f # no\ncall \x014\nlea rax, [rip + Out]\nmov dword ptr [rip + 2b], 7\nloop 2b\n3: lea rcx, [rip + \x015]\nOut:",
        Target.comments,
        &target,
    );
    try o.finish();
    const bytes = "\x0f\x85\x18\x00\x00\x00" ++
        "\xe8\x00\x00\x00\x00" ++
        "\x48\x8d\x05\x13\x00\x00\x00" ++
        "\xc7\x05\xe4\xff\xff\xff\x07\x00\x00\x00" ++
        "\xe2\xe2" ++
        "\x48\x8d\x0d\x00\x00\x00\x00";
    try t.expectEqualSlices(u8, bytes, o.bytes.items);
    try t.expectEqual(asmr.Ref{ .at = 7, .symbol = 4, .kind = .call }, o.refs.items[0]);
    try t.expectEqual(asmr.Ref{ .at = 33, .symbol = 5, .kind = .{ .address = 0 } }, o.refs.items[1]);
    inline for (.{
        .{ "mov [rax], cr3", error.InvalidOperands },
        .{ "mov [rbx], dr6", error.InvalidOperands },
        .{ "frobnicate rax", error.UnknownInstruction },
        .{ "add rax, ebx", error.InvalidOperands },
        .{ "mov [rax], 5", error.InvalidOperands },
        .{ "add rax, 0x80000000", error.ImmediateRange },
        .{ "mov ah, sil", error.InvalidOperands },
        .{ "mov rax, [rbx + rsp*2]", error.InvalidOperands },
        .{ "vaddpd zmm0 {k8}, zmm1, zmm2", error.InvalidOperands },
        .{ ".section .init", error.UnknownInstruction },
        .{ "mov rax, [\x013]", error.InvalidOperands },
    }) |bad| {
        o = .{ .a = arena.allocator() };
        try t.expectError(bad[1], asmr.assemble(&o, bad[0], Target.comments, &target));
        try t.expectEqualStrings(bad[0], o.fault);
    }
}
