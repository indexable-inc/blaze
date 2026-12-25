//! Reads one x86-64 instruction in AT&T syntax: the operands in the other order, `%` before a register, `$` before
//! a number, `disp(base,index,scale)`, and the size as the last letter of the name. The result is what the same
//! instruction is in Intel syntax, which `asm.zig` encodes. What is not certain to mean the same is refused.
const std = @import("std");
const asmr = @import("../assembler.zig");
const x86 = @import("asm.zig");
const evex = @import("evex.zig");
const Error = asmr.Error;
const Operand = x86.Operand;
const eql = std.mem.eql;
const mem = std.mem;

const blanks = " \t";

fn need(ok: bool) Error!void {
    if (!ok) return error.InvalidOperands;
}

/// Names without operands that only this syntax has.
const alone = [_][2][]const u8{
    .{ "cltq", "cdqe" },   .{ "cwtl", "cwde" },    .{ "cwtd", "cwd" },    .{ "cltd", "cdq" },
    .{ "cqto", "cqo" },    .{ "cbtw", "cbw" },     .{ "movsl", "movsd" }, .{ "stosl", "stosd" },
    .{ "lodsl", "lodsd" }, .{ "scasl", "scasd" },  .{ "cmpsl", "cmpsd" }, .{ "insl", "insd" },
    .{ "outsl", "outsd" }, .{ "leaveq", "leave" }, .{ "iretl", "iretd" }, .{ "sysretl", "sysret" },
    .{ "lret", "retf" },   .{ "lretl", "retf" },   .{ "lretq", "retfq" },
};

/// The instructions whose name may end in the size of their general operands.
const sizable = [_][]const u8{
    "mov",     "movabs", "add",    "or",     "adc",      "sbb",      "and",      "sub",      "xor",
    "cmp",     "test",   "xchg",   "inc",    "dec",      "not",      "neg",      "mul",      "imul",
    "div",     "idiv",   "push",   "pop",    "rol",      "ror",      "rcl",      "rcr",      "shl",
    "shr",     "sal",    "sar",    "shld",   "shrd",     "bt",       "bts",      "btr",      "btc",
    "cmpxchg", "xadd",   "bsf",    "bsr",    "crc32",    "popcnt",   "tzcnt",    "lzcnt",    "lea",
    "bswap",   "andn",   "mulx",   "pdep",   "pext",     "bzhi",     "bextr",    "shlx",     "shrx",
    "sarx",    "adcx",   "adox",   "movnti", "ret",      "in",       "out",      "nop",      "ltr",
    "lldt",    "rdrand", "rdseed", "rdpid",  "rdfsbase", "rdgsbase", "wrfsbase", "wrgsbase", "sldt",
    "str",     "verr",   "verw",   "smsw",   "lmsw",     "vmread",   "vmwrite",
};

fn sizeOf(letter: u8) ?u8 {
    return switch (letter) {
        'b' => 1,
        'w' => 2,
        'l' => 4,
        'q' => 8,
        else => null,
    };
}

pub fn instruction(o: *asmr.Output, name: []const u8, text: []const u8, prefixed: evex.Extra) Error!void {
    if (text.len == 0) {
        // Intel's names of these are no names here, or name something else.
        for (alone) |r| if (eql(u8, name, r[1]) and !eql(u8, name, "leave")) return error.UnknownInstruction;
        const known = for (alone) |r| {
            if (eql(u8, name, r[0])) break r[1];
        } else name;
        return o.bytes.appendSlice(o.a, x86.fixedBytes(known) orelse return error.UnknownInstruction);
    }
    // A macro may put a space after the mark. A mask is `{%k1}` here.
    var close: std.ArrayList(u8) = .empty;
    for (text) |c| {
        if (!((c == ' ' or c == '\t') and close.items.len != 0 and close.items[close.items.len - 1] == '%')) {
            try close.append(o.a, c);
        }
    }
    const names_text = try mem.replaceOwned(u8, o.a, close.items, "{%", "{");
    const low = try std.ascii.allocLowerString(o.a, names_text);
    var buffers: [2][6][]const u8 = undefined;
    const lows = try asmr.split(low, &buffers[0]);
    const names = try asmr.split(names_text, &buffers[1]);
    if (try flow(o, name, lows, names)) return;

    var list: [6]Operand = undefined;
    var count: usize = 0;
    var extra = prefixed;
    var i = lows.len;
    while (i > 0) {
        i -= 1;
        if (evex.Extra.rounding(lows[i])) |q| {
            try need(extra.quiet == null and count != 0);
            extra.quiet = q;
            continue;
        }
        const s = if (count == 0) try extra.strip(lows[i]) else lows[i];
        list[count] = try operand(s, names[i][0..s.len]);
        count += 1;
    }
    const v = list[0..count];
    try need(count != 0);

    // `movzbl`: the sizes of both.
    if (name.len == 6 and v.len == 2 and (mem.startsWith(u8, name, "movz") or mem.startsWith(u8, name, "movs"))) {
        if (sizeOf(name[4])) |from| {
            if (sizeOf(name[5])) |to| {
                try need(from < to and (from < 4 or name[3] == 's') and v[0] == .reg and v[0].reg.size == to);
                if (v[1] == .mem) v[1].mem.size = from else try need(v[1] == .reg and v[1].reg.size == from);
                return x86.encode(o, if (from == 4) "movsxd" else if (name[3] == 'z') "movzx" else "movsx", v, extra);
            }
        }
    }
    for ([_]struct { []const u8, []const u8, u8 }{
        .{ "flds", "fld", 4 },   .{ "fldl", "fld", 8 },    .{ "fldt", "fld", 10 }, .{ "fstps", "fstp", 4 },
        .{ "fstpl", "fstp", 8 }, .{ "fstpt", "fstp", 10 },
    }) |r| {
        if (eql(u8, name, r[0])) {
            try need(v.len == 1 and v[0] == .mem);
            v[0].mem.size = r[2];
            return x86.encode(o, r[1], v, extra);
        }
    }
    // Eight bytes, where LLVM reads Intel's text as two.
    if (v.len == 1 and v[0] == .reg and v[0].reg.class == .segment) {
        for ([_]struct { []const u8, u8 }{
            .{ "push", 0xa0 },
            .{ "pushq", 0xa0 },
            .{ "pop", 0xa1 },
            .{ "popq", 0xa1 },
        }) |r| {
            if (eql(u8, name, r[0])) {
                try need(v[0].reg.n >= 4);
                return o.bytes.appendSlice(o.a, &.{ 0x0f, r[1] + (v[0].reg.n - 4) * @as(u8, 8) });
            }
        }
    }
    if (eql(u8, name, "lret") or eql(u8, name, "lretl")) return x86.encode(o, "retf", v, extra);
    var vector = false;
    for (v) |x| vector = vector or (x == .reg and x.reg.class == .vector);
    // `movq` between vector registers is a name of its own.
    if (!vector) {
        if (suffixed(name)) |bare| {
            try size(bare, v, sizeOf(name[name.len - 1]).?);
            return x86.encode(o, bare, v, extra);
        }
    }
    if (x86.encode(o, name, v, extra)) return else |err| if (err != error.UnknownInstruction) return err;
    // `cvtsi2sdq` and `vcvtpd2psx`: what the source is, which the other operands do not say.
    const last = &v[v.len - 1];
    const bytes: u8 = switch (name[name.len - 1]) {
        'l' => 4,
        'q' => 8,
        'x' => 16,
        'y' => 32,
        'z' => 64,
        else => return error.UnknownInstruction,
    };
    switch (last.*) {
        .mem => |*m| m.size = if (m.times == 0) bytes else 0,
        .reg => |r| try need(r.size == bytes),
        else => return error.UnknownInstruction,
    }
    return x86.encode(o, name[0 .. name.len - 1], v, extra);
}

/// The name without the size at its end. A name that is one without it stays: `shl`, `cmovl`, `sbb`.
fn suffixed(name: []const u8) ?[]const u8 {
    if (name.len < 3 or sizeOf(name[name.len - 1]) == null) return null;
    const bare = name[0 .. name.len - 1];
    for (sizable) |s| if (eql(u8, s, name)) return null;
    for (sizable) |s| if (eql(u8, s, bare)) return bare;
    for ([_][]const u8{ "cmov", "set" }) |lead| {
        if (mem.startsWith(u8, bare, lead)) {
            if (x86.cond(name[lead.len..]) == null and x86.cond(bare[lead.len..]) != null) return bare;
        }
    }
    return null;
}

/// Gives the size to the memory, and compares it with the register that has it.
fn size(name: []const u8, v: []Operand, bytes: u8) Error!void {
    for (v) |*x| {
        if (x.* == .mem) {
            x.mem.size = if (eql(u8, name, "lea")) 0 else bytes;
        }
    }
    if (v[0] == .imm) return need(bytes == 8 or eql(u8, name, "out"));
    const source = eql(u8, name, "crc32") or eql(u8, name, "out") or v[0] != .reg or v[0].reg.class != .gp;
    // The count of a shift is a byte whatever it shifts.
    if (source and v.len == 2) {
        for ([_][]const u8{ "rol", "ror", "rcl", "rcr", "shl", "shr", "sal", "sar" }) |s| if (eql(u8, s, name)) return;
    }
    const n: usize = @intFromBool(source);
    if (n < v.len and v[n] == .reg and v[n].reg.class == .gp) try need(v[n].reg.size == bytes);
}

/// The instructions that go somewhere. Only there does a name stand for itself, and `*` says that the operand holds the
/// place.
fn flow(o: *asmr.Output, name: []const u8, lows: []const []const u8, names: []const []const u8) Error!bool {
    const either = for ([_]struct { []const u8, []const u8 }{
        .{ "call", "call" },
        .{ "callq", "call" },
        .{ "jmp", "jmp" },
        .{ "jmpq", "jmp" },
    }) |r| {
        if (eql(u8, name, r[0])) break r[1];
    } else null;
    const near = either == null and
        ((name[0] == 'j' and (x86.cond(name[1..]) != null or eql(u8, name, "jrcxz"))) or
            mem.startsWith(u8, name, "loop"));
    if (either == null and !near) return false;
    try need(lows.len == 1);
    var to: Operand = undefined;
    if (lows[0][0] == '*') {
        try need(!near);
        const low = mem.trimStart(u8, lows[0][1..], blanks);
        to = try operand(low, names[0][names[0].len - low.len ..]);
        try need(to == .mem or to == .reg);
    } else {
        const s = names[0];
        // Every call goes where the symbol is, through a table or not.
        const n = if (mem.endsWith(u8, lows[0], "@plt")) s[0 .. s.len - 4] else s;
        try need(asmr.isLabel(n) or asmr.marked(n, asmr.symbol_mark) != null);
        to = .{ .name = n };
    }
    try x86.encode(o, either orelse name, &.{to}, .{});
    return true;
}

fn operand(low: []const u8, text: []const u8) Error!Operand {
    try need(low.len != 0);
    if (low[0] == '$') return .{ .imm = try asmr.evaluate(low[1..]) };
    var m: x86.Memory = .{};
    var s = low;
    var t = text;
    if (s[0] == '%') {
        const colon = mem.findScalar(u8, s, ':') orelse
            return .{ .reg = x86.register(s[1..]) orelse return error.InvalidOperands };
        const r = x86.register(mem.trimEnd(u8, s[1..colon], blanks)) orelse return error.InvalidOperands;
        try need(r.class == .segment);
        m.segment = x86.segments[r.n];
        s = mem.trimStart(u8, s[colon + 1 ..], blanks);
        t = t[t.len - s.len ..];
    }
    if (s.len != 0 and s[s.len - 1] == '}') {
        const open = mem.findLast(u8, s, "{1to") orelse return error.InvalidOperands;
        m.times = std.fmt.parseInt(u8, s[open + 4 .. s.len - 1], 10) catch return error.InvalidOperands;
        try need(m.times != 0);
        s = mem.trimEnd(u8, s[0..open], blanks);
        t = t[0..s.len];
    }
    if (s.len != 0 and s[s.len - 1] == ')') {
        if (mem.findScalarLast(u8, s, '(')) |open| {
            const inner = mem.trim(u8, s[open + 1 .. s.len - 1], blanks);
            // `8(%rax)`, where `(8 + 8)` is a number.
            if (inner.len != 0 and (inner[0] == '%' or inner[0] == ',')) {
                try address(&m, inner);
                s = mem.trimEnd(u8, s[0..open], blanks);
                t = t[0..s.len];
                if (s.len == 0) return .{ .mem = m };
            }
        }
    }
    try need(s.len != 0 and mem.findAny(u8, s, "%$[]") == null);
    var d: x86.Memory = .{};
    try x86.terms(&d, s, t);
    // A symbol may have the name of a register here, and is refused.
    try need(d.base == null and d.index == null and !d.rip);
    try need((d.symbol == null and d.label == null) or m.rip);
    m.disp = d.disp;
    m.symbol = d.symbol;
    m.label = d.label;
    return .{ .mem = m };
}

/// What stands in the parentheses.
fn address(m: *x86.Memory, inner: []const u8) Error!void {
    var buffer: [4][]const u8 = undefined;
    const parts = try asmr.split(inner, &buffer);
    try need(parts.len <= 3);
    if (eql(u8, parts[0], "%rip") or eql(u8, parts[0], "%eip")) {
        m.rip = true;
        m.width = if (parts[0][1] == 'e') 4 else 8;
        return need(parts.len == 1);
    }
    if (parts[0].len != 0) {
        const r = x86.register(parts[0][1..]) orelse return error.InvalidOperands;
        try need(parts[0][0] == '%');
        try m.add(r);
        m.base = r.n;
    }
    if (parts.len == 1) return;
    try need(parts[1].len > 1 and parts[1][0] == '%');
    const r = x86.register(parts[1][1..]) orelse return error.InvalidOperands;
    // The stack pointer is no index.
    try need(r.class == .vector or r.n != 4);
    if (r.class == .vector) m.lanes = r.size else try m.add(r);
    m.upper = r.upper;
    m.index = r.n;
    if (parts.len == 3) m.scale = switch (try asmr.evaluate(parts[2])) {
        1 => 0,
        2 => 1,
        4 => 2,
        8 => 3,
        else => return error.InvalidOperands,
    };
}
