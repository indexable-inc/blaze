//! `$(( ))` of the shell: C's whole numbers of 64 bits.
const std = @import("std");
const S = @import("tool.zig").S;
const Shell = @import("sh.zig").Shell;
const Stop = @import("sh.zig").Stop;
const ascii = std.ascii;
const fmt = std.fmt;
const mem = std.mem;

pub fn value(sh: *Shell, text: S) Stop!i64 {
    var m: Math = .{ .sh = sh, .text = text };
    m.blank();
    if (m.i == text.len) return 0;
    const v = try m.choice();
    if (m.i != text.len) return m.bad();
    return v;
}

const Math = struct {
    sh: *Shell,
    text: S,
    i: usize = 0,
    /// Above 0 in the half that `&&`, `||` or `?` leaves out: nothing is set and nothing divides.
    dead: usize = 0,

    const levels = [_][]const S{
        &.{"||"},       &.{"&&"},            &.{"|"},                    &.{"^"},
        &.{"&"},        &.{ "==", "!=" },    &.{ "<=", ">=", "<", ">" }, &.{ "<<", ">>" },
        &.{ "+", "-" }, &.{ "*", "/", "%" },
    };

    fn bad(m: *Math) Stop {
        m.sh.why = fmt.allocPrint(std.heap.c_allocator, "the arithmetic `{s}`", .{m.text}) catch
            return error.OutOfMemory;
        return error.Unsupported;
    }

    fn blank(m: *Math) void {
        while (m.i < m.text.len and ascii.isWhitespace(m.text[m.i])) m.i += 1;
    }

    fn take(m: *Math, op: S) bool {
        if (!mem.startsWith(u8, m.text[m.i..], op)) return false;
        const after: u8 = if (m.i + op.len < m.text.len) m.text[m.i + op.len] else 0;
        // The longer operators have their own level.
        if (op.len == 1 and mem.findScalar(u8, "|&<>", op[0]) != null and after == op[0]) return false;
        if (after == '=' and op[0] != '=' and op[0] != '!' and op[op.len - 1] != '=') return false;
        m.i += op.len;
        m.blank();
        return true;
    }

    fn choice(m: *Math) Stop!i64 {
        const start = m.i;
        const name = m.word();
        if (name.len != 0) {
            m.blank();
            for ([_]S{ "=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "^=", "|=" }) |op| {
                if (!mem.startsWith(u8, m.text[m.i..], op) or mem.startsWith(u8, m.text[m.i..], "==")) continue;
                m.i += op.len;
                m.blank();
                const r = try m.choice();
                const v = if (op.len == 1) r else try m.apply(op[0 .. op.len - 1], try m.named(name), r);
                if (m.dead == 0) try m.sh.set(name, try fmt.allocPrint(m.sh.a, "{d}", .{v}));
                return v;
            }
            for ([_]S{ "++", "--" }) |op| {
                if (mem.startsWith(u8, m.text[m.i..], op)) {
                    // `a++`, and not `a + +b`, when nothing that could be added follows.
                    var after = m.i + 2;
                    while (after < m.text.len and ascii.isWhitespace(m.text[after])) after += 1;
                    if (after < m.text.len and mem.findScalar(u8, ")?:,", m.text[after]) == null) return m.bad();
                    m.i = after;
                    const old = try m.named(name);
                    if (m.dead == 0) {
                        try m.sh.set(
                            name,
                            try fmt.allocPrint(m.sh.a, "{d}", .{if (op[0] == '+') old +% 1 else old -% 1}),
                        );
                    }
                    return old;
                }
            }
            m.i = start;
        }
        const cond = try m.level(0);
        if (!m.take("?")) return cond;
        if (cond == 0) m.dead += 1;
        const x = try m.choice();
        if (cond == 0) m.dead -= 1;
        if (!m.take(":")) return m.bad();
        if (cond != 0) m.dead += 1;
        const y = try m.choice();
        if (cond != 0) m.dead -= 1;
        return if (cond != 0) x else y;
    }

    fn level(m: *Math, n: usize) Stop!i64 {
        if (n == levels.len) return m.one();
        var l = try m.level(n + 1);
        again: while (true) {
            for (levels[n]) |op| {
                if (m.take(op)) {
                    const skip = n == 0 and l != 0 or n == 1 and l == 0;
                    if (skip) m.dead += 1;
                    const r = try m.level(n + 1);
                    if (skip) m.dead -= 1;
                    l = try m.apply(op, l, r);
                    continue :again;
                }
            }
            return l;
        }
    }

    fn apply(m: *Math, op: S, l: i64, r: i64) Stop!i64 {
        const eq = mem.eql;
        if (eq(u8, op, "||")) return @intFromBool(l != 0 or r != 0);
        if (eq(u8, op, "&&")) return @intFromBool(l != 0 and r != 0);
        if (eq(u8, op, "==")) return @intFromBool(l == r);
        if (eq(u8, op, "!=")) return @intFromBool(l != r);
        if (eq(u8, op, "<=")) return @intFromBool(l <= r);
        if (eq(u8, op, ">=")) return @intFromBool(l >= r);
        if (eq(u8, op, "<<")) return l << @truncate(@as(u64, @bitCast(r)));
        if (eq(u8, op, ">>")) return l >> @truncate(@as(u64, @bitCast(r)));
        switch (op[0]) {
            '|' => return l | r,
            '^' => return l ^ r,
            '&' => return l & r,
            '<' => return @intFromBool(l < r),
            '>' => return @intFromBool(l > r),
            '+' => return l +% r,
            '-' => return l -% r,
            '*' => return l *% r,
            else => {},
        }
        if (m.dead != 0) return 0;
        if (r == 0) {
            m.sh.status = 2;
            return error.Exit;
        }
        if (r == -1) return if (op[0] == '/') 0 -% l else 0;
        return if (op[0] == '/') @divTrunc(l, r) else @rem(l, r);
    }

    fn word(m: *Math) S {
        const start = m.i;
        while (m.i < m.text.len and
            (ascii.isAlphabetic(m.text[m.i]) or m.text[m.i] == '_' or m.i > start and ascii.isDigit(m.text[m.i])))
        {
            m.i += 1;
        }
        return m.text[start..m.i];
    }

    fn named(m: *Math, name: S) Stop!i64 {
        const text = mem.trim(u8, m.sh.get(name) orelse return 0, " \t\n");
        return if (text.len == 0) 0 else number(text) orelse value(m.sh, text);
    }

    fn number(text: S) ?i64 {
        const octal = text.len > 1 and text[0] == '0' and ascii.isDigit(text[1]);
        return fmt.parseInt(
            i64,
            text,
            if (octal) 8 else if (mem.startsWith(u8, text, "0x") or mem.startsWith(u8, text, "0X")) 0 else 10,
        ) catch null;
    }

    fn one(m: *Math) Stop!i64 {
        if (m.i == m.text.len) return m.bad();
        const x = m.text[m.i];
        if (x == '(') {
            m.i += 1;
            m.blank();
            const v = try m.choice();
            if (m.i == m.text.len or m.text[m.i] != ')') return m.bad();
            m.i += 1;
            m.blank();
            return v;
        }
        if (mem.startsWith(u8, m.text[m.i..], "++") or mem.startsWith(u8, m.text[m.i..], "--")) return m.bad();
        if (x == '-' or x == '+' or x == '!' or x == '~') {
            m.i += 1;
            m.blank();
            const v = try m.one();
            return switch (x) {
                '-' => 0 -% v,
                '!' => @intFromBool(v == 0),
                '~' => ~v,
                else => v,
            };
        }
        const start = m.i;
        if (ascii.isDigit(x)) {
            while (m.i < m.text.len and ascii.isAlphanumeric(m.text[m.i])) m.i += 1;
            const v = number(m.text[start..m.i]) orelse return m.bad();
            m.blank();
            return v;
        }
        const name = m.word();
        if (name.len == 0) return m.bad();
        m.blank();
        return m.named(name);
    }
};
