//! Instructions with EVEX, and those with VEX that `asm.zig` has no table for: what the rows of `evex_rows.txt` say of
//! an instruction, matched with its operands. `dev evex-rows` writes the rows, and says how to read them.
const std = @import("std");
const asmr = @import("../assembler.zig");
const x86 = @import("asm.zig");
const Error = asmr.Error;
const Operand = x86.Operand;
const eql = std.mem.eql;
const fmt = std.fmt;
const mem = std.mem;

/// What stands in braces.
pub const Extra = struct {
    mask: u3 = 0,
    zeroing: bool = false,
    /// A rounding is 0 to 3, and quiet faults alone are 4.
    quiet: ?u3 = null,
    /// `{vex}` or `{evex}` before the name.
    form: enum { any, vex, evex } = .any,

    pub fn any(x: Extra) bool {
        return x.mask != 0 or x.zeroing or x.quiet != null or x.form == .evex;
    }

    /// An operand that is one of these alone.
    pub fn rounding(s: []const u8) ?u3 {
        for ([_][]const u8{ "{rn-sae}", "{rd-sae}", "{ru-sae}", "{rz-sae}", "{sae}" }, 0..) |name, i| {
            if (eql(u8, s, name)) return @intCast(i);
        }
        return null;
    }

    /// Takes the mask off the end of an operand.
    pub fn strip(x: *Extra, text: []const u8) Error![]const u8 {
        var s = text;
        while (s.len != 0 and s[s.len - 1] == '}') {
            const open = mem.findScalarLast(u8, s, '{') orelse return error.InvalidOperands;
            const word = mem.trim(u8, s[open + 1 .. s.len - 1], " \t");
            if (eql(u8, word, "z")) {
                try need(!x.zeroing);
                x.zeroing = true;
            } else if (word.len == 2 and word[0] == 'k' and word[1] >= '1' and word[1] <= '7') {
                try need(x.mask == 0);
                x.mask = @intCast(word[1] - '0');
            } else break;
            s = mem.trimEnd(u8, s[0..open], " \t");
        }
        return s;
    }
};

fn need(ok: bool) Error!void {
    if (!ok) return error.InvalidOperands;
}

const rows = "\n" ++ @embedFile("evex_rows.txt");
const Row = struct {
    evex: bool,
    /// Only `{vex}` finds it: the name alone is the form with EVEX, which came first.
    asked: bool,
    map: u8,
    prefix: u8,
    wide: bool,
    length: u2,
    op: u8,
    digit: ?u4,
    scale: u8,
    roles: []const u8,
    operands: []const u8,
    flags: []const u8,
};
const Rows = struct {
    lines: mem.TokenIterator(u8, .scalar),
    name: []const u8,

    fn next(r: *Rows) ?Row {
        const line = r.lines.next() orelse return null;
        var w = mem.splitScalar(u8, line, ' ');
        if (!eql(u8, w.first(), r.name)) return null;
        const form = w.next().?[0];
        return .{
            .evex = form == 'e',
            .asked = form == 'x',
            .map = digit(w.next().?),
            .prefix = ([_]u8{ 0, 0x66, 0xf3, 0xf2 })[digit(w.next().?)],
            .wide = digit(w.next().?) == 1,
            .length = @intCast(digit(w.next().?)),
            .op = fmt.parseInt(u8, w.next().?, 16) catch unreachable,
            .digit = if (w.peek().?[0] == '-') blk: {
                _ = w.next();
                break :blk null;
            } else @intCast(digit(w.next().?)),
            .scale = fmt.parseInt(u8, w.next().?, 10) catch unreachable,
            .roles = w.next().?,
            .operands = w.next().?,
            .flags = w.next().?,
        };
    }
};

fn digit(s: []const u8) u8 {
    return s[0] - '0';
}

fn find(name: []const u8) ?Rows {
    var key: [32]u8 = undefined;
    const word = fmt.bufPrint(&key, "\n{s} ", .{name}) catch return null;
    const at = mem.find(u8, rows, word) orelse return null;
    return .{ .lines = mem.tokenizeScalar(u8, rows[at..], '\n'), .name = name };
}

/// The bytes in memory, and a vector of addresses with the bytes of the register that holds them.
fn isMemory(kind: []const u8) bool {
    return std.ascii.isDigit(kind[0]);
}

fn bytesOf(kind: u8) u8 {
    return switch (kind) {
        'x' => 16,
        'y' => 32,
        'z' => 64,
        'd' => 4,
        else => 8,
    };
}

fn takes(row: Row, kinds: []const u8, v: Operand) bool {
    var each = mem.splitScalar(u8, kinds, '/');
    while (each.next()) |kind| switch (v) {
        .reg => |r| if ((row.evex or !r.upper) and
            !isMemory(kind) and
            r.size == bytesOf(kind[0]) and
            r.class == @as(@TypeOf(r.class), switch (kind[0]) {
                'x', 'y', 'z' => .vector,
                'k' => .mask,
                'd', 'q' => .gp,
                else => continue,
            })) return true,
        .mem => |m| if (isMemory(kind) and (row.evex or (!m.upper and m.times == 0))) {
            const last = kind[kind.len - 1];
            if (!std.ascii.isDigit(last)) {
                if (m.lanes == bytesOf(last) and m.times == 0 and (m.size == 0 or m.size == digit(kind))) return true;
                continue;
            }
            if (m.lanes != 0) continue;
            const size = fmt.parseInt(u8, kind, 10) catch unreachable;
            if (m.times == 0) {
                if (m.size == 0 or m.size == size) return true;
                continue;
            }
            if (size % m.times == 0 and (m.size == 0 or m.size == size / m.times) and element(row) == size / m.times) {
                return true;
            }
        },
        .imm => if (kind[0] == 'i') return true,
        .name => return false,
    };
    return false;
}

/// The bytes of an element that is broadcast.
fn element(row: Row) u8 {
    const at = mem.findScalar(u8, row.flags, 'b') orelse return 0;
    return row.flags[at + 1] - '0';
}

fn matches(row: Row, v: []const Operand) bool {
    if (v.len != row.roles.len) return false;
    var kinds = mem.splitScalar(u8, row.operands, ',');
    for (v) |x| if (!takes(row, kinds.next().?, x)) return false;
    return true;
}

fn allowed(row: Row, extra: Extra) bool {
    if (row.evex) return extra.form != .vex;
    return !extra.any() and (!row.asked or extra.form == .vex);
}

/// False if no row has this name.
pub fn encode(o: *asmr.Output, name: []const u8, v: []const Operand, extra: Extra) Error!bool {
    var list = find(name) orelse return false;
    var found: ?Row = null;
    const unsized = for (v) |x| {
        if (x == .mem and x.mem.size == 0) break true;
    } else false;
    while (list.next()) |row| {
        if (allowed(row, extra) and matches(row, v)) {
            if (found) |other| if (other.evex == row.evex) {
                // Without its size, memory fits forms that differ.
                if (unsized) return error.InvalidOperands;
                continue;
            } else if (row.evex) continue;
            // More processors have the form with VEX.
            found = row;
        }
    }
    const row = found orelse return error.InvalidOperands;
    try write(o, row, v, extra);
    return true;
}

fn write(o: *asmr.Output, row: Row, v: []const Operand, extra: Extra) Error!void {
    const has = struct {
        fn flag(r: Row, c: u8) bool {
            return mem.findScalar(u8, r.flags, c) != null;
        }
    }.flag;
    var f: x86.Form = .{ .op = &.{}, .prefix = row.prefix };
    var reg: u5 = row.digit orelse 0;
    var other: u5 = 0;
    var broadcast = false;
    for (v, row.roles) |x, role| switch (role) {
        'r' => reg = x.reg.number(),
        'v' => other = x.reg.number(),
        'm' => {
            f.rm = x;
            if (x == .mem) {
                broadcast = x.mem.times != 0;
                f.gather = x.mem.lanes != 0;
            }
        },
        else => f.imm = .{ .value = x.imm, .size = 1 },
    };
    f.reg = @truncate(reg);
    // Maps 5 and 6 have no form but this, and only the last byte counts there.
    var op = [_]u8{ 0x0f, 0, row.op };
    if (row.map == 2) op[1] = 0x38;
    if (row.map == 3) op[1] = 0x3a;
    const short = [_]u8{ 0x0f, row.op };
    f.op = if (row.map == 1) &short else &op;
    if (!row.evex) {
        f.vex = .{ .v = @truncate(other), .long = row.length == 1, .w = row.wide };
        return x86.emit(o, f);
    }
    try need(if (f.gather) extra.mask != 0 and !extra.zeroing else extra.mask == 0 or has(row, 'k'));
    try need(!extra.zeroing or (extra.mask != 0 and has(row, 'z') and v[0] != .mem));
    var length = row.length;
    if (extra.quiet) |q| {
        try need(f.rm.? != .mem);
        if (q == 4) {
            const at = mem.findScalar(u8, row.flags, 's') orelse return error.InvalidOperands;
            length = @intCast(row.flags[at + 1] - '0');
        } else {
            try need(has(row, 'e'));
            length = @intCast(q);
        }
    }
    f.evex = .{
        .map = row.map,
        .w = row.wide,
        .length = length,
        .v = other,
        .upper = reg > 15,
        .mask = extra.mask,
        .zeroing = extra.zeroing,
        .b = broadcast or extra.quiet != null,
        .scale = if (broadcast) element(row) else row.scale,
    };
    return x86.emit(o, f);
}
