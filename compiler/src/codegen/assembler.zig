//! The part of an assembler that no instruction set decides: statements, labels, expressions and
//! data directives. `aarch64/asm.zig` and `x86_64/asm.zig` encode one instruction each.
//! A text that they do not know is refused, and `fault` holds the statement.
const std = @import("std");
const A = std.mem.Allocator;

pub const Error = error{
    OutOfMemory,
    /// No instruction or directive of this name, or none that this assembler knows.
    UnknownInstruction,
    /// The instruction is known, and has no form with these operands that this assembler knows.
    InvalidOperands,
    /// Neither a register nor an expression of numbers.
    InvalidExpression,
    ImmediateRange,
    UnknownLabel,
    DuplicateLabel,
    LabelRange,
};

/// In a template, these characters start the name of a symbol or of a target outside the text. Its number follows.
pub const symbol_mark = 1;
pub const target_mark = 2;

pub const Ref = struct {
    /// Where the instruction (aarch64) or the four-byte field (x86-64) starts.
    at: u32,
    symbol: u32,
    /// `address`: `adrp` and `add` with this register, or a field relative to the next instruction.
    kind: union(enum) { call, address: u5 },
};

pub const Fix = struct {
    at: u32,
    /// Where the instruction that holds the field ends. x86-64 counts from there.
    end: u32 = 0,
    label: []const u8,
    kind: enum { b26, b19, b14, adr, rel8, rel32 },
};

const Label = struct { name: []const u8, at: u32 };

pub const Comments = struct { line: []const []const u8, separator: []const u8 = ";" };

/// What every encoder writes to.
pub const Output = struct {
    a: A,
    bytes: std.ArrayList(u8) = .empty,
    refs: std.ArrayList(Ref) = .empty,
    fixes: std.ArrayList(Fix) = .empty,
    labels: std.ArrayList(Label) = .empty,
    /// The statement at fault.
    fault: []const u8 = "",

    pub fn here(o: *const Output) u32 {
        return @intCast(o.bytes.items.len);
    }
    pub fn word(o: *Output, w: u32) Error!void {
        var raw: [4]u8 = undefined;
        std.mem.writeInt(u32, &raw, w, .little);
        try o.bytes.appendSlice(o.a, &raw);
    }
    pub fn little(o: *Output, value: i128, size: u8) Error!void {
        const bits: u128 = @bitCast(value);
        for (0..size) |i| try o.bytes.append(o.a, @truncate(bits >> @intCast(i * 8)));
    }
    /// A label that the caller of the assembler places itself.
    pub fn bind(o: *Output, name: []const u8) Error!void {
        const numeric = std.ascii.isDigit(name[0]);
        if (!numeric) for (o.labels.items) |l| if (std.mem.eql(u8, l.name, name)) return error.DuplicateLabel;
        try o.labels.append(o.a, .{ .name = name, .at = o.here() });
    }

    fn find(o: *const Output, f: Fix) Error!u32 {
        const n = f.label.len;
        const last = f.label[n - 1];
        if (std.ascii.isDigit(f.label[0]) and (last == 'b' or last == 'f')) {
            const name = f.label[0 .. n - 1];
            if (last == 'f') {
                for (o.labels.items) |l| if (l.at > f.at and std.mem.eql(u8, l.name, name)) return l.at;
            } else {
                var i = o.labels.items.len;
                while (i > 0) {
                    i -= 1;
                    const l = o.labels.items[i];
                    if (l.at <= f.at and std.mem.eql(u8, l.name, name)) return l.at;
                }
            }
            return error.UnknownLabel;
        }
        for (o.labels.items) |l| if (std.mem.eql(u8, l.name, f.label)) return l.at;
        return error.UnknownLabel;
    }

    /// Writes the distance to its label into every field that waits for one.
    pub fn finish(o: *Output) Error!void {
        for (o.fixes.items) |f| {
            o.fault = f.label;
            const to: i64 = try o.find(f);
            const field = o.bytes.items[f.at..];
            switch (f.kind) {
                .rel8 => field[0] = @bitCast(std.math.cast(i8, to - f.end) orelse return error.LabelRange),
                .rel32 => std.mem.writeInt(i32, field[0..4], std.math.cast(i32, to - f.end) orelse return error.LabelRange, .little),
                .b26, .b19, .b14, .adr => {
                    const delta = to - f.at;
                    var w = std.mem.readInt(u32, field[0..4], .little);
                    if (f.kind == .adr) {
                        const d: u21 = @bitCast(std.math.cast(i21, delta) orelse return error.LabelRange);
                        w |= @as(u32, d & 3) << 29 | @as(u32, d >> 2) << 5;
                    } else {
                        if (@mod(delta, 4) != 0) return error.LabelRange;
                        const d = @divExact(delta, 4);
                        w |= switch (f.kind) {
                            .b26 => @as(u32, @as(u26, @bitCast(std.math.cast(i26, d) orelse return error.LabelRange))),
                            .b19 => @as(u32, @as(u19, @bitCast(std.math.cast(i19, d) orelse return error.LabelRange))) << 5,
                            .b14 => @as(u32, @as(u14, @bitCast(std.math.cast(i14, d) orelse return error.LabelRange))) << 5,
                            else => unreachable,
                        };
                    }
                    std.mem.writeInt(u32, field[0..4], w, .little);
                },
            }
        }
        o.fixes.clearRetainingCapacity();
        o.fault = "";
    }
};

/// Appends the code of `text`. `target.instruction(o, name, operands)` encodes one statement; both are lower case
/// where letters do not name a label.
pub fn assemble(o: *Output, text: []const u8, comments: Comments, target: anytype) Error!void {
    var rest = text;
    while (rest.len != 0) {
        const raw = statement(&rest, comments);
        var s = std.mem.trim(u8, raw, " \t\r\n");
        while (labelled(s)) |n| {
            o.fault = s;
            try o.bind(s[0..n]);
            s = std.mem.trim(u8, s[n + 1 ..], " \t\r\n");
        }
        if (s.len == 0) continue;
        o.fault = s;
        const end = std.mem.findAny(u8, s, " \t") orelse s.len;
        const name = try std.ascii.allocLowerString(o.a, s[0..end]);
        const args = std.mem.trim(u8, s[end..], " \t");
        if (name[0] == '.') try directive(o, name, args, target) else try target.instruction(o, name, args);
    }
    o.fault = "";
}

/// Cuts one statement off, without its comment. A block comment ends one too.
fn statement(rest: *[]const u8, c: Comments) []const u8 {
    const s = rest.*;
    var i: usize = 0;
    var quoted = false;
    while (i < s.len) : (i += 1) {
        if (s[i] == '"') quoted = !quoted;
        if (quoted) continue;
        if (s[i] == '\n') {
            rest.* = s[i + 1 ..];
            return s[0..i];
        }
        if (std.mem.startsWith(u8, s[i..], "/*")) {
            const close = std.mem.findPos(u8, s, i + 2, "*/") orelse s.len - 2;
            rest.* = s[close + 2 ..];
            return s[0..i];
        }
        for (c.line) |mark| if (std.mem.startsWith(u8, s[i..], mark)) {
            const end = std.mem.findScalarPos(u8, s, i, '\n') orelse s.len;
            rest.* = s[@min(end + 1, s.len)..];
            return s[0..i];
        };
        if (std.mem.startsWith(u8, s[i..], c.separator)) {
            rest.* = s[i + c.separator.len ..];
            return s[0..i];
        }
    }
    rest.* = s[s.len..];
    return s;
}

fn nameByte(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_' or c == '.' or c == '$' or c == symbol_mark or c == target_mark;
}

/// The length of the label that `s` starts with.
fn labelled(s: []const u8) ?usize {
    for (s, 0..) |c, i| {
        if (c == ':') return if (i == 0) null else i;
        if (!nameByte(c)) return null;
    }
    return null;
}

/// The operands of a statement: `args` cut at the commas outside brackets.
pub fn split(args: []const u8, out: [][]const u8) Error![]const []const u8 {
    if (args.len == 0) return out[0..0];
    var n: usize = 0;
    var depth: u32 = 0;
    var start: usize = 0;
    for (args, 0..) |c, i| switch (c) {
        '[', '(', '{' => depth += 1,
        ']', ')', '}' => depth = std.math.sub(u32, depth, 1) catch return error.InvalidOperands,
        ',' => if (depth == 0) {
            if (n + 1 >= out.len) return error.InvalidOperands;
            out[n] = std.mem.trim(u8, args[start..i], " \t");
            n += 1;
            start = i + 1;
        },
        else => {},
    };
    out[n] = std.mem.trim(u8, args[start..], " \t");
    return out[0 .. n + 1];
}

/// The number after the mark of a symbol.
pub fn marked(s: []const u8, mark: u8) ?u32 {
    if (s.len < 2 or s[0] != mark) return null;
    return std.fmt.parseInt(u32, s[1..], 10) catch null;
}

pub fn isLabel(s: []const u8) bool {
    if (s.len == 0) return false;
    for (s) |c| if (!nameByte(c)) return false;
    if (!std.ascii.isDigit(s[0])) return s[0] != symbol_mark;
    for (s[0 .. s.len - 1]) |c| if (!std.ascii.isDigit(c)) return false;
    return s.len > 1 and (s[s.len - 1] == 'b' or s[s.len - 1] == 'f');
}

fn directive(o: *Output, name: []const u8, args: []const u8, target: anytype) Error!void {
    // They describe the text to a debugger or allow instructions that are always allowed here.
    for ([_][]const u8{ ".cfi_", ".arch", ".cpu", ".loc", ".file" }) |prefix| if (std.mem.startsWith(u8, name, prefix)) return;
    var buffer: [64][]const u8 = undefined;
    const list = try split(args, &buffer);
    const Data = struct { []const u8, u8 };
    for ([_]Data{ .{ ".byte", 1 }, .{ ".short", 2 }, .{ ".hword", 2 }, .{ ".2byte", 2 }, .{ ".word", @TypeOf(target.*).word }, .{ ".long", 4 }, .{ ".int", 4 }, .{ ".4byte", 4 }, .{ ".inst", 4 }, .{ ".quad", 8 }, .{ ".xword", 8 }, .{ ".8byte", 8 } }) |d| if (std.mem.eql(u8, name, d[0])) {
        for (list) |x| {
            const v = try evaluate(x);
            const bits: u7 = @intCast(@as(u32, d[1]) * 8);
            if (v >= @as(i128, 1) << bits or v < -(@as(i128, 1) << (bits - 1))) return error.ImmediateRange;
            try o.little(v, d[1]);
        }
        return;
    };
    for ([_][]const u8{ ".ascii", ".asciz", ".string" }) |known| if (std.mem.eql(u8, name, known)) {
        if (args.len < 2 or args[0] != '"' or args[args.len - 1] != '"' or std.mem.findAny(u8, args[1 .. args.len - 1], "\\\"") != null) return error.InvalidOperands;
        try o.bytes.appendSlice(o.a, args[1 .. args.len - 1]);
        if (!std.mem.eql(u8, name, ".ascii")) try o.bytes.append(o.a, 0);
        return;
    };
    for ([_][]const u8{ ".skip", ".space", ".zero" }) |known| if (std.mem.eql(u8, name, known)) {
        if (list.len == 0 or list.len > 2) return error.InvalidOperands;
        const n = std.math.cast(u16, try evaluate(list[0])) orelse return error.ImmediateRange;
        const fill = std.math.cast(u8, if (list.len == 2) try evaluate(list[1]) else 0) orelse return error.ImmediateRange;
        return o.bytes.appendNTimes(o.a, fill, n);
    };
    if (std.mem.eql(u8, name, ".p2align") or std.mem.eql(u8, name, ".balign") or std.mem.eql(u8, name, ".align")) {
        if (list.len != 1) return error.InvalidOperands;
        const n = std.math.cast(u16, try evaluate(list[0])) orelse return error.ImmediateRange;
        const power = name[1] == 'p' or (name[1] == 'a' and @TypeOf(target.*).align_is_power);
        // Functions start on four bytes on aarch64 and anywhere on x86-64, so more cannot be promised.
        const size = if (power) @as(u32, 1) << (std.math.cast(u4, n) orelse return error.ImmediateRange) else n;
        if (size > @TypeOf(target.*).max_alignment) return error.UnknownInstruction;
        while (size != 0 and o.bytes.items.len % size != 0) try o.bytes.append(o.a, 0);
        return;
    }
    return target.directive(o, name, args);
}

/// The value of an expression of numbers, with the operators and precedence that both syntaxes share.
pub fn evaluate(text: []const u8) Error!i128 {
    var p: Expression = .{ .s = text };
    const v = try p.binary(0);
    p.space();
    if (p.i != p.s.len) return error.InvalidExpression;
    return v;
}

const Expression = struct {
    s: []const u8,
    i: usize = 0,
    depth: u8 = 0,
    /// Where the innermost open parentheses start.
    group: usize = 0,

    fn space(p: *Expression) void {
        while (p.i < p.s.len and (p.s[p.i] == ' ' or p.s[p.i] == '\t')) p.i += 1;
    }
    fn eat(p: *Expression, mark: []const u8) bool {
        p.space();
        if (!std.mem.startsWith(u8, p.s[p.i..], mark)) return false;
        p.i += mark.len;
        return true;
    }
    // GNU ranks `|`, `&` and `^` alike and above `+`, and shifts with `*`. C does neither, and LLVM follows
    // C in Intel syntax. Text that the two read differently is refused.
    fn binary(p: *Expression, level: u8) Error!i128 {
        if (level == 3) return p.unary();
        const ops: []const []const u8 = switch (level) {
            0 => &.{ "|", "&", "^" },
            1 => &.{ "+", "-" },
            else => &.{ "*", "/", "%", "<<", ">>" },
        };
        var left = try p.binary(level + 1);
        while (true) {
            const op = for (ops) |op| {
                if (p.eat(op)) break op;
            } else return left;
            if (p.beside(switch (op[0]) {
                '|' => "+-&^",
                '&' => "+-|^",
                '^' => "+-|&",
                '<', '>' => "+-*/%",
                else => "",
            })) return error.InvalidExpression;
            const right = try p.binary(level + 1);
            left = switch (op[0]) {
                '|' => left | right,
                '&' => left & right,
                '^' => left ^ right,
                '+' => std.math.add(i128, left, right) catch return error.ImmediateRange,
                '-' => std.math.sub(i128, left, right) catch return error.ImmediateRange,
                '*' => std.math.mul(i128, left, right) catch return error.ImmediateRange,
                '/', '%' => if (right == 0) return error.InvalidExpression else if (op[0] == '/') @divTrunc(left, right) else @rem(left, right),
                '<' => std.math.shlExact(i128, left, std.math.cast(u7, right) orelse return error.ImmediateRange) catch return error.ImmediateRange,
                else => left >> (std.math.cast(u7, right) orelse return error.ImmediateRange),
            };
        }
    }
    /// Whether one of these binary operators stands in the same parentheses.
    fn beside(p: *const Expression, ops: []const u8) bool {
        var depth: i32 = 0;
        var value = false;
        for (p.s[p.group..]) |c| {
            if (depth == 0 and value and std.mem.findScalar(u8, ops, c) != null) return true;
            switch (c) {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if (depth < 0) return false;
                },
                ' ', '\t' => continue,
                else => {},
            }
            value = c == ')' or std.ascii.isAlphanumeric(c);
        }
        return false;
    }
    fn unary(p: *Expression) Error!i128 {
        if (p.depth == 32) return error.InvalidExpression;
        p.depth += 1;
        defer p.depth -= 1;
        if (p.eat("-")) return std.math.negate(try p.unary()) catch error.ImmediateRange;
        if (p.eat("+")) return p.unary();
        if (p.eat("~")) return ~try p.unary();
        if (p.eat("(")) {
            const outer = p.group;
            p.group = p.i;
            defer p.group = outer;
            const v = try p.binary(0);
            return if (p.eat(")")) v else error.InvalidExpression;
        }
        p.space();
        const from = p.i;
        while (p.i < p.s.len and std.ascii.isAlphanumeric(p.s[p.i])) p.i += 1;
        const digits = p.s[from..p.i];
        if (digits.len == 0 or !std.ascii.isDigit(digits[0])) return error.InvalidExpression;
        if (digits.len > 1 and digits[0] == '0' and std.ascii.isDigit(digits[1])) return std.fmt.parseInt(i128, digits, 8) catch error.InvalidExpression;
        const hex = digits.len > 1 and (digits[digits.len - 1] | 0x20) == 'h' and digits[1] != 'x';
        if (hex) return std.fmt.parseInt(i128, digits[0 .. digits.len - 1], 16) catch error.InvalidExpression;
        return std.fmt.parseInt(i128, digits, 0) catch error.InvalidExpression;
    }
};

/// Compares with a table of lines `<hex> <text>`. Tests of the instruction sets use it.
pub fn agree(comptime Target: type, comments: Comments, table: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var wrong: u32 = 0;
    var lines = std.mem.tokenizeScalar(u8, table, '\n');
    while (lines.next()) |line| {
        const cut = std.mem.findScalar(u8, line, ' ').?;
        var o: Output = .{ .a = arena.allocator() };
        var target: Target = .{};
        assemble(&o, line[cut + 1 ..], comments, &target) catch |err| {
            std.debug.print("{t}: {s}\n", .{ err, line });
            wrong += 1;
            continue;
        };
        const hex = try std.fmt.allocPrint(arena.allocator(), "{x}", .{o.bytes.items});
        if (std.mem.eql(u8, hex, line[0..cut])) continue;
        std.debug.print("{s} is not {s}\n", .{ hex, line });
        wrong += 1;
    }
    try std.testing.expectEqual(0, wrong);
}

test "codegen.assembler expressions refuse what two assemblers read differently" {
    const t = std.testing;
    for ([_]struct { []const u8, i128 }{
        .{ "12", 12 },           .{ "-0x10", -16 },    .{ "0b101", 5 },     .{ "1 << 12", 4096 },
        .{ "(1 << 3) | 2", 10 }, .{ "2 + 3 * 4", 14 }, .{ "~0", -1 },       .{ "0ffh", 255 },
        .{ "010", 8 },           .{ "8 - 2 - 1", 5 },  .{ "1 | 2 | 4", 7 }, .{ "-(4 + 4)", -8 },
        .{ "1<<3 | 1<<4", 24 },  .{ "1 | -2", -1 },
    }) |case| try t.expectEqual(case[1], try evaluate(case[0]));
    for ([_][]const u8{ "", "x", "1 +", "1 | 2 + 3", "1 << 2 + 1", "2 + 3 << 1", "1 | 2 & 3", "(1", "1 / 0", "0x" }) |bad| try t.expectError(error.InvalidExpression, evaluate(bad));
}

test "codegen.assembler statements, labels and data" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const Bytes = struct {
        const word = 4;
        const align_is_power = true;
        const max_alignment = 4;
        fn instruction(_: *@This(), o: *Output, name: []const u8, args: []const u8) Error!void {
            if (!std.mem.eql(u8, name, "jump")) return error.UnknownInstruction;
            try o.bytes.append(o.a, 0xee);
            try o.fixes.append(o.a, .{ .at = o.here(), .end = o.here() + 1, .label = args, .kind = .rel8 });
            try o.bytes.append(o.a, 0);
        }
        fn directive(_: *@This(), _: *Output, _: []const u8, _: []const u8) Error!void {
            return error.UnknownInstruction;
        }
    };
    var target: Bytes = .{};
    var o: Output = .{ .a = arena.allocator() };
    try assemble(&o, "2: JUMP 2f ; .byte 1, 2 // no\n jump 2b\n2: jump out /* x */ .cfi_endproc\nout: .asciz \"ab\"", .{ .line = &.{"//"} }, &target);
    try o.finish();
    try t.expectEqualSlices(u8, &.{ 0xee, 4, 1, 2, 0xee, 0xfa, 0xee, 0, 'a', 'b', 0 }, o.bytes.items);
    var bad: Output = .{ .a = arena.allocator() };
    try t.expectError(error.UnknownInstruction, assemble(&bad, "jump 1f\n walk 3", .{ .line = &.{"//"} }, &target));
    try t.expectEqualStrings("walk 3", bad.fault);
    bad = .{ .a = arena.allocator() };
    try assemble(&bad, "jump away", .{ .line = &.{} }, &target);
    try t.expectError(error.UnknownLabel, bad.finish());
}
