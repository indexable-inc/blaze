//! The part of an assembler that no instruction set decides: statements, labels, expressions and
//! data directives. `aarch64/asm.zig` and `x86_64/asm.zig` encode one instruction each.
//! A text that they do not know is refused, and `fault` holds the statement.
const std = @import("std");
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const ascii = std.ascii;
const fmt = std.fmt;
const math = std.math;
const mem = std.mem;

const blanks = " \t";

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
    /// The code before a global label runs into it, and each global label starts a function of its own.
    FallsIntoLabel,
    /// Two alignments that no start of a function gives together.
    Alignment,
};

/// In a template, these characters start the name of a symbol or of a target outside the text. Its number follows.
pub const symbol_mark = 1;
pub const target_mark = 2;

pub const Ref = struct {
    /// Where the instruction (aarch64) or the four-byte field (x86-64) starts.
    at: u32,
    /// From `Output.symbols` on, a name in `Output.outside`.
    symbol: u32,
    /// `address`: `adrp` and `add` with this register, or a field relative to the next instruction.
    /// `word`: the eight bytes of data hold the address.
    kind: union(enum) { call, address: u5, word },
};

pub const Fix = struct {
    at: u32,
    /// Where the instruction that holds the field ends. x86-64 counts from there.
    end: u32 = 0,
    label: []const u8,
    kind: enum { b26, b19, b14, adr, rel8, rel32 },
    /// The instruction goes there. Otherwise it takes the address.
    goes: bool = true,
};

/// `falls`: the code before the label can run into it.
const Label = struct { name: []const u8, at: u32, falls: bool };

pub const Comments = struct { line: []const []const u8, separator: []const u8 = ";" };

/// What every encoder writes to.
pub const Output = struct {
    a: A,
    bytes: ArrayList(u8) = .empty,
    refs: ArrayList(Ref) = .empty,
    fixes: ArrayList(Fix) = .empty,
    labels: ArrayList(Label) = .empty,
    aligned: ArrayList(Aligned) = .empty,
    /// How many symbols the caller names by number.
    symbols: u32 = 0,
    /// The names that the text goes to and does not define, as in the source language.
    outside: ArrayList([]const u8) = .empty,
    /// Mach-O writes `_f` for the `f` of the source.
    underscore: bool = false,
    /// The text of a module, not of a function: the names that it makes global, and the functions they start.
    global: ?ArrayList([]const u8) = null,
    parts: ArrayList(Part) = .empty,
    data: ArrayList(Data) = .empty,
    /// What `.popsection` goes back to.
    pushed: ?Pushed = null,
    /// The names that need no definition.
    weak: ArrayList([]const u8) = .empty,
    /// After `.section .note.GNU-stack`, which says that the stack holds no code, and nothing stands in it.
    marked_stack: bool = false,
    /// Whether the code so far can run on past its end.
    open: bool = false,
    /// The statement at fault.
    fault: []const u8 = "",

    /// The code of one function. Several names can start it.
    pub const Part = struct { start: u32, end: u32, alignment: u32, names: ArrayList([]const u8) };

    /// What a module's text puts in another section. It defines no name there.
    pub const Data = struct { section: []const u8, bytes: []const u8, alignment: u32, refs: []const Ref };
    const Aligned = struct { at: u32, size: u32 };
    /// `section` is null for the section of the code itself.
    const Pushed = struct {
        section: ?[]const u8,
        bytes: ArrayList(u8),
        refs: ArrayList(Ref),
        aligned: ArrayList(Aligned),
        labels: usize,
    };

    fn push(o: *Output, section: ?[]const u8) Error!void {
        if (o.global == null or o.pushed != null) return error.UnknownInstruction;
        o.pushed = .{
            .section = section,
            .bytes = o.bytes,
            .refs = o.refs,
            .aligned = o.aligned,
            .labels = o.labels.items.len,
        };
        if (section == null) return;
        o.bytes = .empty;
        o.refs = .empty;
        o.aligned = .empty;
    }

    fn pop(o: *Output) Error!void {
        const outer = o.pushed orelse return error.UnknownInstruction;
        o.pushed = null;
        const section = outer.section orelse return;
        if (o.labels.items.len != outer.labels) return error.UnknownLabel;
        try o.data.append(o.a, .{
            .section = section,
            .bytes = o.bytes.items,
            .alignment = try o.alignment(0, o.here()),
            .refs = o.refs.items,
        });
        o.bytes = outer.bytes;
        o.refs = outer.refs;
        o.aligned = outer.aligned;
    }

    /// Whether what comes next is no code.
    fn inData(o: *const Output) bool {
        return if (o.pushed) |p| p.section != null else false;
    }

    pub fn here(o: *const Output) u32 {
        return @intCast(o.bytes.items.len);
    }

    pub fn word(o: *Output, w: u32) Error!void {
        var raw: [4]u8 = undefined;
        mem.writeInt(u32, &raw, w, .little);
        try o.bytes.appendSlice(o.a, &raw);
    }

    pub fn little(o: *Output, value: i128, size: u8) Error!void {
        const bits: u128 = @bitCast(value);
        for (0..size) |i| try o.bytes.append(o.a, @truncate(bits >> @intCast(i * 8)));
    }

    /// A label that the caller of the assembler places itself.
    pub fn bind(o: *Output, name: []const u8) Error!void {
        const numeric = ascii.isDigit(name[0]);
        if (!numeric) for (o.labels.items) |l| if (mem.eql(u8, l.name, name)) return error.DuplicateLabel;
        const last = o.labels.getLastOrNull();
        const falls = if (last != null and last.?.at == o.here()) last.?.falls else o.open;
        try o.labels.append(o.a, .{ .name = name, .at = o.here(), .falls = falls });
        o.open = true;
    }

    /// The name in the source, or null for a name that ends with the text.
    fn source(o: *const Output, name: []const u8) Error!?[]const u8 {
        if (ascii.isDigit(name[0]) or name[0] == '.' or name[0] == target_mark) return null;
        if (!o.underscore) return name;
        if (name.len > 1 and name[0] == '_') return name[1..];
        // Mach-O local labels (`L...`) stay local; other un-underscored names are literal linker symbols.
        if (name[0] == 'L') return null;
        return try mem.concat(o.a, u8, &.{ "\x01", name });
    }

    /// The alignment that the code from `start` to `end` asks of its place.
    pub fn alignment(o: *const Output, start: u32, end: u32) Error!u32 {
        var most: u32 = 1;
        for (o.aligned.items) |x| {
            if (x.at >= start and (x.at < end or x.at == start)) {
                most = @max(most, x.size);
            }
        }
        if (start % most != 0) return error.Alignment;
        return most;
    }

    /// Cuts the text of a module at its global labels. Nothing can name what stands before the first.
    fn cut(o: *Output, names: []const []const u8) Error!void {
        for (o.labels.items) |l| {
            for (names) |n| {
                if (mem.eql(u8, n, l.name)) break;
            } else continue;
            o.fault = l.name;
            const list = o.parts.items;
            if (list.len == 0 or list[list.len - 1].start != l.at) {
                if (l.falls) return error.FallsIntoLabel;
                if (list.len != 0) list[list.len - 1].end = l.at;
                try o.parts.append(o.a, .{ .start = l.at, .end = o.here(), .alignment = 1, .names = .empty });
            }
            const part = &o.parts.items[o.parts.items.len - 1];
            try part.names.append(o.a, (try o.source(l.name)) orelse return error.UnknownLabel);
        }
        for (o.parts.items) |*p| p.alignment = try o.alignment(p.start, p.end);
    }

    fn part_(o: *const Output, at: u32) usize {
        var n: usize = 0;
        for (o.parts.items) |p| n += @intFromBool(p.start <= at);
        return n;
    }

    fn find(o: *const Output, f: Fix) Error!u32 {
        const n = f.label.len;
        const last = f.label[n - 1];
        if (ascii.isDigit(f.label[0]) and (last == 'b' or last == 'f')) {
            const name = f.label[0 .. n - 1];
            if (last == 'f') {
                for (o.labels.items) |l| if (l.at > f.at and mem.eql(u8, l.name, name)) return l.at;
            } else {
                var i = o.labels.items.len;
                while (i > 0) {
                    i -= 1;
                    const l = o.labels.items[i];
                    if (l.at <= f.at and mem.eql(u8, l.name, name)) return l.at;
                }
            }
            return error.UnknownLabel;
        }
        for (o.labels.items) |l| if (mem.eql(u8, l.name, f.label)) return l.at;
        return error.UnknownLabel;
    }

    /// Writes the distance to its label into every field that waits for one, or leaves it to a reference.
    pub fn finish(o: *Output) Error!void {
        if (o.pushed != null) return error.UnknownInstruction;
        if (o.global) |names| try o.cut(names.items);
        for (o.fixes.items) |f| {
            o.fault = f.label;
            const found: ?u32 = o.find(f) catch |err| if (err == error.UnknownLabel) null else return err;
            if (found == null or o.part_(found.?) != o.part_(f.at)) {
                // A place of this text is known outside of its function only as the start of another.
                const name = if (found) |at| for (o.parts.items) |p| {
                    if (p.start == at) break p.names.items[0];
                } else return error.UnknownLabel else (try o.source(f.label)) orelse return error.UnknownLabel;
                if (f.kind == .adr and o.global != null) {
                    const rd: u5 = @truncate(o.bytes.items[f.at]);
                    mem.writeInt(u32, o.bytes.items[f.at..][0..4], 0xd503201f, .little);
                    try o.refs.append(o.a, .{ .at = f.at, .symbol = try o.named(name), .kind = .{ .address = rd } });
                    continue;
                }
                if (f.kind != .b26 and (f.kind != .rel32 or f.end != f.at + 4)) {
                    return if (found == null) error.UnknownLabel else error.LabelRange;
                }
                try o.refs.append(o.a, .{
                    .at = f.at,
                    .symbol = try o.named(name),
                    .kind = if (f.goes) .call else .{ .address = 0 },
                });
                continue;
            }
            const to: i64 = found.?;
            const field = o.bytes.items[f.at..];
            switch (f.kind) {
                .rel8 => field[0] = @bitCast(math.cast(i8, to - f.end) orelse return error.LabelRange),
                .rel32 => mem.writeInt(
                    i32,
                    field[0..4],
                    math.cast(i32, to - f.end) orelse return error.LabelRange,
                    .little,
                ),
                .b26, .b19, .b14, .adr => {
                    const delta = to - f.at;
                    var w = mem.readInt(u32, field[0..4], .little);
                    if (f.kind == .adr) {
                        const d: u21 = @bitCast(math.cast(i21, delta) orelse return error.LabelRange);
                        w |= @as(u32, d & 3) << 29 | @as(u32, d >> 2) << 5;
                    } else {
                        if (@mod(delta, 4) != 0) return error.LabelRange;
                        const d = @divExact(delta, 4);
                        w |= switch (f.kind) {
                            .b26 => @as(u32, @as(u26, @bitCast(math.cast(i26, d) orelse return error.LabelRange))),
                            .b19 => @as(u32, @as(u19, @bitCast(math.cast(i19, d) orelse return error.LabelRange))) << 5,
                            .b14 => @as(u32, @as(u14, @bitCast(math.cast(i14, d) orelse return error.LabelRange))) << 5,
                            else => unreachable,
                        };
                    }
                    mem.writeInt(u32, field[0..4], w, .little);
                },
            }
        }
        o.fixes.clearRetainingCapacity();
        o.fault = "";
    }

    fn named(o: *Output, name: []const u8) Error!u32 {
        const n = for (o.outside.items, 0..) |x, i| {
            if (mem.eql(u8, x, name)) break i;
        } else blk: {
            try o.outside.append(o.a, name);
            break :blk o.outside.items.len - 1;
        };
        return o.symbols + @as(u32, @intCast(n));
    }
};

/// Appends the code of `text`. `target.instruction(o, name, operands)` encodes one statement; both are lower case
/// where letters do not name a label.
pub fn assemble(o: *Output, text: []const u8, comments: Comments, target: anytype) Error!void {
    var rest = try uncommented(o.a, text, comments);
    while (rest.len != 0) {
        const raw = statement(&rest, comments);
        var s = mem.trim(u8, raw, " \t\r\n");
        while (labelled(s)) |n| {
            o.fault = s;
            if (o.marked_stack) return error.UnknownInstruction;
            try o.bind(s[0..n]);
            s = mem.trim(u8, s[n + 1 ..], " \t\r\n");
        }
        if (s.len == 0) continue;
        o.fault = s;
        const end = mem.findAny(u8, s, blanks) orelse s.len;
        const name = try ascii.allocLowerString(o.a, s[0..end]);
        const args = mem.trim(u8, s[end..], blanks);
        if (name[0] == '.') try directive(o, name, args, target) else {
            if (o.inData() or o.marked_stack) return error.UnknownInstruction;
            try target.instruction(o, name, args);
            o.open = for (@TypeOf(target.*).last) |x| {
                if (mem.eql(u8, x, name)) break false;
            } else true;
        }
    }
    o.fault = "";
}

/// Every kind of image starts its code on a page, and pages have at least this many bytes.
const max_alignment = 4096;

/// A block comment is a space, even inside a statement.
fn uncommented(a: A, text: []const u8, c: Comments) Error![]const u8 {
    if (mem.find(u8, text, "/*") == null) return text;
    var out: ArrayList(u8) = .empty;
    var quoted = false;
    var line = false;
    var begin: usize = 0;
    var i: usize = 0;
    while (i < text.len) : (i += 1) {
        if (text[i] == '\n') {
            line = false;
            begin = i + 1;
        } else if (text[i] == '"' and !line) quoted = !quoted;
        if (!quoted and !line) {
            if (mem.startsWith(u8, text[i..], "/*")) {
                const close = mem.findPos(u8, text, i + 2, "*/") orelse return error.UnknownInstruction;
                try out.append(a, ' ');
                i = close + 1;
                continue;
            }
            line = comment(text, begin, i, c);
            if (!line and mem.startsWith(u8, text[i..], c.separator)) begin = i + c.separator.len;
        }
        try out.append(a, text[i]);
    }
    return out.items;
}

/// Whether a comment to the end of the line starts at `i`, in a statement that starts at `begin`.
fn comment(s: []const u8, begin: usize, i: usize, c: Comments) bool {
    for (c.line) |mark| if (mem.startsWith(u8, s[i..], mark)) return true;
    // Where an instruction would start, `#` is one on every system.
    return s[i] == '#' and mem.trimStart(u8, s[@min(begin, i)..i], " \t\r").len == 0;
}

/// Cuts one statement off, without its comment.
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
        if (comment(s, 0, i, c)) {
            const end = mem.findScalarPos(u8, s, i, '\n') orelse s.len;
            rest.* = s[@min(end + 1, s.len)..];
            return s[0..i];
        }
        if (mem.startsWith(u8, s[i..], c.separator)) {
            rest.* = s[i + c.separator.len ..];
            return s[0..i];
        }
    }
    rest.* = s[s.len..];
    return s;
}

fn nameByte(c: u8) bool {
    return ascii.isAlphanumeric(c) or c == '_' or c == '.' or c == '$' or c == symbol_mark or c == target_mark;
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
        ']', ')', '}' => depth = math.sub(u32, depth, 1) catch return error.InvalidOperands,
        ',' => if (depth == 0) {
            if (n + 1 >= out.len) return error.InvalidOperands;
            out[n] = mem.trim(u8, args[start..i], blanks);
            n += 1;
            start = i + 1;
        },
        else => {},
    };
    out[n] = mem.trim(u8, args[start..], blanks);
    return out[0 .. n + 1];
}

/// The number after the mark of a symbol.
pub fn marked(s: []const u8, mark: u8) ?u32 {
    if (s.len < 2 or s[0] != mark) return null;
    return fmt.parseInt(u32, s[1..], 10) catch null;
}

pub fn isLabel(s: []const u8) bool {
    if (s.len == 0) return false;
    for (s) |c| if (!nameByte(c)) return false;
    if (!ascii.isDigit(s[0])) return s[0] != symbol_mark;
    for (s[0 .. s.len - 1]) |c| if (!ascii.isDigit(c)) return false;
    return s.len > 1 and (s[s.len - 1] == 'b' or s[s.len - 1] == 'f');
}

/// Every function has the same section here.
fn ofCode(section: []const u8) bool {
    return mem.startsWith(u8, section, ".text") or mem.startsWith(u8, section, "__TEXT,__text");
}

fn directive(o: *Output, name: []const u8, args: []const u8, target: anytype) Error!void {
    // They describe the text to a debugger or allow instructions that are always allowed here. `.alt_entry` keeps
    // a linker from parting the text at a label, which nothing here does.
    for ([_][]const u8{
        ".alt_entry", ".cfi_",           ".arch",                    ".cpu",
        ".loc",       ".file",           ".type",                    ".size",
        ".hidden",    ".private_extern", ".subsections_via_symbols",
    }) |prefix| {
        if (mem.startsWith(u8, name, prefix)) return;
    }
    if (mem.eql(u8, name, ".text")) {
        o.marked_stack = false;
        return if (o.inData()) error.UnknownInstruction;
    }
    if (mem.eql(u8, name, ".section")) {
        const note = mem.trimStart(u8, args, "\"");
        o.marked_stack = mem.startsWith(u8, note, ".note.GNU-stack") and !o.inData();
        if (o.marked_stack) return;
        return if (ofCode(args) and !o.inData()) {} else error.UnknownInstruction;
    }
    if (o.marked_stack) return error.UnknownInstruction;
    if (mem.eql(u8, name, ".pushsection")) return o.push(if (ofCode(args)) null else args);
    if (mem.eql(u8, name, ".popsection")) return o.pop();
    var buffer: [64][]const u8 = undefined;
    const list = try split(args, &buffer);
    if (mem.eql(u8, name, ".globl") or mem.eql(u8, name, ".global")) {
        // Inside a function, a name that others see would be a second entry.
        if (o.global == null) return error.UnknownInstruction;
        for (list) |x| try o.global.?.append(o.a, x);
        return;
    }
    if (mem.eql(u8, name, ".weak")) {
        if (o.global == null) return error.UnknownInstruction;
        for (list) |x| try o.weak.append(o.a, (try o.source(x)) orelse return error.UnknownLabel);
        return;
    }
    const Data = struct { []const u8, u8 };
    for ([_]Data{
        .{ ".byte", 1 },                      .{ ".short", 2 },
        .{ ".hword", 2 },                     .{ ".2byte", 2 },
        .{ ".word", @TypeOf(target.*).word }, .{ ".long", 4 },
        .{ ".int", 4 },                       .{ ".4byte", 4 },
        .{ ".inst", 4 },                      .{ ".quad", 8 },
        .{ ".xword", 8 },                     .{ ".8byte", 8 },
    }) |d| {
        if (mem.eql(u8, name, d[0])) {
            for (list) |x| {
                if (d[1] == 8 and o.inData()) {
                    if (marked(x, symbol_mark)) |n| {
                        try o.refs.append(o.a, .{ .at = o.here(), .symbol = n, .kind = .word });
                        try o.little(0, 8);
                        continue;
                    }
                }
                const v = try evaluate(x);
                const bits: u7 = @intCast(@as(u32, d[1]) * 8);
                if (v >= @as(i128, 1) << bits or v < -(@as(i128, 1) << (bits - 1))) return error.ImmediateRange;
                try o.little(v, d[1]);
            }
            return;
        }
    }
    for ([_][]const u8{ ".ascii", ".asciz", ".string" }) |known| {
        if (mem.eql(u8, name, known)) {
            if (args.len < 2 or
                args[0] != '"' or
                args[args.len - 1] != '"' or
                mem.findAny(u8, args[1 .. args.len - 1], "\\\"") != null)
            {
                return error.InvalidOperands;
            }
            try o.bytes.appendSlice(o.a, args[1 .. args.len - 1]);
            if (!mem.eql(u8, name, ".ascii")) try o.bytes.append(o.a, 0);
            return;
        }
    }
    for ([_][]const u8{ ".skip", ".space", ".zero" }) |known| {
        if (mem.eql(u8, name, known)) {
            if (list.len == 0 or list.len > 2) return error.InvalidOperands;
            const n = math.cast(u16, try evaluate(list[0])) orelse return error.ImmediateRange;
            const fill = math.cast(u8, if (list.len == 2) try evaluate(list[1]) else 0) orelse
                return error.ImmediateRange;
            return o.bytes.appendNTimes(o.a, fill, n);
        }
    }
    if (mem.eql(u8, name, ".p2align") or mem.eql(u8, name, ".balign") or mem.eql(u8, name, ".align")) {
        if (list.len == 0 or list.len > 3) return error.InvalidOperands;
        const nop = @TypeOf(target.*).nop;
        if (list.len > 1 and list[1].len != 0 and (nop.len != 1 or try evaluate(list[1]) != nop[0])) {
            return error.InvalidOperands;
        }
        const n = math.cast(u16, try evaluate(list[0])) orelse return error.ImmediateRange;
        const power = name[1] == 'p' or (name[1] == 'a' and @TypeOf(target.*).align_is_power);
        const size = if (power) @as(u32, 1) << (math.cast(u4, n) orelse return error.ImmediateRange) else n;
        if (size > max_alignment or (size != 0 and !math.isPowerOfTwo(size))) return error.ImmediateRange;
        if (size <= 1) return;
        // `.p2align 4,,10` does nothing if it would take more than ten bytes.
        if (list.len == 3) {
            const most = math.cast(u16, try evaluate(list[2])) orelse return error.ImmediateRange;
            if (mem.alignForward(u32, o.here(), size) - o.here() > most) return;
        }
        while (o.here() % (if (o.inData()) size else nop.len) != 0) try o.bytes.append(o.a, 0);
        while (o.here() % size != 0) try o.bytes.appendSlice(o.a, nop);
        return o.aligned.append(o.a, .{ .at = o.here(), .size = size });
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
        if (!mem.startsWith(u8, p.s[p.i..], mark)) return false;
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
                '+' => math.add(i128, left, right) catch return error.ImmediateRange,
                '-' => math.sub(i128, left, right) catch return error.ImmediateRange,
                '*' => math.mul(i128, left, right) catch return error.ImmediateRange,
                '/', '%' => if (right == 0)
                    return error.InvalidExpression
                else if (op[0] == '/')
                    @divTrunc(left, right)
                else
                    @rem(left, right),
                '<' => math.shlExact(i128, left, math.cast(u7, right) orelse return error.ImmediateRange) catch
                    return error.ImmediateRange,
                else => left >> (math.cast(u7, right) orelse return error.ImmediateRange),
            };
        }
    }

    /// Whether one of these binary operators stands in the same parentheses.
    fn beside(p: *const Expression, ops: []const u8) bool {
        var depth: i32 = 0;
        var value = false;
        for (p.s[p.group..]) |c| {
            if (depth == 0 and value and mem.findScalar(u8, ops, c) != null) return true;
            switch (c) {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if (depth < 0) return false;
                },
                ' ', '\t' => continue,
                else => {},
            }
            value = c == ')' or ascii.isAlphanumeric(c);
        }
        return false;
    }

    fn unary(p: *Expression) Error!i128 {
        if (p.depth == 32) return error.InvalidExpression;
        p.depth += 1;
        defer p.depth -= 1;
        if (p.eat("-")) return math.negate(try p.unary()) catch error.ImmediateRange;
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
        while (p.i < p.s.len and ascii.isAlphanumeric(p.s[p.i])) p.i += 1;
        const digits = p.s[from..p.i];
        if (digits.len == 0 or !ascii.isDigit(digits[0])) return error.InvalidExpression;
        if (digits.len > 1 and digits[0] == '0' and ascii.isDigit(digits[1])) {
            return fmt.parseInt(i128, digits, 8) catch error.InvalidExpression;
        }
        const hex = digits.len > 1 and (digits[digits.len - 1] | 0x20) == 'h' and digits[1] != 'x';
        if (hex) return fmt.parseInt(i128, digits[0 .. digits.len - 1], 16) catch error.InvalidExpression;
        return fmt.parseInt(i128, digits, 0) catch error.InvalidExpression;
    }
};

/// Compares with a table of lines `<hex> <text>`. Tests of the instruction sets use it.
pub fn agree(comptime Target: type, comments: Comments, table: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var wrong: u32 = 0;
    var lines = mem.tokenizeScalar(u8, table, '\n');
    while (lines.next()) |line| {
        const cut = mem.findScalar(u8, line, ' ').?;
        var o: Output = .{ .a = arena.allocator() };
        var target: Target = .{};
        assemble(&o, line[cut + 1 ..], comments, &target) catch |err| {
            std.debug.print("{t}: {s}\n", .{ err, line });
            wrong += 1;
            continue;
        };
        const hex = try fmt.allocPrint(arena.allocator(), "{x}", .{o.bytes.items});
        if (mem.eql(u8, hex, line[0..cut])) continue;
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
    for ([_][]const u8{
        "",      "x",  "1 +", "1 | 2 + 3", "1 << 2 + 1", "2 + 3 << 1", "1 | 2 & 3", "(1",
        "1 / 0", "0x",
    }) |bad| {
        try t.expectError(error.InvalidExpression, evaluate(bad));
    }
}

test "codegen.assembler statements, labels and data" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const Bytes = struct {
        const word = 4;
        const align_is_power = true;
        const nop = "\x90";
        const last: []const []const u8 = &.{"jump"};

        fn instruction(_: *@This(), o: *Output, name: []const u8, args: []const u8) Error!void {
            if (!mem.eql(u8, name, "jump")) return error.UnknownInstruction;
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
    try assemble(
        &o,
        "# x9\n2: JUMP 2f ; .byte 1, 2 // no\n # /* no\n jump 2b\n2: jump /* x\n */ out; .cfi_endproc\nout: .asciz \"ab\"",
        .{ .line = &.{"//"} },
        &target,
    );
    try o.finish();
    try t.expectEqualSlices(u8, &.{ 0xee, 4, 1, 2, 0xee, 0xfa, 0xee, 0, 'a', 'b', 0 }, o.bytes.items);
    var bad: Output = .{ .a = arena.allocator() };
    try t.expectError(error.UnknownInstruction, assemble(&bad, "jump 1f\n walk 3", .{ .line = &.{"//"} }, &target));
    try t.expectEqualStrings("walk 3", bad.fault);
    bad = .{ .a = arena.allocator() };
    try assemble(&bad, "jump away", .{ .line = &.{} }, &target);
    try t.expectError(error.UnknownLabel, bad.finish());
    // The mark of the stack is a section with nothing in it.
    bad = .{ .a = arena.allocator() };
    try assemble(
        &bad,
        ".section .note.GNU-stack,\"\",%progbits\n.text\n.p2align 6\n.p2align 5,,7",
        .{ .line = &.{} },
        &target,
    );
    try t.expectEqual(64, bad.alignment(0, 1));
    for ([_][]const u8{ "jump 1f", "x:", ".byte 1" }) |text| {
        bad = .{ .a = arena.allocator() };
        try t.expectError(
            error.UnknownInstruction,
            assemble(
                &bad,
                try mem.concat(arena.allocator(), u8, &.{ ".section .note.GNU-stack,\"\",@progbits\n", text }),
                .{ .line = &.{} },
                &target,
            ),
        );
    }
}
