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
const assert = std.debug.assert;
const heap = std.heap;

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

/// DWARF Call Frame Instruction opcodes (code alignment factor 1, data alignment factor -8).
pub const CfaOp = struct {
    pub const nop: u8 = 0x00;
    pub const advance_loc1: u8 = 0x02;
    pub const advance_loc2: u8 = 0x03;
    pub const advance_loc4: u8 = 0x04;
    pub const offset_extended: u8 = 0x05;
    pub const restore_extended: u8 = 0x06;
    pub const undefined_reg: u8 = 0x07;
    pub const same_value: u8 = 0x08;
    pub const register: u8 = 0x09;
    pub const remember_state: u8 = 0x0a;
    pub const restore_state: u8 = 0x0b;
    pub const def_cfa: u8 = 0x0c;
    pub const def_cfa_register: u8 = 0x0d;
    pub const def_cfa_offset: u8 = 0x0e;
    pub const offset_extended_sf: u8 = 0x11;
    pub const def_cfa_sf: u8 = 0x12;
    pub const def_cfa_offset_sf: u8 = 0x13;
    pub const val_offset: u8 = 0x14;
    pub const val_offset_sf: u8 = 0x15;
    pub const negate_ra_state: u8 = 0x2d;
    pub const advance_loc: u8 = 0x40;
    pub const offset: u8 = 0x80;
    pub const restore: u8 = 0xc0;
};

/// One `.cfi_startproc` ... `.cfi_endproc` procedure in `Output.bytes`.
pub const Cfi = struct {
    start: u32,
    end: u32,
    simple: bool = false,
    cfa: []const u8,
};

/// What every encoder writes to.
pub const Output = struct {
    a: A,
    bytes: ArrayList(u8) = .empty,
    refs: ArrayList(Ref) = .empty,
    fixes: ArrayList(Fix) = .empty,
    labels: ArrayList(Label) = .empty,
    aligned: ArrayList(Aligned) = .empty,
    cfi: ArrayList(Cfi) = .empty,
    cfi_open: ?OpenCfi = null,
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
    const OpenCfi = struct {
        const Saved = struct { cfa_offset: i64, has_cfa: bool };
        start: u32,
        loc: u32,
        simple: bool,
        has_cfa: bool,
        cfa_offset: i64,
        cfa: ArrayList(u8) = .empty,
        saved: [64]Saved = undefined,
        saved_len: u8 = 0,
    };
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
        // Each global label starts an independent function; a CFI procedure cannot span across a cut.
        for (o.cfi.items) |proc| {
            for (o.parts.items) |p| {
                if (proc.start < p.start and proc.end > p.start) {
                    o.fault = p.names.items[0];
                    return error.FallsIntoLabel;
                }
            }
        }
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
        if (o.cfi_open != null) return error.InvalidOperands;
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
    if (mem.startsWith(u8, name, ".cfi_")) return cfiDirective(o, name, args, target);
    // They describe the text to a debugger or allow instructions that are always allowed here. `.alt_entry` keeps
    // a linker from parting the text at a label, which nothing here does.
    for ([_][]const u8{
        ".alt_entry",      ".arch",                    ".cpu",  ".loc",
        ".file",           ".type",                    ".size", ".hidden",
        ".private_extern", ".subsections_via_symbols",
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

fn appendUleb(a: A, out: *ArrayList(u8), value: u64) Error!void {
    var rest = value;
    while (rest >= 0x80) : (rest >>= 7) try out.append(a, @as(u8, @truncate(rest)) | 0x80);
    try out.append(a, @intCast(rest));
}

fn appendSleb(a: A, out: *ArrayList(u8), value: i64) Error!void {
    var rest = value;
    // Each step shifts 7 bits toward 0 or -1; terminates in at most 10 iterations for i64.
    for (0..10) |_| {
        const byte: u8 = @truncate(@as(u64, @bitCast(rest)) & 0x7f);
        rest >>= 7;
        const sign_bit = (byte & 0x40) != 0;
        if ((rest == 0 and !sign_bit) or (rest == -1 and sign_bit)) {
            try out.append(a, byte);
            return;
        }
        try out.append(a, byte | 0x80);
    }
    unreachable;
}

fn cfiAdvance(a: A, proc: *Output.OpenCfi, here: u32) Error!void {
    assert(here >= proc.loc);
    const delta = here - proc.loc;
    if (delta == 0) return;
    proc.loc = here;
    if (delta < 64) {
        try proc.cfa.append(a, CfaOp.advance_loc | @as(u8, @intCast(delta)));
    } else if (delta <= math.maxInt(u8)) {
        try proc.cfa.appendSlice(a, &.{ CfaOp.advance_loc1, @intCast(delta) });
    } else if (delta <= math.maxInt(u16)) {
        var buf: [3]u8 = undefined;
        buf[0] = CfaOp.advance_loc2;
        mem.writeInt(u16, buf[1..3], @intCast(delta), .little);
        try proc.cfa.appendSlice(a, &buf);
    } else {
        var buf: [5]u8 = undefined;
        buf[0] = CfaOp.advance_loc4;
        mem.writeInt(u32, buf[1..5], delta, .little);
        try proc.cfa.appendSlice(a, &buf);
    }
}

fn cfiRegister(target: anytype, raw: []const u8) Error!u16 {
    const trimmed = mem.trim(u8, raw, blanks);
    if (trimmed.len == 0) return error.InvalidOperands;
    if (ascii.isDigit(trimmed[0])) {
        return math.cast(u16, try evaluate(trimmed)) orelse error.ImmediateRange;
    }
    if (@hasDecl(@TypeOf(target.*), "dwarfRegister")) {
        var buf: [16]u8 = undefined;
        if (trimmed.len <= buf.len) {
            const low = ascii.lowerString(&buf, trimmed);
            if (@TypeOf(target.*).dwarfRegister(low)) |reg| return reg;
        }
    }
    return error.InvalidOperands;
}

fn cfiEmitDefCfa(a: A, out: *ArrayList(u8), reg: u16, offset: i64) Error!void {
    if (offset >= 0) {
        try out.append(a, CfaOp.def_cfa);
        try appendUleb(a, out, reg);
        try appendUleb(a, out, @intCast(offset));
    } else {
        assert(@rem(offset, 8) == 0);
        try out.append(a, CfaOp.def_cfa_sf);
        try appendUleb(a, out, reg);
        try appendSleb(a, out, @divExact(offset, -8));
    }
}

fn cfiEmitDefCfaOffset(a: A, out: *ArrayList(u8), offset: i64) Error!void {
    if (offset >= 0) {
        try out.append(a, CfaOp.def_cfa_offset);
        try appendUleb(a, out, @intCast(offset));
    } else {
        assert(@rem(offset, 8) == 0);
        try out.append(a, CfaOp.def_cfa_offset_sf);
        try appendSleb(a, out, @divExact(offset, -8));
    }
}

fn cfiEmitOffset(a: A, out: *ArrayList(u8), reg: u16, offset: i64) Error!void {
    assert(@rem(offset, 8) == 0);
    // Data alignment factor is -8, so `offset = factored * (-8)`.
    const factored = @divExact(offset, -8);
    if (factored >= 0) {
        if (reg < 64) {
            try out.append(a, CfaOp.offset | @as(u8, @intCast(reg)));
        } else {
            try out.append(a, CfaOp.offset_extended);
            try appendUleb(a, out, reg);
        }
        try appendUleb(a, out, @intCast(factored));
    } else {
        try out.append(a, CfaOp.offset_extended_sf);
        try appendUleb(a, out, reg);
        try appendSleb(a, out, factored);
    }
}

fn cfiEmitValOffset(a: A, out: *ArrayList(u8), reg: u16, offset: i64) Error!void {
    assert(@rem(offset, 8) == 0);
    const factored = @divExact(offset, -8);
    if (factored >= 0) {
        try out.append(a, CfaOp.val_offset);
        try appendUleb(a, out, reg);
        try appendUleb(a, out, @intCast(factored));
    } else {
        try out.append(a, CfaOp.val_offset_sf);
        try appendUleb(a, out, reg);
        try appendSleb(a, out, factored);
    }
}

fn cfiDirective(o: *Output, name: []const u8, args: []const u8, target: anytype) Error!void {
    if (mem.eql(u8, name, ".cfi_sections")) return;
    if (o.inData() or o.marked_stack) {
        if (o.cfi_open != null or mem.eql(u8, name, ".cfi_startproc")) return error.UnknownInstruction;
        return;
    }
    if (mem.eql(u8, name, ".cfi_startproc")) {
        if (o.cfi_open != null) return error.InvalidOperands;
        const simple = if (args.len == 0)
            false
        else if (ascii.eqlIgnoreCase(args, "simple"))
            true
        else
            return error.InvalidOperands;
        const has_abi = @hasDecl(@TypeOf(target.*), "cfa_reg") and @hasDecl(@TypeOf(target.*), "cfa_offset");
        const init_offset: i64 = if (!simple and has_abi) @TypeOf(target.*).cfa_offset else 0;
        var open: Output.OpenCfi = .{
            .start = o.here(),
            .loc = o.here(),
            .simple = simple,
            .has_cfa = !simple and has_abi,
            .cfa_offset = init_offset,
        };
        if (!simple and has_abi) try cfiEmitDefCfa(o.a, &open.cfa, @TypeOf(target.*).cfa_reg, init_offset);
        o.cfi_open = open;
        return;
    }
    if (mem.eql(u8, name, ".cfi_endproc")) {
        // Ignore a bare `.cfi_endproc` outside an active procedure.
        const open = o.cfi_open orelse return;
        if (args.len != 0) return error.InvalidOperands;
        o.cfi_open = null;
        const end = o.here();
        if (end > open.start) {
            try o.cfi.append(o.a, .{
                .start = open.start,
                .end = end,
                .simple = open.simple,
                .cfa = open.cfa.items,
            });
        }
        return;
    }
    const proc = &(o.cfi_open orelse return);
    try cfiRule(o, proc, name, args, target);
}

const CfiKind = enum {
    def_cfa,
    def_cfa_register,
    def_cfa_offset,
    adjust_cfa_offset,
    offset,
    rel_offset,
    val_offset,
    restore,
    same_value,
    undefined_reg,
    register,
    remember_state,
    restore_state,
    negate_ra_state,
    escape,
};

fn classifyCfi(name: []const u8) ?CfiKind {
    const known = [_]struct { []const u8, CfiKind }{
        .{ ".cfi_def_cfa", .def_cfa },
        .{ ".cfi_def_cfa_register", .def_cfa_register },
        .{ ".cfi_def_cfa_offset", .def_cfa_offset },
        .{ ".cfi_adjust_cfa_offset", .adjust_cfa_offset },
        .{ ".cfi_offset", .offset },
        .{ ".cfi_rel_offset", .rel_offset },
        .{ ".cfi_val_offset", .val_offset },
        .{ ".cfi_restore", .restore },
        .{ ".cfi_same_value", .same_value },
        .{ ".cfi_undefined", .undefined_reg },
        .{ ".cfi_register", .register },
        .{ ".cfi_remember_state", .remember_state },
        .{ ".cfi_restore_state", .restore_state },
        .{ ".cfi_negate_ra_state", .negate_ra_state },
        .{ ".cfi_escape", .escape },
    };
    for (known) |row| if (mem.eql(u8, name, row[0])) return row[1];
    return null;
}

fn cfiRule(o: *Output, proc: *Output.OpenCfi, name: []const u8, args: []const u8, target: anytype) Error!void {
    const kind = classifyCfi(name) orelse return error.UnknownInstruction;
    var buffer: [64][]const u8 = undefined;
    const list = try split(args, &buffer);
    switch (kind) {
        .def_cfa, .def_cfa_register, .def_cfa_offset, .adjust_cfa_offset => try cfiCfaRule(o, proc, kind, list, target),
        .offset, .rel_offset, .val_offset => try cfiOffsetRule(o, proc, kind, list, target),
        .restore, .same_value, .undefined_reg, .register => try cfiRegRule(o, proc, kind, list, target),
        .remember_state, .restore_state, .negate_ra_state, .escape => try cfiStateRule(o, proc, kind, list, target),
    }
}

fn cfiCfaRule(o: *Output, proc: *Output.OpenCfi, kind: CfiKind, list: []const []const u8, target: anytype) Error!void {
    switch (kind) {
        .def_cfa => {
            if (list.len != 2) return error.InvalidOperands;
            const reg = try cfiRegister(target, list[0]);
            const offset = math.cast(i64, try evaluate(list[1])) orelse return error.ImmediateRange;
            if (offset < 0 and @rem(offset, 8) != 0) return error.ImmediateRange;
            try cfiAdvance(o.a, proc, o.here());
            try cfiEmitDefCfa(o.a, &proc.cfa, reg, offset);
            proc.has_cfa = true;
            proc.cfa_offset = offset;
        },
        .def_cfa_register => {
            if (list.len != 1 or !proc.has_cfa) return error.InvalidOperands;
            const reg = try cfiRegister(target, list[0]);
            try cfiAdvance(o.a, proc, o.here());
            try proc.cfa.append(o.a, CfaOp.def_cfa_register);
            try appendUleb(o.a, &proc.cfa, reg);
        },
        .def_cfa_offset, .adjust_cfa_offset => {
            if (list.len != 1 or !proc.has_cfa) return error.InvalidOperands;
            const v = math.cast(i64, try evaluate(list[0])) orelse return error.ImmediateRange;
            const offset = if (kind == .adjust_cfa_offset)
                math.add(i64, proc.cfa_offset, v) catch return error.ImmediateRange
            else
                v;
            if (offset < 0 and @rem(offset, 8) != 0) return error.ImmediateRange;
            try cfiAdvance(o.a, proc, o.here());
            try cfiEmitDefCfaOffset(o.a, &proc.cfa, offset);
            proc.cfa_offset = offset;
        },
        else => unreachable,
    }
}

fn cfiOffsetRule(
    o: *Output,
    proc: *Output.OpenCfi,
    kind: CfiKind,
    list: []const []const u8,
    target: anytype,
) Error!void {
    if (list.len != 2) return error.InvalidOperands;
    if (kind == .rel_offset and !proc.has_cfa) return error.InvalidOperands;
    const reg = try cfiRegister(target, list[0]);
    const raw = math.cast(i64, try evaluate(list[1])) orelse return error.ImmediateRange;
    const offset = if (kind == .rel_offset)
        math.sub(i64, raw, proc.cfa_offset) catch return error.ImmediateRange
    else
        raw;
    if (@rem(offset, 8) != 0) return error.ImmediateRange;
    try cfiAdvance(o.a, proc, o.here());
    if (kind == .val_offset) {
        try cfiEmitValOffset(o.a, &proc.cfa, reg, offset);
    } else {
        try cfiEmitOffset(o.a, &proc.cfa, reg, offset);
    }
}

fn cfiRegRule(o: *Output, proc: *Output.OpenCfi, kind: CfiKind, list: []const []const u8, target: anytype) Error!void {
    switch (kind) {
        .restore => {
            if (list.len != 1) return error.InvalidOperands;
            const reg = try cfiRegister(target, list[0]);
            try cfiAdvance(o.a, proc, o.here());
            if (reg < 64) {
                try proc.cfa.append(o.a, CfaOp.restore | @as(u8, @intCast(reg)));
            } else {
                try proc.cfa.append(o.a, CfaOp.restore_extended);
                try appendUleb(o.a, &proc.cfa, reg);
            }
        },
        .same_value, .undefined_reg => {
            if (list.len != 1) return error.InvalidOperands;
            const reg = try cfiRegister(target, list[0]);
            try cfiAdvance(o.a, proc, o.here());
            try proc.cfa.append(o.a, if (kind == .same_value) CfaOp.same_value else CfaOp.undefined_reg);
            try appendUleb(o.a, &proc.cfa, reg);
        },
        .register => {
            if (list.len != 2) return error.InvalidOperands;
            const reg1 = try cfiRegister(target, list[0]);
            const reg2 = try cfiRegister(target, list[1]);
            try cfiAdvance(o.a, proc, o.here());
            try proc.cfa.append(o.a, CfaOp.register);
            try appendUleb(o.a, &proc.cfa, reg1);
            try appendUleb(o.a, &proc.cfa, reg2);
        },
        else => unreachable,
    }
}

fn cfiStateRule(
    o: *Output,
    proc: *Output.OpenCfi,
    kind: CfiKind,
    list: []const []const u8,
    target: anytype,
) Error!void {
    switch (kind) {
        .remember_state => {
            if (list.len != 0) return error.InvalidOperands;
            if (proc.saved_len >= proc.saved.len) return error.ImmediateRange;
            try cfiAdvance(o.a, proc, o.here());
            proc.saved[proc.saved_len] = .{ .cfa_offset = proc.cfa_offset, .has_cfa = proc.has_cfa };
            proc.saved_len += 1;
            try proc.cfa.append(o.a, CfaOp.remember_state);
        },
        .restore_state => {
            if (list.len != 0 or proc.saved_len == 0) return error.InvalidOperands;
            try cfiAdvance(o.a, proc, o.here());
            proc.saved_len -= 1;
            proc.cfa_offset = proc.saved[proc.saved_len].cfa_offset;
            proc.has_cfa = proc.saved[proc.saved_len].has_cfa;
            try proc.cfa.append(o.a, CfaOp.restore_state);
        },
        .negate_ra_state => {
            if (!@hasDecl(@TypeOf(target.*), "has_negate_ra_state")) return error.UnknownInstruction;
            if (list.len != 0) return error.InvalidOperands;
            try cfiAdvance(o.a, proc, o.here());
            try proc.cfa.append(o.a, CfaOp.negate_ra_state);
        },
        .escape => {
            if (list.len == 0) return error.InvalidOperands;
            var raw: [64]u8 = undefined;
            for (list, 0..) |item, i| {
                raw[i] = math.cast(u8, try evaluate(item)) orelse return error.ImmediateRange;
            }
            try cfiAdvance(o.a, proc, o.here());
            try proc.cfa.appendSlice(o.a, raw[0..list.len]);
            // An escaped CFA-defining opcode invalidates our tracked scalar offset.
            switch (raw[0]) {
                CfaOp.def_cfa, CfaOp.def_cfa_offset, CfaOp.def_cfa_sf, CfaOp.def_cfa_offset_sf, 0x0f => {
                    proc.has_cfa = false;
                },
                else => {},
            }
        },
        else => unreachable,
    }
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
    var arena = heap.ArenaAllocator.init(std.testing.allocator);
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
    var arena = heap.ArenaAllocator.init(t.allocator);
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

test "codegen.assembler CFI encodes x86-64 Intel, AT&T and multi-proc directives" {
    const t = std.testing;
    const x86 = @import("x86_64/asm.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Standard x86-64 Intel prologue/epilogue with CFA register change, offsets, and restores.
    {
        var target: x86.Target = .{};
        var o: Output = .{ .a = a };
        try assemble(
            &o,
            \\.cfi_startproc
            \\push rbp
            \\.cfi_def_cfa_offset 16
            \\.cfi_offset rbp, -16
            \\mov rbp, rsp
            \\.cfi_def_cfa_register rbp
            \\push r12
            \\.cfi_offset r12, -24
            \\pop r12
            \\.cfi_restore r12
            \\pop rbp
            \\.cfi_def_cfa rsp, 8
            \\.cfi_restore rbp
            \\ret
            \\.cfi_endproc
        ,
            x86.Target.comments,
            &target,
        );
        try o.finish();
        try t.expectEqual(1, o.cfi.items.len);
        const proc = o.cfi.items[0];
        try t.expectEqual(0, proc.start);
        try t.expectEqual(o.here(), proc.end);
        try t.expect(!proc.simple);
        // push rbp (1), mov rbp, rsp (3), push r12 (2), pop r12 (2), pop rbp (1), ret (1) -> 10 bytes.
        try t.expectEqual(10, proc.end);
        try t.expectEqualSlices(u8, &.{
            CfaOp.def_cfa, 7, 8, // initial rsp + 8
            CfaOp.advance_loc | 1, // after push rbp
            CfaOp.def_cfa_offset,
            16,
            CfaOp.offset | 6, 2, // rbp at CFA - 16
            CfaOp.advance_loc | 3, // after mov rbp, rsp
            CfaOp.def_cfa_register, 6, // rbp
            CfaOp.advance_loc | 2, // after push r12
            CfaOp.offset | 12, 3, // r12 at CFA - 24
            CfaOp.advance_loc | 2, // after pop r12
            CfaOp.restore | 12,
            CfaOp.advance_loc | 1, // after pop rbp
            CfaOp.def_cfa,     7, 8, // rsp + 8
            CfaOp.restore | 6,
        }, proc.cfa);
    }

    // AT&T syntax (`%` prefix), DWARF rdx=1 / rcx=2, adjust_cfa_offset, rel_offset,
    // remember/restore_state, same_value, undefined, positive factored offset, advance_loc1/2,
    // simple CIE, numeric registers, escape, and ignored metadata.
    {
        var target: x86.Target = .{ .att = true };
        var o: Output = .{ .a = a };
        try assemble(
            &o,
            \\.cfi_sections .eh_frame
            \\.cfi_startproc
            \\subq $8, %rsp
            \\.cfi_adjust_cfa_offset 8
            \\.cfi_rel_offset %rdx, 0
            \\.cfi_offset %rcx, 16
            \\.cfi_offset %fs, 1024
            \\.cfi_val_offset %rsi, -16
            \\.cfi_offset %xmm0, -24
            \\.cfi_remember_state
            \\addq $8, %rsp
            \\.cfi_adjust_cfa_offset -8
            \\retq
            \\.cfi_restore_state
            \\.cfi_adjust_cfa_offset 8
            \\.cfi_same_value %rbx
            \\.cfi_undefined %rip
            \\.cfi_escape 0x00, 0x00
            \\.space 70, 0x90
            \\.cfi_restore 17
            \\.space 300, 0x90
            \\.cfi_def_cfa_offset -16
            \\.cfi_def_cfa %rsp, -24
            \\.space 40000, 0x90
            \\.space 30000, 0x90
            \\.cfi_def_cfa_offset 16
            \\retq
            \\.cfi_endproc
            \\.cfi_startproc simple
            \\.cfi_def_cfa 7, 0
            \\retq
            \\.cfi_endproc
        ,
            x86.Target.comments,
            &target,
        );
        try o.finish();
        try t.expectEqual(2, o.cfi.items.len);
        const first = o.cfi.items[0];
        try t.expect(!first.simple);
        try t.expectEqualSlices(u8, &.{
            CfaOp.def_cfa, 7, 8,
            CfaOp.advance_loc | 4, // subq $8, %rsp (4 bytes)
            CfaOp.def_cfa_offset, 16, // 8 + 8
            CfaOp.offset | 1, 2, // rdx=1 at rel 0 -> CFA - 16
            CfaOp.offset_extended_sf, 2, 0x7e, // rcx=2 at CFA + 16 -> factored -2 (SLEB 0x7e)
            CfaOp.offset_extended_sf, 54, 0x80, 0x7f, // fs=54 at CFA + 1024 -> factored -128 (2-byte SLEB)
            CfaOp.val_offset, 4, 2, // rsi=4 val_offset CFA - 16
            CfaOp.offset | 17,    3, // xmm0=17 at CFA - 24
            CfaOp.remember_state,
            CfaOp.advance_loc | 4, // addq $8, %rsp (4 bytes)
            CfaOp.def_cfa_offset, 8, // 16 - 8
            CfaOp.advance_loc | 1, // retq (1 byte)
            CfaOp.restore_state, // cfa_offset restored to 16
            CfaOp.def_cfa_offset, 24, // 16 + 8
            CfaOp.same_value, 3, // rbx=3
            CfaOp.undefined_reg, 16, // rip=16
            0x00,               0x00, // .cfi_escape
            CfaOp.advance_loc1, 70,
            CfaOp.restore | 17,
            CfaOp.advance_loc2, 0x2c, 0x01, // 300 LE
            CfaOp.def_cfa_offset_sf, 2, // -16 / -8 = +2
            CfaOp.def_cfa_sf, 7, 3, // -24 / -8 = +3
            CfaOp.advance_loc4,   0x70, 0x11, 0x01, 0x00, // 70000 LE
            CfaOp.def_cfa_offset, 16,
        }, first.cfa);

        const second = o.cfi.items[1];
        try t.expect(second.simple);
        try t.expectEqual(first.end, second.start);
        try t.expectEqual(first.end + 1, second.end);
        try t.expectEqualSlices(u8, &.{ CfaOp.def_cfa, 7, 0 }, second.cfa);
    }

    // Temporary `.pushsection` data inside an open CFI proc suspends text CFI cleanly; multi-global cuts validate.
    {
        var target: x86.Target = .{};
        var o: Output = .{ .a = a, .global = .empty };
        try assemble(
            &o,
            \\.globl f1, f2
            \\f1:
            \\.cfi_startproc
            \\.pushsection .rodata
            \\.quad 7
            \\.popsection
            \\ret
            \\.cfi_endproc
            \\f2:
            \\.cfi_startproc
            \\ret
            \\.cfi_endproc
        ,
            x86.Target.comments,
            &target,
        );
        try o.finish();
        try t.expectEqual(2, o.parts.items.len);
        try t.expectEqual(2, o.cfi.items.len);
        try t.expectEqual(1, o.data.items.len);
        try t.expectEqual(o.parts.items[0].start, o.cfi.items[0].start);
        try t.expectEqual(o.parts.items[1].start, o.cfi.items[1].start);

        var span: Output = .{ .a = a, .global = .empty };
        try assemble(
            &span,
            ".globl a, b\na:\n.cfi_startproc\nret\nb:\nret\n.cfi_endproc",
            x86.Target.comments,
            &target,
        );
        try t.expectError(error.FallsIntoLabel, span.finish());
    }

    // Error cases: nested startproc, simple without CFA, unsupported semantics-altering directive,
    // unaligned offset, unmatched restore_state, bad reg, CFI in .note.GNU-stack, unclosed startproc.
    for ([_]struct { []const u8, Error }{
        .{ ".cfi_startproc\n.cfi_startproc\nret\n.cfi_endproc", error.InvalidOperands },
        .{ ".cfi_startproc simple\n.cfi_def_cfa_offset 16\nret\n.cfi_endproc", error.InvalidOperands },
        .{ ".cfi_startproc\n.cfi_signal_frame\nret\n.cfi_endproc", error.UnknownInstruction },
        .{ ".cfi_startproc\n.cfi_negate_ra_state\nret\n.cfi_endproc", error.UnknownInstruction },
        .{ ".cfi_startproc\n.cfi_escape 0x0e, 16\n.cfi_adjust_cfa_offset 8\nret\n.cfi_endproc", error.InvalidOperands },
        .{ ".cfi_startproc\n.cfi_offset rbp, -12\nret\n.cfi_endproc", error.ImmediateRange },
        .{ ".cfi_startproc\n.cfi_restore_state\nret\n.cfi_endproc", error.InvalidOperands },
        .{ ".cfi_startproc\n.cfi_offset nope, -8\nret\n.cfi_endproc", error.InvalidOperands },
        .{ ".cfi_startproc\n.section .note.GNU-stack,\"\",@progbits\n.cfi_endproc", error.UnknownInstruction },
    }) |bad| {
        var target: x86.Target = .{};
        var o: Output = .{ .a = a };
        try t.expectError(bad[1], assemble(&o, bad[0], x86.Target.comments, &target));
    }
    {
        var target: x86.Target = .{};
        var o: Output = .{ .a = a };
        try assemble(&o, ".cfi_startproc\nret", x86.Target.comments, &target);
        try t.expectError(error.InvalidOperands, o.finish());
    }
}

test "codegen.assembler CFI encodes AArch64 directives and extended vector registers" {
    const t = std.testing;
    const arm = @import("aarch64/asm.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var target: arm.Target = .{};
    var o: Output = .{ .a = a };
    try assemble(
        &o,
        \\.cfi_startproc
        \\stp x29, x30, [sp, #-32]!
        \\.cfi_def_cfa_offset 32
        \\.cfi_offset x29, -32
        \\.cfi_offset x30, -24
        \\.cfi_negate_ra_state
        \\str d8, [sp, #16]
        \\.cfi_offset d8, -16
        \\mov x29, sp
        \\.cfi_def_cfa_register x29
        \\ldr d8, [sp, #16]
        \\.cfi_restore d8
        \\ldp x29, x30, [sp], #32
        \\.cfi_def_cfa sp, 0
        \\.cfi_restore lr
        \\.cfi_restore fp
        \\ret
        \\.cfi_endproc
    ,
        arm.Target.comments,
        &target,
    );
    try o.finish();
    try t.expectEqual(1, o.cfi.items.len);
    const proc = o.cfi.items[0];
    try t.expectEqual(0, proc.start);
    try t.expectEqual(24, proc.end);
    try t.expect(!proc.simple);
    try t.expectEqualSlices(u8, &.{
        CfaOp.def_cfa, 31, 0, // initial sp + 0
        CfaOp.advance_loc | 4, // stp
        CfaOp.def_cfa_offset,
        32,
        CfaOp.offset | 29, 4, // x29 at CFA - 32
        CfaOp.offset | 30,     3, // x30 at CFA - 24
        CfaOp.negate_ra_state,
        CfaOp.advance_loc | 4, // str d8
        CfaOp.offset_extended, 72, 2, // d8 = 64 + 8 = 72 at CFA - 16
        CfaOp.advance_loc | 4, // mov x29, sp
        CfaOp.def_cfa_register,
        29,
        CfaOp.advance_loc | 4, // ldr d8
        CfaOp.restore_extended,
        72,
        CfaOp.advance_loc | 4, // ldp
        CfaOp.def_cfa,      31,                 0, // sp + 0
        CfaOp.restore | 30, CfaOp.restore | 29,
    }, proc.cfa);

    // xzr and malformed leading-dot names are rejected without panicking.
    for ([_][]const u8{ "xzr", ".bad" }) |reg| {
        var bad: Output = .{ .a = a };
        try t.expectError(
            error.InvalidOperands,
            assemble(
                &bad,
                try fmt.allocPrint(a, ".cfi_startproc\n.cfi_offset {s}, -8\nret\n.cfi_endproc", .{reg}),
                arm.Target.comments,
                &target,
            ),
        );
    }
}
