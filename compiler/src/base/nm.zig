//! `nm` of a Mach-O object of 64 bits, the only kind that the C compiler here writes for the host.
const std = @import("std");
const tool = @import("tool.zig");
const macho = std.macho;
const S = tool.S;

const Symbol = struct { name: S, value: u64, kind: u8, defined: bool };

pub fn run(t: *tool.Tool) tool.Error!u8 {
    var all = false;
    var outer = false;
    var only: ?bool = null;
    var plain = false;
    var sorted = true;
    var code: u8 = 0;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |x| switch (x) {
        'a' => all = true,
        'g' => outer = true,
        'u' => only = false,
        'U' => only = true,
        'j' => plain = true,
        'p' => sorted = false,
        // `nm -B --help`: libtool looks for what no nm of macOS says.
        '-' => {
            t.say("illegal option -- -", .{});
            return 1;
        },
        // Libtool looks for GNU here, which the nm of macOS says too.
        'V' => {
            try t.out.add(t.a, "nm of blaze, compatible with GNU nm\n");
            return 0;
        },
        // The form that it has anyway.
        'B' => {},
        else => return t.unsupported("the option -{c}", .{x}),
    };
    const names = l.left();
    if (names.len == 0) return error.Usage;
    for (names) |file| {
        const text = try t.read(file) orelse return 1;
        // A configure script reads from these words that the options are known.
        if (text.len == 0) {
            t.say("error: {s}: The file was not recognized as a valid object file", .{file});
            code = 1;
            continue;
        }
        if (names.len > 1) try t.out.print(t.a, "\n{s}:\n", .{file});
        const symbols = try read(t, file, text, all, outer);
        if (sorted) std.mem.sort(Symbol, symbols, {}, struct {
            fn less(_: void, x: Symbol, y: Symbol) bool {
                return std.mem.lessThan(u8, x.name, y.name);
            }
        }.less);
        for (symbols) |s| {
            if (only) |o| if (s.defined != o) continue;
            if (plain or only == false) {
                try t.out.print(t.a, "{s}\n", .{s.name});
            } else if (s.defined) {
                try t.out.print(t.a, "{x:0>16} {c} {s}\n", .{ s.value, s.kind, s.name });
            } else try t.out.print(t.a, "{s: >16} {c} {s}\n", .{ "", s.kind, s.name });
        }
    }
    return code;
}

/// Configure scripts look for a linker and ask whose it is. None links with it: that goes through `cc`.
pub fn linker(t: *tool.Tool) tool.Error!u8 {
    if (t.args.len != 1 or !tool.eql(t.args[0], "-v")) return t.unsupported("ld apart from -v", .{});
    try tool.put(2, "ld: the linker of cc\n");
    return 0;
}

fn at(comptime T: type, t: *tool.Tool, file: S, text: S, i: usize) tool.Error!T {
    if (i > text.len or text.len - i < @sizeOf(T)) return t.unsupported("the object {s}, which ends too early", .{file});
    return std.mem.bytesToValue(T, text[i..][0..@sizeOf(T)]);
}

fn read(t: *tool.Tool, file: S, text: S, all: bool, outer: bool) tool.Error![]Symbol {
    const head = if (text.len < 4) return t.unsupported("the file {s}, which is no object", .{file}) else try at(macho.mach_header_64, t, file, text, 0);
    if (head.magic != macho.MH_MAGIC_64) return t.unsupported("the file {s}, which is no Mach-O object of 64 bits", .{file});
    var sections: std.ArrayList([2]S) = .empty;
    var out: std.ArrayList(Symbol) = .empty;
    var i: usize = @sizeOf(macho.mach_header_64);
    var table: ?macho.symtab_command = null;
    for (0..head.ncmds) |_| {
        const command = try at(macho.load_command, t, file, text, i);
        if (command.cmd == .SEGMENT_64) {
            const segment = try at(macho.segment_command_64, t, file, text, i);
            for (0..segment.nsects) |n| {
                const from = i + @sizeOf(macho.segment_command_64) + n * @sizeOf(macho.section_64);
                _ = try at(macho.section_64, t, file, text, from);
                try sections.append(t.a, .{ std.mem.sliceTo(text[from..][0..16], 0), std.mem.sliceTo(text[from + 16 ..][0..16], 0) });
            }
        } else if (command.cmd == .SYMTAB) table = try at(macho.symtab_command, t, file, text, i);
        if (command.cmdsize < 8) return t.unsupported("the object {s}, whose commands have no size", .{file});
        i += command.cmdsize;
    }
    const tab = table orelse return out.items;
    if (tab.stroff > text.len) return t.unsupported("the object {s}, which ends too early", .{file});
    for (0..tab.nsyms) |n| {
        const s = try at(macho.nlist_64, t, file, text, tab.symoff + n * @sizeOf(macho.nlist_64));
        const kind: u8 = @bitCast(s.n_type);
        const start = @as(usize, tab.stroff) + s.n_strx;
        if (start > text.len) return t.unsupported("the object {s}, which ends too early", .{file});
        const name = std.mem.sliceTo(text[start..], 0);
        if (kind & 0xe0 != 0) {
            if (all) return t.unsupported("the debug symbols of {s}", .{file});
            continue;
        }
        const external = kind & 1 != 0;
        if (outer and !external) continue;
        var letter: u8 = switch (kind & 0x0e) {
            0x0 => if (s.n_value != 0) 'C' else 'U',
            0x2 => 'A',
            0xa => 'I',
            0xe => blk: {
                if (s.n_sect == 0 or s.n_sect > sections.items.len) return t.unsupported("the object {s}, which names no section", .{file});
                const where = sections.items[s.n_sect - 1];
                if (!tool.eql(where[1], "__TEXT") and !tool.eql(where[1], "__DATA")) break :blk 'S';
                break :blk if (tool.eql(where[0], "__text")) 'T' else if (tool.eql(where[0], "__data")) 'D' else if (tool.eql(where[0], "__bss")) 'B' else 'S';
            },
            else => '?',
        };
        const defined = letter != 'U' and letter != 'C';
        if (!external and defined) letter = std.ascii.toLower(letter);
        try out.append(t.a, .{ .name = name, .value = s.n_value, .kind = letter, .defined = defined });
    }
    return out.items;
}
