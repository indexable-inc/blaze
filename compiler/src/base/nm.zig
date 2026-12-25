//! `nm` for the 64-bit Mach-O and ELF objects the host C compiler writes.
const std = @import("std");
const object = @import("object.zig");
const tool = @import("tool.zig");
const macho = std.macho;
const S = tool.S;
const mem = std.mem;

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
        if (sorted) mem.sort(Symbol, symbols, {}, struct {
            fn less(_: void, x: Symbol, y: Symbol) bool {
                return mem.lessThan(u8, x.name, y.name);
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
    if (i > text.len or text.len - i < @sizeOf(T)) {
        return t.unsupported("the object {s}, which ends too early", .{file});
    }
    return mem.bytesToValue(T, text[i..][0..@sizeOf(T)]);
}

fn read(t: *tool.Tool, file: S, text: S, all: bool, outer: bool) tool.Error![]Symbol {
    if (mem.startsWith(u8, text, std.elf.MAGIC)) {
        var fault: object.Fault = .{ .a = t.a };
        return readElf(.{ .a = t.a, .b = text, .fault = &fault }, all, outer) catch |err| switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            error.InvalidObject => t.unsupported("the malformed ELF object {s}", .{file}),
            else => t.unsupported("the object {s}, {s}", .{ file, fault.text }),
        };
    }
    const head = if (text.len < 4)
        return t.unsupported("the file {s}, which is no object", .{file})
    else
        try at(macho.mach_header_64, t, file, text, 0);
    if (head.magic != macho.MH_MAGIC_64) {
        return t.unsupported("the file {s}, which is no 64-bit Mach-O or ELF object", .{file});
    }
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
                try sections.append(t.a, .{
                    mem.sliceTo(text[from..][0..16], 0),
                    mem.sliceTo(text[from + 16 ..][0..16], 0),
                });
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
        const name = mem.sliceTo(text[start..], 0);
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
                if (s.n_sect == 0 or s.n_sect > sections.items.len) {
                    return t.unsupported("the object {s}, which names no section", .{file});
                }
                const where = sections.items[s.n_sect - 1];
                if (!tool.eql(where[1], "__TEXT") and !tool.eql(where[1], "__DATA")) break :blk 'S';
                break :blk if (tool.eql(where[0], "__text"))
                    'T'
                else if (tool.eql(where[0], "__data"))
                    'D'
                else if (tool.eql(where[0], "__bss"))
                    'B'
                else
                    'S';
            },
            else => '?',
        };
        const defined = letter != 'U' and letter != 'C';
        if (!external and defined) letter = std.ascii.toLower(letter);
        try out.append(t.a, .{ .name = name, .value = s.n_value, .kind = letter, .defined = defined });
    }
    return out.items;
}

fn readElf(r: object.Reader, all: bool, outer: bool) object.Error![]Symbol {
    const elf = try object.elf(r);
    defer r.a.free(elf.heads);
    var out: std.ArrayList(Symbol) = .empty;
    for (0..elf.count) |i| {
        const s = try elf.symbol(r, i);
        const local = s.info.bind == .LOCAL;
        if (outer and local) continue;
        if (!all and (s.info.type == .FILE or s.info.type == .SECTION or mapping(elf.machine, s))) continue;
        var name = s.name;
        if (s.info.type == .SECTION and name.len == 0) {
            if (s.home >= elf.heads.len) return error.InvalidObject;
            name = try r.text(elf.names, elf.heads[s.home].name);
        }
        if (name.len == 0) continue;
        const kind = elfKind(&elf, s);
        try out.append(r.a, .{
            .name = name,
            .kind = if (local) std.ascii.toLower(kind) else kind,
            .value = if (s.home == std.elf.SHN_COMMON) s.size else s.value,
            .defined = s.home != std.elf.SHN_UNDEF,
        });
    }
    return out.items;
}

/// The AArch64 ABI marks code and data ranges with local labels, exposed only by -a.
fn mapping(machine: object.Machine, s: object.Elf.Symbol) bool {
    if (machine != .aarch64 or s.info.type != .NOTYPE or s.info.bind != .LOCAL or s.size != 0) return false;
    const n = s.name;
    return n.len >= 2 and n[0] == '$' and (n[1] == 'x' or n[1] == 'd') and (n.len == 2 or n[2] == '.');
}

fn elfKind(elf: *const object.Elf, s: object.Elf.Symbol) u8 {
    if (s.info.bind == .WEAK) {
        const kind: u8 = if (s.info.type == .OBJECT) 'V' else 'W';
        return if (s.home == std.elf.SHN_UNDEF) std.ascii.toLower(kind) else kind;
    }
    if (s.info.bind == std.elf.STB.GNU_UNIQUE) return 'u';
    if (s.info.type == std.elf.STT.GNU_IFUNC) return 'i';
    switch (s.home) {
        std.elf.SHN_UNDEF => return 'U',
        std.elf.SHN_ABS => return 'A',
        std.elf.SHN_COMMON => return 'C',
        else => {},
    }
    std.debug.assert(s.home < elf.heads.len);
    const h = elf.heads[s.home];
    if (h.flags & 2 == 0) return 'N';
    if (h.flags & 4 != 0) return 'T';
    if (h.kind == std.elf.SHT_NOBITS) return 'B';
    return if (h.flags & 1 != 0) 'D' else 'R';
}
