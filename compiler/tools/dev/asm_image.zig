//! What a linked program says about itself besides its instructions: sections, function names and starts, and which
//! outside function or address the loader puts into each pointer. Reads Mach-O and ELF for ARM64.
const std = @import("std");
const S = []const u8;
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const elf = std.elf;
const macho = std.macho;
const mem = std.mem;
const testing = std.testing;

pub const Section = struct {
    name: S,
    addr: u64,
    size: u64,
    /// Empty where the file has none, as for zeroes.
    bytes: S,
    code: bool,
    writable: bool,
};

pub const Symbol = struct {
    addr: u64,
    name: S,

    fn less(_: void, a: Symbol, b: Symbol) bool {
        return if (a.addr != b.addr) a.addr < b.addr else mem.lessThan(u8, a.name, b.name);
    }
};

pub const Format = enum { macho, elf };

pub const Image = struct {
    format: Format,
    /// Where the file wants to be loaded.
    base: u64,
    entry: u64 = 0,
    sections: []const Section = &.{},
    /// Of code, by address. Several names may share one.
    symbols: []const Symbol = &.{},
    /// Function starts that the linker recorded, by address. They survive stripping.
    starts: []const u64 = &.{},
    /// A pointer that the loader fills in, and the outside symbol it gets.
    imports: std.AutoHashMapUnmanaged(u64, S) = .empty,
    /// A pointer to something inside the program.
    pointers: std.AutoHashMapUnmanaged(u64, u64) = .empty,

    pub fn sectionOf(image: Image, addr: u64) ?Section {
        for (image.sections) |section| {
            if (addr >= section.addr and addr - section.addr < section.size) return section;
        }
        return null;
    }

    /// `size` bytes that the file holds for this address and that the program cannot change.
    pub fn constant(image: Image, addr: u64, size: usize) ?S {
        const section = image.sectionOf(addr) orelse return null;
        if (section.writable or section.code) return null;
        return bytesIn(section, addr, size);
    }

    /// The same for any section with bytes, code as well: jump tables may stand between functions.
    pub fn bytes(image: Image, addr: u64, size: usize) ?S {
        return bytesIn(image.sectionOf(addr) orelse return null, addr, size);
    }

    fn bytesIn(section: Section, addr: u64, size: usize) ?S {
        const from: usize = @intCast(addr - section.addr);
        if (from > section.bytes.len or section.bytes.len - from < size) return null;
        return section.bytes[from..][0..size];
    }

    pub fn textSize(image: Image) u64 {
        var size: u64 = 0;
        for (image.sections) |section| {
            if (section.code) size += section.size;
        }
        return size;
    }
};

pub const Error = error{ NotAProgram, NotArm64, Truncated, OutOfMemory };

pub fn parse(a: Allocator, file: S) Error!Image {
    const magic = try value(u32, file, 0);
    if (magic == macho.MH_MAGIC_64) return parseMacho(a, file);
    if (mem.startsWith(u8, file, "\x7fELF\x02\x01")) return parseElf(a, file);
    return error.NotAProgram;
}

fn value(comptime T: type, file: S, offset: u64) error{Truncated}!T {
    if (offset > file.len or file.len - offset < @sizeOf(T)) return error.Truncated;
    const from: usize = @intCast(offset);
    return mem.bytesToValue(T, file[from..][0..@sizeOf(T)]);
}

fn slice(file: S, offset: u64, size: u64) error{Truncated}!S {
    if (offset > file.len or size > file.len - offset) return error.Truncated;
    return file[@intCast(offset)..][0..@intCast(size)];
}

fn stringAt(table: S, offset: u64) error{Truncated}!S {
    if (offset > table.len) return error.Truncated;
    return mem.sliceTo(table[@intCast(offset)..], 0);
}

const Segment = struct { addr: u64, offset: u64, size: u64 };

fn parseMacho(a: Allocator, file: S) Error!Image {
    const header = try value(macho.mach_header_64, file, 0);
    if (header.cputype != macho.CPU_TYPE_ARM64) return error.NotArm64;
    var image: Image = .{ .format = .macho, .base = 0 };
    var sections: ArrayList(Section) = .empty;
    var segments: ArrayList(Segment) = .empty;
    var symbols: S = "";
    var strings: S = "";
    var starts: S = "";
    var fixups: S = "";
    var entry: u64 = 0;
    var offset: u64 = @sizeOf(macho.mach_header_64);
    for (0..header.ncmds) |_| {
        const command = try value(macho.load_command, file, offset);
        switch (command.cmd) {
            .SEGMENT_64 => {
                const segment = try value(macho.segment_command_64, file, offset);
                if (mem.eql(u8, mem.sliceTo(&segment.segname, 0), "__TEXT")) image.base = segment.vmaddr;
                try segments.append(a, .{
                    .addr = segment.vmaddr,
                    .offset = segment.fileoff,
                    .size = segment.filesize,
                });
                try machoSections(a, file, offset, segment, &sections);
            },
            .SYMTAB => {
                const table = try value(macho.symtab_command, file, offset);
                symbols = try slice(file, table.symoff, @as(u64, table.nsyms) * @sizeOf(macho.nlist_64));
                strings = try slice(file, table.stroff, table.strsize);
            },
            .FUNCTION_STARTS, .DYLD_CHAINED_FIXUPS => {
                const data = try value(macho.linkedit_data_command, file, offset);
                const piece = try slice(file, data.dataoff, data.datasize);
                if (command.cmd == .FUNCTION_STARTS) starts = piece else fixups = piece;
            },
            .MAIN => entry = (try value(macho.entry_point_command, file, offset)).entryoff,
            else => {},
        }
        if (command.cmdsize == 0) return error.Truncated;
        offset += command.cmdsize;
    }
    image.entry = image.base + entry;
    image.sections = sections.items;
    image.symbols = try machoSymbols(a, image, symbols, strings);
    image.starts = try functionStarts(a, image.base, starts);
    if (fixups.len > 0) try chainedFixups(a, file, fixups, segments.items, &image);
    return image;
}

fn machoSections(
    a: Allocator,
    file: S,
    command: u64,
    segment: macho.segment_command_64,
    out: *ArrayList(Section),
) Error!void {
    for (0..segment.nsects) |i| {
        const at = command + @sizeOf(macho.segment_command_64) + i * @sizeOf(macho.section_64);
        const section = try value(macho.section_64, file, at);
        const zeroes = section.isZerofill();
        const name: S = file[@intCast(at)..][0..16];
        try out.append(a, .{
            .name = mem.sliceTo(name, 0),
            .addr = section.addr,
            .size = section.size,
            .bytes = if (zeroes) "" else try slice(file, section.offset, section.size),
            .code = section.attrs() & (macho.S_ATTR_PURE_INSTRUCTIONS | macho.S_ATTR_SOME_INSTRUCTIONS) != 0,
            .writable = segment.initprot.WRITE,
        });
    }
}

fn machoSymbols(a: Allocator, image: Image, table: S, strings: S) Error![]const Symbol {
    var out: ArrayList(Symbol) = .empty;
    for (0..table.len / @sizeOf(macho.nlist_64)) |i| {
        const symbol = try value(macho.nlist_64, table, i * @sizeOf(macho.nlist_64));
        if (symbol.n_type.bits.is_stab != 0 or symbol.n_type.bits.type != .sect) continue;
        const section = image.sectionOf(symbol.n_value) orelse continue;
        const name = try stringAt(strings, symbol.n_strx);
        if (!section.code or name.len == 0) continue;
        // The mark of every C name on this system. The linker's own labels are not functions.
        if (mem.startsWith(u8, name, "ltmp") or mem.startsWith(u8, name, "__mh_")) continue;
        try out.append(a, .{ .addr = symbol.n_value, .name = if (name[0] == '_') name[1..] else name });
    }
    mem.sort(Symbol, out.items, {}, Symbol.less);
    return out.items;
}

/// Distances from one function to the next, each in groups of seven bits. Zero ends them.
fn functionStarts(a: Allocator, base: u64, data: S) Error![]const u64 {
    var out: ArrayList(u64) = .empty;
    var addr = base;
    var delta: u64 = 0;
    var shift: u6 = 0;
    for (data) |byte| {
        delta |= @as(u64, byte & 0x7f) << shift;
        if (byte & 0x80 != 0) {
            if (shift > 49) return error.Truncated;
            shift += 7;
            continue;
        }
        if (delta == 0) break;
        addr += delta;
        try out.append(a, addr);
        delta = 0;
        shift = 0;
    }
    return out.items;
}

/// dyld_chained_fixups_header and dyld_chained_starts_in_segment of <mach-o/fixup-chains.h>.
const chained = struct {
    const Header = extern struct {
        version: u32,
        starts: u32,
        imports: u32,
        symbols: u32,
        imports_count: u32,
        imports_format: u32,
        symbols_format: u32,
    };
    /// Without padding: page_count ends the fixed part, at 22 bytes.
    const page_size_at = 4;
    const pointer_format_at = 6;
    const segment_offset_at = 8;
    const page_count_at = 20;
    const pages_at = 22;
    const no_fixup = 0xffff;
    const plain_import = 1;
    const with_addend = 2;
    /// Pointers of eight bytes, distances of four. `offset` counts from the start of the image, `address` does not.
    const address = 2;
    const offset = 6;
};

fn chainedFixups(a: Allocator, file: S, data: S, segments: []const Segment, image: *Image) Error!void {
    const header = try value(chained.Header, data, 0);
    if (header.symbols_format != 0) return;
    const count = try value(u32, data, header.starts);
    for (0..@min(count, segments.len)) |i| {
        const at = try value(u32, data, header.starts + 4 + 4 * i);
        if (at == 0) continue;
        const info = header.starts + at;
        const format = try value(u16, data, info + chained.pointer_format_at);
        if (format != chained.address and format != chained.offset) continue;
        const page_size = try value(u16, data, info + chained.page_size_at);
        for (0..try value(u16, data, info + chained.page_count_at)) |page| {
            const first = try value(u16, data, info + chained.pages_at + 2 * page);
            if (first == chained.no_fixup) continue;
            try chain(a, file, data, header, segments[i], page * page_size + first, format, image);
        }
    }
}

fn chain(
    a: Allocator,
    file: S,
    data: S,
    header: chained.Header,
    segment: Segment,
    from: u64,
    format: u16,
    image: *Image,
) Error!void {
    var at = from;
    // Each step goes forward, so the segment bounds it.
    while (at < segment.size) {
        const word = try value(u64, file, segment.offset + at);
        const slot = segment.addr + at;
        if (word >> 63 == 1) {
            if (try importName(data, header, @truncate(word & 0xffffff))) |name| try image.imports.put(a, slot, name);
        } else {
            const target = word & 0xf_ffff_ffff;
            try image.pointers.put(a, slot, if (format == chained.offset) image.base + target else target);
        }
        const next = word >> 51 & 0xfff;
        if (next == 0) return;
        at += 4 * next;
    }
}

fn importName(data: S, header: chained.Header, ordinal: u32) Error!?S {
    if (ordinal >= header.imports_count) return error.Truncated;
    const size: u64 = switch (header.imports_format) {
        chained.plain_import => 4,
        chained.with_addend => 8,
        else => return null,
    };
    const word = try value(u32, data, header.imports + size * ordinal);
    const name = try stringAt(data, @as(u64, header.symbols) + (word >> 9));
    return if (mem.startsWith(u8, name, "_")) name[1..] else name;
}

fn parseElf(a: Allocator, file: S) Error!Image {
    const header = try value(elf.Elf64_Ehdr, file, 0);
    if (header.e_machine != .AARCH64) return error.NotArm64;
    var image: Image = .{ .format = .elf, .base = 0, .entry = header.e_entry };
    const heads = try a.alloc(elf.Elf64_Shdr, header.e_shnum);
    for (heads, 0..) |*head, i| {
        head.* = try value(elf.Elf64_Shdr, file, header.e_shoff + i * @sizeOf(elf.Elf64_Shdr));
    }
    if (header.e_shstrndx >= heads.len) return error.Truncated;
    const names = try slice(file, heads[header.e_shstrndx].sh_offset, heads[header.e_shstrndx].sh_size);
    var sections: ArrayList(Section) = .empty;
    for (heads) |head| {
        if (head.sh_flags & elf.SHF_ALLOC == 0 or head.sh_flags & elf.SHF_TLS != 0) continue;
        try sections.append(a, .{
            .name = try stringAt(names, head.sh_name),
            .addr = head.sh_addr,
            .size = head.sh_size,
            .bytes = if (head.sh_type == elf.SHT_NOBITS) "" else try slice(file, head.sh_offset, head.sh_size),
            .code = head.sh_flags & elf.SHF_EXECINSTR != 0,
            .writable = head.sh_flags & elf.SHF_WRITE != 0,
        });
    }
    image.sections = sections.items;
    var symbols: ArrayList(Symbol) = .empty;
    for (heads) |head| switch (head.sh_type) {
        elf.SHT_SYMTAB => try elfSymbols(a, file, heads, head, image, &symbols),
        elf.SHT_RELA => try elfRelocations(a, file, heads, head, &image),
        else => {},
    };
    mem.sort(Symbol, symbols.items, {}, Symbol.less);
    image.symbols = symbols.items;
    return image;
}

/// The table that this one names in sh_link.
fn linked(heads: []const elf.Elf64_Shdr, head: elf.Elf64_Shdr) Error!elf.Elf64_Shdr {
    if (head.sh_link >= heads.len) return error.Truncated;
    return heads[head.sh_link];
}

fn elfSymbols(
    a: Allocator,
    file: S,
    heads: []const elf.Elf64_Shdr,
    head: elf.Elf64_Shdr,
    image: Image,
    out: *ArrayList(Symbol),
) Error!void {
    const table = try linked(heads, head);
    const strings = try slice(file, table.sh_offset, table.sh_size);
    for (0..@intCast(head.sh_size / @sizeOf(elf.Elf64_Sym))) |i| {
        const symbol = try value(elf.Elf64_Sym, file, head.sh_offset + i * @sizeOf(elf.Elf64_Sym));
        const name = try stringAt(strings, symbol.st_name);
        // `$x` and `$d` mark where code and data begin.
        if (name.len == 0 or name[0] == '$' or symbol.st_shndx == 0) continue;
        if (symbol.st_type() != elf.STT_FUNC and symbol.st_type() != elf.STT_NOTYPE) continue;
        const section = image.sectionOf(symbol.st_value) orelse continue;
        if (section.code) try out.append(a, .{ .addr = symbol.st_value, .name = name });
    }
}

fn elfRelocations(
    a: Allocator,
    file: S,
    heads: []const elf.Elf64_Shdr,
    head: elf.Elf64_Shdr,
    image: *Image,
) Error!void {
    // R_AARCH64_GLOB_DAT, R_AARCH64_JUMP_SLOT and R_AARCH64_RELATIVE.
    const glob_dat = 1025;
    const jump_slot = 1026;
    const relative = 1027;
    const symbols = try linked(heads, head);
    for (0..@intCast(head.sh_size / @sizeOf(elf.Elf64_Rela))) |i| {
        const rela = try value(elf.Elf64_Rela, file, head.sh_offset + i * @sizeOf(elf.Elf64_Rela));
        switch (rela.r_type()) {
            relative => try image.pointers.put(a, rela.r_offset, @bitCast(rela.r_addend)),
            glob_dat, jump_slot => {
                const at = symbols.sh_offset + @as(u64, rela.r_sym()) * @sizeOf(elf.Elf64_Sym);
                const symbol = try value(elf.Elf64_Sym, file, at);
                const table = try linked(heads, symbols);
                const strings = try slice(file, table.sh_offset, table.sh_size);
                try image.imports.put(a, rela.r_offset, try stringAt(strings, symbol.st_name));
            },
            else => {},
        }
    }
}

test "function starts are distances in groups of seven bits" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const starts = try functionStarts(arena.allocator(), 0x1000, &.{ 0x80, 0x02, 0x04, 0x00, 0x09 });
    try testing.expectEqualSlices(u64, &.{ 0x1100, 0x1104 }, starts);
}

test "a file that is no program for ARM64 is refused, however it is cut" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try testing.expectError(error.NotAProgram, parse(a, "#!/bin/sh\n"));
    try testing.expectError(error.Truncated, parse(a, "\xcf\xfa"));
    try testing.expectError(error.Truncated, parse(a, "\xcf\xfa\xed\xfe"));
    try testing.expectError(error.Truncated, parse(a, "\x7fELF\x02\x01"));
    var other: [64]u8 = @splat(0);
    other[0..6].* = "\x7fELF\x02\x01".*;
    try testing.expectError(error.NotArm64, parse(a, &other));
}
