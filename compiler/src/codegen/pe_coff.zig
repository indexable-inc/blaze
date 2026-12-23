//! Canonical PE32+ image with fixed or grouped imports.
const std = @import("std");
const Allocator = std.mem.Allocator;
pub const IMAGE_DOS_SIGNATURE = 0x5a4d;
pub const PE_HEADER_OFFSET = 0x80;
pub const PE_SIGNATURE = "PE\x00\x00";
pub const IMAGE_FILE_MACHINE_AMD64 = 0x8664;
pub const IMAGE_FILE_EXECUTABLE_IMAGE = 2;
pub const IMAGE_FILE_LARGE_ADDRESS_AWARE = 0x20;
pub const PE32PLUS_MAGIC = 0x20b;
pub const DEFAULT_IMAGE_BASE: u64 = 0x140000000;
pub const SECTION_ALIGNMENT: u32 = 4096;
pub const FILE_ALIGNMENT: u32 = 512;
pub const IMAGE_SUBSYSTEM_WINDOWS_CUI: u16 = 3;
pub const HIGH_ENTROPY_VA = 0x20;
pub const DYNAMIC_BASE = 0x40;
pub const NX_COMPAT = 0x100;
pub const CNT_CODE = 0x20;
pub const CNT_INITIALIZED_DATA = 0x40;
pub const MEM_DISCARDABLE = 0x02000000;
pub const MEM_READ = 0x40000000;
pub const MEM_WRITE = 0x80000000;
pub const MEM_EXECUTE = 0x20000000;

pub const Kernel32Sym = enum(u8) {
    ExitProcess,
    GetStdHandle,
    WriteFile,
    VirtualAlloc,
    VirtualFree,
    GetProcessHeap,
    HeapAlloc,
    HeapFree,
    pub fn name(self: Kernel32Sym) []const u8 {
        return @tagName(self);
    }
};
const symbols = std.enums.values(Kernel32Sym);
const table_size: u32 = (symbols.len + 1) * 8;
const dll = "kernel32.dll";
const dll_offset = 40 + 2 * table_size;
const import_bytes = blk: {
    var end: u32 = dll_offset + dll.len + 1;
    for (symbols) |sym| end = std.mem.alignForward(u32, end, 2) + 3 + sym.name().len;
    break :blk end;
};

pub const PeError = error{ InvalidEntry, ImageTooLarge, OutOfMemory };
pub const Layout = struct {
    linked: bool = false,
    headers_size: u32 = FILE_ALIGNMENT,
    text_offset: u32 = FILE_ALIGNMENT,
    text_raw_size: u32,
    text_rva: u32 = SECTION_ALIGNMENT,
    text_vsize: u32,
    rdata_offset: u32,
    rdata_raw_size: u32,
    rdata_rva: u32,
    rdata_vsize: u32,
    idata_offset: u32,
    idata_raw_size: u32 = FILE_ALIGNMENT,
    idata_rva: u32,
    idata_vsize: u32 = import_bytes,
    import_dir_rva: u32,
    import_dir_size: u32 = 40,
    ilt_rva: u32,
    iat_rva: u32,
    iat_size: u32 = table_size,
    /// In the data, before the bytes that each thread's block starts from.
    tls_dir_rva: u32 = 0,
    /// `.reloc`, in an image whose data holds addresses. The loader may move the image.
    reloc_offset: u32 = 0,
    reloc_rva: u32 = 0,
    reloc_vsize: u32 = 0,
    size_of_image: u32,
    total_file_size: u32,

    pub fn init(text_len: usize, rdata_len: usize) PeError!Layout {
        if (text_len == 0) return error.InvalidEntry;
        // Bound both inputs before narrowing. After page rounding,
        // the combined extent is checked in u64 before computing file offsets.
        if (text_len > 0x7fffffff or rdata_len > 0x7fffffff) return error.ImageTooLarge;
        const t: u32 = @intCast(text_len);
        const r: u32 = @intCast(@max(1, rdata_len));
        const tr = std.mem.alignForward(u32, t, FILE_ALIGNMENT);
        const rr = std.mem.alignForward(u32, r, FILE_ALIGNMENT);
        const rv = SECTION_ALIGNMENT + std.mem.alignForward(u32, t, SECTION_ALIGNMENT);
        const iv = @as(u64, rv) + std.mem.alignForward(u32, r, SECTION_ALIGNMENT);
        if (iv + SECTION_ALIGNMENT > 0x80000000) return error.ImageTooLarge;
        const id: u32 = @intCast(iv);
        return .{ .text_raw_size = tr, .text_vsize = t, .rdata_offset = FILE_ALIGNMENT + tr, .rdata_raw_size = rr, .rdata_rva = rv, .rdata_vsize = r, .idata_offset = FILE_ALIGNMENT + tr + rr, .idata_rva = id, .import_dir_rva = id, .ilt_rva = id + 40, .iat_rva = id + 40 + table_size, .size_of_image = id + SECTION_ALIGNMENT, .total_file_size = 2 * FILE_ALIGNMENT + tr + rr };
    }
    pub fn iatRva(self: Layout, sym: Kernel32Sym) u32 {
        return self.iat_rva + 8 * @as(u32, @backingInt(sym));
    }
    pub fn textRva(self: Layout, offset: u32) u32 {
        return self.text_rva + offset;
    }
    pub fn rdataRva(self: Layout, offset: u32) u32 {
        return self.rdata_rva + offset;
    }
};

fn put(comptime T: type, b: []u8, at: usize, v: T) void {
    std.mem.writeInt(T, b[at..][0..@sizeOf(T)], v, .little);
}
fn get(b: []const u8, at: usize) u32 {
    return std.mem.readInt(u32, b[at..][0..4], .little);
}
fn section(b: []u8, name: []const u8, size: u32, rva: u32, raw: u32, offset: u32, flags: u32) void {
    @memcpy(b[0..name.len], name);
    put(u32, b, 8, size);
    put(u32, b, 12, rva);
    put(u32, b, 16, raw);
    put(u32, b, 20, offset);
    put(u32, b, 36, flags);
}
const optional = PE_HEADER_OFFSET + 24;
const sections = optional + 240;
// Destination is zeroed, including unused directories and reserved fields.
fn headers(b: []u8, l: Layout, entry: u32) void {
    put(u16, b, 0, IMAGE_DOS_SIGNATURE);
    put(u32, b, 60, PE_HEADER_OFFSET);
    @memcpy(b[PE_HEADER_OFFSET..][0..4], PE_SIGNATURE);
    const c = b[PE_HEADER_OFFSET + 4 ..];
    put(u16, c, 0, IMAGE_FILE_MACHINE_AMD64);
    const count: u16 = if (l.idata_vsize == 0) 2 else 3;
    put(u16, c, 2, count + @as(u16, @intFromBool(l.reloc_vsize != 0)));
    put(u16, c, 16, 240);
    put(u16, c, 18, IMAGE_FILE_EXECUTABLE_IMAGE | IMAGE_FILE_LARGE_ADDRESS_AWARE);
    const o = b[optional..];
    put(u16, o, 0, PE32PLUS_MAGIC);
    put(u32, o, 4, l.text_raw_size);
    const reloc_raw = std.mem.alignForward(u32, l.reloc_vsize, FILE_ALIGNMENT);
    put(u32, o, 8, l.rdata_raw_size + l.idata_raw_size + reloc_raw);
    put(u32, o, 16, entry);
    put(u32, o, 20, l.text_rva);
    put(u64, o, 24, DEFAULT_IMAGE_BASE);
    put(u32, o, 32, SECTION_ALIGNMENT);
    put(u32, o, 36, FILE_ALIGNMENT);
    put(u16, o, 40, 6);
    put(u16, o, 48, 6);
    put(u32, o, 56, l.size_of_image);
    put(u32, o, 60, l.headers_size);
    put(u16, o, 68, IMAGE_SUBSYSTEM_WINDOWS_CUI);
    put(u16, o, 70, HIGH_ENTROPY_VA | NX_COMPAT | DYNAMIC_BASE);
    // Code without optimization has larger frames than the 1 MiB of other linkers is for.
    put(u64, o, 72, if (l.linked) 8 << 20 else 1 << 20);
    put(u64, o, 80, 4096);
    put(u64, o, 88, 0x100000);
    put(u64, o, 96, 4096);
    put(u32, o, 108, 16);
    put(u32, o, 120, l.import_dir_rva);
    put(u32, o, 124, l.import_dir_size);
    put(u32, o, 152, l.reloc_rva);
    put(u32, o, 156, l.reloc_vsize);
    put(u32, o, 184, l.tls_dir_rva);
    if (l.tls_dir_rva != 0) put(u32, o, 188, tls_dir_size);
    put(u32, o, 208, l.iat_rva);
    put(u32, o, 212, l.iat_size);
    section(b[sections..], ".text", l.text_vsize, l.text_rva, l.text_raw_size, l.text_offset, CNT_CODE | MEM_READ | MEM_EXECUTE);
    section(b[sections + 40 ..], ".rdata", l.rdata_vsize, l.rdata_rva, l.rdata_raw_size, l.rdata_offset, CNT_INITIALIZED_DATA | MEM_READ);
    if (l.idata_vsize != 0) section(b[sections + 80 ..], if (l.linked) ".data" else ".idata", l.idata_vsize, l.idata_rva, l.idata_raw_size, l.idata_offset, CNT_INITIALIZED_DATA | MEM_READ | MEM_WRITE);
    if (l.reloc_vsize != 0) section(b[sections + 40 * count ..], ".reloc", l.reloc_vsize, l.reloc_rva, reloc_raw, l.reloc_offset, CNT_INITIALIZED_DATA | MEM_READ | MEM_DISCARDABLE);
}

fn imports(b: []u8, l: Layout) void {
    put(u32, b, 0, l.ilt_rva);
    put(u32, b, 12, l.idata_rva + dll_offset);
    put(u32, b, 16, l.iat_rva);
    @memcpy(b[dll_offset..][0..dll.len], dll);
    var off: u32 = dll_offset + dll.len + 1;
    for (symbols, 0..) |sym, i| {
        off = std.mem.alignForward(u32, off, 2);
        const addr = l.idata_rva + off;
        put(u64, b, 40 + i * 8, addr);
        put(u64, b, 40 + table_size + i * 8, addr);
        const name = sym.name();
        @memcpy(b[off + 2 ..][0..name.len], name);
        off += @intCast(3 + name.len);
    }
}
pub fn emitPe32Plus(allocator: Allocator, text: []const u8, rdata: []const u8, entry_offset: u32) PeError![]u8 {
    const l = try Layout.init(text.len, rdata.len);
    if (entry_offset >= text.len) return error.InvalidEntry;
    const b = try allocator.alloc(u8, l.total_file_size);
    @memset(b, 0);
    headers(b, l, l.textRva(entry_offset));
    @memcpy(b[l.text_offset..][0..text.len], text);
    @memcpy(b[l.rdata_offset..][0..rdata.len], rdata);
    imports(b[l.idata_offset..], l);
    return b;
}
pub const VerifiedPeInfo = struct {
    data_rva: u32 = 0,
    data_vsize: u32 = 0,
    image_base: u64,
    entry_rva: u32,
    text_rva: u32,
    text_vsize: u32,
    rdata_rva: u32,
    rdata_vsize: u32,
    idata_rva: u32,
    idata_vsize: u32,
    import_dir_rva: u32,
    iat_rva: u32,
    iat_size: u32,
    import_count: u32,
    wx_clean: bool,
};
pub const PeVerifyError = error{ InvalidLayout, InvalidEntry, InvalidHeaders, InvalidImports, InvalidRelocations, InvalidThreadLocals };
/// Accept only the emitter's canonical profile. Read the three independent
/// inputs at fixed offsets and compare every derived byte without ever
/// dereferencing an untrusted section offset, directory RVA or thunk.
pub fn verifyPe32Plus(bytes: []const u8) PeVerifyError!VerifiedPeInfo {
    if (bytes.len < FILE_ALIGNMENT) return error.InvalidLayout;
    if (!std.mem.eql(u8, bytes[sections + 80 ..][0..6], ".idata")) return verifyLinked(bytes);
    const l = Layout.init(get(bytes, sections + 8), get(bytes, sections + 48)) catch return error.InvalidLayout;
    if (bytes.len != l.total_file_size) return error.InvalidLayout;
    const entry = get(bytes, optional + 16);
    if (entry < l.text_rva or entry >= l.text_rva + l.text_vsize) return error.InvalidEntry;
    var expected: [FILE_ALIGNMENT]u8 = @splat(0);
    headers(&expected, l, entry);
    if (!std.mem.eql(u8, &expected, bytes[0..FILE_ALIGNMENT])) return error.InvalidHeaders;
    @memset(&expected, 0);
    imports(&expected, l);
    if (!std.mem.eql(u8, &expected, bytes[l.idata_offset..])) return error.InvalidImports;
    return .{ .image_base = DEFAULT_IMAGE_BASE, .entry_rva = entry, .text_rva = l.text_rva, .text_vsize = l.text_vsize, .rdata_rva = l.rdata_rva, .rdata_vsize = l.rdata_vsize, .idata_rva = l.idata_rva, .idata_vsize = l.idata_vsize, .import_dir_rva = l.import_dir_rva, .iat_rva = l.iat_rva, .iat_size = l.iat_size, .import_count = symbols.len, .wx_clean = true };
}

const ssa = @import("../ir/ssa/mod.zig");
pub const Patch = @import("elf64.zig").Patch;
pub const LinkInput = @import("elf64.zig").LinkInput;
const DataPointer = @import("elf64.zig").DataPointer;
/// Where a name without a library is: one of Win32 starts with a capital, any other is the C library's.
pub const libraries = [_][]const u8{ dll, "ucrtbase.dll" };
/// What a C program calls by a name that only the static part of the C library has.
const own = std.StaticStringMap([]const u8).initComptime(.{
    .{ "atexit", "_crt_atexit" },
    .{ "at_quick_exit", "_crt_at_quick_exit" },
});

pub const Import = struct {
    library: []const u8,
    name: []const u8,
    pub fn parse(s: []const u8) !Import {
        const import = try ssa.Import.parse(s);
        // The loader ends a program that names a symbol which no library has.
        if (import.weak) return error.UnsupportedWeakImport;
        return of(import);
    }
    pub fn of(import: ssa.Import) !Import {
        if (import.library) |wanted| {
            // It becomes a string that ends at a zero, and its length is a `u32`.
            if (wanted.len > 260 or std.mem.findScalar(u8, wanted, 0) != null) return error.InvalidSymbol;
            return .{ .library = wanted, .name = import.name };
        }
        if (own.get(import.name)) |name| return .{ .library = libraries[1], .name = name };
        return .{ .library = libraries[@intFromBool(!std.ascii.isUpper(import.name[0]))], .name = import.name };
    }
};

const tls_dir_size = 40;
/// The directory and the word where the loader writes the image's index.
const tls_size = tls_dir_size + 8;
/// The loader gets a block's size from the range of its start bytes only, so its zeros are part of
/// the range too: they lie after what the file holds of the data. The directory goes before the range,
/// which moves by a multiple of its alignment.
const Tls = struct {
    at: u32,
    moved: u32,
    size: u32,
    alignment: u32,

    fn of(threads: ssa.Threads, globals_len: usize) !?Tls {
        if (threads.offsets.len == 0) return null;
        _ = try threads.template(globals_len);
        // A block without a size gets no memory.
        return .{ .at = threads.at, .moved = std.mem.alignForward(u32, tls_size, threads.alignment), .size = @max(threads.size, 8), .alignment = threads.alignment };
    }
    /// The addresses in the directory: start, end, index. No callbacks.
    fn pointers(t: Tls) [3]DataPointer {
        const start = t.at + t.moved;
        return .{
            .{ .at = t.at, .target = .{ .global = start } },
            .{ .at = t.at + 8, .target = .{ .global = start + t.size } },
            .{ .at = t.at + 16, .target = .{ .global = t.at + tls_dir_size } },
        };
    }
    fn characteristics(t: Tls) u32 {
        return (@as(u32, @ctz(t.alignment)) + 1) << 20;
    }
};
/// Write the call-free access: the thread's vector of blocks, then this image's, then the offset.
fn threadSite(site: *[thread_site]u8, index: u32, offset: u32) void {
    @memcpy(site, "\x65\x48\x8b\x04\x25\x58\x00\x00\x00" ++ // mov rax, gs:[0x58]
        "\x8b\x0d\x00\x00\x00\x00" ++ // mov ecx, [rip + index]
        "\x48\x8b\x04\xc8" ++ // mov rax, [rax + rcx * 8]
        "\x48\x8d\x80\x00\x00\x00\x00"); // lea rax, [rax + offset]
    put(u32, site, 11, index);
    put(u32, site, 22, offset);
}
const thread_site = @import("x86_64/module.zig").thread_site;

// In linked images the third section holds globals. Imports live in .rdata.
// The file holds `raw` bytes of the data, rounded up. The loader clears the rest.
fn linkedLayout(text: usize, rdata: usize, data: usize, raw: usize, directory: usize, groups: usize, thunks: usize, relocs: usize) PeError!Layout {
    var l = try Layout.init(text, rdata);
    if (data > 0x80000000 - l.idata_rva) return error.ImageTooLarge;
    l.linked = true;
    l.idata_vsize = @intCast(data);
    l.idata_raw_size = std.mem.alignForward(u32, @intCast(@min(raw, data)), FILE_ALIGNMENT);
    l.size_of_image = l.idata_rva + std.mem.alignForward(u32, l.idata_vsize, SECTION_ALIGNMENT);
    l.total_file_size = l.idata_offset + l.idata_raw_size;
    l.import_dir_rva = if (groups == 0) 0 else l.rdata_rva + @as(u32, @intCast(directory));
    l.import_dir_size = if (groups == 0) 0 else @intCast(20 * (groups + 1));
    l.ilt_rva = std.mem.alignForward(u32, l.import_dir_rva + l.import_dir_size, 8);
    l.iat_size = @intCast(thunks * 8);
    l.iat_rva = l.ilt_rva + l.iat_size;
    if (relocs != 0) {
        if (relocs > 0x80000000 - @as(u64, l.size_of_image)) return error.ImageTooLarge;
        // A fourth section header does not fit in the first block.
        inline for (.{ "headers_size", "text_offset", "rdata_offset", "idata_offset", "total_file_size" }) |name| @field(l, name) += FILE_ALIGNMENT;
        l.reloc_offset = l.total_file_size;
        l.reloc_rva = l.size_of_image;
        l.reloc_vsize = @intCast(relocs);
        l.size_of_image += std.mem.alignForward(u32, l.reloc_vsize, SECTION_ALIGNMENT);
        l.total_file_size += std.mem.alignForward(u32, l.reloc_vsize, FILE_ALIGNMENT);
    }
    return l;
}

const DIR64 = 10 << 12;
/// One block a page of data, each a whole number of words. Returns the size, and writes to `out` when it has one.
fn relocations(out: ?[]u8, pointers: []const u32) usize {
    var at: usize = 0;
    var i: usize = 0;
    while (i < pointers.len) {
        const page = pointers[i] / SECTION_ALIGNMENT;
        const first = i;
        while (i < pointers.len and pointers[i] / SECTION_ALIGNMENT == page) i += 1;
        const size = std.mem.alignForward(usize, 8 + 2 * (i - first), 4);
        if (out) |b| {
            put(u32, b, at, page * SECTION_ALIGNMENT);
            put(u32, b, at + 4, @intCast(size));
            for (pointers[first..i], 0..) |p, k| put(u16, b, at + 8 + 2 * k, @intCast(DIR64 | p % SECTION_ALIGNMENT));
        }
        at += size;
    }
    return at;
}

// Standard PE checksum over headers, payload and padding.
fn checksum(bytes: []const u8) u32 {
    var sum: u32 = 0;
    var at: usize = 0;
    while (at < bytes.len) : (at += 2) {
        if (at == optional + 64 or at == optional + 66) continue;
        sum += std.mem.readInt(u16, bytes[at..][0..2], .little);
        sum = (sum & 0xffff) + (sum >> 16);
    }
    return sum + @as(u32, @intCast(bytes.len));
}

/// Use DLL!symbol to override the default (uppercase Win32, otherwise CRT).
pub fn emitLinkedPe(allocator: Allocator, input: LinkInput) ![]u8 {
    if (input.entry_offset >= input.code.len) return error.InvalidEntry;
    if (input.rodata.len > 0x7fffffff or input.extern_syms.len > 0x7fffffff / 16) return error.ImageTooLarge;
    var by: std.ArrayList(struct { name: []const u8, count: usize }) = .empty;
    defer by.deinit(allocator);
    for (libraries) |name| try by.append(allocator, .{ .name = name, .count = 0 });
    const homes = try allocator.alloc(usize, input.extern_syms.len);
    defer allocator.free(homes);
    var names: usize = 0;
    for (input.extern_syms, homes) |s, *home| {
        if (s.len > 0x7fffffff) return error.ImageTooLarge;
        const sym = try Import.parse(s);
        home.* = for (by.items, 0..) |one, g| {
            if (std.ascii.eqlIgnoreCase(one.name, sym.library)) break g;
        } else by.items.len;
        if (home.* == by.items.len) try by.append(allocator, .{ .name = sym.library, .count = 0 });
        by.items[home.*].count += 1;
        names += std.mem.alignForward(usize, sym.name.len + 3, 2);
        if (names > 0x7fffffff) return error.ImageTooLarge;
    }
    var groups: usize = 0;
    for (by.items) |one| if (one.count != 0) {
        groups += 1;
        names += std.mem.alignForward(usize, one.name.len + 1, 2);
    };
    const directory = std.mem.alignForward(usize, input.rodata.len, 8);
    const thunks = input.extern_syms.len + groups;
    const size = if (groups == 0) input.rodata.len else directory + std.mem.alignForward(usize, 20 * (groups + 1), 8) + 16 * thunks + names;
    const tls = try Tls.of(input.threads, input.globals.len);
    const moved: u32 = if (tls) |t| t.moved else 0;
    const data_pointers = try allocator.alloc(DataPointer, input.data_pointers.len + if (tls != null) @as(usize, 3) else 0);
    defer allocator.free(data_pointers);
    {
        var to: usize = 0;
        var placed = tls == null;
        for (input.data_pointers, 0..) |p, i| {
            if (@as(u64, p.at) + 8 > input.globals.len or (i != 0 and p.at < @as(u64, input.data_pointers[i - 1].at) + 8)) return error.InvalidPatch;
            const inside = if (tls) |t| p.at >= t.at else false;
            if (inside and !placed) {
                data_pointers[to..][0..3].* = tls.?.pointers();
                to += 3;
                placed = true;
            }
            switch (p.target) {
                // Where each thread's bytes start is no address that the program has.
                .global => |offset| if (offset > if (tls) |t| t.at else input.globals.len) return error.InvalidPatch,
                .image => {},
                // The loader fills only the import table.
                .external => return error.UnsupportedImportPointer,
            }
            data_pointers[to] = .{ .at = if (inside) p.at + moved else p.at, .target = p.target };
            to += 1;
        }
        if (!placed) data_pointers[to..][0..3].* = tls.?.pointers();
    }
    const raw = input.globals.len + moved;
    const extent = if (tls) |t| @as(usize, t.at) + t.moved + t.size else raw;
    // DIR64 covers embedded addresses in instructions as well as data.
    var l = try linkedLayout(input.code.len, size, extent, raw, directory, groups, thunks, 0);
    var sites: std.ArrayList(u32) = .empty;
    defer sites.deinit(allocator);
    for (data_pointers) |p| try sites.append(allocator, l.idata_rva + p.at);
    for (input.fields) |f| if (f.kind == .pointer and f.target != .absolute) {
        if (f.at >= if (f.data) input.globals.len else input.code.len) return error.InvalidPatch;
        try sites.append(allocator, (if (f.data) l.idata_rva else l.text_rva) + f.at);
    };
    if (sites.items.len != 0) {
        if (sites.items.len != data_pointers.len) {
            std.mem.sortUnstable(u32, sites.items, {}, std.sort.asc(u32));
            for (sites.items[1..], sites.items[0 .. sites.items.len - 1]) |next, prev| if (next < prev + 8) return error.InvalidPatch;
        }
        l = try linkedLayout(input.code.len, size, extent, raw, directory, groups, thunks, relocations(null, sites.items));
    }
    if (tls) |t| l.tls_dir_rva = l.idata_rva + t.at;
    const slots = try allocator.alloc(u32, input.extern_syms.len);
    defer allocator.free(slots);
    const b = try allocator.alloc(u8, l.total_file_size);
    errdefer allocator.free(b);
    @memset(b, 0);
    headers(b, l, l.textRva(input.entry_offset));
    const text = b[l.text_offset..][0..input.code.len];
    @memcpy(text, input.code);
    const data = b[l.idata_offset..][0..raw];
    const shared = if (tls) |t| t.at else input.globals.len;
    @memcpy(data[0..shared], input.globals[0..shared]);
    if (tls) |t| {
        put(u32, data, t.at + 36, t.characteristics());
        @memcpy(data[t.at + t.moved ..], input.globals[t.at..]);
    }
    const r = b[l.rdata_offset..][0..l.rdata_vsize];
    @memcpy(r[0..input.rodata.len], input.rodata);
    var cursor = size - names;
    var desc = directory;
    var slot: u32 = 0;
    for (by.items, 0..) |one, group| {
        if (one.count == 0) continue;
        const lib = one.name;
        put(u32, r, desc, l.ilt_rva + slot);
        put(u32, r, desc + 12, l.rdataRva(@intCast(cursor)));
        put(u32, r, desc + 16, l.iat_rva + slot);
        desc += 20;
        @memcpy(r[cursor..][0..lib.len], lib);
        cursor += std.mem.alignForward(usize, lib.len + 1, 2);
        for (input.extern_syms, 0..) |s, i| {
            if (homes[i] != group) continue;
            const sym = try Import.parse(s);
            slots[i] = l.iat_rva + slot;
            const hint = l.rdataRva(@intCast(cursor));
            put(u64, r, l.ilt_rva - l.rdata_rva + slot, hint);
            put(u64, r, slots[i] - l.rdata_rva, hint);
            @memcpy(r[cursor + 2 ..][0..sym.name.len], sym.name);
            cursor += std.mem.alignForward(usize, 3 + sym.name.len, 2);
            slot += 8;
        }
        slot += 8;
    }
    inline for (.{ input.global_patches, input.extern_patches }, 0..) |patches, kind| {
        for (patches) |p| {
            if (p.offset > text.len or text.len - p.offset < 4 or p.target >= (if (kind == 0) shared else slots.len)) return error.InvalidPatch;
            const target = if (kind == 0) l.idata_rva + p.target else slots[p.target];
            put(u32, text, p.offset, target - l.textRva(p.offset + 4));
        }
    }
    for (input.thread_patches) |p| {
        const offset = try input.threads.offset(p.target);
        if (p.offset > text.len or text.len - p.offset < thread_site) return error.InvalidPatch;
        const index = l.tls_dir_rva + tls_dir_size;
        threadSite(text[p.offset..][0..thread_site], index - l.textRva(p.offset + 15), offset);
    }
    for (data_pointers) |p| {
        const rva: u64 = switch (p.target) {
            .image => |offset| if (offset < text.len) l.textRva(offset) else if (offset - text.len <= input.rodata.len) l.rdataRva(@intCast(offset - text.len)) else return error.InvalidPatch,
            .global => |offset| l.idata_rva + offset,
            .external => unreachable, // refused above
        };
        put(u64, data, p.at, DEFAULT_IMAGE_BASE + rva);
    }
    const layout: @import("x86_64/fields.zig").Layout = .{
        .failed = input.failed_field,
        .base = DEFAULT_IMAGE_BASE,
        .code = DEFAULT_IMAGE_BASE + l.text_rva,
        .data = DEFAULT_IMAGE_BASE + l.idata_rva,
        .got = DEFAULT_IMAGE_BASE,
        .slots = slots,
        .rdata_rva = l.rdata_rva,
        .threads = input.threads,
        .tls_index = if (tls != null) DEFAULT_IMAGE_BASE + l.tls_dir_rva + tls_dir_size else null,
    };
    try layout.apply(input.fields, text, data[0..shared]);
    if (l.reloc_vsize != 0) _ = relocations(b[l.reloc_offset..][0..l.reloc_vsize], sites.items);
    put(u32, b, optional + 64, checksum(b));
    return b;
}

const x86_64 = @import("x86_64.zig");

/// The code that Windows enters. It calls a C `main` without arguments, which std asks the system for, and leaves the
/// end to the C library: that runs what `atexit` registered.
fn enter(bytes: []u8, at: u32, main: u32) Patch {
    @memcpy(bytes[0..enter_len], "\x48\x83\xec\x28" ++ // sub rsp, 40
        "\x31\xc9\x31\xd2" ++ // xor ecx, ecx; xor edx, edx
        "\xe8\x00\x00\x00\x00" ++ // call main
        "\x89\xc1" ++ // mov ecx, eax
        "\xff\x15\x00\x00\x00\x00" ++ // call [rip + exit]
        "\xcc"); // int3
    put(u32, bytes, 9, main -% (at + 13));
    return .{ .offset = at + 17, .target = 0 };
}
const enter_len = 22;

/// A function of a library as an address in the data: the loader fills only the table of imports, so it is that of a
/// jump through the table.
const jump = "\xff\x25\x00\x00\x00\x00"; // jmp [rip + slot]

/// The program that `entry`, a C `main`, begins. Its literals stay behind its code, which reads them by distance.
pub fn emitExecutable(a: Allocator, c: *const x86_64.CompiledModule, entry: ssa.FnId) ![]u8 {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    if (entry >= c.fn_byte_offsets.items.len) return error.InvalidEntry;
    if (c.globals_alignment > SECTION_ALIGNMENT) return error.InvalidGlobalAlignment;
    var globals: std.ArrayList(Patch) = .empty;
    var threads: std.ArrayList(Patch) = .empty;
    for (c.global_patches.items) |p| switch (p.target) {
        .global => |offset| try globals.append(scratch, .{ .offset = p.word_idx, .target = offset }),
        .thread => |number| try threads.append(scratch, .{ .offset = p.word_idx, .target = number }),
    };
    var externs: std.ArrayList(Patch) = .empty;
    for (c.extern_patches.items) |p| {
        // Any other instruction would take the slot for the function.
        if (p.word_idx > c.asBytes().len or !x86_64.readsSlot(c.asBytes()[0..p.word_idx])) return error.InvalidPatch;
        try externs.append(scratch, .{ .offset = p.word_idx, .target = p.sym_id });
    }
    var code: std.ArrayList(u8) = .empty;
    try code.appendSlice(scratch, c.asBytes());
    const pointers = try scratch.dupe(DataPointer, c.data_pointers);
    const jumps = try scratch.alloc(?u32, c.extern_syms.items.len);
    @memset(jumps, null);
    for (pointers) |*p| switch (p.target) {
        .external => |to| {
            if (to.distance != 0) return error.UnsupportedImportPointer;
            if (to.sym >= jumps.len) return error.InvalidPatch;
            if (jumps[to.sym] == null) {
                const at = std.math.cast(u32, std.mem.alignForward(usize, code.items.len, 8)) orelse return error.ImageTooLarge;
                try code.appendNTimes(scratch, 0xcc, at - code.items.len);
                try code.appendSlice(scratch, jump);
                try externs.append(scratch, .{ .offset = at + 2, .target = to.sym });
                jumps[to.sym] = at;
            }
            p.target = .{ .image = jumps[to.sym].? };
        },
        .image, .global => {},
    };
    const at = std.math.cast(u32, std.mem.alignForward(usize, code.items.len, 16)) orelse return error.ImageTooLarge;
    try code.appendNTimes(scratch, 0xcc, at + enter_len - code.items.len);
    var exit = enter(code.items[at..], at, c.fn_byte_offsets.items[entry]);
    const syms = try std.mem.concat(scratch, []const u8, &.{ c.extern_syms.items, &.{"exit"} });
    exit.target = @intCast(syms.len - 1);
    try externs.append(scratch, exit);
    return emitLinkedPe(a, .{
        .code = code.items,
        .fields = c.fields.items,
        .failed_field = c.failed_field,
        .globals = c.globals,
        .globals_alignment = c.globals_alignment,
        .sections = c.sections,
        .entry_offset = at,
        .global_patches = globals.items,
        .extern_patches = externs.items,
        .extern_syms = syms,
        .data_pointers = pointers,
        .threads = c.threads,
        .thread_patches = threads.items,
    });
}

fn verifyLinked(b: []const u8) PeVerifyError!VerifiedPeInfo {
    const rsize = get(b, sections + 48);
    const dir = get(b, optional + 120) -% get(b, sections + 52);
    const directories = get(b, optional + 124);
    if (directories == 20 or directories % 20 != 0 or directories > rsize) return error.InvalidImports;
    const groups: usize = (directories / 20) -| 1;
    const table = get(b, optional + 212);
    if (table % 8 != 0 or table > rsize or (groups == 0 and table != 0) or (groups != 0 and (dir % 8 != 0 or dir > rsize))) return error.InvalidImports;
    const relocs = get(b, optional + 156);
    const tls = get(b, optional + 184);
    const extent = get(b, sections + 88);
    var l = linkedLayout(get(b, sections + 8), rsize, extent, if (tls == 0) extent else get(b, sections + 96), dir, groups, table / 8, relocs) catch return error.InvalidLayout;
    l.tls_dir_rva = tls;
    if (b.len != l.total_file_size) return error.InvalidLayout;
    const entry = get(b, optional + 16);
    if (entry < l.text_rva or entry >= l.text_rva + l.text_vsize) return error.InvalidEntry;
    var expected: [2 * FILE_ALIGNMENT]u8 = @splat(0);
    headers(&expected, l, entry);
    put(u32, &expected, optional + 64, checksum(b));
    if (!std.mem.eql(u8, expected[0..l.headers_size], b[0..l.headers_size])) return error.InvalidHeaders;
    if (relocs != 0) try verifyRelocations(b, l);
    if (tls != 0) try verifyThreads(b, l);
    if (groups != 0) try verifyTables(b[l.rdata_offset..][0..rsize], l, dir, groups);
    return .{ .image_base = DEFAULT_IMAGE_BASE, .entry_rva = entry, .text_rva = l.text_rva, .text_vsize = l.text_vsize, .rdata_rva = l.rdata_rva, .rdata_vsize = rsize, .idata_rva = l.import_dir_rva, .idata_vsize = if (groups == 0) 0 else rsize - dir, .data_rva = if (l.idata_vsize == 0) 0 else l.idata_rva, .data_vsize = l.idata_vsize, .import_dir_rva = l.import_dir_rva, .iat_rva = l.iat_rva, .iat_size = table, .import_count = table / 8 - @as(u32, @intCast(groups)), .wx_clean = true };
}

/// The directory must be the one that `Tls` describes.
fn verifyThreads(b: []const u8, l: Layout) PeVerifyError!void {
    const at = l.tls_dir_rva -% l.idata_rva;
    if (l.reloc_vsize == 0 or at % 8 != 0 or at > l.idata_raw_size or l.idata_raw_size - at < tls_size) return error.InvalidThreadLocals;
    const d = b[l.idata_offset + at ..][0..tls_size];
    const log2 = (get(d, 36) >> 20) -% 1;
    if (log2 < 3 or log2 > 12) return error.InvalidThreadLocals;
    const alignment = @as(u32, 1) << @intCast(log2);
    const moved = std.mem.alignForward(u32, tls_size, alignment);
    if (at % alignment != 0 or l.idata_vsize - at <= moved) return error.InvalidThreadLocals;
    const want: Tls = .{ .at = at, .moved = moved, .size = l.idata_vsize - at - moved, .alignment = alignment };
    var expected: [tls_size]u8 = @splat(0);
    for (want.pointers()) |p| put(u64, &expected, p.at - at, DEFAULT_IMAGE_BASE + l.idata_rva + p.target.global);
    put(u32, &expected, 36, want.characteristics());
    if (!std.mem.eql(u8, d, &expected)) return error.InvalidThreadLocals;
}

/// The table must be what `relocations` writes for slots that hold addresses in the image.
fn verifyRelocations(b: []const u8, l: Layout) PeVerifyError!void {
    const r = b[l.reloc_offset..][0..l.reloc_vsize];
    var at: usize = 0;
    var floor: u64 = 0;
    while (at < r.len) {
        if (r.len - at < 12) return error.InvalidRelocations;
        const page = get(r, at);
        const size = get(r, at + 4);
        if (page % SECTION_ALIGNMENT != 0 or page >= l.reloc_rva or (at != 0 and page < std.mem.alignBackward(u64, floor - 8, SECTION_ALIGNMENT) + SECTION_ALIGNMENT) or
            size < 12 or size % 4 != 0 or size > r.len - at) return error.InvalidRelocations;
        for (0..(size - 8) / 2) |k| {
            const entry = std.mem.readInt(u16, r[at + 8 + 2 * k ..][0..2], .little);
            if (entry == 0 and k != 0 and 8 + 2 * (k + 1) == size) break; // padding
            const slot = @as(u64, page) + entry % SECTION_ALIGNMENT;
            if (entry & 0xf000 != DIR64 or slot < floor) return error.InvalidRelocations;
            const file = if (slot >= l.idata_rva and slot + 8 <= l.idata_rva + @min(l.idata_vsize, l.idata_raw_size)) l.idata_offset + (slot - l.idata_rva) else if (slot >= l.text_rva and slot + 8 <= l.text_rva + l.text_vsize) l.text_offset + (slot - l.text_rva) else return error.InvalidRelocations;
            const address = std.mem.readInt(u64, b[@intCast(file)..][0..8], .little);
            if (address < DEFAULT_IMAGE_BASE + l.text_rva or address > DEFAULT_IMAGE_BASE + l.reloc_rva) return error.InvalidRelocations;
            floor = slot + 8;
        }
        at += size;
    }
}

fn verifyTables(r: []const u8, l: Layout, dir: usize, groups: usize) PeVerifyError!void {
    const ilt: usize = l.ilt_rva - l.rdata_rva;
    const iat: usize = l.iat_rva - l.rdata_rva;
    var pos = iat + l.iat_size;
    if (pos > r.len or !std.mem.eql(u8, r[ilt..iat], r[iat..pos])) return error.InvalidImports;
    for (r[dir + groups * 20 .. ilt]) |v| if (v != 0) return error.InvalidImports;
    var slot: usize = 0;
    for (0..groups) |g| {
        const d = dir + g * 20;
        if (get(r, d) != l.ilt_rva + slot or get(r, d + 4) != 0 or get(r, d + 8) != 0 or get(r, d + 12) != l.rdata_rva + pos or get(r, d + 16) != l.iat_rva + slot) return error.InvalidImports;
        const end = std.mem.findScalar(u8, r[pos..], 0) orelse return error.InvalidImports;
        const lib = r[pos..][0..end];
        if (lib.len == 0) return error.InvalidImports;
        pos = std.mem.alignForward(usize, pos + end + 1, 2);
        const first = slot;
        while (true) {
            if (slot >= l.iat_size) return error.InvalidImports;
            const hint = std.mem.readInt(u64, r[ilt + slot ..][0..8], .little);
            slot += 8;
            if (hint == 0) break;
            if (hint != l.rdata_rva + pos or pos + 2 >= r.len or r[pos] != 0 or r[pos + 1] != 0) return error.InvalidImports;
            const n = std.mem.findScalar(u8, r[pos + 2 ..], 0) orelse return error.InvalidImports;
            if (n == 0) return error.InvalidImports;
            pos = std.mem.alignForward(usize, pos + n + 3, 2);
            if (pos > r.len) return error.InvalidImports;
        }
        if (slot == first + 8) return error.InvalidImports;
    }
    if (slot != l.iat_size or pos != r.len) return error.InvalidImports;
}
