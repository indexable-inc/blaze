//! Canonical PE32+ image with a single fixed import library.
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
    put(u16, c, 2, 3);
    put(u16, c, 16, 240);
    put(u16, c, 18, IMAGE_FILE_EXECUTABLE_IMAGE | IMAGE_FILE_LARGE_ADDRESS_AWARE);
    const o = b[optional..];
    put(u16, o, 0, PE32PLUS_MAGIC);
    put(u32, o, 4, l.text_raw_size);
    put(u32, o, 8, l.rdata_raw_size + l.idata_raw_size);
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
    put(u64, o, 72, 0x100000);
    put(u64, o, 80, 4096);
    put(u64, o, 88, 0x100000);
    put(u64, o, 96, 4096);
    put(u32, o, 108, 16);
    put(u32, o, 120, l.import_dir_rva);
    put(u32, o, 124, l.import_dir_size);
    put(u32, o, 208, l.iat_rva);
    put(u32, o, 212, l.iat_size);
    section(b[sections..], ".text", l.text_vsize, l.text_rva, l.text_raw_size, l.text_offset, CNT_CODE | MEM_READ | MEM_EXECUTE);
    section(b[sections + 40 ..], ".rdata", l.rdata_vsize, l.rdata_rva, l.rdata_raw_size, l.rdata_offset, CNT_INITIALIZED_DATA | MEM_READ);
    section(b[sections + 80 ..], ".idata", l.idata_vsize, l.idata_rva, l.idata_raw_size, l.idata_offset, CNT_INITIALIZED_DATA | MEM_READ | MEM_WRITE);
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
pub const PeVerifyError = error{ InvalidLayout, InvalidEntry, InvalidHeaders, InvalidImports };
/// Accept only the emitter's canonical profile. Read the three independent
/// inputs at fixed offsets and compare every derived byte without ever
/// dereferencing an untrusted section offset, directory RVA or thunk.
pub fn verifyPe32Plus(bytes: []const u8) PeVerifyError!VerifiedPeInfo {
    if (bytes.len < FILE_ALIGNMENT) return error.InvalidLayout;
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
