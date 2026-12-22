//! Shared arm64 Mach-O wire layout. Callers choose text alignment and UUID input.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const parallel_macho = @import("../fast/parallel_macho.zig");
// Mach-O 64-bit ARM64 constants
pub const MH_MAGIC_64: u32 = 0xFEED_FACF;
pub const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const CPU_SUBTYPE_ARM64_ALL: u32 = 0x0000_0000;
pub const MH_EXECUTE: u32 = 0x2;
const MH_NOUNDEFS: u32 = 0x1;
const MH_DYLDLINK: u32 = 0x4;
const MH_TWOLEVEL: u32 = 0x80;
const MH_PIE: u32 = 0x0020_0000;
const MH_HAS_TLV_DESCRIPTORS: u32 = 0x0080_0000;

const LC_SYMTAB: u32 = 0x02;
const LC_DYSYMTAB: u32 = 0x0B;
const LC_LOAD_DYLIB: u32 = 0x0C;
const LC_LOAD_DYLINKER: u32 = 0x0E;
pub const LC_SEGMENT_64: u32 = 0x19;
pub const LC_UUID: u32 = 0x1B;
const LC_CODE_SIGNATURE: u32 = 0x1D;
const LC_BUILD_VERSION: u32 = 0x32;
const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;
const S_NON_LAZY_SYMBOL_POINTERS: u32 = 0x6;
const LC_MAIN: u32 = 0x8000_0028;

const VM_PROT_NONE: u32 = 0x0;
const VM_PROT_READ: u32 = 0x1;
const VM_PROT_WRITE: u32 = 0x2;
const VM_PROT_EXEC: u32 = 0x4;

const S_ZEROFILL: u32 = 0x1;
const S_THREAD_LOCAL_REGULAR: u32 = 0x11;
const S_THREAD_LOCAL_ZEROFILL: u32 = 0x12;
const S_THREAD_LOCAL_VARIABLES: u32 = 0x13;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;

const PLATFORM_MACOS: u32 = 1;
const MIN_MACOS_14_0: u32 = 0x000E_0000;

pub const PAGE_SIZE: u64 = 16384; // Apple Silicon 16 KiB segment page size
pub const PAGEZERO_SIZE: u64 = 0x1_0000_0000; // 4 GiB

// Apple Code Signing constants (`<kern/cs_blobs.h>`, big-endian on wire)
const CSMAGIC_EMBEDDED_SIGNATURE: u32 = 0xFADE_0CC0;
const CSMAGIC_CODEDIRECTORY: u32 = 0xFADE_0C02;
const CS_SUPPORTSEXECSEG: u32 = 0x0002_0400;
const CS_ADHOC: u32 = 0x0000_0002;
const CS_LINKER_SIGNED: u32 = 0x0002_0000;
const CS_EXECSEG_MAIN_BINARY: u64 = 0x1;
const CS_HASHTYPE_SHA256: u8 = 2;
pub const CS_HASH_SIZE = parallel_macho.CS_HASH_SIZE;
const CS_PAGE_SHIFT: u8 = 12;
pub const CS_PAGE_SIZE = parallel_macho.CS_PAGE_SIZE; // 4 KiB
pub const CS_SUPERBLOB_HDR: usize = 12 + 8; // magic+len+count + 1 BlobIndex
const CS_CODEDIR_HDR: usize = 88; // through execSegFlags
pub const CS_ALIGN: usize = 16;

const DYLD_PATH = "/usr/lib/dyld";
const LIBSYSTEM_PATH = "/usr/lib/libSystem.B.dylib";

pub const Writer = struct {
    buf: []u8,
    pos: usize = 0,

    pub inline fn u8Byte(self: *Writer, v: u8) void {
        self.buf[self.pos] = v;
        self.pos += 1;
    }

    pub inline fn u16Le(self: *Writer, v: u16) void {
        std.mem.writeInt(u16, self.buf[self.pos..][0..2], v, .little);
        self.pos += 2;
    }

    pub inline fn u32Le(self: *Writer, v: u32) void {
        std.mem.writeInt(u32, self.buf[self.pos..][0..4], v, .little);
        self.pos += 4;
    }

    pub inline fn u64Le(self: *Writer, v: u64) void {
        std.mem.writeInt(u64, self.buf[self.pos..][0..8], v, .little);
        self.pos += 8;
    }

    pub inline fn u32Be(self: *Writer, v: u32) void {
        std.mem.writeInt(u32, self.buf[self.pos..][0..4], v, .big);
        self.pos += 4;
    }

    pub inline fn u64Be(self: *Writer, v: u64) void {
        std.mem.writeInt(u64, self.buf[self.pos..][0..8], v, .big);
        self.pos += 8;
    }

    pub inline fn bytes(self: *Writer, data: []const u8) void {
        @memcpy(self.buf[self.pos .. self.pos + data.len], data);
        self.pos += data.len;
    }

    pub inline fn fixedName(self: *Writer, name: []const u8) void {
        std.debug.assert(name.len <= 16);
        @memcpy(self.buf[self.pos .. self.pos + name.len], name);
        self.pos += 16;
    }

    pub inline fn paddedCString(self: *Writer, s: []const u8, total_len: usize) void {
        std.debug.assert(s.len + 1 <= total_len);
        @memcpy(self.buf[self.pos .. self.pos + s.len], s);
        self.pos += total_len;
    }
};

pub inline fn alignUp32(v: u32, a: u32) u32 {
    return (v + a - 1) & ~(a - 1);
}

pub inline fn alignUp64Checked(v: u64, a: u64) ?u64 {
    const padded = std.math.add(u64, v, a - 1) catch return null;
    return padded & ~(a - 1);
}

pub inline fn alignUp64(v: u64, a: u64) u64 {
    return (v + a - 1) & ~(a - 1);
}
// Calculate load command sizes deterministically (all 8-byte aligned).
const seg_cmd_size: u32 = 72;
const sect_size: u32 = 80;
const dylinker_cmd_size: u32 = alignUp32(12 + @as(u32, @intCast(DYLD_PATH.len + 1)), 8);
fn dylibSize(path: []const u8) u32 {
    return alignUp32(24 + @as(u32, @intCast(path.len + 1)), 8);
}
fn loadDylib(w: *Writer, path: []const u8, version: u32, compatibility: u32) void {
    const size = dylibSize(path);
    w.u32Le(LC_LOAD_DYLIB);
    w.u32Le(size);
    w.u32Le(24); // name offset
    w.u32Le(2); // timestamp
    w.u32Le(version);
    w.u32Le(compatibility);
    w.paddedCString(path, size - 24);
}
const symtab_cmd_size: u32 = 24;
const dysymtab_cmd_size: u32 = 80;
const uuid_cmd_size: u32 = 24;
const build_ver_cmd_size: u32 = 24;
const main_cmd_size: u32 = 24;
const codesig_cmd_size: u32 = 16;

const mach_hdr_size: u32 = 32;
/// The loader makes each thread's block from the sections of the two thread-local kinds, which must follow
/// each other: `template` bytes that end the globals, then `zeros`.
pub const ThreadSections = struct {
    /// Three words each, after the imported addresses. The loader knows the first `loaded` of them.
    descriptors: u32,
    loaded: u32,
    template: u64,
    zeros: u64,

    pub const descriptor_size = 24;
    pub fn count(self: ThreadSections) u32 {
        return 1 + @as(u32, @intFromBool(self.template != 0)) + @intFromBool(self.zeros != 0);
    }
};
/// What the unwinder reads, at offsets in the file. The loader finds both by name.
pub const UnwindSections = struct {
    index: u64,
    index_size: u64,
    frames: u64,
    frames_size: u64,
};
fn dataSections(has_got: bool, initialized: bool, threads: ?ThreadSections) u32 {
    return 1 + @as(u32, @intFromBool(has_got)) + @as(u32, @intFromBool(initialized)) + if (threads) |t| t.count() else 0;
}
fn textCommand(unwinds: bool) u32 {
    return seg_cmd_size + sect_size * @as(u32, if (unwinds) 3 else 1);
}
fn commandSize(has_got: bool, initialized: bool, threads: ?ThreadSections, unwinds: bool) u32 {
    const data_sections = dataSections(has_got, initialized, threads);
    const fixups_cmd_size: u32 = if (has_got) 16 else 0;
    return seg_cmd_size + // __PAGEZERO
        textCommand(unwinds) +
        (seg_cmd_size + data_sections * sect_size) + // __DATA
        fixups_cmd_size +
        seg_cmd_size + // __LINKEDIT
        symtab_cmd_size +
        dysymtab_cmd_size +
        dylinker_cmd_size +
        uuid_cmd_size +
        build_ver_cmd_size +
        main_cmd_size +
        dylibSize(LIBSYSTEM_PATH) +
        codesig_cmd_size;
}
pub fn codeOffset(has_got: bool, alignment: u64) u64 {
    return payloadOffset(has_got, false, null, false, alignment);
}
pub fn payloadOffset(has_got: bool, initialized: bool, threads: ?ThreadSections, unwinds: bool, alignment: u64) u64 {
    return alignUp64(mach_hdr_size + commandSize(has_got, initialized, threads, unwinds), alignment);
}

/// Imports split by library, in symbol order, and the libraries to load beside libSystem.
pub const Imports = struct {
    ordinals: []u8,
    paths: std.StringArrayHashMapUnmanaged(void),
    load_size: u32,
    /// Bytes of every symbol name and library path, with terminators.
    pool_size: u64,

    pub const Error = error{ InvalidSymbol, ImageTooLarge, TooManyLibraries, UnsupportedLibrary, OutOfMemory };

    pub fn init(a: std.mem.Allocator, symbols: []const []const u8, initialized: bool, threads: ?ThreadSections, unwinds: bool) Error!Imports {
        var self: Imports = .{ .ordinals = try a.alloc(u8, symbols.len), .paths = .empty, .load_size = 0, .pool_size = 1 };
        errdefer self.deinit(a);
        const room = CS_PAGE_SIZE - mach_hdr_size - commandSize(symbols.len != 0, initialized, threads, unwinds);
        for (symbols, self.ordinals) |symbol, *ordinal| {
            const import = try ssa.Import.parse(symbol);
            if (self.pool_size >= 1 << 23) return error.ImageTooLarge;
            self.pool_size += import.name.len + @as(u64, if (import.name[0] == 1) 0 else 2);
            ordinal.* = 1;
            const path = import.library orelse continue;
            if (std.mem.eql(u8, path, LIBSYSTEM_PATH)) continue;
            if (!import.found()) return error.UnsupportedLibrary;
            const slot = try self.paths.getOrPut(a, path);
            // dyld reads ordinals above 240 as special negative values.
            if (slot.index + 2 > 240) return error.TooManyLibraries;
            ordinal.* = @intCast(slot.index + 2);
            if (slot.found_existing) continue;
            // Load commands share the header page with everything before the code.
            if (path.len >= room or dylibSize(path) > room - self.load_size) return error.TooManyLibraries;
            self.load_size += dylibSize(path);
        }
        for (self.paths.keys()) |path| self.pool_size += path.len + 1;
        return self;
    }

    pub fn deinit(self: *Imports, a: std.mem.Allocator) void {
        a.free(self.ordinals);
        self.paths.deinit(a);
    }
};

pub const Signature = struct {
    pub const minimum_header = CS_SUPERBLOB_HDR + CS_CODEDIR_HDR + 1;
    identifier: []const u8,
    offset: u32,
    size: u32,
    slots: usize,
    hash_offset: usize,
    blob_len: usize,

    pub fn init(offset: u32, identifier: []const u8) error{ImageTooLarge}!Signature {
        if (identifier.len > std.math.maxInt(u32)) return error.ImageTooLarge;
        const code_limit: usize = offset;
        const n_code_slots: usize = (code_limit + CS_PAGE_SIZE - 1) / CS_PAGE_SIZE;
        const id_len = identifier.len;
        const hash_offset_in_cd: usize = CS_CODEDIR_HDR + id_len + 1;
        const cd_len: usize = hash_offset_in_cd + n_code_slots * CS_HASH_SIZE;
        const superblob_len: usize = CS_SUPERBLOB_HDR + cd_len;

        const size = alignUp64(superblob_len, CS_ALIGN);
        if (size > std.math.maxInt(u32)) return error.ImageTooLarge;
        return .{ .identifier = identifier, .offset = offset, .size = @intCast(size), .slots = n_code_slots, .hash_offset = hash_offset_in_cd, .blob_len = superblob_len };
    }

    pub fn write(self: Signature, w: *Writer, text_seg_size: u64) void {
        const sig_off = self.offset;
        const superblob_len = self.blob_len;
        const cd_len = superblob_len - CS_SUPERBLOB_HDR;
        const hash_offset_in_cd = self.hash_offset;
        const n_code_slots = self.slots;
        const code_limit = self.offset;
        // Build LC_CODE_SIGNATURE (`CS_SuperBlob` + `CS_CodeDirectory`, big-endian) at `sig_off`.
        w.pos = sig_off;
        // CS_SuperBlob
        w.u32Be(CSMAGIC_EMBEDDED_SIGNATURE);
        w.u32Be(@intCast(superblob_len));
        w.u32Be(1); // count = 1 blob
        // CS_BlobIndex[0]
        w.u32Be(0); // CSSLOT_CODEDIRECTORY
        w.u32Be(CS_SUPERBLOB_HDR); // offset of CodeDirectory inside SuperBlob

        // CS_CodeDirectory (88 bytes fixed header)
        w.u32Be(CSMAGIC_CODEDIRECTORY);
        w.u32Be(@intCast(cd_len));
        w.u32Be(CS_SUPPORTSEXECSEG);
        w.u32Be(CS_ADHOC | CS_LINKER_SIGNED);
        w.u32Be(@intCast(hash_offset_in_cd)); // hashOffset
        w.u32Be(CS_CODEDIR_HDR); // identOffset
        w.u32Be(0); // nSpecialSlots
        w.u32Be(@intCast(n_code_slots)); // nCodeSlots
        w.u32Be(@intCast(code_limit)); // codeLimit
        w.u8Byte(CS_HASH_SIZE); // hashSize
        w.u8Byte(CS_HASHTYPE_SHA256); // hashType
        w.u8Byte(0); // platform
        w.u8Byte(CS_PAGE_SHIFT); // pageSize (log2 = 12 => 4096 bytes)
        w.u32Be(0); // spare2
        w.u32Be(0); // scatterOffset
        w.u32Be(0); // teamOffset
        w.u32Be(0); // spare3
        w.u64Be(0); // codeLimit64
        w.u64Be(0); // execSegBase
        w.u64Be(text_seg_size); // execSegLimit
        w.u64Be(CS_EXECSEG_MAIN_BINARY); // execSegFlags

        // Identifier C-string
        w.bytes(self.identifier);
        w.u8Byte(0);
    }
};

pub const Image = struct {
    code_off: u64,
    code_len: u64,
    text_size: u64,
    entry: u64,
    bss_size: u64,
    globals_len: u64 = 0,
    globals_alignment: u32 = 1,
    symbols: usize = 0,
    threads: ?ThreadSections = null,
    unwind: ?UnwindSections = null,
    imports: ?*const Imports = null,
    fixups_size: u64 = 0,
    signature: Signature,

    pub fn globalsAddress(self: Image) u64 {
        return PAGEZERO_SIZE + self.text_size + linksSize(self.symbols, self.threads);
    }
    /// The pages of addresses that the loader fills, before the globals.
    pub fn linksSize(symbols: usize, threads: ?ThreadSections) u64 {
        const descriptors: u64 = if (threads) |t| t.descriptors else 0;
        return alignUp64(symbols * 8 + descriptors * ThreadSections.descriptor_size, PAGE_SIZE);
    }

    /// Returns the reserved UUID offset. The digest depends on the emission strategy.
    pub fn write(self: Image, w: *Writer) error{ImageTooLarge}!usize {
        const text_seg_size = self.text_size;
        const code_off = self.code_off;
        const code_len = self.code_len;
        const bss_size = self.bss_size;
        // Pointers in __data need the loader's fixups even when nothing is imported.
        const has_got = self.symbols != 0 or self.fixups_size != 0;
        const got_file_size = linksSize(self.symbols, self.threads);
        const initialized = self.globals_len != 0;
        const data_file_size = got_file_size + alignUp64(self.globals_len, PAGE_SIZE);
        const fixups_off = text_seg_size + data_file_size;
        const fixups_size = self.fixups_size;
        const sig_off = self.signature.offset;
        const sig_size = self.signature.size;
        const linkedit_size = sig_off - fixups_off + sig_size;
        const linkedit_vmsize = alignUp64(linkedit_size, PAGE_SIZE);
        const libraries: []const []const u8 = if (self.imports) |i| i.paths.keys() else &.{};
        const sizeofcmds = commandSize(has_got, initialized, self.threads, self.unwind != null) + if (self.imports) |i| i.load_size else 0;
        const data_sections = dataSections(has_got, initialized, self.threads);
        const fixups_cmd_size: u32 = if (has_got) 16 else 0;
        const ncmds: u32 = if (has_got) 13 else 12;
        // 1. mach_header_64 (32 bytes)
        w.u32Le(MH_MAGIC_64);
        w.u32Le(CPU_TYPE_ARM64);
        w.u32Le(CPU_SUBTYPE_ARM64_ALL);
        w.u32Le(MH_EXECUTE);
        w.u32Le(ncmds + @as(u32, @intCast(libraries.len)));
        w.u32Le(sizeofcmds);
        w.u32Le(MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE | if (self.threads != null) MH_HAS_TLV_DESCRIPTORS else 0);
        w.u32Le(0); // reserved

        // 2. LC_SEGMENT_64 __PAGEZERO
        w.u32Le(LC_SEGMENT_64);
        w.u32Le(seg_cmd_size);
        w.fixedName("__PAGEZERO");
        w.u64Le(0); // vmaddr
        w.u64Le(PAGEZERO_SIZE); // vmsize
        w.u64Le(0); // fileoff
        w.u64Le(0); // filesize
        w.u32Le(VM_PROT_NONE);
        w.u32Le(VM_PROT_NONE);
        w.u32Le(0); // nsects
        w.u32Le(0); // flags

        // 3. LC_SEGMENT_64 __TEXT (+ section __text)
        w.u32Le(LC_SEGMENT_64);
        w.u32Le(textCommand(self.unwind != null));
        w.fixedName("__TEXT");
        w.u64Le(PAGEZERO_SIZE); // vmaddr
        w.u64Le(text_seg_size); // vmsize
        w.u64Le(0); // fileoff
        w.u64Le(text_seg_size); // filesize
        w.u32Le(VM_PROT_READ | VM_PROT_EXEC);
        w.u32Le(VM_PROT_READ | VM_PROT_EXEC);
        w.u32Le(if (self.unwind != null) 3 else 1); // nsects
        w.u32Le(0); // flags

        // section_64 __text
        w.fixedName("__text");
        w.fixedName("__TEXT");
        w.u64Le(PAGEZERO_SIZE + code_off); // addr
        w.u64Le(code_len); // size
        w.u32Le(@intCast(code_off)); // offset
        w.u32Le(2); // align = 2^2 = 4 bytes
        w.u32Le(0); // reloff
        w.u32Le(0); // nreloc
        w.u32Le(S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS);
        w.u32Le(0); // reserved1
        w.u32Le(0); // reserved2
        w.u32Le(0); // reserved3

        if (self.unwind) |u| for ([_][]const u8{ "__unwind_info", "__eh_frame" }, [_]u64{ u.index, u.frames }, [_]u64{ u.index_size, u.frames_size }) |name, offset, size| {
            w.fixedName(name);
            w.fixedName("__TEXT");
            w.u64Le(PAGEZERO_SIZE + offset);
            w.u64Le(size);
            w.u32Le(@intCast(offset));
            w.u32Le(2);
            for (0..6) |_| w.u32Le(0);
        };

        // 3b. LC_SEGMENT_64 __DATA (+ zero-fill section __bss for Darwin argc/argv globals)
        const data_vmaddr: u64 = PAGEZERO_SIZE + text_seg_size;
        w.u32Le(LC_SEGMENT_64);
        const globals_end = std.math.add(u64, self.globalsAddress(), self.globals_len) catch return error.ImageTooLarge;
        // The zeros of the thread-locals take addresses, but nothing reads there.
        const thread_end = std.math.add(u64, globals_end, if (self.threads) |t| t.zeros else 0) catch return error.ImageTooLarge;
        const bss_vmaddr = @max(data_vmaddr + data_file_size, alignUp64Checked(thread_end, PAGE_SIZE) orelse return error.ImageTooLarge);
        w.u32Le(seg_cmd_size + data_sections * sect_size);
        w.fixedName("__DATA");
        w.u64Le(data_vmaddr); // vmaddr
        w.u64Le(std.math.add(u64, bss_vmaddr - data_vmaddr, bss_size) catch return error.ImageTooLarge);
        w.u64Le(if (data_file_size != 0) text_seg_size else 0);
        w.u64Le(data_file_size);
        w.u32Le(VM_PROT_READ | VM_PROT_WRITE);
        w.u32Le(VM_PROT_READ | VM_PROT_WRITE);
        w.u32Le(data_sections);
        w.u32Le(0); // flags

        if (has_got) {
            w.fixedName("__got");
            w.fixedName("__DATA");
            w.u64Le(data_vmaddr);
            w.u64Le(self.symbols * 8);
            w.u32Le(@intCast(text_seg_size));
            w.u32Le(3);
            w.u32Le(0); // reloff
            w.u32Le(0); // nreloc
            w.u32Le(S_NON_LAZY_SYMBOL_POINTERS);
            for (0..3) |_| w.u32Le(0); // reserved
        }

        const thread_section = struct {
            fn write(out: *Writer, name: []const u8, addr: u64, size: u64, offset: u64, kind: u32) void {
                out.fixedName(name);
                out.fixedName("__DATA");
                out.u64Le(addr);
                out.u64Le(size);
                out.u32Le(@intCast(offset));
                out.u32Le(3);
                for (0..2) |_| out.u32Le(0);
                out.u32Le(kind);
                for (0..3) |_| out.u32Le(0);
            }
        }.write;
        if (self.threads) |t| thread_section(w, "__thread_vars", data_vmaddr + self.symbols * 8, @as(u64, t.loaded) * ThreadSections.descriptor_size, text_seg_size + self.symbols * 8, S_THREAD_LOCAL_VARIABLES);

        const template: u64 = if (self.threads) |t| t.template else 0;
        if (initialized) {
            w.fixedName("__data");
            w.fixedName("__DATA");
            w.u64Le(self.globalsAddress());
            w.u64Le(self.globals_len - template);
            w.u32Le(@intCast(text_seg_size + got_file_size));
            w.u32Le(@ctz(self.globals_alignment));
            for (0..6) |_| w.u32Le(0);
        }
        if (self.threads) |t| {
            if (template != 0) thread_section(w, "__thread_data", globals_end - template, template, text_seg_size + got_file_size + self.globals_len - template, S_THREAD_LOCAL_REGULAR);
            if (t.zeros != 0) thread_section(w, "__thread_bss", globals_end, t.zeros, 0, S_THREAD_LOCAL_ZEROFILL);
        }

        // section_64 __bss
        w.fixedName("__bss");
        w.fixedName("__DATA");
        w.u64Le(bss_vmaddr); // addr
        w.u64Le(bss_size); // size
        w.u32Le(0); // offset
        w.u32Le(4); // align = 2^4 = 16 bytes
        w.u32Le(0); // reloff
        w.u32Le(0); // nreloc
        w.u32Le(S_ZEROFILL);
        w.u32Le(0); // reserved1
        w.u32Le(0); // reserved2
        w.u32Le(0); // reserved3

        // 4. LC_SEGMENT_64 __LINKEDIT
        w.u32Le(LC_SEGMENT_64);
        w.u32Le(seg_cmd_size);
        w.fixedName("__LINKEDIT");
        w.u64Le(std.math.add(u64, bss_vmaddr, bss_size) catch return error.ImageTooLarge); // vmaddr
        w.u64Le(linkedit_vmsize); // vmsize
        w.u64Le(fixups_off); // fileoff
        w.u64Le(linkedit_size); // filesize
        w.u32Le(VM_PROT_READ);
        w.u32Le(VM_PROT_READ);
        w.u32Le(0); // nsects
        w.u32Le(0); // flags

        // 5. LC_SYMTAB (empty)
        w.u32Le(LC_SYMTAB);
        w.u32Le(symtab_cmd_size);
        w.u32Le(0); // symoff
        w.u32Le(0); // nsyms
        w.u32Le(0); // stroff
        w.u32Le(0); // strsize

        // 6. LC_DYSYMTAB (empty)
        w.u32Le(LC_DYSYMTAB);
        w.u32Le(dysymtab_cmd_size);
        for (0..18) |_| w.u32Le(0);

        // 7. LC_LOAD_DYLINKER (/usr/lib/dyld)
        w.u32Le(LC_LOAD_DYLINKER);
        w.u32Le(dylinker_cmd_size);
        w.u32Le(12); // name offset
        w.paddedCString(DYLD_PATH, dylinker_cmd_size - 12);

        // 8. LC_UUID (filled deterministically after parallel page hashing so we never
        // re-hash tens of megabytes of payload serially on 1 core).
        w.u32Le(LC_UUID);
        w.u32Le(uuid_cmd_size);
        const uuid_pos = w.pos;
        w.pos += 16;

        // 9. LC_BUILD_VERSION (macOS 14.0)
        w.u32Le(LC_BUILD_VERSION);
        w.u32Le(build_ver_cmd_size);
        w.u32Le(PLATFORM_MACOS);
        w.u32Le(MIN_MACOS_14_0);
        w.u32Le(MIN_MACOS_14_0);
        w.u32Le(0); // ntools

        // 10. LC_MAIN
        w.u32Le(LC_MAIN);
        w.u32Le(main_cmd_size);
        w.u64Le(self.entry); // entryoff relative to __TEXT
        w.u64Le(0); // stacksize (default)

        // 11. LC_LOAD_DYLIB (/usr/lib/libSystem.B.dylib)
        loadDylib(w, LIBSYSTEM_PATH, 0x0547_0000, 0x0001_0000);
        for (libraries) |path| loadDylib(w, path, 0, 0);

        if (has_got) {
            w.u32Le(LC_DYLD_CHAINED_FIXUPS);
            w.u32Le(fixups_cmd_size);
            w.u32Le(@intCast(fixups_off));
            w.u32Le(@intCast(fixups_size));
        }

        // LC_CODE_SIGNATURE
        w.u32Le(LC_CODE_SIGNATURE);
        w.u32Le(codesig_cmd_size);
        w.u32Le(sig_off);
        w.u32Le(sig_size);

        std.debug.assert(w.pos == mach_hdr_size + sizeofcmds);

        return uuid_pos;
    }
};
pub fn writeUuid(out: *[16]u8, identifier: []const u8, content: []const u8) void {
    var uuid_hasher = std.crypto.hash.sha2.Sha256.init(.{});
    uuid_hasher.update(identifier);
    uuid_hasher.update(content);
    const uuid_digest = uuid_hasher.finalResult();
    var uuid_bytes: [16]u8 = uuid_digest[0..16].*;
    uuid_bytes[6] = (uuid_bytes[6] & 0x0F) | 0x40; // UUIDv4-formatted deterministic digest
    uuid_bytes[8] = (uuid_bytes[8] & 0x3F) | 0x80;

    out.* = uuid_bytes;
}

test "rust.code Mach-O imports name the library that holds each symbol" {
    const emit = @import("macho.zig").emitExecutable;
    const t = std.testing;
    const a = t.allocator;
    const m = std.macho;
    var code: @import("aarch64.zig").CompiledModule = .{};
    defer code.deinit(a);
    try code.words.append(a, 0xd65f03c0);
    code.code_words = 1;
    try code.fn_byte_offsets.append(a, 0);
    const paths = [_][]const u8{ LIBSYSTEM_PATH, "@rpath/first.dylib", "@loader_path/second.dylib" };
    const symbols = [_][]const u8{ "shared", paths[1] ++ "!shared", paths[2] ++ "!\x01_shared", paths[1] ++ "!shared", LIBSYSTEM_PATH ++ "!shared" };
    const ordinals = [_]u8{ 1, 2, 3, 2, 1 };
    for (symbols) |symbol| try code.extern_syms.append(a, try a.dupe(u8, symbol));
    const image = try emit(a, &code, 0, "imports");
    defer a.free(image);
    const header = std.mem.bytesToValue(m.mach_header_64, image[0..32]);
    var cmds = try m.LoadCommandIterator.init(&header, image[32..]);
    var count: usize = 0;
    var fixups: ?[]const u8 = null;
    while (try cmds.next()) |cmd| switch (cmd.hdr.cmd) {
        .LOAD_DYLIB => {
            try t.expectEqualStrings(paths[count], cmd.getDylibPathName());
            count += 1;
        },
        .DYLD_CHAINED_FIXUPS => {
            const data = cmd.cast(m.linkedit_data_command).?;
            fixups = image[data.dataoff..][0..data.datasize];
        },
        else => {},
    };
    try t.expectEqual(paths.len, count);
    const table = fixups orelse return error.MissingFixups;
    const imports = table[std.mem.readInt(u32, table[8..12], .little)..];
    const names = table[std.mem.readInt(u32, table[12..16], .little)..];
    for (ordinals, 0..) |ordinal, i| {
        const value = std.mem.readInt(u32, imports[i * 4 ..][0..4], .little);
        try t.expectEqual(ordinal, value & 0x1ff);
        try t.expectEqualStrings("_shared", std.mem.sliceTo(names[value >> 9 ..], 0));
    }
    const long: [CS_PAGE_SIZE / 2]u8 = @splat('x');
    var buf: [3][]u8 = undefined;
    for (&buf, "abc") |*s, c| s.* = try std.fmt.allocPrint(a, "{c}/{s}!f", .{ c, long });
    defer for (buf) |s| a.free(s);
    try t.expectError(error.TooManyLibraries, Imports.init(a, &buf, false, null, false));
    for ([_][]const u8{ "", "!f", "lib!", "a\x00b" }) |bad| try t.expectError(error.InvalidSymbol, Imports.init(a, &.{bad}, false, null, false));
}

test "rust.code a library import runs in the JIT and in an executable" {
    if (!@import("builtin").os.tag.isDarwin() or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    const t = std.testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const symbol = try m.internExternSym(a, "/usr/lib/libz.1.dylib!compressBound");
    var b = try ssa.SsaBuilder.init(a, "main", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    try b.ret(try b.callIndirect(try b.externAddr(symbol), .u64, &.{try b.constU64(0)}));
    const id = try m.addFunction(a, try b.finish());
    var code = try @import("aarch64.zig").compileForTest(a, &m);
    defer code.deinit(a);
    var jit = try @import("jit.zig").JitArena.load(a, &code);
    defer jit.deinit();
    const run = try jit.getFn(*const fn () callconv(.c) u64, id);
    try t.expectEqual(13, run());
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    defer a.free(dir);
    const path = try std.fs.path.join(a, &.{ dir, "bound" });
    defer a.free(path);
    try (@import("executable.zig").Image{ .aarch64_macos = code }).write(a, t.io, path, id, "bound");
    const result = try std.process.run(a, t.io, .{ .argv = &.{path} });
    defer a.free(result.stdout);
    defer a.free(result.stderr);
    try t.expectEqual(std.process.Child.Term{ .exited = 13 }, result.term);
}
