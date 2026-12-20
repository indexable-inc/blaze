//! Darwin arm64 incremental executable writer. Pair each trusted sidecar with
//! its exact source image. Serialize writers and use a trusted output directory.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Sha256 = std.crypto.hash.sha2.Sha256;
// Mach-O 64-bit ARM64 constants
const MH_MAGIC_64: u32 = 0xFEED_FACF;
const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const CPU_SUBTYPE_ARM64_ALL: u32 = 0x0000_0000;
const MH_EXECUTE: u32 = 0x2;
const MH_NOUNDEFS: u32 = 0x1;
const MH_DYLDLINK: u32 = 0x4;
const MH_TWOLEVEL: u32 = 0x80;
const MH_PIE: u32 = 0x0020_0000;

const LC_SYMTAB: u32 = 0x02;
const LC_DYSYMTAB: u32 = 0x0B;
const LC_LOAD_DYLIB: u32 = 0x0C;
const LC_LOAD_DYLINKER: u32 = 0x0E;
const LC_SEGMENT_64: u32 = 0x19;
const LC_UUID: u32 = 0x1B;
const LC_CODE_SIGNATURE: u32 = 0x1D;
const LC_BUILD_VERSION: u32 = 0x32;
const LC_MAIN: u32 = 0x8000_0028;

const VM_PROT_NONE: u32 = 0x0;
const VM_PROT_READ: u32 = 0x1;
const VM_PROT_WRITE: u32 = 0x2;
const VM_PROT_EXEC: u32 = 0x4;

const S_ZEROFILL: u32 = 0x1;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;

const PLATFORM_MACOS: u32 = 1;
const MIN_MACOS_14_0: u32 = 0x000E_0000;

pub const SEGMENT_PAGE_SIZE: u64 = 16384; // Apple Silicon 16 KiB segment page size
const PAGEZERO_SIZE: u64 = 0x1_0000_0000; // 4 GiB

// Apple Code Signing constants (`<kern/cs_blobs.h>`, big-endian on wire)
const CSMAGIC_EMBEDDED_SIGNATURE: u32 = 0xFADE_0CC0;
const CSMAGIC_CODEDIRECTORY: u32 = 0xFADE_0C02;
const CS_SUPPORTSEXECSEG: u32 = 0x0002_0400;
const CS_ADHOC: u32 = 0x0000_0002;
const CS_LINKER_SIGNED: u32 = 0x0002_0000;
const CS_EXECSEG_MAIN_BINARY: u64 = 0x1;
const CS_HASHTYPE_SHA256: u8 = 2;
const CS_HASH_SIZE: usize = 32;
const CS_PAGE_SHIFT: u8 = 12;
pub const CS_PAGE_SIZE: usize = 1 << CS_PAGE_SHIFT; // 4 KiB
const CS_SUPERBLOB_HDR: usize = 12 + 8; // magic+len+count + 1 BlobIndex
const CS_CODEDIR_HDR: usize = 88; // through execSegFlags
const CS_ALIGN: usize = 16;

const DYLD_PATH = "/usr/lib/dyld";
const LIBSYSTEM_PATH = "/usr/lib/libSystem.B.dylib";

const nop: u32 = 0xd503_201f;
const max_size = std.math.maxInt(u32);
const section_start = 768;

pub const FnSlotSpec = struct {
    code_words: []const u32,
    slack_bytes: u32 = 256,
};

pub const FnSlotRecord = struct {
    file_off: u32,
    capacity: u32,
    code_len: u32,
};

pub const EmitSpec = struct {
    functions: []const FnSlotSpec,
    entry_fn: u32 = 0,
    identifier: []const u8 = "blaze_delta",
    min_text_bytes: usize = 0,
    growth_region_bytes: usize = 16384,
    fn_page_align: bool = false,
};

pub const EmitResult = struct {
    cache: CodeDirCache,
    total_bytes: usize,
    cold_pages_hashed: u32,
};

pub const DeltaPatchStats = struct {
    dirty_pages_rehashed: u32,
    bytes_pwritten: usize,
    used_clonefile: bool,
    used_growth_page: bool,
    new_file_off: u32,
};

fn read32(data: []const u8, at: usize) u32 {
    return std.mem.readInt(u32, data[at..][0..4], .little);
}

pub const CodeDirCache = struct {
    code_off: u32,
    text_seg_size: u32,
    hash_table_file_off: u32,
    n_code_slots: u32,
    growth_off: u32,
    growth_cursor: u32,
    growth_end: u32,
    page_hashes: [][32]u8,
    fn_slots: []FnSlotRecord,

    pub fn deinit(self: *CodeDirCache, allocator: Allocator) void {
        allocator.free(self.page_hashes);
        allocator.free(self.fn_slots);
        self.* = undefined;
    }

    // Eight little-endian u32 fields, packed slot triples, then raw hashes.
    const magic = "BLAZECD1";

    pub fn serializeSidecar(self: *const CodeDirCache, allocator: Allocator) ![]u8 {
        const hashes = std.mem.sliceAsBytes(self.page_hashes);
        const data = try allocator.alloc(u8, 40 + self.fn_slots.len * 12 + hashes.len);
        var w = Writer{ .buf = data };
        w.bytes(magic);
        w.u32Le(self.code_off);
        w.u32Le(self.text_seg_size);
        w.u32Le(self.hash_table_file_off);
        w.u32Le(self.n_code_slots);
        w.u32Le(self.growth_off);
        w.u32Le(self.growth_cursor);
        w.u32Le(self.growth_end);
        w.u32Le(@intCast(self.fn_slots.len));
        for (self.fn_slots) |slot| {
            w.u32Le(slot.file_off);
            w.u32Le(slot.capacity);
            w.u32Le(slot.code_len);
        }
        w.bytes(hashes);
        return data;
    }

    pub fn deserializeSidecar(allocator: Allocator, data: []const u8) !CodeDirCache {
        if (data.len < 40 or !std.mem.eql(u8, data[0..8], magic)) return error.InvalidSidecar;
        const size = read32(data, 12);
        const table = read32(data, 16);
        const pages: usize = read32(data, 20);
        const growth = read32(data, 24);
        const cursor = read32(data, 28);
        const end = read32(data, 32);
        const count: usize = read32(data, 36);
        if (read32(data, 8) != section_start or size % SEGMENT_PAGE_SIZE != 0 or
            pages != size / CS_PAGE_SIZE or table < @as(u64, size) + 109 or
            table + pages * 32 > max_size or growth % 16 != 0 or cursor % 4 != 0 or
            growth > cursor or cursor > end or end > size or count == 0 or
            data.len != 40 + count * 12 + pages * 32) return error.InvalidSidecar;

        const slots = try allocator.alloc(FnSlotRecord, count);
        errdefer allocator.free(slots);
        var prev: u64 = section_start;
        for (slots, 0..) |*slot, i| {
            const at = 40 + i * 12;
            slot.* = .{
                .file_off = read32(data, at),
                .capacity = read32(data, at + 4),
                .code_len = read32(data, at + 8),
            };
            if (slot.file_off < prev or slot.file_off % 16 != 0 or slot.capacity % 16 != 0 or
                slot.code_len == 0 or slot.code_len % 4 != 0 or slot.code_len > slot.capacity)
                return error.InvalidSidecar;
            prev = @as(u64, slot.file_off) + slot.capacity;
        }
        if (prev > growth) return error.InvalidSidecar;
        const hashes = try allocator.alloc([32]u8, pages);
        @memcpy(std.mem.sliceAsBytes(hashes), data[40 + count * 12 ..]);
        return .{
            .code_off = section_start,
            .text_seg_size = size,
            .hash_table_file_off = table,
            .n_code_slots = @intCast(pages),
            .growth_off = growth,
            .growth_cursor = cursor,
            .growth_end = end,
            .page_hashes = hashes,
            .fn_slots = slots,
        };
    }
};

fn checkString(s: []const u8) !void {
    for (s) |byte| if (byte == 0) return error.EmbeddedNul;
}

fn codeBytes(words: []const u32) !u32 {
    if (words.len == 0) return error.EmptyFunction;
    if (words.len > max_size / 4) return error.ImageTooLarge;
    return @intCast(words.len * 4);
}

/// Preview uses the same ownership as the emitted cache. Hashes are zero until emission.
pub fn computeLayout(allocator: Allocator, spec: EmitSpec) !CodeDirCache {
    if (spec.entry_fn >= spec.functions.len) return error.InvalidEntryFn;
    if (spec.min_text_bytes > max_size or spec.growth_region_bytes > max_size or
        spec.identifier.len > max_size) return error.ImageTooLarge;
    try checkString(spec.identifier);
    const slots = try allocator.alloc(FnSlotRecord, spec.functions.len);
    errdefer allocator.free(slots);
    var pos: u64 = section_start;
    for (slots, spec.functions) |*slot, f| {
        if (spec.fn_page_align) pos = alignUp64(pos, CS_PAGE_SIZE);
        const len = try codeBytes(f.code_words);
        const cap = alignUp64(@as(u64, len) + f.slack_bytes, 16);
        if (pos + cap > max_size) return error.ImageTooLarge;
        slot.* = .{ .file_off = @intCast(pos), .capacity = @intCast(cap), .code_len = len };
        pos += cap;
    }
    if (spec.growth_region_bytes != 0) pos = alignUp64(pos, CS_PAGE_SIZE);
    const end = pos + spec.growth_region_bytes;
    const size = alignUp64(@max(end, spec.min_text_bytes), SEGMENT_PAGE_SIZE);
    const pages = size / CS_PAGE_SIZE;
    const table = size + CS_SUPERBLOB_HDR + CS_CODEDIR_HDR + spec.identifier.len + 1;
    if (alignUp64(table + pages * 32, CS_ALIGN) > max_size) return error.ImageTooLarge;
    const hashes = try allocator.alloc([32]u8, pages);
    @memset(std.mem.sliceAsBytes(hashes), 0);
    return .{
        .code_off = section_start,
        .text_seg_size = @intCast(size),
        .hash_table_file_off = @intCast(table),
        .n_code_slots = @intCast(pages),
        .growth_off = @intCast(pos),
        .growth_cursor = @intCast(pos),
        .growth_end = @intCast(end),
        .page_hashes = hashes,
        .fn_slots = slots,
    };
}

pub fn fnFileOffset(cache: *const CodeDirCache, fn_id: u32) u32 {
    return cache.fn_slots[fn_id].file_off;
}

fn branchBits(from: u32, to: u32) !u32 {
    const delta = @as(i64, to) - from;
    if (@mod(delta, 4) != 0 or delta < -134217728 or delta >= 134217728)
        return error.BranchOutOfRange;
    return ((to -% from) >> 2) & 0x03ff_ffff;
}

/// Both offsets must be word aligned and within signed imm26 reach.
pub fn blBetween(from_off: u32, to_off: u32) u32 {
    return 0x9400_0000 | (branchBits(from_off, to_off) catch @panic("BL out of range"));
}

pub fn emitSignedMachOFile(allocator: Allocator, out_path: []const u8, spec: EmitSpec) !EmitResult {
    var cache = try computeLayout(allocator, spec);
    errdefer cache.deinit(allocator);
    const identifier = spec.identifier;
    const text_seg_size: u64 = cache.text_seg_size;
    const code_len = text_seg_size - cache.code_off;
    // Calculate load command sizes deterministically (all 8-byte aligned).
    const seg_cmd_size: u32 = 72;
    const sect_size: u32 = 80;
    const dylinker_cmd_size: u32 = alignUp32(12 + @as(u32, @intCast(DYLD_PATH.len + 1)), 8);
    const dylib_cmd_size: u32 = alignUp32(24 + @as(u32, @intCast(LIBSYSTEM_PATH.len + 1)), 8);
    const symtab_cmd_size: u32 = 24;
    const dysymtab_cmd_size: u32 = 80;
    const uuid_cmd_size: u32 = 24;
    const build_ver_cmd_size: u32 = 24;
    const main_cmd_size: u32 = 24;
    const codesig_cmd_size: u32 = 16;

    const ncmds: u32 = 12;
    const sizeofcmds: u32 =
        seg_cmd_size + // __PAGEZERO
        (seg_cmd_size + sect_size) + // __TEXT + __text
        (seg_cmd_size + sect_size) + // __DATA + __bss (zero-fill RW globals: argc/argv)
        seg_cmd_size + // __LINKEDIT
        symtab_cmd_size +
        dysymtab_cmd_size +
        dylinker_cmd_size +
        uuid_cmd_size +
        build_ver_cmd_size +
        main_cmd_size +
        dylib_cmd_size +
        codesig_cmd_size;

    const mach_hdr_size: u32 = 32;
    const code_off: u64 = alignUp64(mach_hdr_size + sizeofcmds, 16);
    const code_limit: usize = @intCast(text_seg_size);
    const sig_off: u32 = @intCast(text_seg_size);
    const n_code_slots: usize = (code_limit + CS_PAGE_SIZE - 1) / CS_PAGE_SIZE;
    const id_len = identifier.len;
    const hash_offset_in_cd: usize = CS_CODEDIR_HDR + id_len + 1;
    const cd_len: usize = hash_offset_in_cd + n_code_slots * CS_HASH_SIZE;
    const superblob_len: usize = CS_SUPERBLOB_HDR + cd_len;
    const sig_size: u32 = @intCast((superblob_len + CS_ALIGN - 1) & ~(CS_ALIGN - 1));

    const linkedit_vmsize: u64 = alignUp64(sig_size, SEGMENT_PAGE_SIZE);
    const total_file_size: usize = code_limit + sig_size;

    const img = try allocator.alloc(u8, total_file_size);
    defer allocator.free(img);
    @memset(img, 0);

    var w: Writer = .{ .buf = img };

    std.debug.assert(code_off == section_start);
    const payload = img[code_off..text_seg_size];
    fillNops(payload);
    for (spec.functions, cache.fn_slots) |f, slot| {
        @memcpy(img[slot.file_off..][0..slot.code_len], std.mem.sliceAsBytes(f.code_words));
    }

    // 1. mach_header_64 (32 bytes)
    w.u32Le(MH_MAGIC_64);
    w.u32Le(CPU_TYPE_ARM64);
    w.u32Le(CPU_SUBTYPE_ARM64_ALL);
    w.u32Le(MH_EXECUTE);
    w.u32Le(ncmds);
    w.u32Le(sizeofcmds);
    w.u32Le(MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE);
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
    w.u32Le(seg_cmd_size + sect_size);
    w.fixedName("__TEXT");
    w.u64Le(PAGEZERO_SIZE); // vmaddr
    w.u64Le(text_seg_size); // vmsize
    w.u64Le(0); // fileoff
    w.u64Le(text_seg_size); // filesize
    w.u32Le(VM_PROT_READ | VM_PROT_EXEC);
    w.u32Le(VM_PROT_READ | VM_PROT_EXEC);
    w.u32Le(1); // nsects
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

    // 3b. LC_SEGMENT_64 __DATA (+ zero-fill section __bss for Darwin argc/argv globals)
    const data_vmaddr: u64 = PAGEZERO_SIZE + text_seg_size;
    w.u32Le(LC_SEGMENT_64);
    w.u32Le(seg_cmd_size + sect_size);
    w.fixedName("__DATA");
    w.u64Le(data_vmaddr); // vmaddr
    w.u64Le(SEGMENT_PAGE_SIZE); // vmsize (16 KiB zero-fill)
    w.u64Le(0); // fileoff
    w.u64Le(0); // filesize
    w.u32Le(VM_PROT_READ | VM_PROT_WRITE);
    w.u32Le(VM_PROT_READ | VM_PROT_WRITE);
    w.u32Le(1); // nsects
    w.u32Le(0); // flags

    // section_64 __bss
    w.fixedName("__bss");
    w.fixedName("__DATA");
    w.u64Le(data_vmaddr); // addr
    w.u64Le(SEGMENT_PAGE_SIZE); // size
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
    w.u64Le(data_vmaddr + SEGMENT_PAGE_SIZE); // vmaddr
    w.u64Le(linkedit_vmsize); // vmsize
    w.u64Le(text_seg_size); // fileoff
    w.u64Le(sig_size); // filesize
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

    // 8. LC_UUID (deterministic SHA-256 of payload + identifier)
    var uuid_hasher = Sha256.init(.{});
    uuid_hasher.update(identifier);
    uuid_hasher.update(payload);
    const uuid_digest = uuid_hasher.finalResult();
    var uuid_bytes: [16]u8 = uuid_digest[0..16].*;
    uuid_bytes[6] = (uuid_bytes[6] & 0x0F) | 0x40; // UUIDv4-formatted deterministic digest
    uuid_bytes[8] = (uuid_bytes[8] & 0x3F) | 0x80;
    w.u32Le(LC_UUID);
    w.u32Le(uuid_cmd_size);
    w.bytes(&uuid_bytes);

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
    w.u64Le(cache.fn_slots[spec.entry_fn].file_off); // entryoff relative to __TEXT
    w.u64Le(0); // stacksize (default)

    // 11. LC_LOAD_DYLIB (/usr/lib/libSystem.B.dylib)
    w.u32Le(LC_LOAD_DYLIB);
    w.u32Le(dylib_cmd_size);
    w.u32Le(24); // name offset
    w.u32Le(2); // timestamp
    w.u32Le(0x0547_0000); // current_version (1351.0.0)
    w.u32Le(0x0001_0000); // compatibility_version (1.0.0)
    w.paddedCString(LIBSYSTEM_PATH, dylib_cmd_size - 24);

    // 12. LC_CODE_SIGNATURE
    w.u32Le(LC_CODE_SIGNATURE);
    w.u32Le(codesig_cmd_size);
    w.u32Le(sig_off);
    w.u32Le(sig_size);

    std.debug.assert(w.pos == mach_hdr_size + sizeofcmds);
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
    w.bytes(identifier);
    w.u8Byte(0);

    // Per-page FIPS 180-4 SHA-256 digests over `[0 .. code_limit)`
    var page_idx: usize = 0;
    while (page_idx < n_code_slots) : (page_idx += 1) {
        const start = page_idx * CS_PAGE_SIZE;
        const end = @min(start + CS_PAGE_SIZE, code_limit);
        var digest: [CS_HASH_SIZE]u8 = undefined;
        Sha256.hash(img[start..end], &digest, .{});
        cache.page_hashes[page_idx] = digest;
        w.bytes(&digest);
    }


    var tmp = try Temporary.create(out_path, null);
    defer tmp.cleanup();
    try writeAll(tmp.fd, img, 0);
    try tmp.publish();
    return .{ .cache = cache, .total_bytes = img.len, .cold_pages_hashed = cache.n_code_slots };
}

const Writer = struct {
    buf: []u8,
    pos: usize = 0,

    inline fn u8Byte(self: *Writer, v: u8) void {
        self.buf[self.pos] = v;
        self.pos += 1;
    }

    inline fn u32Le(self: *Writer, v: u32) void {
        std.mem.writeInt(u32, self.buf[self.pos..][0..4], v, .little);
        self.pos += 4;
    }

    inline fn u64Le(self: *Writer, v: u64) void {
        std.mem.writeInt(u64, self.buf[self.pos..][0..8], v, .little);
        self.pos += 8;
    }

    inline fn u32Be(self: *Writer, v: u32) void {
        std.mem.writeInt(u32, self.buf[self.pos..][0..4], v, .big);
        self.pos += 4;
    }

    inline fn u64Be(self: *Writer, v: u64) void {
        std.mem.writeInt(u64, self.buf[self.pos..][0..8], v, .big);
        self.pos += 8;
    }

    inline fn bytes(self: *Writer, data: []const u8) void {
        @memcpy(self.buf[self.pos .. self.pos + data.len], data);
        self.pos += data.len;
    }

    inline fn fixedName(self: *Writer, name: []const u8) void {
        std.debug.assert(name.len <= 16);
        @memcpy(self.buf[self.pos .. self.pos + name.len], name);
        self.pos += 16;
    }

    inline fn paddedCString(self: *Writer, s: []const u8, total_len: usize) void {
        std.debug.assert(s.len + 1 <= total_len);
        @memcpy(self.buf[self.pos .. self.pos + s.len], s);
        self.pos += total_len;
    }
};

inline fn alignUp32(v: u32, a: u32) u32 {
    return (v + a - 1) & ~(a - 1);
}

inline fn alignUp64(v: u64, a: u64) u64 {
    return (v + a - 1) & ~(a - 1);
}

extern "c" fn clonefile(src: [*:0]const u8, dst: [*:0]const u8, flags: u32) c_int;
extern "c" fn open(path: [*:0]const u8, oflag: c_int, ...) c_int;
extern "c" fn close(fd: c_int) c_int;
extern "c" fn pread(fd: c_int, buf: *anyopaque, nbyte: usize, offset: i64) isize;
extern "c" fn pwrite(fd: c_int, buf: *const anyopaque, nbyte: usize, offset: i64) isize;
extern "c" fn chmod(path: [*:0]const u8, mode: u16) c_int;
extern "c" fn unlink(path: [*:0]const u8) c_int;
extern "c" fn rename(old: [*:0]const u8, new: [*:0]const u8) c_int;
extern "c" fn arc4random_buf(buf: *anyopaque, len: usize) void;
extern "c" fn __error() *c_int;

fn writeAll(fd: c_int, bytes: []const u8, offset: usize) !void {
    var done: usize = 0;
    while (done < bytes.len) {
        const n = pwrite(fd, bytes[done..].ptr, @min(bytes.len - done, 1 << 30), @intCast(offset + done));
        if (n < 0 and __error().* == 4) continue; // EINTR
        if (n <= 0) return error.WriteFailed;
        done += @intCast(n);
    }
}

fn readSome(fd: c_int, bytes: []u8, offset: usize) !usize {
    while (true) {
        const n = pread(fd, bytes.ptr, bytes.len, @intCast(offset));
        if (n >= 0) return @intCast(n);
        if (__error().* != 4) return error.ReadFailed;
    }
}

fn copyFile(src: [*:0]const u8, dst: c_int) !void {
    const fd = open(src, 0);
    if (fd < 0) return error.OpenSourceFailed;
    defer _ = close(fd);
    var buf: [65536]u8 = undefined;
    var pos: usize = 0;
    while (true) {
        const n = try readSome(fd, &buf, pos);
        if (n == 0) return;
        try writeAll(dst, buf[0..n], pos);
        pos += n;
    }
}

const Path = struct {
    buf: [1024]u8 = undefined,

    fn set(self: *Path, path: []const u8) !void {
        if (path.len == 0 or path.len >= self.buf.len) return error.InvalidPath;
        try checkString(path);
        @memcpy(self.buf[0..path.len], path);
        self.buf[path.len] = 0;
    }

    fn z(self: *const Path) [*:0]const u8 {
        return @ptrCast(&self.buf);
    }
};

const Temporary = struct {
    tmp: Path = .{},
    dst: Path = .{},
    fd: c_int = -1,
    cloned: bool = false,
    published: bool = false,

    fn create(dst_path: []const u8, source: ?[]const u8) !Temporary {
        var file: Temporary = .{};
        try file.dst.set(dst_path);
        var nonce: u128 = undefined;
        arc4random_buf(&nonce, @sizeOf(u128));
        var name: [1024]u8 = undefined;
        var dir_len: usize = 0;
        for (dst_path, 0..) |c, i| {
            if (c == '/') dir_len = i + 1;
        }
        try file.tmp.set(try std.fmt.bufPrint(&name, "{s}.blaze-{x}.tmp", .{ dst_path[0..dir_len], nonce }));
        const tmp = file.tmp.z();
        var src: Path = .{};
        if (source) |path| {
            try src.set(path);
            file.cloned = clonefile(src.z(), tmp, 0) == 0;
        }
        // O_EXCL also protects an existing sibling if clonefile failed with EEXIST.
        if (file.cloned) {
            file.fd = open(tmp, 0x0002);
            if (file.fd < 0) {
                _ = unlink(tmp);
                return error.OpenCloneFailed;
            }
        } else {
            file.fd = open(tmp, 0x0002 | 0x0200 | 0x0800, @as(c_int, 0o600));
            if (file.fd < 0) return error.CreateTemporaryFailed;
            errdefer file.cleanup();
            if (source != null) try copyFile(src.z(), file.fd);
        }
        return file;
    }

    fn cleanup(self: *Temporary) void {
        if (self.fd >= 0) _ = close(self.fd);
        if (!self.published) _ = unlink(self.tmp.z());
    }

    fn publish(self: *Temporary) !void {
        const fd = self.fd;
        self.fd = -1;
        if (close(fd) != 0) return error.CloseFailed;
        if (!self.cloned and chmod(self.tmp.z(), 0o755) != 0) return error.ChmodFailed;
        if (rename(self.tmp.z(), self.dst.z()) != 0) return error.RenameFailed;
        self.published = true;
    }
};

fn fillNops(bytes: []u8) void {
    var i: usize = 0;
    while (i < bytes.len) : (i += 4) std.mem.writeInt(u32, bytes[i..][0..4], nop, .little);
}

/// Supply position-independent words or encode PC-relative operands for the
/// selected placement. Growth is bump-only. The original entry stays callable.
/// bytes_pwritten counts patch and signature writes, excluding fallback copying.
pub fn patchFunctionDelta(
    allocator: Allocator,
    src_path: []const u8,
    dst_path: []const u8,
    cache: *CodeDirCache,
    fn_id: u32,
    new_code_words: []const u32,
) !DeltaPatchStats {
    if (fn_id >= cache.fn_slots.len) return error.InvalidFunction;
    const slot = &cache.fn_slots[fn_id];
    const len = try codeBytes(new_code_words);
    const grow = len > slot.capacity;
    var off = slot.file_off;
    var branch: [4]u8 = undefined;
    if (grow) {
        const start = alignUp64(cache.growth_cursor, 16);
        if (start + len > cache.growth_end) return error.GrowthRegionFull;
        off = @intCast(start);
        std.mem.writeInt(u32, &branch, 0x1400_0000 | try branchBits(slot.file_off, off), .little);
    }

    const write_len = if (grow) len else @max(len, slot.code_len);
    const first = off / CS_PAGE_SIZE;
    const last = (off + write_len - 1) / CS_PAGE_SIZE;
    const entry_page = slot.file_off / CS_PAGE_SIZE;
    const extra: usize = @intFromBool(entry_page != first);
    const count = last - first + 1 + extra;
    const hashes = try allocator.alloc([32]u8, count);
    defer allocator.free(hashes);

    var tmp = try Temporary.create(dst_path, src_path);
    defer tmp.cleanup();
    try writeAll(tmp.fd, std.mem.sliceAsBytes(new_code_words), off);
    var page: [CS_PAGE_SIZE]u8 = undefined;
    if (grow) {
        try writeAll(tmp.fd, &branch, slot.file_off);
    } else if (len < write_len) {
        fillNops(&page);
        var pos: usize = len;
        while (pos < write_len) {
            const n = @min(page.len, write_len - pos);
            try writeAll(tmp.fd, page[0..n], off + pos);
            pos += n;
        }
    }

    // Growth follows every slot, so at most one disjoint page precedes the run.
    for (hashes, 0..) |*digest, i| {
        const index = if (i < extra) entry_page else first + i - extra;
        var done: usize = 0;
        while (done < page.len) {
            const n = try readSome(tmp.fd, page[done..], index * CS_PAGE_SIZE + done);
            if (n == 0) return error.TruncatedImage;
            done += n;
        }
        Sha256.hash(&page, digest, .{});
        try writeAll(tmp.fd, digest, cache.hash_table_file_off + index * 32);
    }
    try tmp.publish();

    // Nothing fallible after publication. A failed patch leaves the source cache intact.
    if (extra != 0) cache.page_hashes[entry_page] = hashes[0];
    @memcpy(cache.page_hashes[first .. last + 1], hashes[extra..]);
    if (grow) cache.growth_cursor = off + len;
    slot.code_len = if (grow) 4 else len;
    return .{
        .dirty_pages_rehashed = @intCast(count),
        .bytes_pwritten = @as(usize, write_len) + @as(usize, @intFromBool(grow)) * 4 + count * 32,
        .used_clonefile = tmp.cloned,
        .used_growth_page = grow,
        .new_file_off = off,
    };
}
