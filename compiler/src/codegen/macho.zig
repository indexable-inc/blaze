//! Zero-Linker Native Ad-Hoc Signed Apple Silicon Mach-O Emitter.
//!
//! Emits a complete, page-aligned (16 KiB) macOS ARM64 `MH_EXECUTE` Mach-O binary
//! with an embedded `LC_CODE_SIGNATURE` (`CS_SuperBlob` + `CS_CodeDirectory` v0x20400,
//! `CS_ADHOC | CS_LINKER_SIGNED`, `CS_EXECSEG_MAIN_BINARY`, FIPS 180-4 SHA-256 over
//! every 4 KiB code page via `std.crypto.hash.sha2.Sha256`) that passes
//! `codesign --verify --strict` and executes natively on Apple Silicon without `ld64` or `codesign`.

const std = @import("std");
const builtin = @import("builtin");
const Allocator = std.mem.Allocator;
const Sha256 = std.crypto.hash.sha2.Sha256;
const parallel_macho = @import("../fast/parallel_macho.zig");
const work_pool = @import("../fast/work_pool.zig");
const aarch64 = @import("aarch64.zig");
const ssa = @import("../ir/ssa/mod.zig");

const CompiledModule = aarch64.CompiledModule;
const FnId = ssa.FnId;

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
const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034;
const S_NON_LAZY_SYMBOL_POINTERS: u32 = 0x6;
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

const PAGE_SIZE: u64 = 16384; // Apple Silicon 16 KiB segment page size
const PAGEZERO_SIZE: u64 = 0x1_0000_0000; // 4 GiB

// Apple Code Signing constants (`<kern/cs_blobs.h>`, big-endian on wire)
const CSMAGIC_EMBEDDED_SIGNATURE: u32 = 0xFADE_0CC0;
const CSMAGIC_CODEDIRECTORY: u32 = 0xFADE_0C02;
const CS_SUPPORTSEXECSEG: u32 = 0x0002_0400;
const CS_ADHOC: u32 = 0x0000_0002;
const CS_LINKER_SIGNED: u32 = 0x0002_0000;
const CS_EXECSEG_MAIN_BINARY: u64 = 0x1;
const CS_HASHTYPE_SHA256: u8 = 2;
const CS_HASH_SIZE = parallel_macho.CS_HASH_SIZE;
const CS_PAGE_SHIFT: u8 = 12;
const CS_PAGE_SIZE = parallel_macho.CS_PAGE_SIZE; // 4 KiB
const CS_SUPERBLOB_HDR: usize = 12 + 8; // magic+len+count + 1 BlobIndex
const CS_CODEDIR_HDR: usize = 88; // through execSegFlags
const CS_ALIGN: usize = 16;

const DYLD_PATH = "/usr/lib/dyld";
const LIBSYSTEM_PATH = "/usr/lib/libSystem.B.dylib";

pub const MachOError = error{
    WorkerPoolUnavailable,
    EmptyImage,
    InvalidEntryFn,
    ImageTooLarge,
    AdrpOutOfRange,
    OutOfMemory,
};

/// Equal-length, disjoint spans. STNP hints that the output is cold. Keep the
/// source temporal because the signing worker immediately hashes it.
fn streamCopyNonTemporal(dst: []u8, src: []const u8) void {
    std.debug.assert(dst.len == src.len);
    var i: usize = 0;
    if (comptime builtin.cpu.arch == .aarch64) {
        while (src.len - i >= 64) : (i += 64) {
            asm volatile (
                \\ldp q0, q1, [%[src]]
                \\ldp q2, q3, [%[src], #32]
                \\stnp q0, q1, [%[dst]]
                \\stnp q2, q3, [%[dst], #32]
                :
                : [src] "r" (src.ptr + i),
                  [dst] "r" (dst.ptr + i),
                : .{ .v0 = true, .v1 = true, .v2 = true, .v3 = true, .memory = true });
        }
    }
    @memcpy(dst[i..], src[i..]);
}

/// Non-header signing slots. The first byte of the payload is page aligned.
/// Workers own disjoint pages and digest slots, including any short last page.
const SigningPages = struct {
    image: []u8,
    payload: []const u8,
    hashes: []u8,

    fn copyRange(self: SigningPages, start: usize, end: usize) void {
        // Apply the threshold to the whole section, even for 4 KiB jobs.
        const dst = self.image[start..end];
        const src = self.payload[start..end];
        if (self.payload.len >= 64 * 1024) streamCopyNonTemporal(dst, src) else @memcpy(dst, src);
    }

    fn copy(self: SigningPages, index: usize, _: *work_pool.WorkerCtx) void {
        const start = index * CS_PAGE_SIZE;
        self.copyRange(start, @min(start + CS_PAGE_SIZE, self.payload.len));
    }

    fn sign(self: SigningPages, index: usize, worker: *work_pool.WorkerCtx) void {
        if (index * CS_PAGE_SIZE < self.payload.len) self.copy(index, worker);
        self.hash(index);
    }

    fn hash(self: SigningPages, index: usize) void {
        // Only unpatched full pages have identical source bytes. Patched
        // images clear payload before signing. Partial pages include padding.
        const start = index * CS_PAGE_SIZE;
        const bytes = if (start + CS_PAGE_SIZE <= self.payload.len)
            self.payload[start..][0..CS_PAGE_SIZE]
        else
            self.image[start..@min(start + CS_PAGE_SIZE, self.image.len)];
        const digest = self.hashes[index * CS_HASH_SIZE ..][0..CS_HASH_SIZE];
        if (bytes.len == CS_PAGE_SIZE) {
            parallel_macho.sha256HashPage(bytes[0..CS_PAGE_SIZE], digest);
        } else {
            Sha256.hash(bytes, digest, .{});
        }
    }
};

test "Mach-O streaming copy preserves unaligned section boundaries and tails" {
    const threshold = 64 * 1024;
    var source: [threshold + 65]u8 align(64) = undefined;
    var output: [threshold + 68]u8 align(64) = undefined;
    for (&source, 0..) |*byte, i| byte.* = @truncate(i ^ (i >> 8));
    for ([_]usize{ threshold - 1, threshold, threshold + 1, threshold + 63, threshold + 64 }) |len| {
        @memset(&output, 0xa5);
        const pages: SigningPages = .{
            .payload = source[1..][0..len],
            .image = output[3..][0..len],
            .hashes = &.{},
        };
        var start: usize = 0;
        while (start < len) : (start += CS_PAGE_SIZE) {
            pages.copyRange(start, @min(start + CS_PAGE_SIZE, len));
        }
        try std.testing.expectEqualSlices(u8, pages.payload, pages.image);
        try std.testing.expectEqual(@as(u8, 0xa5), output[2]);
        try std.testing.expectEqual(@as(u8, 0xa5), output[len + 3]);
    }
}

/// Emits a complete, ad-hoc SHA-256 signed Apple Silicon Mach-O executable image in memory.
pub fn emitExecutable(
    allocator: Allocator,
    compiled: *const CompiledModule,
    entry_fn: FnId,
    identifier: []const u8,
) MachOError![]u8 {
    return emitImage(allocator, compiled, entry_fn, identifier, null);
}

fn emitImage(allocator: Allocator, compiled: *const CompiledModule, entry_fn: FnId, identifier: []const u8, capture: ?*DeltaLayout) MachOError![]u8 {
    const payload = compiled.asBytes();
    if (payload.len == 0) return error.EmptyImage;
    if (entry_fn >= compiled.fn_byte_offsets.items.len) return error.InvalidEntryFn;

    const code_len: u64 = @as(u64, compiled.code_words) * 4;
    const entry_rel: u64 = compiled.fn_byte_offsets.items[entry_fn];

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

    const syms = compiled.extern_syms.items;
    const has_got = syms.len != 0;
    const data_sections: u32 = if (has_got) 2 else 1;
    const fixups_cmd_size: u32 = if (has_got) 16 else 0;
    const ncmds: u32 = if (has_got) 13 else 12;
    const sizeofcmds: u32 =
        seg_cmd_size + // __PAGEZERO
        (seg_cmd_size + sect_size) + // __TEXT + __text
        (seg_cmd_size + data_sections * sect_size) + // __DATA
        fixups_cmd_size +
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
    // ADRP uses 4 KiB PC pages. Match the page-aligned MAP_JIT base.
    const code_off: u64 = alignUp64(mach_hdr_size + sizeofcmds, 4096);
    const text_seg_size: u64 = alignUp64(code_off + payload.len, PAGE_SIZE);
    if (text_seg_size > std.math.maxInt(u32)) return error.ImageTooLarge;

    // Chained binds have 24-bit ordinals and DYLD_CHAINED_IMPORT has 23-bit name offsets.
    if (syms.len > 1 << 24) return error.ImageTooLarge;
    const got_file_size = alignUp64(syms.len * 8, PAGE_SIZE);
    var raw_bss: u64 = PAGE_SIZE;
    if (@hasField(CompiledModule, "bss_size")) raw_bss = @max(raw_bss, @as(u64, compiled.bss_size));
    if (@hasField(CompiledModule, "globals_size")) raw_bss = @max(raw_bss, @as(u64, compiled.globals_size));
    for (compiled.global_patches.items) |gp| {
        const needed = std.math.add(u64, gp.offset, 64) catch return error.ImageTooLarge;
        raw_bss = @max(raw_bss, needed);
    }
    const bss_size = alignUp64Checked(raw_bss, PAGE_SIZE) orelse return error.ImageTooLarge;
    const got_pages: u16 = @intCast(got_file_size / PAGE_SIZE);
    const fixups_off = text_seg_size + got_file_size;
    const starts_offset = 28;
    const segment_offset = 20; // segment count and four offsets
    const segment_size: u32 = 22 + 2 * @as(u32, got_pages);
    const imports_offset = alignUp32(starts_offset + segment_offset + segment_size, 4);
    const symbols_offset = imports_offset + @as(u32, @intCast(syms.len)) * 4;
    var pool_size: u64 = 1;
    for (syms) |name| {
        if (pool_size >= 1 << 23) return error.ImageTooLarge;
        pool_size += name.len + @as(u64, if (std.mem.startsWith(u8, name, "\x01")) 0 else 2);
    }
    const fixups_size = if (has_got) alignUp64(symbols_offset + pool_size, 8) else 0;
    const signature_start = alignUp64(fixups_off + fixups_size, CS_ALIGN);
    if (signature_start > std.math.maxInt(u32)) return error.ImageTooLarge;
    const sig_off: u32 = @intCast(signature_start);
    const code_limit: usize = sig_off;
    const n_code_slots: usize = (code_limit + CS_PAGE_SIZE - 1) / CS_PAGE_SIZE;
    const id_len = identifier.len;
    const hash_offset_in_cd: usize = CS_CODEDIR_HDR + id_len + 1;
    const cd_len: usize = hash_offset_in_cd + n_code_slots * CS_HASH_SIZE;
    const superblob_len: usize = CS_SUPERBLOB_HDR + cd_len;
    const sig_size: u32 = @intCast((superblob_len + CS_ALIGN - 1) & ~(CS_ALIGN - 1));

    const linkedit_size = signature_start - fixups_off + sig_size;
    const linkedit_vmsize: u64 = alignUp64(linkedit_size, PAGE_SIZE);
    const total_file_size: usize = code_limit + sig_size;

    const img = try allocator.alloc(u8, total_file_size);
    errdefer allocator.free(img);
    // The payload copy and page digests overwrite their entire ranges.
    @memset(img[0..@intCast(code_off)], 0);
    @memset(img[@intCast(code_off + payload.len)..sig_off], 0);
    @memset(img[sig_off .. code_limit + CS_SUPERBLOB_HDR + hash_offset_in_cd], 0);
    @memset(img[code_limit + superblob_len ..], 0);

    var w: Writer = .{ .buf = img };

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
    const bss_vmaddr = data_vmaddr + got_file_size;
    w.u32Le(seg_cmd_size + data_sections * sect_size);
    w.fixedName("__DATA");
    w.u64Le(data_vmaddr); // vmaddr
    w.u64Le(std.math.add(u64, got_file_size, bss_size) catch return error.ImageTooLarge);
    w.u64Le(if (has_got) text_seg_size else 0);
    w.u64Le(got_file_size);
    w.u32Le(VM_PROT_READ | VM_PROT_WRITE);
    w.u32Le(VM_PROT_READ | VM_PROT_WRITE);
    w.u32Le(data_sections);
    w.u32Le(0); // flags

    if (has_got) {
        w.fixedName("__got");
        w.fixedName("__DATA");
        w.u64Le(data_vmaddr);
        w.u64Le(syms.len * 8);
        w.u32Le(@intCast(text_seg_size));
        w.u32Le(3);
        w.u32Le(0); // reloff
        w.u32Le(0); // nreloc
        w.u32Le(S_NON_LAZY_SYMBOL_POINTERS);
        for (0..3) |_| w.u32Le(0); // reserved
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
    w.u64Le(code_off + entry_rel); // entryoff relative to __TEXT
    w.u64Le(0); // stacksize (default)

    // 11. LC_LOAD_DYLIB (/usr/lib/libSystem.B.dylib)
    w.u32Le(LC_LOAD_DYLIB);
    w.u32Le(dylib_cmd_size);
    w.u32Le(24); // name offset
    w.u32Le(2); // timestamp
    w.u32Le(0x0547_0000); // current_version (1351.0.0)
    w.u32Le(0x0001_0000); // compatibility_version (1.0.0)
    w.paddedCString(LIBSYSTEM_PATH, dylib_cmd_size - 24);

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

    // Reuse the compiler's team (up to 18 cores). Unpatched images can copy
    // and hash each page together. A relocation can straddle pages, so finish
    // all copies before patching when either relocation list is populated.
    std.debug.assert(code_off == CS_PAGE_SIZE);
    const lease = if (!@import("builtin").single_threaded and n_code_slots >= 16)
        work_pool.acquireSharedPool() catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.WorkerPoolUnavailable,
        }
    else
        null;
    defer if (lease) |held| held.release();
    const hash_start = code_limit + CS_SUPERBLOB_HDR + hash_offset_in_cd;
    const hashes = img[hash_start..][0 .. n_code_slots * CS_HASH_SIZE];
    var pages: SigningPages = .{
        .image = img[CS_PAGE_SIZE..code_limit],
        .payload = payload,
        .hashes = hashes[CS_HASH_SIZE..],
    };
    if (lease) |held| {
        if (compiled.global_patches.items.len != 0 or compiled.extern_patches.items.len != 0) {
            held.pool.parallelForSteal(1 + (payload.len - 1) / CS_PAGE_SIZE, pages, SigningPages.copy);
            pages.payload = &.{};
        }
    } else {
        pages.copyRange(0, payload.len);
        pages.payload = &.{};
    }

    // Patch `.global_addr` sites to PIE-safe PC-relative `ADRP + ADD` targeting `__DATA,__bss`
    // BEFORE SHA-256 CodeDirectory signing!
    for (compiled.global_patches.items) |gp| {
        if (@as(u64, gp.word_idx) * 4 + 16 > payload.len) return error.ImageTooLarge;
        const pc_vm: u64 = PAGEZERO_SIZE + code_off + @as(u64, gp.word_idx) * 4;
        const target_vm = std.math.add(u64, bss_vmaddr, gp.offset) catch return error.ImageTooLarge;
        const pc_page: i64 = @intCast(pc_vm >> 12);
        const target_page: i64 = @intCast(target_vm >> 12);
        const page_delta = std.math.cast(i21, target_page - pc_page) orelse return error.AdrpOutOfRange;
        const page_off: u12 = @intCast(target_vm & 0xFFF);
        const file_off: usize = @intCast(code_off + @as(u64, gp.word_idx) * 4);
        std.mem.writeInt(u32, img[file_off..][0..4], aarch64.enc.adrp(gp.rd, page_delta), .little);
        std.mem.writeInt(u32, img[file_off + 4 ..][0..4], aarch64.enc.addImm(gp.rd, gp.rd, page_off, false), .little);
        std.mem.writeInt(u32, img[file_off + 8 ..][0..4], aarch64.enc.NOP, .little);
        std.mem.writeInt(u32, img[file_off + 12 ..][0..4], aarch64.enc.NOP, .little);
    }

    if (has_got) {
        w.pos = @intCast(fixups_off);
        w.u32Le(0); // fixups_version
        w.u32Le(starts_offset);
        w.u32Le(imports_offset);
        w.u32Le(symbols_offset);
        w.u32Le(@intCast(syms.len));
        w.u32Le(1); // DYLD_CHAINED_IMPORT
        w.u32Le(0); // uncompressed names

        w.u32Le(4); // only __DATA has chains
        w.u32Le(0);
        w.u32Le(0);
        w.u32Le(segment_offset);
        w.u32Le(0);
        w.u32Le(segment_size);
        w.u16Le(@intCast(PAGE_SIZE));
        w.u16Le(6); // DYLD_CHAINED_PTR_64_OFFSET
        w.u64Le(text_seg_size);
        w.u32Le(0);
        w.u16Le(got_pages);
        for (0..got_pages) |_| w.u16Le(0); // first slot starts each page

        var got: Writer = .{ .buf = img, .pos = @intCast(text_seg_size) };
        var pool: Writer = .{ .buf = img[@intCast(fixups_off + symbols_offset)..], .pos = 1 };
        w.pos = @intCast(fixups_off + imports_offset);
        for (syms, 0..) |name, k| {
            const next: u64 = if (k + 1 < syms.len and (k + 1) % (PAGE_SIZE / 8) != 0) 2 else 0;
            got.u64Le((@as(u64, 1) << 63) | (next << 51) | k);
            w.u32Le((@as(u32, @intCast(pool.pos)) << 9) | 1); // libSystem ordinal
            if (std.mem.startsWith(u8, name, "\x01")) {
                pool.bytes(name[1..]);
            } else {
                pool.u8Byte('_');
                pool.bytes(name);
            }
            pool.u8Byte(0);
        }
        std.debug.assert(pool.pos == pool_size);
    }

    for (compiled.extern_patches.items) |ep| {
        if (@as(u64, ep.word_idx) * 4 + 16 > payload.len or ep.sym_id >= syms.len) return error.ImageTooLarge;
        w.pos = @intCast(code_off + @as(u64, ep.word_idx) * 4);
        const pc_vm: u64 = PAGEZERO_SIZE + w.pos;
        const target_vm = data_vmaddr + @as(u64, ep.sym_id) * 8;
        const pc_page: i64 = @intCast(pc_vm >> 12);
        const target_page: i64 = @intCast(target_vm >> 12);
        const page_delta = std.math.cast(i21, target_page - pc_page) orelse return error.AdrpOutOfRange;
        w.u32Le(aarch64.enc.adrp(ep.rd, page_delta));
        w.u32Le(aarch64.enc.ldr64Imm(ep.rd, ep.rd, @intCast((target_vm & 0xFFF) >> 3)));
        w.u32Le(aarch64.enc.NOP);
        w.u32Le(aarch64.enc.NOP);
    }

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
    // Chained fixups can leave a partial final page. Sign exactly its file bytes.
    // Hash pages 1..N in parallel first (page 0 holds LC_UUID), derive LC_UUID from
    // identifier + non-header page digests (Merkle commitment), then hash page 0.
    std.debug.assert(w.pos == hash_start);
    if (lease) |held| {
        held.pool.parallelForSteal(n_code_slots - 1, pages, SigningPages.sign);
    } else {
        for (0..n_code_slots - 1) |i| pages.hash(i);
    }

    var uuid_hasher = Sha256.init(.{});
    uuid_hasher.update(identifier);
    if (n_code_slots > 1) uuid_hasher.update(hashes[CS_HASH_SIZE..]);
    const uuid_digest = uuid_hasher.finalResult();
    var uuid_bytes: [16]u8 = uuid_digest[0..16].*;
    uuid_bytes[6] = (uuid_bytes[6] & 0x0F) | 0x40; // UUIDv4-formatted deterministic digest
    uuid_bytes[8] = (uuid_bytes[8] & 0x3F) | 0x80;
    @memcpy(img[uuid_pos..][0..16], &uuid_bytes);

    Sha256.hash(img[0..@min(CS_PAGE_SIZE, code_limit)], hashes[0..CS_HASH_SIZE], .{});

    if (capture) |layout| {
        const offsets = compiled.fn_byte_offsets.items;
        const slots = try allocator.alloc(DeltaLayout.Slot, offsets.len);
        errdefer allocator.free(slots);
        for (slots, offsets, 0..) |*slot, start, i| {
            const end = if (i + 1 < offsets.len) offsets[i + 1] else code_len;
            if (start > end or end > code_len or start % 4 != 0) return error.InvalidEntryFn;
            slot.* = .{ .offset = code_off + start, .capacity = end - start };
        }
        layout.* = .{ .slots = slots, .hash_offset = w.pos, .total_size = img.len, .code_end = code_off + code_len, .uuid_offset = uuid_pos, .uuid = uuid_bytes };
    }
    return img;
}

/// Emits a signed Mach-O binary and writes it to `path` with executable permissions (`0o755`).
pub fn writeExecutableFile(
    allocator: Allocator,
    io: std.Io,
    path: []const u8,
    compiled: *const CompiledModule,
    entry_fn: FnId,
    identifier: []const u8,
) !void {
    const bytes = try emitExecutable(allocator, compiled, entry_fn, identifier);
    defer allocator.free(bytes);

    try publishImage(allocator, io, path, bytes);
}

pub fn publishImage(allocator: Allocator, io: std.Io, path: []const u8, bytes: []const u8) !void {
    // Write to a fresh sibling temporary file and atomically rename into `path`.
    // This preserves any existing binary on failure AND guarantees a brand-new inode
    // so macOS never reuses a stale kernel code-signature (`csblob`) cache entry.
    const pid = if (@import("builtin").os.tag == .windows) std.os.windows.GetCurrentProcessId() else std.c.getpid();
    const tmp_path = try std.fmt.allocPrint(allocator, "{s}.blaze-tmp.{d}", .{ path, pid });
    defer allocator.free(tmp_path);

    {
        const file = try std.Io.Dir.createFileAbsolute(io, tmp_path, .{
            .exclusive = true,
            .permissions = if (@import("builtin").os.tag == .windows) .default_file else .fromMode(0o755),
        });
        errdefer std.Io.Dir.deleteFileAbsolute(io, tmp_path) catch {};
        defer file.close(io);
        try file.writeStreamingAll(io, bytes);
        // Creation normally supplied the final mode. Only change metadata
        // when the caller's umask removed permissions.
        if (builtin.os.tag != .windows and (try file.stat(io)).permissions.toMode() & 0o7777 != 0o755)
            try file.setPermissions(io, .fromMode(0o755));
    }
    errdefer std.Io.Dir.deleteFileAbsolute(io, tmp_path) catch {};
    try std.Io.Dir.renameAbsolute(tmp_path, path, io);
}

const Writer = struct {
    buf: []u8,
    pos: usize = 0,

    inline fn u8Byte(self: *Writer, v: u8) void {
        self.buf[self.pos] = v;
        self.pos += 1;
    }

    inline fn u16Le(self: *Writer, v: u16) void {
        std.mem.writeInt(u16, self.buf[self.pos..][0..2], v, .little);
        self.pos += 2;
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

inline fn alignUp64Checked(v: u64, a: u64) ?u64 {
    const padded = std.math.add(u64, v, a - 1) catch return null;
    return padded & ~(a - 1);
}

inline fn alignUp64(v: u64, a: u64) u64 {
    return (v + a - 1) & ~(a - 1);
}

/// Trusted metadata for one cold image and its descendants. Deltas retain
/// the base UUID and all addresses. Relocation or data changes require a cold link.
pub const DeltaLayout = struct {
    pub const Slot = struct { offset: usize, capacity: usize };
    slots: []const Slot,
    hash_offset: usize,
    total_size: usize,
    code_end: usize,
    uuid_offset: usize,
    uuid: [16]u8,

    pub fn deinit(self: DeltaLayout, allocator: Allocator) void {
        allocator.free(self.slots);
    }
};

pub fn writeDeltaBase(allocator: Allocator, io: std.Io, path: []const u8, compiled: *const CompiledModule, entry_fn: FnId, identifier: []const u8) !DeltaLayout {
    var layout: DeltaLayout = undefined;
    const bytes = try emitImage(allocator, compiled, entry_fn, identifier, &layout);
    defer allocator.free(bytes);
    errdefer layout.deinit(allocator);
    try publishImage(allocator, io, path, bytes);
    return layout;
}

pub const FnPatch = struct {
    fn_id: FnId,
    /// Fully relocated little-endian ARM64 instructions.
    code: []const u8,

    fn before(_: void, lhs: FnPatch, rhs: FnPatch) bool {
        return lhs.fn_id < rhs.fn_id;
    }
};
pub const DeltaStats = struct { dirty_pages: usize };

/// Publish a fresh inode only after every modified page has been signed.
/// Source-order slots let us coalesce pages with constant scratch per patch.
pub fn patchDeltaExecutable(allocator: Allocator, io: std.Io, base_path: []const u8, out_path: []const u8, layout: DeltaLayout, patches: []const FnPatch) !DeltaStats {
    const sorted = try allocator.dupe(FnPatch, patches);
    defer allocator.free(sorted);
    std.mem.sortUnstable(FnPatch, sorted, {}, FnPatch.before);
    var previous_end: usize = CS_PAGE_SIZE;
    for (sorted) |patch| {
        if (patch.fn_id >= layout.slots.len) return error.InvalidEntryFn;
        const slot = layout.slots[patch.fn_id];
        if (patch.code.len > slot.capacity) return error.SlotOverflow;
        if (patch.code.len == 0 or patch.code.len % 4 != 0) return error.InvalidCode;
        if (slot.offset < previous_end or slot.offset % 4 != 0 or slot.capacity % 4 != 0 or slot.offset > layout.code_end or slot.capacity > layout.code_end - slot.offset) return error.InvalidLayout;
        previous_end = slot.offset + slot.capacity;
    }
    if (layout.code_end > layout.hash_offset or layout.hash_offset > layout.total_size or
        ((layout.code_end -| 1) / CS_PAGE_SIZE + 1) > (layout.total_size - layout.hash_offset) / CS_HASH_SIZE) return error.InvalidLayout;

    const dir = std.Io.Dir.cwd();
    var nonce: u64 = undefined;
    io.random(std.mem.asBytes(&nonce));
    const tmp = try std.fmt.allocPrintSentinel(allocator, "{s}.blaze.{x}.tmp", .{ out_path, nonce }, 0);
    defer allocator.free(tmp);
    try @import("../store/artifact_cache.zig").cloneOrCopyFile(io, base_path, tmp);
    errdefer dir.deleteFile(io, tmp) catch |err| std.log.err("cleanup {s}: {s}", .{ tmp, @errorName(err) });
    var dirty: usize = 0;
    {
        const file = try dir.openFile(io, tmp, .{ .mode = .read_write });
        defer file.close(io);
        var uuid: [16]u8 = undefined;
        if (try file.length(io) != layout.total_size or try file.readPositionalAll(io, &uuid, layout.uuid_offset) != uuid.len or !std.mem.eql(u8, &uuid, &layout.uuid)) return error.BaseMismatch;
        const padding: [CS_PAGE_SIZE / 4][4]u8 = @splat(.{ 0x1f, 0x20, 0x03, 0xd5 });
        for (sorted) |patch| {
            const slot = layout.slots[patch.fn_id];
            try file.writePositionalAll(io, patch.code, slot.offset);
            var pos = patch.code.len;
            while (pos < slot.capacity) {
                const n = @min(CS_PAGE_SIZE, slot.capacity - pos);
                try file.writePositionalAll(io, std.mem.asBytes(&padding)[0..n], slot.offset + pos);
                pos += n;
            }
        }
        var next_page: usize = 0;
        for (sorted) |patch| {
            const slot = layout.slots[patch.fn_id];
            next_page = @max(next_page, slot.offset / CS_PAGE_SIZE);
            while (next_page <= (slot.offset + slot.capacity - 1) / CS_PAGE_SIZE) : (next_page += 1) {
                var page: [CS_PAGE_SIZE]u8 = undefined;
                if (try file.readPositionalAll(io, &page, next_page * CS_PAGE_SIZE) != page.len) return error.BaseMismatch;
                var digest: [CS_HASH_SIZE]u8 = undefined;
                parallel_macho.sha256HashPage(&page, &digest);
                try file.writePositionalAll(io, &digest, layout.hash_offset + next_page * CS_HASH_SIZE);
                dirty += 1;
            }
        }
    }
    try dir.rename(tmp, dir, out_path, io);
    return .{ .dirty_pages = dirty };
}

pub const DebugLayout = struct {
    uuid: [16]u8,
    text_addr: u64,
    text_offset: u32,
    text_size: u64,
};

/// Read the signed executable's load commands on demand. The first page
/// suffices for Blaze images, including those restored from the delta cache.
pub fn debugLayout(img: []const u8) error{InvalidMachO}!DebugLayout {
    const invalid = error.InvalidMachO;
    if (img.len < 32 or std.mem.readInt(u32, img[0..4], .little) != MH_MAGIC_64 or
        std.mem.readInt(u32, img[4..8], .little) != CPU_TYPE_ARM64 or
        std.mem.readInt(u32, img[12..16], .little) != MH_EXECUTE) return invalid;
    const ncmds = std.mem.readInt(u32, img[16..20], .little);
    const size = std.mem.readInt(u32, img[20..24], .little);
    if (size > img.len - 32) return invalid;
    var cmds = img[32..][0..size];
    var uuid: ?[16]u8 = null;
    var addr: ?u64 = null;
    var offset: u32 = 0;
    var len: u64 = 0;
    for (0..ncmds) |_| {
        if (cmds.len < 8) return invalid;
        const kind = std.mem.readInt(u32, cmds[0..4], .little);
        const bytes = std.mem.readInt(u32, cmds[4..8], .little);
        if (bytes < 8 or bytes % 8 != 0 or bytes > cmds.len) return invalid;
        const cmd = cmds[0..bytes];
        cmds = cmds[bytes..];
        if (kind == LC_UUID) {
            if (bytes != 24 or uuid != null) return invalid;
            uuid = cmd[8..24].*;
        } else if (kind == LC_SEGMENT_64) {
            if (bytes < 72 or (bytes - 72) % 80 != 0 or
                std.mem.readInt(u32, cmd[64..68], .little) != (bytes - 72) / 80) return invalid;
            if (!std.mem.eql(u8, cmd[8..15], "__TEXT\x00")) continue;
            var sections = cmd[72..];
            while (sections.len != 0) : (sections = sections[80..]) {
                if (!std.mem.eql(u8, sections[0..7], "__text\x00")) continue;
                if (addr != null) return invalid;
                addr = std.mem.readInt(u64, sections[32..40], .little);
                offset = std.mem.readInt(u32, sections[48..52], .little);
                len = std.mem.readInt(u64, sections[40..48], .little);
                if (len == 0 or len > std.math.maxInt(u64) - addr.?) return invalid;
            }
        }
    }
    if (cmds.len != 0) return invalid;
    return .{ .uuid = uuid orelse return invalid, .text_addr = addr orelse return invalid, .text_size = len, .text_offset = offset };
}
