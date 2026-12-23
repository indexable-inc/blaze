//! Direct mapped Apple Silicon executable emitter. Fresh file holes supply
//! zero padding for names, segment alignment and the final signature.
const std = @import("std");
const builtin = @import("builtin");
const work_pool = @import("work_pool.zig");
const Sha256 = std.crypto.hash.sha2.Sha256;

pub const has_hw_sha256: bool = builtin.cpu.arch == .aarch64 and builtin.cpu.has(.aarch64, .sha2);

pub const EmitOptions = struct {
    entry_offset: u64 = 0,
    identifier: []const u8 = "blaze_fast",
    parallel_pool: ?*work_pool.WorkPool = null,
};

pub const EmitStats = struct {
    total_file_size: usize,
    code_limit: usize,
    n_code_slots: usize,
    sig_size: u32,
    hw_sha256: bool,
};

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
pub const CS_HASH_SIZE: usize = 32;
const CS_PAGE_SHIFT: u8 = 12;
pub const CS_PAGE_SIZE: usize = 1 << CS_PAGE_SHIFT; // 4 KiB
const CS_SUPERBLOB_HDR: usize = 12 + 8; // magic+len+count + 1 BlobIndex
const CS_CODEDIR_HDR: usize = 88; // through execSegFlags
const CS_ALIGN: usize = 16;

const DYLD_PATH = "/usr/lib/dyld";
const LIBSYSTEM_PATH = "/usr/lib/libSystem.B.dylib";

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
const code_off: usize = alignUp64(mach_hdr_size + sizeofcmds, 4096);

var sequence = std.atomic.Value(u64).init(0);

pub fn emitMmapMachO(out_path: []const u8, payload: []const u8, opts: EmitOptions) !EmitStats {
    if (builtin.os.tag == .windows) return error.UnsupportedPlatform;
    if (payload.len == 0) return error.EmptyImage;
    if (opts.entry_offset % 4 != 0 or opts.entry_offset +| 4 > payload.len) return error.InvalidEntryOffset;
    if (out_path.len == 0 or std.mem.findScalar(u8, out_path, 0) != null) return error.InvalidPath;
    const identifier = opts.identifier;
    if (payload.len > std.math.maxInt(u32) or identifier.len > std.math.maxInt(u32)) return error.ImageTooLarge;
    if (std.mem.findScalar(u8, identifier, 0) != null) return error.InvalidIdentifier;
    const text_seg_size: u64 = alignUp64(code_off + payload.len, PAGE_SIZE);
    if (text_seg_size > std.math.maxInt(u32)) return error.ImageTooLarge;

    const code_limit: usize = @intCast(text_seg_size);
    const sig_off: u32 = @intCast(text_seg_size);
    const n_code_slots: usize = (code_limit + CS_PAGE_SIZE - 1) / CS_PAGE_SIZE;
    const id_len = identifier.len;
    const hash_offset_in_cd: usize = CS_CODEDIR_HDR + id_len + 1;
    const cd_len: usize = hash_offset_in_cd + n_code_slots * CS_HASH_SIZE;
    const superblob_len: usize = CS_SUPERBLOB_HDR + cd_len;
    if (superblob_len > std.math.maxInt(u32) - (CS_ALIGN - 1)) return error.ImageTooLarge;
    const sig_size: u32 = @intCast((superblob_len + CS_ALIGN - 1) & ~(CS_ALIGN - 1));

    const linkedit_vmsize: u64 = alignUp64(sig_size, PAGE_SIZE);
    const total_file_size: usize = code_limit + sig_size;

    var path_buf: [std.fs.max_path_bytes]u8 = undefined;
    var tmp: [:0]u8 = undefined;
    const fd = while (true) {
        const seq = sequence.fetchAdd(1, .monotonic);
        tmp = std.fmt.bufPrintSentinel(&path_buf, "{s}.tmp.{d}", .{ out_path, seq }, 0) catch return error.NameTooLong;
        break std.posix.openatZ(std.posix.AT.FDCWD, tmp, .{
            .ACCMODE = .RDWR,
            .CREAT = true,
            .EXCL = true,
            .TRUNC = true,
            .CLOEXEC = true,
        }, 0o755) catch |err| switch (err) {
            error.PathAlreadyExists => continue,
            else => return err,
        };
    };
    errdefer _ = std.c.unlink(tmp.ptr);
    {
        errdefer _ = std.c.close(fd);
        if (std.c.ftruncate(fd, @intCast(total_file_size)) != 0) return error.TruncateFailed;
        {
            const mapped = try @import("os_fast.zig").mmap(null, total_file_size, .{ .READ = true, .WRITE = true }, .{ .TYPE = .SHARED }, fd, 0);
            defer @import("os_fast.zig").munmap(mapped);
            const hash_start = sig_off + CS_SUPERBLOB_HDR + hash_offset_in_cd;
            const hashes = mapped[hash_start..][0 .. n_code_slots * CS_HASH_SIZE];
            var ctx: Pages = .{
                .mapped = mapped,
                .signature = mapped[sig_off..hash_start],
                .payload = payload,
                .identifier = identifier,
                .entry = opts.entry_offset,
                .code_limit = code_limit,
                .sig_size = sig_size,
                .linkedit_vmsize = linkedit_vmsize,
                .superblob_len = superblob_len,
                .slots = n_code_slots,
                .hashes = hashes,
            };
            ctx.run(opts.parallel_pool);
            const uuid = ctx.uuid;

            var uuid_hasher = Sha256.init(.{});
            uuid_hasher.update(identifier);
            var length: [8]u8 = undefined;
            std.mem.writeInt(u64, &length, payload.len, .little);
            uuid_hasher.update(&length);
            uuid_hasher.update(hashes[CS_HASH_SIZE..]);
            const digest = uuid_hasher.finalResult();
            uuid.* = digest[0..16].*;
            uuid[6] = (uuid[6] & 0x0f) | 0x40;
            uuid[8] = (uuid[8] & 0x3f) | 0x80;
            sha256HashPage(mapped[0..CS_PAGE_SIZE], hashes[0..CS_HASH_SIZE]);
        }
        if (std.c.fchmod(fd, 0o755) != 0) return error.ChmodFailed;
    }
    if (std.c.close(fd) != 0) return error.CloseFailed;
    const dest = try std.posix.toPosixPath(out_path);
    if (std.c.rename(tmp.ptr, &dest) != 0) return error.RenameFailed;
    return .{ .total_file_size = total_file_size, .code_limit = code_limit, .n_code_slots = n_code_slots, .sig_size = sig_size, .hw_sha256 = has_hw_sha256 };
}

fn writeHeader(img: []u8, code_len: usize, entry_rel: u64, text_seg_size: u64, sig_size: u32, linkedit_vmsize: u64) *[16]u8 {
    const sig_off: u32 = @intCast(text_seg_size);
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
    w.u32Le(seg_cmd_size + sect_size);
    w.fixedName("__DATA");
    w.u64Le(data_vmaddr); // vmaddr
    w.u64Le(PAGE_SIZE); // vmsize (16 KiB zero-fill)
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
    w.u64Le(PAGE_SIZE); // size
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
    w.u64Le(data_vmaddr + PAGE_SIZE); // vmaddr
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

    // Reserve LC_UUID until the other pages are signed.
    w.u32Le(LC_UUID);
    w.u32Le(uuid_cmd_size);
    const uuid = img[w.pos..][0..16];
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

    // 12. LC_CODE_SIGNATURE
    w.u32Le(LC_CODE_SIGNATURE);
    w.u32Le(codesig_cmd_size);
    w.u32Le(sig_off);
    w.u32Le(sig_size);

    std.debug.assert(w.pos == mach_hdr_size + sizeofcmds);

    return uuid;
}

/// The image is pre-zeroed, including name padding and C string terminators.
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
    return (v + (a - 1)) & ~(a - 1);
}

pub inline fn alignUp64Checked(v: u64, a: u64) ?u64 {
    const padded = std.math.add(u64, v, a - 1) catch return null;
    return padded & ~(a - 1);
}

pub inline fn alignUp64(v: u64, a: u64) u64 {
    return (v + (a - 1)) & ~(a - 1);
}

/// Zig's SHA-256 uses SHA256H/H2 on AArch64 targets with SHA2.
pub fn sha256HashPage(page: *const [CS_PAGE_SIZE]u8, digest: *[CS_HASH_SIZE]u8) void {
    Sha256.hash(page, digest, .{});
}

const CodePages = struct {
    image: []const u8,
    hashes: []u8,

    fn hash(self: *const CodePages, index: usize) void {
        sha256HashPage(self.image[index * CS_PAGE_SIZE ..][0..CS_PAGE_SIZE], self.hashes[index * CS_HASH_SIZE ..][0..CS_HASH_SIZE]);
    }

    fn worker(self: *const CodePages, index: usize, _: *work_pool.WorkerCtx) void {
        self.hash(index);
    }
};

/// Sign the final, patched image, including the header and segment padding.
pub fn hashCodePages(image: []const u8, hashes: []u8) void {
    const slots = image.len / CS_PAGE_SIZE;
    std.debug.assert(image.len % CS_PAGE_SIZE == 0 and hashes.len == slots * CS_HASH_SIZE);
    const pages: CodePages = .{ .image = image, .hashes = hashes };
    if (!builtin.single_threaded and slots >= 8) {
        // Keep worker scratch independent of the caller's image arena.
        const allocator = std.heap.page_allocator;
        var threaded = std.Io.Threaded.init(allocator, .{});
        defer threaded.deinit();
        const pool = work_pool.WorkPool.init(allocator, threaded.io(), @min(8, 1 + slots / 8)) catch |err| {
            std.log.warn("Mach-O signing pool unavailable ({s}), hashing serially", .{@errorName(err)});
            for (0..slots) |i| pages.hash(i);
            return;
        };
        defer pool.deinit();
        pool.parallelFor(slots, &pages, CodePages.worker);
        return;
    }
    for (0..slots) |i| pages.hash(i);
}

const ZERO_PAGE_SHA256 = blk: {
    @setEvalBranchQuota(1_000_000);
    var digest: [CS_HASH_SIZE]u8 = undefined;
    sha256HashPage(&@as([CS_PAGE_SIZE]u8, @splat(0)), &digest);
    break :blk digest;
};

const Pages = struct {
    mapped: []u8,
    signature: []u8,
    payload: []const u8,
    identifier: []const u8,
    entry: u64,
    code_limit: usize,
    sig_size: u32,
    linkedit_vmsize: u64,
    superblob_len: usize,
    slots: usize,
    hashes: []u8,
    uuid: *[16]u8 = undefined,

    fn run(self: *Pages, pool: ?*work_pool.WorkPool) void {
        if (pool) |p| {
            if (self.slots > 4 and p.threadCount() > 1) {
                self.parallel(p);
                return;
            }
        }
        self.copy();
        self.hashRange(1, self.slots);
    }

    fn parallel(ctx: *Pages, pool: *work_pool.WorkPool) void {
        var stack_hashes: [1024 * CS_HASH_SIZE]u8 = undefined;
        const dest = ctx.hashes;
        const staged = dest.len <= stack_hashes.len;
        if (staged) ctx.hashes = stack_hashes[0..dest.len];
        pool.dispatchSplit(ctx, worker0Copy, peerHash);
        if (staged) {
            @memcpy(dest[CS_HASH_SIZE..], ctx.hashes[CS_HASH_SIZE..]);
            ctx.hashes = dest;
        }
    }

    fn worker0Copy(self: *Pages, _: *work_pool.WorkerCtx) void {
        self.copy();
    }

    fn copy(self: *Pages) void {
        self.uuid = writeHeader(self.mapped[0 .. mach_hdr_size + sizeofcmds], self.payload.len, self.entry, self.code_limit, self.sig_size, self.linkedit_vmsize);
        @memcpy(self.mapped[code_off..][0..self.payload.len], self.payload);

        var w: Writer = .{ .buf = self.signature };
        // CS_SuperBlob
        w.u32Be(CSMAGIC_EMBEDDED_SIGNATURE);
        w.u32Be(@intCast(self.superblob_len));
        w.u32Be(1); // count = 1 blob
        // CS_BlobIndex[0]
        w.u32Be(0); // CSSLOT_CODEDIRECTORY
        w.u32Be(CS_SUPERBLOB_HDR); // offset of CodeDirectory inside SuperBlob

        // CS_CodeDirectory (88 bytes fixed header)
        w.u32Be(CSMAGIC_CODEDIRECTORY);
        w.u32Be(@intCast(self.superblob_len - CS_SUPERBLOB_HDR));
        w.u32Be(CS_SUPPORTSEXECSEG);
        w.u32Be(CS_ADHOC | CS_LINKER_SIGNED);
        w.u32Be(@intCast(CS_CODEDIR_HDR + self.identifier.len + 1)); // hashOffset
        w.u32Be(CS_CODEDIR_HDR); // identOffset
        w.u32Be(0); // nSpecialSlots
        w.u32Be(@intCast(self.slots)); // nCodeSlots
        w.u32Be(@intCast(self.code_limit)); // codeLimit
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
        w.u64Be(self.code_limit); // execSegLimit
        w.u64Be(CS_EXECSEG_MAIN_BINARY); // execSegFlags

        // Identifier C-string
        w.bytes(self.identifier);
        w.u8Byte(0);

        std.debug.assert(w.pos == w.buf.len);
    }

    fn peerHash(self: *Pages, index: usize, count: usize, _: *work_pool.WorkerCtx) void {
        const pages = self.slots - 1;
        self.hashRange(1 + pages * index / count, 1 + pages * (index + 1) / count);
    }

    fn hashRange(self: *const Pages, begin: usize, end: usize) void {
        for (begin..end) |page| {
            const source = page * CS_PAGE_SIZE - code_off;
            const out = self.hashes[page * CS_HASH_SIZE ..][0..CS_HASH_SIZE];
            if (source + CS_PAGE_SIZE <= self.payload.len) {
                sha256HashPage(self.payload[source..][0..CS_PAGE_SIZE], out);
            } else if (source < self.payload.len) {
                const tail = self.payload[source..];
                var padded: [CS_PAGE_SIZE]u8 = undefined;
                @memcpy(padded[0..tail.len], tail);
                @memset(padded[tail.len..], 0);
                sha256HashPage(&padded, out);
            } else {
                out.* = ZERO_PAGE_SHA256;
            }
        }
    }
};

pub fn makeExit42Payload(allocator: std.mem.Allocator, target_code_limit: usize) ![]u8 {
    if (target_code_limit > std.math.maxInt(u32)) return error.ImageTooLarge;
    if (target_code_limit < code_off + 12 or target_code_limit % PAGE_SIZE != 0)
        return error.InvalidCodeLimit;
    const payload = try allocator.alloc(u8, target_code_limit - code_off);
    const exit = [_]u32{ 0xD2800540, 0xD2800030, 0xD4001001 };
    for (0..payload.len / 4) |i| {
        // Pair low and high halves of the word index so pages stay distinct
        // even after the 16-bit immediate wraps.
        const imm: u32 = @intCast(if (i % 2 == 0) i & 0xffff else i >> 16);
        const word = if (i < exit.len) exit[i] else 0xD2800009 | (imm << 5);
        std.mem.writeInt(u32, payload[i * 4 ..][0..4], word, .little);
    }
    return payload;
}
