//! Darwin arm64 incremental executable writer. Pair each trusted sidecar with
//! its exact source image. Serialize writers and use a trusted output directory.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Sha256 = std.crypto.hash.sha2.Sha256;
// Mach-O 64-bit ARM64 constants
const wire = @import("../codegen/macho_layout.zig");
const section_start: u32 = @intCast(wire.codeOffset(false, 16));
const nop: u32 = 0xd503_201f;
const max_size = std.math.maxInt(u32);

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
        var w = wire.Writer{ .buf = data };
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
        if (read32(data, 8) != section_start or size % wire.PAGE_SIZE != 0 or
            pages != size / wire.CS_PAGE_SIZE or table < @as(u64, size) + wire.Signature.minimum_header or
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
        if (spec.fn_page_align) pos = wire.alignUp64(pos, wire.CS_PAGE_SIZE);
        const len = try codeBytes(f.code_words);
        const cap = wire.alignUp64(@as(u64, len) + f.slack_bytes, 16);
        if (pos + cap > max_size) return error.ImageTooLarge;
        slot.* = .{ .file_off = @intCast(pos), .capacity = @intCast(cap), .code_len = len };
        pos += cap;
    }
    if (spec.growth_region_bytes != 0) pos = wire.alignUp64(pos, wire.CS_PAGE_SIZE);
    const end = pos + spec.growth_region_bytes;
    const size = wire.alignUp64(@max(end, spec.min_text_bytes), wire.PAGE_SIZE);

    if (size > max_size) return error.ImageTooLarge;
    const signature = try wire.Signature.init(@intCast(size), spec.identifier);
    const pages = signature.slots;
    const table = size + wire.CS_SUPERBLOB_HDR + signature.hash_offset;
    if (size + signature.size > max_size) return error.ImageTooLarge;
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

    const code_off: u64 = section_start;
    const code_limit: usize = cache.text_seg_size;
    const signature = try wire.Signature.init(cache.text_seg_size, identifier);
    const n_code_slots = signature.slots;
    const total_file_size = code_limit + signature.size;

    const img = try allocator.alloc(u8, total_file_size);
    defer allocator.free(img);
    @memset(img, 0);

    var w: wire.Writer = .{ .buf = img };
    const payload = img[code_off..text_seg_size];
    fillNops(payload);
    for (spec.functions, cache.fn_slots) |f, slot| {
        @memcpy(img[slot.file_off..][0..slot.code_len], std.mem.sliceAsBytes(f.code_words));
    }

    const image = wire.Image{
        .code_off = code_off,
        .code_len = code_len,
        .text_size = text_seg_size,
        .entry = cache.fn_slots[spec.entry_fn].file_off,
        .bss_size = wire.PAGE_SIZE,
        .signature = signature,
    };
    const uuid_pos = try image.write(&w);
    const uuid = img[uuid_pos..][0..16];
    wire.writeUuid(uuid, identifier, payload);
    signature.write(&w, text_seg_size);
    // Per-page FIPS 180-4 SHA-256 digests over `[0 .. code_limit)`
    var page_idx: usize = 0;
    while (page_idx < n_code_slots) : (page_idx += 1) {
        const start = page_idx * wire.CS_PAGE_SIZE;
        const end = @min(start + wire.CS_PAGE_SIZE, code_limit);
        var digest: [wire.CS_HASH_SIZE]u8 = undefined;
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
        const start = wire.alignUp64(cache.growth_cursor, 16);
        if (start + len > cache.growth_end) return error.GrowthRegionFull;
        off = @intCast(start);
        std.mem.writeInt(u32, &branch, 0x1400_0000 | try branchBits(slot.file_off, off), .little);
    }

    const write_len = if (grow) len else @max(len, slot.code_len);
    const first = off / wire.CS_PAGE_SIZE;
    const last = (off + write_len - 1) / wire.CS_PAGE_SIZE;
    const entry_page = slot.file_off / wire.CS_PAGE_SIZE;
    const extra: usize = @intFromBool(entry_page != first);
    const count = last - first + 1 + extra;
    const hashes = try allocator.alloc([32]u8, count);
    defer allocator.free(hashes);

    var tmp = try Temporary.create(dst_path, src_path);
    defer tmp.cleanup();
    try writeAll(tmp.fd, std.mem.sliceAsBytes(new_code_words), off);
    var page: [wire.CS_PAGE_SIZE]u8 = undefined;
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
            const n = try readSome(tmp.fd, page[done..], index * wire.CS_PAGE_SIZE + done);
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
