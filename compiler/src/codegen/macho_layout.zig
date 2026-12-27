//! Shared arm64 Mach-O wire layout. Callers choose text alignment and UUID input.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const macho = std.macho;
const math = std.math;
const mem = std.mem;
const Allocator = std.mem.Allocator;
const process = std.process;
const testing = std.testing;

const text_segment = "__TEXT";
const data_segment = "__DATA";
// Mach-O 64-bit ARM64 constants
pub const MH_MAGIC_64: u32 = 0xFEED_FACF;
pub const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const CPU_SUBTYPE_ARM64_ALL: u32 = 0x0000_0000;
pub const MH_EXECUTE: u32 = 0x2;
pub const MH_DYLIB: u32 = 0x6;
const MH_NOUNDEFS: u32 = 0x1;
const MH_DYLDLINK: u32 = 0x4;
const MH_TWOLEVEL: u32 = 0x80;
const MH_PIE: u32 = 0x0020_0000;
const MH_NO_REEXPORTED_DYLIBS: u32 = 0x0010_0000;
const MH_HAS_TLV_DESCRIPTORS: u32 = 0x0080_0000;

const LC_SYMTAB: u32 = 0x02;
const LC_DYSYMTAB: u32 = 0x0B;
const LC_LOAD_DYLIB: u32 = 0x0C;
const LC_LOAD_DYLINKER: u32 = 0x0E;
const LC_ID_DYLIB: u32 = 0x0D;
const LC_DYLD_EXPORTS_TRIE: u32 = 0x8000_0033;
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
pub const CS_HASH_SIZE: usize = 32;
const CS_PAGE_SHIFT: u8 = 12;
pub const CS_PAGE_SIZE: usize = 1 << CS_PAGE_SHIFT; // 4 KiB
pub const CS_SUPERBLOB_HDR: usize = 12 + 8; // magic+len+count + 1 BlobIndex
const CS_CODEDIR_HDR: usize = 88; // through execSegFlags
pub const CS_ALIGN: usize = 16;

const DYLD_PATH = "/usr/lib/dyld";
pub const LIBSYSTEM_PATH = "/usr/lib/libSystem.B.dylib";

/// The image is pre-zeroed, including name padding and C string terminators.
pub const Writer = struct {
    buf: []u8,
    pos: usize = 0,

    pub inline fn u8Byte(self: *Writer, v: u8) void {
        self.buf[self.pos] = v;
        self.pos += 1;
    }

    pub inline fn u16Le(self: *Writer, v: u16) void {
        mem.writeInt(u16, self.buf[self.pos..][0..2], v, .little);
        self.pos += 2;
    }

    pub inline fn u32Le(self: *Writer, v: u32) void {
        mem.writeInt(u32, self.buf[self.pos..][0..4], v, .little);
        self.pos += 4;
    }

    pub inline fn u64Le(self: *Writer, v: u64) void {
        mem.writeInt(u64, self.buf[self.pos..][0..8], v, .little);
        self.pos += 8;
    }

    pub inline fn u32Be(self: *Writer, v: u32) void {
        mem.writeInt(u32, self.buf[self.pos..][0..4], v, .big);
        self.pos += 4;
    }

    pub inline fn u64Be(self: *Writer, v: u64) void {
        mem.writeInt(u64, self.buf[self.pos..][0..8], v, .big);
        self.pos += 8;
    }

    pub inline fn bytes(self: *Writer, data: []const u8) void {
        @memcpy(self.buf[self.pos .. self.pos + data.len], data);
        self.pos += data.len;
    }

    pub inline fn fixedName(self: *Writer, name: []const u8) void {
        assert(name.len <= 16);
        @memcpy(self.buf[self.pos .. self.pos + name.len], name);
        self.pos += 16;
    }

    pub inline fn paddedCString(self: *Writer, s: []const u8, total_len: usize) void {
        assert(s.len + 1 <= total_len);
        @memcpy(self.buf[self.pos .. self.pos + s.len], s);
        self.pos += total_len;
    }
};

pub inline fn alignUp32(v: u32, a: u32) u32 {
    return (v + (a - 1)) & ~(a - 1);
}

pub inline fn alignUp64Checked(v: u64, a: u64) ?u64 {
    const padded = math.add(u64, v, a - 1) catch return null;
    return padded & ~(a - 1);
}

pub inline fn alignUp64(v: u64, a: u64) u64 {
    return (v + (a - 1)) & ~(a - 1);
}

// Calculate load command sizes deterministically (all 8-byte aligned).
const seg_cmd_size: u32 = 72;
const sect_size: u32 = 80;
const dylinker_cmd_size: u32 = alignUp32(12 + @as(u32, @intCast(DYLD_PATH.len + 1)), 8);

fn dylibSize(path: []const u8) u32 {
    return alignUp32(24 + @as(u32, @intCast(path.len + 1)), 8);
}

fn loadDylib(
    w: *Writer,
    command: enum(u32) { load = LC_LOAD_DYLIB, id = LC_ID_DYLIB },
    path: []const u8,
    version: u32,
    compatibility: u32,
) void {
    const size = dylibSize(path);
    w.u32Le(@backingInt(command));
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
const exports_cmd_size: u32 = 16;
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
/// A writable segment, from the end of __TEXT.
pub const Segment = struct {
    name: []const u8,
    start: u64,
    end: u64,

    /// Those of a program: its own, between what the loader fills and __DATA, which ends in zeros. `getsectiondata`
    /// finds a section by its segment.
    fn all(
        a: Allocator,
        sections: []const ssa.Section,
        links: u64,
        globals: u64,
        template: u64,
    ) Imports.Error![]const Segment {
        var out: ArrayList(Segment) = .empty;
        errdefer out.deinit(a);
        var end: u64 = 0;
        var own = true;
        for (sections) |s| {
            if (s.len == 0) continue;
            if (mem.eql(u8, s.segment, text_segment) == s.global) return error.UnsupportedSegment;
            if (!s.global) continue;
            if (s.at < end or @as(u64, s.at) + s.len > globals - template) return error.ImageTooLarge;
            defer end = @as(u64, s.at) + s.len;
            if (mem.eql(u8, s.segment, data_segment)) {
                own = false;
                continue;
            }
            if (out.items.len != 0 and own and mem.eql(u8, out.items[out.items.len - 1].name, s.segment)) {
                out.items[out.items.len - 1].end = links + alignUp64(@as(u64, s.at) + s.len, PAGE_SIZE);
                continue;
            }
            if (!own or s.at % PAGE_SIZE != 0) return error.UnsupportedSegment;
            // Pages between two segments are the first one's.
            if (out.items.len != 0) out.items[out.items.len - 1].end = links + s.at;
            for (out.items) |x| if (mem.eql(u8, x.name, s.segment)) return error.UnsupportedSegment;
            try out.append(a, .{
                .name = s.segment,
                .start = links + s.at,
                .end = links + alignUp64(@as(u64, s.at) + s.len, PAGE_SIZE),
            });
        }
        const start = if (out.items.len == 0) 0 else out.items[out.items.len - 1].end;
        // The program fills its last own segment to the end of a page.
        if (start > links + globals - template) return error.UnsupportedSegment;
        // Globals of the compiler's own can stand before all sections.
        if (out.items.len != 0 and out.items[0].start != 0) {
            try out.insert(a, 0, .{ .name = "__DATA_CONST", .start = 0, .end = out.items[0].start });
        }
        try out.append(a, .{ .name = data_segment, .start = start, .end = links + alignUp64(globals, PAGE_SIZE) });
        return out.toOwnedSlice(a);
    }
};

/// How many sections the program names in a segment. An empty one gets no header.
fn named(sections: []const ssa.Section, segment: []const u8) u32 {
    var n: u32 = 0;
    for (sections) |s| n += @intFromBool(s.len != 0 and mem.eql(u8, s.segment, segment));
    return n;
}

/// What the image needs of its libraries and of the program's segments, and the size of all load commands. A name
/// without a library is libSystem's; with `libraries` it is what the first of all that are loaded has, as for a linker
/// that searches them in order. Which one that is depends on the system that runs the image, so the loader looks.
pub const Imports = struct {
    /// Each symbol's library, in symbol order.
    ordinals: []u8,
    /// The libraries to load beside libSystem.
    paths: std.StringArrayHashMapUnmanaged(void),
    segments: []const Segment,
    commands: u32,
    /// Bytes of every symbol name and library path, with terminators.
    pool_size: u64,

    /// A library has no page of zeros, no start and no loader of its own, but a name and a table of what it exports.
    pub const Kind = union(enum) { program, library: []const u8 };
    pub const Error = error{
        InvalidSymbol,
        ImageTooLarge,
        TooManyLibraries,
        UnsupportedSegment,
        UnsupportedLibrary,
        OutOfMemory,
    };

    /// `globals` is their size with the `threads` template at their end.
    pub fn init(
        a: Allocator,
        symbols: []const []const u8,
        fixups: bool,
        globals: u64,
        threads: ?ThreadSections,
        unwinds: bool,
        sections: []const ssa.Section,
        libraries: []const []const u8,
        kind: Kind,
    ) Error!Imports {
        var self: Imports = .{ .ordinals = &.{}, .paths = .empty, .segments = &.{}, .commands = 0, .pool_size = 1 };
        errdefer self.deinit(a);
        self.segments = try Segment.all(
            a,
            sections,
            Image.linksSize(symbols.len, threads),
            globals,
            if (threads) |t| t.template else 0,
        );
        self.ordinals = try a.alloc(u8, symbols.len);
        for (libraries) |path| _ = try self.load(a, path);
        for (symbols, self.ordinals) |symbol, *ordinal| {
            const import = try ssa.Import.parse(symbol);
            if (self.pool_size >= 1 << 23) return error.ImageTooLarge;
            self.pool_size += if (import.literal()) |lit| lit.len + 1 else import.name.len + 2;
            ordinal.* = if (libraries.len == 0) 1 else any;
            const path = import.library orelse continue;
            if (import.fromHost()) {
                // BIND_SPECIAL_DYLIB_MAIN_EXECUTABLE. Only this bind may ask the host.
                ordinal.* = @bitCast(@as(i8, -1));
                continue;
            }
            if (!import.found()) return error.UnsupportedLibrary;
            ordinal.* = try self.load(a, path);
        }
        var headers: u64 = @as(
            u64,
            if (unwinds) 3 else 1,
        ) + 1 + @intFromBool(fixups) + @intFromBool(globals != 0) + if (threads) |t| t.count() else 0;
        for (sections) |s| headers += @intFromBool(s.len != 0);
        var commands: u64 = uuid_cmd_size +
            seg_cmd_size * (2 + self.segments.len) + // and __TEXT and __LINKEDIT
            sect_size * headers +
            @as(u32, if (fixups) 16 else 0) +
            symtab_cmd_size +
            dysymtab_cmd_size +
            build_ver_cmd_size +
            switch (kind) {
                .program => seg_cmd_size + dylinker_cmd_size + main_cmd_size, // __PAGEZERO
                .library => |name| dylibSize(name) + exports_cmd_size,
            } +
            dylibSize(LIBSYSTEM_PATH) +
            codesig_cmd_size;
        for (self.paths.keys()) |path| {
            self.pool_size += path.len + 1;
            commands += dylibSize(path);
        }
        self.commands = math.cast(u32, commands) orelse return error.ImageTooLarge;
        return self;
    }

    /// BIND_SPECIAL_DYLIB_FLAT_LOOKUP
    const any: u8 = @bitCast(@as(i8, -2));

    fn load(self: *Imports, a: Allocator, path: []const u8) Error!u8 {
        if (mem.eql(u8, path, LIBSYSTEM_PATH)) return 1;
        // The kernel refuses a longer one.
        if (path.len >= std.fs.max_path_bytes) return error.UnsupportedLibrary;
        const slot = try self.paths.getOrPut(a, path);
        // dyld reads ordinals above 240 as special negative values.
        if (slot.index + 2 > 240) return error.TooManyLibraries;
        return @intCast(slot.index + 2);
    }

    /// The code starts on the page after the load commands.
    pub fn codeOffset(self: Imports) u64 {
        return alignUp64(mach_hdr_size + @as(u64, self.commands), CS_PAGE_SIZE);
    }

    pub fn deinit(self: *Imports, a: Allocator) void {
        a.free(self.segments);
        a.free(self.ordinals);
        self.paths.deinit(a);
    }
};

pub const Signature = struct {
    identifier: []const u8,
    offset: u32,
    size: u32,
    slots: usize,
    hash_offset: usize,
    blob_len: usize,

    pub fn init(offset: u32, identifier: []const u8) error{ImageTooLarge}!Signature {
        if (identifier.len > math.maxInt(u32)) return error.ImageTooLarge;
        const code_limit: usize = offset;
        const n_code_slots: usize = (code_limit + CS_PAGE_SIZE - 1) / CS_PAGE_SIZE;
        const id_len = identifier.len;
        const hash_offset_in_cd: usize = CS_CODEDIR_HDR + id_len + 1;
        const cd_len: usize = hash_offset_in_cd + n_code_slots * CS_HASH_SIZE;
        const superblob_len: usize = CS_SUPERBLOB_HDR + cd_len;

        const size = alignUp64(superblob_len, CS_ALIGN);
        if (size > math.maxInt(u32)) return error.ImageTooLarge;
        return .{
            .identifier = identifier,
            .offset = offset,
            .size = @intCast(size),
            .slots = n_code_slots,
            .hash_offset = hash_offset_in_cd,
            .blob_len = superblob_len,
        };
    }

    pub fn write(self: Signature, w: *Writer, text_seg_size: u64, program: bool) void {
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
        w.u64Be(if (program) CS_EXECSEG_MAIN_BINARY else 0); // execSegFlags

        // Identifier C-string
        w.bytes(self.identifier);
        w.u8Byte(0);
    }
};

/// The names of the functions, which follow the fixups: 16 bytes for each, then the text. The loader does not read
/// them.
pub const Names = struct {
    at: u64,
    count: u32,
    text: u32,

    pub const empty: Names = .{ .at = 0, .count = 0, .text = 0 };
    pub const row = 16;

    pub fn of(
        at: u64,
        names: []const []const u8,
        starts: []const u32,
        lens: []const u32,
        code_len: u64,
    ) error{ImageTooLarge}!Names {
        // An offset of zero means that there is no name.
        var text: u64 = 1;
        var count: u32 = 0;
        for (names, 0..) |name, i| {
            if (hasCode(starts, lens, i, code_len)) {
                text += if (mem.cutPrefix(u8, name, "\x01")) |lit| lit.len + 1 else name.len + 2;
                count = math.add(u32, count, 1) catch return error.ImageTooLarge;
            }
        }
        if (count == 0) return .{ .at = at, .count = 0, .text = 0 };
        return .{ .at = at, .count = count, .text = math.cast(u32, text) orelse return error.ImageTooLarge };
    }

    /// A function that nothing calls keeps its number, but not its code.
    fn hasCode(starts: []const u32, lens: []const u32, i: usize, code_len: u64) bool {
        if (lens.len == starts.len) return lens[i] != 0;
        return (if (i + 1 < starts.len) starts[i + 1] else code_len) > starts[i];
    }

    fn textAt(self: Names) u64 {
        return self.at + @as(u64, self.count) * row;
    }

    pub fn end(self: Names) u64 {
        return self.textAt() + self.text;
    }

    pub fn write(
        self: Names,
        image: []u8,
        names: []const []const u8,
        starts: []const u32,
        lens: []const u32,
        code: u64,
        code_len: u64,
    ) void {
        if (self.count == 0) return;
        var w: Writer = .{ .buf = image, .pos = @intCast(self.at) };
        var text: Writer = .{ .buf = image[@intCast(self.textAt())..][0..self.text], .pos = 1 };
        for (names, starts, 0..) |name, start, i| {
            if (hasCode(starts, lens, i, code_len)) {
                w.u32Le(@intCast(text.pos));
                w.u8Byte(0x0e); // N_SECT: local, in the section
                w.u8Byte(1); // __text
                w.u16Le(0);
                w.u64Le(PAGEZERO_SIZE + code + start);
                if (mem.cutPrefix(u8, name, "\x01")) |lit| {
                    text.bytes(lit);
                } else {
                    text.u8Byte('_');
                    text.bytes(name);
                }
                text.u8Byte(0);
            }
        }
    }
};

/// What a program that opens a library finds by name, as the loader reads it: one node for the root and one for each
/// name. The loader tries the edges of a node in turn, so names may share a start.
pub const Exports = struct {
    /// Offsets from the header.
    pub const Entry = struct { name: []const u8, at: u64 };

    fn number(out: *ArrayList(u8), a: Allocator, value: u64) !void {
        var v = value;
        while (v >= 0x80) : (v >>= 7) try out.append(a, @as(u8, @truncate(v)) | 0x80);
        try out.append(a, @truncate(v));
    }

    pub fn trie(a: Allocator, entries: []const Entry) error{ OutOfMemory, ImageTooLarge, InvalidSymbol }![]u8 {
        if (entries.len > math.maxInt(u8)) return error.ImageTooLarge;
        var nodes: ArrayList(u8) = .empty;
        defer nodes.deinit(a);
        const starts = try a.alloc(usize, entries.len);
        defer a.free(starts);
        for (entries, starts) |e, *start| {
            start.* = nodes.items.len;
            var info: ArrayList(u8) = .empty;
            defer info.deinit(a);
            try info.append(a, 0); // a regular symbol
            try number(&info, a, e.at);
            try number(&nodes, a, info.items.len);
            try nodes.appendSlice(a, info.items);
            try nodes.append(a, 0); // no edges
        }
        // Five bytes hold each offset, so that the size of the root is known before the offsets are.
        var root: usize = 2;
        for (entries) |e| {
            if (e.name.len == 0 or mem.findScalar(u8, e.name, 0) != null) return error.InvalidSymbol;
            root += e.name.len + 2 + 5;
        }
        var out: ArrayList(u8) = .empty;
        errdefer out.deinit(a);
        try out.appendSlice(a, &.{ 0, @intCast(entries.len) });
        for (entries, starts) |e, start| {
            try out.append(a, '_');
            try out.appendSlice(a, e.name);
            try out.append(a, 0);
            const at = math.cast(u35, root + start) orelse return error.ImageTooLarge;
            for (0..5) |i| {
                try out.append(
                    a,
                    @as(u8, @as(u7, @truncate(at >> @intCast(7 * i)))) | @as(u8, if (i == 4) 0 else 0x80),
                );
            }
        }
        assert(out.items.len == root);
        try out.appendSlice(a, nodes.items);
        return out.toOwnedSlice(a);
    }
};

pub const Image = struct {
    /// Where the names lie that other programs can ask for. Null in a program.
    library: ?struct { exports_at: u64, exports_size: u32 } = null,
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
    sections: []const ssa.Section = &.{},
    imports: *const Imports,
    fixups_size: u64 = 0,
    names: Names = .empty,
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
        const libraries = self.imports.paths.keys();
        const sizeofcmds = self.imports.commands;
        const segments = self.imports.segments;
        const fixups_cmd_size: u32 = if (has_got) 16 else 0;
        const ncmds: u32 = @intCast(@as(
            usize,
            if (has_got) 12 else 11,
        ) + segments.len + libraries.len - @intFromBool(self.library != null));
        // 1. mach_header_64 (32 bytes)
        w.u32Le(MH_MAGIC_64);
        w.u32Le(CPU_TYPE_ARM64);
        w.u32Le(CPU_SUBTYPE_ARM64_ALL);
        w.u32Le(if (self.library != null) MH_DYLIB else MH_EXECUTE);
        w.u32Le(ncmds);
        w.u32Le(sizeofcmds);
        w.u32Le(MH_NOUNDEFS |
            MH_DYLDLINK |
            MH_TWOLEVEL |
            (if (self.library != null) MH_NO_REEXPORTED_DYLIBS else MH_PIE) |
            if (self.threads != null) MH_HAS_TLV_DESCRIPTORS else 0);
        w.u32Le(0); // reserved

        // On the header's page, which the digest that fills it leaves out.
        w.u32Le(LC_UUID);
        w.u32Le(uuid_cmd_size);
        const uuid_pos = w.pos;
        w.pos += 16;

        // 2. LC_SEGMENT_64 __PAGEZERO
        if (self.library == null) {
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
        }

        // 3. LC_SEGMENT_64 __TEXT (+ section __text)
        w.u32Le(LC_SEGMENT_64);
        const text_sections = @as(u32, if (self.unwind != null) 3 else 1) + named(self.sections, text_segment);
        w.u32Le(seg_cmd_size + sect_size * text_sections);
        w.fixedName(text_segment);
        w.u64Le(PAGEZERO_SIZE); // vmaddr
        w.u64Le(text_seg_size); // vmsize
        w.u64Le(0); // fileoff
        w.u64Le(text_seg_size); // filesize
        w.u32Le(VM_PROT_READ | VM_PROT_EXEC);
        w.u32Le(VM_PROT_READ | VM_PROT_EXEC);
        w.u32Le(text_sections); // nsects
        w.u32Le(0); // flags

        // section_64 __text
        w.fixedName("__text");
        w.fixedName(text_segment);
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

        const named_section = struct {
            fn write(out: *Writer, s: ssa.Section, addr: u64, offset: u64) void {
                out.fixedName(s.name);
                out.fixedName(s.segment);
                out.u64Le(addr + s.at);
                out.u64Le(s.len);
                out.u32Le(@intCast(offset + s.at));
                out.u32Le(@ctz(s.alignment));
                for (0..2) |_| out.u32Le(0);
                out.u32Le(@backingInt(s.kind));
                for (0..3) |_| out.u32Le(0);
            }
        }.write;
        for (self.sections) |s| {
            if (!s.global and s.len != 0) named_section(w, s, PAGEZERO_SIZE + code_off + code_len, code_off + code_len);
        }

        if (self.unwind) |u| {
            for ([_][]const u8{
                "__unwind_info",
                "__eh_frame",
            }, [_]u64{ u.index, u.frames }, [_]u64{ u.index_size, u.frames_size }) |name, offset, size| {
                w.fixedName(name);
                w.fixedName(text_segment);
                w.u64Le(PAGEZERO_SIZE + offset);
                w.u64Le(size);
                w.u32Le(@intCast(offset));
                w.u32Le(2);
                for (0..6) |_| w.u32Le(0);
            }
        }

        // 3b. The writable segments
        const data_vmaddr: u64 = PAGEZERO_SIZE + text_seg_size;
        const globals_end = math.add(u64, self.globalsAddress(), self.globals_len) catch return error.ImageTooLarge;
        // The zeros of the thread-locals take addresses, but nothing reads there.
        const thread_end = math.add(u64, globals_end, if (self.threads) |t| t.zeros else 0) catch
            return error.ImageTooLarge;
        const bss_vmaddr = @max(
            data_vmaddr + data_file_size,
            alignUp64Checked(thread_end, PAGE_SIZE) orelse return error.ImageTooLarge,
        );
        const template: u64 = if (self.threads) |t| t.template else 0;
        const thread_section = struct {
            fn write(
                out: *Writer,
                segment: []const u8,
                name: []const u8,
                addr: u64,
                size: u64,
                offset: u64,
                kind: u32,
            ) void {
                out.fixedName(name);
                out.fixedName(segment);
                out.u64Le(addr);
                out.u64Le(size);
                out.u32Le(@intCast(offset));
                out.u32Le(3);
                for (0..2) |_| out.u32Le(0);
                out.u32Le(kind);
                for (0..3) |_| out.u32Le(0);
            }
        }.write;
        // __data is what follows the named sections. What lies before those needs no header.
        var skip: u64 = segments[segments.len - 1].start -| got_file_size;
        for (segments, 0..) |segment, k| {
            const last = k == segments.len - 1;
            // What the loader fills has the first pages to itself. Without any, an empty __got stands in __DATA.
            const links = segment.start == 0 and got_file_size != 0 or last and got_file_size == 0;
            const loaded: ?ThreadSections = if (links) self.threads else null;
            const link_sections = @as(u32, @intFromBool(links and has_got)) + @intFromBool(loaded != null);
            const own = named(self.sections, segment.name);
            const count = link_sections + own + if (last)
                1 + @as(u32, @intFromBool(initialized)) + (if (self.threads) |t| t.count() - 1 else 0)
            else
                0;
            w.u32Le(LC_SEGMENT_64);
            w.u32Le(seg_cmd_size + count * sect_size);
            w.fixedName(segment.name);
            w.u64Le(data_vmaddr + segment.start);
            w.u64Le(if (last)
                math.add(u64, bss_vmaddr - data_vmaddr - segment.start, bss_size) catch return error.ImageTooLarge
            else
                segment.end - segment.start);
            w.u64Le(if (segment.end != segment.start) text_seg_size + segment.start else 0);
            w.u64Le(segment.end - segment.start);
            w.u32Le(VM_PROT_READ | VM_PROT_WRITE);
            w.u32Le(VM_PROT_READ | VM_PROT_WRITE);
            w.u32Le(count);
            w.u32Le(0); // flags

            if (links and has_got) {
                w.fixedName("__got");
                w.fixedName(segment.name);
                w.u64Le(data_vmaddr + segment.start);
                w.u64Le(self.symbols * 8);
                w.u32Le(@intCast(text_seg_size + segment.start));
                w.u32Le(3);
                w.u32Le(0); // reloff
                w.u32Le(0); // nreloc
                w.u32Le(S_NON_LAZY_SYMBOL_POINTERS);
                for (0..3) |_| w.u32Le(0); // reserved
            }
            if (loaded) |t| {
                thread_section(
                    w,
                    segment.name,
                    "__thread_vars",
                    data_vmaddr + self.symbols * 8,
                    @as(u64, t.loaded) * ThreadSections.descriptor_size,
                    text_seg_size + self.symbols * 8,
                    S_THREAD_LOCAL_VARIABLES,
                );
            }
            if (own != 0) {
                for (self.sections) |s| {
                    if (s.len != 0 and mem.eql(u8, s.segment, segment.name)) {
                        named_section(w, s, self.globalsAddress(), text_seg_size + got_file_size);
                        if (last) skip = @as(u64, s.at) + s.len;
                    }
                }
            }
        }
        if (initialized) {
            w.fixedName("__data");
            w.fixedName(data_segment);
            w.u64Le(self.globalsAddress() + skip);
            w.u64Le(self.globals_len - template - skip);
            w.u32Le(@intCast(text_seg_size + got_file_size + skip));
            w.u32Le(if (skip == 0) @ctz(self.globals_alignment) else 0);
            for (0..6) |_| w.u32Le(0);
        }
        if (self.threads) |t| {
            if (template != 0) {
                thread_section(
                    w,
                    data_segment,
                    "__thread_data",
                    globals_end - template,
                    template,
                    text_seg_size + got_file_size + self.globals_len - template,
                    S_THREAD_LOCAL_REGULAR,
                );
            }
            if (t.zeros != 0) {
                thread_section(w, data_segment, "__thread_bss", globals_end, t.zeros, 0, S_THREAD_LOCAL_ZEROFILL);
            }
        }

        // section_64 __bss
        w.fixedName("__bss");
        w.fixedName(data_segment);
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
        w.u64Le(math.add(u64, bss_vmaddr, bss_size) catch return error.ImageTooLarge); // vmaddr
        w.u64Le(linkedit_vmsize); // vmsize
        w.u64Le(fixups_off); // fileoff
        w.u64Le(linkedit_size); // filesize
        w.u32Le(VM_PROT_READ);
        w.u32Le(VM_PROT_READ);
        w.u32Le(0); // nsects
        w.u32Le(0); // flags

        // 5. LC_SYMTAB
        const names = self.names;
        w.u32Le(LC_SYMTAB);
        w.u32Le(symtab_cmd_size);
        w.u32Le(if (names.count == 0) 0 else @intCast(names.at));
        w.u32Le(names.count);
        w.u32Le(if (names.count == 0) 0 else @intCast(names.textAt()));
        w.u32Le(names.text);

        // 6. LC_DYSYMTAB: every symbol is local.
        w.u32Le(LC_DYSYMTAB);
        w.u32Le(dysymtab_cmd_size);
        for ([_]u32{ 0, names.count, names.count, 0, names.count, 0 }) |n| w.u32Le(n);
        for (0..12) |_| w.u32Le(0);

        // 7. LC_LOAD_DYLINKER (/usr/lib/dyld), or the library's own name and what it exports
        if (self.library) |x| {
            loadDylib(w, .id, self.signature.identifier, 0, 0);
            w.u32Le(LC_DYLD_EXPORTS_TRIE);
            w.u32Le(exports_cmd_size);
            w.u32Le(@intCast(x.exports_at));
            w.u32Le(x.exports_size);
        } else {
            w.u32Le(LC_LOAD_DYLINKER);
            w.u32Le(dylinker_cmd_size);
            w.u32Le(12); // name offset
            w.paddedCString(DYLD_PATH, dylinker_cmd_size - 12);
        }

        // 9. LC_BUILD_VERSION (macOS 14.0)
        w.u32Le(LC_BUILD_VERSION);
        w.u32Le(build_ver_cmd_size);
        w.u32Le(PLATFORM_MACOS);
        w.u32Le(MIN_MACOS_14_0);
        w.u32Le(MIN_MACOS_14_0);
        w.u32Le(0); // ntools

        // 10. LC_MAIN
        if (self.library == null) {
            w.u32Le(LC_MAIN);
            w.u32Le(main_cmd_size);
            w.u64Le(self.entry); // entryoff relative to __TEXT
            w.u64Le(0); // stacksize (default)
        }

        // 11. LC_LOAD_DYLIB (/usr/lib/libSystem.B.dylib)
        loadDylib(w, .load, LIBSYSTEM_PATH, 0x0547_0000, 0x0001_0000);
        for (libraries) |path| loadDylib(w, .load, path, 0, 0);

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

        assert(w.pos == mach_hdr_size + sizeofcmds);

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
    const t = testing;
    const a = t.allocator;
    const m = macho;
    var code: @import("aarch64.zig").CompiledModule = .{};
    defer code.deinit(a);
    try code.words.append(a, 0xd65f03c0);
    code.code_words = 1;
    try code.fn_byte_offsets.append(a, 0);
    const paths = [_][]const u8{ LIBSYSTEM_PATH, "@rpath/first.dylib", "@loader_path/second.dylib" };
    const symbols = [_][]const u8{
        "shared",              paths[1] ++ "!shared",       paths[2] ++ "!\x01_shared",
        paths[1] ++ "!shared", LIBSYSTEM_PATH ++ "!shared", "\x01plain",
        "\x01_plain",
    };
    const ordinals = [_]u8{ 1, 2, 3, 2, 1, 1, 1 };
    const expected_names = [_][]const u8{ "_shared", "_shared", "_shared", "_shared", "_shared", "plain", "_plain" };
    for (symbols) |symbol| try code.extern_syms.append(a, try a.dupe(u8, symbol));
    try code.words.appendSlice(a, &.{ 0xd65f03c0, 0xd65f03c0 });
    code.code_words = 3;
    try code.fn_byte_offsets.appendSlice(a, &.{ 4, 8 });
    code.names = &.{ "plain", "\x01raw", "\x01_under" };
    const image = try emit(a, &code, 0, "imports");
    defer a.free(image);
    const header = mem.bytesToValue(m.mach_header_64, image[0..32]);
    var cmds = try m.LoadCommandIterator.init(&header, image[32..]);
    var count: usize = 0;
    var fixups: ?[]const u8 = null;
    var symtab: ?m.symtab_command = null;
    while (try cmds.next()) |cmd| switch (cmd.hdr.cmd) {
        .LOAD_DYLIB => {
            try t.expectEqualStrings(paths[count], cmd.getDylibPathName());
            count += 1;
        },
        .DYLD_CHAINED_FIXUPS => {
            const data = cmd.cast(m.linkedit_data_command).?;
            fixups = image[data.dataoff..][0..data.datasize];
        },
        .SYMTAB => symtab = cmd.cast(m.symtab_command).?,
        else => {},
    };
    const st = symtab orelse return error.MissingSymtab;
    try t.expectEqual(3, st.nsyms);
    for ([_][]const u8{ "_plain", "raw", "_under" }, 0..) |want, i| {
        const strx = mem.readInt(u32, image[st.symoff + i * 16 ..][0..4], .little);
        try t.expectEqualStrings(want, mem.sliceTo(image[st.stroff + strx ..], 0));
    }
    try t.expectEqual(paths.len, count);
    const table = fixups orelse return error.MissingFixups;
    const imports = table[mem.readInt(u32, table[8..12], .little)..];
    const names = table[mem.readInt(u32, table[12..16], .little)..];
    for (ordinals, expected_names, 0..) |ordinal, expected_name, i| {
        const value = mem.readInt(u32, imports[i * 4 ..][0..4], .little);
        try t.expectEqual(ordinal, value & 0x1ff);
        try t.expectEqualStrings(expected_name, mem.sliceTo(names[value >> 9 ..], 0));
    }
    // A name can have the mark that ends a library.
    const odd = try ssa.Import.parse("!stop! now?");
    try t.expect(odd.library == null and odd.weak);
    try t.expectEqualStrings("stop! now", odd.name);
    // A static that can change among the code, and segments of the program that do not have their pages to themselves.
    const Row = struct { []const u8, u32 };
    for ([_][]const Row{
        &.{.{ "__TEXT", 0 }},
        &.{.{ ".own", 8 }},
        &.{ .{ "__DATA", 0 }, .{ ".own", PAGE_SIZE } },
        &.{ .{ ".own", 0 }, .{ ".two", 16 } },
        &.{ .{ ".own", 0 }, .{ ".two", PAGE_SIZE }, .{ ".own", 2 * PAGE_SIZE } },
        &.{.{ ".own", 3 * PAGE_SIZE }},
    }) |rows| {
        var list: [3]ssa.Section = undefined;
        for (rows, list[0..rows.len]) |row, *s| {
            s.* = .{ .segment = row[0], .name = "end", .global = true, .at = row[1], .len = 8, .alignment = 8 };
        }
        try t.expectError(
            error.UnsupportedSegment,
            Imports.init(a, &.{}, false, 3 * PAGE_SIZE + 8, null, false, list[0..rows.len], &.{}, .program),
        );
    }
    for ([_][]const u8{
        "",          "?",      "!",        "lib!",      "lib!?",      "a\x00b",
        "\x01",      "\x01?",  "lib!\x01", "lib!\x01?", "\x01a\x01b", "\x01a\nb",
        "\x01a\x7f", "a\x01b",
    }) |bad| {
        try t.expectError(error.InvalidSymbol, Imports.init(a, &.{bad}, true, 0, null, false, &.{}, &.{}, .program));
    }
}

test "rust.code a library import runs in the JIT and in an executable" {
    if (!@import("builtin").os.tag.isDarwin() or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const symbol = try m.internExternSym(a, "/usr/lib/libz.1.dylib!compressBound");
    var b = try ssa.SsaBuilder.init(a, "main", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    // Data holds two more addresses, zero for a weak symbol that no library has, and an address before a symbol.
    const at = try m.addGlobal(a, &@as([32]u8, @splat(0)), 8);
    for ([_][]const u8{
        "/usr/lib/libz.1.dylib!compressBound", "/usr/lib/libz.1.dylib!compressBound?",
        "blaze_no_such_symbol?",               "/usr/lib/libz.1.dylib!compressBound",
    }, [_]i32{ 0, 0, 0, -300 }, 0..) |name, distance, i| {
        try m.addDataPointer(a, .{
            .at = at + @as(u32, @intCast(i)) * 8,
            .target = .{ .external = .{ .sym = try m.internExternSym(a, name), .distance = distance } },
        });
    }
    const slots = try b.globalAddr(at);
    var sum = try b.callIndirect(try b.externAddr(symbol), .u64, &.{try b.constU64(0)});
    for (0..2) |i| {
        sum = try b.add(sum, try b.callIndirect(try b.load64(slots, @intCast(i * 8)), .u64, &.{try b.constU64(0)}));
    }
    sum = try b.add(sum, try b.sub(try b.load64(slots, 0), try b.load64(slots, 24)));
    try b.ret(try b.add(sum, try b.load64(slots, 16)));
    const id = try m.addFunction(a, try b.finish());
    var code = try @import("aarch64.zig").compileForTest(a, &m);
    defer code.deinit(a);
    var jit = try @import("jit.zig").JitArena.load(a, &code);
    defer jit.deinit();
    const run = try jit.getFn(*const fn () callconv(.c) u64, id);
    try t.expectEqual(339, run());
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    defer a.free(dir);
    const path = try std.fs.path.join(a, &.{ dir, "bound" });
    defer a.free(path);
    try (@import("executable.zig").Image{ .aarch64_macos = code }).write(a, t.io, path, id, "bound");
    const result = try process.run(a, t.io, .{ .argv = &.{path} });
    defer a.free(result.stdout);
    defer a.free(result.stderr);
    try t.expectEqual(process.Child.Term{ .exited = 339 % 256 }, result.term);
}

test "rust.code executables name the sections and functions of the program" {
    const t = testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const list = try m.reserveSection(a, .{
        .segment = "__DATA",
        .name = "__list",
        .kind = .literal_pointers,
        .global = true,
        .at = 0,
        .len = 8,
        .alignment = 8,
    });
    const words = try m.reserveSection(a, .{
        .segment = "__TEXT",
        .name = "__words",
        .global = false,
        .at = 0,
        .len = 5,
        .alignment = 16,
    });
    _ = try m.reserveSection(a, .{
        .segment = "__DATA",
        .name = "__none",
        .global = true,
        .at = 0,
        .len = 0,
        .alignment = 16,
    });
    @memcpy(m.globals.items[list..][0..8], "in order");
    @memcpy(m.rodata.items[words..][0..5], "words");
    _ = try m.addGlobal(a, "behind", 1);
    var b = try ssa.SsaBuilder.init(a, "main", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    try b.ret(try b.constU64(0));
    const id = try m.addFunction(a, try b.finish());
    var code = try @import("aarch64.zig").compileForTest(a, &m);
    defer code.deinit(a);

    code.names = &.{"start_of_all"};
    const image = try @import("macho.zig").emitExecutable(a, &code, id, "named");
    defer a.free(image);
    const header = mem.bytesToValue(macho.mach_header_64, image[0..32]);
    var commands = try macho.LoadCommandIterator.init(&header, image[32..]);
    var found: usize = 0;
    var text: u64 = 0;
    while (try commands.next()) |command| {
        if (command.cast(macho.symtab_command)) |table| {
            if (command.hdr.cmd == .SYMTAB) {
                try t.expectEqual(1, table.nsyms);
                const row = mem.bytesToValue(macho.nlist_64, image[table.symoff..][0..16]);
                try t.expectEqual(text, row.n_value);
                try t.expectEqualStrings("_start_of_all", mem.sliceTo(image[table.stroff + row.n_strx ..], 0));
            }
        }
        if (command.hdr.cmd != .SEGMENT_64) continue;
        for (command.getSections()) |s| {
            if (mem.eql(u8, s.sectName(), "__text")) {
                text = s.addr;
            }
        }
        for (command.getSections()) |s| {
            const bytes = if (s.offset == 0) "" else image[s.offset..][0..@intCast(s.size)];
            const wanted: struct { []const u8, []const u8, u32 } = if (mem.eql(u8, s.sectName(), "__list"))
                .{ "__DATA", "in order", 5 }
            else if (mem.eql(u8, s.sectName(), "__words"))
                .{ "__TEXT", "words", 0 }
            else if (mem.eql(u8, s.sectName(), "__data"))
                .{ "__DATA", "behind", 0 }
            else {
                try t.expect(!mem.eql(u8, s.sectName(), "__none"));
                continue;
            };
            found += 1;
            try t.expectEqualStrings(wanted[0], s.segName());
            try t.expectStringEndsWith(bytes, wanted[1]);
            try t.expectEqual(wanted[2], s.flags);
        }
    }
    try t.expectEqual(3, found);

    // Linux has no segments, and its sections with a name can be written to.
    code.sections[1].deinit(a);
    @constCast(code.sections)[1] = try (ssa.Section{
        .name = "",
        .global = true,
        .at = 0,
        .len = 0,
        .alignment = 1,
    }).owned(a);
    const linux = try @import("elf64.zig").emitExecutable(a, .{ .aarch64 = &code }, id);
    defer a.free(linux);
    const elf = std.elf;
    const top = mem.bytesToValue(elf.Elf64_Ehdr, linux[0..64]);
    const rows = mem.bytesAsSlice(elf.Elf64_Shdr, linux[@intCast(top.e_shoff)..][0 .. @as(usize, top.e_shnum) * 64]);
    const names = linux[@intCast(rows[top.e_shstrndx].sh_offset)..];
    found = 0;
    for (rows) |s| {
        const name = mem.sliceTo(names[s.sh_name..], 0);
        const wanted = if (mem.eql(u8, name, "__list"))
            "in order"
        else if (mem.eql(u8, name, ".data"))
            "behind"
        else
            continue;
        found += 1;
        try t.expectStringEndsWith(linux[@intCast(s.sh_offset)..][0..@intCast(s.sh_size)], wanted);
        try t.expectEqual(0, s.sh_addr % s.sh_addralign);
    }
    try t.expectEqual(2, found);
    for (rows) |s| {
        if (s.sh_type == elf.SHT_SYMTAB) {
            const row = mem.bytesToValue(elf.Elf64_Sym, linux[@intCast(s.sh_offset + 24)..][0..24]);
            const code_row = rows[row.st_shndx];
            try t.expectEqualStrings(
                "start_of_all",
                mem.sliceTo(linux[@intCast(rows[s.sh_link].sh_offset + row.st_name)..], 0),
            );
            try t.expectEqual([2]u64{ code_row.sh_addr, code_row.sh_size }, .{ row.st_value, row.st_size });
            found += 1;
        }
    }
    try t.expectEqual(3, found);
}

test "rust.code an executable has the program's own segments and more headers than a page holds" {
    const t = testing;
    const a = t.allocator;
    const S = *const fn () callconv(.c) u64;
    for ([_]bool{ false, true }) |imports| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const count = 200;
        var name: [8]u8 = undefined;
        var at: [count]u32 = undefined;
        for (&at, 0..) |*x, i| {
            if (i % (count / 2) == 0) try m.startSegment(a);
            x.* = try m.reserveSection(a, .{
                .segment = if (i < count / 2) ".one" else ".two",
                .name = try std.fmt.bufPrint(&name, "n.{d}", .{i}),
                .global = true,
                .at = 0,
                .len = 8,
                .alignment = 8,
            });
        }
        try m.startSegment(a);
        const named_at = try m.reserveSection(a, .{
            .segment = "__DATA",
            .name = "__list",
            .global = true,
            .at = 0,
            .len = 8,
            .alignment = 8,
        });
        // Each word holds the next one's address, and the last one a number.
        for (at, 0..) |x, i| {
            try m.addDataPointer(a, .{ .at = x, .target = .{ .global = if (i + 1 < count) at[i + 1] else named_at } });
        }
        mem.writeInt(u64, m.globals.items[named_at..][0..8], 42, .little);
        var b = try ssa.SsaBuilder.init(a, "main", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        var word = try b.globalAddr(at[0]);
        for (0..count + 1) |_| word = try b.load64(word, 0);
        if (imports) word = try b.callIndirect(try b.externAddr(try m.internExternSym(a, "labs")), .u64, &.{word});
        try b.ret(word);
        const id = try m.addFunction(a, try b.finish());
        var code = try @import("aarch64.zig").compileForTest(a, &m);
        defer code.deinit(a);
        const image = try @import("macho.zig").emitExecutable(a, &code, id, "segments");
        defer a.free(image);
        const header = mem.bytesToValue(macho.mach_header_64, image[0..32]);
        try t.expect(header.sizeofcmds > 4 * CS_PAGE_SIZE);
        var commands = try macho.LoadCommandIterator.init(&header, image[32..]);
        const wanted = [_][]const u8{ "__PAGEZERO", "__TEXT", "__DATA_CONST", ".one", ".two", "__DATA", "__LINKEDIT" };
        var found: usize = 0;
        while (try commands.next()) |command| {
            if (command.hdr.cmd != .SEGMENT_64) continue;
            try t.expectEqualStrings(wanted[found], command.cast(macho.segment_command_64).?.segName());
            for (command.getSections()) |s| try t.expectEqualStrings(wanted[found], s.segName());
            found += 1;
        }
        try t.expectEqual(wanted.len, found);

        if (!@import("builtin").os.tag.isDarwin() or @import("builtin").cpu.arch != .aarch64) continue;
        var jit = try @import("jit.zig").JitArena.load(a, &code);
        defer jit.deinit();
        try t.expectEqual(42, (try jit.getFn(S, id))());
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
        defer a.free(dir);
        const path = try std.fs.path.join(a, &.{ dir, "segments" });
        defer a.free(path);
        try (@import("executable.zig").Image{ .aarch64_macos = code }).write(a, t.io, path, id, "segments");
        for ([_][]const []const u8{
            &.{path},
            &.{ "/usr/bin/codesign", "--verify", "--strict", path },
        }, [_]u8{ 42, 0 }) |argv, status| {
            const result = try process.run(a, t.io, .{ .argv = argv });
            defer a.free(result.stdout);
            defer a.free(result.stderr);
            errdefer std.debug.print("{s}", .{result.stderr});
            try t.expectEqual(process.Child.Term{ .exited = status }, result.term);
        }
    }
}

test "rust.code Mach-O writer preserves field padding and the last aligned offset" {
    var buf: [26]u8 = @splat(0);
    var w: Writer = .{ .buf = &buf };
    w.fixedName("__TEXT");
    w.paddedCString("dyld", alignUp32(5, 8));
    w.u16Le(0x1234);
    try testing.expectEqual(buf.len, w.pos);
    var expected: [26]u8 = @splat(0);
    @memcpy(expected[0..6], "__TEXT");
    @memcpy(expected[16..20], "dyld");
    @memcpy(expected[24..26], "\x34\x12");
    try testing.expectEqualSlices(u8, &expected, &buf);

    const last32 = math.maxInt(u32) - 7;
    const last64 = math.maxInt(u64) - 7;
    try testing.expectEqual(last32, alignUp32(last32, 8));
    try testing.expectEqual(last64, alignUp64(last64, 8));
    try testing.expectEqual(@as(?u64, last64), alignUp64Checked(last64, 8));
    try testing.expectEqual(null, alignUp64Checked(last64 + 1, 8));
}
