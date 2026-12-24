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

const wire = @import("macho_layout.zig");
const Strings = @import("common.zig").Strings;
const macho_unwind = @import("macho_unwind.zig");
const threads = @import("macho_threads.zig");
pub const MachOError = wire.Imports.Error || error{
    InvalidThreadLocal,
    UnsupportedThreadLocal,
    WorkerPoolUnavailable,
    EmptyImage,
    InvalidEntryFn,
    InvalidGlobalAlignment,
    ImageTooLarge,
    AdrpOutOfRange,
    InvalidPatch,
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
        const start = index * wire.CS_PAGE_SIZE;
        self.copyRange(start, @min(start + wire.CS_PAGE_SIZE, self.payload.len));
    }

    fn sign(self: SigningPages, index: usize, worker: *work_pool.WorkerCtx) void {
        if (index * wire.CS_PAGE_SIZE < self.payload.len) self.copy(index, worker);
        self.hash(index);
    }

    fn hash(self: SigningPages, index: usize) void {
        // Only unpatched full pages have identical source bytes. Patched
        // images clear payload before signing. Partial pages include padding.
        const start = index * wire.CS_PAGE_SIZE;
        const bytes = if (start + wire.CS_PAGE_SIZE <= self.payload.len)
            self.payload[start..][0..wire.CS_PAGE_SIZE]
        else
            self.image[start..@min(start + wire.CS_PAGE_SIZE, self.image.len)];
        const digest = self.hashes[index * wire.CS_HASH_SIZE ..][0..wire.CS_HASH_SIZE];
        if (bytes.len == wire.CS_PAGE_SIZE) {
            parallel_macho.sha256HashPage(bytes[0..wire.CS_PAGE_SIZE], digest);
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
        while (start < len) : (start += wire.CS_PAGE_SIZE) {
            pages.copyRange(start, @min(start + wire.CS_PAGE_SIZE, len));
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
    return emitImage(allocator, compiled, .{ .program = entry_fn }, identifier, null);
}

/// Functions that a program finds by name once it has opened the image.
pub const Library = struct {
    pub const Function = struct { name: []const u8, id: FnId };
    /// An import that no other library has. The program that opens this one writes its address there.
    pub const Slot = struct { name: []const u8, sym: u32 };
    functions: []const Function,
    slots: []const Slot,
    /// Session cells keep their code and constants mapped until the host exits.
    lifetime: enum { unloadable, process } = .unloadable,
};

/// `identifier` is also the name under which other images could ask for it.
pub fn emitLibrary(allocator: Allocator, compiled: *const CompiledModule, library: Library, identifier: []const u8) MachOError![]u8 {
    return emitImage(allocator, compiled, .{ .library = library }, identifier, null);
}
const Kind = union(enum) { program: FnId, library: Library };

fn patchHalf(word: *[4]u8, part: ssa.Machine.Ref.Part, pc: u64, target: u64) error{InvalidPatch}!void {
    const old = std.mem.readInt(u32, word, .little);
    std.mem.writeInt(u32, word, aarch64.enc.half(old, part == .low, pc, target) orelse return error.InvalidPatch, .little);
}

fn emitImage(allocator: Allocator, compiled: *const CompiledModule, kind: Kind, identifier: []const u8, capture: ?*DeltaLayout) MachOError![]u8 {
    const payload = compiled.asBytes();
    if (payload.len == 0) return error.EmptyImage;
    const starts_of = compiled.fn_byte_offsets.items;
    switch (kind) {
        .program => |entry| if (entry >= starts_of.len) return error.InvalidEntryFn,
        .library => |x| {
            // The loader never takes an image with thread-locals out of memory again.
            if (x.lifetime == .unloadable and compiled.threads.offsets.len != 0) return error.UnsupportedThreadLocal;
            for (x.functions) |f| if (f.id >= starts_of.len) return error.InvalidEntryFn;
            for (x.slots) |slot| if (slot.sym >= compiled.extern_syms.items.len) return error.InvalidSymbol;
        },
    }

    const code_len: u64 = @as(u64, compiled.code_words) * 4;

    const plan: ?threads.Plan = try .of(compiled.threads, compiled.globals.len);
    const thread_sections: ?wire.ThreadSections = if (plan) |p| p.sections() else null;
    const syms = try allocator.alloc([]const u8, compiled.extern_syms.items.len + @intFromBool(plan != null));
    defer allocator.free(syms);
    if (plan != null) syms[syms.len - 1] = threads.bootstrap;
    for (compiled.extern_syms.items, 0..) |symbol, k| syms[k] = symbol;
    const pointers = compiled.data_pointers;
    // Its offsets wait for the end of the load commands.
    var unwind: ?wire.UnwindSections = if (compiled.unwind.entries.len != 0) .{
        .index = 0,
        .index_size = macho_unwind.size(&compiled.unwind),
        .frames = 0,
        .frames_size = compiled.unwind.len,
        .personality = compiled.unwind.personality != null,
    } else null;
    // ADRP uses 4 KiB PC pages. Match the page-aligned MAP_JIT base.
    if (!ssa.Module.validGlobalAlignment(compiled.globals_alignment)) return error.InvalidGlobalAlignment;
    const has_got = syms.len != 0 or pointers.len != 0 or compiled.unwind.personality != null;
    var imports = try wire.Imports.init(allocator, syms, has_got, compiled.globals.len, @max(compiled.globals_alignment, compiled.threads.alignment), thread_sections, unwind, compiled.sections, compiled.libraries, switch (kind) {
        .program => .program,
        .library => .{ .library = identifier },
    });
    defer imports.deinit(allocator);
    if (compiled.globals.len > std.math.maxInt(u32)) return error.ImageTooLarge;
    const got_file_size = imports.links;
    // To the end of their last page.
    const globals_size = wire.alignUp64(got_file_size + compiled.globals.len, wire.PAGE_SIZE) - got_file_size;
    const code_off = imports.codeOffset();
    const code_end = code_off + payload.len + if (plan) |p| p.codeSize() else 0;
    if (unwind) |*u| {
        u.index = wire.alignUp64(code_end, 4);
        u.frames = code_off + compiled.unwind.frames;
    }
    const text_seg_size: u64 = wire.alignUp64(if (unwind) |u| u.index + u.index_size else code_end, wire.PAGE_SIZE);
    if (text_seg_size > std.math.maxInt(u32)) return error.ImageTooLarge;

    // Chained binds have 24-bit ordinals and DYLD_CHAINED_IMPORT has 23-bit name offsets.
    if (syms.len > 1 << 24) return error.ImageTooLarge;
    var raw_bss: u64 = wire.PAGE_SIZE;
    if (@hasField(CompiledModule, "bss_size")) raw_bss = @max(raw_bss, @as(u64, compiled.bss_size));
    if (@hasField(CompiledModule, "globals_size")) raw_bss = @max(raw_bss, @as(u64, compiled.globals_size));
    for (compiled.global_patches.items) |gp| {
        const offset = switch (gp.target) {
            .global => |offset| offset,
            .thread => |number| {
                _ = try compiled.threads.offset(number);
                continue;
            },
        };
        // The thread-locals' zeros lie where the zeros after the globals would.
        if (plan != null and offset > compiled.globals.len) return error.UnsupportedThreadLocal;
        raw_bss = @max(raw_bss, @as(u64, offset) + 64);
    }
    const bss_size = wire.alignUp64Checked(@max(wire.PAGE_SIZE, raw_bss -| globals_size), wire.PAGE_SIZE) orelse return error.ImageTooLarge;
    const globals_off = text_seg_size + got_file_size;
    const fixups_off = globals_off + globals_size;
    const starts_offset = 28;
    const page = wire.PAGE_SIZE;
    // Of __TEXT, and of __PAGEZERO where there is one.
    const before: u32 = if (kind == .program) 2 else 1;
    // A count and an offset for each segment, then a table for each that has pages with links.
    var chains: u32 = std.mem.alignForward(u32, starts_offset + 4 * (before + 2 + @as(u32, @intCast(imports.segments.len))), 8);
    const first_chain = chains;
    const links_end = wire.alignUp64(got_file_size + if (pointers.len == 0) 0 else @as(u64, pointers[pointers.len - 1].at) + 8, page);
    const chainedPages = struct {
        fn of(segment: wire.Segment, end: u64) error{ImageTooLarge}!u16 {
            return std.math.cast(u16, (@min(segment.end, end) -| segment.start) / wire.PAGE_SIZE) orelse error.ImageTooLarge;
        }
    }.of;
    const chain_size = 22; // before the pages
    for (imports.segments) |segment| {
        const n = try chainedPages(segment, links_end);
        if (n != 0) chains = std.mem.alignForward(u32, chains + chain_size + 2 * @as(u32, n), 8);
    }
    const imports_offset = chains;
    // An import has one distance, so an address after a symbol is an import of its own.
    var distant: usize = 0;
    for (pointers) |p| distant += @intFromBool(p.target == .external and p.target.external.distance != 0);
    if (syms.len + distant > 1 << 24) return error.ImageTooLarge;
    const symbols_offset = std.math.cast(u32, imports_offset + (syms.len + distant) * @as(usize, if (distant == 0) 4 else 8)) orelse return error.ImageTooLarge;
    const pool_size = imports.pool_size;
    const fixups_size = if (has_got) wire.alignUp64(symbols_offset + pool_size, 8) else 0;
    if (compiled.names.len != 0 and compiled.names.len != compiled.fn_byte_offsets.items.len) return error.InvalidSymbol;
    var strings: Strings = .{};
    defer strings.deinit(allocator);
    const names: wire.Names = try .of(allocator, &strings, wire.alignUp64(fixups_off + fixups_size, 8), compiled.names, starts_of, code_len);
    defer allocator.free(names.rows);
    const exports_at = wire.alignUp64(names.end(), 8);
    const exports: []const u8 = switch (kind) {
        .program => &.{},
        .library => |x| blk: {
            const entries = try allocator.alloc(wire.Exports.Entry, x.functions.len + x.slots.len);
            defer allocator.free(entries);
            for (x.functions, entries[0..x.functions.len]) |f, *e| e.* = .{ .name = f.name, .at = code_off + starts_of[f.id] };
            for (x.slots, entries[x.functions.len..]) |slot, *e| e.* = .{ .name = slot.name, .at = text_seg_size + @as(u64, slot.sym) * 8 };
            break :blk try wire.Exports.trie(allocator, entries);
        },
    };
    defer allocator.free(exports);
    const signature_start = wire.alignUp64(if (kind == .program) names.end() else exports_at + exports.len, wire.CS_ALIGN);
    if (signature_start > std.math.maxInt(u32)) return error.ImageTooLarge;
    const sig_off: u32 = @intCast(signature_start);
    const code_limit: usize = sig_off;

    const signature = try wire.Signature.init(sig_off, identifier);
    const n_code_slots = signature.slots;
    const hash_offset_in_cd = signature.hash_offset;
    const superblob_len = signature.blob_len;
    const sig_size = signature.size;
    const total_file_size: usize = code_limit + sig_size;

    const img = try allocator.alloc(u8, total_file_size);
    errdefer allocator.free(img);
    // The payload copy and page digests overwrite their entire ranges.
    @memset(img[0..@intCast(code_off)], 0);
    @memset(img[@intCast(code_off + payload.len)..globals_off], 0);
    @memcpy(img[globals_off..][0..compiled.globals.len], compiled.globals);
    @memset(img[globals_off + compiled.globals.len .. sig_off], 0);
    @memset(img[sig_off .. code_limit + wire.CS_SUPERBLOB_HDR + hash_offset_in_cd], 0);
    @memset(img[code_limit + superblob_len ..], 0);

    var w: wire.Writer = .{ .buf = img };

    const image = wire.Image{
        .code_off = code_off,
        .code_len = code_len,
        .text_size = text_seg_size,
        .entry = switch (kind) {
            .program => |entry| code_off + starts_of[entry],
            .library => 0,
        },
        .library = switch (kind) {
            .program => null,
            .library => .{ .exports_at = exports_at, .exports_size = @intCast(exports.len) },
        },
        .bss_size = bss_size,
        .globals_len = compiled.globals.len,
        .globals_alignment = compiled.globals_alignment,
        .symbols = syms.len,
        .threads = thread_sections,
        .unwind = unwind,
        .sections = compiled.sections,
        .imports = &imports,
        .fixups_size = fixups_size,
        .names = names,
        .signature = signature,
    };
    const uuid_pos = try image.write(&w);
    const uuid = img[uuid_pos..][0..16];
    const data_vmaddr = wire.PAGEZERO_SIZE + text_seg_size;
    const globals_vmaddr = image.globalsAddress();

    // Reuse the compiler's team (up to 18 cores). Unpatched images can copy
    // and hash each page together. A relocation can straddle pages, so finish
    // all copies before patching when either relocation list is populated.
    const lease = if (!@import("builtin").single_threaded and n_code_slots >= 16)
        work_pool.acquireSharedPool() catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.WorkerPoolUnavailable,
        }
    else
        null;
    defer if (lease) |held| held.release();
    const hash_start = code_limit + wire.CS_SUPERBLOB_HDR + hash_offset_in_cd;
    const hashes = img[hash_start..][0 .. n_code_slots * wire.CS_HASH_SIZE];
    const header_pages: usize = @intCast(code_off / wire.CS_PAGE_SIZE);
    var pages: SigningPages = .{
        .image = img[@intCast(code_off)..code_limit],
        .payload = payload,
        .hashes = hashes[header_pages * wire.CS_HASH_SIZE ..],
    };
    if (lease) |held| {
        if (compiled.global_patches.items.len != 0 or compiled.extern_patches.items.len != 0) {
            held.pool.parallelForSteal(1 + (payload.len - 1) / wire.CS_PAGE_SIZE, pages, SigningPages.copy);
            pages.payload = &.{};
        }
    } else {
        pages.copyRange(0, payload.len);
        pages.payload = &.{};
    }

    // Globals share a base across initialized data and trailing zero fill.
    // Relocate before signing so the page digests include the final addresses.
    for (compiled.global_patches.items) |gp| {
        if (@as(u64, gp.word_idx) * 4 + gp.part.words() * 4 > payload.len) return error.ImageTooLarge;
        const pc_vm: u64 = wire.PAGEZERO_SIZE + code_off + @as(u64, gp.word_idx) * 4;
        const target_vm = switch (gp.target) {
            .global => |offset| globals_vmaddr + offset,
            .thread => |number| data_vmaddr + syms.len * 8 + try plan.?.descriptor(number),
        };
        const pc_page: i64 = @intCast(pc_vm >> 12);
        const target_page: i64 = @intCast(target_vm >> 12);
        const page_delta = std.math.cast(i21, target_page - pc_page) orelse return error.AdrpOutOfRange;
        const page_off: u12 = @intCast(target_vm & 0xFFF);
        const file_off: usize = @intCast(code_off + @as(u64, gp.word_idx) * 4);
        // A descriptor is of a whole thread-local, and its address is all that code can ask for.
        switch (gp.part) {
            .site => {},
            .page, .low => if (gp.offset != 0) return error.UnsupportedThreadLocal,
            .near => if (gp.offset != 0 or gp.target == .thread) return error.UnsupportedThreadLocal,
            .high, .upper, .lower => return error.UnsupportedThreadLocal,
        }
        if (gp.part.words() == 1) {
            try patchHalf(img[file_off..][0..4], gp.part, pc_vm, target_vm);
            continue;
        }
        std.mem.writeInt(u32, img[file_off..][0..4], aarch64.enc.adrp(gp.rd, page_delta), .little);
        std.mem.writeInt(u32, img[file_off + 4 ..][0..4], aarch64.enc.addImm(gp.rd, gp.rd, page_off, false), .little);
        if (gp.part == .near) continue;
        const rest: [2]u32 = if (gp.target == .thread) threads.call else @splat(aarch64.enc.NOP);
        for (rest, 2..) |word, k| std.mem.writeInt(u32, img[file_off + k * 4 ..][0..4], word, .little);
    }
    const personality_at = wire.Image.personalityAt(syms.len, thread_sections);
    if (unwind) |u| macho_unwind.write(&compiled.unwind, img[@intCast(u.index)..][0..@intCast(u.index_size)], .{
        .code = @intCast(code_off),
        .end = @intCast(code_off + code_len),
        .personality = std.math.cast(u32, text_seg_size + personality_at) orelse return error.ImageTooLarge,
    });
    if (plan) |p| try p.writeCode(img[@intCast(code_off + payload.len)..], wire.PAGEZERO_SIZE + code_off + payload.len, globals_vmaddr);

    if (has_got) {
        // Every word that the loader fills, in order: imports, then what the thread-locals need, then the function that
        // landing pads ask, then pointers in the globals.
        const Slot = threads.Slot;
        const descriptors = if (plan) |p| p.slotCount() else 0;
        const own = syms.len + descriptors + @intFromBool(compiled.unwind.personality != null);
        const links = try allocator.alloc(Slot, own + pointers.len);
        defer allocator.free(links);
        for (links[0..syms.len], 0..) |*slot, k| slot.* = .{ .at = k * 8, .value = Slot.bind(k) };
        if (plan) |p| p.writeDescriptors(img[@intCast(text_seg_size)..][0..@intCast(got_file_size)], links[syms.len..][0..descriptors], syms.len, code_off + payload.len, text_seg_size);
        var far = syms.len;
        if (compiled.unwind.personality) |offset| links[own - 1] = .{ .at = @intCast(personality_at), .value = code_off + offset };
        for (links[own..], pointers) |*slot, p| slot.* = .{ .at = got_file_size + p.at, .value = switch (p.target) {
            .image => |offset| code_off + offset,
            .global => |offset| globals_vmaddr - wire.PAGEZERO_SIZE + offset,
            .external => |to| blk: {
                if (to.sym >= syms.len) return error.InvalidSymbol;
                if (to.distance == 0) break :blk Slot.bind(to.sym);
                defer far += 1;
                break :blk Slot.bind(far);
            },
        } };
        w.pos = @intCast(fixups_off);
        w.u32Le(0); // fixups_version
        w.u32Le(starts_offset);
        w.u32Le(imports_offset);
        w.u32Le(symbols_offset);
        w.u32Le(@intCast(syms.len + distant));
        w.u32Le(if (distant == 0) 1 else 2); // DYLD_CHAINED_IMPORT, or with an addend
        w.u32Le(0); // uncompressed names

        const segments = before + 1 + @as(u32, @intCast(imports.segments.len));
        w.u32Le(segments);
        // Neither __PAGEZERO, __TEXT nor __LINKEDIT has links.
        @memset(img[w.pos..][0 .. 4 * segments], 0);
        const offsets = w.pos + 4 * before;
        var at = first_chain;
        var k: usize = 0;
        for (imports.segments, 0..) |segment, number| {
            const count = try chainedPages(segment, links_end);
            if (count == 0) continue;
            std.mem.writeInt(u32, img[offsets + number * 4 ..][0..4], at - starts_offset, .little);
            const size = chain_size + 2 * @as(u32, count);
            w.pos = @intCast(fixups_off + at);
            at = std.mem.alignForward(u32, at + size, 8);
            w.u32Le(size);
            w.u16Le(@intCast(page));
            w.u16Le(6); // DYLD_CHAINED_PTR_64_OFFSET
            w.u64Le(text_seg_size + segment.start);
            w.u32Le(0);
            w.u16Le(count);
            const starts = w.pos;
            for (0..count) |_| w.u16Le(0xffff); // no chain
            while (k < links.len and links[k].at < segment.end) : (k += 1) {
                const slot = links[k];
                const same = k + 1 < links.len and links[k + 1].at / page == slot.at / page;
                const next: u64 = if (same) (links[k + 1].at - slot.at) / 4 else 0;
                if (next >= 1 << 12 or slot.value & ~Slot.is_bind >= 1 << 36) return error.ImageTooLarge;
                std.mem.writeInt(u64, img[@intCast(text_seg_size + slot.at)..][0..8], next << 51 | slot.value, .little);
                if (k == 0 or links[k - 1].at / page != slot.at / page) std.mem.writeInt(u16, img[@intCast(starts + (slot.at - segment.start) / page * 2)..][0..2], @intCast(slot.at % page), .little);
            }
        }

        var pool: wire.Writer = .{ .buf = img[@intCast(fixups_off + symbols_offset)..], .pos = 1 };
        w.pos = @intCast(fixups_off + imports_offset);
        const words = try allocator.alloc(u32, syms.len);
        defer allocator.free(words);
        for (syms, imports.ordinals, words) |sym, ordinal, *word| {
            const import = try ssa.Import.parse(sym);
            const name = import.name;
            word.* = (@as(u32, @intCast(pool.pos)) << 9) | @as(u32, @intFromBool(import.weak)) << 8 | ordinal;
            w.u32Le(word.*);
            if (distant != 0) w.u32Le(0);
            if (std.mem.startsWith(u8, name, "\x01")) {
                pool.bytes(name[1..]);
            } else {
                pool.u8Byte('_');
                pool.bytes(name);
            }
            pool.u8Byte(0);
        }
        for (pointers) |p| if (p.target == .external and p.target.external.distance != 0) {
            w.u32Le(words[p.target.external.sym]);
            w.u32Le(@bitCast(p.target.external.distance));
        };
        // The UUID skips the first page, so it covers the load commands' paths through these copies.
        for (imports.paths.keys()) |path| {
            pool.bytes(path);
            pool.u8Byte(0);
        }
        std.debug.assert(pool.pos == pool_size);
    }

    for (compiled.extern_patches.items) |ep| {
        if (@as(u64, ep.word_idx) * 4 + ep.part.words() * 4 > payload.len or ep.sym_id >= compiled.extern_syms.items.len) return error.ImageTooLarge;
        w.pos = @intCast(code_off + @as(u64, ep.word_idx) * 4);
        const pc_vm: u64 = wire.PAGEZERO_SIZE + w.pos;
        const target_vm = data_vmaddr + @as(u64, ep.sym_id) * 8;
        if (ep.part.words() == 1) {
            try patchHalf(img[w.pos..][0..4], ep.part, pc_vm, target_vm);
            continue;
        }
        const pc_page: i64 = @intCast(pc_vm >> 12);
        const target_page: i64 = @intCast(target_vm >> 12);
        const page_delta = std.math.cast(i21, target_page - pc_page) orelse return error.AdrpOutOfRange;
        w.u32Le(aarch64.enc.adrp(ep.rd, page_delta));
        w.u32Le(aarch64.enc.ldr64Imm(ep.rd, ep.rd, @intCast((target_vm & 0xFFF) >> 3)));
        if (ep.part == .near) continue;
        w.u32Le(aarch64.enc.NOP);
        w.u32Le(aarch64.enc.NOP);
    }

    names.write(img, code_off);
    @memcpy(img[@intCast(exports_at)..][0..exports.len], exports);
    signature.write(&w, text_seg_size, kind == .program);

    // Per-page FIPS 180-4 SHA-256 digests over `[0 .. code_limit)`
    // Chained fixups can leave a partial final page. Sign exactly its file bytes.
    // Hash the pages after the first, which holds LC_UUID, derive LC_UUID from
    // identifier + non-header page digests (Merkle commitment), then hash page 0.
    std.debug.assert(w.pos == hash_start);
    const signing = @import("../accel/platform.zig").Timer.start();
    if (lease) |held| {
        held.pool.parallelForSteal(n_code_slots - header_pages, pages, SigningPages.sign);
    } else {
        for (0..n_code_slots - header_pages) |i| pages.hash(i);
    }
    for (1..header_pages) |i| Sha256.hash(img[i * wire.CS_PAGE_SIZE ..][0..wire.CS_PAGE_SIZE], hashes[i * wire.CS_HASH_SIZE ..][0..wire.CS_HASH_SIZE], .{});

    wire.writeUuid(uuid, identifier, hashes[wire.CS_HASH_SIZE..]);

    Sha256.hash(img[0..@min(wire.CS_PAGE_SIZE, code_limit)], hashes[0..wire.CS_HASH_SIZE], .{});
    signing.report("sign");

    if (capture) |layout| {
        const offsets = compiled.fn_byte_offsets.items;
        const slots = try allocator.alloc(DeltaLayout.Slot, offsets.len);
        errdefer allocator.free(slots);
        for (slots, offsets, 0..) |*slot, start, i| {
            const end = if (i + 1 < offsets.len) offsets[i + 1] else code_len;
            if (start > end or end > code_len or start % 4 != 0) return error.InvalidEntryFn;
            slot.* = .{ .offset = code_off + start, .capacity = end - start };
        }
        layout.* = .{ .slots = slots, .hash_offset = w.pos, .total_size = img.len, .code_end = code_off + code_len, .uuid_offset = uuid_pos, .uuid = uuid.* };
    }
    return img;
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
    // A patch keeps every table of the base, and the frame of a changed function would no longer be in them.
    if (compiled.unwind.entries.len != 0) return error.NoUnwindTables;
    var layout: DeltaLayout = undefined;
    const bytes = try emitImage(allocator, compiled, .{ .program = entry_fn }, identifier, &layout);
    defer allocator.free(bytes);
    errdefer layout.deinit(allocator);
    try @import("executable.zig").publish(allocator, io, path, bytes);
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
    var previous_end: usize = wire.CS_PAGE_SIZE;
    for (sorted) |patch| {
        if (patch.fn_id >= layout.slots.len) return error.InvalidEntryFn;
        const slot = layout.slots[patch.fn_id];
        if (patch.code.len > slot.capacity) return error.SlotOverflow;
        if (patch.code.len == 0 or patch.code.len % 4 != 0) return error.InvalidCode;
        if (slot.offset < previous_end or slot.offset % 4 != 0 or slot.capacity % 4 != 0 or slot.offset > layout.code_end or slot.capacity > layout.code_end - slot.offset) return error.InvalidLayout;
        previous_end = slot.offset + slot.capacity;
    }
    if (layout.code_end > layout.hash_offset or layout.hash_offset > layout.total_size or
        ((layout.code_end -| 1) / wire.CS_PAGE_SIZE + 1) > (layout.total_size - layout.hash_offset) / wire.CS_HASH_SIZE) return error.InvalidLayout;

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
        const padding: [wire.CS_PAGE_SIZE / 4][4]u8 = @splat(.{ 0x1f, 0x20, 0x03, 0xd5 });
        for (sorted) |patch| {
            const slot = layout.slots[patch.fn_id];
            try file.writePositionalAll(io, patch.code, slot.offset);
            var pos = patch.code.len;
            while (pos < slot.capacity) {
                const n = @min(wire.CS_PAGE_SIZE, slot.capacity - pos);
                try file.writePositionalAll(io, std.mem.asBytes(&padding)[0..n], slot.offset + pos);
                pos += n;
            }
        }
        var next_page: usize = 0;
        for (sorted) |patch| {
            const slot = layout.slots[patch.fn_id];
            next_page = @max(next_page, slot.offset / wire.CS_PAGE_SIZE);
            while (next_page <= (slot.offset + slot.capacity - 1) / wire.CS_PAGE_SIZE) : (next_page += 1) {
                var page: [wire.CS_PAGE_SIZE]u8 = undefined;
                if (try file.readPositionalAll(io, &page, next_page * wire.CS_PAGE_SIZE) != page.len) return error.BaseMismatch;
                var digest: [wire.CS_HASH_SIZE]u8 = undefined;
                parallel_macho.sha256HashPage(&page, &digest);
                try file.writePositionalAll(io, &digest, layout.hash_offset + next_page * wire.CS_HASH_SIZE);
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
    if (img.len < 32 or std.mem.readInt(u32, img[0..4], .little) != wire.MH_MAGIC_64 or
        std.mem.readInt(u32, img[4..8], .little) != wire.CPU_TYPE_ARM64 or
        std.mem.readInt(u32, img[12..16], .little) != wire.MH_EXECUTE) return invalid;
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
        if (kind == wire.LC_UUID) {
            if (bytes != 24 or uuid != null) return invalid;
            uuid = cmd[8..24].*;
        } else if (kind == wire.LC_SEGMENT_64) {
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

test "rust.code Mach-O initialized writable globals after GOT preserve literals and address patches" {
    const a = std.testing.allocator;
    const m = std.macho;
    for ([_]bool{ false, true }) |got| {
        var code: CompiledModule = .{};
        defer code.deinit(a);
        const initial = try a.alloc(u8, 16404);
        code.globals = initial;
        code.globals_alignment = 4096;
        @memset(initial, 0);
        @memcpy(initial[16400..], "data");
        try code.words.appendSlice(a, &.{ 0, 0, 0, 0, 0xd65f03c0, 0x12345678 });
        code.code_words = 5;
        try code.fn_byte_offsets.append(a, 0);
        try code.global_patches.append(a, .{ .word_idx = 0, .target = .{ .global = 16400 }, .rd = 0 });
        if (got) try code.extern_syms.append(a, try a.dupe(u8, "exit"));
        const image = try emitExecutable(a, &code, 0, "writable");
        defer a.free(image);
        const layout = try debugLayout(image);
        const payload = image[layout.text_offset..];
        try std.testing.expectEqual(20, layout.text_size);
        try std.testing.expectEqual(0x12345678, std.mem.readInt(u32, payload[20..24], .little));
        const header = std.mem.bytesToValue(m.mach_header_64, image[0..32]);
        var cmds = try m.LoadCommandIterator.init(&header, image[32..]);
        var found = false;
        while (try cmds.next()) |cmd| {
            if (cmd.hdr.cmd != .SEGMENT_64) continue;
            const seg = cmd.cast(m.segment_command_64).?;
            if (!std.mem.eql(u8, seg.segName(), "__DATA")) continue;
            try std.testing.expect(seg.initprot.WRITE and !seg.initprot.EXEC);
            const sections = cmd.getSections();
            const data = sections[@intFromBool(got)];
            try std.testing.expectEqualStrings("__data", data.sectName());
            try std.testing.expectEqual(12, data.@"align");
            try std.testing.expectEqual(0, data.addr % 4096);
            // The one imported address stands in the page before, as the alignment of the globals asks for no more.
            try std.testing.expectEqual(seg.fileoff + @as(u64, if (got) 4096 else 0), data.offset);
            try std.testing.expect(data.offset + data.size <= seg.fileoff + seg.filesize);
            try std.testing.expectEqualSlices(u8, initial, image[data.offset..][0..data.size]);
            const bss = sections[sections.len - 1];
            try std.testing.expect(bss.isZerofill() and bss.addr == seg.vmaddr + seg.filesize);
            const adrp = std.mem.readInt(u32, payload[0..4], .little);
            const add = std.mem.readInt(u32, payload[4..8], .little);
            const pages = ((adrp >> 5) & 0x7ffff) << 2 | ((adrp >> 29) & 3);
            const target = layout.text_addr + (@as(u64, pages) << 12) + ((add >> 10) & 4095);
            try std.testing.expectEqual(data.addr + 16400, target);
            found = true;
        }
        try std.testing.expect(found);
        for ([_]u32{ 0, 3, 8192 }) |invalid| {
            code.globals_alignment = invalid;
            try std.testing.expectError(error.InvalidGlobalAlignment, emitExecutable(a, &code, 0, "writable"));
        }
    }
}

test "code for an executable has the address of a static and of an import in two instructions" {
    const t = std.testing;
    const enc = aarch64.enc;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    const at = try m.addGlobal(a, "static", 8);
    const sym = try m.internExternSym(a, "exit");
    var b = try ssa.SsaBuilder.init(a, "addresses", &.{}, .u64);
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.add(try b.globalAddr(at), try b.externAddr(sym)));
    _ = try m.addFunction(a, try b.finish());
    const cpu = @import("executable.zig").Target.aarch64_macos.features();
    const far = try aarch64.compileModule(a, &m, .native, cpu);
    m.entries = &.{0};
    const near = try aarch64.compileModule(a, &m, .native, cpu);
    try t.expectEqual(far.code_words - 4, near.code_words);
    for ([_]*const CompiledModule{ &far, &near }) |code| {
        const image = try emitExecutable(a, code, 0, "near");
        const layout = try debugLayout(image);
        const words = std.mem.bytesAsSlice(u32, image[layout.text_offset..][0..@intCast(layout.text_size)]);
        const patches = [_]struct { u32, u5 }{ .{ code.global_patches.items[0].word_idx, code.global_patches.items[0].rd }, .{ code.extern_patches.items[0].word_idx, code.extern_patches.items[0].rd } };
        for (patches, [_]u32{ enc.addImm(0, 0, 0, false), enc.ldr64Imm(0, 0, 0) }) |patch, second| {
            const i, const rd = patch;
            try t.expectEqual(0x9000_0000 | @as(u32, rd), words[i] & 0x9f00_001f);
            try t.expectEqual(second | @as(u32, rd) << 5 | rd, words[i + 1] & 0xffc0_03ff);
            try t.expectEqual(code == &far, words[i + 2] == enc.NOP);
        }
    }
}

test "rust.code a Mach-O library gives its functions by name, calls through a slot that the program fills, and leaves memory" {
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const t = std.testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const sym = try m.internExternSym(a, "blaze_given_by_the_program?");
    for ([_][]const u8{ "first", "second" }, 0..) |name, i| {
        var b = try ssa.SsaBuilder.init(a, name, &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const x = try b.param(0);
        try b.ret(if (i == 0) try b.add(x, try b.constU64(40)) else try b.callIndirect(try b.externAddr(sym), .u64, &.{x}));
        _ = try m.addFunction(a, try b.finish());
    }
    var code = try aarch64.compileModule(a, &m, .native, @import("executable.zig").Target.aarch64_macos.features());
    defer code.deinit(a);
    const library: Library = .{ .functions = &.{ .{ .name = "blaze_first", .id = 0 }, .{ .name = "blaze_second", .id = 1 } }, .slots = &.{.{ .name = "blaze_slot", .sym = sym }} };
    const image = try emitLibrary(a, &code, library, "test.library");
    defer a.free(image);
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    try dir.dir.writeFile(t.io, .{ .sub_path = "test.dylib", .data = image });
    const path = try dir.dir.realPathFileAlloc(t.io, "test.dylib", a);
    defer a.free(path);
    const handle = std.c.dlopen(path.ptr, .{ .NOW = true, .LOCAL = true }) orelse {
        std.debug.print("{s}\n", .{std.c.dlerror() orelse "no reason"});
        return error.LibraryOpenFailed;
    };
    const Fn = *const fn (u64) callconv(.c) u64;
    const first: Fn = @ptrCast(@alignCast(std.c.dlsym(handle, "blaze_first").?));
    const second: Fn = @ptrCast(@alignCast(std.c.dlsym(handle, "blaze_second").?));
    const slot: *?Fn = @ptrCast(@alignCast(std.c.dlsym(handle, "blaze_slot").?));
    try t.expectEqual(null, std.c.dlsym(handle, "blaze_third"));
    try t.expectEqual(42, first(2));
    try t.expectEqual(null, slot.*);
    slot.* = &struct {
        fn triple(x: u64) callconv(.c) u64 {
            return 3 * x;
        }
    }.triple;
    try t.expectEqual(21, second(7));
    try t.expectEqual(0, std.c.dlclose(handle));
    // Only an image that is still there opens without a load.
    try t.expectEqual(null, std.c.dlopen(path.ptr, .{ .NOW = true, .NOLOAD = true }));
}
