//! Native W^X arena for AArch64 and x86-64 code with inline rodata.

const std = @import("std");
const builtin = @import("builtin");
const ArrayList = std.ArrayList;
const heap = std.heap;
const math = std.math;
const process = std.process;
pub const arm_host = builtin.cpu.arch == .aarch64 and (builtin.os.tag.isDarwin() or builtin.os.tag == .linux);
const x86_host = builtin.cpu.arch == .x86_64 and
    (builtin.os.tag.isDarwin() or builtin.os.tag == .linux or builtin.os.tag == .windows);
const supported = arm_host or x86_host;
const executable = @import("executable_memory.zig");
const X86Module = @import("x86_64.zig").CompiledModule;
const Allocator = std.mem.Allocator;
const aarch64 = @import("aarch64.zig");
const ssa = @import("../ir/ssa/mod.zig");

const FnId = ssa.FnId;
const CompiledModule = aarch64.CompiledModule;

pub const TestOutcome = union(enum) { passed, panicked: u64 };
pub const TestJmpBuf = extern struct { regs: [21]u64 = @splat(0) };
threadlocal var active_test_jmp: ?*TestJmpBuf = null;

// Defined in top-level AArch64 assembly and declared `extern "c"` so LLVM
// in ReleaseFast can never inline, mis-schedule, or skip saving caller state
// across the unwind boundary. Preserves all AAPCS64 callee-saved GPRs and
// FP/SIMD registers (`x19..x30`, `sp`, `d8..d15`).
comptime {
    if (arm_host) {
        const p = if (builtin.os.tag.isDarwin()) "_" else "";
        asm (".text\n" ++
                ".p2align 2\n" ++
                ".globl " ++ p ++ "blaze_test_try_call\n" ++
                p ++ "blaze_test_try_call:\n" ++
                \\  stp x19, x20, [x1, #0]
                \\  stp x21, x22, [x1, #16]
                \\  stp x23, x24, [x1, #32]
                \\  stp x25, x26, [x1, #48]
                \\  stp x27, x28, [x1, #64]
                \\  stp x29, x30, [x1, #80]
                \\  mov x9, sp
                \\  str x9, [x1, #96]
                \\  stp d8, d9, [x1, #104]
                \\  stp d10, d11, [x1, #120]
                \\  stp d12, d13, [x1, #136]
                \\  stp d14, d15, [x1, #152]
                \\  mov x19, x1
                \\  blr x0
                \\  ldp x29, x30, [x19, #80]
                \\  ldp x19, x20, [x19, #0]
                \\  mov x0, #0
                \\  ret
                \\
            ++ "\n.p2align 2\n" ++
                ".globl " ++ p ++ "blaze_test_longjmp\n" ++
                p ++ "blaze_test_longjmp:\n" ++
                \\  ldp x19, x20, [x0, #0]
                \\  ldp x21, x22, [x0, #16]
                \\  ldp x23, x24, [x0, #32]
                \\  ldp x25, x26, [x0, #48]
                \\  ldp x27, x28, [x0, #64]
                \\  ldp x29, x30, [x0, #80]
                \\  ldr x9, [x0, #96]
                \\  mov sp, x9
                \\  ldp d8, d9, [x0, #104]
                \\  ldp d10, d11, [x0, #120]
                \\  ldp d12, d13, [x0, #136]
                \\  ldp d14, d15, [x0, #152]
                \\  mov x0, x1
                \\  ret
        );
    }
}

extern "c" fn blaze_test_try_call(entry: usize, buf: *TestJmpBuf) u64;
extern "c" fn blaze_test_longjmp(buf: *TestJmpBuf, code: u64) noreturn;

pub fn blazeTestPanicUnwind(code: u64) callconv(.c) noreturn {
    if (!arm_host) process.exit(101);
    const slot: *volatile ?*TestJmpBuf = &active_test_jmp;
    const buf = slot.* orelse process.exit(101);
    slot.* = null;
    blaze_test_longjmp(buf, if (code == 0) 101 else code);
}

const Arm = struct {
    const enc = aarch64.enc;

    fn patchAddress(buf: []u8, word_idx: u32, rd: u5, addr: u64) void {
        const off = @as(usize, word_idx) * 4;
        std.mem.writeInt(u32, buf[off..][0..4], aarch64.enc.movz(rd, @truncate(addr), 0), .little);
        std.mem.writeInt(u32, buf[off + 4 ..][0..4], aarch64.enc.movk(rd, @truncate(addr >> 16), 1), .little);
        std.mem.writeInt(u32, buf[off + 8 ..][0..4], aarch64.enc.movk(rd, @truncate(addr >> 32), 2), .little);
        std.mem.writeInt(u32, buf[off + 12 ..][0..4], aarch64.enc.movk(rd, @truncate(addr >> 48), 3), .little);
    }

    /// `thunk` returns the thread's block in x0 and may change x16. `buf` goes to `base` in the mapping of the thunk.
    fn patchThread(buf: []u8, base: usize, word_idx: u32, thunk: usize, offset: u32) error{OutOfRange}!void {
        const delta = @as(i64, @intCast(thunk / 4)) - @as(i64, @intCast(base / 4)) - word_idx;
        for ([_]u32{
            enc.bl(math.cast(i26, delta) orelse return error.OutOfRange),
            enc.movz(16, @truncate(offset), 0),
            enc.movk(16, @truncate(offset >> 16), 1),
            enc.addRegLsl(0, 0, 16, 0),
        }, word_idx..) |word, at| std.mem.writeInt(u32, buf[at * 4 ..][0..4], word, .little);
    }

    /// Loads what the slot holds, which lies in the image: an address of its own can be any distance away. `at` and
    /// `slot` count from the start of a page.
    fn load(words: *[2]u32, at: usize, rd: u5, slot: usize) error{OutOfRange}!void {
        const pages = @as(i64, @intCast(slot >> 12)) - @as(i64, @intCast(at >> 12));
        words.* = .{
            enc.adrp(rd, math.cast(i21, pages) orelse return error.OutOfRange),
            enc.ldr64Imm(rd, rd, @intCast((slot & 0xfff) / 8)),
        };
    }

    fn indirect(image: []u8, word_idx: u32, rd: u5, slot: usize, to: u64) error{OutOfRange}!void {
        const at = @as(usize, word_idx) * 4;
        try load(@ptrCast(@alignCast(image[at..][0..8])), at, rd, slot);
        std.mem.writeInt(u64, image[slot..][0..8], to, .little);
    }

    fn address(words: []u32, base: usize, idx: u32, rd: u5, target: usize) void {
        const pages = @as(i64, @intCast(target >> 12)) - @as(i64, @intCast((base + @as(usize, idx) * 4) >> 12));
        words[idx] = enc.adrp(rd, @intCast(pages));
        words[idx + 1] = enc.addImm(rd, rd, @truncate(target), false);
    }
};

const os_fast = @import("../fast/os_fast.zig");

pub const X86 = struct {
    pub const Error = error{ InvalidInstruction, OutOfRange };
    pub const Patch = struct {
        offset: u32,
        kind: enum { branch, address, trampoline },
        target: union(enum) { image: u32, global: u32, external: u64 },
    };

    // A RIP-relative load can reach an image slot even when the shared
    // object or writable allocation lies more than 2 GiB away.
    // An address of its own is an lea, an import's a load that the image writers keep.
    const own = 0x8d;
    const import = 0x8b;

    fn indirect(op: u8, image: []u8, code_len: usize, at: usize, slot: usize, address: usize) Error!void {
        if (at + 4 > code_len) return error.InvalidInstruction;
        if (op == import and at >= 2 and image[at - 2] == 0xff and (image[at - 1] == 0x15 or image[at - 1] == 0x25)) {
            try relative(image[at..][0..4], at, 4, slot);
            std.mem.writeInt(u64, image[slot..][0..8], address, .little);
            return;
        }
        // A settled call/jmp to a module-defined `.global` becomes `67 E8/E9 rel32` for ELF/PE;
        // in JIT mode `globals` may lie >2 GiB away, so turn it back into `FF 15/25 [rip + slot]`.
        if (op == own and at >= 2 and image[at - 2] == 0x67 and (image[at - 1] == 0xe8 or image[at - 1] == 0xe9)) {
            image[at - 2 ..][0..2].* = .{ 0xff, if (image[at - 1] == 0xe8) 0x15 else 0x25 };
            try relative(image[at..][0..4], at, 4, slot);
            std.mem.writeInt(u64, image[slot..][0..8], address, .little);
            return;
        }
        if (at < 3 or
            image[at - 3] & 0xfb != 0x48 or
            image[at - 2] != op or
            image[at - 1] & 0xc7 != 5)
        {
            return error.InvalidInstruction;
        }
        image[at - 2] = 0x8b;
        try relative(image[at..][0..4], at, 4, slot);
        std.mem.writeInt(u64, image[slot..][0..8], address, .little);
    }

    fn thread(image: []u8, code_len: usize, at: usize, thunk: usize, offset: u32) Error!void {
        const len = @import("x86_64/module.zig").thread_site;
        if (at > code_len or code_len - at < len or !std.mem.allEqual(u8, image[at..][0..len], 0x90)) {
            return error.InvalidInstruction;
        }
        const site = image[at..][0..len];
        site[0] = 0xe8;
        try relative(site[1..5], at, 5, thunk);
        site[5..8].* = .{ 0x48, 0x8d, 0x80 }; // lea rax, [rax + offset]
        std.mem.writeInt(i32, site[8..12], math.cast(i32, offset) orelse return error.OutOfRange, .little);
    }

    pub fn trampoline(out: []u8, target: u64) Error!void {
        if (out.len < 12) return error.InvalidInstruction;
        out[0..2].* = .{ 0x48, 0xb8 };
        std.mem.writeInt(u64, out[2..10], target, .little);
        out[10..12].* = .{ 0xff, 0xe0 };
    }

    fn relative(field: *[4]u8, pc: u64, len: u64, target: u64) Error!void {
        const next = math.add(u64, pc, len) catch return error.OutOfRange;
        const delta = math.cast(i32, @as(i128, target) - next) orelse return error.OutOfRange;
        std.mem.writeInt(i32, field, delta, .little);
    }

    pub fn patchBranch(out: []u8, pc: u64, target: u64) Error!void {
        if (out.len < 5 or (out[0] != 0xe8 and out[0] != 0xe9)) return error.InvalidInstruction;
        try relative(out[1..5], pc, 5, target);
    }

    pub fn patchAddress(out: []u8, pc: u64, target: u64) Error!void {
        if (out.len < 7 or out[0] & 0xf8 != 0x48) return error.InvalidInstruction;
        if (out[1] & 0xf8 == 0xb8 and out.len >= 10) {
            std.mem.writeInt(u64, out[2..10], target, .little);
        } else if ((out[1] == 0x8d or out[1] == 0x8b or out[1] == 0x89) and out[2] & 0xc7 == 5) {
            try relative(out[3..7], pc, 7, target);
        } else return error.InvalidInstruction;
    }

    fn apply(image: []u8, code_len: usize, globals: []u8, patches: []const Patch) Error!void {
        for (patches) |p| {
            if (p.offset >= code_len) return error.OutOfRange;
            const out = image[p.offset..code_len];
            const pc = @intFromPtr(out.ptr);
            const target = switch (p.target) {
                .image => |i| if (i < image.len) @intFromPtr(&image[i]) else return error.OutOfRange,
                .global => |i| if (i < globals.len) @intFromPtr(&globals[i]) else return error.OutOfRange,
                .external => |addr| if (addr != 0) addr else return error.OutOfRange,
            };
            switch (p.kind) {
                .branch => try patchBranch(out, pc, target),
                .address => try patchAddress(out, pc, target),
                .trampoline => try trampoline(out, target),
            }
        }
    }
};

pub const JitError = X86.Error || jit_threads.Error || error{
    NoUnwindTables,
    InvalidThreadLocal,
    UnsupportedPlatform,
    EmptyImage,
    NeedsLoader,
    InvalidGlobalAlignment,
    UnresolvedExternSymbol,
    LibraryOpenFailed,
    FnOutOfBounds,
    OutOfMemory,
} || std.posix.MMapError || process.ProtectMemoryError;

const crash = @import("crash_backtrace.zig");
const jit_threads = @import("jit_threads.zig");

// Incremental and SFI drivers load the arena internally.
pub threadlocal var current_module: ?*const ssa.Module = null;

pub const JitArena = struct {
    symbols: crash.Table,

    mem: executable.Pages,
    globals: []u8,
    globals_alignment: std.mem.Alignment,
    fn_byte_offsets: []u32,
    code_bytes: usize,
    allocator: Allocator,
    threads: ?*jit_threads.Blocks = null,

    pub fn installCrashBacktrace(self: *const JitArena) crash.Guard {
        return crash.Guard.install(&self.symbols);
    }

    /// into a single native executable mapping.
    /// into ONE shared Apple Silicon `MAP_JIT` arena.
    pub fn load(allocator: Allocator, compiled: anytype) JitError!JitArena {
        if (!supported) return error.UnsupportedPlatform;
        return loadNamed(allocator, compiled, current_module);
    }

    pub fn loadNamed(allocator: Allocator, compiled: anytype, module: ?*const ssa.Module) JitError!JitArena {
        return loadReserved(allocator, compiled, module, null, &.{});
    }

    // Split names as the PE linker does, so a run and a build bind the same export.
    fn importSymbol(import: ssa.Import, export_name: [*:0]const u8) ?*anyopaque {
        const pe = @import("pe_coff.zig");
        const place = pe.Import.of(import) catch return null;
        // `atexit` is another name there.
        if (!std.mem.eql(u8, place.name, std.mem.span(export_name))) return null;
        inline for (pe.libraries) |library| {
            if (std.ascii.eqlIgnoreCase(place.library, library)) return os_fast.moduleSymbol(library, export_name);
        }
        return null;
    }

    // Never closed: running code can publish an address that outlives this arena.
    fn openLibrary(allocator: Allocator, path: []const u8) JitError!*anyopaque {
        const name = try allocator.dupeSentinel(u8, path, 0);
        defer allocator.free(name);
        return std.c.dlopen(name.ptr, .{ .NOW = true }) orelse error.LibraryOpenFailed;
    }

    /// The name of an import that whoever made the image already knows the address of, in the eight bytes behind this.
    pub const known = "\x00addr";

    fn lookup(allocator: Allocator, sym: []const u8) JitError!usize {
        if (sym.len == known.len + 8 and std.mem.startsWith(u8, sym, known)) {
            return std.mem.readInt(usize, sym[known.len..][0..8], .little);
        }
        const is_darwin = comptime builtin.os.tag.isDarwin();
        const rtld_default: ?*anyopaque = if (is_darwin) @ptrFromInt(@as(usize, @bitCast(@as(isize, -2)))) else null;
        const import = ssa.Import.parse(sym) catch return error.UnresolvedExternSymbol;
        const name = if (import.literal()) |lit|
            if (is_darwin)
                if (lit.len > 1 and lit[0] == '_')
                    lit[1..]
                else
                    return if (import.weak) 0 else error.UnresolvedExternSymbol
            else
                lit
        else
            import.name;
        if (name.len == 0 or std.mem.findScalar(u8, name, 0) != null) return error.UnresolvedExternSymbol;
        // `dlopen` would search for it.
        if (is_darwin and !import.found()) return error.UnresolvedExternSymbol;
        if (import.library == null) {
            if (os_fast.linuxGuestSymbol(name)) |address| return address;
            if (executable.live and std.mem.eql(u8, name, "fork")) return @intFromPtr(&executable.fork);
        }
        const c_name = try allocator.dupeSentinel(u8, name, 0);
        defer allocator.free(c_name);
        const found = if (comptime builtin.os.tag == .windows) importSymbol(import, c_name.ptr) else blk: {
            // Darwin's RTLD_MAIN_ONLY matches the image's main executable ordinal.
            const handle: ?*anyopaque = if (import.fromHost())
                @ptrFromInt(@as(usize, @bitCast(@as(isize, -5))))
            else if (import.library) |path| try openLibrary(allocator, path) else rtld_default;
            break :blk os_fast.dlsym(handle, c_name.ptr);
        };
        const address = found orelse {
            if (import.weak) return 0;
            if (builtin.is_test) std.debug.print("unresolved JIT symbol {s}\n", .{name});
            return error.UnresolvedExternSymbol;
        };
        return @intFromPtr(address);
    }

    fn loadReserved(
        allocator: Allocator,
        compiled: anytype,
        module: ?*const ssa.Module,
        lazy: ?*Lazy,
        patches: []const X86.Patch,
    ) JitError!JitArena {
        const x86 = @TypeOf(compiled.*) == X86Module;
        if (x86 and compiled.fields.items.len != 0) return error.NeedsLoader;
        if (x86 and !x86_host or !x86 and !arm_host) return error.UnsupportedPlatform;
        const code_len: usize = if (x86) compiled.code_len else @as(usize, compiled.code_words) * 4;
        const raw_bytes = compiled.asBytes();
        if (raw_bytes.len == 0) return error.EmptyImage;
        // No unwinder knows of the mapping.
        if (compiled.unwind.pads) return error.NoUnwindTables;
        if (code_len > raw_bytes.len) return error.FnOutOfBounds;

        // One for each address that a site asks for.
        const slots = std.mem.alignForward(usize, raw_bytes.len, 8);
        const slot_count = math.add(usize, compiled.global_patches.items.len, compiled.extern_patches.items.len) catch
            return error.OutOfMemory;
        const slots_end = math.add(usize, slots, math.mul(usize, slot_count, 8) catch return error.OutOfMemory) catch
            return error.OutOfMemory;
        const threads: ssa.Threads = compiled.threads;
        const thunk = std.mem.alignForward(usize, slots_end, 16);
        const image_size = if (threads.offsets.len == 0) slots_end else thunk + jit_threads.thunk_len;
        const mem = try executable.map(if (lazy != null) Lazy.capacity else image_size, .image);
        errdefer heap.PageAllocator.unmap(mem);

        const offsets = try allocator.dupe(u32, compiled.fn_byte_offsets.items);
        errdefer allocator.free(offsets);

        var size: usize = if (lazy) |l| l.global_size else 256;
        const tail: usize = if (lazy != null) 64 else 0;
        size = @max(size, math.add(usize, compiled.globals.len, tail) catch return error.OutOfMemory);
        if (ssa.Section.needLoader(compiled.sections)) return error.NeedsLoader;
        if (!ssa.Module.validGlobalAlignment(compiled.globals_alignment)) return error.InvalidGlobalAlignment;
        const gp_list: []const @import("common.zig").GlobalPatch = compiled.global_patches.items;
        const ep_list: []const @import("common.zig").ExternPatch = compiled.extern_patches.items;
        const names: []const []u8 = compiled.extern_syms.items;
        for (ep_list) |ep| {
            if (ep.part != .site) return error.UnresolvedExternSymbol;
            if ((!x86 and (@as(usize, ep.word_idx) + ep.words()) * 4 > raw_bytes.len) or ep.sym_id >= names.len) {
                return error.FnOutOfBounds;
            }
        }
        for (patches) |p| switch (p.target) {
            .global => |i| size = @max(size, @as(usize, i) + 64),
            .image, .external => {},
        };
        for (gp_list) |gp| {
            if (gp.part != .site) return error.UnresolvedExternSymbol;
            if (!x86 and (@as(usize, gp.word_idx) + gp.words()) * 4 > raw_bytes.len) return error.FnOutOfBounds;
            switch (gp.target) {
                .global => |offset| size = @max(size, math.add(usize, offset, 64) catch return error.OutOfMemory),
                .thread => |number| _ = try threads.offset(number),
            }
        }
        size = (math.add(usize, size, 15) catch return error.OutOfMemory) & ~@as(usize, 15);
        const alignment = std.mem.Alignment.fromByteUnits(@max(16, compiled.globals_alignment));
        const storage = allocator.rawAlloc(size, alignment, @returnAddress()) orelse return error.OutOfMemory;
        const globals = storage[0..size];
        errdefer allocator.rawFree(globals, alignment, @returnAddress());
        @memcpy(globals[0..compiled.globals.len], compiled.globals);
        @memset(globals[compiled.globals.len..], 0);
        // Resolve before disabling write protection so lookup failures never leave JIT pages writable.
        const addresses = try allocator.alloc(usize, names.len);
        defer if (lazy == null) allocator.free(addresses);
        errdefer if (lazy != null) allocator.free(addresses);
        for (names, addresses) |sym, *address| address.* = try lookup(allocator, sym);
        for (compiled.data_pointers) |p| {
            const address = switch (p.target) {
                .external => |to| if (to.sym < names.len)
                    addresses[to.sym] +% @as(usize, @bitCast(@as(isize, to.distance)))
                else
                    return error.FnOutOfBounds,
                .image => |offset| @intFromPtr(mem.ptr) + offset,
                .global => |offset| @intFromPtr(globals.ptr) + offset,
            };
            std.mem.writeInt(u64, globals[p.at..][0..8], address, .little);
        }

        const blocks: ?*jit_threads.Blocks = if (threads.offsets.len != 0)
            try .create(threads, globals[0..compiled.globals.len])
        else
            null;
        errdefer if (blocks) |b| b.destroy();

        {
            executable.beginWrite();
            defer if (executable.live) executable.endWrite(mem[0..image_size]);
            @memcpy(mem[0..raw_bytes.len], raw_bytes);
            if (x86) try X86.apply(mem[0..raw_bytes.len], code_len, globals, patches);
            for (gp_list, 0..) |gp, i| {
                const slot = slots + i * 8;
                switch (gp.target) {
                    .global => |offset| if (x86)
                        try X86.indirect(X86.own, mem, code_len, gp.word_idx, slot, @intFromPtr(globals.ptr) + offset)
                    else
                        try Arm.indirect(mem, gp.word_idx, gp.rd, slot, @intFromPtr(globals.ptr) + offset),
                    .thread => |number| if (x86)
                        try X86.thread(mem, code_len, gp.word_idx, thunk, try threads.offset(number))
                    else
                        try Arm.patchThread(mem, 0, gp.word_idx, thunk, try threads.offset(number)),
                }
            }
            if (blocks) |b| try b.thunk(mem[thunk..][0..jit_threads.thunk_len]);
            for (ep_list, 0..) |ep, i| {
                const slot = slots + (gp_list.len + i) * 8;
                if (x86) {
                    try X86.indirect(X86.import, mem, code_len, ep.word_idx, slot, addresses[ep.sym_id]);
                } else {
                    try Arm.indirect(mem, ep.word_idx, ep.rd, slot, addresses[ep.sym_id]);
                }
            }
        }
        try executable.seal(mem, image_size);

        if (lazy) |l| {
            l.mem = mem;
            l.globals = globals;
            l.externs = addresses;
            l.thunk = thunk;
            l.cursor = image_size;
        }
        return .{
            .symbols = .{
                .base = @intFromPtr(mem.ptr),
                .len = code_len,
                .offsets = offsets,
                .functions = if (module) |m| m.functions.items else &.{},
            },
            .mem = mem,
            .globals = globals,
            .globals_alignment = alignment,
            .fn_byte_offsets = offsets,
            .code_bytes = code_len,
            .allocator = allocator,
            .threads = blocks,
        };
    }

    pub fn deinit(self: *JitArena) void {
        if (self.threads) |b| b.destroy();
        self.threads = null;
        if (supported) heap.PageAllocator.unmap(self.mem);
        if (self.globals.len != 0) self.allocator.rawFree(self.globals, self.globals_alignment, @returnAddress());
        self.allocator.free(self.fn_byte_offsets);
        self.mem = &.{};
        self.globals = &.{};
        self.fn_byte_offsets = &.{};
    }

    /// Returns a typed C-ABI function pointer to `fn_id` inside the live JIT arena.
    pub fn getFn(self: *const JitArena, comptime FnType: type, fn_id: FnId) JitError!FnType {
        if (!supported) return error.UnsupportedPlatform;
        if (fn_id >= self.fn_byte_offsets.len) return error.FnOutOfBounds;
        const off = self.fn_byte_offsets[fn_id];
        if (off >= self.code_bytes) return error.FnOutOfBounds;
        const addr: usize = @intFromPtr(self.mem.ptr) + off;
        return @ptrFromInt(addr);
    }

    pub fn callTest(self: *const JitArena, fn_id: FnId) JitError!TestOutcome {
        if (!arm_host) return error.UnsupportedPlatform;
        var guard = self.installCrashBacktrace();
        defer guard.deinit();
        const entry = try self.getFn(*const fn () callconv(.c) void, fn_id);
        var buf: TestJmpBuf = .{};
        const slot: *volatile ?*TestJmpBuf = &active_test_jmp;
        const previous = slot.*;
        slot.* = &buf;
        defer slot.* = previous;
        const code = blaze_test_try_call(@intFromPtr(entry), &buf);
        return if (code == 0) .passed else .{ .panicked = code };
    }

    pub fn call0(self: *const JitArena, fn_id: FnId) JitError!u64 {
        var guard = self.installCrashBacktrace();
        defer guard.deinit();
        const f = try self.getFn(*const fn () callconv(.c) u64, fn_id);
        return f();
    }

    pub fn call1(self: *const JitArena, fn_id: FnId, a0: u64) JitError!u64 {
        var guard = self.installCrashBacktrace();
        defer guard.deinit();
        const f = try self.getFn(*const fn (u64) callconv(.c) u64, fn_id);
        return f(a0);
    }

    pub fn call2(self: *const JitArena, fn_id: FnId, a0: u64, a1: u64) JitError!u64 {
        var guard = self.installCrashBacktrace();
        defer guard.deinit();
        const f = try self.getFn(*const fn (u64, u64) callconv(.c) u64, fn_id);
        return f(a0, a1);
    }

    pub fn call3(self: *const JitArena, fn_id: FnId, a0: u64, a1: u64, a2: u64) JitError!u64 {
        var guard = self.installCrashBacktrace();
        defer guard.deinit();
        const f = try self.getFn(*const fn (u64, u64, u64) callconv(.c) u64, fn_id);
        return f(a0, a1, a2);
    }
};

// All calls, including vtable and function pointer calls, use the same stable
// entry. Only the first call crosses into Zig. Keep SP and stack arguments
// intact and forward the indirect result register as well as scalar/SIMD args.
extern fn blaze_lazy_enter() callconv(.c) void;
comptime {
    if (Lazy.supported_host) {
        @export(&Lazy.resolve, .{ .name = "blaze_lazy_resolve" });
        asm (
            \\.text
            \\.p2align 2
            \\.globl _blaze_lazy_enter
            \\_blaze_lazy_enter:
            \\ stp x29, x30, [sp, #-224]!
            \\ mov x29, sp
            \\ stp x0, x1, [sp, #16]
            \\ stp x2, x3, [sp, #32]
            \\ stp x4, x5, [sp, #48]
            \\ stp x6, x7, [sp, #64]
            \\ str x8, [sp, #80]
            \\ stp q0, q1, [sp, #96]
            \\ stp q2, q3, [sp, #128]
            \\ stp q4, q5, [sp, #160]
            \\ stp q6, q7, [sp, #192]
            \\ mov x0, x16
            \\ bl _blaze_lazy_resolve
            \\ mov x17, x0
            \\ ldp q6, q7, [sp, #192]
            \\ ldp q4, q5, [sp, #160]
            \\ ldp q2, q3, [sp, #128]
            \\ ldp q0, q1, [sp, #96]
            \\ ldr x8, [sp, #80]
            \\ ldp x6, x7, [sp, #64]
            \\ ldp x4, x5, [sp, #48]
            \\ ldp x2, x3, [sp, #32]
            \\ ldp x0, x1, [sp, #16]
            \\ ldp x29, x30, [sp], #224
            \\ br x17
        );
    }
}

/// Pinned until the last guest call returns. One append-only MAP_JIT image
/// keeps BL within signed 26-bit word range and shares globals and constants.
pub const Lazy = struct {
    pub const supported_host = builtin.cpu.arch == .aarch64 and builtin.os.tag == .macos;
    const capacity = 128 << 20;
    const enc = aarch64.enc;
    const types = @import("aarch64/types.zig");
    // Keep constants at a fixed page offset as code and new stubs grow.
    const data_base = 96 << 20;
    const stride = 24;
    const Slot = struct {
        target: usize,
        owner: *Lazy,
        id: FnId,
        stub: usize,
        body: ?usize = null,
        callers: ArrayList(u32) = .empty,
    };
    copied: usize = 0,
    vtables: usize = 0,
    /// Where the image's `Blocks.thunk` lies, when the module has thread-locals.
    thunk: usize = 0,

    allocator: Allocator,
    module: *const ssa.Module,
    slots: ArrayList(*Slot) = .empty,
    // Runtime helpers can be discovered after globals have escaped.
    global_size: usize = ssa.Module.runtime_globals_size,
    initial_globals_len: usize = 0,
    initial_threads: usize = 0,
    mem: []u8 = &.{},
    globals: []u8 = &.{},
    externs: []usize = &.{},
    cursor: usize,
    count: usize = 0,
    lock: @import("../fast/sync.zig").Lock = .{},

    pub fn deinit(self: *Lazy) void {
        for (self.slots.items) |slot| {
            slot.callers.deinit(self.allocator);
            self.allocator.destroy(slot);
        }
        self.slots.deinit(self.allocator);
        self.allocator.free(self.externs);
    }

    pub fn prepare(self: *Lazy, a: Allocator, m: *const ssa.Module) !CompiledModule {
        if (!supported_host) return error.UnsupportedPlatform;
        const n = m.functions.items.len;
        if (n > (data_base - 16 - jit_threads.thunk_len) / stride) return error.BranchOutOfRange;
        comptime std.debug.assert(ssa.Module.runtime_globals_size >= @import("runtime.zig").ALLOC_BUMP_END_OFF + 64);
        self.* = .{
            .allocator = a,
            .module = m,
            .cursor = n * stride,
            .initial_globals_len = m.globals.items.len,
            .initial_threads = m.threads.offsets.len,
        };
        errdefer self.deinit();
        var out: CompiledModule = .{ .code_words = @intCast(self.cursor / 4) };
        errdefer out.deinit(a);
        try out.copyGlobals(a, m);
        try out.words.resize(a, self.cursor / 4);
        for (m.functions.items, 0..) |_, i| {
            const off = i * stride;
            try out.fn_byte_offsets.append(a, @intCast(off));
            const slot = try self.newSlot(off);
            stubWords(out.words.items[off / 4 ..][0..6], slot);
        }
        try out.linkData(a, m, data_base);
        return out;
    }

    fn newSlot(self: *Lazy, offset: usize) !*Slot {
        try self.slots.ensureUnusedCapacity(self.allocator, 1);
        const slot = try self.allocator.create(Slot);
        slot.* = .{
            .owner = self,
            .id = @intCast(self.slots.items.len),
            .stub = offset,
            .target = @intFromPtr(&blaze_lazy_enter),
        };
        self.slots.appendAssumeCapacity(slot);
        return slot;
    }

    fn stubWords(words: *[6]u32, slot: *Slot) void {
        Arm.patchAddress(std.mem.sliceAsBytes(words[0..]), 0, 16, @intFromPtr(&slot.target));
        words[4] = enc.ldar(.double, 17, 16);
        words[5] = 0xd61f0220;
    }

    fn syncModule(self: *Lazy) !void {
        const m = self.module;
        // Published global pointers prevent moving this allocation.
        if (m.globals.items.len != self.initial_globals_len) return error.LateGlobalInitializer;
        // A thread that has its block already would not get the new one.
        if (m.threads.offsets.len != self.initial_threads) return error.LateThreadLocal;
        while (self.slots.items.len < m.functions.items.len) {
            if (self.cursor + stride > data_base) return error.BranchOutOfRange;
            const slot = try self.newSlot(self.cursor);
            const bytes = self.mem[self.cursor..][0..stride];
            executable.beginWrite();
            stubWords(@ptrCast(@alignCast(bytes.ptr)), slot);
            executable.endWrite(bytes);
            self.cursor += stride;
        }
        const ro = m.rodata.items;
        if (ro.len > capacity - data_base) return error.BranchOutOfRange;
        const bytes = self.mem[data_base..][0..ro.len];
        if (ro.len != self.copied or self.vtables != m.vtable_entries.items.len) {
            executable.beginWrite();
            @memcpy(bytes[self.copied..], ro[self.copied..]);
            for (m.vtable_entries.items[self.vtables..]) |v| {
                const delta = @as(
                    i64,
                    @intCast(self.slots.items[v.callee].stub),
                ) - @as(i64, @intCast(data_base + v.rodata_offset));
                std.mem.writeInt(i32, bytes[v.rodata_offset..][0..4], @intCast(delta), .little);
            }
            executable.endWrite(bytes[self.copied..]);
            self.copied = ro.len;
            self.vtables = m.vtable_entries.items.len;
        }
        const names = m.extern_syms.items;
        if (names.len > self.externs.len) {
            const old = self.externs.len;
            self.externs = try self.allocator.realloc(self.externs, names.len);
            for (names[old..], self.externs[old..]) |name, *addr| addr.* = try JitArena.lookup(self.allocator, name);
        }
    }

    pub fn load(self: *Lazy, a: Allocator, image: *const CompiledModule) !JitArena {
        return JitArena.loadReserved(a, image, null, self, &.{});
    }

    /// `words` go to `base` in the image.
    pub fn patchThread(self: *const Lazy, words: []u32, base: usize, word_idx: u32, number: u32) !void {
        try Arm.patchThread(
            std.mem.sliceAsBytes(words),
            base,
            word_idx,
            self.thunk,
            try self.module.threads.offset(number),
        );
    }

    /// The slot follows the function, whose words go to `base` in the image.
    fn loadAddress(a: Allocator, words: *ArrayList(u32), base: usize, word_idx: u32, rd: u5, to: u64) !void {
        while ((base + words.items.len * 4) % 8 != 0) try words.append(a, 0);
        const slot = base + words.items.len * 4;
        try words.appendSlice(a, &.{ @truncate(to), @intCast(to >> 32) });
        try Arm.load(words.items[word_idx..][0..2], base + @as(usize, word_idx) * 4, rd, slot);
    }

    fn patch(self: *Lazy, site: usize, target: usize, kind: enum { call, stub }) void {
        const delta: i26 = @intCast(@divExact(@as(i64, @intCast(target)) - @as(i64, @intCast(site)), 4));
        const bytes = self.mem[site..][0..4];
        const word: *u32 = @ptrCast(@alignCast(bytes.ptr));
        executable.patch(word, if (kind == .stub) enc.b(delta) else enc.relink(word.*, delta));
    }

    fn resolve(target: *usize) callconv(.c) usize {
        const slot: *Slot = @alignCast(@fieldParentPtr("target", target));
        slot.owner.promote(slot.id) catch |err| {
            std.debug.print("blaze run: codegen failed for {s}: {s}\n", .{
                slot.owner.module.functions.items[slot.id].name,
                @errorName(err),
            });
            process.exit(1);
        };
        return @atomicLoad(usize, &slot.target, .acquire);
    }

    pub fn promote(self: *Lazy, id: FnId) !void {
        if (!supported_host) return error.UnsupportedPlatform;
        self.lock.lock();
        defer self.lock.unlock();
        const slot = self.slots.items[id];
        if (@atomicLoad(usize, &slot.target, .acquire) != @intFromPtr(&blaze_lazy_enter)) return;
        try self.syncModule();
        var scratch = heap.ArenaAllocator.init(heap.smp_allocator);
        defer scratch.deinit();
        const a = scratch.allocator();
        var words: ArrayList(u32) = .empty;
        var calls: ArrayList(types.CallPatch) = .empty;
        var pointers: ArrayList(types.FnAddrPatch) = .empty;
        var constants: ArrayList(types.RodataPatch) = .empty;
        var globals: ArrayList(types.GlobalPatch) = .empty;
        var externs: ArrayList(types.ExternPatch) = .empty;
        var unwind: types.Unwind = .{};
        _ = try @import("aarch64/function.zig").compileFunction(
            a,
            a,
            a,
            &self.module.functions.items[id],
            .native,
            .native(),
            &.{},
            &words,
            &calls,
            &pointers,
            &constants,
            &globals,
            &externs,
            &unwind,
            null,
        );
        if (unwind.landings.items.len != 0) return error.NoUnwindTables;
        const base = std.mem.alignForward(
            usize,
            self.cursor,
            if (self.module.functions.items[id].machine) |m| @max(4, m.alignment) else 4,
        );
        for (globals.items) |p| switch (p.target) {
            .global => |offset| if (offset > self.globals.len - 64) return error.FnOutOfBounds,
            .thread => |number| _ = try self.module.threads.offset(number),
        };
        for (calls.items) |p| {
            const callee = self.slots.items[p.callee];
            const target = if (p.callee == id) base else callee.body orelse blk: {
                try callee.callers.append(self.allocator, @intCast(base + p.word_idx * 4));
                break :blk callee.stub;
            };
            const delta = @as(i64, @intCast(target / 4)) - @as(i64, @intCast(base / 4)) - p.word_idx;
            words.items[p.word_idx] = enc.relink(words.items[p.word_idx], @intCast(delta));
        }
        for (pointers.items) |p| Arm.address(words.items, base, p.word_idx, p.rd, self.slots.items[p.target_fn].stub);
        for (constants.items) |p| Arm.address(words.items, base, p.word_idx, p.rd, data_base + p.rodata_offset);
        for (globals.items) |p| switch (p.target) {
            .global => |offset| try loadAddress(
                a,
                &words,
                base,
                p.word_idx,
                p.rd,
                @intFromPtr(self.globals.ptr) + offset,
            ),
            .thread => |number| try self.patchThread(words.items, base, p.word_idx, number),
        };
        for (externs.items) |p| try loadAddress(a, &words, base, p.word_idx, p.rd, self.externs[p.sym_id]);
        const bytes = std.mem.sliceAsBytes(words.items);
        if (bytes.len > data_base - base) return error.BranchOutOfRange;
        const dest = self.mem[base..][0..bytes.len];
        executable.publish(dest, bytes);
        self.cursor = base + dest.len;
        self.count += 1;
        slot.body = base;
        // Publish only after I-cache synchronization. Aligned B/BL replacement
        // lets concurrent callers execute either the old resolver or the body.
        self.patch(slot.stub, base, .stub);
        for (slot.callers.items) |site| self.patch(site, base, .call);
        slot.callers.clearAndFree(self.allocator);

        @atomicStore(usize, &slot.target, @intFromPtr(dest.ptr), .release);
    }
};

test "JIT lookup handles literal weak and unresolved symbols" {
    const t = std.testing;
    try t.expectEqual(0, try JitArena.lookup(t.allocator, "\x01_?"));
    try t.expectEqual(0, try JitArena.lookup(t.allocator, "\x01blaze_no_such_symbol?"));
    try t.expectError(error.UnresolvedExternSymbol, JitArena.lookup(t.allocator, "\x01blaze_no_such_symbol"));
}

test {
    _ = @import("x86_64/jit_data_test.zig");
}
