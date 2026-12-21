//! Native Apple Silicon `MAP_JIT` W^X Lazy-JIT Runner.
//!
//! Allocates ONE shared page-aligned `MAP_JIT` RWX arena, toggles Apple Silicon W^X
//! protection via `pthread_jit_write_protect_np(0/1)`, batch-stamps compiled AArch64
//! code + embedded rodata, flushes the instruction cache via `sys_icache_invalidate`,
//! and invokes compiled functions directly in-process in microseconds.

const std = @import("std");
const builtin = @import("builtin");
const supported = builtin.cpu.arch == .aarch64 and (builtin.os.tag.isDarwin() or builtin.os.tag == .linux);
const Allocator = std.mem.Allocator;
const aarch64 = @import("aarch64.zig");
const ssa = @import("../ir/ssa.zig");

const FnId = ssa.FnId;
const CompiledModule = aarch64.CompiledModule;

pub const TestOutcome = union(enum) { passed, panicked: u64, timed_out: u64 };
pub const TestJmpBuf = extern struct { regs: [21]u64 = @splat(0) };
threadlocal var active_test_jmp: ?*TestJmpBuf = null;

// Defined in top-level AArch64 assembly and declared `extern "c"` so LLVM
// in ReleaseFast can never inline, mis-schedule, or skip saving caller state
// across the unwind boundary. Preserves all AAPCS64 callee-saved GPRs and
// FP/SIMD registers (`x19..x30`, `sp`, `d8..d15`).
comptime {
    if (supported) {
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
                \\  cbz x2, 1f
                \\  mov x20, x0
                \\  blr x2
                \\  mov x0, x20
                \\1:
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

extern "c" fn blaze_test_try_call(entry: usize, buf: *TestJmpBuf, ready: ?*const fn () callconv(.c) void) u64;
extern "c" fn blaze_test_longjmp(buf: *TestJmpBuf, code: u64) noreturn;

const TEST_TIMEOUT_CODE: u64 = 0xDEAD_713E_0000_0001;
const ITIMER_REAL = 0;
const IntervalTimer = extern struct {
    it_interval: std.c.timeval = .{ .sec = 0, .usec = 0 },
    it_value: std.c.timeval = .{ .sec = 0, .usec = 0 },
};
extern "c" fn setitimer(which: c_int, timer: *const IntervalTimer, old: ?*IntervalTimer) c_int;

fn alarmHandler(_: std.posix.SIG) callconv(.c) void {
    const slot: *volatile ?*TestJmpBuf = &active_test_jmp;
    const buf = slot.* orelse return;
    slot.* = null;
    blaze_test_longjmp(buf, TEST_TIMEOUT_CODE);
}

fn alarmMask(how: u32) void {
    var mask = std.posix.sigemptyset();
    std.posix.sigaddset(&mask, .ALRM);
    std.posix.sigprocmask(how, &mask, null);
}

// The trampoline invokes this only after saving every register in TestJmpBuf.
fn unblockAlarm() callconv(.c) void {
    alarmMask(std.posix.SIG.UNBLOCK);
}

pub fn blazeTestPanicUnwind(code: u64) callconv(.c) noreturn {
    if (!supported) std.process.exit(101);
    const slot: *volatile ?*TestJmpBuf = &active_test_jmp;
    const buf = slot.* orelse std.process.exit(101);
    slot.* = null;
    blaze_test_longjmp(buf, if (code == 0) 101 else code);
}

extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;

extern "c" fn dlsym(handle: ?*anyopaque, symbol: [*:0]const u8) ?*anyopaque;

pub const JitError = error{
    UnsupportedPlatform,
    TimerFailed,
    EmptyImage,
    UnresolvedExternSymbol,
    FnOutOfBounds,
    OutOfMemory,
} || std.posix.MMapError || std.process.ProtectMemoryError;

const crash = @import("crash_backtrace.zig");

// Incremental and SFI drivers load the arena internally.
pub threadlocal var current_module: ?*const ssa.Module = null;

pub fn traceExit(code: u64) callconv(.c) noreturn {
    if (code == 101) crash.printCurrentBacktrace("exit(101)");
    std.process.exit(@truncate(code));
}

pub const JitArena = struct {
    symbols: crash.Table,

    mem: []align(std.heap.page_size_min) u8,
    globals: []u8,
    fn_byte_offsets: []u32,
    code_bytes: usize,
    allocator: Allocator,

    pub fn installCrashBacktrace(self: *const JitArena) crash.Guard {
        return crash.Guard.install(&self.symbols);
    }

    fn patchAddress(buf: []u8, word_idx: u32, rd: u5, addr: u64) void {
        const off = @as(usize, word_idx) * 4;
        std.mem.writeInt(u32, buf[off..][0..4], aarch64.enc.movz(rd, @truncate(addr), 0), .little);
        std.mem.writeInt(u32, buf[off + 4 ..][0..4], aarch64.enc.movk(rd, @truncate(addr >> 16), 1), .little);
        std.mem.writeInt(u32, buf[off + 8 ..][0..4], aarch64.enc.movk(rd, @truncate(addr >> 32), 2), .little);
        std.mem.writeInt(u32, buf[off + 12 ..][0..4], aarch64.enc.movk(rd, @truncate(addr >> 48), 3), .little);
    }

    /// Batch-stamps an entire `CompiledModule` (all functions + embedded rodata)
    /// into ONE shared Apple Silicon `MAP_JIT` arena.
    pub fn load(allocator: Allocator, compiled: *const CompiledModule) JitError!JitArena {
        if (!supported) return error.UnsupportedPlatform;
        return loadNamed(allocator, compiled, current_module);
    }

    pub fn loadNamed(allocator: Allocator, compiled: *const CompiledModule, module: ?*const ssa.Module) JitError!JitArena {
        return loadReserved(allocator, compiled, module, null);
    }

    fn loadReserved(allocator: Allocator, compiled: *const CompiledModule, module: ?*const ssa.Module, lazy: ?*Lazy) JitError!JitArena {
        if (!supported) return error.UnsupportedPlatform;
        const raw_bytes = compiled.asBytes();
        if (raw_bytes.len == 0) return error.EmptyImage;

        const page_size: usize = std.heap.pageSize();
        const mapped_len = std.mem.alignForward(usize, if (lazy != null) Lazy.capacity else raw_bytes.len, page_size);

        const is_darwin = comptime builtin.os.tag.isDarwin();
        const mem = try std.posix.mmap(
            null,
            mapped_len,
            if (is_darwin)
                .{ .READ = true, .WRITE = true, .EXEC = true }
            else
                .{ .READ = true, .WRITE = true },
            if (is_darwin)
                .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }
            else
                .{ .TYPE = .PRIVATE, .ANONYMOUS = true },
            -1,
            0,
        );
        errdefer std.posix.munmap(mem);

        const offsets = try allocator.dupe(u32, compiled.fn_byte_offsets.items);
        errdefer allocator.free(offsets);

        var size: usize = if (lazy) |l| l.global_size else 256;
        if (@hasField(CompiledModule, "globals_size")) {
            size = @max(size, @as(usize, compiled.globals_size));
        }
        for (compiled.global_patches.items) |gp| {
            if ((@as(usize, gp.word_idx) + 4) * 4 > raw_bytes.len) return error.FnOutOfBounds;
            const needed = std.math.add(usize, gp.offset, 64) catch return error.OutOfMemory;
            size = @max(size, needed);
        }
        size = (std.math.add(usize, size, 15) catch return error.OutOfMemory) & ~@as(usize, 15);
        const globals = try allocator.alloc(u8, size);
        errdefer allocator.free(globals);
        @memset(globals, 0);

        // Resolve before disabling write protection so lookup failures never leave JIT pages writable.
        const rtld_default: ?*anyopaque = if (is_darwin) @ptrFromInt(@as(usize, @bitCast(@as(isize, -2)))) else null;
        const addresses = try allocator.alloc(usize, compiled.extern_syms.items.len);
        defer if (lazy == null) allocator.free(addresses);
        errdefer if (lazy != null) allocator.free(addresses);
        for (compiled.extern_syms.items, addresses) |sym, *address| {
            var name: []const u8 = sym;
            if (name.len != 0 and name[0] == 1) {
                name = name[1..];
                if (is_darwin and std.mem.startsWith(u8, name, "_")) name = name[1..];
            }
            if (name.len == 0 or std.mem.findScalar(u8, name, 0) != null) return error.UnresolvedExternSymbol;
            const c_name = try allocator.dupeSentinel(u8, name, 0);
            defer allocator.free(c_name);
            address.* = @intFromPtr(dlsym(rtld_default, c_name.ptr) orelse return error.UnresolvedExternSymbol);
        }

        const darwin_jit = is_darwin and builtin.cpu.arch == .aarch64;
        if (darwin_jit) pthread_jit_write_protect_np(0);
        @memcpy(mem[0..raw_bytes.len], raw_bytes);
        for (compiled.global_patches.items) |gp| {
            patchAddress(mem, gp.word_idx, gp.rd, @intFromPtr(globals.ptr) + gp.offset);
        }
        for (compiled.extern_patches.items) |ep| {
            patchAddress(mem, ep.word_idx, ep.rd, addresses[ep.sym_id]);
        }
        if (darwin_jit) {
            pthread_jit_write_protect_np(1);
            sys_icache_invalidate(mem.ptr, raw_bytes.len);
        } else {
            try std.process.protectMemory(mem, .{ .read = true, .execute = true });
            if (builtin.cpu.arch == .aarch64) {
                // Architectural AArch64 data/instruction cache synchronization using exact
                // CTR_EL0 minimum line sizes (handles 32B, 64B, and 128B cores safely).
                const ctr_el0 = asm ("mrs %[ret], ctr_el0"
                    : [ret] "=r" (-> u64),
                );
                const dline_bytes: usize = @as(usize, 4) << @as(u6, @truncate((ctr_el0 >> 16) & 0xF));
                const iline_bytes: usize = @as(usize, 4) << @as(u6, @truncate(ctr_el0 & 0xF));

                const start_addr: usize = @intFromPtr(mem.ptr);
                const end_addr: usize = start_addr + raw_bytes.len;
                var addr: usize = start_addr & ~(dline_bytes - 1);
                while (addr < end_addr) : (addr += dline_bytes) {
                    asm volatile ("dc cvau, %[p]"
                        :
                        : [p] "r" (addr),
                        : .{ .memory = true });
                }
                asm volatile ("dsb ish" ::: .{ .memory = true });
                addr = start_addr & ~(iline_bytes - 1);
                while (addr < end_addr) : (addr += iline_bytes) {
                    asm volatile ("ic ivau, %[p]"
                        :
                        : [p] "r" (addr),
                        : .{ .memory = true });
                }
                asm volatile ("dsb ish\nisb" ::: .{ .memory = true });
            }
        }

        if (lazy) |l| {
            l.mem = mem;
            l.globals = globals;
            l.externs = addresses;
        }
        return .{
            .symbols = .{ .base = @intFromPtr(mem.ptr), .len = @as(usize, compiled.code_words) * 4, .offsets = offsets, .functions = if (module) |m| m.functions.items else &.{} },
            .mem = mem,
            .globals = globals,
            .fn_byte_offsets = offsets,
            .code_bytes = @as(usize, compiled.code_words) * 4,
            .allocator = allocator,
        };
    }

    pub fn deinit(self: *JitArena) void {
        if (supported) std.posix.munmap(self.mem);
        self.allocator.free(self.globals);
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
        const addr: usize = @intFromPtr(self.mem.ptr) + off;
        return @ptrFromInt(addr);
    }

    pub fn callTest(self: *const JitArena, fn_id: FnId) JitError!TestOutcome {
        return self.callTestWithTimeout(fn_id, 0);
    }

    /// Timed calls require exclusive use of the process timer and SIGALRM
    /// blocked on all other threads.
    pub fn callTestWithTimeout(self: *const JitArena, fn_id: FnId, timeout_ms: u64) JitError!TestOutcome {
        if (!supported) return error.UnsupportedPlatform;
        var guard = self.installCrashBacktrace();
        defer guard.deinit();
        const entry = try self.getFn(*const fn () callconv(.c) void, fn_id);
        var buf: TestJmpBuf = .{};
        const slot: *volatile ?*TestJmpBuf = &active_test_jmp;
        const previous = slot.*;
        slot.* = &buf;
        defer slot.* = previous;
        var old: std.posix.Sigaction = undefined;
        if (timeout_ms != 0) {
            alarmMask(std.posix.SIG.BLOCK);
            std.posix.sigaction(.ALRM, &.{
                .handler = .{ .handler = alarmHandler },
                .mask = std.posix.sigemptyset(),
                .flags = std.posix.SA.NODEFER,
            }, &old);
        }
        defer if (timeout_ms != 0) {
            if (setitimer(ITIMER_REAL, &.{}, null) != 0) std.process.exit(101);
            unblockAlarm();
            std.posix.sigaction(.ALRM, &old, null);
        };
        if (timeout_ms != 0 and setitimer(ITIMER_REAL, &.{ .it_value = .{
            .sec = @intCast(timeout_ms / 1000),
            .usec = @intCast((timeout_ms % 1000) * 1000),
        } }, null) != 0) return error.TimerFailed;
        const code = blaze_test_try_call(@intFromPtr(entry), &buf, if (timeout_ms != 0) &unblockAlarm else null);
        slot.* = null;
        if (timeout_ms != 0 and code == TEST_TIMEOUT_CODE) return .{ .timed_out = timeout_ms };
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
    const Slot = extern struct { target: usize, owner: *Lazy, id: FnId };
    const stride = 24;
    allocator: Allocator,
    module: *const ssa.Module,
    slots: []Slot,
    global_size: usize = 256,
    mem: []u8 = &.{},
    globals: []u8 = &.{},
    externs: []usize = &.{},
    data: usize,
    cursor: usize,
    count: usize = 0,
    lock: std.atomic.Mutex = .unlocked,

    pub fn deinit(self: *Lazy) void {
        self.allocator.free(self.slots);
        self.allocator.free(self.externs);
    }

    pub fn prepare(self: *Lazy, a: Allocator, m: *const ssa.Module) !CompiledModule {
        if (!supported_host) return error.UnsupportedPlatform;
        const n = m.functions.items.len;
        const data = std.mem.alignForward(usize, n * stride, @max(4, m.rodata_alignment));
        const end = data + std.mem.alignForward(usize, m.rodata.items.len, 4);
        if (end >= capacity) return error.BranchOutOfRange;
        self.* = .{ .allocator = a, .module = m, .slots = try a.alloc(Slot, n), .data = data, .cursor = end };
        errdefer self.deinit();
        var out: CompiledModule = .{ .code_words = @intCast(data / 4) };
        errdefer out.deinit(a);
        try out.words.resize(a, end / 4);
        @memset(out.words.items, 0);
        try out.extern_syms.ensureTotalCapacity(a, m.extern_syms.items.len);
        for (m.extern_syms.items) |name| out.extern_syms.appendAssumeCapacity(try a.dupe(u8, name));
        for (m.functions.items, self.slots, 0..) |*f, *slot, i| {
            slot.* = .{ .owner = self, .id = @intCast(i), .target = @intFromPtr(&blaze_lazy_enter) };
            try out.fn_byte_offsets.append(a, @intCast(i * stride));
            const idx = i * stride / 4;
            JitArena.patchAddress(std.mem.sliceAsBytes(out.words.items), @intCast(idx), 16, @intFromPtr(slot));
            out.words.items[idx + 4] = enc.ldar64(17, 16);
            out.words.items[idx + 5] = 0xd61f0220; // br x17
            for (f.insts.items(.op), f.insts.items(.lhs)) |op, lhs| {
                if (op == .global_addr) self.global_size = @max(self.global_size, @as(usize, lhs) + 64);
            }
        }
        const bytes = std.mem.sliceAsBytes(out.words.items)[data..];
        @memcpy(bytes[0..m.rodata.items.len], m.rodata.items);
        for (m.vtable_entries.items) |v| {
            const delta = @as(i64, v.callee) * stride - @as(i64, @intCast(data + v.rodata_offset));
            std.mem.writeInt(i32, bytes[v.rodata_offset..][0..4], @intCast(delta), .little);
        }
        return out;
    }

    pub fn load(self: *Lazy, a: Allocator, image: *const CompiledModule) !JitArena {
        return JitArena.loadReserved(a, image, self.module, self);
    }

    fn resolve(slot: *Slot) callconv(.c) usize {
        slot.owner.promote(slot.id) catch |err| {
            std.debug.print("blaze run: codegen failed for {s}: {s}\n", .{ slot.owner.module.functions.items[slot.id].name, @errorName(err) });
            std.process.exit(1);
        };
        return @atomicLoad(usize, &slot.target, .acquire);
    }

    fn address(words: []u32, base: usize, idx: u32, rd: u5, target: usize) void {
        const pages = @as(i64, @intCast(target >> 12)) - @as(i64, @intCast((base + @as(usize, idx) * 4) >> 12));
        words[idx] = enc.adrp(rd, @intCast(pages));
        words[idx + 1] = enc.addImm(rd, rd, @truncate(target), false);
    }

    pub fn promote(self: *Lazy, id: FnId) !void {
        while (!self.lock.tryLock()) std.atomic.spinLoopHint();
        defer self.lock.unlock();
        const slot = &self.slots[id];
        if (@atomicLoad(usize, &slot.target, .acquire) != @intFromPtr(&blaze_lazy_enter)) return;
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        const a = scratch.allocator();
        var words: std.ArrayList(u32) = .empty;
        var calls: std.ArrayList(types.CallPatch) = .empty;
        var pointers: std.ArrayList(types.FnAddrPatch) = .empty;
        var constants: std.ArrayList(types.RodataPatch) = .empty;
        var globals: std.ArrayList(types.GlobalPatch) = .empty;
        var externs: std.ArrayList(types.ExternPatch) = .empty;
        _ = try @import("aarch64/function.zig").compileFunction(a, a, a, &self.module.functions.items[id], .native, &.{}, &words, &calls, &pointers, &constants, &globals, &externs);
        const base = self.cursor;
        const bytes = std.mem.sliceAsBytes(words.items);
        if (bytes.len > capacity - base) return error.BranchOutOfRange;
        for (calls.items) |p| {
            const delta = @as(i64, p.callee) * (stride / 4) - @as(i64, @intCast(base / 4)) - p.word_idx;
            words.items[p.word_idx] = enc.bl(@intCast(delta));
        }
        for (pointers.items) |p| address(words.items, base, p.word_idx, p.rd, @as(usize, p.target_fn) * stride);
        for (constants.items) |p| address(words.items, base, p.word_idx, p.rd, self.data + p.rodata_offset);
        for (globals.items) |p| JitArena.patchAddress(bytes, p.word_idx, p.rd, @intFromPtr(self.globals.ptr) + p.offset);
        for (externs.items) |p| JitArena.patchAddress(bytes, p.word_idx, p.rd, self.externs[p.sym_id]);
        const dest = self.mem[base..][0..bytes.len];
        pthread_jit_write_protect_np(0);
        @memcpy(dest, bytes);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(dest.ptr, dest.len);
        self.cursor += dest.len;
        self.count += 1;
        @atomicStore(usize, &slot.target, @intFromPtr(dest.ptr), .release);
    }
};
