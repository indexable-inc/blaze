const fixture = @import("fixture.zig");
const Probe = @import("thread_probe.zig");
const std = @import("std");
const testing = std.testing;
const ssa = @import("../../ir/ssa/mod.zig");
const aarch64 = @import("../aarch64.zig");
const jit = @import("../jit.zig");
const macho = @import("../macho.zig");
const SsaBuilder = ssa.SsaBuilder;
const Module = ssa.Module;
const math = std.math;
const mem = std.mem;
const posix = std.posix;

test "4. Live Signed Mach-O executable: codesign --verify --strict + memchr + SVC #0x80 write + exit 42" {
    try fixture.requireAppleSilicon();
    const allocator = testing.allocator;

    var mod: Module = .{};
    defer mod.deinit(allocator);

    const hay = "hello_blaze_ripgrep\n";
    const ok_msg = "BLAZE_OK\n";
    const hay_off = try mod.addRodata(allocator, hay);
    const ok_off = try mod.addRodata(allocator, ok_msg);

    // Fn 0 (`main`): runs memchr(hay, 'r', hay.len); if == 12 writes "BLAZE_OK\n" via SVC #0x80 (SYS_write = 4) and
    // exits 42 via SVC #0x80 (SYS_exit = 1).
    {
        var b = try SsaBuilder.init(allocator, "main", &.{}, .u64);
        defer b.deinit();

        const entry = try b.createBlock();
        const ok_blk = try b.createBlock();
        const fail_blk = try b.createBlock();

        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const hay_ptr = try b.strPtr(hay_off, @intCast(hay.len));
        const needle_r = try b.constU64('r');
        const hay_len = try b.constU64(hay.len);
        const found_off = try b.memchr(hay_ptr, needle_r, hay_len);
        const expected_12 = try b.constU64(12);
        const is_ok = try b.cmp(.cmp_eq, found_off, expected_12);
        try b.branch(is_ok, ok_blk, fail_blk);

        b.switchToBlock(ok_blk);
        try b.sealBlock(ok_blk);
        const fd_stdout = try b.constU64(1);
        const msg_ptr = try b.strPtr(ok_off, @intCast(ok_msg.len));
        const msg_len = try b.constU64(ok_msg.len);
        _ = try b.syscall(4, &.{ fd_stdout, msg_ptr, msg_len }); // Darwin SYS_write = 4
        const code_42 = try b.constU64(42);
        _ = try b.syscall(1, &.{code_42}); // Darwin SYS_exit = 1
        try b.ret(code_42);

        b.switchToBlock(fail_blk);
        try b.sealBlock(fail_blk);
        const code_99 = try b.constU64(99);
        _ = try b.syscall(1, &.{code_99});
        try b.ret(code_99);

        _ = try mod.addFunction(allocator, try b.finish());
    }

    var compiled = try fixture.compileNative(testing.allocator, &mod);
    defer compiled.deinit(allocator);

    try verifySignedChild(&compiled, 0, "blaze_macho_live_test", "BLAZE_OK\n", 42);
}

fn verifySignedChild(
    compiled: *aarch64.CompiledModule,
    entry: ssa.FnId,
    comptime name: []const u8,
    stdout: []const u8,
    code: u8,
) !void {
    const allocator = testing.allocator;
    const io = testing.io;
    const out_path = "/tmp/" ++ name;
    try (@import("../executable.zig").Image{ .aarch64_macos = compiled.* }).write(allocator, io, out_path, entry, name);
    defer std.Io.Dir.deleteFileAbsolute(io, out_path) catch {};

    try fixture.checkSignature(out_path);

    // 2. Execute the standalone signed Mach-O binary natively on Apple Silicon!
    const run_res = try std.process.run(allocator, io, .{
        .argv = &.{out_path},
    });
    defer allocator.free(run_res.stdout);
    defer allocator.free(run_res.stderr);

    try testing.expectEqualStrings(stdout, run_res.stdout);
    try testing.expectEqual(std.process.Child.Term{ .exited = code }, run_res.term);
}

test "MAP_JIT ADRP + ADD loads a string beyond 1.5 MiB of rodata" {
    var mod: Module = .{};
    defer mod.deinit(testing.allocator);
    // Force both a page displacement beyond ADR reach and a nonzero low offset.
    try mod.rodata.resize(testing.allocator, 1536 * 1024 + 37);
    @memset(mod.rodata.items, 0);
    const offset = try mod.addRodata(testing.allocator, "Zig");

    var b = try fixture.builder("far_string", &.{});
    defer b.deinit();
    const ptr = try b.strPtr(offset, 3);
    try b.ret(try b.load8(ptr, 0));
    try mod.functions.ensureUnusedCapacity(testing.allocator, 1);
    const id = try mod.addFunction(testing.allocator, try b.finish());

    var arena = try fixture.load(&mod);
    defer arena.deinit();
    try testing.expectEqual(@as(u64, 'Z'), try arena.call0(id));
}

test "native mixed vector reductions retain independent result widths" {
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try fixture.builder("mixed_sums", &.{ .ptr, .ptr });
    defer b.deinit();
    const src = try b.param(0);
    const dst = try b.param(1);
    for ([_]ssa.VectorOp{ .sum, .vsum_u8x16, .vsum_u32x4, .vpopcnt128 }, 0..) |op, i| {
        try b.store64(dst, try b.vector(op, src, ssa.NONE, ssa.NONE), @intCast(8 * i));
    }
    try b.ret(try b.load64(dst, 0));
    _ = try mod.addFunction(a, try b.finish());
    const host = @import("builtin");
    const x86 = @import("../x86_64.zig");
    var image = try x86.compileModule(a, &mod, if (host.os.tag == .windows) .native_windows else .native);
    defer image.deinit(a);
    var arena = if (host.cpu.arch == .x86_64) try jit.JitArena.load(a, &image) else try fixture.load(&mod);
    defer arena.deinit();
    for ([_][4]u32{ @splat(0xffff_ffff), .{ 0x1234_5678, 0x8000_0000, 11, 0x00ff_aa55 } }) |words| {
        var actual: [4]u64 = undefined;
        var expected: [4]u64 = @splat(0);
        for (mem.asBytes(&words)) |byte| expected[1] += byte;
        expected[0] = expected[1] & 255;
        for (words) |word| {
            expected[2] += word;
            expected[3] += @popCount(word);
        }
        try testing.expectEqual(expected[0], try arena.call2(0, @intFromPtr(&words), @intFromPtr(&actual)));
        try testing.expectEqual(expected, actual);
    }
}

test "MAP_JIT typed vector load survives overwriting both source lanes" {
    var mod: Module = .{};
    defer mod.deinit(testing.allocator);
    var b = try fixture.builder("snapshot", &.{ .ptr, .ptr });
    defer b.deinit();
    const src = try b.param(0);
    const dst = try b.param(1);
    const x = try b.load128(.u64x2, src, 0);
    const zero = try b.constU64(0);
    try b.store64(src, zero, 0);
    try b.store64(src, zero, 8);
    const sum = try b.v128(.vadd_u64x2, x, x);
    try b.store128(dst, sum, 0);
    try b.ret(try b.load64(dst, 8));
    _ = try mod.addFunction(testing.allocator, try b.finish());
    var arena = try fixture.load(&mod);
    defer arena.deinit();
    var input = [2]u64{ math.maxInt(u64), 21 };
    var output: [2]u64 = @splat(0);
    try testing.expectEqual(@as(u64, 42), try arena.call2(0, @intFromPtr(&input), @intFromPtr(&output)));
    try testing.expectEqual([2]u64{ 0, 0 }, input);
    try testing.expectEqual([2]u64{ math.maxInt(u64) - 1, 42 }, output);
}

test "MAP_JIT signed and unsigned high products, carry and borrow on runtime operands" {
    var mod: Module = .{};
    defer mod.deinit(testing.allocator);
    inline for (.{
        SsaBuilder.umulh,
        SsaBuilder.addsC,
        SsaBuilder.subsB,
        SsaBuilder.smulh,
    }, .{ "high", "carry", "borrow", "signed_high" }) |emit, name| {
        var b = try fixture.builder(name, &.{ .u64, .u64 });
        defer b.deinit();
        const a = try b.param(0);
        const c = try b.param(1);
        try b.ret(try emit(&b, a, c));
        _ = try mod.addFunction(testing.allocator, try b.finish());
    }
    var arena = try fixture.load(&mod);
    defer arena.deinit();
    const max = math.maxInt(u64);
    try testing.expectEqual(@as(u64, 1 << 62), try arena.call2(0, 1 << 63, 1 << 63));
    try testing.expectEqual(@as(u64, max - 1), try arena.call2(0, max, max));
    try testing.expectEqual(@as(u64, 1), try arena.call2(1, max, 1));
    try testing.expectEqual(@as(u64, 0), try arena.call2(1, max, 0));
    try testing.expectEqual(@as(u64, 1), try arena.call2(2, 0, 1));
    try testing.expectEqual(@as(u64, 0), try arena.call2(2, 1, 0));
    try testing.expectEqual(@as(u64, 1 << 62), try arena.call2(3, 1 << 63, 1 << 63));
    try testing.expectEqual(@as(u64, max), try arena.call2(3, 1 << 63, 1));
    try testing.expectEqual(@as(u64, 0), try arena.call2(3, max, max));
}

test "MAP_JIT Darwin close(-1) returns negative EBADF" {
    try fixture.requireAppleSilicon();
    var mod: Module = .{};
    defer mod.deinit(testing.allocator);
    var b = try fixture.builder("close_invalid", &.{});
    defer b.deinit();
    const fd = try b.constU64(math.maxInt(u64));
    try b.ret(try b.syscall(6, &.{fd}));
    const id = try mod.addFunction(testing.allocator, try b.finish());
    var arena = try fixture.load(&mod);
    defer arena.deinit();
    try testing.expectEqual(@as(i64, -9), @as(i64, @bitCast(try arena.call0(id))));
}

test "MAP_JIT slot-relative signed vtable dispatch swaps indirect arguments" {
    const allocator = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(allocator);
    for ([_]u64{ 7, 19 }) |increment| {
        var b = try fixture.builder(if (increment == 7) "first" else "second", &.{ .u64, .u64 });
        defer b.deinit();
        const x = try b.param(0);
        const y = try b.param(1);
        try b.ret(try b.add(try b.sub(x, y), try b.constU64(increment)));
        _ = try mod.addFunction(allocator, try b.finish());
    }
    _ = try mod.addRodata(allocator, "x");
    const offset = try mod.addVtable(allocator, &.{}, &.{ 0, 1 });
    try testing.expectEqual(@as(u32, 4), offset);
    try testing.expectEqualSlices(u8, &@as([8]u8, @splat(0)), mod.rodata.items[offset..][0..8]);

    var b = try fixture.builder("dispatch", &.{ .u64, .u64 });
    defer b.deinit();
    const index = try b.param(0);
    const arg = try b.param(1);
    const slot = try b.gep(try b.strPtr(offset, 8), index, 4);
    const shift = try b.constU64(32);
    const delta = try b.asr(try b.shl(try b.load32(slot, 0), shift), shift);
    const target = try b.gep(slot, delta, 1);
    try b.ret(try b.callIndirect(target, .u64, &.{ arg, index }));
    const dispatch = try mod.addFunction(allocator, try b.finish());
    var arena = try fixture.load(&mod);
    defer arena.deinit();
    try testing.expectEqual(@as(u64, 107), try arena.call2(dispatch, 0, 100));
    try testing.expectEqual(@as(u64, 118), try arena.call2(dispatch, 1, 100));
}

test "MAP_JIT callTest catches nested indirect panic and resumes normal calls" {
    const allocator = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(allocator);
    var leaf = try fixture.builder("panic_leaf", &.{.u64});
    defer leaf.deinit();
    const code = try leaf.param(0);
    const unwind = try leaf.constTyped(.ptr, @intFromPtr(&jit.blazeTestPanicUnwind));
    _ = try leaf.callIndirect(unwind, .u64, &.{code});
    try leaf.ret(code);
    const leaf_id = try mod.addFunction(allocator, try leaf.finish());

    for ([_]u64{ 42, 0, 7 }) |value| {
        var b = try fixture.builder(switch (value) {
            42 => "nested",
            0 => "zero_code",
            else => "normal",
        }, &.{});
        defer b.deinit();
        const arg = try b.constU64(value);
        if (value != 7) _ = try b.callIndirect(try b.fnPtr(leaf_id), .u64, &.{arg});
        try b.ret(arg);
        _ = try mod.addFunction(allocator, try b.finish());
    }
    var arena = try fixture.load(&mod);
    defer arena.deinit();
    try testing.expectEqual(jit.TestOutcome{ .panicked = 42 }, try arena.callTest(1));
    try testing.expectEqual(@as(jit.TestOutcome, .passed), try arena.callTest(3));
    try testing.expectEqual(jit.TestOutcome{ .panicked = 101 }, try arena.callTest(2));
    try testing.expectEqual(@as(jit.TestOutcome, .passed), try arena.callTest(3));
}

test "libSystem sysconf and getpid via MAP_JIT and signed Mach-O" {
    try fixture.requireAppleSilicon();
    const allocator = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(allocator);

    var b = try SsaBuilder.init(allocator, "probe", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const sysconf = try b.externAddr(try mod.internExternSym(allocator, "sysconf"));
    const limit = try b.callIndirect(sysconf, .u64, &.{try b.constU64(72)}); // _SC_HOST_NAME_MAX
    const getpid = try b.externAddr(try mod.internExternSym(allocator, "getpid"));
    const pid = try b.callIndirect(getpid, .u32, &.{});
    const zero = try b.constU64(0);
    const valid = try b.select(.u64, try b.cmp(.cmp_lt, zero, limit), try b.constU64(42), zero);
    try b.ret(try b.select(.u64, try b.cmp(.cmp_lt, zero, pid), valid, zero));
    const probe = try mod.addFunction(allocator, try b.finish());

    // Only the child enters this wrapper. The JIT probe never writes to stdout.
    var child = try SsaBuilder.init(allocator, "main", &.{}, .u64);
    defer child.deinit();
    const start = try child.createBlock();
    child.switchToBlock(start);
    try child.sealBlock(start);
    const result = try child.call(probe, .u64, &.{});
    const msg = "libSystem\n";
    const ptr = try child.strPtr(try mod.addRodata(allocator, msg), msg.len);
    _ = try child.syscall(4, &.{ try child.constU64(1), ptr, try child.constU64(msg.len) });
    _ = try child.syscall(1, &.{result});
    try child.ret(result);
    const main = try mod.addFunction(allocator, try child.finish());

    var compiled = try fixture.compileNative(testing.allocator, &mod);
    defer compiled.deinit(allocator);
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();
    try testing.expectEqual(@as(u64, 42), try arena.call0(probe));
    try verifySignedChild(&compiled, main, "blaze_macho_libsystem", msg, 42);
}

test "MAP_JIT fuel exhaustion in a self-loop allows a fresh call" {
    const sfi = @import("../sfi/in_daemon_sfi.zig");
    if (!sfi.supported) return error.SkipZigTest;
    var engine = try sfi.SfiEngine.init(.fuel);
    defer engine.deinit();

    const enc = aarch64.enc;
    const fuel = aarch64.SFI_FUEL_REG;
    // The independent countdown also bounds the loop if the fuel guard regresses.
    const words = [_]u32{
        enc.movz(1, 4, 0),
        enc.subsImm(fuel, fuel, 1),
        enc.bCond(.cs, 2),
        enc.br(23), // SFI fuel exhaustion gate
        enc.subImm(1, 1, 1, false),
        enc.cbnz(1, -4),
        enc.movz(0, 42, 0),
        @import("../../accel/inproc_sfi_exec.zig").leave,
    };
    const exhausted = try engine.execute(&words, 3);
    try testing.expect(exhausted.fuel_exhausted);
    try testing.expectEqual(0, exhausted.exit_code);
    const completed = try engine.execute(&words, 4);
    try testing.expect(!completed.fuel_exhausted);
    try testing.expectEqual(42, completed.exit_code);
}

test "MAP_JIT memchr masks the needle and finds the first match across NEON and scalar tails" {
    const allocator = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(allocator);
    var b = try SsaBuilder.init(allocator, "scan", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const ptr = try b.param(0);
    const needle = try b.param(1);
    const len = try b.param(2);
    try b.ret(try b.memchr(ptr, needle, len));
    _ = try mod.addFunction(allocator, try b.finish());

    var compiled = try aarch64.compileModule(allocator, &mod, .native, .native());
    defer compiled.deinit(allocator);
    try testing.expectEqual(@as(usize, 2), mem.countScalar(u32, compiled.words.items, 0x6e24_8c00));
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();
    const scan = try arena.getFn(*const fn ([*]const u8, u64, usize) callconv(.c) usize, 0);
    const storage = try allocator.alloc(u8, 256 * 1024);
    defer allocator.free(storage);
    @memset(storage, 'a');
    const bytes = storage[1..];
    const key = 0xDEAD_BEEF_0000_0100 | 'z';
    const absent = math.maxInt(usize);
    for (0..4097) |n| {
        bytes[n] = 'z';
        try testing.expectEqual(@as(usize, absent), scan(bytes.ptr, key, n));
        bytes[n] = 'a';
        if (n == 0) continue;
        bytes[n - 1] = 'z';
        try testing.expectEqual(n - 1, scan(bytes.ptr, key, n));
        bytes[n - 1] = 'a';
    }
    for (0..64) |lane| {
        @memset(bytes[lane..64], 'z');
        try testing.expectEqual(lane, scan(bytes.ptr, key, 64));
        if (lane < 16) try testing.expectEqual(lane, scan(bytes.ptr, key, 16));
        bytes[lane] = 'a';
    }

    const rounds = 512;
    const start = std.Io.Clock.awake.now(testing.io);
    for (0..rounds) |_| try testing.expectEqual(@as(usize, absent), scan(storage.ptr, key, storage.len));
    const ns = start.durationTo(std.Io.Clock.awake.now(testing.io)).nanoseconds;
    const rate = @as(f64, @floatFromInt(storage.len * rounds)) / @as(f64, @floatFromInt(ns));
    std.debug.print("NEON memchr, 256 KiB miss: {d:.2} GB/s\n", .{rate});
}

test "backend live JIT crash backtrace" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    try fixture.requireArmJit();
    const a = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(a);
    var b = try fixture.builder("trigger_fault", &.{});
    defer b.deinit();
    try b.ret(try b.load64(try b.constTyped(.ptr, 0), 0));
    const id = try mod.addFunction(a, try b.finish());
    var image = try fixture.compileNative(a, &mod);
    defer image.deinit(a);
    var arena = try jit.JitArena.loadNamed(a, &image, &mod);
    defer arena.deinit();
    try captureCrash(&arena, id);
}

fn captureCrash(arena: *jit.JitArena, id: u32) !void {
    var pipe: [2]c_int = undefined;
    if (std.c.pipe(&pipe) != 0) return error.PipeFailed;
    defer _ = std.c.close(pipe[0]);
    const pid = @import("../executable_memory.zig").fork();
    if (pid == 0) {
        _ = std.c.close(pipe[0]);
        if (std.c.dup2(pipe[1], 2) < 0) std.c._exit(2);
        _ = std.c.close(pipe[1]);
        _ = arena.call0(id) catch std.c._exit(3);
        std.c._exit(0);
    }
    _ = std.c.close(pipe[1]);
    if (pid < 0) return error.ForkFailed;
    var buf: [8192]u8 = undefined;
    var len: usize = 0;
    while (len < buf.len) {
        const n = std.c.read(pipe[0], buf[len..].ptr, buf.len - len);
        if (n < 0 and posix.errno(n) == .INTR) continue;
        if (n <= 0) break;
        len += @intCast(n);
    }
    var status: c_int = 0;
    while (std.c.waitpid(pid, &status, 0) < 0) if (posix.errno(-1) != .INTR) return error.WaitFailed;
    const trace = buf[0..len];
    errdefer std.debug.print("{s}", .{trace});
    const sig = status & 127;
    try testing.expect(sig == @backingInt(posix.SIG.SEGV) or sig == @backingInt(posix.SIG.BUS));
    try testing.expect(mem.startsWith(u8, trace, "blaze crash: SIG"));
    try testing.expect(mem.find(u8, trace, " at 0x") != null);
    try testing.expect(mem.find(u8, trace, "\n  #0 0x") != null);
    try testing.expect(mem.find(u8, trace, "trigger_fault +0x") != null);
}

/// Returns the address of the global at `offset` in x0.
fn globalAddressImage(a: mem.Allocator, offset: u32) !aarch64.CompiledModule {
    var code: aarch64.CompiledModule = .{};
    errdefer code.deinit(a);
    // The two words of the address, then RET.
    try code.words.appendSlice(a, &.{ 0, 0, aarch64.enc.RET });
    code.code_words = @intCast(code.words.items.len);
    try code.fn_byte_offsets.append(a, 0);
    try code.global_patches.append(a, .{ .word_idx = 0, .target = .{ .global = offset }, .rd = 0 });
    return code;
}

test "MAP_JIT patches globals beyond the initial 256 bytes" {
    try fixture.requireArmJit();
    var code = try globalAddressImage(testing.allocator, 4096);
    defer code.deinit(testing.allocator);
    var arena = try jit.JitArena.load(testing.allocator, &code);
    defer arena.deinit();
    try testing.expect(arena.globals.len >= 4104);
    try testing.expectEqual(@intFromPtr(&arena.globals[4096]), try arena.call0(0));
}

test "backend Mach-O grows __bss by pages and rejects out-of-range ADRP" {
    const a = testing.allocator;
    var code = try globalAddressImage(a, 24576);
    defer code.deinit(a);
    const image = try macho.emitExecutable(a, &code, 0, "globals");
    defer a.free(image);
    const section = mem.find(u8, image, "__bss") orelse return error.MissingBss;
    try testing.expectEqual(32768, mem.readInt(u64, image[section + 40 ..][0..8], .little));
    code.global_patches.items[0].target = .{ .global = 0xffff_fff0 };
    try testing.expectError(error.AdrpOutOfRange, macho.emitExecutable(a, &code, 0, "globals"));
}

test "JIT thread locals start from their image in each thread" {
    for ([_]u32{ 8, 16, 4096 }) |alignment| {
        var mod: Module = .{};
        defer mod.deinit(testing.allocator);
        const id = try Probe.add(&mod, alignment);
        var arena = try @import("calling.zig").publish(testing.allocator, &mod);
        defer arena.deinit();
        try Probe.expectThreads(&arena, id);
    }
}

test "saved images and lazy JITs build the thread locals of their own process" {
    try fixture.requireArmJit();
    const images = @import("../jit_image.zig");
    var scratch = std.heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    const a = scratch.allocator();
    for ([_]u32{ 8, 4096 }) |alignment| {
        var mod: Module = .{};
        const id = try Probe.add(&mod, alignment);
        defer mod.deinit(testing.allocator);
        var compiled = try fixture.compileNative(testing.allocator, &mod);
        defer compiled.deinit(testing.allocator);
        const image: images.Image = .{ .compiled = compiled, .main = id, .kind = .scalar, .size = 8 };
        const bytes = try images.encode(a, image);
        for (0..2) |_| {
            var loaded = try images.decode(a, bytes);
            var arena = try jit.JitArena.loadNamed(testing.allocator, &loaded.compiled, null);
            defer arena.deinit();
            try Probe.expectThreads(&arena, id);
            // Running it put no address into what is saved.
            try testing.expectEqualSlices(u8, bytes, try images.encode(a, loaded));
        }
        if (alignment == 8) {
            for (0..bytes.len) |end| {
                if (images.decode(a, bytes[0..end])) |_| return error.TruncationAccepted else |err| switch (err) {
                    error.EndOfStream, error.Corrupt => {},
                    else => return err,
                }
            }
        }
        for (0..4) |k| {
            var wrong = image;
            const threads = &wrong.compiled.threads;
            switch (k) {
                0 => threads.at += 4,
                1 => threads.alignment = 3,
                2 => threads.size = 8,
                else => threads.offsets = threads.offsets[0..1],
            }
            try testing.expectError(error.Corrupt, images.decode(a, try images.encode(a, wrong)));
        }

        if (!jit.Lazy.supported_host) continue;
        {
            var lazy: jit.Lazy = undefined;
            var prepared = try lazy.prepare(testing.allocator, &mod);
            defer prepared.deinit(testing.allocator);
            defer lazy.deinit();
            var arena = try lazy.load(testing.allocator, &prepared);
            defer arena.deinit();
            try Probe.expectThreads(&arena, id);
            try testing.expectEqual(1, lazy.count);
        }
    }
}

test "signed Mach-O thread locals start from their image in each thread" {
    try fixture.requireAppleSilicon();
    const a = testing.allocator;
    // The loader gives 16 bytes of alignment. More goes through our own descriptors.
    for ([_]u32{ 16, 32, 4096 }) |alignment| {
        var mod: Module = .{};
        defer mod.deinit(a);
        const main = try Probe.addMain(&mod, alignment, true);
        var compiled = try fixture.compileNative(a, &mod);
        defer compiled.deinit(a);
        try verifySignedChild(&compiled, main, "blaze_macho_threads", "", 42);
    }
}

const ShiftCase = struct { fn_id: ssa.FnId, aux: u32, binary: bool };

fn addShiftCases(a: mem.Allocator, mod: *Module, cases: *std.ArrayListUnmanaged(ShiftCase)) !void {
    const immediate_ops = [_]ssa.VectorOp{ .vshli, .vshri, .vsari, .vroli };
    const lane_ops = [_]ssa.VectorOp{
        .vshl_u8x16, .vshl_u16x8, .vshl_u32x4, .vshl_u64x2,
        .vshr_u8x16, .vshr_u16x8, .vshr_u32x4, .vshr_u64x2,
        .vshr_i8x16, .vshr_i16x8, .vshr_i32x4, .vshr_i64x2,
    };
    for (immediate_ops) |op| {
        for ([_]u8{ 8, 16, 32, 64 }) |width| {
            for ([_]u8{ 1, 3, width / 2, width - 1 }) |by| {
                const turn: ssa.VectorOp.Turn = .{ .width = width, .by = by };
                var b = try fixture.builder("turn", &.{ .ptr, .ptr });
                defer b.deinit();
                const src = try b.param(0);
                const dst = try b.param(1);
                try b.turnedAt(op, src, turn, dst);
                try b.ret(try b.load64(dst, 0));
                try cases.append(a, .{
                    .fn_id = try mod.addFunction(a, try b.finish()),
                    .aux = turn.encode(op),
                    .binary = false,
                });
            }
        }
    }
    for (lane_ops) |op| {
        var b = try fixture.builder("lane", &.{ .ptr, .ptr, .ptr });
        defer b.deinit();
        const x_ptr = try b.param(0);
        const y_ptr = try b.param(1);
        const dst = try b.param(2);
        _ = try b.vector(op, x_ptr, y_ptr, dst);
        try b.ret(try b.load64(dst, 0));
        try cases.append(a, .{
            .fn_id = try mod.addFunction(a, try b.finish()),
            .aux = op.encode(),
            .binary = true,
        });
    }
}

test "native x86_64 SSE2 vector shifts and rotates match ssa.meaning across widths, edges and aliasing" {
    const host = @import("builtin");
    if (host.cpu.arch != .x86_64) return error.SkipZigTest;
    const a = testing.allocator;
    const x86 = @import("../x86_64.zig");
    const mode: x86.CodegenMode = if (host.os.tag == .windows) .native_windows else .native;
    const samples = [_][2]u64{
        .{ 0x80ff_7f00_01fe_8081, 0x7fff_ffff_8000_0000 },
        .{ 0xffff_ffff_ffff_ffff, 0x0000_0000_0000_0000 },
        .{ 0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210 },
    };
    const counts = [_][2]u64{
        .{ 0x0001_0708_0f10_1f20, 0x3f40_7f80_ff03_0506 },
        .{ 0x0000_0000_0000_0000, 0xffff_ffff_ffff_ffff },
        .{ 0x0102_0304_0506_0708, 0x090a_0b0c_0d0e_0f10 },
    };

    var mod: Module = .{};
    defer mod.deinit(a);
    var cases: std.ArrayListUnmanaged(ShiftCase) = .empty;
    defer cases.deinit(a);
    try addShiftCases(a, &mod, &cases);

    var image = try x86.compileModule(a, &mod, mode);
    defer image.deinit(a);
    var arena = try jit.JitArena.load(a, &image);
    defer arena.deinit();

    for (cases.items) |case| {
        for (samples) |x_val| {
            if (!case.binary) {
                const want = ssa.meaning.packet(case.aux, x_val, x_val).?;
                var out: [2]u64 align(16) = @splat(0);
                var in = x_val;
                try testing.expectEqual(want[0], try arena.call2(case.fn_id, @intFromPtr(&in), @intFromPtr(&out)));
                try testing.expectEqual(want, out);
                // Direct in-place aliasing at the encoder level: dst == src.
                try testing.expectEqual(want[0], try arena.call2(case.fn_id, @intFromPtr(&in), @intFromPtr(&in)));
                try testing.expectEqual(want, in);
            } else {
                const f = try arena.getFn(*const fn (usize, usize, usize) callconv(.c) u64, case.fn_id);
                for (counts) |y_val| {
                    const want = ssa.meaning.packet(case.aux, x_val, y_val).?;
                    var out: [2]u64 align(16) = @splat(0);
                    try testing.expectEqual(want[0], f(@intFromPtr(&x_val), @intFromPtr(&y_val), @intFromPtr(&out)));
                    try testing.expectEqual(want, out);
                    // Direct in-place aliasing at the encoder level: dst == x and dst == y.
                    var x_alias = x_val;
                    try testing.expectEqual(
                        want[0],
                        f(@intFromPtr(&x_alias), @intFromPtr(&y_val), @intFromPtr(&x_alias)),
                    );
                    try testing.expectEqual(want, x_alias);
                    var y_alias = y_val;
                    try testing.expectEqual(
                        want[0],
                        f(@intFromPtr(&x_val), @intFromPtr(&y_alias), @intFromPtr(&y_alias)),
                    );
                    try testing.expectEqual(want, y_alias);
                }
            }
        }
    }
}

test "native x86_64 SSE2 narrowing, pack, splat, minmax and tbl match ssa.meaning" {
    const host = @import("builtin");
    if (host.cpu.arch != .x86_64) return error.SkipZigTest;
    const a = testing.allocator;
    const x86 = @import("../x86_64.zig");
    const mode: x86.CodegenMode = if (host.os.tag == .windows) .native_windows else .native;

    const samples = [_][2]u64{
        .{ 0x80ff_7f00_01fe_8081, 0x7fff_ffff_8000_0000 },
        .{ 0x0f0e_0d0c_0b0a_0908, 0x0706_0504_0302_0100 },
        .{ 0xff10_200f_0001_0e80, 0x1105_0302_1004_00fe },
    };
    const binary_ops = [_]ssa.VectorOp{
        .veven_u8x16,  .veven_u16x8,  .veven_u32x4,
        .vodd_u8x16,   .vodd_u16x8,   .vodd_u32x4,
        .vpairs_u8x16, .vpairs_u16x8, .vpairs_u32x4,
        .tbl,
    };
    var mod: Module = .{};
    defer mod.deinit(a);

    var bin_ids: [binary_ops.len]ssa.FnId = undefined;
    for (binary_ops, 0..) |op, i| {
        var b = try fixture.builder("vbin", &.{ .ptr, .ptr, .ptr });
        defer b.deinit();
        const x_ptr = try b.param(0);
        const y_ptr = try b.param(1);
        const dst = try b.param(2);
        _ = try b.vector(op, x_ptr, y_ptr, dst);
        try b.ret(try b.load64(dst, 0));
        bin_ids[i] = try mod.addFunction(a, try b.finish());
    }
    var splat_id: ssa.FnId = undefined;
    {
        var b = try fixture.builder("vsplat", &.{ .u64, .ptr });
        defer b.deinit();
        const byte = try b.param(0);
        const dst = try b.param(1);
        _ = try b.vector(.splat, byte, ssa.NONE, dst);
        try b.ret(try b.load64(dst, 0));
        splat_id = try mod.addFunction(a, try b.finish());
    }
    var max_id: ssa.FnId = undefined;
    var min_id: ssa.FnId = undefined;
    inline for (.{ ssa.VectorOp.max, ssa.VectorOp.min }, .{ &max_id, &min_id }) |op, out_id| {
        var b = try fixture.builder("vreduce", &.{.ptr});
        defer b.deinit();
        try b.ret(try b.vector(op, try b.param(0), ssa.NONE, ssa.NONE));
        out_id.* = try mod.addFunction(a, try b.finish());
    }
    var shrn_ids: [8]ssa.FnId = undefined;
    for (1..9) |by| {
        var b = try fixture.builder("vshrn", &.{.ptr});
        defer b.deinit();
        try b.ret(try b.vector(.shrn, try b.param(0), try b.constU64(by), ssa.NONE));
        shrn_ids[by - 1] = try mod.addFunction(a, try b.finish());
    }
    // Promoted XMM loop: two vector accumulators swap and add across iterations without spilling.
    var loop_id: ssa.FnId = undefined;
    {
        var b = try ssa.SsaBuilder.init(a, "vloop", &.{ .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const rounds = try b.param(1);
        try b.writeVar(0, entry, try b.load128(.u8x16, p, 0));
        try b.writeVar(1, entry, try b.load128(.u8x16, p, 16));
        try b.writeVar(2, entry, rounds);
        try b.jump(head);
        b.switchToBlock(head);
        const x = try b.readVar(0, head);
        const y = try b.readVar(1, head);
        try b.writeVar(0, head, y);
        try b.writeVar(1, head, try b.v128(.vadd_u8x16, x, y));
        const left = try b.sub(try b.readVar(2, head), try b.constU64(1));
        try b.writeVar(2, head, left);
        try b.branch(left, head, exit);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        try b.store128(p, try b.readVar(0, exit), 0);
        try b.store128(p, try b.readVar(1, exit), 16);
        try b.ret(ssa.NONE);
        loop_id = try mod.addFunction(a, try b.finish());
    }

    var image = try x86.compileModule(a, &mod, mode);
    defer image.deinit(a);
    var arena = try jit.JitArena.load(a, &image);
    defer arena.deinit();

    for (binary_ops, bin_ids) |op, id| {
        const f = try arena.getFn(*const fn (usize, usize, usize) callconv(.c) u64, id);
        for (samples) |x_val| {
            for (samples) |y_val| {
                const want = ssa.meaning.packet(op.encode(), x_val, y_val).?;
                var out: [2]u64 align(16) = @splat(0);
                try testing.expectEqual(want[0], f(@intFromPtr(&x_val), @intFromPtr(&y_val), @intFromPtr(&out)));
                try testing.expectEqual(want, out);
                var x_alias = x_val;
                try testing.expectEqual(want[0], f(@intFromPtr(&x_alias), @intFromPtr(&y_val), @intFromPtr(&x_alias)));
                try testing.expectEqual(want, x_alias);
                var y_alias = y_val;
                try testing.expectEqual(want[0], f(@intFromPtr(&x_val), @intFromPtr(&y_alias), @intFromPtr(&y_alias)));
                try testing.expectEqual(want, y_alias);
            }
        }
    }
    for ([_]u64{ 0, 1, 0x7f, 0x80, 0xff, 0x1234_5678 }) |byte| {
        const want = ssa.meaning.packet(ssa.VectorOp.splat.encode(), .{ byte, 0 }, .{ 0, 0 }).?;
        var out: [2]u64 align(16) = @splat(0);
        try testing.expectEqual(want[0], try arena.call2(splat_id, byte, @intFromPtr(&out)));
        try testing.expectEqual(want, out);
    }
    for (samples) |x_val| {
        try testing.expectEqual(
            ssa.meaning.packet(ssa.VectorOp.max.encode(), x_val, x_val).?[0],
            try arena.call1(max_id, @intFromPtr(&x_val)),
        );
        try testing.expectEqual(
            ssa.meaning.packet(ssa.VectorOp.min.encode(), x_val, x_val).?[0],
            try arena.call1(min_id, @intFromPtr(&x_val)),
        );
        for (1..9) |by| {
            try testing.expectEqual(
                ssa.meaning.packet(ssa.VectorOp.shrn.encode(), x_val, .{ by, 0 }).?[0],
                try arena.call1(shrn_ids[by - 1], @intFromPtr(&x_val)),
            );
        }
    }
    // Check promoted XMM loop matches scalar reference and allocates no stack frame on SysV.
    var buf: [32]u8 align(16) = undefined;
    for (0..32) |i| buf[i] = @intCast((i * 7 + 3) & 0xff);
    var ref = buf;
    for (0..20) |_| {
        var next: [16]u8 = undefined;
        for (0..16) |j| next[j] = ref[j] +% ref[16 + j];
        @memcpy(ref[0..16], ref[16..32]);
        @memcpy(ref[16..32], &next);
    }
    const loop_fn = try arena.getFn(*const fn (usize, u64) callconv(.c) void, loop_id);
    loop_fn(@intFromPtr(&buf), 20);
    try testing.expectEqualSlices(u8, &ref, &buf);
    if (mode == .native) try testing.expectEqual(@as(u32, 0), image.fn_frame_sizes.items[loop_id]);
}

test "native x86_64 promoted XMM pressure (xmm4..xmm15), aliasing and across-call survival" {
    const host = @import("builtin");
    if (host.cpu.arch != .x86_64) return error.SkipZigTest;
    const a = testing.allocator;
    const x86 = @import("../x86_64.zig");
    const mode: x86.CodegenMode = if (host.os.tag == .windows) .native_windows else .native;

    var mod: Module = .{};
    defer mod.deinit(a);

    // Helper callee that clobbers volatile XMM registers by doing vector arithmetic on its buffer.
    var clobber_id: ssa.FnId = undefined;
    {
        var b = try ssa.SsaBuilder.init(a, "clobber", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p = try b.param(0);
        const s0 = try b.stackAlloc(16, 16);
        const s1 = try b.stackAlloc(16, 16);
        _ = try b.vector(.vsplat64, try b.constU64(0xdead_beef_cafe_babe), ssa.NONE, s0);
        _ = try b.vector(.vload128, p, ssa.NONE, s1);
        _ = try b.vector(.vxor128, s0, s1, s1);
        try b.ret(try b.vector(.vsum_u64x2, s1, ssa.NONE, ssa.NONE));
        clobber_id = try mod.addFunction(a, try b.finish());
    }

    // 1. High register pressure: 12 live vector accumulators in a loop (forces xmm8..xmm15 with REX.R + REX.B),
    // exercising subtraction, comparison, unpack, self-xor, and immediate rotates in promoted registers.
    var pressure_id: ssa.FnId = undefined;
    {
        var b = try ssa.SsaBuilder.init(a, "pressure", &.{ .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        for (0..12) |k| {
            try b.writeVar(@intCast(k), entry, try b.load128(.u32x4, p, @intCast(k * 16)));
        }
        try b.writeVar(12, entry, n);
        try b.jump(head);
        b.switchToBlock(head);
        var vals: [12]u32 = undefined;
        for (0..12) |k| vals[k] = try b.readVar(@intCast(k), head);
        // Cross-register ops hitting xmm8..xmm15 as both dst and src.
        for (0..12) |k| {
            const other = vals[(k + 7) % 12];
            const next = switch (k % 5) {
                0 => try b.v128(.vsub_u32x4, vals[k], other),
                1 => try b.v128(.vgt_i32x4, vals[k], other),
                2 => try b.v128(.vlow_u32x4, vals[k], other),
                3 => try b.v128(.vhigh_u32x4, vals[k], other),
                else => try b.turned(.vroli, vals[k], .{ .width = 32, .by = 5 }),
            };
            try b.writeVar(@intCast(k), head, try b.v128(.vxor128, next, vals[(k + 1) % 12]));
        }
        const left = try b.sub(try b.readVar(12, head), try b.constU64(1));
        try b.writeVar(12, head, left);
        try b.branch(left, head, exit);
        try b.sealBlock(head);
        b.switchToBlock(exit);
        // Self-XOR on a promoted slot produces zero while reading its operand.
        const zeroed = try b.v128(.vxor128, try b.readVar(11, exit), try b.readVar(11, exit));
        for (0..11) |k| try b.store128(p, try b.readVar(@intCast(k), exit), @intCast(k * 16));
        try b.store128(p, zeroed, 11 * 16);
        try b.ret(ssa.NONE);
        pressure_id = try mod.addFunction(a, try b.finish());
    }

    // 2. Promoted vectors live across both direct and indirect calls.
    var calls_id: ssa.FnId = undefined;
    {
        var b = try ssa.SsaBuilder.init(a, "across_calls", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p = try b.param(0);
        const tag = try b.param(1);
        const v0 = try b.load128(.u32x4, p, 0);
        const v1 = try b.load128(.u32x4, p, 16);
        const sum0 = try b.v128(.vadd_u32x4, v0, v1);
        const c0 = try b.call(clobber_id, .u64, &.{p});
        const fn_ptr = try b.fnPtr(clobber_id);
        const c1 = try b.callIndirect(fn_ptr, .u64, &.{p});
        const sum1 = try b.v128(.vxor128, sum0, v0);
        try b.store128(p, sum1, 32);
        try b.ret(try b.add(try b.add(c0, c1), tag));
        calls_id = try mod.addFunction(a, try b.finish());
    }

    var image = try x86.compileModule(a, &mod, mode);
    defer image.deinit(a);
    var arena = try jit.JitArena.load(a, &image);
    defer arena.deinit();

    // Verify pressure kernel against ssa.meaning.packet reference.
    var state: [12][2]u64 align(16) = undefined;
    for (0..12) |k| state[k] = .{ 0x1000_0001 * (k + 1), 0xf000_0003 ^ (k * 0x0101_0101_0101_0101) };
    var ref = state;
    for (0..8) |_| {
        const prev = ref;
        for (0..12) |k| {
            const other = prev[(k + 7) % 12];
            const aux: u32 = switch (k % 5) {
                0 => ssa.VectorOp.vsub_u32x4.encode(),
                1 => ssa.VectorOp.vgt_i32x4.encode(),
                2 => ssa.VectorOp.vlow_u32x4.encode(),
                3 => ssa.VectorOp.vhigh_u32x4.encode(),
                else => (ssa.VectorOp.Turn{ .width = 32, .by = 5 }).encode(.vroli),
            };
            const next = ssa.meaning.packet(aux, prev[k], other).?;
            ref[k] = ssa.meaning.packet(ssa.VectorOp.vxor128.encode(), next, prev[(k + 1) % 12]).?;
        }
    }
    ref[11] = .{ 0, 0 };
    const pressure_fn = try arena.getFn(*const fn (usize, u64) callconv(.c) void, pressure_id);
    pressure_fn(@intFromPtr(&state), 8);
    try testing.expectEqualSlices([2]u64, &ref, &state);

    // Verify across-call preservation.
    var cbuf: [3][2]u64 align(16) = .{
        .{ 0x1111_2222_3333_4444, 0x5555_6666_7777_8888 },
        .{ 0x0102_0304_0506_0708, 0x090a_0b0c_0d0e_0f10 },
        .{ 0, 0 },
    };
    const want_sum0 = ssa.meaning.packet(ssa.VectorOp.vadd_u32x4.encode(), cbuf[0], cbuf[1]).?;
    const want_out = ssa.meaning.packet(ssa.VectorOp.vxor128.encode(), want_sum0, cbuf[0]).?;
    _ = try arena.call2(calls_id, @intFromPtr(&cbuf), 7);
    try testing.expectEqual(want_out, cbuf[2]);
}

test "native x86_64 CPU feature paths (POPCNT, TZCNT, LZCNT, SSSE3, SSE4.1, AVX, AVX2) match baseline" {
    const host = @import("builtin");
    if (host.cpu.arch != .x86_64) return error.SkipZigTest;
    const a = testing.allocator;
    const x86 = @import("../x86_64.zig");
    const mode: x86.CodegenMode = if (host.os.tag == .windows) .native_windows else .native;
    const native_cpu = x86.CpuFeatures.native();

    var mod: Module = .{};
    defer mod.deinit(a);
    const ops = [_]ssa.VectorOp{
        .tbl,
        .vmul_u32x4,
        .vmla_u32x4,
        .vadd_u32x4,
        .vsub_u32x4,
        .vxor128,
        .vgt_i32x4,
        .vlow_u32x4,
        .vshl_u32x4,
        .vshr_u32x4,
        .vshr_i32x4,
        .vshl_u64x2,
        .vshr_u64x2,
    };
    var op_ids: [ops.len]ssa.FnId = undefined;
    for (ops, 0..) |op, i| {
        var b = try fixture.builder("feat_vec", &.{ .ptr, .ptr, .ptr });
        defer b.deinit();
        const x_ptr = try b.param(0);
        const y_ptr = try b.param(1);
        const dst = try b.param(2);
        const sx = try b.stackAlloc(16, 16);
        const sy = try b.stackAlloc(16, 16);
        const sd = try b.stackAlloc(16, 16);
        _ = try b.vector(.vload128, x_ptr, ssa.NONE, sx);
        _ = try b.vector(.vload128, y_ptr, ssa.NONE, sy);
        if (op.updates()) _ = try b.vector(.vload128, dst, ssa.NONE, sd);
        _ = try b.vector(op, sx, sy, sd);
        _ = try b.vector(.vstore128, sd, dst, ssa.NONE);
        try b.ret(try b.load64(dst, 0));
        op_ids[i] = try mod.addFunction(a, try b.finish());
    }
    // Immediate rotate & shift via 3-operand VEX on promoted XMM homes (in-place dst == src, plus same-home self-XOR).
    var rot_id: ssa.FnId = undefined;
    var self_xor_id: ssa.FnId = undefined;
    {
        var b = try fixture.builder("feat_rot", &.{ .ptr, .ptr });
        defer b.deinit();
        const src = try b.param(0);
        const dst = try b.param(1);
        const s0 = try b.stackAlloc(16, 16);
        const s1 = try b.stackAlloc(16, 16);
        _ = try b.vector(.vload128, src, ssa.NONE, s0);
        try b.turnedAt(.vroli, s0, .{ .width = 32, .by = 7 }, s0);
        try b.turnedAt(.vshri, s0, .{ .width = 32, .by = 13 }, s1);
        _ = try b.vector(.vstore128, s1, dst, ssa.NONE);
        try b.ret(try b.load64(dst, 0));
        rot_id = try mod.addFunction(a, try b.finish());
    }
    {
        var b = try fixture.builder("feat_self_xor", &.{ .ptr, .ptr });
        defer b.deinit();
        const src = try b.param(0);
        const dst = try b.param(1);
        const s0 = try b.stackAlloc(16, 16);
        _ = try b.vector(.vload128, src, ssa.NONE, s0);
        _ = try b.vector(.vxor128, s0, s0, s0);
        _ = try b.vector(.vstore128, s0, dst, ssa.NONE);
        try b.ret(try b.load64(dst, 0));
        self_xor_id = try mod.addFunction(a, try b.finish());
    }
    // Scalar SWAR popcount64/32, ctz64/32, clz64/32 lowered to POPCNT / TZCNT / LZCNT when supported.
    var popcnt_id: ssa.FnId = undefined;
    var popcnt32_id: ssa.FnId = undefined;
    var tzcnt_id: ssa.FnId = undefined;
    var lzcnt_id: ssa.FnId = undefined;
    var tzcnt32_id: ssa.FnId = undefined;
    var lzcnt32_id: ssa.FnId = undefined;
    inline for (.{
        .{ 0, true, &popcnt_id },
        .{ 0, false, &popcnt32_id },
        .{ 1, true, &tzcnt_id },
        .{ 2, true, &lzcnt_id },
        .{ 1, false, &tzcnt32_id },
        .{ 2, false, &lzcnt32_id },
    }) |cfg_row| {
        const kind = cfg_row[0];
        const wide = cfg_row[1];
        const out_id = cfg_row[2];
        const ones: u64 = if (wide) math.maxInt(u64) else math.maxInt(u32);
        const width: u64 = if (wide) 64 else 32;
        var b = try fixture.builder("feat_cnt", &.{.u64});
        defer b.deinit();
        const mask = try b.constU64(ones);
        var v = try b.param(0);
        if (!wide) v = try b.bitAnd(v, mask);
        if (kind == 1) {
            var dec = try b.sub(v, try b.constU64(1));
            if (!wide) dec = try b.bitAnd(dec, mask);
            v = try b.bitAnd(try b.bitXor(v, mask), dec);
        } else if (kind == 2) {
            var by: u64 = 1;
            while (by < width) : (by *= 2) v = try b.bitOr(v, try b.lsr(v, try b.constU64(by)));
            v = try b.bitXor(v, mask);
        }
        const pairs = try b.constU64(0x3333_3333_3333_3333 & ones);
        v = try b.sub(v, try b.bitAnd(try b.lsr(v, try b.constU64(1)), try b.constU64(0x5555_5555_5555_5555 & ones)));
        if (!wide) v = try b.bitAnd(v, mask);
        v = try b.add(try b.bitAnd(v, pairs), try b.bitAnd(try b.lsr(v, try b.constU64(2)), pairs));
        if (!wide) v = try b.bitAnd(v, mask);
        v = try b.add(v, try b.lsr(v, try b.constU64(4)));
        if (!wide) v = try b.bitAnd(v, mask);
        v = try b.bitAnd(v, try b.constU64(0x0f0f_0f0f_0f0f_0f0f & ones));
        v = try b.mul(v, try b.constU64(0x0101_0101_0101_0101 & ones));
        if (!wide) v = try b.bitAnd(v, mask);
        try b.ret(try b.lsr(v, try b.constU64(width - 8)));
        out_id.* = try mod.addFunction(a, try b.finish());
    }

    // Compile and verify under baseline, SSSE3+SSE4.1-only, AVX-only (no SSE4.1/AVX2), and native.
    const configs = [_]x86.CpuFeatures{
        .{},
        .{ .ssse3 = native_cpu.ssse3, .sse4_1 = native_cpu.sse4_1 },
        .{ .avx = native_cpu.avx },
        native_cpu,
    };
    const samples = [_][2]u64{
        .{ 0x80ff_7f00_01fe_8081, 0x7fff_ffff_8000_0000 },
        .{ 0x0f0e_0d0c_0b0a_0908, 0x0706_0504_0302_0100 },
        .{ 0x0000_001f_0000_0020, 0x0000_003f_0000_0040 },
        .{ 0x0000_0000_0000_00ff, 0x0000_0000_0000_0040 },
    };
    for (configs) |cpu| {
        var image = try x86.compileModuleFor(a, &mod, mode, cpu);
        defer image.deinit(a);
        const countDirect = struct {
            fn f(bytes: []const u8, op: u8, wide: bool) usize {
                const dec = @import("../x86_64/regalloc_decode.zig").Decoder{ .code = bytes };
                var found: usize = 0;
                var pos: u32 = 0;
                while (pos < bytes.len) {
                    const s = dec.decode(pos).?;
                    if (bytes[pos] == 0xf3) {
                        var at: usize = pos + 1;
                        var is_wide = false;
                        if (at < s.next and bytes[at] & 0xf0 == 0x40) {
                            is_wide = bytes[at] & 8 != 0;
                            at += 1;
                        }
                        if (is_wide == wide and at + 1 < s.next and bytes[at] == 0x0f and bytes[at + 1] == op) {
                            found += 1;
                        }
                    }
                    pos = s.next;
                }
                return found;
            }
        }.f;
        if (cpu.popcnt) {
            try testing.expectEqual(@as(usize, 1), countDirect(image.functionBytes(popcnt_id), 0xb8, true));
            try testing.expectEqual(@as(usize, 1), countDirect(image.functionBytes(popcnt32_id), 0xb8, false));
        }
        if (cpu.bmi1) {
            try testing.expectEqual(@as(usize, 1), countDirect(image.functionBytes(tzcnt_id), 0xbc, true));
            try testing.expectEqual(@as(usize, 1), countDirect(image.functionBytes(tzcnt32_id), 0xbc, false));
        }
        if (cpu.lzcnt) {
            try testing.expectEqual(@as(usize, 1), countDirect(image.functionBytes(lzcnt_id), 0xbd, true));
            try testing.expectEqual(@as(usize, 1), countDirect(image.functionBytes(lzcnt32_id), 0xbd, false));
        }
        if (cpu.ssse3 and !cpu.avx) {
            try testing.expectEqual(@as(usize, 1), mem.count(u8, image.functionBytes(op_ids[0]), "\x66\x0f\x38\x00"));
        }

        var arena = try jit.JitArena.load(a, &image);
        defer arena.deinit();

        for (ops, op_ids) |op, id| {
            const f = try arena.getFn(*const fn (usize, usize, usize) callconv(.c) u64, id);
            for (samples) |x_val| {
                for (samples) |y_val| {
                    var out: [2]u64 align(16) = .{ 0x1234_5678_9abc_def0, 0x0fed_cba9_8765_4321 };
                    const want = if (op == .vmla_u32x4) blk: {
                        const prod = ssa.meaning.packet(ssa.VectorOp.vmul_u32x4.encode(), x_val, y_val).?;
                        break :blk ssa.meaning.packet(ssa.VectorOp.vadd_u32x4.encode(), prod, out).?;
                    } else ssa.meaning.packet(op.encode(), x_val, y_val).?;
                    try testing.expectEqual(want[0], f(@intFromPtr(&x_val), @intFromPtr(&y_val), @intFromPtr(&out)));
                    try testing.expectEqual(want, out);
                }
            }
        }
        // Exhaustively verify all 256 possible byte indices for `.tbl`.
        const tbl_fn = try arena.getFn(*const fn (usize, usize, usize) callconv(.c) u64, op_ids[0]);
        const table: [2]u64 align(16) = .{ 0x7766_5544_3322_1100, 0xffee_ddcc_bbaa_9988 };
        for (0..16) |chunk| {
            var idx_bytes: [16]u8 align(16) = undefined;
            for (0..16) |lane| idx_bytes[lane] = @intCast(chunk * 16 + lane);
            const idx: [2]u64 = @bitCast(idx_bytes);
            const want = ssa.meaning.packet(ssa.VectorOp.tbl.encode(), table, idx).?;
            var out: [2]u64 align(16) = @splat(0xaa);
            try testing.expectEqual(want[0], tbl_fn(@intFromPtr(&table), @intFromPtr(&idx), @intFromPtr(&out)));
            try testing.expectEqual(want, out);
        }
        for (samples) |x_val| {
            const r1 = ssa.meaning.packet((ssa.VectorOp.Turn{ .width = 32, .by = 7 }).encode(.vroli), x_val, x_val).?;
            const want = ssa.meaning.packet((ssa.VectorOp.Turn{ .width = 32, .by = 13 }).encode(.vshri), r1, r1).?;
            var out: [2]u64 align(16) = @splat(0);
            try testing.expectEqual(want[0], try arena.call2(rot_id, @intFromPtr(&x_val), @intFromPtr(&out)));
            try testing.expectEqual(want, out);
            var zout: [2]u64 align(16) = @splat(1);
            try testing.expectEqual(@as(u64, 0), try arena.call2(self_xor_id, @intFromPtr(&x_val), @intFromPtr(&zout)));
            try testing.expectEqual([2]u64{ 0, 0 }, zout);
        }
        for ([_]u64{
            0,       1,                     2,                     0x8000_0000,
            1 << 63, 0xdead_beef_0000_0000, 0x1234_5678_9abc_def0, math.maxInt(u64),
        }) |v| {
            const low32: u32 = @truncate(v);
            try testing.expectEqual(@as(u64, @popCount(v)), try arena.call1(popcnt_id, v));
            try testing.expectEqual(@as(u64, @ctz(v)), try arena.call1(tzcnt_id, v));
            try testing.expectEqual(@as(u64, @clz(v)), try arena.call1(lzcnt_id, v));
            try testing.expectEqual(@as(u64, @popCount(low32)), try arena.call1(popcnt32_id, v));
            try testing.expectEqual(@as(u64, @ctz(low32)), try arena.call1(tzcnt32_id, v));
            try testing.expectEqual(@as(u64, @clz(low32)), try arena.call1(lzcnt32_id, v));
        }
    }
}
