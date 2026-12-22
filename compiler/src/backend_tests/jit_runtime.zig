const fixture = @import("fixture.zig");
const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const jit = @import("../codegen/jit.zig");
const macho = @import("../codegen/macho.zig");
const SsaBuilder = ssa.SsaBuilder;
const Module = ssa.Module;

test "4. Live Signed Mach-O executable: codesign --verify --strict + memchr + SVC #0x80 write + exit 42" {
    try fixture.requireAppleSilicon();
    const allocator = testing.allocator;

    var mod: Module = .{};
    defer mod.deinit(allocator);

    const hay = "hello_blaze_ripgrep\n";
    const ok_msg = "BLAZE_OK\n";
    const hay_off = try mod.addRodata(allocator, hay);
    const ok_off = try mod.addRodata(allocator, ok_msg);

    // Fn 0 (`main`): runs memchr(hay, 'r', hay.len); if == 12 writes "BLAZE_OK\n" via SVC #0x80 (SYS_write = 4) and exits 42 via SVC #0x80 (SYS_exit = 1).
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

fn verifySignedChild(compiled: *aarch64.CompiledModule, entry: ssa.FnId, comptime name: []const u8, stdout: []const u8, code: u8) !void {
    const allocator = testing.allocator;
    const io = testing.io;
    const out_path = "/tmp/" ++ name;
    try macho.writeExecutableFile(allocator, io, out_path, compiled, entry, name);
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

test "MAP_JIT unsigned high product, carry and borrow on runtime operands" {
    var mod: Module = .{};
    defer mod.deinit(testing.allocator);
    inline for (.{ SsaBuilder.umulh, SsaBuilder.addsC, SsaBuilder.subsB }, .{ "high", "carry", "borrow" }) |emit, name| {
        var b = try fixture.builder(name, &.{ .u64, .u64 });
        defer b.deinit();
        const a = try b.param(0);
        const c = try b.param(1);
        try b.ret(try emit(&b, a, c));
        _ = try mod.addFunction(testing.allocator, try b.finish());
    }
    var arena = try fixture.load(&mod);
    defer arena.deinit();
    const max = std.math.maxInt(u64);
    try testing.expectEqual(@as(u64, 1 << 62), try arena.call2(0, 1 << 63, 1 << 63));
    try testing.expectEqual(@as(u64, max - 1), try arena.call2(0, max, max));
    try testing.expectEqual(@as(u64, 1), try arena.call2(1, max, 1));
    try testing.expectEqual(@as(u64, 0), try arena.call2(1, max, 0));
    try testing.expectEqual(@as(u64, 1), try arena.call2(2, 0, 1));
    try testing.expectEqual(@as(u64, 0), try arena.call2(2, 1, 0));
}

test "MAP_JIT Darwin close(-1) returns negative EBADF" {
    try fixture.requireAppleSilicon();
    var mod: Module = .{};
    defer mod.deinit(testing.allocator);
    var b = try fixture.builder("close_invalid", &.{});
    defer b.deinit();
    const fd = try b.constU64(std.math.maxInt(u64));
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

test "MAP_JIT watchdog interrupts a self-loop and resumes normal calls" {
    const allocator = testing.allocator;
    var mod: Module = .{};
    defer mod.deinit(allocator);
    var spin = try fixture.builder("spin", &.{});
    defer spin.deinit();
    try spin.jump(0);
    const inf_fn = try mod.addFunction(allocator, try spin.finish());
    var ok = try fixture.builder("ok", &.{});
    defer ok.deinit();
    try ok.ret(try ok.constU64(42));
    const ok_fn = try mod.addFunction(allocator, try ok.finish());
    var compiled = try aarch64.compileModule(allocator, &mod, .native, .native());
    defer compiled.deinit(allocator);
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();

    try testing.expectEqual(jit.TestOutcome{ .timed_out = 150 }, try arena.callTestWithTimeout(inf_fn, 150));
    try testing.expectEqual(@as(jit.TestOutcome, .passed), try arena.callTestWithTimeout(ok_fn, 1000));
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
    try testing.expectEqual(@as(usize, 2), std.mem.countScalar(u32, compiled.words.items, 0x6e24_8c00));
    try fixture.requireArmJit();
    var arena = try jit.JitArena.load(allocator, &compiled);
    defer arena.deinit();
    const scan = try arena.getFn(*const fn ([*]const u8, u64, usize) callconv(.c) usize, 0);
    const storage = try allocator.alloc(u8, 256 * 1024);
    defer allocator.free(storage);
    @memset(storage, 'a');
    const bytes = storage[1..];
    const key = 0xDEAD_BEEF_0000_0100 | 'z';
    const absent = std.math.maxInt(usize);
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
    const pid = @import("../codegen/executable_memory.zig").fork();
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
        if (n < 0 and std.posix.errno(n) == .INTR) continue;
        if (n <= 0) break;
        len += @intCast(n);
    }
    var status: c_int = 0;
    while (std.c.waitpid(pid, &status, 0) < 0) if (std.posix.errno(-1) != .INTR) return error.WaitFailed;
    const trace = buf[0..len];
    errdefer std.debug.print("{s}", .{trace});
    const sig = status & 127;
    try testing.expect(sig == @backingInt(std.posix.SIG.SEGV) or sig == @backingInt(std.posix.SIG.BUS));
    try testing.expect(std.mem.startsWith(u8, trace, "blaze crash: SIG"));
    try testing.expect(std.mem.find(u8, trace, " at 0x") != null);
    try testing.expect(std.mem.find(u8, trace, "\n  #0 0x") != null);
    try testing.expect(std.mem.find(u8, trace, "trigger_fault +0x") != null);
}

/// Returns the address of the global at `offset` in x0.
fn globalAddressImage(a: std.mem.Allocator, offset: u32) !aarch64.CompiledModule {
    var code: aarch64.CompiledModule = .{};
    errdefer code.deinit(a);
    // Four relocation slots, then RET.
    try code.words.appendSlice(a, &.{ 0, 0, 0, 0, aarch64.enc.RET });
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
    const section = std.mem.find(u8, image, "__bss") orelse return error.MissingBss;
    try testing.expectEqual(32768, std.mem.readInt(u64, image[section + 40 ..][0..8], .little));
    code.global_patches.items[0].target = .{ .global = 0xffff_fff0 };
    try testing.expectError(error.AdrpOutOfRange, macho.emitExecutable(a, &code, 0, "globals"));
}

/// `probe(n)` reads four thread-locals into one word, then adds `n` to the first and one to the last word of the second.
const Probe = struct {
    /// What a thread's first call returns, and one after calls with 3.
    fn expected(calls: u64) u64 {
        return (7 + 3 * calls) + (calls << 8) + ('L' << 16) + (5 << 24);
    }
    fn add(mod: *Module, alignment: u32) !ssa.FnId {
        const a = testing.allocator;
        const large = try a.alloc(u8, 65536);
        defer a.free(large);
        @memset(large, 0);
        const text = try mod.addRodata(a, "L");
        const seven: u64 = 7;
        try mod.placeThreads(a, &.{
            .{ .bytes = std.mem.asBytes(&seven), .alignment = 8 },
            .{ .bytes = large, .alignment = alignment },
            .{ .bytes = &@as([8]u8, @splat(0)), .alignment = 8, .linked = true },
            .{ .bytes = &.{5}, .alignment = 1 },
        });
        try mod.addDataPointer(a, .{ .at = mod.threads.at + mod.threads.offsets[2], .target = .{ .rodata = text } });
        var b = try fixture.builder("probe", &.{.u64});
        defer b.deinit();
        const n = try b.param(0);
        const first = try b.threadAddr(0);
        const second = try b.threadAddr(1);
        const last = try b.add(second, try b.constU64(large.len - 8));
        const value = try b.load64(first, 0);
        const count = try b.load64(last, 0);
        const letter = try b.load8(try b.load64(try b.threadAddr(2), 0), 0);
        const five = try b.load8(try b.threadAddr(3), 0);
        // Misplaced memory shows above everything else.
        var word = try b.mul(try b.bitAnd(second, try b.constU64(alignment - 1)), try b.constU64(1 << 32));
        for ([_]ssa.ValueId{ value, count, letter, five }, 0..) |part, k|
            word = try b.add(word, try b.mul(part, try b.constU64(@as(u64, 1) << @intCast(8 * k))));
        try b.store64(first, try b.add(value, n), 0);
        try b.store64(last, try b.add(count, try b.constU64(1)), 0);
        try b.ret(word);
        return mod.addFunction(a, try b.finish());
    }
    fn expectThreads(arena: *const jit.JitArena, id: ssa.FnId) !void {
        const run = try arena.getFn(*const fn (u64) callconv(.c) u64, id);
        try testing.expectEqual(expected(0), run(3));
        var others: [2][2]u64 = undefined;
        for (&others) |*out| (try std.Thread.spawn(.{}, worker, .{ run, out })).join();
        for (others) |out| try testing.expectEqual([2]u64{ expected(0), expected(1) }, out);
        try testing.expectEqual(expected(1), run(3));
    }
    fn worker(run: *const fn (u64) callconv(.c) u64, out: *[2]u64) void {
        for (out) |*x| x.* = run(3);
    }
};

test "JIT thread locals start from their image in each thread" {
    for ([_]u32{ 8, 16, 4096 }) |alignment| {
        var mod: Module = .{};
        defer mod.deinit(testing.allocator);
        const id = try Probe.add(&mod, alignment);
        var arena = try @import("../rust/code/native_test.zig").publish(testing.allocator, &mod);
        defer arena.deinit();
        try Probe.expectThreads(&arena, id);
    }
}

test "saved images and lazy JITs build the thread locals of their own process" {
    try fixture.requireArmJit();
    const images = @import("../codegen/jit_image.zig");
    var scratch = std.heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    const a = scratch.allocator();
    for ([_]u32{ 8, 4096 }) |alignment| {
        var mod: Module = .{};
        const id = try Probe.add(&mod, alignment);
        defer mod.deinit(testing.allocator);
        const compiled = try fixture.compileNative(a, &mod);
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
        if (alignment == 8) for (0..bytes.len) |end| {
            if (images.decode(a, bytes[0..end])) |_| return error.TruncationAccepted else |err| switch (err) {
                error.EndOfStream, error.Corrupt => {},
                else => return err,
            }
        };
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
        // The first run saves the function on its own, the second reads it.
        var dir = testing.tmpDir(.{});
        defer dir.cleanup();
        for (0..2) |saved| {
            var own: Module = .{};
            defer own.deinit(testing.allocator);
            const entry = try Probe.add(&own, alignment);
            var engine: @import("../tier0/demand.zig").LazyJitEngine = undefined;
            try engine.initCached(testing.allocator, &own, entry, .{ .dir = dir.dir, .io = testing.io });
            defer engine.deinit();
            try Probe.expectThreads(&engine.arena, entry);
            try testing.expectEqual(saved, engine.cache_hits);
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
        const thread = try mod.addGlobal(a, &@as([16]u8, @splat(0)), 8);
        const probe = try Probe.add(&mod, alignment);
        var b = try fixture.builder("main", &.{});
        defer b.deinit();
        const three = try b.constU64(3);
        const zero = try b.constU64(0);
        const first = try b.call(probe, .u64, &.{three});
        const handle = try b.globalAddr(thread);
        const create = try b.externAddr(try mod.internExternSym(a, "pthread_create"));
        _ = try b.callIndirect(create, .u32, &.{ handle, zero, try b.fnPtr(probe), three });
        const join = try b.externAddr(try mod.internExternSym(a, "pthread_join"));
        _ = try b.callIndirect(join, .u32, &.{ try b.load64(handle, 0), try b.globalAddr(thread + 8) });
        const other = try b.load64(try b.globalAddr(thread + 8), 0);
        const again = try b.call(probe, .u64, &.{three});
        var code = try b.constU64(42);
        for ([_]ssa.ValueId{ first, other, again }, [_]u64{ 0, 0, 1 }, 1..) |got, calls, wrong|
            code = try b.select(.u64, try b.cmp(.cmp_eq, got, try b.constU64(Probe.expected(calls))), code, try b.constU64(wrong));
        _ = try b.syscall(1, &.{code});
        try b.ret(code);
        const main = try mod.addFunction(a, try b.finish());
        var compiled = try fixture.compileNative(a, &mod);
        defer compiled.deinit(a);
        try verifySignedChild(&compiled, main, "blaze_macho_threads", "", 42);
    }
}
