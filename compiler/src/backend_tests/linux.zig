//! Linux executables. Every image is read back on every system; the ones for this machine also run on Linux.
const std = @import("std");
const builtin = @import("builtin");
const testing = std.testing;
const elf = std.elf;
const ssa = @import("../ir/ssa/mod.zig");
const elf64 = @import("../codegen/elf64.zig");
const x86_64 = @import("../codegen/x86_64.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const fixture = @import("fixture.zig");
const Probe = @import("thread_probe.zig");
const Module = ssa.Module;
const A = std.mem.Allocator;

const here: ?elf64.Machine = if (builtin.os.tag != .linux) null else switch (builtin.cpu.arch) {
    .x86_64 => .x86_64,
    .aarch64 => .aarch64,
    else => null,
};

fn link(a: A, machine: elf64.Machine, m: *const Module, main: ssa.FnId) ![]u8 {
    switch (machine) {
        .x86_64 => return elf64.emitExecutable(a, .{ .x86_64 = &try x86_64.compileModule(a, m, .native) }, main),
        .aarch64 => return elf64.emitExecutable(a, .{ .aarch64 = &try aarch64.compileModule(a, m, .linux, .{}) }, main),
    }
}

const Reader = struct {
    bytes: []const u8,
    header: elf.Header,

    fn init(bytes: []const u8) !Reader {
        var r = std.Io.Reader.fixed(bytes);
        return .{ .bytes = bytes, .header = try elf.Header.read(&r) };
    }
    fn section(r: Reader, wanted: []const u8) !?elf.Elf64.Shdr {
        var it = r.header.iterateSectionHeadersBuffer(r.bytes);
        it.index = r.header.shstrndx;
        const names = (try it.next()).?;
        it.index = 1;
        while (try it.next()) |s| {
            if (std.mem.eql(u8, wanted, std.mem.sliceTo(r.bytes[names.sh_offset + s.sh_name ..], 0))) return .{
                .name = s.sh_name,
                .type = @fromBackingInt(s.sh_type),
                .flags = @bitCast(s.sh_flags),
                .addr = s.sh_addr,
                .offset = s.sh_offset,
                .size = s.sh_size,
                .link = s.sh_link,
                .info = s.sh_info,
                .addralign = s.sh_addralign,
                .entsize = s.sh_entsize,
            };
        }
        return null;
    }
    fn data(r: Reader, address: u64) ![]const u8 {
        var it = r.header.iterateProgramHeadersBuffer(r.bytes);
        while (try it.next()) |p| {
            if (p.type == .LOAD and address >= p.vaddr and address < p.vaddr + p.filesz) return r.bytes[p.offset + (address - p.vaddr) .. p.offset + p.filesz];
        }
        return error.NotInFile;
    }
    fn word(r: Reader, address: u64) !u64 {
        return std.mem.readInt(u64, (try r.data(address))[0..8], .little);
    }

    /// What the kernel and the loader rely on, and tools that read sections.
    fn check(r: Reader, machine: elf64.Machine) !void {
        const page: u64 = switch (machine) {
            .x86_64 => 4096,
            .aarch64 => 65536,
        };
        try testing.expectEqual(@as(elf.EM, switch (machine) {
            .x86_64 => .X86_64,
            .aarch64 => .AARCH64,
        }), r.header.machine);
        try testing.expectEqual(elf.ET.EXEC, r.header.type);
        var end: u64 = 0;
        var entered = false;
        var stack = false;
        var it = r.header.iterateProgramHeadersBuffer(r.bytes);
        while (try it.next()) |p| {
            try testing.expect(p.memsz >= p.filesz and p.offset + p.filesz <= r.bytes.len and p.vaddr % p.@"align" == p.offset % p.@"align");
            try testing.expect(!(p.flags.W and p.flags.X));
            if (p.type == elf.PT.GNU_STACK) stack = !p.flags.X;
            if (p.type != .LOAD) continue;
            try testing.expectEqual(page, p.@"align");
            // Two parts with different rights never share a page.
            try testing.expect(p.vaddr / page > end / page or end == 0);
            end = p.vaddr + p.memsz - 1;
            if (r.header.entry >= p.vaddr and r.header.entry <= end) entered = p.flags.X;
        }
        try testing.expect(entered and stack);
        var sections = r.header.iterateSectionHeadersBuffer(r.bytes);
        sections.index = 1;
        while (try sections.next()) |s| {
            try testing.expect(s.sh_size != 0 and s.sh_addr % s.sh_addralign == 0);
            if (s.sh_flags & elf.SHF_ALLOC == 0) continue;
            var parts = r.header.iterateProgramHeadersBuffer(r.bytes);
            var mapped = false;
            while (try parts.next()) |p| {
                if (p.type != .LOAD or s.sh_addr < p.vaddr) continue;
                const inside = s.sh_addr - p.vaddr;
                const size = if (s.sh_type == elf.SHT_NOBITS) p.memsz else p.filesz;
                if (inside + (if (s.sh_flags & elf.SHF_TLS != 0 and s.sh_type == elf.SHT_NOBITS) 0 else s.sh_size) > size) continue;
                mapped = p.flags.W == (s.sh_flags & elf.SHF_WRITE != 0) and p.offset + inside == s.sh_offset;
            }
            try testing.expect(mapped);
        }
    }
};

/// A program that a signal ended runs once more, traced, to name the instruction.
pub fn expectExit(a: A, path: []const u8, arguments: []const []const u8, term: std.process.Child.Term, code: u8) !void {
    if (builtin.os.tag == .linux and term == .signal) try fault(a, path, arguments);
    try testing.expectEqual(std.process.Child.Term{ .exited = code }, term);
}

fn fault(a: A, path: []const u8, arguments: []const []const u8) !void {
    const linux = std.os.linux;
    const argv = try a.allocSentinel(?[*:0]const u8, arguments.len + 1, null);
    argv[0] = try a.dupeSentinel(u8, path, 0);
    for (argv[1..], arguments) |*to, from| to.* = try a.dupeSentinel(u8, from, 0);
    const forked = linux.fork();
    if (forked == 0) {
        // Only system calls: the other threads of this process are gone. The test's own output is not the program's.
        const nothing: i32 = @intCast(linux.open("/dev/null", .{ .ACCMODE = .WRONLY }, 0));
        _ = linux.dup2(nothing, 1);
        _ = linux.dup2(nothing, 2);
        _ = linux.ptrace(linux.PTRACE.TRACEME, 0, 0, 0, 0);
        _ = linux.execve(argv[0].?, argv.ptr, &[_:null]?[*:0]const u8{});
        linux.exit_group(127);
    }
    if (linux.errno(forked) != .SUCCESS) return error.CannotTrace;
    const pid: linux.pid_t = @intCast(forked);
    while (true) {
        var status: i32 = 0;
        switch (linux.errno(linux.waitpid(pid, &status, 0))) {
            .SUCCESS => {},
            .INTR => continue,
            else => return error.CannotTrace,
        }
        if (status & 0xff != 0x7f) return std.debug.print("{s}: status {x} when traced\n", .{ path, status });
        const signal: usize = @intCast((status >> 8) & 0xff);
        // The start of the program stops it too.
        if (signal != @backingInt(linux.SIG.TRAP)) {
            var registers: [64]u64 = @splat(0);
            var vector: std.posix.iovec = .{ .base = @ptrCast(&registers), .len = @sizeOf(@TypeOf(registers)) };
            const general = 1;
            _ = linux.ptrace(linux.PTRACE.GETREGSET, pid, general, @intFromPtr(&vector), 0);
            var info: [16]u64 = @splat(0);
            _ = linux.ptrace(linux.PTRACE.GETSIGINFO, pid, 0, @intFromPtr(&info), 0);
            const pc, const sp = switch (builtin.cpu.arch) {
                .x86_64 => .{ registers[16], registers[19] },
                .aarch64 => .{ registers[32], registers[31] },
                else => return error.CannotTrace,
            };
            std.debug.print("{s}: signal {d} at pc {x}, address {x}, sp {x}\n", .{ path, signal, pc, info[2], sp });
        }
        _ = linux.ptrace(linux.PTRACE.CONT, pid, 0, if (signal == @backingInt(linux.SIG.TRAP)) 0 else signal, 0);
    }
}

const Exit = struct { code: u8, stdout: []const u8 = "", arguments: []const []const u8 = &.{} };

fn expectRun(a: A, m: *Module, main: ssa.FnId, exit: Exit) !void {
    try @import("../ir/opt.zig").validateModule(testing.allocator, m);
    for (std.enums.values(elf64.Machine)) |machine| {
        const bytes = try link(a, machine, m, main);
        try testing.expectEqualSlices(u8, bytes, try link(a, machine, m, main));
        try (try Reader.init(bytes)).check(machine);
        if (here != machine) continue;
        var tmp = testing.tmpDir(.{});
        defer tmp.cleanup();
        try tmp.dir.writeFile(testing.io, .{ .sub_path = "program", .data = bytes, .flags = .{ .permissions = .executable_file } });
        const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(testing.io, ".", a), "program" });
        const got = try std.process.run(a, testing.io, .{ .argv = try std.mem.concat(a, []const u8, &.{ &.{path}, exit.arguments }) });
        try expectExit(a, path, exit.arguments, got.term, exit.code);
        try testing.expectEqualStrings("", got.stderr);
        try testing.expectEqualStrings(exit.stdout, got.stdout);
    }
}

const Program = struct {
    arena: std.heap.ArenaAllocator = .init(testing.allocator),
    m: Module = .{},

    fn deinit(p: *Program) void {
        p.m.deinit(testing.allocator);
        p.arena.deinit();
    }
    fn import(p: *Program, b: *ssa.SsaBuilder, name: []const u8) !ssa.ValueId {
        return b.externAddr(try p.m.internExternSym(testing.allocator, name));
    }
    fn finish(p: *Program, b: *ssa.SsaBuilder, exit: Exit) !void {
        try expectRun(p.arena.allocator(), &p.m, try p.m.addFunction(testing.allocator, try b.finish()), exit);
    }
};

test "Linux images give main its arguments and end with its result" {
    // The second makes the C library call main.
    for ([_]bool{ false, true }) |libc| {
        var p: Program = .{};
        defer p.deinit();
        var b = try fixture.builder("main", &.{ .u64, .ptr, .ptr });
        defer b.deinit();
        const argc = try b.param(0);
        const argv = try b.param(1);
        // Three arguments, the first letter of the last one, the zero behind them, then the environment.
        const letter = try b.load8(try b.load64(argv, 16), 0);
        const zero = try b.load64(argv, 24);
        const next = try b.sub(try b.param(2), try b.add(argv, try b.constU64(32)));
        var sum = try b.add(try b.mul(argc, try b.constU64(10)), try b.sub(letter, try b.constU64('a')));
        sum = try b.add(sum, try b.add(zero, next));
        if (libc) {
            const text = try b.strPtr(try p.m.addRodata(testing.allocator, "Linux\x00"), 6);
            sum = try b.add(sum, try b.callIndirect(try p.import(&b, "strlen"), .u64, &.{text}));
            // Only the C library's own end writes what `puts` keeps.
            _ = try b.callIndirect(try p.import(&b, "puts"), .u32, &.{text});
        }
        try b.ret(sum);
        try p.finish(&b, .{ .code = if (libc) 38 else 33, .stdout = if (libc) "Linux\n" else "", .arguments = &.{ "x", "d" } });
    }
}

test "Linux images hold addresses in data and leave zeros out of the file" {
    const a = testing.allocator;
    var p: Program = .{};
    defer p.deinit();
    var leaf = try fixture.builder("leaf", &.{});
    defer leaf.deinit();
    try leaf.ret(try leaf.constU64(20));
    const callee = try p.m.addFunction(a, try leaf.finish());
    const text = try p.m.addAlignedRodata(a, "literal", 1);
    const at = try p.m.addGlobal(a, &@as([32]u8, @splat(0)), 8);
    try p.m.addDataPointer(a, .{ .at = at, .target = .{ .function = callee } });
    try p.m.addDataPointer(a, .{ .at = at + 8, .target = .{ .rodata = text + 3 } });
    try p.m.addDataPointer(a, .{ .at = at + 16, .target = .{ .global = at + 24 } });
    const zeros = try a.alloc(u8, 200 << 10);
    defer a.free(zeros);
    @memset(zeros, 0);
    const large = try p.m.addGlobal(a, zeros, 4096);
    var b = try fixture.builder("main", &.{});
    defer b.deinit();
    const slots = try b.globalAddr(at);
    var sum = try b.callIndirect(try b.load64(slots, 0), .u64, &.{});
    sum = try b.add(sum, try b.sub(try b.load8(try b.load64(slots, 8), 0), try b.constU64('a'))); // "eral"
    sum = try b.add(sum, try b.sub(try b.load64(slots, 16), slots)); // 24
    const last = try b.globalAddr(large + (200 << 10) - 8);
    sum = try b.add(sum, try b.bitAnd(last, try b.constU64(4095))); // 4088
    sum = try b.add(sum, try b.load64(last, 0));
    try b.store64(last, try b.constU64(3), 0);
    sum = try b.add(sum, try b.load64(last, 0));
    try b.ret(try b.sub(sum, try b.constU64(4088)));
    const main = try p.m.addFunction(a, try b.finish());
    try expectRun(p.arena.allocator(), &p.m, main, .{ .code = 20 + 4 + 24 + 3 });
    for (std.enums.values(elf64.Machine)) |machine| {
        const bytes = try link(p.arena.allocator(), machine, &p.m, main);
        try testing.expect(bytes.len < 16 << 10);
        const r = try Reader.init(bytes);
        const data = (try r.section(".data")).?;
        const bss = (try r.section(".bss")).?;
        try testing.expectEqual(data.addr + data.size, bss.addr);
        try testing.expectEqual(data.addr + large + (200 << 10), bss.addr + bss.size);
        try testing.expectEqualStrings("eral", (try r.data(try r.word(data.addr + at + 8)))[0..4]);
        try testing.expectEqual(data.addr + at + 24, try r.word(data.addr + at + 16));
        try testing.expect((try r.section(".text")).?.addr <= try r.word(data.addr + at));
    }
}

test "Linux images start thread locals from their image in each thread" {
    const a = testing.allocator;
    for ([_]u32{ 8, 64, 4096 }) |alignment| for ([_]bool{ false, true }) |other| {
        var p: Program = .{};
        defer p.deinit();
        const main = try Probe.addMain(&p.m, alignment, other);
        try expectRun(p.arena.allocator(), &p.m, main, .{ .code = 42 });
        for (std.enums.values(elf64.Machine)) |machine| {
            const r = try Reader.init(try link(p.arena.allocator(), machine, &p.m, main));
            var it = r.header.iterateProgramHeadersBuffer(r.bytes);
            const tls = while (try it.next()) |s| {
                if (s.type == .TLS) break s;
            } else return error.NoThreadLocals;
            try testing.expectEqual(alignment, tls.@"align");
            try testing.expectEqual(p.m.threads.size, tls.memsz);
            try testing.expect(tls.vaddr % alignment == 0 and tls.filesz < 64);
            try testing.expectEqualSlices(u8, p.m.globals.items[p.m.threads.at..][0..8], (try r.data(tls.vaddr))[0..8]);
        }
    };
    // Out of reach of the two additions that arm64 has for it.
    var p: Program = .{};
    defer p.deinit();
    const wide = try a.alloc(u8, 1 << 24);
    defer a.free(wide);
    @memset(wide, 0);
    try p.m.placeThreads(a, &.{ .{ .bytes = wide, .alignment = 8 }, .{ .bytes = "\x00", .alignment = 1 } });
    var b = try fixture.builder("main", &.{});
    defer b.deinit();
    try b.ret(try b.load8(try b.threadAddr(1), 0));
    const main = try p.m.addFunction(a, try b.finish());
    try testing.expectError(error.ThreadLocalsTooLarge, link(p.arena.allocator(), .aarch64, &p.m, main));
    _ = try link(p.arena.allocator(), .x86_64, &p.m, main);
}

test "Linux images name the libraries and symbols that the loader binds" {
    const a = testing.allocator;
    for (std.enums.values(elf64.Machine), [_]u32{ 6, 1025 }) |machine, kind| {
        const site: [16]u8 = "\x48\x8b\x05".* ++ @as([13]u8, @splat(0));
        const at: u32 = switch (machine) {
            .x86_64 => 3,
            .aarch64 => 0,
        };
        const input: elf64.LinkInput = .{ .code = &site, .extern_syms = &.{ "sin", "exit", "pthread_self" }, .extern_patches = &.{.{ .offset = at, .target = 1 }} };
        const bytes = try elf64.emitLinkedElf(a, machine, input);
        defer a.free(bytes);
        const r = try Reader.init(bytes);
        try r.check(machine);
        const strings = (try r.section(".dynstr")).?.addr;
        const symbols = (try r.section(".dynsym")).?.addr;
        const got = (try r.section(".got")).?;
        const rela = (try r.section(".rela.dyn")).?;
        const dynamic = (try r.section(".dynamic")).?;
        for ([_][]const u8{ "libc.so.6", "libpthread.so.0", "libm.so.6" }, 0..) |name, i| {
            try testing.expectEqual(elf.DT_NEEDED, try r.word(dynamic.addr + 16 * i));
            try testing.expectEqualStrings(name, std.mem.sliceTo(try r.data(strings + try r.word(dynamic.addr + 16 * i + 8)), 0));
        }
        try testing.expectEqual(elf.DT_HASH, try r.word(dynamic.addr + 48));
        try testing.expectEqual(elf.DT_NULL, try r.word(dynamic.addr + dynamic.size - 16));
        const names = [_][]const u8{ "sin", "exit", "pthread_self", "__libc_start_main" };
        try testing.expectEqual(24 * names.len, rela.size);
        for (names, 0..) |name, i| {
            try testing.expectEqual(got.addr + 8 * i, try r.word(rela.addr + 24 * i));
            try testing.expectEqual((@as(u64, i + 1) << 32) | kind, try r.word(rela.addr + 24 * i + 8));
            const symbol: u32 = @truncate(try r.word(symbols + 24 * (i + 1)));
            try testing.expectEqualStrings(name, std.mem.sliceTo(try r.data(strings + symbol), 0));
        }
        const text = (try r.section(".text")).?.addr;
        const slot = (try r.data(text))[0..16];
        const first = std.mem.readInt(u32, slot[0..4], .little);
        const second = std.mem.readInt(u32, slot[4..8], .little);
        const distance = std.mem.readInt(u32, slot[3..7], .little);
        try testing.expectEqual(got.addr + 8, switch (machine) {
            .x86_64 => text + 7 + distance,
            // adrp x0; ldr x0, [x0, offset]
            .aarch64 => (text & ~@as(u64, 4095)) + (@as(u64, (first >> 5) & 0x7ffff) << 14) + (@as(u64, (first >> 29) & 3) << 12) + 8 * ((second >> 10) & 0xfff),
        });

        var wrong = input;
        wrong.extern_syms = &.{"libz.so!crc32"};
        try testing.expectError(error.UnsupportedLibrary, elf64.emitLinkedElf(a, machine, wrong));
        wrong = input;
        wrong.entry_offset = site.len;
        try testing.expectError(error.InvalidEntryFn, elf64.emitLinkedElf(a, machine, wrong));
        for ([_]elf64.Patch{ .{ .offset = at, .target = 3 }, .{ .offset = 13, .target = 0 }, .{ .offset = at + 1, .target = 0 } }) |patch| {
            wrong = input;
            wrong.extern_patches = &.{patch};
            try testing.expectError(error.InvalidPatch, elf64.emitLinkedElf(a, machine, wrong));
        }
        for ([_]elf64.DataPointer{
            .{ .at = 1, .target = .{ .image = 0 } },
            .{ .at = 0, .target = .{ .image = site.len + 1 } },
            .{ .at = 0, .target = .{ .global = 9 } },
        }) |pointer| {
            wrong = input;
            wrong.globals = "12345678";
            wrong.data_pointers = &.{pointer};
            try testing.expectError(error.InvalidPatch, elf64.emitLinkedElf(a, machine, wrong));
        }
    }
}

test "rust.code a C main's result is the exit status on Linux" {
    const mono = @import("../rust/mono/mod.zig");
    const prefix = mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?];
    for ([_]struct { []const u8, u8 }{
        .{ "fn status()->i32 { 0 }", 0 },
        .{ "fn status()->i32 { let mut i=0; let mut n=0; while i<10 {i=i+1; n=n+i;} n }", 55 },
    }) |row| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{};
        try @import("../rust/compile.zig").single(a, try std.mem.concat(a, u8, &.{ prefix, row[0], "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { status() }" }), null, &product);
        try expectRun(a, &product.module, product.entry, .{ .code = row[1] });
    }
}
