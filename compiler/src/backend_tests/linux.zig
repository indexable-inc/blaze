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
const exits = @import("../fast/exits.zig");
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
        try exits.expect(a, path, exit.arguments, got.term, exit.code);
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

test "Linux images hold addresses of imports in data, at a distance or missing" {
    const a = testing.allocator;
    var p: Program = .{};
    defer p.deinit();
    const at = try p.m.addGlobal(a, &@as([32]u8, @splat(0)), 8);
    const distances = [_]i32{ 0, 0, 0, -300 };
    for ([_][]const u8{ "abs", "strlen?", "blaze_no_such_symbol?", "abs" }, distances, 0..) |name, distance, i| {
        try p.m.addDataPointer(a, .{ .at = at + @as(u32, @intCast(i)) * 8, .target = .{ .external = .{ .sym = try p.m.internExternSym(a, name), .distance = distance } } });
    }
    const text = try p.m.addAlignedRodata(a, "four\x00", 1);
    var b = try fixture.builder("main", &.{});
    defer b.deinit();
    const slots = try b.globalAddr(at);
    var sum = try b.callIndirect(try b.load64(slots, 0), .u32, &.{try b.constU64(33)});
    sum = try b.add(sum, try b.callIndirect(try b.load64(slots, 8), .u64, &.{try b.strPtr(text, 5)}));
    sum = try b.add(sum, try b.sub(try b.load64(slots, 0), try b.load64(slots, 24)));
    try b.ret(try b.add(sum, try b.load64(slots, 16)));
    const main = try p.m.addFunction(a, try b.finish());
    try expectRun(p.arena.allocator(), &p.m, main, .{ .code = (37 + 300) % 256 });
    for (std.enums.values(elf64.Machine)) |machine| {
        const r = try Reader.init(try link(p.arena.allocator(), machine, &p.m, main));
        const data = (try r.section(".data")).?.addr + at;
        const relocations = (try r.section(".rela.dyn")).?;
        const names = (try r.section(".dynsym")).?;
        // The imports and the start code's own come first.
        for (distances, 0..) |distance, i| {
            const row = relocations.addr + 24 * (4 + i);
            try testing.expectEqual(data + 8 * i, try r.word(row));
            const info = try r.word(row + 8);
            try testing.expectEqual(@as(u64, if (machine == .x86_64) 1 else 257), info & 0xffffffff);
            try testing.expectEqual(@as(u64, @bitCast(@as(i64, distance))), try r.word(row + 16));
            try testing.expectEqual(@as(u8, if (i % 3 == 0) 0x10 else 0x20), (try r.data(names.addr + 24 * (info >> 32) + 4))[0]);
        }
        try testing.expectEqual(24 * 8, relocations.size);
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

test "Linux images say which version of a function they mean" {
    const a = testing.allocator;
    for (std.enums.values(elf64.Machine)) |machine| {
        const code: [16]u8 = @splat(0);
        const bytes = try elf64.emitLinkedElf(a, machine, .{ .code = &code, .extern_syms = &.{ "pow", "exit", "realpath", "memcpy" } });
        defer a.free(bytes);
        const r = try Reader.init(bytes);
        try r.check(machine);
        const strings = (try r.section(".dynstr")).?.addr;
        const of = (try r.section(".gnu.version")).?;
        const need = (try r.section(".gnu.version_r")).?;
        try testing.expectEqual(2 * 6, of.size);
        const numbers = std.mem.bytesAsSlice(u16, (try r.data(of.addr))[0..12]);
        // arm64 has had one realpath and one memcpy.
        const wanted = [_]?[]const u8{ "GLIBC_2.29", null, if (machine == .x86_64) "GLIBC_2.3" else null, if (machine == .x86_64) "GLIBC_2.14" else null, null };
        try testing.expectEqual(@as(u32, if (machine == .x86_64) 3 else 1), need.info);
        for (wanted, numbers[1..]) |name, number| {
            const expected = name orelse {
                try testing.expectEqual(1, number);
                continue;
            };
            var at = need.addr;
            while (true) {
                const file = try r.data(at);
                const version = file[std.mem.readInt(u32, file[8..12], .little)..];
                const next = std.mem.readInt(u32, file[12..16], .little);
                if (std.mem.readInt(u16, version[6..8], .little) == number) {
                    try testing.expectEqualStrings(expected, std.mem.sliceTo(try r.data(strings + std.mem.readInt(u32, version[8..12], .little)), 0));
                    break;
                }
                if (next == 0) return error.NoSuchVersion;
                at += next;
            }
        }
    }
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
        // A library that a script or `#[link]` names comes first, once, by its soname.
        var shared = input;
        shared.extern_syms = &.{ "z!crc32", "onig_new", "exit" };
        shared.needed = &.{ .{ .name = "z", .soname = "libz.so.1" }, .{ .name = "onig", .soname = "libonig.so.5" }, .{ .name = "z", .soname = "libz.so.1" } };
        const linked = try elf64.emitLinkedElf(a, machine, shared);
        defer a.free(linked);
        const s = try Reader.init(linked);
        const table = (try s.section(".dynamic")).?.addr;
        const dynstr = (try s.section(".dynstr")).?.addr;
        for ([_][]const u8{ "libz.so.1", "libonig.so.5", "libc.so.6" }, 0..) |name, i| {
            try testing.expectEqual(elf.DT_NEEDED, try s.word(table + 16 * i));
            try testing.expectEqualStrings(name, std.mem.sliceTo(try s.data(dynstr + try s.word(table + 16 * i + 8)), 0));
        }
        try testing.expect(try s.word(table + 48) != elf.DT_NEEDED);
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

test "Linux images name a library of the system only when they use it, and the version that they mean" {
    const a = testing.allocator;
    const code: [16]u8 = @splat(0);
    const asked = [_][]const u8{ "libGL.so.1", "libX11.so.6", "libXi.so.6", "libasound.so.2" };
    for (std.enums.values(elf64.Machine)) |machine| for ([_]struct { []const []const u8, []const []const u8, []const []const u8, []const ?[2][]const u8 }{
        // `glob` is not of OpenGL.
        .{ &.{"glob"}, &asked, &.{"libc.so.6"}, &.{.{ "libc.so.6", "GLIBC_2.27" }} },
        .{ &.{ "snd_pcm_open", "snd_pcm_hw_params_set_rate_near", "XInternAtom", "sin" }, &asked, &.{ "libc.so.6", "libm.so.6", "libasound.so.2", "libX11.so.6" }, &.{ null, .{ "libasound.so.2", "ALSA_0.9.0rc4" }, null, null } },
        .{ &.{"XIQueryVersion"}, &asked, &.{ "libc.so.6", "libXi.so.6" }, &.{null} },
        // An import can say it, and then nobody has to ask.
        .{ &.{ "libasound.so.2!snd_pcm_hw_params_get_rate", "libasound.so.2!snd_pcm_sw_params_get_avail_min" }, &.{}, &.{ "libc.so.6", "libasound.so.2" }, &.{ .{ "libasound.so.2", "ALSA_0.9.0rc4" }, .{ "libasound.so.2", "ALSA_0.9.0rc4" } } },
        .{ &.{"snd_pcm_hw_params_get_rate"}, &.{}, &.{"libc.so.6"}, &.{null} },
    }) |case| {
        const bytes = try elf64.emitLinkedElf(a, machine, .{ .code = &code, .extern_syms = case[0], .libraries = case[1] });
        defer a.free(bytes);
        const r = try Reader.init(bytes);
        try r.check(machine);
        const strings = (try r.section(".dynstr")).?.addr;
        const dynamic = (try r.section(".dynamic")).?;
        for (case[2], 0..) |name, i| {
            try testing.expectEqual(elf.DT_NEEDED, try r.word(dynamic.addr + 16 * i));
            try testing.expectEqualStrings(name, std.mem.sliceTo(try r.data(strings + try r.word(dynamic.addr + 16 * i + 8)), 0));
        }
        try testing.expect(elf.DT_NEEDED != try r.word(dynamic.addr + 16 * case[2].len));
        for (case[3], 1..) |wanted, i| {
            const version = wanted orelse {
                if (try r.section(".gnu.version")) |of| try testing.expectEqual(1, std.mem.readInt(u16, (try r.data(of.addr + 2 * i))[0..2], .little));
                continue;
            };
            const number = std.mem.readInt(u16, (try r.data((try r.section(".gnu.version")).?.addr + 2 * i))[0..2], .little);
            const need = (try r.data((try r.section(".gnu.version_r")).?.addr + 32 * (number - 2)))[0..32];
            try testing.expectEqual(number, std.mem.readInt(u16, need[22..24], .little));
            for (version, [_]usize{ 4, 24 }) |text, at| try testing.expectEqualStrings(text, std.mem.sliceTo(try r.data(strings + std.mem.readInt(u32, need[at..][0..4], .little)), 0));
        }
    };
}

test "rust.code a program for Linux loads ALSA of its machine and hears its errors" {
    const mono = @import("../rust/mono/mod.zig");
    // The second block says no library, as a crate whose build script does. Before 0.9.0rc4 `get_channels_max` gave the
    // number back and wrote nothing, and a program without a version would get that one.
    const source = mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?] ++
        \\#[link(name = "asound")] unsafe extern "C" { fn snd_pcm_open(pcm: *mut *mut u8, name: *const u8, stream: i32, mode: i32) -> i32; }
        \\unsafe extern "C" {
        \\    fn snd_pcm_hw_params_malloc(to: *mut *mut u8) -> i32;
        \\    fn snd_pcm_hw_params_any(pcm: *mut u8, params: *mut u8) -> i32;
        \\    fn snd_pcm_hw_params_get_channels_max(params: *const u8, to: *mut u32) -> i32;
        \\}
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
        \\    let mut pcm = 0usize as *mut u8;
        \\    let mut params = 0usize as *mut u8;
        \\    let mut channels = 0u32;
        \\    // `?` and `null`.
        \\    let none = [63u8, 0u8];
        \\    let null = [110u8, 117u8, 108u8, 108u8, 0u8];
        \\    unsafe {
        \\        if snd_pcm_open(&mut pcm as *mut *mut u8, &none as *const [u8; 2] as *const u8, 0, 0) >= 0 { return 1; }
        \\        if snd_pcm_open(&mut pcm as *mut *mut u8, &null as *const [u8; 5] as *const u8, 0, 0) < 0 { return 36; }
        \\        if snd_pcm_hw_params_malloc(&mut params as *mut *mut u8) < 0 { return 2; }
        \\        if snd_pcm_hw_params_any(pcm, params) < 0 { return 3; }
        \\        if snd_pcm_hw_params_get_channels_max(params as *const u8, &mut channels as *mut u32) != 0 { return 4; }
        \\    }
        \\    if channels == 0 { 5 } else { 37 }
        \\}
    ;
    for (std.enums.values(elf64.Machine)) |machine| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{ .target = switch (machine) {
            .x86_64 => .sysv,
            .aarch64 => .aapcs64,
        } };
        errdefer std.debug.print("{?s}\n", .{product.fault});
        try @import("../rust/compile.zig").single(a, source, null, &product);
        const asked = [_][]const u8{"libasound.so.2"};
        const bytes = switch (machine) {
            .x86_64 => blk: {
                var code = try x86_64.compileModule(a, &product.module, .native);
                code.libraries = &asked;
                break :blk try elf64.emitExecutable(a, .{ .x86_64 = &code }, product.entry);
            },
            .aarch64 => blk: {
                var code = try aarch64.compileModule(a, &product.module, .linux, .{});
                code.libraries = &asked;
                break :blk try elf64.emitExecutable(a, .{ .aarch64 = &code }, product.entry);
            },
        };
        try (try Reader.init(bytes)).check(machine);
        if (here != machine) continue;
        var tmp = testing.tmpDir(.{});
        defer tmp.cleanup();
        try tmp.dir.writeFile(testing.io, .{ .sub_path = "program", .data = bytes, .flags = .{ .permissions = .executable_file } });
        const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(testing.io, ".", a), "program" });
        const got = try std.process.run(a, testing.io, .{ .argv = &.{path} });
        errdefer std.debug.print("{any}: {s}\n", .{ got.term, got.stderr });
        if (std.mem.find(u8, got.stderr, "libasound.so.2: cannot open shared object file") != null) {
            try testing.expectEqual(127, got.term.exited);
            continue;
        }
        try testing.expect(std.mem.find(u8, got.stderr, "ALSA lib ") != null);
        // The description of `null` is a file of ALSA's own data.
        const described = if (std.Io.Dir.cwd().access(testing.io, "/usr/share/alsa/alsa.conf", .{})) |_| true else |_| false;
        try testing.expectEqual(@as(u8, if (described) 37 else 36), got.term.exited);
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
