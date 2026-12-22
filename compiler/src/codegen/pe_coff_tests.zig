const std = @import("std");
const pe = @import("pe_coff.zig");
const abi = @import("win64_abi.zig");
const testing = std.testing;
const alloc = testing.allocator;
const expect = testing.expect;
const equal = testing.expectEqual;
const bytesEqual = testing.expectEqualSlices;
const message = "Hello from Win64!\r\n";
const opt = 0x98;
const sections = opt + 240;

fn read(comptime T: type, bytes: []const u8, at: usize) T {
    return std.mem.readInt(T, bytes[at..][0..@sizeOf(T)], .little);
}

test "PE32+ console image and kernel32 import records" {
    const exe = try abi.emitHelloWorldWin64(alloc, message);
    defer alloc.free(exe);
    const info = try pe.verifyPe32Plus(exe);
    try testing.expectEqualStrings("MZ", exe[0..2]);
    try equal(0x80, read(u32, exe, 60));
    try testing.expectEqualStrings("PE\x00\x00", exe[128..132]);
    try equal(0x8664, read(u16, exe, 132));
    try equal(3, read(u16, exe, 134));
    try equal(240, read(u16, exe, 148));
    try equal(0x20b, read(u16, exe, opt));
    try equal(0x140000000, read(u64, exe, opt + 24));
    try equal(3, read(u16, exe, opt + 68));
    try equal(0x160, read(u16, exe, opt + 70));
    try expect(info.wx_clean);
    try equal(8, info.import_count);
    try equal(72, info.iat_size);
    inline for (.{ ".text", ".rdata", ".idata" }, .{ 0x60000020, 0x40000040, 0xc0000040 }, 0..) |name, flags, i| {
        const at = sections + i * 40;
        try testing.expectEqualStrings(name, exe[at..][0..name.len]);
        try equal(flags, read(u32, exe, at + 36));
    }
    const at = read(u32, exe, sections + 80 + 20);
    const imports = exe[at..][0..info.idata_vsize];
    const ilt = read(u32, imports, 0) - info.idata_rva;
    const dll = read(u32, imports, 12) - info.idata_rva;
    const iat = read(u32, imports, 16) - info.idata_rva;
    try equal(info.iat_rva, info.idata_rva + iat);
    try testing.expectEqualStrings("kernel32.dll\x00", imports[dll..][0..13]);
    try bytesEqual(u8, imports[ilt..][0..72], imports[iat..][0..72]);
    try equal(0, read(u64, imports, ilt + 64));
    const names = [_][]const u8{ "ExitProcess", "GetStdHandle", "WriteFile", "VirtualAlloc", "VirtualFree", "GetProcessHeap", "HeapAlloc", "HeapFree" };
    for (names, 0..) |name, i| {
        const offset: usize = @intCast(read(u64, imports, ilt + i * 8) - info.idata_rva);
        try equal(0, offset % 2);
        try equal(0, read(u16, imports, offset));
        try testing.expectEqualStrings(name, imports[offset + 2 ..][0..name.len]);
        try equal(0, imports[offset + 2 + name.len]);
    }
}

const Decoder = struct {
    code: []const u8,
    base: u32,
    pc: usize = 0,

    fn take(self: *Decoder, expected: []const u8) !void {
        try bytesEqual(u8, expected, self.code[self.pc..][0..expected.len]);
        self.pc += expected.len;
    }

    fn relative(self: *Decoder, opcode: []const u8, target: u32) !void {
        try self.take(opcode);
        const disp = read(i32, self.code, self.pc);
        self.pc += 4;
        const rip = @as(i64, self.base) + @as(i64, @intCast(self.pc));
        try equal(@as(i64, target), rip + disp);
    }
};

test "decode hello entry, shadow space, fifth argument and exact RIP targets" {
    const exe = try abi.emitHelloWorldWin64(alloc, message);
    defer alloc.free(exe);
    const info = try pe.verifyPe32Plus(exe);
    const layout = try pe.Layout.init(info.text_vsize, message.len);
    try equal(layout.text_rva, info.entry_rva);
    try testing.expectEqualStrings(message, exe[layout.rdata_offset..][0..message.len]);
    var d: Decoder = .{ .code = exe[layout.text_offset..][0..info.text_vsize], .base = info.text_rva };
    try d.take(&.{ 0x48, 0x83, 0xec, 56 });
    try equal(8, d.code[3] % 16);
    try d.take(&.{ 0xb9, 0xf5, 0xff, 0xff, 0xff });
    const call = &[_]u8{ 0xff, 0x15 };
    try d.relative(call, layout.iatRva(.GetStdHandle));
    try d.take(&.{ 0x48, 0x89, 0xc1 });
    try d.relative(&.{ 0x48, 0x8d, 0x15 }, info.rdata_rva);
    try d.take(&.{ 0x41, 0xb8, message.len, 0, 0, 0 });
    try d.take(&.{ 0x4c, 0x8d, 0x4c, 0x24, 40 });
    try d.take(&.{ 0x48, 0xc7, 0x44, 0x24, 32, 0, 0, 0, 0 });
    try d.relative(call, layout.iatRva(.WriteFile));
    try d.take(&.{ 0x31, 0xc9 });
    try d.relative(call, layout.iatRva(.ExitProcess));
    try d.take(&.{ 0x48, 0x83, 0xc4, 56, 0xc3 });
    try equal(d.code.len, d.pc);
}

test "exit code immediate and empty rdata" {
    const exe = try abi.emitExitCodeWin64(alloc, 0xfedcba98);
    defer alloc.free(exe);
    const info = try pe.verifyPe32Plus(exe);
    const layout = try pe.Layout.init(info.text_vsize, 0);
    try equal(1, info.rdata_vsize);
    var d: Decoder = .{ .code = exe[layout.text_offset..][0..info.text_vsize], .base = info.text_rva };
    try d.take(&.{ 0x48, 0x83, 0xec, 40, 0xb9, 0x98, 0xba, 0xdc, 0xfe });
    try d.relative(&.{ 0xff, 0x15 }, layout.iatRva(.ExitProcess));
}

test "multi-page text with entry in last byte" {
    var code: [8193]u8 = undefined;
    @memset(&code, 0x90);
    code[8192] = 0xc3;
    const exe = try pe.emitPe32Plus(alloc, &code, "", 8192);
    defer alloc.free(exe);
    const info = try pe.verifyPe32Plus(exe);
    try equal(0x3000, info.entry_rva);
    try equal(0x4000, info.rdata_rva);
    try equal(0x5000, info.idata_rva);
    try bytesEqual(u8, &code, exe[512..][0..code.len]);
}

test "Win64 frames and inverse register saves" {
    for ([_]u32{ 0, 1, 8, 15, 16, 127, 4096 }) |locals| {
        for (0..12) |args| {
            for (0..9) |saved| {
                const frame = abi.computeFrameSize(locals, @intCast(args), @intCast(saved));
                const minimum = 32 + 8 * args + locals;
                try expect(frame >= minimum and frame < minimum + 16);
                try equal(8, (frame + saved * 8) % 16);
            }
        }
    }
    var buf: std.ArrayListUnmanaged(u8) = .empty;
    defer buf.deinit(alloc);
    const saved = [_]abi.Reg{ .rbx, .r12 };
    try abi.emitPrologue(&buf, alloc, &saved, 40);
    try abi.emitEpilogue(&buf, alloc, &saved, 40);
    try bytesEqual(u8, &.{ 0x53, 0x41, 0x54, 0x48, 0x83, 0xec, 40, 0x48, 0x83, 0xc4, 40, 0x41, 0x5c, 0x5b, 0xc3 }, buf.items);
}

fn reject(bytes: []const u8) !void {
    if (pe.verifyPe32Plus(bytes)) |_| return error.AcceptedMalformedImage else |_| {}
}

test "single-bit corruption of headers, import descriptors, thunks and names" {
    var data: [512]u8 = undefined;
    @memset(&data, 0x41);
    const exe = try pe.emitPe32Plus(alloc, "\xc3", &data, 0);
    defer alloc.free(exe);
    const info = try pe.verifyPe32Plus(exe);
    const layout = try pe.Layout.init(1, data.len);
    for (0..exe.len) |end| try reject(exe[0..end]);
    for (0..exe.len) |at| {
        // Text length can grow into padding without changing any derived fields.
        if (at >= sections + 8 and at < sections + 12) continue;
        if (at >= 512 and at < layout.idata_offset) continue;
        if (at >= layout.idata_offset + info.idata_vsize) break;
        for (0..8) |bit| {
            const mask = @as(u8, 1) << @intCast(bit);
            exe[at] ^= mask;
            defer exe[at] ^= mask;
            try reject(exe);
        }
    }
}

test "hello emission throughput" {
    const start = std.Io.Clock.Timestamp.now(testing.io, .boot);
    const count = 1000;
    for (0..count) |_| {
        const exe = try abi.emitHelloWorldWin64(alloc, message);
        defer alloc.free(exe);
        std.mem.doNotOptimizeAway(exe.ptr);
    }
    const elapsed = start.durationTo(std.Io.Clock.Timestamp.now(testing.io, .boot)).raw.toNanoseconds();
    std.debug.print("hello PE {d} ns/exe\n", .{@divTrunc(elapsed, count)});
}

test "checked RIP displacements and extended registers" {
    var buf: std.ArrayListUnmanaged(u8) = .empty;
    defer buf.deinit(alloc);
    try testing.expectError(error.DisplacementOutOfRange, abi.emitCallIat(&buf, alloc, 0, 0xffffffff));
    try testing.expectError(error.DisplacementOutOfRange, abi.emitLeaRip(&buf, alloc, .r8, 0xffffffff, 0));
    try abi.emitLeaRip(&buf, alloc, .r8, 4096, 4096);
    try abi.emitXorReg32(&buf, alloc, .r9);
    try abi.emitInt3(&buf, alloc);
    try bytesEqual(u8, &.{ 0x4c, 0x8d, 0x05, 0xf9, 0xff, 0xff, 0xff, 0x45, 0x31, 0xc9, 0xcc }, buf.items);
}

test "text virtual size bit flips across a raw alignment boundary" {
    var code: [512]u8 = undefined;
    @memset(&code, 0xcc);
    const exe = try pe.emitPe32Plus(alloc, &code, "", 0);
    defer alloc.free(exe);
    for (exe[sections + 8 .. sections + 12]) |*byte| {
        for (0..8) |bit| {
            const mask = @as(u8, 1) << @intCast(bit);
            byte.* ^= mask;
            defer byte.* ^= mask;
            try reject(exe);
        }
    }
}

test "linked PE32+ maps interleaved symbols to DLL-specific IAT slots and writable globals" {
    const code = "\xc3\x48\x83\xec\x28" ++
        "\x48\x8d\x0d\x00\x00\x00\x00" ++
        "\xff\x15\x00\x00\x00\x00" ++
        "\x31\xc9\xff\x15\x00\x00\x00\x00";
    const globals = "_hello\x00";
    const exe = try pe.emitLinkedPe(alloc, .{
        .code = code,
        .entry_offset = 1,
        .rodata = message,
        .globals = globals,
        .global_patches = &.{.{ .offset = 8, .target = 1 }},
        .extern_syms = &.{ "malloc", "ExitProcess", "puts" },
        .extern_patches = &.{ .{ .offset = 14, .target = 2 }, .{ .offset = 22, .target = 1 } },
    });
    defer alloc.free(exe);
    const info = try pe.verifyPe32Plus(exe);
    try equal(3, read(u16, exe, 134));
    try equal(info.text_rva + 1, info.entry_rva);
    try equal(3, info.import_count);
    try equal(40, info.iat_size);
    inline for (.{ ".text", ".rdata", ".data" }, .{ 0x60000020, 0x40000040, 0xc0000040 }, 0..) |name, flags, i| {
        const at = sections + i * 40;
        try testing.expectEqualStrings(name, exe[at..][0..name.len]);
        try equal(flags, read(u32, exe, at + 36));
    }
    const text = read(u32, exe, sections + 20);
    const rdata = read(u32, exe, sections + 60);
    const data = read(u32, exe, sections + 100);
    try testing.expectEqualStrings(message, exe[rdata..][0..message.len]);
    try testing.expectEqualStrings(globals, exe[data..][0..globals.len]);
    const rd = exe[rdata..][0..info.rdata_vsize];
    const directory = read(u32, exe, opt + 120) - info.rdata_rva;
    const names = [_][]const u8{ "ExitProcess", "malloc", "puts" };
    var slot = info.iat_rva;
    for ([_][]const u8{ "kernel32.dll", "ucrtbase.dll" }, 0..) |dll, i| {
        const desc = directory + i * 20;
        const ilt = read(u32, rd, desc) - info.rdata_rva;
        const name = read(u32, rd, desc + 12) - info.rdata_rva;
        try testing.expectEqualStrings(dll, std.mem.sliceTo(rd[name..], 0));
        try equal(slot, read(u32, rd, desc + 16));
        for (names[i..][0 .. i + 1], 0..) |sym, j| {
            const thunk = read(u64, rd, ilt + j * 8);
            try equal(thunk, read(u64, rd, slot - info.rdata_rva));
            const hint = thunk - info.rdata_rva;
            try equal(0, hint % 2);
            try equal(0, read(u16, rd, hint));
            try testing.expectEqualStrings(sym, std.mem.sliceTo(rd[hint + 2 ..], 0));
            slot += 8;
        }
        try equal(0, read(u64, rd, slot - info.rdata_rva));
        try equal(0, read(u64, rd, ilt + (i + 1) * 8));
        slot += 8;
    }
    try bytesEqual(u8, &(@as([20]u8, @splat(0))), rd[directory + 40 ..][0..20]);
    var d: Decoder = .{ .code = exe[text..][0..code.len], .base = info.text_rva, .pc = 5 };
    try d.relative(&.{ 0x48, 0x8d, 0x0d }, read(u32, exe, sections + 92) + 1);
    try d.relative(&.{ 0xff, 0x15 }, info.iat_rva + 24);
    try d.take(&.{ 0x31, 0xc9 });
    try d.relative(&.{ 0xff, 0x15 }, info.iat_rva);
    for (0..exe.len) |end| try reject(exe[0..end]);
    for ([_]usize{ opt + 120, sections + 116, rdata + directory + 36, rdata + directory + 40, rdata + (info.iat_rva - info.rdata_rva) + 24 }) |at| {
        for (0..8) |bit| {
            const mask = @as(u8, 1) << @intCast(bit);
            exe[at] ^= mask;
            defer exe[at] ^= mask;
            try reject(exe);
        }
    }
}

test "linked PE32+ relocates the addresses in its data" {
    var globals: [4096 + 32]u8 = @splat(0);
    const code = "\xc3\x90\xc3\x90";
    const pointers = [_]@import("common.zig").DataPointer{
        .{ .at = 0, .target = .{ .image = 2 } },
        .{ .at = 4088, .target = .{ .image = code.len + 6 } },
        .{ .at = 4096, .target = .{ .global = 8 } },
        .{ .at = 4104, .target = .{ .image = code.len } },
        .{ .at = 4120, .target = .{ .global = globals.len } },
    };
    for ([_][]const []const u8{ &.{}, &.{ "ExitProcess", "puts" } }) |syms| {
        const exe = try pe.emitLinkedPe(alloc, .{ .code = code, .rodata = message, .globals = &globals, .extern_syms = syms, .data_pointers = &pointers });
        defer alloc.free(exe);
        const info = try pe.verifyPe32Plus(exe);
        try equal(4, read(u16, exe, 134));
        try equal(1024, read(u32, exe, opt + 60));
        const at = sections + 120;
        try testing.expectEqualStrings(".reloc", exe[at..][0..6]);
        try equal(0x42000040, read(u32, exe, at + 36));
        try equal(read(u32, exe, at + 12), read(u32, exe, opt + 152));
        try equal(read(u32, exe, at + 8), read(u32, exe, opt + 156));
        const table = exe[read(u32, exe, at + 20)..][0..read(u32, exe, at + 8)];
        // Two slots in the first page, then three and one word of padding.
        try equal(12 + 16, table.len);
        for ([_]u32{ info.data_rva, 12 }, 0..) |word, i| try equal(word, read(u32, table, 4 * i));
        for ([_]u32{ info.data_rva + 4096, 16 }, 3..) |word, i| try equal(word, read(u32, table, 4 * i));
        for ([_]u16{ 0xa000, 0xaff8 }, 0..) |entry, i| try equal(entry, read(u16, table, 8 + 2 * i));
        for ([_]u16{ 0xa000, 0xa008, 0xa018, 0 }, 0..) |entry, i| try equal(entry, read(u16, table, 20 + 2 * i));
        const data = read(u32, exe, sections + 100);
        for (pointers, [_]u32{ info.text_rva + 2, info.rdata_rva + 6, info.data_rva + 8, info.rdata_rva, info.data_rva + @as(u32, globals.len) }) |p, rva|
            try equal(0x140000000 + @as(u64, rva), read(u64, exe, data + p.at));
        for ([_]usize{ opt + 156, at + 8, at + 20, read(u32, exe, at + 20), read(u32, exe, at + 20) + 9, data + 4 }) |place| {
            exe[place] ^= 1;
            defer exe[place] ^= 1;
            try reject(exe);
        }
        for ([_]usize{ 512, 551, exe.len - 1 }) |end| try reject(exe[0..end]);
    }
    for ([_][]const @import("common.zig").DataPointer{
        &.{ pointers[1], pointers[0] },
        &.{.{ .at = globals.len - 7, .target = .{ .global = 0 } }},
        &.{.{ .at = 0, .target = .{ .image = code.len + message.len + 1 } }},
        &.{.{ .at = 0, .target = .{ .global = globals.len + 1 } }},
    }) |wrong| try testing.expectError(error.InvalidPatch, pe.emitLinkedPe(alloc, .{ .code = code, .rodata = message, .globals = &globals, .data_pointers = wrong }));
}

test "linked PE32+ refuses what the import table cannot say" {
    var globals: [8]u8 = @splat(0);
    try testing.expectError(error.UnsupportedImportPointer, pe.emitLinkedPe(alloc, .{ .code = "\xc3", .globals = &globals, .extern_syms = &.{"abs"}, .data_pointers = &.{.{ .at = 0, .target = .{ .external = .{ .sym = 0 } } }} }));
    try testing.expectError(error.UnsupportedWeakImport, pe.emitLinkedPe(alloc, .{ .code = "\xc3", .extern_syms = &.{"abs?"} }));
}

test "linked PE32+ omits unused imports and rejects invalid patches" {
    const exe = try pe.emitLinkedPe(alloc, .{ .code = "\xc3", .entry_offset = 0, .rodata = message });
    defer alloc.free(exe);
    const info = try pe.verifyPe32Plus(exe);
    try equal(2, read(u16, exe, 134));
    try equal(0, info.import_count);
    try equal(0, read(u64, exe, opt + 120));
    try equal(0, read(u64, exe, opt + 208));
    try testing.expectError(error.InvalidPatch, pe.emitLinkedPe(alloc, .{
        .code = "\xc3",
        .entry_offset = 0,
        .globals = "x",
        .global_patches = &.{.{ .offset = 0, .target = 0 }},
    }));
    try testing.expectError(error.InvalidPatch, pe.emitLinkedPe(alloc, .{
        .code = "\xff\x15\x00\x00\x00\x00",
        .entry_offset = 0,
        .extern_syms = &.{"puts"},
        .extern_patches = &.{.{ .offset = 2, .target = 1 }},
    }));
}

test "linked PE32+ deferred Win64 import call" {
    var code: std.ArrayListUnmanaged(u8) = .empty;
    defer code.deinit(alloc);
    const patch = try abi.emitImportCall(&code, alloc, 0);
    const b = try pe.emitLinkedPe(alloc, .{ .code = code.items, .extern_patches = &.{patch}, .extern_syms = &.{"kernel32.dll!lstrlenA"} });
    defer alloc.free(b);
    const info = try pe.verifyPe32Plus(b);
    try equal(info.iat_rva, info.text_rva + 6 + read(u32, b, read(u32, b, sections + 20) + 2));
}

test "PE images start thread locals from their directory" {
    const ssa = @import("../ir/ssa/mod.zig");
    const x86_64 = @import("x86_64.zig");
    var m: ssa.Module = .{};
    defer m.deinit(alloc);
    const shared = try m.addGlobal(alloc, &@as([16]u8, @splat(9)), 8);
    try m.placeThreads(alloc, &.{
        .{ .bytes = &@as([40]u8, @splat(0)), .alignment = 64 },
        .{ .bytes = &@as([16]u8, @splat(0)), .alignment = 8, .linked = true },
        .{ .bytes = "\x07", .alignment = 1 },
    });
    const block = m.threads;
    try testing.expectEqualSlices(u32, &.{ 64, 0, 16 }, block.offsets);
    var b = try ssa.SsaBuilder.init(alloc, "main", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.add(try b.load64(try b.threadAddr(0), 0), try b.load64(try b.threadAddr(2), 0)));
    var one: ssa.Module = .{};
    defer one.deinit(alloc);
    _ = try one.addFunction(alloc, try b.finish());
    var c = try x86_64.compileModule(alloc, &one, .native_windows);
    defer c.deinit(alloc);
    var patches: [2]pe.Patch = undefined;
    try equal(2, c.global_patches.items.len);
    for (&patches, c.global_patches.items) |*to, p| to.* = .{ .offset = p.word_idx, .target = p.target.thread };
    var input: pe.LinkInput = .{
        .code = c.asBytes(),
        .globals = m.globals.items,
        .data_pointers = &.{ .{ .at = shared, .target = .{ .global = shared + 8 } }, .{ .at = block.at + 8, .target = .{ .global = shared } } },
        .threads = block,
        .thread_patches = &patches,
        .extern_syms = &.{"exit"},
    };
    const image = try pe.emitLinkedPe(alloc, input);
    defer alloc.free(image);
    const info = try pe.verifyPe32Plus(image);
    const data = read(u32, image, sections + 100);
    const rva = read(u32, image, opt + 184);
    try equal(info.data_rva + block.at, rva);
    const directory = image[data + block.at ..];
    const start = pe.DEFAULT_IMAGE_BASE + rva + 64;
    for ([_]u64{ start, start + 104, pe.DEFAULT_IMAGE_BASE + rva + 40, 0, 7 << 52 }, 0..) |want, k| try equal(want, read(u64, directory, 8 * k));
    try equal(pe.DEFAULT_IMAGE_BASE + info.data_rva + shared, read(u64, directory, 64 + 8));
    try equal(7, directory[64 + 16]);
    const text = read(u32, image, sections + 20);
    for (patches, [_]u32{ 64, 16 }) |p, offset| {
        const site = image[text + p.offset ..];
        try equal(rva + 40, info.text_rva + p.offset + 15 + read(u32, site, 11));
        try equal(offset, read(u32, site, 22));
    }
    for ([_]usize{ opt + 184, data + block.at, data + block.at + 16, data + block.at + 24, data + block.at + 38 }) |at| {
        image[at] ^= 8;
        defer image[at] ^= 8;
        if (pe.verifyPe32Plus(image)) |_| return error.AcceptedCorruption else |_| {}
    }
    for ([_]struct { pe.Patch, anyerror }{
        .{ .{ .offset = 0, .target = 3 }, error.InvalidThreadLocal },
        .{ .{ .offset = @intCast(c.asBytes().len - 25), .target = 0 }, error.InvalidPatch },
    }) |wrong| {
        input.thread_patches = &.{wrong[0]};
        try testing.expectError(wrong[1], pe.emitLinkedPe(alloc, input));
    }
}
