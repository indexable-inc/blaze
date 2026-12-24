const fixture = @import("fixture.zig");
const std = @import("std");
const builtin = @import("builtin");
const t = std.testing;
const a = t.allocator;
const smp = std.heap.smp_allocator;
const m = @import("../../codegen/macho_layout.zig");
const print = std.debug.print;
const harness = @import("../../codegen/tests/fixture.zig");

const limit = 2 * 1024 * 1024;

test "production Mach-O delta signs one changed function" {
    const macho = @import("../../codegen/macho.zig");
    var compiled: @import("../../codegen/aarch64.zig").CompiledModule = .{ .code_words = 4 };
    defer compiled.deinit(a);
    try compiled.words.appendSlice(a, &.{ 0x14000001, 0x52800520, 0xd65f03c0, 0xd4200000 });
    // A large untouched constant section keeps the cold and delta workloads distinct.
    try compiled.words.appendNTimes(a, 0, limit / 4 - 4);
    try compiled.fn_byte_offsets.appendSlice(a, &.{ 0, 4 });
    var temp = t.tmpDir(.{});
    defer temp.cleanup();
    var buf: [std.Io.Dir.max_path_bytes]u8 = undefined;
    const root = buf[0..try temp.dir.realPath(t.io, &buf)];
    const base = try std.fs.path.join(a, &.{ root, "base" });
    defer a.free(base);
    const out = try std.fs.path.join(a, &.{ root, "out" });
    defer a.free(out);
    const cold_start = fixture.now();
    const layout = try macho.writeDeltaBase(a, t.io, base, &compiled, 0, "delta");
    defer layout.deinit(a);
    const cold_us = fixture.us(cold_start);
    const native = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
    if (native) try harness.checkExit(&.{base}, 41);
    const code = [_]u32{ 0x52800540, 0xd65f03c0 };
    const start = fixture.now();
    const stats = try macho.patchDeltaExecutable(a, t.io, base, out, layout, &.{.{ .fn_id = 1, .code = std.mem.asBytes(&code) }});
    print("\nMach-O cold_us={d:.1} delta_us={d:.1} dirty_pages={d}\n", .{ cold_us, fixture.us(start), stats.dirty_pages });
    try t.expectEqual(1, stats.dirty_pages);
    const dir = std.Io.Dir.cwd();
    const expected = try dir.readFileAlloc(t.io, base, a, .limited(layout.total_size + 1));
    defer a.free(expected);
    const actual = try dir.readFileAlloc(t.io, out, a, .limited(layout.total_size + 1));
    defer a.free(actual);
    const slot = layout.slots[1];
    @memcpy(expected[slot.offset..][0..8], std.mem.asBytes(&code));
    std.mem.writeInt(u32, expected[slot.offset + 8 ..][0..4], 0xd503201f, .little);
    const page = slot.offset / m.CS_PAGE_SIZE;
    std.crypto.hash.sha2.Sha256.hash(expected[page * m.CS_PAGE_SIZE ..][0..m.CS_PAGE_SIZE], expected[layout.hash_offset + page * m.CS_HASH_SIZE ..][0..m.CS_HASH_SIZE], .{});
    try t.expectEqualSlices(u8, expected, actual);
    try t.expectError(error.SlotOverflow, macho.patchDeltaExecutable(a, t.io, base, out, layout, &.{.{ .fn_id = 1, .code = compiled.asBytes() }}));
    if (native) {
        try harness.checkSignature(out);
        try harness.checkExit(&.{out}, 42);
        try harness.checkExit(&.{base}, 41);
    }
}

test "hardware floor signed Mach-O 4.4 MB" {
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const macho = @import("../../codegen/macho.zig");
    const io = std.testing.io;
    var module: @import("../../codegen/aarch64.zig").CompiledModule = .{ .code_words = 1_100_000 };
    defer module.deinit(std.testing.allocator);
    try module.fn_byte_offsets.append(std.testing.allocator, 0);
    try module.words.resize(std.testing.allocator, module.code_words);
    for (module.words.items, 0..) |*word, i| word.* = 0x52800000 | (@as(u32, @intCast(i % 65536)) << 5);
    module.words.items[module.code_words - 1] = 0xd65f03c0;
    const reference = try macho.emitExecutable(smp, &module, 0, "bench");
    defer smp.free(reference);
    // Digest of the entire fixture emitted by the original eight-worker signer.
    try std.testing.expectEqualStrings("8d1a54b69347e3fa8945910931c25e0de8994ed97d1adccb1d36830683a92828", &std.fmt.bytesToHex(@import("../../store/extents.zig").hash(reference), .lower));
    var samples: [if (builtin.mode == .fast) 31 else 1]u64 = undefined;
    for (&samples) |*ns| {
        const start = @import("../../store/store_tests/support.zig").now();
        const image = try macho.emitExecutable(smp, &module, 0, "bench");
        ns.* = @import("../../store/store_tests/support.zig").elapsed(start);
        defer smp.free(image);
        try std.testing.expectEqualSlices(u8, reference, image);
    }
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "bench", .data = reference });
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const path = try tmp.dir.realPathFileAlloc(io, "bench", arena.allocator());
    const result = try std.process.run(arena.allocator(), io, .{ .argv = &.{ "/usr/bin/codesign", "--verify", "--strict", path } });
    try std.testing.expectEqual(std.process.Child.Term{ .exited = 0 }, result.term);
    if (builtin.mode == .fast) {
        const ns: f64 = @floatFromInt(@import("../../store/store_tests/support.zig").median(&samples));
        std.debug.print("Mach-O {d} bytes median {d:.4} ms {d:.3} GB/s\n", .{ reference.len, ns / 1e6, @as(f64, @floatFromInt(reference.len)) / ns });
    }
}
