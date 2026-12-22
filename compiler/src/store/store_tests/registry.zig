const support = @import("support.zig");
const std = @import("std");
const gpa = std.testing.allocator;
const dep = @import("../dep_fn_cache.zig");
const jit_image = @import("../jit_image.zig");
const dep_config: dep.Config = .{ .dep_valid = @splat(1), .target = jit_image.target_tag, .opt_tier = 1 };
const mono_hash: [32]u8 = @splat(0);

/// Compile a chain of distinct functions, with a load from the pack's constant
/// data at the bottom. Keep the backend's unpatched words as an independent oracle.
fn compileChain(a: std.mem.Allocator, count: usize) ![]dep.Record {
    const ssa = @import("../../ir/ssa/mod.zig");
    const types = @import("../../codegen/aarch64/types.zig");
    const backend = @import("../../codegen/aarch64/function.zig");
    var module: ssa.Module = .{};
    try module.rodata.appendSlice(a, "BZFNdata");
    const records = try a.alloc(dep.Record, count);
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    for (records, 0..) |*record, i| {
        _ = scratch.reset(.retain_capacity);
        const path = try std.fmt.allocPrint(a, "dep::chain::f{d}", .{i});
        var b = try ssa.SsaBuilder.init(a, path, &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const value = if (i == 0)
            try b.load64(try b.strPtr(0, 8), 0)
        else
            try b.call(@intCast(i - 1), .u64, &.{});
        try b.ret(try b.add(value, try b.constU64(i + 1)));
        const id = try module.addFunction(a, try b.finish());
        const f = &module.functions.items[id];
        var words: std.ArrayList(u32) = .empty;
        var calls: std.ArrayList(types.CallPatch) = .empty;
        var pointers: std.ArrayList(types.FnAddrPatch) = .empty;
        var constants: std.ArrayList(types.RodataPatch) = .empty;
        var globals: std.ArrayList(types.GlobalPatch) = .empty;
        var externs: std.ArrayList(types.ExternPatch) = .empty;
        var landings: std.ArrayList(types.Landing) = .empty;
        const frame = try backend.compileFunction(a, scratch.allocator(), a, f, .native, .{}, null, &words, &calls, &pointers, &constants, &globals, &externs, &landings);
        record.* = .{
            .path = path,
            .mono = mono_hash,
            .rodata = if (i == 0) module.rodata.items else &.{},
            .entry = .{
                .compiled_key = dep_config.key(path, mono_hash),
                .summary = @import("../fn_summary.zig").summarize(&module, f, words.items),
                .frame_size = frame,
                .words = words.items,
                .calls = calls.items,
                .pointers = pointers.items,
                .constants = constants.items,
                .global_patches = globals.items,
                .extern_patches = externs.items,
            },
        };
    }
    return records;
}

test "BZFN mmap and relocate 256 compiled ARM64 bodies" {
    const t = std.testing;
    const enc = @import("../../codegen/aarch64/enc.zig");
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const store: dep.Store = .{ .io = t.io, .dir = tmp.dir };
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const records = try compileChain(a, 256);
    try store.save(a, dep_config, records);
    var pack = (try store.load(a, dep_config)) orelse return error.MissingPack;
    defer pack.deinit();
    const image = try pack.splice(a);
    const offsets = image.fn_byte_offsets.items;
    try t.expectEqual(records.len, offsets.len);
    try t.expectEqualStrings("BZFNdata", std.mem.sliceAsBytes(image.words.items[image.code_words..])[0..8]);
    for (records, 0..) |record, i| {
        const hit = pack.lookup(record.path, mono_hash) orelse return error.MissingFunction;
        try t.expectEqual(i, hit.index());
        try t.expectEqualDeep(record.entry, hit.entry());
        // The standalone Tier-1 encoding must occur verbatim in the pack,
        // with instruction storage borrowed directly from that same record.
        const raw = try jit_image.encodeFn(a, record.entry);
        const offset = @intFromPtr(hit.entry().words.ptr) - @intFromPtr(pack.map.memory.ptr) - jit_image.wordOffset(record.entry.target_tag);
        try t.expectEqualSlices(u8, raw, pack.map.memory[offset..][0..raw.len]);
        try t.expectEqual(record.entry.frame_size, image.fn_frame_sizes.items[i]);
        const base = offsets[i] / 4;
        const expected = try a.dupe(u32, record.entry.words);
        if (i == 0) {
            try t.expectEqual(1, record.entry.constants.len);
            const p = record.entry.constants[0];
            const target = image.code_words * 4;
            expected[p.word_idx] = enc.adrp(p.rd, @intCast(target / 4096 - (base + p.word_idx) / 1024));
            expected[p.word_idx + 1] = enc.addImm(p.rd, p.rd, @truncate(target), false);
        } else {
            try t.expectEqual(1, record.entry.calls.len);
            const p = record.entry.calls[0];
            expected[p.word_idx] = enc.bl(@intCast(@as(i64, offsets[i - 1] / 4) - (base + p.word_idx)));
        }
        try t.expectEqualSlices(u32, expected, image.words.items[base..][0..expected.len]);
    }
    try t.expect(pack.lookup(records[0].path, @splat(7)) == null);
}

test "BZFN source, target, tier, path and mono identity and single-bit corruption" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const store: dep.Store = .{ .io = t.io, .dir = tmp.dir };
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const records = try compileChain(a, 2);
    try store.save(a, dep_config, records);
    const path = records[0].path;
    const key = records[0].entry.compiled_key;
    var source = dep_config;
    source.dep_valid[31] ^= 1;
    var target = dep_config;
    target.target = "aarch64-linux-gnu";
    var tier = dep_config;
    tier.opt_tier = 0;
    for ([_]dep.Config{ source, target, tier }) |changed| {
        try t.expect(!std.mem.eql(u8, &key, &changed.key(path, mono_hash)));
        try t.expect(try store.load(a, changed) == null);
    }
    try t.expect(!std.mem.eql(u8, &key, &dep_config.key(records[1].path, mono_hash)));
    try t.expect(!std.mem.eql(u8, &key, &dep_config.key(path, @splat(1))));
    const name = dep.filename(dep_config.dep_valid);
    const bytes = try tmp.dir.readFileAlloc(t.io, &name, a, .limited(1 << 20));
    const code = std.mem.sliceAsBytes(records[1].entry.words);
    const at = std.mem.indexOf(u8, bytes, code) orelse return error.MissingCode;
    for ([_]usize{ 0, at, bytes.len - 1 }) |index| {
        bytes[index] ^= 1;
        try tmp.dir.writeFile(t.io, .{ .sub_path = &name, .data = bytes });
        try t.expectError(error.Corrupt, store.load(a, dep_config));
        bytes[index] ^= 1;
    }
}

test "BZFN warm mmap verification and splice throughput for 1000 ARM64 functions" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const store: dep.Store = .{ .io = std.testing.io, .dir = tmp.dir };
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const records = try compileChain(arena.allocator(), 1000);
    try store.save(arena.allocator(), dep_config, records);
    var warm = std.heap.ArenaAllocator.init(gpa);
    defer warm.deinit();
    var samples: [9]u64 = undefined;
    for (&samples) |*ns| {
        _ = warm.reset(.retain_capacity);
        const start = support.now();
        var pack = (try store.load(warm.allocator(), dep_config)) orelse return error.MissingPack;
        defer pack.deinit();
        const image = try pack.splice(warm.allocator());
        ns.* = support.elapsed(start);
        try std.testing.expectEqual(records.len, image.fn_byte_offsets.items.len);
        std.mem.doNotOptimizeAway(image.words.items);
    }
    const ns = support.median(&samples);
    std.debug.print("BZFN warm mmap + verify + splice 1000 functions median {d:.3} ms ({d} functions/s)\n", .{ support.sliceMillis(ns), 1_000_000_000_000 / @max(ns, 1) });
}
