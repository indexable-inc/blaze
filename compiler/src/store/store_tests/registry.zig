const support = @import("support.zig");
const std = @import("std");
const gpa = std.testing.allocator;
const item_store = @import("../item_store.zig");
const extents = @import("../extents.zig");
const artifact_cache = @import("../artifact_cache.zig");

test "registry dep pack survives workspace GC and serves a cold second workspace" {
    const t = std.testing;
    var home = t.tmpDir(.{});
    defer home.cleanup();
    const key = registry.Key{ .crate_name = "serde", .version = "1.0.0", .source_blake3 = extents.hash("source"), .features_hash = extents.hash("std"), .target_triple = "aarch64-apple-darwin" };
    var digest: item_store.Hash = undefined;
    {
        var scope = try registry.Registry.open(gpa, t.io, home.dir);
        defer scope.close();
        try t.expect(try scope.get(key) == null);
        var entries = support.fixtures;
        entries[0] = .{ .item_name = "@blaze.inputs", .sig_hash = key.valId(), .export_slice = "\x00" };
        var wrong = key;
        wrong.features_hash = extents.hash("alloc");
        try t.expectError(error.DepPackChanged, scope.publish(gpa, wrong, entries[0..64]));
        var pack = try scope.publish(gpa, key, entries[0..64]);
        defer pack.deinit();
        digest = extents.hash(pack.owner.bytes);
        var local = artifact_cache.ArtifactCache{ .a = gpa, .io = t.io, .dir = try artifact_cache.ArtifactCache.openDir(t.io, home.dir) };
        defer local.dir.close(t.io);
        try local.put(.{ .crate_name = key.crate_name, .ver = key.version, .content_blake3 = key.source_blake3, .features_hash = key.features_hash }, pack.owner.bytes, false);
    }
    try home.dir.deleteTree(t.io, ".blaze/store/extents");
    var scope = try registry.Registry.open(gpa, t.io, home.dir);
    defer scope.close();
    const start = support.now();
    var hit = try scope.get(key) orelse return error.MissingPack;
    defer hit.deinit();
    std.debug.print("[bench:store] cold registry lookup {d} us\n", .{support.elapsed(start) / 1000});
    try t.expectEqual(digest, extents.hash(hit.owner.bytes));
    var changed = key;
    changed.target_triple = "x86_64-unknown-linux-gnu";
    try t.expect(try scope.get(changed) == null);
}

const registry = @import("../registry_store.zig");
const Workspace = @import("../../sema/workspace/mod.zig").Workspace;

test "registry BZDH maps expanded source, token and AST columns across atomic replacement" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const key: [32]u8 = @splat(12);
    var scope = try registry.Registry.open(gpa, t.io, tmp.dir);
    defer scope.close();
    const src =
        \\macro_rules! make { () => { pub fn generated() -> u32 { 42 } } }
        \\make!();
        \\#[repr(C)] #[derive(Clone, Copy)] pub struct Pair { a: u32, b: u32 }
        \\#[cfg(test)] fn only_in_tests() {}
    ;
    var ws = try Workspace.loadFromSource(gpa, "dep", src);
    defer ws.deinit(gpa);
    const fresh = ws.files.get(0);
    try t.expectEqual(0, fresh.ast.summary.error_count);
    try t.expect(std.mem.find(u8, fresh.src, "make!()") == null);
    try t.expect(fresh.ast.derive_flags.count() != 0);
    try scope.writeHeap(a, key, &ws, 0);
    var heap = try scope.openHeap(a, key, 27, .{}, true);
    defer heap.deinit();

    // A reader keeps its original inode even after another writer publishes.
    var next = try Workspace.loadFromSource(gpa, "dep", "fn replacement() {}");
    defer next.deinit(gpa);
    try scope.writeHeap(a, key, &next, 0);
    var replacement = try scope.openHeap(a, key, 1, .{}, false);
    defer replacement.deinit();
    try t.expectEqualStrings(next.files.get(0).src, replacement.files[0].row.src);
    try t.expectEqual(@import("../../cas.zig").zero_id, replacement.files[0].row.content_id);
    try t.expectEqual(1, heap.files.len);
    try t.expectEqualStrings(ws.interner.get(fresh.path), heap.files[0].path);
    const got = heap.files[0].row;
    try t.expectEqual(27, got.crate_id);
    try t.expectEqualStrings(fresh.src, got.src);
    try t.expectEqual(fresh.content_id, got.content_id);
    try t.expectEqual(fresh.lexed.invalid_count, got.lexed.invalid_count);
    try t.expectEqual(fresh.lexed.doc_comment_count, got.lexed.doc_comment_count);
    try t.expectEqual(fresh.lexed.tokens.len, got.lexed.tokens.len);
    for (0..fresh.lexed.tokens.len) |i| try t.expectEqualDeep(fresh.lexed.tokens.get(i), got.lexed.tokens.get(i));
    try t.expectEqualDeep(fresh.ast.summary, got.ast.summary);
    try t.expectEqual(fresh.ast.nodes.len, got.ast.nodes.len);
    for (0..fresh.ast.nodes.len) |i| try t.expectEqualDeep(fresh.ast.nodes.get(i), got.ast.nodes.get(i));
    try t.expectEqualSlices(u32, fresh.ast.extra_data.items, got.ast.extra_data.items);
    inline for (.{ "cfg_test_nodes", "reprs", "derive_flags" }) |field| {
        const expected = @field(fresh.ast, field);
        const actual = @field(got.ast, field);
        try t.expectEqual(expected.count(), actual.count());
        var it = expected.iterator();
        while (it.next()) |entry| try t.expectEqualDeep(entry.value_ptr.*, actual.get(entry.key_ptr.*) orelse return error.MissingMetadata);
    }
}

test "registry BZDH rejects wrong identity, damaged magic, changed payload and truncation" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const key: [32]u8 = @splat(5);
    var scope = try registry.Registry.open(gpa, t.io, tmp.dir);
    defer scope.close();
    var ws = try Workspace.loadFromSource(gpa, "dep", "pub struct A;");
    defer ws.deinit(gpa);
    try scope.writeHeap(a, key, &ws, 0);
    const path = registry.heapPath(key);
    const dir = scope.storage.dir;
    const bytes = try dir.readFileAlloc(t.io, &path, a, .limited(1024 * 1024));
    try t.expectEqualStrings("BZDH", bytes[0..4]);
    for ([_]usize{ 0, 40, bytes.len / 2, bytes.len - 1 }) |pos| {
        bytes[pos] ^= 1;
        try dir.writeFile(t.io, .{ .sub_path = &path, .data = bytes });
        try t.expectError(error.Corrupt, scope.openHeap(a, key, 0, .{}, true));
        bytes[pos] ^= 1;
    }
    try dir.writeFile(t.io, .{ .sub_path = &path, .data = bytes[0..4] });
    try t.expectError(error.Corrupt, scope.openHeap(a, key, 0, .{}, true));
}

test "registry parallel loader shares a multi-block module tree and honors opt-out" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest; // HOME injection needs PosixBlock.
    const t = std.testing;
    const loader = @import("../../sema/parallel_loader.zig");
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const home_env = try std.fmt.allocPrintSentinel(a, "HOME={s}", .{home}, 0);
    const root = try std.fs.path.join(a, &.{ home, "lib.rs" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "lib.rs", .data = "pub mod child;" });
    const child = try a.alloc(u8, registry.block_size * 2);
    @memset(child, ' ');
    const body = "pub fn answer() -> u32 {42}";
    @memcpy(child[0..body.len], body);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "child.rs", .data = child });
    const spec = loader.CrateLoadSpec{ .name = "test_dep", .root_path = root, .crate_id = 0, .cfg = .{}, .locked = &.{
        .name = "test-dep",
        .version = "1.0.0",
        .checksum = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        .source = "sparse+https://index.crates.io/",
    } };
    for (0..4) |i| {
        var ws = try Workspace.initEmpty(gpa, false);
        defer ws.deinit(gpa);
        const vars = [_:null]?[*:0]const u8{ home_env.ptr, if (i == 2) "BLAZE_NO_DEP_HEAP=1" else "BLAZE_NO_DEP_HEAP=0" };
        const opts = @import("../../sema/workspace/mod.zig").LoadOptions{ .environ = .{ .block = .{ .slice = &vars } }, .jobs = 3 };
        var input = spec;
        if (i == 3) input.cfg.features = &.{"different"};
        if (i >= 2) {
            try t.expectError(error.FileNotFound, loader.loadCratesParallel(gpa, t.io, &ws, opts, &.{input}));
            continue;
        }
        try loader.loadCratesParallel(gpa, t.io, &ws, opts, &.{input});
        try t.expectEqual(i, ws.dep_heaps.items.len);
        try t.expectEqual(i, ws.global_registry_hits);
        try t.expectError(error.FileNotFound, tmp.dir.statFile(t.io, ".blaze/cache/zig-v1/deps", .{}));
        try t.expectError(error.FileNotFound, tmp.dir.statFile(t.io, ".blaze/store/dep-heaps", .{}));
        try t.expectEqual(2, ws.files.len);
        const node = ws.files.get(0).ast.rootItems()[0];
        try t.expectEqual(@as(?u32, 1), ws.lookupModFile(0, node));
        try t.expectEqualStrings(child, ws.files.get(1).src);
        if (i == 0) {
            try tmp.dir.deleteFile(t.io, "lib.rs");
            try tmp.dir.deleteFile(t.io, "child.rs");
        }
    }
}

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
        const frame = try backend.compileFunction(a, scratch.allocator(), a, f, .native, null, &words, &calls, &pointers, &constants, &globals, &externs);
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
