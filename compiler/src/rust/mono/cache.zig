//! Persist only native leaves which read no other symbol or data. The store
//! verifies code, frame size and clobbers and the emitter relocates callers
//! against the current module's indices, even when definitions have moved.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const dep = @import("../../store/dep_fn_cache.zig");
const summary = @import("../../store/fn_summary.zig");
const artifact = @import("../../store/artifact_cache.zig");
const arm = @import("../../codegen/aarch64/module.zig");
const Image = @import("../../codegen/aarch64/types.zig").CompiledModule;
const A = std.mem.Allocator;

// Build.consider hashes the physical signature and every SSA column. Include
// the remaining function metadata in the shard key. Bucket by code shape so
// a small edit doesn't republish a single pack containing every cached leaf.
fn shard(f: *const ssa.Function) summary.FnValId {
    var key: summary.FnValId = @splat(0);
    key[0] = @bitCast(f.attrs);
    std.mem.writeInt(u32, key[1..5], f.param_noalias_mask, .little);
    key[5] = @backingInt(f.ret_type);
    key[6] = f.param_count;
    key[7] = @truncate(f.insts.len);
    return key;
}

pub fn compile(a: A, io: std.Io, home: []const u8, module: *const ssa.Module, hits: *usize) !Image {
    const compiler = summary.compiledKey(try artifact.compilerId(io), &.{}, 0, "rust.mono.aarch64-macos.native.v1");
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var cache: dep.Build = .{
        .store = .{ .io = io, .dir = try dep.openDir(io, home) },
        .compiler = compiler,
        .arena = scratch,
        .tier = 0,
    };
    defer cache.deinit();

    // BZFN uses a nonempty path for lookup and capture. Spelling and dense
    // definition numbers are not inputs to emission of relocation-free code.
    var view = module.*;
    view.functions = try module.functions.clone(scratch);
    try cache.prepare(view.functions.items.len);
    for (view.functions.items, 0..) |*f, i| {
        f.name = "rust.mono";
        try cache.consider(shard(f), &view, i);
    }
    const image = try arm.compileWithDeps(a, &view, &cache);
    hits.* = cache.count;
    return image;
}

test "rust.mono native leaves survive renaming and reordering but invalidate on body or metadata changes" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var storage = std.heap.ArenaAllocator.init(t.allocator);
    defer storage.deinit();
    const a = storage.allocator();
    const home = try dir.dir.realPathFileAlloc(t.io, ".", a);
    const Case = struct {
        value: u64 = 7,
        name: []const u8 = "",
        cold: bool = false,
        first: bool = true,
        hits: usize,
    };
    for ([_]Case{
        .{ .hits = 0 },
        .{ .hits = 1, .first = false, .name = "other" },
        .{ .hits = 0, .value = 8 },
        .{ .hits = 0, .cold = true },
        .{ .hits = 1 },
    }) |case| {
        var m: ssa.Module = .{};
        var leaf = try ssa.SsaBuilder.init(a, case.name, &.{}, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.ret(try leaf.constU64(case.value));
        var f = try leaf.finish();
        f.attrs.cold = case.cold;
        const id: ssa.FnId = @intFromBool(!case.first);
        var caller = try ssa.SsaBuilder.init(a, "caller", &.{}, .u64);
        defer caller.deinit();
        caller.switchToBlock(try caller.createBlock());
        try caller.ret(try caller.call(id, .u64, &.{}));
        if (case.first) _ = try m.addFunction(a, f);
        _ = try m.addFunction(a, try caller.finish());
        if (!case.first) _ = try m.addFunction(a, f);
        const expected = try arm.compileModule(a, &m, .native);
        var hits: usize = 0;
        const actual = try compile(a, t.io, home, &m, &hits);
        try t.expectEqual(case.hits, hits);
        try t.expectEqualStrings(case.name, m.functions.items[id].name);
        try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
    }
}
