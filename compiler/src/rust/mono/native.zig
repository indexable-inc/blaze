//! Machine code of a module, and the program of a crate's tests.
const std = @import("std");
const A = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const dep = @import("../../codegen/dep_fn_cache.zig");
const summary = @import("../../codegen/fn_summary.zig");
const artifact = @import("../../store/artifact_cache.zig");
const arm = @import("../../codegen/aarch64/module.zig");
const types = @import("../../codegen/aarch64/types.zig");
const executable = @import("../../codegen/executable.zig");
const Image = executable.Image;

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

/// `hits` counts functions that an earlier build left in the store. Only arm64 has one.
pub fn compile(a: A, io: std.Io, home: []const u8, target: executable.Target, module: *const ssa.Module, hits: *usize) !Image {
    return switch (target) {
        .aarch64_macos => .{ .aarch64_macos = try leaves(a, io, home, .native, target.features(), module, hits) },
        .aarch64_linux => .{ .aarch64_linux = try leaves(a, io, home, .linux, target.features(), module, hits) },
        .x86_64_linux => .{ .x86_64_linux = try @import("../../codegen/x86_64.zig").compileModule(a, module, .native) },
    };
}

fn leaves(a: A, io: std.Io, home: []const u8, mode: types.CodegenMode, cpu: types.CpuFeatures, module: *const ssa.Module, hits: *usize) !types.CompiledModule {
    const compiler = summary.depKey(try artifact.compilerId(io), "rust.mono.aarch64.v1", @splat(0), "", 0);
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var cache: dep.Build = .{
        .store = .{ .io = io, .dir = try dep.openDir(io, home) },
        .compiler = compiler,
        .mode = mode,
        .cpu = cpu,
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
        const expected = try arm.compileModule(a, &m, .native, executable.Target.aarch64_macos.features());
        var hits: usize = 0;
        const actual = (try compile(a, t.io, home, .aarch64_macos, &m, &hits)).aarch64_macos;
        try t.expectEqual(case.hits, hits);
        try t.expectEqualStrings(case.name, m.functions.items[id].name);
        try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
    }
}

const work = @import("../../fast/work_pool.zig");

pub fn tests(self: anytype, root: anytype, workers: ?*work.WorkPool) !void {
    const has = @import("../items/data.zig").hasAttribute;
    const T = @import("../types/ty.zig").Term;
    var entries: std.ArrayList(ssa.FnId) = .empty;
    for (root.builtins.tests.items) |case| {
        if (case.kind != .unit) return error.GapCustomTest;
        const d = root.owners.get(case.place) orelse return error.MissingTestDefinition;
        self.out.at = d;
        if (self.q.kind(d) != .fn_ or (try self.q.generics(d)).count() != 0) return error.InvalidTest;
        if (has(self.q, d, "should_panic")) return error.GapExpectedPanic;
        const signature = try self.q.signature(d);
        const sig = self.ts.get(signature.sig).sig;
        const params = self.ts.items(sig.tys);
        if (signature.is_async or sig.flags.is_unsafe or sig.flags.variadic or sig.abi != .empty or params.len != 1 or params[0].term() != T.unit) return error.GapTestSignature;
        const key = try self.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } });
        try self.demand(key, 1);
        if (!has(self.q, d, "ignore")) try entries.append(self.a, self.ids.get(key).?.id);
    }
    if (self.jobs.items.len == 0) return error.NoTestRoots;
    try self.finish(workers);
    var b = try ssa.SsaBuilder.init(self.a, "", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try self.sections.enter(self, &b, try b.param(0), try b.param(1));
    for (entries.items) |id| _ = try b.call(id, .void, &.{});
    try b.ret(try b.constU64(0));
    self.out.entry = try self.out.module.addFunction(self.a, try b.finish());
}
