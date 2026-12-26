//! Portable blobs use ArtifactCache's verified extents. Metal opens its own
//! binary format by URL, so publish that format directly under the same ValId.
const std = @import("std");
const dense = @import("../../store/dense.zig");
const builtin = @import("builtin");
const artifacts = @import("../../store/artifact_cache.zig");
const hash = @import("../../store/extents.zig").hash;
const msl = @import("msl.zig");
const Obj = msl.Obj;
const Runtime = msl.Runtime;
const Io = std.Io;
const Bytes = []const u8;
const Allocator = std.mem.Allocator;
const fmt = std.fmt;
const testing = std.testing;
const apple = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;

/// Canonical input is the deterministic lowering of the verified SSA,
/// including any backend changes that affect the generated program.
pub fn blobKey(canonical: Bytes, entry: Bytes, arch: Bytes, device: Bytes) artifacts.Key {
    return .{
        .crate_name = "blaze.gpu.v1",
        .ver = entry,
        .content_blake3 = hash(canonical),
        .features_hash = hash(&(hash(arch) ++ hash(device))),
    };
}

// The virtual Metal device runs compute kernels but cannot serialize them.
fn supportsArchives(r: Runtime, dev: Obj) bool {
    return std.mem.find(u8, r.utf8(r.send(Obj, dev, "name", .{})), "Paravirtual") == null;
}

pub fn pipeline(a: Allocator, io: Io, r: Runtime, dev: Obj, source: Bytes, name: Bytes) !Obj {
    if (!apple) return error.UnsupportedPlatform;
    const home = @import("../../fast/os_fast.zig").lookupEnv(.empty, "HOME") orelse return error.NoHome;
    if (!std.fs.path.isAbsolute(home)) return error.InvalidHome;
    const root = try std.fs.path.join(a, &.{ home, ".blaze/store/gpu" });
    defer a.free(root);
    try Io.Dir.cwd().createDirPath(io, root);
    return (try load(a, io, r, dev, source, name, root)).state;
}

fn new(r: Runtime, cls: msl.Str) !Obj {
    return r.send(?Obj, r.class(cls) orelse return error.MissingMetalClass, "new", .{}) orelse error.MetalAllocation;
}

fn url(r: Runtime, path: msl.Str) !Obj {
    return r.send(
        ?Obj,
        r.class("NSURL") orelse return error.MissingNSURL,
        "fileURLWithPath:",
        .{try r.string(path)},
    ) orelse error.InvalidURL;
}

const Loaded = struct { state: Obj, hit: bool };

fn archivePath(a: Allocator, r: Runtime, dev: Obj, source: Bytes, name: Bytes, root: Bytes) ![:0]u8 {
    const device = r.utf8(r.send(Obj, dev, "name", .{}));
    const info = r.send(Obj, r.class("NSProcessInfo") orelse return error.NoProcessInfo, "processInfo", .{});
    const version = r.utf8(r.send(Obj, info, "operatingSystemVersionString", .{}));
    const target = hash(&(hash("metal-aarch64") ++ hash(version)));
    const key = blobKey(source, name, &target, device);
    return fmt.allocPrintSentinel(a, "{s}/{s}.metallib", .{ root, fmt.bytesToHex(key.valId(), .lower) }, 0);
}

fn load(a: Allocator, io: Io, r: Runtime, dev: Obj, source: Bytes, name: Bytes, root: Bytes) !Loaded {
    if (std.mem.indexOfScalar(u8, source, 0) != null or std.mem.indexOfScalar(u8, name, 0) != null) {
        return error.InvalidMetalSource;
    }
    const pool = r.push();
    defer r.pop(pool);
    var err: ?Obj = null;
    // Even an archive hit requires the function for descriptor matching.
    // Include this source-library lookup in the end-to-end warm measurement.
    const src = try a.dupeSentinel(u8, source, 0);
    defer a.free(src);
    const entry = try a.dupeSentinel(u8, name, 0);
    defer a.free(entry);
    const lib = r.send(?Obj, dev, "newLibraryWithSource:options:error:", .{
        try r.string(src.ptr),
        @as(?Obj, null),
        &err,
    }) orelse return r.failure(err);
    defer r.release(lib);
    const func = r.send(?Obj, lib, "newFunctionWithName:", .{try r.string(entry.ptr)}) orelse
        return error.MissingFunction;
    defer r.release(func);
    const compute = try new(r, "MTLComputePipelineDescriptor");
    defer r.release(compute);
    r.send(void, compute, "setComputeFunction:", .{func});
    if (!supportsArchives(r, dev)) {
        const state = r.send(?Obj, dev, "newComputePipelineStateWithFunction:error:", .{ func, &err }) orelse
            return r.failure(err);
        return .{ .state = state, .hit = false };
    }
    const path = try archivePath(a, r, dev, source, name, root);
    defer a.free(path);
    const exists = if (Io.Dir.cwd().statFile(io, path, .{ .follow_symlinks = false })) |stat| blk: {
        if (stat.kind != .file or stat.size == 0) return error.InvalidArchive;
        break :blk true;
    } else |stat_err| switch (stat_err) {
        error.FileNotFound => false,
        else => return stat_err,
    };
    if (exists) {
        const prior = try openArchive(r, dev, path.ptr);
        defer r.release(prior);
        if (try pipelineState(r, dev, compute, prior, .probe)) |state| return .{ .state = state, .hit = true };
    }
    // A readable archive can lack this pipeline. Rebuild in a fresh archive
    // and publish only after Metal accepts the pipeline for this device.
    const archive = try openArchive(r, dev, null);
    defer r.release(archive);
    if (!r.send(bool, archive, "addComputePipelineFunctionsWithDescriptor:error:", .{ compute, &err })) {
        return r.failure(err);
    }
    const state = try pipelineState(r, dev, compute, archive, .compile);
    errdefer r.release(state);
    var nonce: [16]u8 = undefined;
    io.random(&nonce);
    const tmp = try fmt.allocPrintSentinel(a, "{s}/{s}.tmp", .{ root, fmt.bytesToHex(nonce, .lower) }, 0);
    defer a.free(tmp);
    errdefer Io.Dir.cwd().deleteFile(io, tmp) catch |e| std.log.warn("archive cleanup: {s}", .{@errorName(e)});
    if (!r.send(bool, archive, "serializeToURL:error:", .{ try url(r, tmp.ptr), &err })) return r.failure(err);
    try Io.Dir.renameAbsolute(tmp, path, io);
    return .{ .state = state, .hit = false };
}

fn openArchive(r: Runtime, dev: Obj, path: ?msl.Str) !Obj {
    const descriptor = try new(r, "MTLBinaryArchiveDescriptor");
    defer r.release(descriptor);
    if (path) |p| r.send(void, descriptor, "setUrl:", .{try url(r, p)});
    var err: ?Obj = null;
    return r.send(?Obj, dev, "newBinaryArchiveWithDescriptor:error:", .{ descriptor, &err }) orelse
        return r.failure(err);
}

fn pipelineState(
    r: Runtime,
    dev: Obj,
    compute: Obj,
    archive: Obj,
    comptime mode: enum { probe, compile },
) !(if (mode == .probe) ?Obj else Obj) {
    const list = r.send(Obj, r.class("NSArray") orelse return error.NoNSArray, "arrayWithObject:", .{archive});
    r.send(void, compute, "setBinaryArchives:", .{list});
    defer r.send(void, compute, "setBinaryArchives:", .{@as(?Obj, null)});
    // MTLPipelineOptionFailOnBinaryArchiveMiss distinguishes a genuine hit
    // from Metal compiling on demand. Only require it on the lookup path.
    const options: usize = if (mode == .probe) 1 << 2 else 0;
    var err: ?Obj = null;
    const state = r.send(?Obj, dev, "newComputePipelineStateWithDescriptor:options:reflection:error:", .{
        compute,
        options,
        @as(?Obj, null),
        &err,
    });
    if (mode == .probe) return state;
    return state orelse r.failure(err);
}

pub fn benchmark() !void {
    const a = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const cache: artifacts.ArtifactCache = .{ .a = a, .io = io, .dir = tmp.dir };
    const k = blobKey("source", "f", "sm_80", "device");
    try cache.put(k, "blob", false);
    var hit = (try cache.get(k)) orelse return error.MissingBlob;
    defer hit.deinit();
    try testing.expectEqualStrings("blob", hit.bytes);
    for ([_]artifacts.Key{
        blobKey("other", "f", "sm_80", "device"),
        blobKey("source", "g", "sm_80", "device"),
        blobKey("source", "f", "sm_90", "device"),
        blobKey("source", "f", "sm_80", "other"),
    }) |miss| {
        try testing.expect(try cache.get(miss) == null);
    }
    if (!apple) return;
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    defer a.free(root);
    const r = try Runtime.init();
    defer r.deinit();
    const pool = r.push();
    defer r.pop(pool);
    const dev = r.create() orelse return error.MetalUnavailable;
    defer r.release(dev);
    // A virtual machine's GPU sometimes reports that a pipeline cannot be archived at all.
    if (!supportsArchives(r, dev)) return error.SkipZigTest;
    // Fresh entry point avoids accidentally timing Metal's system cache twice.
    var nonce: [8]u8 = undefined;
    io.random(&nonce);
    const entry = "probe" ++ fmt.bytesToHex(nonce, .lower);
    const source = "#include <metal_stdlib>\nusing namespace metal; kernel void " ++
        entry ++
        "(device uint *x [[buffer(0)]], uint i [[thread_position_in_grid]]) { x[i] = 3u*i; }";
    const start = Io.Clock.awake.now(io);
    const cold = try load(a, io, r, dev, source, entry, root);
    const mid = Io.Clock.awake.now(io);
    r.release(cold.state);
    try testing.expect(!cold.hit);
    const restart = Io.Clock.awake.now(io);
    const warm = try load(a, io, r, dev, source, entry, root);
    const end = Io.Clock.awake.now(io);
    defer r.release(warm.state);
    try testing.expect(warm.hit);
    std.debug.print("Metal cold_compile_us={d} warm_archive_us={d}\n", .{
        start.durationTo(mid).toMicroseconds(),
        restart.durationTo(end).toMicroseconds(),
    });

    // A valid file with a different function is a miss. Use a fresh entry
    // so even Metal's own cache has never seen the requested pipeline.
    const other = entry ++ "next";
    const changed = "#include <metal_stdlib>\nusing namespace metal; kernel void " ++
        other ++
        "(device uint *x [[buffer(0)]], uint i [[thread_position_in_grid]]) { x[i] = 5u*i; }";
    const from = try archivePath(a, r, dev, source, entry, root);
    defer a.free(from);
    const to = try archivePath(a, r, dev, changed, other, root);
    defer a.free(to);
    try Io.Dir.renameAbsolute(from, to, io);
    const rebuilt = try load(a, io, r, dev, changed, other, root);
    defer r.release(rebuilt.state);
    try testing.expect(!rebuilt.hit);
    const reused = try load(a, io, r, dev, changed, other, root);
    defer r.release(reused.state);
    try testing.expect(reused.hit);
}

const gpu = @import("mod.zig");
const ssa = @import("../../ir/ssa/mod.zig");

/// Hash exact columns, never struct padding, spare capacity, or host pointers.
/// Each variable-size field contributes a fixed-size digest.
fn canonicalId(f: *const ssa.Function) [32]u8 {
    var h = std.crypto.hash.Blake3.init(.{});
    h.update(&hash(dense.bytes(f.param_types[0..f.param_count])));
    h.update(&.{@backingInt(f.ret_type)});
    inline for (.{ .op, .ty, .lhs, .rhs, .aux }) |field| h.update(&hash(dense.bytes(f.insts.items(field))));
    inline for (.{ f.blocks.items, f.block_preds.items, f.phi_incomings.items, f.call_args.items }) |column| {
        comptime std.debug.assert(@sizeOf(ssa.BlockInfo) == 16 and @sizeOf(ssa.PhiIncoming) == 8);
        h.update(&hash(dense.bytes(column)));
    }
    var id: [32]u8 = undefined;
    h.final(&id);
    return id;
}

/// Portable targets are device-independent. Their target profiles (including
/// PTX architecture) are encoded by the emitter. Bind the cache to its bytes.
pub fn cachedEmit(a: Allocator, io: Io, f: *const ssa.Function, target: gpu.GpuTarget) ![]u8 {
    if (target == .metal_msl) return gpu.emitKernel(a, f, target);
    try gpu.verifyGpuSafe(f);
    const home = @import("../../fast/os_fast.zig").lookupEnv(.empty, "HOME") orelse return error.NoHome;
    const parent = try Io.Dir.openDirAbsolute(io, home, .{});
    defer parent.close(io);
    const dir = try parent.createDirPathOpen(io, ".blaze/store/gpu/extents", .{});
    defer dir.close(io);
    const cache: artifacts.ArtifactCache = .{ .a = a, .io = io, .dir = dir };
    const emitter: Bytes = switch (target) {
        .metal_msl => unreachable,
        .nvidia_ptx => @embedFile("ptx.zig"),
        .spirv, .wgsl => @embedFile("wgsl_spirv.zig"),
    };
    const profile = hash(&(hash(@embedFile("mod.zig")) ++ hash(ssa.source_bytes) ++ hash(emitter)));
    const key = blobKey(&canonicalId(f), f.name, @tagName(target), &profile);
    if (try cache.get(key)) |found| {
        var hit = found;
        defer hit.deinit();
        return a.dupe(u8, hit.bytes);
    }
    const bytes = try gpu.emitKernel(a, f, target);
    errdefer a.free(bytes);
    try cache.put(key, bytes, false);
    return bytes;
}
