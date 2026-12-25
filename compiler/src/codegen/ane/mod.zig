//! Core ML consumes the protobuf root model. model.mil is its readable sidecar.
const std = @import("std");
const builtin = @import("builtin");
const objc = @import("../gpu/msl.zig");
const Runtime = objc.Runtime;
const Obj = objc.Obj;
const Io = std.Io;
pub const mil = @import("mil.zig");
const log = std.log;

const manifest =
    \\{
    \\  "fileFormatVersion": "1.0.0",
    \\  "itemInfoEntries": {
    \\    "bbec6cea-b268-484d-935e-c990e95e464a": {
    \\      "author": "com.apple.CoreML",
    \\      "description": "CoreML Model Specification",
    \\      "name": "model.mlmodel",
    \\      "path": "com.apple.CoreML/model.mlmodel"
    \\    },
    \\    "8490d262-867d-48f6-bafb-cf9b322cff21": {
    \\      "author": "com.apple.CoreML",
    \\      "description": "CoreML Model Weights",
    \\      "name": "weights",
    \\      "path": "com.apple.CoreML/weights"
    \\    }
    \\  },
    \\  "rootModelIdentifier": "bbec6cea-b268-484d-935e-c990e95e464a"
    \\}
;

pub fn package(a: std.mem.Allocator, io: Io, path: []const u8, nodes: []const mil.Node, source: []const u8) !void {
    const data = try mil.encode(a, nodes);
    defer a.free(data);
    const cwd = Io.Dir.cwd();
    try cwd.createDir(io, path, .default_dir);
    errdefer cwd.deleteTree(io, path) catch |e| log.err("removing incomplete {s}: {s}", .{ path, @errorName(e) });
    var dir = try cwd.openDir(io, path, .{});
    defer dir.close(io);
    try dir.createDirPath(io, "Data/com.apple.CoreML/weights");
    try dir.writeFile(io, .{ .sub_path = "Data/com.apple.CoreML/model.mlmodel", .data = data });
    try dir.writeFile(io, .{ .sub_path = "model.mil", .data = source });
    try dir.writeFile(io, .{ .sub_path = "Manifest.json", .data = manifest });
}

fn class(r: Runtime, name: objc.Str) !Obj {
    return r.class(name) orelse error.CoreMLUnavailable;
}

fn alloc(r: Runtime, name: objc.Str) !Obj {
    return r.send(?Obj, try class(r, name), "alloc", .{}) orelse error.OutOfMemory;
}

fn failure(r: Runtime, err: ?Obj, stage: anyerror) anyerror {
    if (err) |e| {
        log.err("Core ML {s}: {s}", .{ @errorName(stage), r.utf8(r.send(Obj, e, "localizedDescription", .{})) });
    }
    return stage;
}

fn key(r: Runtime, i: usize) !Obj {
    var buf: [32]u8 = undefined;
    return r.string(try std.fmt.bufPrintSentinel(&buf, "v{d}", .{i}, 0));
}

fn dtype(n: mil.Node) isize {
    return if (n.dtype == .fp16) 65552 else 65568;
}

fn input(r: Runtime, dict: Obj, i: usize, n: mil.Node, data: []const f32) !void {
    const shape = r.send(Obj, try class(r, "NSMutableArray"), "array", .{});
    const number = try class(r, "NSNumber");
    for (n.shape) |dim| {
        const size = r.send(Obj, number, "numberWithUnsignedInt:", .{dim});
        r.send(void, shape, "addObject:", .{size});
    }
    var err: ?Obj = null;
    const arr = r.send(?Obj, try alloc(r, "MLMultiArray"), "initWithShape:dataType:error:", .{
        shape,
        dtype(n),
        &err,
    }) orelse return failure(
        r,
        err,
        error.CoreMLInputFailed,
    );
    defer r.release(arr);
    if (r.send(usize, arr, "count", .{}) != data.len) return error.InputShapeMismatch;
    const ptr = r.send(?Obj, arr, "dataPointer", .{}) orelse return error.CoreMLInputFailed;
    switch (n.dtype) {
        .fp32 => @memcpy(@as([*]f32, @ptrCast(@alignCast(ptr)))[0..data.len], data),
        .fp16 => for (@as([*]f16, @ptrCast(@alignCast(ptr)))[0..data.len], data) |*dst, src| {
            dst.* = @floatCast(src);
        },
    }
    const feature = r.send(Obj, try class(r, "MLFeatureValue"), "featureValueWithMultiArray:", .{arr});
    r.send(void, dict, "setObject:forKey:", .{ feature, try key(r, i) });
}

fn item(r: Runtime, array: Obj, i: usize) usize {
    const number = r.send(Obj, array, "objectAtIndex:", .{i});
    return r.send(usize, number, "unsignedIntegerValue", .{});
}

fn output(a: std.mem.Allocator, r: Runtime, arr: Obj, n: mil.Node) ![]f32 {
    const shape = r.send(Obj, arr, "shape", .{});
    const strides = r.send(Obj, arr, "strides", .{});
    if (r.send(usize, shape, "count", .{}) != 2 or r.send(isize, arr, "dataType", .{}) != dtype(n)) {
        return error.OutputTypeMismatch;
    }
    for (n.shape, 0..) |dim, i| if (item(r, shape, i) != dim) return error.OutputShapeMismatch;
    const ptr = r.send(?Obj, arr, "dataPointer", .{}) orelse return error.CoreMLOutputFailed;
    const row = item(r, strides, 0);
    const col = item(r, strides, 1);
    const data = try a.alloc(f32, @as(usize, n.shape[0]) * n.shape[1]);
    for (0..n.shape[0]) |y| {
        for (0..n.shape[1]) |x| {
            const offset = y * row + x * col;
            data[y * n.shape[1] + x] = switch (n.dtype) {
                .fp16 => @as([*]const f16, @ptrCast(@alignCast(ptr)))[offset],
                .fp32 => @as([*]const f32, @ptrCast(@alignCast(ptr)))[offset],
            };
        }
    }
    return data;
}

/// CPUAndNeuralEngine allows Core ML to schedule unsupported operations on CPU.
pub fn predict(
    a: std.mem.Allocator,
    io: Io,
    path: []const u8,
    nodes: []const mil.Node,
    inputs: []const []const f32,
) ![]f32 {
    if (comptime builtin.os.tag != .macos) return error.CoreMLUnavailable;
    if (nodes.len == 0) return error.EmptyProgram;
    const absolute = try Io.Dir.cwd().realPathFileAlloc(io, path, a);
    defer a.free(absolute);
    const r = Runtime.init() catch return error.CoreMLUnavailable;
    defer r.deinit();
    const framework = std.c.dlopen("/System/Library/Frameworks/CoreML.framework/CoreML", .{ .NOW = true }) orelse
        return error.CoreMLUnavailable;
    defer if (std.c.dlclose(framework) != 0) {
        log.err("dlclose CoreML failed", .{});
    };
    const pool = r.push();
    defer r.pop(pool);
    const version = extern struct { major: isize, minor: isize, patch: isize };
    const info = r.send(Obj, try class(r, "NSProcessInfo"), "processInfo", .{});
    if (!r.send(bool, info, "isOperatingSystemAtLeastVersion:", .{version{ .major = 13, .minor = 0, .patch = 0 }})) {
        return error.CoreMLUnavailable;
    }
    const cls = try class(r, "MLModel");
    const url = r.send(Obj, try class(r, "NSURL"), "fileURLWithPath:", .{try r.string(absolute.ptr)});
    var err: ?Obj = null;
    const compiled = r.send(?Obj, cls, "compileModelAtURL:error:", .{ url, &err }) orelse
        return failure(r, err, error.CoreMLCompileFailed);
    const tmp = r.utf8(r.send(Obj, compiled, "path", .{}));
    defer Io.Dir.cwd().deleteTree(io, tmp) catch |e| log.err("removing {s}: {s}", .{ tmp, @errorName(e) });
    const config = r.send(Obj, try class(r, "MLModelConfiguration"), "new", .{});
    defer r.release(config);
    r.send(void, config, "setComputeUnits:", .{@as(isize, 3)});
    const model = r.send(?Obj, cls, "modelWithContentsOfURL:configuration:error:", .{ compiled, config, &err }) orelse
        return failure(r, err, error.CoreMLLoadFailed);
    const dict = r.send(Obj, try class(r, "NSMutableDictionary"), "dictionary", .{});
    var count: usize = 0;
    for (nodes, 0..) |n, i| {
        if (n.op != .input) break;
        if (i >= inputs.len) return error.InputCountMismatch;
        try input(r, dict, i, n, inputs[i]);
        count += 1;
    }
    if (count != inputs.len) return error.InputCountMismatch;
    const provider = r.send(?Obj, try alloc(
        r,
        "MLDictionaryFeatureProvider",
    ), "initWithDictionary:error:", .{ dict, &err }) orelse return failure(
        r,
        err,
        error.CoreMLProviderFailed,
    );
    defer r.release(provider);
    const result = r.send(?Obj, model, "predictionFromFeatures:error:", .{ provider, &err }) orelse
        return failure(r, err, error.CoreMLPredictionFailed);
    const last = nodes.len - 1;
    const feature = r.send(?Obj, result, "featureValueForName:", .{try key(r, last)}) orelse
        return error.CoreMLMissingOutput;
    const arr = r.send(?Obj, feature, "multiArrayValue", .{}) orelse return error.CoreMLOutputFailed;
    return output(a, r, arr, nodes[last]);
}
