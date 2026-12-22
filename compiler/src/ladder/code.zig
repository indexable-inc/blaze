//! zig build ladder -- src/rust/mono --rung=run
const std = @import("std");
const host = @import("builtin");
const mono = @import("../rust/mono/mod.zig");
const arm = @import("../codegen/aarch64.zig");
const jit = @import("../codegen/jit.zig");
const work = @import("../fast/work_pool.zig");
const ladder = @import("mod.zig");
const now = @import("../accel/platform.zig").now;
const A = std.mem.Allocator;
const S = []const u8;
const Io = std.Io;
const supported = host.cpu.arch == .aarch64 and host.os.tag == .macos;
const flag = "--mono-fixture-worker";

const fixtures = [_]struct { file: S, source: S }{
    .{ .file = "entry.rs", .source = mono.fixture },
    .{ .file = "reduced.rs", .source = mono.reduced },
};

pub fn worker(a: A, file: S) !u8 {
    const source = for (fixtures) |sample| {
        if (std.mem.eql(u8, sample.file, file)) break sample.source;
    } else return error.UnknownFixture;
    if (!supported) return error.GapNativeTarget;
    var product: mono.Product = .{};
    try mono.single(a, source, null, &product);
    var image = try arm.compileModule(a, &product.module, .native);
    defer image.deinit(a);
    var code = try jit.JitArena.loadNamed(a, &image, &product.module);
    defer code.deinit();
    const entry = try code.getFn(*const fn () callconv(.c) i32, 0);
    return @truncate(@as(u32, @bitCast(entry())));
}

pub fn native(a: A, io: Io, args: []const S, w: *Io.Writer) !u8 {
    if (!supported) return error.GapNativeTarget;
    if (args.len != 3 or !std.mem.eql(u8, args[1], "-o")) return error.ExpectedSourceAndOutput;
    const src = try Io.Dir.cwd().readFileAlloc(io, args[0], a, .limited(64 << 20));
    const start = now();
    var out: mono.Product = .{};
    mono.single(a, src, null, &out) catch |err| {
        if (out.constant != @import("../rust/ids.zig").Def.none) try w.print("constant {d} used by ", .{out.constant.index});
        if (out.at != @import("../rust/ids.zig").Def.none) try w.print("definition {d}: ", .{out.at.index});
        try w.print("{s}\n", .{out.fault orelse @errorName(err)});
        return 1;
    };
    var image = try arm.compileModule(a, &out.module, .native);
    defer image.deinit(a);
    var stats: Stats = .{};
    stats.add(out, start);
    try @import("../codegen/macho.zig").writeExecutableFile(a, io, args[2], &image, 0, "entry");
    try stats.print(w);
    return 0;
}

const Stats = struct {
    count: u64 = 0,
    bytes: u64 = 0,
    chain: u32 = 0,
    ns: u64 = 0,
    fn add(s: *Stats, p: mono.Product, start: u64) void {
        s.count += p.module.functions.items.len;
        s.bytes += p.bytes;
        s.chain = @max(s.chain, p.chain);
        s.ns += now() - start;
    }
    fn print(s: Stats, w: *Io.Writer) !void {
        try w.print("{d} instances, {d:.0} instances/s, longest demand chain {d}, {d:.2} MB/s (successful inputs)\n", .{ s.count, ladder.rate(s.count, s.ns) * 1000000, s.chain, ladder.rate(s.bytes, s.ns) });
    }
};

pub fn run(a: A, io: Io, roots: []const S, opts: ladder.Options, w: *Io.Writer) !u8 {
    if (!supported) return error.GapNativeTarget;
    const lease = if (opts.jobs == 1) null else try work.acquirePool(io, opts.jobs);
    defer if (lease) |l| l.release();
    const pool = if (lease) |l| l.pool else null;
    var stats: Stats = .{};
    if (opts.rung == .run) {
        if (roots.len != 1) return error.GapConfinedRunner;
        for (fixtures) |sample| {
            const path = try std.fs.path.join(a, &.{ roots[0], sample.file });
            const src = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(sample.source.len + 1)) catch |err| switch (err) {
                error.FileNotFound, error.StreamTooLong => return error.GapConfinedRunner,
                else => return err,
            };
            if (!std.mem.eql(u8, src, sample.source)) return error.GapConfinedRunner;
            const start = now();
            var product: mono.Product = .{};
            try mono.single(a, sample.source, pool, &product);
            var image = try arm.compileModule(a, &product.module, .native);
            defer image.deinit(a);
            stats.add(product, start);
            try mono.runner.compare(a, io, sample.source, &.{ try std.process.executablePathAlloc(io, a), flag, sample.file }, &image);
            try w.print("run: {s} JIT and executable match rustc\n", .{sample.file});
        }
        try stats.print(w);
        return 0;
    }
    // The library and the corpus are scored through the one loader in names.zig; this rung is not in it yet.
    return error.GapCodeScore;
}

pub fn isWorker(args: []const S) bool {
    return args.len == 2 and std.mem.eql(u8, args[0], flag);
}
