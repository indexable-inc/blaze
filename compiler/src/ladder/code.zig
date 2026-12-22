//! zig build ladder -- src/rust/mono --rung=run
const std = @import("std");
const host = @import("builtin");
const mono = @import("../rust/mono/mod.zig");
const compile = @import("../rust/compile.zig");
const names = @import("names.zig");
const ledger = @import("ledger.zig");
const Keys = @import("keys.zig").Keys;
const Spent = @import("keys.zig").Spent;
const library = @import("../project/library.zig");
const packages = @import("packages.zig");
const oracle = @import("oracle.zig");
const commands = @import("../project/commands.zig");
const Image = @import("../codegen/executable.zig").Image;
const arm = @import("../codegen/aarch64.zig");
const jit = @import("../codegen/jit.zig");
const work = @import("../fast/work_pool.zig");
const ladder = @import("mod.zig");
const now = @import("../accel/platform.zig").now;
const A = std.mem.Allocator;
const S = []const u8;
const Io = std.Io;
const Def = @import("../rust/ids.zig").Def;
const programs = @import("../rust/mono/programs.zig");
const supported = host.cpu.arch == .aarch64 and host.os.tag == .macos;
/// The target that the library is built for.
const library_cfg = @import("../rust/names/cfg.zig").appleSilicon;
const flag = "--mono-fixture-worker";

const fixtures = [_]struct { file: S, source: S }{
    .{ .file = "entry.rs", .source = mono.fixture },
    .{ .file = "foreign.rs", .source = mono.foreign_fixture },
    .{ .file = "mutable.rs", .source = mono.mutable_fixture },
    .{ .file = "closure.rs", .source = mono.closure_fixture },
    .{ .file = "bounds.rs", .source = mono.bounds_fixture },
    .{ .file = "virtual.rs", .source = mono.virtual_fixture },
    .{ .file = "start.rs", .source = mono.start_fixture },
    .{ .file = "reduced.rs", .source = mono.reduced },
    .{ .file = "iterator.rs", .source = mono.iterator_fixture },
    .{ .file = "intrinsics.rs", .source = mono.intrinsic_fixture },
};

pub fn worker(a: A, file: S) !u8 {
    if (!supported) return error.GapNativeTarget;
    var product: mono.Product = .{};
    const source = for (fixtures) |sample| {
        if (std.mem.eql(u8, sample.file, file)) break sample.source;
    } else return error.UnknownFixture;
    try compile.single(a, source, null, &product);
    var image = try arm.compileModule(a, &product.module, .native, .native());
    defer image.deinit(a);
    var code = try jit.JitArena.loadNamed(a, &image, &product.module);
    defer code.deinit();
    if (product.entry != 0) {
        const start = try code.getFn(*const fn (i32, [*]const ?[*:0]const u8) callconv(.c) i32, product.entry);
        const argv = [_]?[*:0]const u8{ "fixture", null };
        return @truncate(@as(u32, @bitCast(start(1, &argv))));
    }
    const entry = try code.getFn(*const fn () callconv(.c) i32, 0);
    return @truncate(@as(u32, @bitCast(entry())));
}

pub fn native(a: A, io: Io, argv: []const S, w: *Io.Writer, home: S) !u8 {
    if (!supported) return error.GapNativeTarget;
    const test_mode = argv.len != 0 and std.mem.eql(u8, argv[0], "--test");
    const args = argv[@intFromBool(test_mode)..];
    if (args.len != 3 or !std.mem.eql(u8, args[1], "-o")) return error.ExpectedSourceAndOutput;
    const src = try Io.Dir.cwd().readFileAlloc(io, args[0], a, .limited(64 << 20));
    const start = now();
    var out: mono.Product = .{ .test_mode = test_mode };
    compile.single(a, src, null, &out) catch |err| {
        if (out.constant != @import("../rust/ids.zig").Def.none) try w.print("constant {d} used by ", .{out.constant.index});
        if (out.at != @import("../rust/ids.zig").Def.none) try w.print("definition {d}: ", .{out.at.index});
        try w.print("{s}\n", .{out.fault orelse @errorName(err)});
        return 1;
    };
    var hits: usize = 0;
    var image = try mono.native.compile(a, io, home, .aarch64_macos, &out.module, &hits);
    defer image.deinit(a);
    var stats: Stats = .{};
    stats.add(out, start);
    try image.write(a, io, args[2], out.entry, "entry");
    try stats.print(w);
    try w.print("{d} reused native leaves\n", .{hits});
    return 0;
}

const Meter = @import("../fast/meter.zig").Meter;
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
    if (opts.rung == .code) {
        if (opts.oracle or opts.all_files) return error.CodeRequiresPackageRoots;
        return names.runStage(a, io, roots, opts.top, opts.names_root, opts.jobs, opts.unlocked, if (opts.twice) .twice else .code, opts.failures, w);
    }
    if (!supported) return error.GapNativeTarget;
    if (roots.len != 1) return error.GapConfinedRunner;
    var jobs: std.ArrayList(Job) = .empty;
    for (fixtures) |f| if (wanted(opts.only, f.file)) try jobs.append(a, .{ .name = f.file, .source = f.source, .kind = .fixture });
    for (programs.whole ++ programs.all, 0..) |p, i| if (wanted(opts.only, p.name)) {
        const source = if (i < programs.whole.len) p.body else try std.mem.concat(a, u8, &.{ programs.head, p.body, "\n" });
        try jobs.append(a, .{ .name = p.name, .source = source, .kind = .library });
    };
    for (packages.all) |p| if (wanted(opts.only, p.name)) try jobs.append(a, .{ .name = p.name, .source = p.source, .kind = .package });
    if (jobs.items.len == 0) return error.UnknownProgram;
    const lease = try work.acquirePool(io, opts.jobs);
    defer lease.release();
    const start = now();
    const lib = try library.Library.load(a, std.heap.smp_allocator, io, .{}, lease.pool);
    const loaded = now() - start;
    var batch: Batch = .{
        .io = io,
        .root = roots[0],
        .jobs = jobs.items,
        .lib = &lib,
        .panic = try library_cfg.panic(),
        .oracles = try .open(io, try std.fs.path.join(a, &.{ try @import("../project/files.zig").corpus(a), "oracle" })),
        .w = w,
    };
    // One program runs on the calling thread, so it may use the pool itself.
    if (jobs.items.len == 1) batch.one(0, lease.pool) else lease.pool.parallelForSteal(jobs.items.len, &batch, Batch.job);
    if (batch.unwritten) |err| return err;
    var failed: usize = 0;
    var stats: Stats = .{};
    for (jobs.items) |j| {
        failed += @intFromBool(!j.same);
        stats.count += j.stats.count;
        stats.bytes += j.stats.bytes;
        stats.chain = @max(stats.chain, j.stats.chain);
        stats.ns += j.stats.ns;
    }
    try stats.print(w);
    try w.print("run: {d}/{d} programs match rustc, {d:.1}s, of which the library {d:.1}s\n", .{ jobs.items.len - failed, jobs.items.len, @as(f64, @floatFromInt(now() - start)) / 1e9, @as(f64, @floatFromInt(loaded)) / 1e9 });
    return @intFromBool(failed != 0);
}

const Job = struct {
    name: S,
    source: S,
    kind: enum { fixture, library, package },
    same: bool = false,
    text: S = "",
    done: bool = false,
    stats: Stats = .{},
};

const Batch = struct {
    io: Io,
    root: S,
    jobs: []Job,
    lib: *const library.Library,
    panic: @import("../rust/package/cfg.zig").Panic,
    oracles: oracle.Oracles,
    w: *Io.Writer,
    lock: Io.Mutex = .init,
    /// Jobs whose text `w` has. The text comes in the order of the jobs.
    written: usize = 0,
    unwritten: ?anyerror = null,

    fn job(b: *Batch, i: usize, _: *work.WorkerCtx) void {
        b.one(i, null);
    }

    fn one(b: *Batch, i: usize, pool: ?*work.WorkPool) void {
        const j = &b.jobs[i];
        var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer arena.deinit();
        var out: Io.Writer.Allocating = .init(std.heap.smp_allocator);
        defer out.deinit();
        // One program that cannot run says nothing about the next, so go on and fail at the end.
        const failed: ?anyerror = if (b.attempt(arena.allocator(), j, pool, &out.writer)) |same| blk: {
            j.same = same;
            break :blk null;
        } else |err| err;
        const line = if (failed) |err| out.writer.print("run: {s} FAILED {t}\n", .{ j.name, err }) else out.writer.print("run: {s} {s}\n", .{ j.name, if (j.same) "matches rustc" else "FAILED" });
        b.lock.lockUncancelable(b.io);
        defer b.lock.unlock(b.io);
        line catch |err| {
            b.unwritten = err;
        };
        j.text = std.heap.smp_allocator.dupe(u8, out.written()) catch |err| blk: {
            b.unwritten = err;
            break :blk "";
        };
        j.done = true;
        while (b.written < b.jobs.len and b.jobs[b.written].done) : (b.written += 1) {
            b.w.writeAll(b.jobs[b.written].text) catch |err| {
                b.unwritten = err;
            };
            std.heap.smp_allocator.free(b.jobs[b.written].text);
        }
        b.w.flush() catch |err| {
            b.unwritten = err;
        };
    }

    fn attempt(b: *Batch, a: A, j: *Job, pool: ?*work.WorkPool, w: *Io.Writer) !bool {
        const io = b.io;
        const start = now();
        switch (j.kind) {
            .fixture => {
                const path = try std.fs.path.join(a, &.{ b.root, j.name });
                const src = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(j.source.len + 1)) catch |err| switch (err) {
                    error.FileNotFound, error.StreamTooLong => return error.GapConfinedRunner,
                    else => return err,
                };
                if (!std.mem.eql(u8, src, j.source)) return error.GapConfinedRunner;
                var product: mono.Product = .{};
                compile.single(a, j.source, pool, &product) catch |err| {
                    try w.print("{s} at definition {d}\n", .{ product.fault orelse @errorName(err), product.at.index });
                    return false;
                };
                const image: Image = .{ .aarch64_macos = try arm.compileModule(a, &product.module, .native, .native()) };
                j.stats.add(product, start);
                // A core of its own, without a panic runtime.
                return oracle.compare(a, io, b.oracles, j.source, &.{ try std.process.executablePathAlloc(io, a), flag, j.name }, &image, product.entry, .abort, w);
            },
            .library => {
                const made = try onLibrary(a, io, b.lib, j.source, pool, w) orelse return false;
                j.stats.add(made.product, start);
                // A JIT worker would load the whole library again for each program.
                return oracle.compare(a, io, b.oracles, j.source, &.{}, &made.image, made.product.entry, b.panic, w);
            },
            .package => {
                const own = if (pool == null) try work.acquirePool(io, 1) else null;
                defer if (own) |l| l.release();
                return packages.run(a, io, b.lib, b.oracles, j.name, j.source, b.panic, pool orelse own.?.pool, w);
            },
        }
    }
};

/// `--only=a,b` runs the programs of those names.
fn wanted(only: ?S, name: S) bool {
    if (only) |text| {
        var names_ = std.mem.splitScalar(u8, text, ',');
        while (names_.next()) |n| {
            if (std.mem.eql(u8, n, name)) break;
        } else return false;
    }
    return true;
}

/// Each program sees only the library, never an earlier program. Null after `w` says why.
fn onLibrary(a: A, io: Io, lib: *const library.Library, source: S, workers: ?*work.WorkPool, w: *Io.Writer) !?commands.Program {
    var front = try lib.program(a);
    var refused: mono.Product = .{ .cfg = library_cfg.values };
    const root = compile.add(&front, source, &refused, .rust2024, &.{}) catch |err| {
        try w.print("{s}\n", .{refused.fault orelse @errorName(err)});
        return null;
    };
    var db = try front.queries(1);
    return commands.program(a, io, try commands.userHome(), .aarch64_macos, &db, root, workers, w);
}

pub fn isWorker(args: []const S) bool {
    return args.len == 2 and std.mem.eql(u8, args[0], flag);
}

pub const Counts = struct {
    total: usize = 0,
    offered: usize = 0,
    compile_time: usize = 0,
    ns: u64 = 0,
    instructions: u64 = 0,
    stats: Stats = .{},
    failed: std.EnumArray(mono.Step, usize) = .initFill(0),
    pub fn add(c: *Counts, o: Counts) void {
        c.total += o.total;
        c.offered += o.offered;
        c.compile_time += o.compile_time;
        c.instructions += o.instructions;
        for (&c.failed.values, o.failed.values) |*n, more| n.* += more;
        c.stats.bytes += o.stats.bytes;
        c.stats.chain = @max(c.stats.chain, o.stats.chain);
        c.stats.count += o.stats.count;
        c.stats.ns += o.stats.ns;
    }
    pub fn print(c: Counts, passed: usize, total: usize, w: *Io.Writer) !void {
        try w.print("code: {d}/{d} crates, {d} demands, ", .{ passed, total, c.total });
        try c.stats.print(w);
        if (c.instructions != 0) try w.print("{d:.3} G instructions retired on this rung\n", .{@as(f64, @floatFromInt(c.instructions)) / 1e9});
        const f = c.failed;
        try w.print("{d} failed here, {d} blocked (items {d}, bodies {d}, flow {d})\n", .{ f.get(.code), f.get(.items) + f.get(.bodies) + f.get(.flow), f.get(.items), f.get(.bodies), f.get(.flow) });
        if (c.compile_time != 0) try w.print("{d} functions not scored: they run only at compile time\n", .{c.compile_time});
        if (c.offered != 0) try w.print("{d} functions not scored: they offer an operation of one processor to other crates\n", .{c.offered});
    }
};

pub fn score(db: *@import("../rust/session.zig").Database, keep: A, scratch: A, targets: []const ?*names.Result, stage: names.Stage, workers: ?*work.WorkPool, keys: *Keys) !void {
    for (targets, 0..) |target, i| {
        const r = target orelse continue;
        if (!db.indexed or db.index.unplaced.items.len != 0) {
            try r.whole(keep, .code, .blocked, "incomplete impl index");
            if (!db.indexed) continue;
        }
        r.enter(.code);
        const root = db.crates[i];
        var arena = std.heap.ArenaAllocator.init(scratch);
        defer arena.deinit();
        const a = arena.allocator();
        const start = now();
        const meter = Meter.start(if (workers == null) .thread else .process);
        defer {
            r.code.ns = now() - start;
            r.code.instructions = meter.spent();
        }
        // Every session reads its crates for this one target, whatever machine scores them.
        var out: mono.Product = .{ .bytes = root.bytes, .target = .apple_arm64, .compare = stage == .twice };
        var coverage: mono.Coverage = .{ .root = root.options.id };
        try mono.fromDatabase(a, db, root, workers, &out, .{ .backing = scratch, .coverage = &coverage });
        r.code.stats = .{ .count = coverage.done.items.len, .chain = out.chain, .bytes = root.bytes, .ns = now() - start };
        r.code.total = coverage.done.items.len + coverage.failures.items.len;
        r.code.offered = coverage.offered;
        r.code.compile_time = coverage.compile_time;
        const spent = try a.alloc(Spent, coverage.spent.items.len);
        for (spent, coverage.spent.items) |*to, from| to.* = .{ .def = from.def, .rung = .code, .instructions = from.instructions };
        try keys.dearest(keep, a, &r.costs, spent);
        // Instances of one function that fail alike are one row.
        var rows: std.AutoArrayHashMapUnmanaged(struct { def: Def, reason: [*]const u8, len: usize, step: mono.Step }, ledger.Row) = .empty;
        for (coverage.failures.items) |f| {
            r.code.failed.getPtr(f.step).* += 1;
            const reason = if (f.why) |why| try coverage.shared(a, try keys.waits(a, why)) else try coverage.text(a, f);
            const slot = try rows.getOrPut(a, .{ .def = f.def, .reason = reason.ptr, .len = reason.len, .step = f.step });
            if (slot.found_existing) {
                slot.value_ptr.n += 1;
            } else {
                const mark: ledger.Mark = if (f.step == .code) .of(f.state) else .blocked;
                // Glue and shims belong to no crate, so they have no path that another run could find.
                slot.value_ptr.* = if (f.def.crate < db.crates.len) try keys.row(keep, f.def, .code, mark, reason, null) else .{
                    .key = std.hash.Wyhash.hash(0, reason),
                    .rung = .code,
                    .mark = mark,
                    .reason = try keep.dupe(u8, reason),
                    .detail = "in a function that the compiler makes",
                };
            }
            if (stage != .score) try r.count(keep, reason);
        }
        try r.rows.bad.appendSlice(keep, rows.values());
        const ok = r.rows.ok.getPtr(.code);
        try ok.ensureUnusedCapacity(keep, coverage.done.items.len);
        for (coverage.done.items) |d| if (d.crate < db.crates.len) ok.appendAssumeCapacity(try keys.of(d));
        if (r.name_faults != 0) try r.whole(keep, .code, .blocked, "blocked by names");
        if (r.name_faults == 0 and r.resolved != r.total) return error.UnreportedPath;
    }
}

test "rust.mono code rung scores shared demands once in a package" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "sample"
        \\version = "0.1.0"
        \\edition = "2024"
        \\[lib]
        \\path = "root.rs"
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "root.rs", .data =
        \\fn leaf() -> i32 { 37 }
        \\pub fn left() -> i32 { leaf() }
        \\pub fn right() -> i32 { leaf() }
    });
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var out = std.Io.Writer.Allocating.init(a);
    errdefer std.debug.print("{s}", .{out.written()});
    try t.expectEqual(0, try @import("mod.zig").command(a, t.io, &.{ root, "--rung=code", "--jobs=1" }, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "3 instances") != null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "root.rs", .data =
        \\fn broken() -> i32 { false }
        \\fn leaf() -> i32 { 37 }
        \\pub fn left() -> i32 { leaf() }
        \\pub fn right() -> i32 { leaf() }
    });
    out = std.Io.Writer.Allocating.init(a);
    try t.expectEqual(1, try @import("mod.zig").command(a, t.io, &.{ root, "--rung=code", "--jobs=1", "--failures" }, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "4 demands, 3 instances") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "root.rs:1: fn broken()") != null);
    // The body rung refused it, so it is not a failure of this one.
    try t.expect(std.mem.indexOf(u8, out.written(), "0 failed here, 1 blocked (items 0, bodies 1, flow 0)") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "blocked by bodies: ") != null);
}
