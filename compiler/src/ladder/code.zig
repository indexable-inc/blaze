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
const oracle = @import("../rust/rustc.zig");
const pipeline = @import("../codegen/native.zig");
const jit = @import("../codegen/jit.zig");
const work = @import("../fast/work_pool.zig");
const ladder = @import("mod.zig");
const now = @import("../accel/platform.zig").now;
const A = std.mem.Allocator;
const S = []const u8;
const Io = std.Io;
const Def = ids.Def;
const programs = @import("../rust/mono/programs.zig");
const ids = @import("../rust/ids.zig");
const heap = std.heap;
const mem = std.mem;
const supported = host.cpu.arch == .aarch64 and host.os.tag == .macos;
/// The target that the library is built for.
const library_cfg = @import("../rust/names/cfg.zig").appleSilicon;
const flag = "--mono-fixture-worker";

const Fixture = struct { file: S, source: S };
const fixtures = [_]Fixture{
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
        if (mem.eql(u8, sample.file, file)) break sample.source;
    } else return error.UnknownFixture;
    try compile.single(a, source, null, &product);
    var image = (try pipeline.emit(a, .aarch64_macos, &product.module, .build)).aarch64_macos;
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

pub fn native(a: A, io: Io, args: []const S, w: *Io.Writer, home: S) !u8 {
    if (!supported) return error.GapNativeTarget;
    if (args.len != 3 or !mem.eql(u8, args[1], "-o")) return error.ExpectedSourceAndOutput;
    const src = try Io.Dir.cwd().readFileAlloc(io, args[0], a, .limited(64 << 20));
    const start = now();
    var out: mono.Product = .{};
    compile.single(a, src, null, &out) catch |err| {
        if (out.said.constant != ids.Def.none) try w.print("constant {d} used by ", .{out.said.constant.index});
        if (out.at != ids.Def.none) try w.print("definition {d}: ", .{out.at.index});
        try w.print("{s}\n", .{out.said.fault orelse @errorName(err)});
        return 1;
    };
    var hits: usize = 0;
    var image = try pipeline.compile(a, io, home, .aarch64_macos, &out.module, &hits);
    defer image.deinit(a);
    var stats: Stats = .{};
    stats.add(out, start);
    try image.write(a, io, args[2], out.entry, "entry");
    try stats.print(w);
    try w.print("{d} reused native functions\n", .{hits});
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
        try w.print("{d} instances, {d:.0} instances/s, longest demand chain {d}, {d:.2} MB/s (successful inputs)\n", .{
            s.count, ladder.rate(s.count, s.ns) * 1000000,
            s.chain, ladder.rate(s.bytes, s.ns),
        });
    }
};

pub fn run(a: A, io: Io, roots: []const S, opts: ladder.Options, w: *Io.Writer) !u8 {
    if (opts.rung == .code) {
        if (opts.oracle or opts.all_files) return error.CodeRequiresPackageRoots;
        return names.runStage(a, io, roots, opts, if (opts.twice) .twice else .code, w);
    }
    if (!supported) return error.GapNativeTarget;
    if (roots.len != 1) return error.GapConfinedRunner;
    var chosen: std.ArrayList(packages.Program) = .empty;
    for (programs.whole) |p| if (wanted(opts.only, p.name)) try chosen.append(a, .{ .name = p.name, .source = p.body });
    for (programs.all) |p| {
        if (wanted(opts.only, p.name)) try chosen.append(a, .{ .name = p.name, .source = p.body, .entry = .run });
    }
    for (try packages.all(a, io, roots[0])) |p| if (wanted(opts.only, p.name)) try chosen.append(a, p);
    var samples: std.ArrayList(Fixture) = .empty;
    for (fixtures) |f| if (wanted(opts.only, f.file)) try samples.append(a, f);
    const total = samples.items.len + chosen.items.len;
    if (total == 0) return error.UnknownProgram;
    const lease = try work.acquirePool(io, opts.jobs);
    defer lease.release();
    const start = now();
    const meter = @import("../fast/meter.zig").Meter.start(.process);
    var lib = try library.Library.load(a, heap.smp_allocator, io, .own, lease.pool);
    const loaded = now() - start;
    var batch: Batch = .{
        .io = io,
        .root = roots[0],
        .samples = samples.items,
        .oracles = try .open(
            io,
            try std.fs.path.join(a, &.{ try @import("../project/files.zig").corpus(a), "oracle" }),
        ),
        .w = w,
    };
    lease.pool.parallelForSteal(samples.items.len, &batch, Batch.one);
    if (batch.unwritten) |err| return err;
    var steady = true;
    if (chosen.items.len != 0) {
        batch.matched += try packages.run(
            heap.smp_allocator,
            io,
            &lib,
            batch.oracles,
            chosen.items,
            try library_cfg.panic(),
            lease.pool,
            if (opts.twice) &steady else null,
            w,
        );
    }
    try w.print("run: {d}/{d} programs match rustc, {d:.1}s, of which the library {d:.1}s, {d:.0} G instructions\n", .{
        batch.matched,
        total,
        @as(f64, @floatFromInt(now() - start)) / 1e9,
        @as(f64, @floatFromInt(loaded)) / 1e9,
        @as(f64, @floatFromInt(meter.spent())) / 1e9,
    });
    return @intFromBool(batch.matched != total or !steady);
}

const Batch = struct {
    io: Io,
    root: S,
    samples: []const Fixture,
    oracles: oracle.Oracles,
    w: *Io.Writer,
    matched: usize = 0,
    lock: Io.Mutex = .init,
    unwritten: ?anyerror = null,

    fn one(b: *Batch, i: usize, _: *work.WorkerCtx) void {
        var arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer arena.deinit();
        var out: Io.Writer.Allocating = .init(heap.smp_allocator);
        defer out.deinit();
        // One program that cannot run says nothing about the next, so go on and fail at the end.
        const result = b.attempt(arena.allocator(), b.samples[i], &out.writer);
        b.lock.lockUncancelable(b.io);
        defer b.lock.unlock(b.io);
        b.matched += @intFromBool(result catch false);
        b.say(b.samples[i].file, result, out.written()) catch |err| {
            b.unwritten = err;
        };
    }

    fn say(b: *Batch, name: S, result: anyerror!bool, text: S) !void {
        try b.w.writeAll(text);
        if (result) |same| {
            try b.w.print("run: {s} {s}\n", .{ name, if (same) "matches rustc" else "FAILED" });
        } else |err| try b.w.print("run: {s} FAILED {t}\n", .{ name, err });
        try b.w.flush();
    }

    fn attempt(b: *Batch, a: A, f: Fixture, w: *Io.Writer) !bool {
        const io = b.io;
        const path = try std.fs.path.join(a, &.{ b.root, f.file });
        const src = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(f.source.len + 1)) catch |err| switch (err) {
            error.FileNotFound, error.StreamTooLong => return error.GapConfinedRunner,
            else => return err,
        };
        if (!mem.eql(u8, src, f.source)) return error.GapConfinedRunner;
        var product: mono.Product = .{};
        compile.single(a, f.source, null, &product) catch |err| {
            try w.print("{s} at definition {d}\n", .{ product.said.fault orelse @errorName(err), product.at.index });
            return err;
        };
        const image = try pipeline.emit(a, .aarch64_macos, &product.module, .build);
        // A core of its own, without a panic runtime.
        return oracle.compare(
            a,
            io,
            b.oracles,
            f.source,
            &.{ try std.process.executablePathAlloc(io, a), flag, f.file },
            &image,
            product.entry,
            .abort,
            w,
        );
    }
};

/// `--only=a,b` runs the programs of those names.
fn wanted(only: ?S, name: S) bool {
    if (only) |text| {
        var names_ = mem.splitScalar(u8, text, ',');
        while (names_.next()) |n| {
            if (mem.eql(u8, n, name)) break;
        } else return false;
    }
    return true;
}

pub fn isWorker(args: []const S) bool {
    return args.len == 2 and mem.eql(u8, args[0], flag);
}

pub const Counts = struct {
    total: usize = 0,
    offered: usize = 0,
    compile_time: usize = 0,
    panicking: usize = 0,
    ns: u64 = 0,
    instructions: u64 = 0,
    stats: Stats = .{},
    failed: std.EnumArray(mono.Step, usize) = .initFill(0),

    pub fn add(c: *Counts, o: Counts) void {
        c.total += o.total;
        c.offered += o.offered;
        c.compile_time += o.compile_time;
        c.panicking += o.panicking;
        c.ns += o.ns;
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
        if (c.instructions != 0) {
            try w.print(
                "{d:.3} G instructions retired on this rung\n",
                .{@as(f64, @floatFromInt(c.instructions)) / 1e9},
            );
        }
        const f = c.failed;
        try w.print("{d} failed here, {d} blocked (items {d}, bodies {d}, flow {d})\n", .{
            f.get(.code),
            f.get(.items) + f.get(.bodies) + f.get(.flow),
            f.get(.items),
            f.get(.bodies),
            f.get(.flow),
        });
        if (c.compile_time != 0) {
            try w.print("{d} functions not scored: they run only at compile time\n", .{c.compile_time});
        }
        if (c.panicking != 0) {
            try w.print(
                "{d} functions not scored: a constant in them panics, and only a program that calls an inline function has them\n",
                .{c.panicking},
            );
        }
        if (c.offered != 0) {
            try w.print(
                "{d} functions not scored: they offer an operation of one processor to other crates\n",
                .{c.offered},
            );
        }
    }
};

/// How C is called on the system whose sources were read, whatever machine scores them.
pub fn convention(triple: S) !@FieldType(mono.Product, "target") {
    if (@import("../codegen/executable.zig").Target.parse(triple)) |t| return t.convention();
    return if (mem.eql(u8, triple, "x86_64-pc-windows-msvc")) .win64 else error.GapNativeTarget;
}

pub fn score(
    db: *@import("../rust/session.zig").Database,
    keep: A,
    scratch: A,
    targets: []const ?*names.Result,
    stage: names.Stage,
    triple: S,
    workers: ?*work.WorkPool,
    keys: *Keys,
) !void {
    for (targets, 0..) |target, i| {
        const r = target orelse continue;
        const first = @import("items.zig").firstOf(targets, i) != null;
        if (!db.indexed or db.index.unplaced.items.len != 0) {
            if (first) try r.whole(keep, .code, .blocked, "incomplete impl index");
            if (!db.indexed) continue;
        }
        r.enter(.code);
        const root = db.crates.unkept[i];
        var arena: @import("../fast/arena.zig") = .init(scratch);
        defer arena.deinit();
        const a = arena.allocator();
        const start = now();
        const meter = Meter.start(if (workers == null) .thread else .process);
        var counts: Counts = .{};
        defer {
            counts.ns = now() - start;
            counts.instructions = meter.spent();
            r.code.add(counts);
        }
        var out: mono.Product = .{ .bytes = root.bytes, .target = try convention(triple), .compare = stage == .twice };
        var coverage: mono.Coverage = .{ .root = root.options.id };
        var forms: mono.Forms = .{ .a = a };
        if (r.forms != null) coverage.forms = &forms;
        try mono.fromDatabase(a, db, root, workers, &out, .{ .backing = scratch, .coverage = &coverage });
        if (r.forms) |to| {
            const all = try a.alloc(u64, forms.seen.count());
            var seen = forms.seen.keyIterator();
            for (all) |*x| x.* = seen.next().?.*;
            try to.file.append(a, to.name, all);
        }
        counts.stats = .{
            .count = coverage.done.items.len,
            .chain = out.chain,
            .bytes = root.bytes,
            .ns = now() - start,
        };
        counts.total = coverage.done.items.len + coverage.failures.items.len;
        counts.offered = coverage.offered;
        counts.compile_time = coverage.compile_time;
        counts.panicking = coverage.panicking;
        const spent = try a.alloc(Spent, coverage.spent.count());
        var functions = coverage.spent.iterator();
        for (spent) |*to| {
            const f = functions.next().?;
            to.* = .{
                .def = f.key_ptr.*,
                .rung = .code,
                .instructions = f.value_ptr.instructions,
                .n = f.value_ptr.instances,
            };
        }
        try keys.dearest(keep, a, &r.costs, spent);
        // Instances of one function that fail alike are one row.
        var rows: std.AutoArrayHashMapUnmanaged(
            struct { def: Def, reason: [*]const u8, len: usize, step: mono.Step },
            ledger.Row,
        ) = .empty;
        for (coverage.failures.items) |f| {
            counts.failed.getPtr(f.step).* += 1;
            const reason = if (f.why != null or mem.eql(u8, f.reason, @errorName(error.Reported)))
                try coverage.shared(a, try keys.waits(a, f.why))
            else
                try coverage.text(a, f);
            const slot = try rows.getOrPut(a, .{
                .def = f.def,
                .reason = reason.ptr,
                .len = reason.len,
                .step = f.step,
            });
            if (slot.found_existing) {
                slot.value_ptr.n += 1;
            } else {
                const mark: ledger.Mark = if (f.step == .code) .of(f.state) else .blocked;
                // Glue and shims belong to no crate, so they have no path that another run could find.
                slot.value_ptr.* = if (!f.def.isMade()) try keys.row(keep, f.def, .code, mark, reason, null) else .{
                    .key = std.hash.Wyhash.hash(0, reason),
                    .rung = .code,
                    .mark = mark,
                    .reason = try keep.dupe(u8, reason),
                    .detail = "in a function that the compiler makes",
                };
            }
            try r.count(keep, reason);
        }
        try r.rows.bad.appendSlice(keep, rows.values());
        const ok = r.rows.ok.getPtr(.code);
        try ok.ensureUnusedCapacity(keep, coverage.done.items.len);
        for (coverage.done.items) |d| if (!d.isMade()) ok.appendAssumeCapacity(try keys.of(d));
        if (first and r.name_faults != 0) try r.whole(keep, .code, .blocked, "blocked by names");
        if (r.name_faults == 0 and r.resolved != r.total) return error.UnreportedPath;
    }
}

test "rust.mono code rung scores each program of a package without a library" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "tools"
        \\version = "0.1.0"
        \\edition = "2024"
        \\[features]
        \\more = []
        \\[[bin]]
        \\name = "one"
        \\path = "one.rs"
        \\[[bin]]
        \\name = "two"
        \\path = "two.rs"
        \\[[bin]]
        \\name = "off"
        \\path = "off.rs"
        \\required-features = ["more"]
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "one.rs", .data = "fn main() {}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "off.rs", .data = "fn main() { missing() }" });
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]struct { S, u8, []const S }{
        .{ "fn main() { leaf(); leaf() } fn leaf() {}", 0, &.{ "code: 1/1 crates", "3 demands, 3 instances" } },
        .{
            "fn main() { leaf(); leaf() } fn leaf() -> i32 { false }",
            1,
            &.{ "code: 0/1 crates", "3 demands", "two.rs:1: " },
        },
    }) |row| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "two.rs", .data = row[0] });
        var out = Io.Writer.Allocating.init(a);
        errdefer std.debug.print("{s}", .{out.written()});
        try t.expectEqual(
            row[1],
            try ladder.command(a, t.io, &.{ root, "--rung=code", "--jobs=1", "--failures" }, &out.writer),
        );
        for (row[2]) |part| try t.expect(mem.indexOf(u8, out.written(), part) != null);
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
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var out = Io.Writer.Allocating.init(a);
    errdefer std.debug.print("{s}", .{out.written()});
    try t.expectEqual(0, try ladder.command(a, t.io, &.{ root, "--rung=code", "--jobs=1" }, &out.writer));
    try t.expect(mem.indexOf(u8, out.written(), "3 instances") != null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "root.rs", .data =
        \\fn broken() -> i32 { false }
        \\fn leaf() -> i32 { 37 }
        \\pub fn left() -> i32 { leaf() }
        \\pub fn right() -> i32 { leaf() }
    });
    out = Io.Writer.Allocating.init(a);
    try t.expectEqual(1, try ladder.command(a, t.io, &.{ root, "--rung=code", "--jobs=1", "--failures" }, &out.writer));
    try t.expect(mem.indexOf(u8, out.written(), "4 demands, 3 instances") != null);
    try t.expect(mem.indexOf(u8, out.written(), "root.rs:1: fn broken()") != null);
    // The body rung refused it, so it is not a failure of this one.
    try t.expect(mem.indexOf(u8, out.written(), "0 failed here, 1 blocked (items 0, bodies 1, flow 0)") != null);
    try t.expect(mem.indexOf(u8, out.written(), "blocked by bodies: ") != null);
}

test "rust.ladder a rung has the faults of those before it" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\npath = \"root.rs\"\n",
    });
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const bodies = [_]S{ "bodies", "flow", "code" };
    for ([_]struct { S, S, []const S }{
        // Nothing asks for an instance of it.
        .{ "pub fn never<T>() -> i32 { false }", "mismatched_types", &bodies },
        .{ "trait Tr {} pub struct X; impl Tr for X {} impl Tr for X {}", "E0119", &(.{"items"} ++ bodies) },
    }) |row| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "root.rs", .data = row[0] });
        for (row[2]) |rung| {
            var out = Io.Writer.Allocating.init(a);
            errdefer std.debug.print("{s}: {s}", .{ rung, out.written() });
            try t.expectEqual(
                1,
                try ladder.command(
                    a,
                    t.io,
                    &.{ root, try std.fmt.allocPrint(a, "--rung={s}", .{rung}), "--jobs=1", "--failures" },
                    &out.writer,
                ),
            );
            try t.expect(mem.indexOf(u8, out.written(), row[1]) != null);
        }
    }
}
