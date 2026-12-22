//! Only compiler-owned fixtures may enter the host runner. Corpus callers
//! must supply a confined runner even for the oracle binary.
const std = @import("std");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const Result = std.process.RunResult;
const host = @import("../host/mod.zig");

pub const Runner = struct {
    confined: ?*const fn (A, Io, []const S, Io.Timeout) anyerror!Result = null,

    pub fn run(self: Runner, a: A, io: Io, argv: []const S) !Result {
        const spawn = self.confined orelse return error.GapConfinedRunner;
        return spawn(a, io, argv, deadline(io));
    }

    fn deadline(io: Io) Io.Timeout {
        const timeout: Io.Timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(5) } };
        return timeout.toDeadline(io);
    }

    fn fixture(a: A, io: Io, argv: []const S) !Result {
        if (argv.len == 0) return error.MissingWorker;
        return std.process.run(a, io, .{
            .argv = argv,
            .timeout = deadline(io),
            .stdout_limit = .limited(1 << 20),
            .stderr_limit = .limited(1 << 20),
        });
    }
};

fn match(expected: Result, actual: Result) !void {
    if (!std.meta.eql(expected.term, actual.term)) return error.StatusMismatch;
    if (!std.mem.eql(u8, expected.stdout, actual.stdout)) return error.StdoutMismatch;
    if (!std.mem.eql(u8, expected.stderr, actual.stderr)) return error.StderrMismatch;
}

/// The caller supplies a built-in source. An empty worker command skips the
/// JIT and compares only the linked executable. No path from a package is allowed here.
pub fn compare(a: A, io: Io, source: S, worker_argv: []const S, image: *const @import("../../codegen/aarch64.zig").CompiledModule, entry: u32) !void {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const tmp = arena.allocator();
    const cwd = Io.Dir.cwd();
    const dir = try scratchDir(tmp, io);
    defer cwd.deleteTree(io, dir) catch |err| std.log.err("remove {s}: {t}", .{ dir, err });
    const src = try std.fs.path.join(tmp, &.{ dir, "fixture.rs" });
    const exe = try std.fs.path.join(tmp, &.{ dir, if (@import("builtin").os.tag == .windows) "oracle.exe" else "oracle" });
    try cwd.writeFile(io, .{ .sub_path = src, .data = source });
    try rustc(tmp, io, &.{ "--edition=2024", "-lSystem", src, "-o", exe });
    const oracle = try Runner.fixture(tmp, io, &.{exe});
    if (worker_argv.len != 0) try match(oracle, try Runner.fixture(tmp, io, worker_argv));
    const linked = try std.fs.path.join(tmp, &.{ dir, "linked" });
    try @import("../../codegen/macho.zig").writeExecutableFile(tmp, io, linked, image, entry, "fixture");
    try match(oracle, try Runner.fixture(tmp, io, &.{linked}));
}

fn scratchDir(a: A, io: Io) !S {
    const windows = @import("builtin").os.tag == .windows;
    var nonce: [16]u8 = undefined;
    try io.randomSecure(&nonce);
    // The confined runner takes canonical paths only, and /tmp is a link on macOS.
    const root = if (windows) ".\\" else if (@import("builtin").os.tag == .macos) "/private/tmp/" else "/tmp/";
    const dir = try std.fmt.allocPrint(a, "{s}blaze-oracle-{s}", .{ root, std.fmt.bytesToHex(nonce, .lower) });
    try Io.Dir.cwd().createDir(io, dir, if (windows) .default_dir else .fromMode(0o700));
    return dir;
}

fn rustc(a: A, io: Io, args: []const S) !void {
    const fixed = [_]S{ "rustc", "+nightly-2026-11-15", "-Cpanic=abort", "-Ccodegen-units=1" };
    const build = try Runner.fixture(a, io, try std.mem.concat(a, S, &.{ &fixed, args }));
    if (build.term.success()) return;
    std.log.err("rustc {f}: {s}", .{ build.term, build.stderr });
    return error.OracleCompilationFailed;
}

/// `unit` is a published crate without a build script or dependencies, so
/// rustc runs none of its code. Both executables run in the host sandbox.
/// They are never loaded into this process, which rules out the JIT.
pub fn compareConfined(a: A, io: Io, worker: S, name: S, unit: @import("../package/mod.zig").Unit, source: S, image: *const Image, entry: u32) !void {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const tmp = arena.allocator();
    const cwd = Io.Dir.cwd();
    const join = std.fs.path.join;
    const dir = try scratchDir(tmp, io);
    defer cwd.deleteTree(io, dir) catch |err| std.log.err("remove {s}: {t}", .{ dir, err });
    const src = try join(tmp, &.{ dir, "source" });
    try cwd.createDir(io, src, .fromMode(0o700));
    const main = try join(tmp, &.{ src, "main.rs" });
    try cwd.writeFile(io, .{ .sub_path = main, .data = source });
    const lib = try join(tmp, &.{ dir, try std.fmt.allocPrint(tmp, "lib{s}.rlib", .{name}) });
    var args: std.ArrayList(S) = .empty;
    try args.appendSlice(tmp, &.{ "--crate-type=rlib", "--cap-lints=allow", "--crate-name", name, unit.root, "-o", lib, "--edition", switch (unit.edition) {
        .rust2015 => "2015",
        .rust2018 => "2018",
        .rust2021 => "2021",
        .rust2024 => "2024",
        else => return error.GapPackagedEdition,
    } });
    for (unit.features) |feature| try args.appendSlice(tmp, &.{ "--cfg", try std.fmt.allocPrint(tmp, "feature=\"{s}\"", .{feature}) });
    try rustc(tmp, io, args.items);
    const oracle = try join(tmp, &.{ dir, "oracle" });
    const linked = try join(tmp, &.{ dir, "linked" });
    try rustc(tmp, io, &.{ "--edition=2024", "-lSystem", "--extern", try std.fmt.allocPrint(tmp, "{s}={s}", .{ name, lib }), main, "-o", oracle });
    try @import("../../codegen/macho.zig").writeExecutableFile(tmp, io, linked, image, entry, "program");
    var outputs: [2]S = undefined;
    for ([_]S{ oracle, linked }, [_]S{ "oracle-out", "linked-out" }, &outputs) |exe, leaf, *text| {
        const out = try join(tmp, &.{ dir, leaf });
        try cwd.createDir(io, out, .fromMode(0o700));
        var runner: host.Runner = .{ .io = io, .worker = worker, .program = .{} };
        const result = runner.run(tmp, exe, src, out, &.{}) catch |err| {
            std.log.err("{s}: {t}: {s}", .{ leaf, err, runner.diagnostic });
            return err;
        };
        if (result.stderr.len != 0) return error.StderrMismatch;
        text.* = result.stdout;
    }
    // Silence would match silence, so the program has to say something.
    if (outputs[0].len == 0) return error.SilentProgram;
    if (!std.mem.eql(u8, outputs[0], outputs[1])) return error.StdoutMismatch;
}

test "rust.mono runner requires confinement and compares both streams and termination" {
    const t = std.testing;
    const runner: Runner = .{};
    try t.expectError(error.GapConfinedRunner, runner.run(t.allocator, t.io, &.{}));
    var bytes = [_]u8{ 'a', 'b' };
    const original: Result = .{ .term = .{ .exited = 17 }, .stdout = bytes[0..1], .stderr = bytes[1..] };
    try match(original, original);
    var changed = original;
    changed.stdout = &.{};
    try t.expectError(error.StdoutMismatch, match(original, changed));
    changed = original;
    changed.stderr = &.{};
    try t.expectError(error.StderrMismatch, match(original, changed));
    changed = original;
    changed.term = .{ .exited = 0 };
    try t.expectError(error.StatusMismatch, match(original, changed));
}

const ssa = @import("../../ir/ssa/mod.zig");
const dep = @import("../../store/dep_fn_cache.zig");
const summary = @import("../../store/fn_summary.zig");
const artifact = @import("../../store/artifact_cache.zig");
const arm = @import("../../codegen/aarch64/module.zig");
const Image = @import("../../codegen/aarch64/types.zig").CompiledModule;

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
    const compiler = summary.depKey(try artifact.compilerId(io), "rust.mono.aarch64-macos.native.v1", @splat(0), "", 0);
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var cache: dep.Build = .{
        .store = .{ .io = io, .dir = try dep.openDir(io, home) },
        .compiler = compiler,
        .cpu = .native(),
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
        const expected = try arm.compileModule(a, &m, .native, .native());
        var hits: usize = 0;
        const actual = try compile(a, t.io, home, &m, &hits);
        try t.expectEqual(case.hits, hits);
        try t.expectEqualStrings(case.name, m.functions.items[id].name);
        try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
    }
}

const ladder = @import("../../ladder/mod.zig");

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
    // The rung emits for this host only, and refuses the others by name.
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64)
        return t.expectError(error.GapNativeTarget, ladder.command(a, t.io, &.{ root, "--rung=code", "--jobs=1" }, &out.writer));
    try t.expectEqual(0, try ladder.command(a, t.io, &.{ root, "--rung=code", "--jobs=1" }, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "3 instances") != null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "root.rs", .data =
        \\fn broken() -> i32 { false }
        \\fn leaf() -> i32 { 37 }
        \\pub fn left() -> i32 { leaf() }
        \\pub fn right() -> i32 { leaf() }
    });
    out = std.Io.Writer.Allocating.init(a);
    try t.expectEqual(1, try ladder.command(a, t.io, &.{ root, "--rung=code", "--jobs=1", "--failures" }, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "4 demands, 3 instances") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "root.rs:1: fn broken()") != null);
    // The body rung refused it, so it is not a failure of this one.
    try t.expect(std.mem.indexOf(u8, out.written(), "0 failed here, 1 blocked (items 0, bodies 1, flow 0)") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "blocked by bodies: ") != null);
}

const mono = @import("mod.zig");
const work = @import("../../fast/work_pool.zig");
const Product = mono.Product;
const single = mono.single;
const fixture_source = mono.fixture;
const bounds_fixture = mono.bounds_fixture;
const virtual_fixture = mono.virtual_fixture;
const foreign_fixture = mono.foreign_fixture;
const start_fixture = mono.start_fixture;
const reduced = mono.reduced;
test "rust.mono reachable function items share dense ids and ignore dead bodies" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var out: Product = .{};
    errdefer std.debug.print("fault {?s}\n", .{out.fault});
    try single(arena.allocator(), fixture_source ++ "\nfn dead() -> i32 { false }", null, &out);
    try std.testing.expectEqual(2, out.module.functions.items.len);
    try std.testing.expectEqual(2, out.chain);
    out = .{};
    if (@import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64) {
        try single(arena.allocator(), bounds_fixture, null, &out);
        // The foreign function is called by its symbol and has no instance.
        try std.testing.expectEqual(1, out.module.extern_syms.items.len);
        try std.testing.expectEqual(4, out.module.functions.items.len);
        out = .{};
        try single(arena.allocator(), foreign_fixture, null, &out);
        try std.testing.expectEqual(1, out.module.extern_syms.items.len);
        out = .{};
    }
    try single(arena.allocator(), mono.mutable_fixture, null, &out);
    // The initial value is data, so nothing runs before `main`.
    try std.testing.expectEqual(0, out.entry);
    try std.testing.expectEqual(37, std.mem.readInt(i32, out.module.globals.items[out.module.globals.items.len - 4 ..][0..4], .little));
    out = .{};
    try single(arena.allocator(), mono.closure_fixture, null, &out);
    try std.testing.expectEqual(2, out.module.functions.items.len);
    out = .{};
    try single(arena.allocator(), virtual_fixture, null, &out);
    try std.testing.expectEqual(1, out.module.vtable_entries.items.len);
    const offset = out.module.vtable_entries.items[0].rodata_offset;
    try std.testing.expectEqual(4, offset);
    try std.testing.expectEqual(3, std.mem.readInt(u32, out.module.rodata.items[0..4], .little));
    try std.testing.expect(out.module.vtable_entries.items[0].callee < out.module.functions.items.len);
    try std.testing.expectEqual(2, out.chain);
    try std.testing.expectEqual(3, out.module.functions.items.len);
    out = .{};
    try single(arena.allocator(), start_fixture, null, &out);
    try std.testing.expectEqual(2, out.entry);
    out = .{};
    try single(arena.allocator(), mono.iterator_fixture, null, &out);
    try std.testing.expectEqual(3, out.module.functions.items.len);
    out = .{};
    try single(arena.allocator(), reduced, null, &out);
    try std.testing.expectEqual(2, out.module.functions.items.len);
}

test "rust.mono recursion, repeated demands, scalar data and named failures" {
    const t = std.testing;
    const prefix = fixture_source[0..comptime std.mem.indexOf(u8, fixture_source, "fn leaf").?];
    const entry = fixture_source[comptime std.mem.indexOf(u8, fixture_source, "#[unsafe").?..];
    const cases = [_]struct { S, usize }{
        .{ "fn leaf()->i32 { leaf() }", 2 },
        .{ "fn leaf()->i32 { let f=|| 37; f() }", 3 },
        .{ "fn leaf()->i32 { let x=37; let f=move || x; f() }", 3 },
        .{ "fn leaf()->i32 { let x=37; let f=|| x; f() }", 3 },
        .{ "fn leaf()->i32 { let x=34; let y=3; let f=move || x+y; f() }", 3 },
        .{ "fn leaf()->i32 { let x=34; let y=3; let f=|| x+y; f() }", 3 },
        .{ "#[lang=\"drop\"] trait D{} #[lang=\"copy\"] trait C{} struct Own(i32); fn take(x:Own)->Own { let f=move || x; f() } fn leaf()->i32 { take(Own(37)).0 }", 4 },
        .{ "fn f()->i32{37} fn leaf()->i32 { let p:fn()->i32=f; p() }", 3 },
        .{ "trait Get { fn get(&self)->i32; } impl Get for i32 { fn get(&self)->i32{37} } fn leaf()->i32{ 3i32.get() }", 3 },
        .{ "#[lang=\"unsize\"] trait Widen<T:PointeeSized>:PointeeSized{} trait Get { fn get(&self)->i32; } impl Get for i32 { fn get(&self)->i32{37} } fn call(x:&dyn Get)->i32{x.get()} fn leaf()->i32{let n=3i32; call(&n)}", 4 },
        .{ "fn other()->i32{3} fn leaf()->i32{ if true {other()} else {other()} }", 3 },
        .{ "const N:usize=3; #[unsafe(no_mangle)] fn take(x:[u8;N])->i32{7} fn leaf()->i32{1}", 3 },
        .{ "const fn value()->i32{21} const fn nested()->i32{value()} const K:i32=nested(); fn leaf()->i32{ K }", 2 },
        .{ "fn length(_: &str)->i32{37} fn leaf()->i32{length(\"a\\nb\")}", 3 },
        .{ "mod local { #[unsafe(no_mangle)] pub extern \"C\" fn handle(x:i32)->i32{x} } unsafe extern \"C\" { #[link_name=\"handle\"] fn request(x:i32)->i32; } fn leaf()->i32 { unsafe { request(37) } }", 3 },
        .{ "mod provider { #[rustc_std_internal_symbol] pub unsafe fn work(x:i32)->i32{x} } unsafe extern \"Rust\" { #[rustc_std_internal_symbol] fn work(x:i32)->i32; } fn leaf()->i32 { unsafe { work(37) } }", 3 },
        .{ "#[lang=\"drop\"] trait D{} #[lang=\"copy\"] trait C{} struct One(i32); mod provider { #[rustc_std_internal_symbol] pub unsafe extern \"C\" fn __rdl_work(x:i32)->i32{x} } unsafe extern \"Rust\" { #[rustc_std_internal_symbol] fn __rust_work(x:One)->i32; } fn leaf()->i32 { unsafe { __rust_work(One(37)) } }", 4 },
        .{ "mod provider { #[panic_handler] fn stop(x:i32)->i32{x} } unsafe extern \"Rust\" { #[lang=\"panic_impl\"] fn hook(x:i32)->i32; } fn leaf()->i32 { unsafe { hook(37) } }", 3 },
        .{ "#[rustc_intrinsic] fn rotate_left<T>(x:T,n:u32)->T; fn leaf()->i32{rotate_left(1u128,3u32) as i32}", 2 },
        .{ "const K:i32=42; fn leaf()->i32{ K }", 2 },
        .{ "static N:i32=9; fn leaf()->i32{ N }", 2 },
        .{ "trait Get { const N:i32; } impl Get for i32 { const N:i32=37; } fn take(x:i32)->i32{x} fn pass<T:Get>()->i32{take(const{T::N})} fn leaf()->i32{pass::<i32>()}", 4 },
    };
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: Product = .{};
        errdefer std.debug.print("case {s} fault {?s}\n", .{ case[0], out.fault });
        try single(a, try std.mem.concat(a, u8, &.{ prefix, case[0], entry }), lease.pool, &out);
        try t.expectEqual(case[1], out.module.functions.items.len);
    }
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var out: Product = .{};
    try t.expectError(error.GapStartRuntime, single(arena.allocator(), "fn main() {}", null, &out));
}

test "rust.mono constants and statics keep their memory from evaluation to native code" {
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    const t = std.testing;
    const head =
        \\#![feature(no_core,lang_items)]
        \\#![no_core]
        \\#![no_main]
        \\#[lang="pointee_sized"] pub trait PointeeSized {}
        \\#[lang="meta_sized"] pub trait MetaSized: PointeeSized {}
        \\#[lang="sized"] pub trait Sized: MetaSized {}
        \\#[lang="copy"] trait Copy {} impl Copy for i32 {} impl Copy for u8 {} impl Copy for u16 {} impl<T> Copy for &T {}
        \\#[lang="freeze"] unsafe auto trait Freeze {} #[lang="sync"] unsafe auto trait Sync {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[lang="panic_bounds_check"] fn failed(_: usize, _: usize) -> ! { loop {} }
        \\#[lang="unsafe_cell"] struct Cell<T>{v:T}
        \\struct Point { a: u8, b: i32, c: [u16; 3] } impl Copy for Point {}
        \\enum Mode { Off, Level(i32), Pair(u8, i32) } impl Copy for Mode {}
        \\const fn point(b: i32) -> Point { Point { a: 3, b, c: [4, 5, 6] } }
        \\const fn read(m: Mode) -> i32 { match m { Mode::Off => 1, Mode::Level(n) => n, Mode::Pair(a, b) => a as i32 + b } }
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 { run() }
        \\
    ;
    for ([_]struct { S, i32 }{
        .{ "const P: Point = point(70000); fn run() -> i32 { P.b + P.a as i32 + P.c[2] as i32 }", 70009 },
        .{ "const P: Point = point(8); const Q: Point = P; fn b(p: Point) -> i32 { p.b } fn run() -> i32 { b(Q) + read(M) + read(N) } const M: Mode = Mode::Level(16); const N: Mode = Mode::Pair(2, 30);", 56 },
        .{ "const D: &[u8; 4] = &[7, 8, 9, 10]; const X: i32 = D[3] as i32; fn run() -> i32 { X * 100 + D[1] as i32 }", 1008 },
        .{ "const P: &Point = &Q; static Q: Point = point(44); fn run() -> i32 { P.b + P.c[0] as i32 }", 48 },
        .{ "static A: i32 = 5; static B: i32 = 6; static T: (&i32, &i32) = (&B, &A); fn run() -> i32 { *T.0 * 10 + *T.1 }", 65 },
        .{ "static A: i32 = 5; static T: &i32 = &A; const C: &i32 = &A; fn run() -> i32 { *T * 10 + *C }", 55 },
        .{ "static A: Cell<i32> = Cell { v: 5 }; fn run() -> i32 { let p = &A.v as *const i32 as *mut i32; unsafe { *p = 9; } A.v }", 9 },
        .{ "static mut A: (i32, i32) = (5, 6); fn run() -> i32 { unsafe { A.1 = 9; A.0 * 10 + A.1 } }", 59 },
        .{ "struct W<const M: Mode>; impl<const M: Mode> W<M> { fn get(&self) -> i32 { read(M) } } const L: Mode = Mode::Level(16); fn run() -> i32 { W::<L>.get() * 100 + W::<{ Mode::Pair(1, 2) }>.get() }", 1603 },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: Product = .{};
        errdefer std.debug.print("case {s} fault {?s}\n", .{ case[0], out.fault });
        try single(a, try std.mem.concat(a, u8, &.{ head, case[0] }), null, &out);
        var code = try @import("../../codegen/aarch64.zig").compileForTest(a, &out.module);
        var image = try @import("../../codegen/jit.zig").JitArena.load(a, &code);
        defer image.deinit();
        const run = try image.getFn(*const fn () callconv(.c) i32, out.entry);
        try t.expectEqual(case[1], run());
    }
}

test "rust.mono test roots use collected attributes and ignore unrelated functions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var out: Product = .{ .test_mode = true };
    const input =
        \\#![no_core]
        \\#[rustc_builtin_macro(test)] pub macro mark($t:item){}
        \\fn unused() -> i32 { false }
        \\fn shared() -> i32 { 4 }
        \\#[mark] fn first() { shared(); }
        \\#[cfg(test)] #[mark] fn second() { shared(); }
        \\#[ignore] #[mark] fn disabled() { }
    ;
    errdefer std.debug.print("test root fault {?s}\n", .{out.fault});
    try single(arena.allocator(), input, null, &out);
    try std.testing.expectEqual(5, out.module.functions.items.len);
    try std.testing.expectEqual(4, out.entry);
    var calls: usize = 0;
    for (out.module.functions.items[out.entry].insts.items(.op)) |op| if (op == .call) {
        calls += 1;
    };
    try std.testing.expectEqual(2, calls);
}

test "rust.mono bounded parallel scoring retains only reached instances" {
    const t = std.testing;
    const inputs = struct {
        fn readSource(_: A, _: S) !S {
            return fixture_source[0..comptime std.mem.indexOf(u8, fixture_source, "fn leaf").?] ++
                \\fn id<T>(x:T)->T{x}
                \\fn a()->i32{id(1)}
                \\fn b()->i32{id(2)}
                \\fn c()->i32{a()}
                \\fn d()->i32{b()}
                \\fn e()->i32{c()}
                \\fn f()->i32{d()}
                \\fn g()->i32{e()}
                \\fn h()->i32{f()}
                \\fn i()->i32{false}
                \\fn j()->i32{g()}
                \\fn k()->i32{h()}
            ;
        }
    };
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try @import("../session.zig").Session.init(a, &.{});
    const root = try session.add(.{ .symbols = session.symbols, .name = "sample", .file = "test.rs", .id = @fromBackingInt(0), .edition = .rust2024, .read = inputs.readSource });
    var db = try session.queries(2);
    var out: Product = .{};
    var coverage: mono.Coverage = .{ .root = root.options.id };
    try mono.fromDatabase(a, &db, root, lease.pool, &out, .{ .backing = t.allocator, .coverage = &coverage });
    errdefer for (coverage.failures.items) |f| std.debug.print("failure {t} {s}\n", .{ f.step, f.reason });
    try t.expectEqual(11, coverage.done.items.len);
    for (coverage.failures.items) |f| try t.expectEqualStrings(coverage.failures.items[0].reason, f.reason);
    try t.expect(coverage.failures.items.len != 0);
    try t.expectEqual(2, out.chain);
}
pub fn tests(self: anytype, root: anytype, workers: ?*work.WorkPool) !void {
    const has = @import("../items/data.zig").hasAttribute;
    const T = @import("../mod.zig").ty.Term;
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
    var b = try ssa.SsaBuilder.init(self.a, "", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    for (entries.items) |id| _ = try b.call(id, .void, &.{});
    try b.ret(try b.constU64(0));
    self.out.entry = try self.out.module.addFunction(self.a, try b.finish());
}
