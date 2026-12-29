//! Freestanding scalar exports. No host runtime or implicit entry point.
const std = @import("std");
const common = @import("../fast/command.zig");
const mono = @import("../rust/mono/mod.zig");
const cfg = @import("../rust/package/cfg.zig");
const wasm = @import("../codegen/wasm.zig");
const ssa = @import("../ir/ssa/mod.zig");
const Prim = @import("../rust/types/ty.zig").Prim;
const A = std.mem.Allocator;
const S = []const u8;
const eq = common.eq;
const Io = std.Io;
const triple = "wasm32-unknown-unknown";
pub const usage = "blaze build FILE.rs --target " ++ triple ++ " --export NAME [--export NAME ...] -o FILE.wasm";

/// Whether the command line names the exports. Without that, a directory is a package like any other.
pub fn requested(args: []const S) bool {
    var target = false;
    var exports = false;
    for (args, 0..) |word, i| {
        target = target or eq(word, "--target=" ++ triple) or
            (eq(word, "--target") and i + 1 < args.len and eq(args[i + 1], triple));
        exports = exports or eq(word, "--export");
    }
    return target and exports;
}

test "wasm only a command line that names exports is for one file" {
    const t = std.testing;
    try t.expect(requested(&.{ "a.bl", "--target", triple, "--export", "f", "-o", "a.wasm" }));
    try t.expect(!requested(&.{ "dir", "--target", triple, "-o", "a.wasm" }));
    try t.expect(!requested(&.{ "a.bl", "--export", "f" }));
    try t.expect((try @import("../project/commands.zig").BuildOptions.parse(t.allocator, &.{
        "dir",
        "--target",
        triple,
        "-o",
        "a.wasm",
    })).?.target == .wasm32);
}

const Options = struct { file: S, output: S, names: []const S };

fn parse(a: A, args: []const S) !?Options {
    var input: ?S = null;
    var output: ?S = null;
    var names: std.ArrayList(S) = .empty;
    var target = false;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (eq(arg, "--target") or eq(arg, "--target=" ++ triple)) {
            if (target) return null;
            target = true;
            if (eq(arg, "--target")) {
                i += 1;
                if (i == args.len or !eq(args[i], triple)) return null;
            }
        } else if (eq(arg, "--export") or eq(arg, "-o")) {
            i += 1;
            if (i == args.len or args[i].len == 0 or args[i][0] == '-') return null;
            if (eq(arg, "-o")) {
                if (output != null or !std.mem.endsWith(u8, args[i], ".wasm")) return null;
                output = args[i];
            } else {
                for (names.items) |name| if (eq(name, args[i])) return null;
                try names.append(a, args[i]);
            }
        } else {
            if (input != null or !@import("../rust/paths.zig").isSource(arg) or arg[0] == '-') return null;
            input = arg;
        }
    }
    if (!target or names.items.len == 0) return null;
    return .{ .file = input orelse return null, .output = output orelse return null, .names = names.items };
}

fn scalar(t: Prim) !ssa.IrType {
    return switch (t) {
        .i32, .u32 => .u32,
        .i64, .u64 => .u64,
        .f32 => .f32,
        .f64 => .f64,
        .bool,
        .char,
        .str,
        .never,
        .i8,
        .i16,
        .i128,
        .isize,
        .u8,
        .u16,
        .u128,
        .usize,
        .f16,
        .f128,
        => error.InvalidRootType,
    };
}

fn compile(a: A, source: S, names: []const S) !S {
    const roots = try a.alloc(mono.Root, names.len);
    const signatures = try a.alloc([]const Prim, names.len);
    for (roots, names, signatures) |*root, name, *sig| root.* = .{ .name = name, .signature = .{ .fixed = sig } };
    var flags: std.ArrayList(S) = .empty;
    for (try cfg.flags(triple, .target)) |flag| if (cfg.Profile.release.has(flag)) try flags.append(a, flag);
    const set = try @import("../rust/names/cfg.zig").Set.fromFlags(a, flags.items, &.{});
    var product: mono.Product = .{ .roots = roots, .cfg = set.values, .cfg_flags = set.flags };
    try @import("../rust/compile.zig").single(a, source, null, &product);
    const exports = try a.alloc(wasm.Signature, names.len);
    for (exports, signatures) |*dest, sig| {
        if (sig.len == 0 or sig.len > ssa.MAX_PARAMS + 1) return error.InvalidRootArity;
        const params = try a.alloc(ssa.IrType, sig.len - 1);
        var mask: u64 = 0;
        for (params, 0..) |*t, i| {
            t.* = try scalar(sig[i]);
            if (sig[i] == .i32) mask |= @as(u64, 1) << @intCast(i);
        }
        dest.* = .{ .params = params, .result = try scalar(sig[params.len]), .signed_mask = mask };
    }
    // Native loop transforms introduce target-specific vector syscalls.
    // Keep the portable scalar cleanup and stack promotion before emission.
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    for (product.module.functions.items) |*f| {
        defer _ = scratch.reset(.retain_capacity);
        try @import("../ir/opt.zig").optimizeScalar(a, f, scratch.allocator());
    }
    return wasm.emitTyped(a, &product.module, names, exports);
}

pub fn run(a: A, io: Io, args: []const S, out: *Io.Writer) !u8 {
    const opts = try parse(a, args) orelse return common.diagnose("usage: " ++ usage, .{});
    const source = try @import("../fast/os_fast.zig").readSource(Io.Dir.cwd(), io, a, opts.file);
    const bytes = compile(a, source, opts.names) catch |err| {
        if (err == error.OutOfMemory) return err;
        return common.diagnose(
            "{s}: {t}. WebAssembly exports require self-contained functions with i32, u32, i64, u64, f32 or f64 arguments and results.",
            .{ opts.file, err },
        );
    };
    try @import("../store/publication.zig").write(io, Io.Dir.cwd(), opts.output, &.{bytes}, .{});
    try out.print("built {s}\n", .{opts.output});
    return 0;
}

test "wasm exports named scalar functions and rejects host widths" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const bytes = try compile(a,
        \\#[cfg(target_arch="wasm32")] pub fn add(a:u32,b:u32)->u32 {a+b}
        \\pub fn twice(x:f64)->f64 { x+x }
        \\pub fn sum(n:u64)->u64 { let mut i=0u64; let mut s=0u64; while i<n { s=s+i; i=i+1; } s }
    , &.{ "add", "twice", "sum" });
    try t.expect(std.mem.startsWith(u8, bytes, "\x00asm\x01\x00\x00\x00"));
    try t.expectError(error.InvalidRootType, compile(a, "pub fn width(a:usize)->usize{a}", &.{"width"}));
    try t.expectError(error.MissingRoot, compile(a, "fn other()->i64 {4}", &.{"absent"}));
    try t.expectEqual(
        null,
        try parse(a, &.{ "--target", triple, "x.rs", "--export", "a", "--export", "a", "-o", "x.wasm" }),
    );
}

test "wasm dispatches local function pointers alongside a loop and preserves the scalar ABI" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const bytes = try compile(a,
        \\#[inline(never)]
        \\fn up(x:u64)->u64 { x+3 }
        \\#[inline(never)]
        \\fn down(x:u64)->u64 { x-1 }
        \\pub fn apply(kind:u32, x:u64)->u64 {
        \\    let f: fn(u64)->u64 = if kind == 0 { up } else { down };
        \\    f(x)
        \\}
        \\pub fn sum(n:u64)->u64 {
        \\    let mut i=0u64;
        \\    let mut s=0u64;
        \\    while i<n { s=s+i; i=i+1; }
        \\    s
        \\}
    , &.{ "sum", "apply" });
    // One funcref table with a null slot, up and down.
    try t.expect(std.mem.indexOf(u8, bytes, "\x04\x04\x01\x70\x00\x03") != null);
    try t.expectError(error.InvalidRootType, compile(a, "pub fn call(f:fn(u64)->u64)->u64{ f(1) }", &.{"call"}));
    try t.expectError(
        error.InvalidRootType,
        compile(
            a,
            "fn f(n:usize)->usize{n} pub fn call(x:u64)->u64{ let p:fn(usize)->usize=f; p(x as usize) as u64 }",
            &.{"call"},
        ),
    );
}
