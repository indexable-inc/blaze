//! packages/live/live-code.md: what a module may share with the program that loads it, and what its code may do.
const std = @import("std");
const rust = @import("../mod.zig");
const mono = rust.mono;
const Def = @import("../ids.zig").Def;
const S = []const u8;
const t = std.testing;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;

const header = mono.fixture[0..mem.find(u8, mono.fixture, "fn leaf").?] ++
    \\#[lang="copy"] trait Copy {}
    \\#[lang="freeze"] unsafe auto trait Freeze {}
    \\#[lang="unsafe_cell"] #[repr(transparent)] pub struct Cell<T: ?Sized> { value: T }
    \\#[lang="phantom_data"] pub struct Marks<T: ?Sized>;
    \\
;

const Outcome = struct { text: S, failed: ?anyerror, functions: [2]u32 };

fn build(a: mem.Allocator, source: S) !Outcome {
    var out: mono.Product = .{ .cfg = &.{.{ .key = "panic", .value = "unwind" }} };
    var session = try @import("../session.zig").Session.init(a, &.{});
    errdefer debug.print("{s}\n{s}\n", .{ source, out.said.fault orelse "" });
    const edition: rust.ids.Edition = if (mem.find(u8, source, "/ {") != null) .blaze2027 else .rust2024;
    const text = try @import("../syntax/spelled.zig").spelled(a, edition, try mem.concat(a, u8, &.{ header, source }));
    const c = try rust.compile.add(&session, text, &out, edition, &.{});
    var entry: Def = .none;
    for (c.rows.items(.kind), 0..) |kind, i| {
        const d = try Def.init(c.options.id, @intCast(i));
        if (kind == .fn_ and mem.eql(u8, c.text(c.row(d).name), "step")) entry = d;
    }
    try t.expect(entry != Def.none);
    out.loads = .{ .entry = entry };
    var db = try session.queries(1);
    var failed: ?anyerror = null;
    mono.fromDatabase(a, &db, c, null, &out, null) catch |err| {
        failed = err;
    };
    return .{
        .text = if (failed != null) out.said.fault orelse "" else out.module.rodata.items,
        .failed = failed,
        .functions = out.loads.?.functions,
    };
}

test "rust.module the description has the compiler, the entry and every field with its place" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const made = try build(arena.allocator(),
        \\pub type Kind { Still | Moving(u16) = 7 }
        \\#[repr(C)] pub type World(ticks: u64, kind: Kind, at: [Point; 2])
        \\#[repr(C)] pub type Point(x: f32, y: f32)
        \\#[blaze::module] pub fn step(world: &mut World, by: i8) -> bool / {} { true }
    );
    try t.expectEqual(null, made.failed);
    try t.expect(made.functions[0] != made.functions[1]);
    for ([_]S{
        "compiler: ",
        "panic: unwind\n",
        "entry: ",
        "entry::World: struct of 32 bytes, aligned to 8\n",
        "entry::World.ticks: u64 at 0\n",
        "entry::World.kind: entry::Kind at 8\n",
        "entry::Kind::Moving: 7, number 1\n",
        "entry::World.at: [entry::Point; 2] at 12\n",
        "entry::Point.y: f32 at 4\n",
    }) |line| {
        errdefer debug.print("no {s} in\n{s}\n", .{ line, made.text });
        try t.expect(mem.find(u8, made.text, line) != null);
    }
}

test "rust.module a type that could keep a pointer into the module is refused with its field" {
    const world =
        "pub type World<'a>(ticks: u64, inner: Inner<'a>) pub type Inner<'a>(field: FIELD, more: Marks<&'a u8>) #[blaze::module] pub fn step(world: &mut World<'_>) / {} {}";
    for ([_]struct { S, S }{
        .{
            "&'static str",
            "step's argument 1.inner.field is `&str`, and a module cannot share that: the borrow can outlive the module. Own the value instead",
        },
        .{
            "&'a str",
            "step's argument 1.inner.field is `&str`, and a module cannot share that: the module could leave a pointer to its own constants there",
        },
        .{
            "fn(u8) -> u8",
            "step's argument 1.inner.field is `fn(u8) -> u8`, and a module cannot share that: the function goes away with the code that it is in",
        },
        .{
            "*const u8",
            "step's argument 1.inner.field is `*const u8`, and a module cannot share that: nothing says what a raw pointer points to",
        },
        .{ "[(u8, *mut u8); 2]", "step's argument 1.inner.field[..].1 is `*mut u8`" },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const made = try build(a, try mem.replaceOwned(u8, a, world, "FIELD", case[0]));
        errdefer debug.print("{s}: {?} {s}\n", .{ case[0], made.failed, made.text });
        try t.expectEqual(error.ModuleType, made.failed.?);
        try t.expect(mem.startsWith(u8, made.text, case[1]));
    }
}

test "rust.module what the entry gives back or can write holds no borrow, and what it only reads may" {
    for ([_]struct { S, ?S }{
        .{ "#[blaze::module] pub fn step(name: &str) / {} {}", null },
        .{
            "pub type Look<'a>(name: &'a str) #[blaze::module] pub fn step(look: Look<'_>, at: &Look<'_>) / {} {}",
            null,
        },
        // The type says `'a`, and the constant that it points to is the module's own.
        .{
            "#[blaze::module] pub fn step(name: &mut &str) / {} { *name = \"text\"; }",
            "the module could leave a pointer to its own constants there",
        },
        .{ "#[blaze::module] pub fn step(n: &u8) -> &str / {} { \"text\" }", "step's result is " },
        .{ "#[blaze::module] pub fn step(name: &Cell<&str>) / {} {}", "step's argument 1.value is " },
        .{
            "pub type Said<'a> { No | Yes(&'a str) } #[blaze::module] pub fn step(n: &u8) -> Said<'_> / {} { Said::No }",
            "step's result::Yes.0 is ",
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const made = try build(arena.allocator(), case[0]);
        errdefer debug.print("{s}\n{?} {s}\n", .{ case[0], made.failed, made.text });
        if (case[1]) |text| {
            try t.expectEqual(error.ModuleType, made.failed.?);
            try t.expect(mem.find(u8, made.text, text) != null);
        } else try t.expectEqual(null, made.failed);
    }
}

test "rust.module code that keeps or tells something is refused with the calls that lead to it" {
    for ([_]struct { S, S }{
        .{
            "unsafe extern \"C\" { fn write(to: i32, at: *const u8, n: usize) -> isize; } fn log() { unsafe { write(1, \"x\" as *const str as *const u8, 1); } } #[blaze::module] pub fn step() { log() }",
            "step -> log -> write: `write` does something that others can see. The program can do that and pass the result in",
        },
        .{
            "unsafe extern \"C\" { fn anything(); } #[blaze::module] pub fn step() { unsafe { anything() } }",
            "step -> anything: `anything` is not Rust, and nobody knows what it does",
        },
        .{
            "static mut COUNT: u32 = 0; fn count() { unsafe { COUNT = 1; } } #[blaze::module] pub fn step() { count() }",
            "step -> count: `count` uses `entry::COUNT`, a static that can change. A module keeps nothing: put it in what the program passes in",
        },
        .{
            "#[thread_local] static LOCAL: u32 = 1; fn read() -> u32 { LOCAL } #[blaze::module] pub fn step() -> u32 { read() }",
            "step -> read: `read` uses `entry::LOCAL`, a thread-local. A module keeps nothing: put it in what the program passes in",
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const made = try build(arena.allocator(), case[0]);
        errdefer debug.print("{s}\n{?} {s}\n", .{ case[0], made.failed, made.text });
        try t.expectEqual(error.ModuleEffect, made.failed.?);
        try t.expectEqualStrings(case[1], made.text);
    }
}

test "rust.module a panic that the program supplies counts as only a panic" {
    const source =
        "unsafe extern \"Rust\" { #[lang=\"panic_impl\"] fn panic_impl() -> !; } #[blaze::module] pub fn step() / {ROW} { unsafe(ffi) { panic_impl() } }";
    for ([_]struct { S, ?anyerror }{ .{ "panic", null }, .{ "alloc", error.EffectViolation } }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const made = try build(a, try mem.replaceOwned(u8, a, source, "ROW", case[0]));
        errdefer debug.print("{s}: {?} {s}\n", .{ case[0], made.failed, made.text });
        try t.expectEqual(case[1], made.failed);
    }
}

test "rust.module an entry is one safe function outside of impls" {
    for ([_]struct { S, S }{
        .{
            "#[blaze::module] pub fn step<T>(x: &T) {}",
            "`step` cannot be the entry of a module: it is generic, and a module has one function",
        },
        .{ "#[blaze::module] pub unsafe fn step() {}", "a safe call needs a safe function" },
        .{ "#[blaze::module] pub extern \"C\" fn step() {}", "the entry follows Rust's own convention" },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const made = try build(arena.allocator(), case[0]);
        errdefer debug.print("{s}\n{?} {s}\n", .{ case[0], made.failed, made.text });
        try t.expect(made.failed != null);
        try t.expect(mem.find(u8, made.text, case[1]) != null);
    }
}
